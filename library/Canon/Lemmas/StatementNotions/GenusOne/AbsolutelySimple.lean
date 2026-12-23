import Canon.Lemmas.RingTheory.SimpleModuleBaseChange
import Mathlib.Algebra.Module.Lattice
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Modules of smallest dimension are absolutely simple

Let `F` be a finite algebra over a commutative ring `R`. The module over a field keeps a lattice
over a valuation ring, whose closed point lies over a given point `ξ` of `R`. At this point the
module has the same dimension, so it is simple if no module at `ξ` is smaller; then `F` spans its
endomorphisms, and so it does over the field.

## Main results

* `StatementNotions.GenusOne.span_range_eq_top_of_finrank_le`
* `StatementNotions.GenusOne.le_finrank_of_forall_le`: no module is smaller than all those at `ξ`.
-/

open Module

universe u

namespace StatementNotions.GenusOne

/-- **Burnside's theorem** for a ring of operators. -/
theorem span_range_eq_top {E F M : Type*} [Field E] [IsAlgClosed E] [Ring F]
    [AddCommGroup M] [Module E M] [FiniteDimensional E M] [Nontrivial M] {σ : F →+* End E M}
    (h : ∀ N : Submodule E M, N ≠ ⊥ → (∀ f, ∀ m ∈ N, σ f m ∈ N) → N = ⊤) :
    Submodule.span E (Set.range σ) = ⊤ := by
  let A := Algebra.adjoin E (Set.range σ)
  have hA : Subalgebra.toSubmodule A = Submodule.span E (Set.range σ) := by
    have h := Submonoid.closure_eq (MonoidHom.mrange (σ : F →* End E M))
    rw [Algebra.adjoin_eq_span]
    exact congrArg (fun S : Submonoid (End E M) => Submodule.span E (S : Set (End E M))) h
  have : IsSimpleModule A M := (isSimpleModule_iff A M).2
    { exists_pair_ne := exists_pair_ne _
      eq_bot_or_eq_top := fun N => or_iff_not_imp_left.2 fun hN => by
        have h := h (N.restrictScalars E)
          (fun h => hN ((Submodule.restrictScalars_eq_bot_iff ..).1 h))
          fun f m hm => N.smul_mem ⟨σ f, Algebra.subset_adjoin ⟨f, rfl⟩⟩ hm
        exact (Submodule.restrictScalars_eq_top_iff ..).1 h }
  rw [← hA]
  refine top_unique fun g _ => ?_
  obtain ⟨a, ha⟩ := IsSimpleModule.exists_smul_eq_of_end_eq_smul (A := A) (fun φ => by
    obtain ⟨c, rfl⟩ := (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed E).2 φ
    exact ⟨c, fun _ => rfl⟩) g
  exact (LinearMap.ext ha : a.1 = g) ▸ a.2

/-- Matrices over a valuation ring are linearly independent if this holds at one point. -/
private theorem linearIndependent_of_map {L E I ι : Type*} [Field L] [Field E]
    {O : ValuationSubring L} (π : O →+* E) {a : I → Matrix ι ι O}
    (h : LinearIndependent E fun i => (a i).map π) :
    LinearIndependent L fun i => (a i).map (algebraMap O L) := by
  rw [linearIndependent_iff'] at h ⊢
  intro s g hg
  by_contra! h₀
  obtain ⟨i, hi, hi₀⟩ := h₀
  obtain ⟨j, hj, hmax⟩ := s.exists_max_image (fun i => O.valuation (g i)) ⟨i, hi⟩
  have hj₀ : g j ≠ 0 := fun h => hi₀ <| by simpa [h] using hmax i hi
  have hd (i : I) : ∃ d : O, i ∈ s → (d : L) = g i / g j := by
    by_cases hi : i ∈ s
    · refine ⟨⟨g i / g j, ?_⟩, fun _ => rfl⟩
      rw [← O.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ (hmax i hi) zero_le
    · exact ⟨0, fun h => (hi h).elim⟩
  choose d hd using hd
  have hj₁ : d j = 1 := Subtype.ext <| by simp [hd j hj, hj₀]
  refine one_ne_zero (α := E) ?_
  rw [← map_one π, ← hj₁]
  refine h s (fun i => π (d i)) (Matrix.ext fun k l => ?_) j hj
  have hsum : ∑ i ∈ s, d i * a i k l = 0 := Subtype.ext <| by
    have h : ∑ i ∈ s, g i * a i k l = 0 := by
      simpa [Matrix.sum_apply] using congrArg (fun m => m k l) hg
    rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero, ← mul_zero (g j)⁻¹, ← h,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [MulMemClass.coe_mul, hd i hi, div_eq_inv_mul, mul_assoc]
  simpa [Matrix.sum_apply] using congrArg π hsum

/-- A finite algebra over `R` that acts on a space over a field keeps a lattice over a valuation
ring, which may be taken over any prime ideal of `R`. -/
private theorem exists_valuationSubring {R L F V : Type*} [CommRing R] [Field L] [Algebra R L]
    [FaithfulSMul R L] [Ring F] [Algebra R F] [Module.Finite R F] [AddCommGroup V] [Module L V]
    [FiniteDimensional L V] (ρ : F →+* End L V)
    (hR : ∀ r, ρ (algebraMap R F r) = algebraMap R L r • 1) (ξ : Ideal R) [ξ.IsPrime] :
    ∃ (O : ValuationSubring L) (φ : R →+* O)
      (a : F →+* Matrix (Fin (finrank L V)) (Fin (finrank L V)) O)
      (B : Basis (Fin (finrank L V)) L V), (∀ r, (φ r : L) = algebraMap R L r) ∧
      (∀ r, IsUnit (φ r) ↔ r ∉ ξ) ∧
      ∀ f, (a f).map (algebraMap O L) = LinearMap.toMatrix B B (ρ f) := by
  have hξ (y : ξ.primeCompl) : IsUnit (algebraMap R L y) := by
    refine IsUnit.mk0 _ fun h => y.2 ?_
    rw [(FaithfulSMul.algebraMap_eq_zero_iff R L).1 h]
    exact ξ.zero_mem
  let g := IsLocalization.lift (S := Localization.AtPrime ξ) hξ
  obtain ⟨O, hO, hloc⟩ := IsLocalRing.exists_factor_valuationRing g
  let φ : R →+* O := (g.codRestrict O.toSubring hO).comp (algebraMap R (Localization.AtPrime ξ))
  have hφ (r : R) : (φ r : L) = algebraMap R L r := IsLocalization.lift_eq hξ r
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := F)
  let b := finBasis L V
  let N : Submodule O V := Submodule.span O (Set.image2 (fun f k => ρ f (b k)) s Set.univ)
  have hb (f : F) (k) : ρ f (b k) ∈ N := by
    have hf : f ∈ Submodule.span R (s : Set F) := hs ▸ Submodule.mem_top
    induction hf using Submodule.span_induction with
    | mem f hf => exact Submodule.subset_span ⟨f, hf, k, trivial, rfl⟩
    | zero => simp
    | add f f' _ _ h h' => rw [map_add]; exact N.add_mem h h'
    | smul r f _ h =>
      rw [Algebra.smul_def, map_mul, hR, ← hφ, smul_one_mul]
      exact N.smul_mem (φ r) h
  have hN (f : F) : ∀ v ∈ N, ρ f v ∈ N := fun v hv => by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨f', -, k, -, rfl⟩ := hv
      simpa using hb (f * f') k
    | zero => simp
    | add v v' _ _ h h' => rw [map_add]; exact N.add_mem h h'
    | smul r v _ h => exact (map_smul (ρ f) (r : L) v).symm ▸ N.smul_mem r h
  have : Submodule.IsLattice L N := by
    refine ⟨Submodule.fg_span (s.finite_toSet.image2 _ Set.finite_univ), top_unique ?_⟩
    rw [← b.span_eq]
    refine Submodule.span_mono ?_
    rintro - ⟨k, rfl⟩
    simpa using hb 1 k
  have : Module.IsTorsionFree O V := .trans_faithfulSMul O L V
  have : Module.Flat O N := Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.2
    (Submodule.isTorsionFree_iff_torsion_eq_bot.1 inferInstance)
  have : Module.Free O N := Module.free_of_flat_of_isLocalRing
  let c₀ := Module.Free.chooseBasis O N
  let c := finBasisOfFinrankEq O N <|
    (finrank_eq_card_basis c₀).trans (finrank_eq_card_basis (c₀.extendOfIsLattice L)).symm
  let σ : F →+* End O N :=
    { toFun := fun f => ((ρ f).restrictScalars O).restrict (hN f)
      map_one' := LinearMap.ext fun v => Subtype.ext <| LinearMap.congr_fun (map_one ρ) v.1
      map_mul' := fun f g => LinearMap.ext fun v => Subtype.ext <|
        LinearMap.congr_fun (map_mul ρ f g) v.1
      map_zero' := LinearMap.ext fun v => Subtype.ext <| LinearMap.congr_fun (map_zero ρ) v.1
      map_add' := fun f g => LinearMap.ext fun v => Subtype.ext <|
        LinearMap.congr_fun (map_add ρ f g) v.1 }
  refine ⟨O, φ, (LinearMap.toMatrixAlgEquiv c).toRingEquiv.toRingHom.comp σ,
    c.extendOfIsLattice L, hφ, fun r => ?_, fun f => ?_⟩
  · exact (isUnit_map_iff (g.codRestrict O.toSubring hO) _).trans
      (IsLocalization.AtPrime.isUnit_to_map_iff _ ξ r)
  · have h (l) : ρ f (c.extendOfIsLattice L l) =
        ∑ k, (c.repr (σ f (c l)) k : L) • c.extendOfIsLattice L k := by
      have h := congrArg Subtype.val (c.sum_repr (σ f (c l)))
      rw [Submodule.coe_sum] at h
      simp only [Module.Basis.extendOfIsLattice_apply]
      exact h.symm
    ext k l
    rw [LinearMap.toMatrix_apply, h, Module.Basis.repr_sum_self]
    exact congrArg Subtype.val (LinearMap.toMatrixAlgEquiv_apply c (σ f) k l)

/-- The module over a field, moved to an algebraically closed field over the point `ξ` of `R`. -/
private theorem exists_residueMatrices {R L F V : Type u} [CommRing R] [Field L] [Algebra R L]
    [FaithfulSMul R L] [Ring F] [Algebra R F] [Module.Finite R F] [AddCommGroup V] [Module L V]
    [FiniteDimensional L V] (ρ : F →+* End L V)
    (hR : ∀ r, ρ (algebraMap R F r) = algebraMap R L r • 1) (ξ : Ideal R) [ξ.IsPrime] :
    ∃ (O : ValuationSubring L) (a : F →+* Matrix (Fin (finrank L V)) (Fin (finrank L V)) O)
      (B : Basis (Fin (finrank L V)) L V) (E : Type u) (_ : Field E) (_ : IsAlgClosed E)
      (_ : Algebra R E) (π : O →+* E), RingHom.ker (algebraMap R E) = ξ ∧
      (∀ f, (a f).map (algebraMap O L) = LinearMap.toMatrix B B (ρ f)) ∧
      ∀ r v, ((a (algebraMap R F r)).map π).mulVec v = algebraMap R E r • v := by
  obtain ⟨O, φ, a, B, hφ, hξ, ha⟩ := exists_valuationSubring ρ hR ξ
  let E := AlgebraicClosure (IsLocalRing.ResidueField O)
  let π : O →+* E := (algebraMap (IsLocalRing.ResidueField O) E).comp (IsLocalRing.residue O)
  refine ⟨O, a, B, E, inferInstance, inferInstance, (π.comp φ).toAlgebra, π, ?_, ha, fun r v => ?_⟩
  · ext r
    rw [RingHom.mem_ker, ← not_iff_not, ← hξ]
    change algebraMap _ E (IsLocalRing.residue O (φ r)) ≠ 0 ↔ _
    rw [map_ne_zero, IsLocalRing.residue_ne_zero_iff_isUnit]
  · have h : a (algebraMap R F r) = φ r • 1 := by
      refine Matrix.map_injective (f := algebraMap O L) Subtype.val_injective ?_
      dsimp only
      rw [ha, hR, map_smul, LinearMap.toMatrix_one, ← hφ]
      ext k l
      rcases eq_or_ne k l with rfl | hkl <;> simp [*]
    change _ = π (φ r) • v
    rw [h, Matrix.smul_one_eq_diagonal, Matrix.diagonal_map (map_zero π)]
    ext k
    simp [Matrix.mulVec_diagonal]

/-- **Modules of smallest dimension are absolutely simple.** If at one point `ξ` of `R` no module of
the algebra `F` has a smaller dimension than `V`, then `F` spans the endomorphisms of `V`. -/
theorem span_range_eq_top_of_finrank_le {R L F V : Type u} [CommRing R] [Field L] [Algebra R L]
    [FaithfulSMul R L] [Ring F] [Algebra R F] [Module.Finite R F] [AddCommGroup V] [Module L V]
    [FiniteDimensional L V] (ρ : F →+* Module.End L V)
    (hR : ∀ r, ρ (algebraMap R F r) = algebraMap R L r • 1) (ξ : Ideal R) [ξ.IsPrime]
    (h : ∀ (E : Type u) [Field E] [IsAlgClosed E] [Algebra R E],
      RingHom.ker (algebraMap R E) = ξ → ∀ (M : Type u) [AddCommGroup M] [Module E M]
      [FiniteDimensional E M] [Nontrivial M] (σ : F →+* Module.End E M),
      (∀ r, σ (algebraMap R F r) = algebraMap R E r • 1) → finrank L V ≤ finrank E M) :
    Submodule.span L (Set.range ρ) = ⊤ := by
  rcases subsingleton_or_nontrivial V with _ | _
  · exact Subsingleton.elim _ _
  obtain ⟨O, a, B, E, _, _, _, π, hker, ha, hσ⟩ := exists_residueMatrices ρ hR ξ
  let σ : F →+* End E (Fin (finrank L V) → E) :=
    (Matrix.toLinAlgEquiv' (R := E)).toRingEquiv.toRingHom.comp (π.mapMatrix.comp a)
  have htop : Submodule.span E (Set.range σ) = ⊤ := by
    have : Nonempty (Fin (finrank L V)) := ⟨⟨0, finrank_pos⟩⟩
    refine span_range_eq_top fun N hN hσN => ?_
    have : Nontrivial N := Submodule.nontrivial_iff_ne_bot.2 hN
    let τ : F →+* End E N :=
      { toFun := fun f => (σ f).restrict (hσN f)
        map_one' := LinearMap.ext fun v => Subtype.ext <| LinearMap.congr_fun (map_one σ) v.1
        map_mul' := fun f g => LinearMap.ext fun v => Subtype.ext <|
          LinearMap.congr_fun (map_mul σ f g) v.1
        map_zero' := LinearMap.ext fun v => Subtype.ext <| LinearMap.congr_fun (map_zero σ) v.1
        map_add' := fun f g => LinearMap.ext fun v => Subtype.ext <|
          LinearMap.congr_fun (map_add σ f g) v.1 }
    have hle := h E hker N τ fun r => LinearMap.ext fun v => Subtype.ext (hσ r v.1)
    exact Submodule.eq_top_of_finrank_eq <| (Submodule.finrank_le N).antisymm <| by simpa using hle
  obtain ⟨I, e, -, he, hli⟩ := exists_linearIndependent' E σ
  have hbas := Basis.mk hli (he.trans htop).ge
  have hli' : LinearIndependent L (ρ ∘ e) := by
    have h : (LinearMap.toMatrix B B).toLinearMap ∘ ρ ∘ e =
        fun i => (a (e i)).map (algebraMap O L) := funext fun i => (ha (e i)).symm
    refine .of_comp (LinearMap.toMatrix B B).toLinearMap ?_
    rw [h]
    exact linearIndependent_of_map π (a := a ∘ e) <|
      .of_comp (Matrix.toLin' (R := E)).toLinearMap hli
  have : Finite I := Module.Finite.finite_basis hbas
  have : Fintype I := Fintype.ofFinite I
  refine top_unique ((hli'.span_eq_top_of_card_eq_finrank' ?_).ge.trans <|
    Submodule.span_mono (Set.range_comp_subset_range e ρ))
  rw [← finrank_eq_card_basis hbas]
  simp [finrank_linearMap]

/-- **Modules over extensions are not smaller** than the modules at a point `ξ`. -/
theorem le_finrank_of_forall_le {R L F V : Type u} [CommRing R] [Field L] [Algebra R L]
    [FaithfulSMul R L] [Ring F] [Algebra R F] [Module.Finite R F] [AddCommGroup V] [Module L V]
    [FiniteDimensional L V] [Nontrivial V] (ρ : F →+* End L V)
    (hR : ∀ r, ρ (algebraMap R F r) = algebraMap R L r • 1) (ξ : Ideal R) [ξ.IsPrime] {d : ℕ}
    (h : ∀ (E : Type u) [Field E] [IsAlgClosed E] [Algebra R E],
      RingHom.ker (algebraMap R E) = ξ → ∀ (M : Type u) [AddCommGroup M] [Module E M]
      [FiniteDimensional E M] [Nontrivial M] (σ : F →+* End E M),
      (∀ r, σ (algebraMap R F r) = algebraMap R E r • 1) → d ≤ finrank E M) :
    d ≤ finrank L V := by
  obtain ⟨O, a, B, E, _, _, _, π, hker, -, hσ⟩ := exists_residueMatrices ρ hR ξ
  have : Nonempty (Fin (finrank L V)) := ⟨⟨0, finrank_pos⟩⟩
  have h := h E hker (Fin (finrank L V) → E)
    ((Matrix.toLinAlgEquiv' (R := E)).toRingEquiv.toRingHom.comp (π.mapMatrix.comp a)) fun r =>
      LinearMap.ext (hσ r)
  simpa using h

end StatementNotions.GenusOne
