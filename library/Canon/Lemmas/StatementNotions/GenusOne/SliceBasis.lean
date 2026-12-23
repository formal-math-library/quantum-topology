/-
Lattices with connections near a slice.
-/
import Canon.Lemmas.StatementNotions.GenusOne.LatticeConnection
import Canon.Lemmas.StatementNotions.GenusOne.SliceConnections
import Canon.Lemmas.StatementNotions.GenusOne.SliceLocalisation
import Mathlib.RingTheory.LocalRing.Module

/-!
# Lattices with connections near a slice

Lemmas only.  Let vector fields near a point, independent at the point, act on a finite module over
a subring by the Leibniz rule.  If the module is free up to torsion on a slice, then some members of
it are a basis near the point, up to torsion.  Endomorphisms that commute with the fields vanish up
to torsion if they do so on the slice.

## Main result

* `StatementNotions.GenusOne.isPrime_span_range_of_slice`: the slice is irreducible.
* `StatementNotions.GenusOne.exists_basis_of_slice`
-/

open IsLocalRing Module TensorProduct

namespace StatementNotions.GenusOne

/-- Connections along independent fields give connections along the dual fields of coordinates. -/
theorem exists_connection_dual {O M : Type*} [CommRing O] [AddCommGroup M] [Module O M] {n : ℕ}
    {y : Fin n → O} (ξ : Fin n → Derivation ℤ O O)
    (hξ : IsUnit (Matrix.of fun i j => ξ i (y j)).det) (D : Fin n → M →+ M)
    (hD : ∀ i (a : O) m, D i (a • m) = ξ i a • m + a • D i m) :
    ∃ (ξ' : Fin n → Derivation ℤ O O) (D' : Fin n → M →+ M),
      (∀ i j, ξ' i (y j) = if i = j then 1 else 0) ∧
        (∀ i (a : O) m, D' i (a • m) = ξ' i a • m + a • D' i m) ∧
        ∀ T : M →ₗ[O] M, (∀ i m, D i (T m) = T (D i m)) → ∀ i m, D' i (T m) = T (D' i m) := by
  let A : Matrix (Fin n) (Fin n) O := Matrix.of fun i j => ξ i (y j)
  let ξ' (i : Fin n) : Derivation ℤ O O := ∑ l, A⁻¹ i l • ξ l
  have hξ' (i : Fin n) (f : O) : ξ' i f = ∑ l, A⁻¹ i l * ξ l f := by
    refine (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℤ) (A := O) (M := O))
      (fun l => A⁻¹ i l • ξ l) Finset.univ) f).trans ?_
    rw [Finset.sum_apply]
    rfl
  refine ⟨ξ', fun i => ∑ l, (DistribSMul.toAddMonoidHom M (A⁻¹ i l)).comp (D l), fun i j => ?_,
    fun i a m => ?_, fun T hT i m => ?_⟩
  · exact (hξ' i _).trans ((congrFun₂ (A.nonsing_inv_mul hξ) i j).trans (Matrix.one_apply ..))
  · simp only [AddMonoidHom.finsetSum_apply, AddMonoidHom.comp_apply,
      DistribSMul.toAddMonoidHom_apply, hD, hξ', smul_add, Finset.sum_add_distrib, Finset.sum_smul,
      Finset.smul_sum, mul_smul]
    exact congrArg _ (Finset.sum_congr rfl fun l _ => smul_comm _ _ _)
  · simp only [AddMonoidHom.finsetSum_apply, AddMonoidHom.comp_apply,
      DistribSMul.toAddMonoidHom_apply, hT, map_sum, map_smul]

/-- The slice on which the coordinates `y` vanish is irreducible. -/
theorem isPrime_span_range_of_slice {O : Type*} [CommRing O] [IsRegularLocalRing O] [Algebra ℚ O]
    {n : ℕ} {y : Fin n → O} (hy : ∀ j, y j ∈ maximalIdeal O) (ξ : Fin n → Derivation ℤ O O)
    (hξ : IsUnit (Matrix.of fun i j => ξ i (y j)).det) : (Ideal.span (Set.range y)).IsPrime := by
  have := IsRegularLocalRing.isDomain O
  obtain ⟨ξ', D', h1, h2, -⟩ := exists_connection_dual ξ hξ
    (fun i => (ξ i).toLinearMap.toAddMonoidHom) fun i a m => by simp [mul_comm, add_comm]
  refine ⟨fun h => (maximalIdeal.isMaximal O).ne_top (top_le_iff.1 (h ▸ Ideal.span_le.2 (by
    rintro _ ⟨j, rfl⟩
    exact hy j))), fun {a b} h => or_iff_not_imp_left.2 fun ha => ?_⟩
  simpa using mem_smul_top_of_smul_mem (M := O) hy ξ' h1 D' h2 ha (m := b) (by simpa using h)

/-- A free lattice over a local ring has a basis in each family that spans it, and the rank of its
generic fibre. -/
theorem exists_basis_of_span {O L M W κ : Type*} [CommRing O] [IsLocalRing O] [Field L]
    [Algebra O L] [IsFractionRing O L] [AddCommGroup W] [Module O W] [Module L W]
    [IsScalarTower O L W] {v : M → W} [Module.Free O (Submodule.span O (Set.range v))]
    [Module.Finite O (Submodule.span O (Set.range v))] (hv : Submodule.span L (Set.range v) = ⊤)
    [Fintype κ] [DecidableEq κ] (B : Basis κ L W) :
    finrank L W = finrank O (Submodule.span O (Set.range v)) ∧
      ∃ e : κ → M, B.det (fun i => v (e i)) ≠ 0 ∧
        Submodule.span O (Set.range fun i => v (e i)) = Submodule.span O (Set.range v) := by
  let N := Submodule.span O (Set.range v)
  have hvN (m : M) : v m ∈ N := Submodule.subset_span ⟨m, rfl⟩
  have : Module.FinitePresentation O N := Module.finitePresentation_of_projective O N
  obtain ⟨κ', a, b, hb⟩ := exists_basis_of_span_of_flat (fun m => (⟨v m, hvN m⟩ : N))
    ((Submodule.span_range_subtype_eq_top_iff N hvN).2 rfl)
  have hb' : N.subtype ∘ b = v ∘ a := funext fun i => congrArg Subtype.val (hb i)
  have h1 : Submodule.span O (Set.range (v ∘ a)) = N := by
    rw [← hb', Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  have h2 : LinearIndependent L (v ∘ a) := by
    rw [← LinearIndependent.iff_fractionRing (R := O), ← hb']
    exact b.linearIndependent.map' N.subtype N.ker_subtype
  have h3 : ⊤ ≤ Submodule.span L (Set.range (v ∘ a)) := by
    rw [← hv, Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    exact Submodule.span_le_restrictScalars O L _ (h1.ge (hvN m))
  let σ := (Basis.mk h2 h3).indexEquiv B
  refine ⟨?_, a ∘ σ.symm, ?_, ?_⟩
  · rw [finrank_eq_nat_card_basis (Basis.mk h2 h3), finrank_eq_nat_card_basis b]
  · have h := (B.isUnit_det ((Basis.mk h2 h3).reindex σ)).ne_zero
    rwa [Basis.coe_reindex, Basis.coe_mk] at h
  · exact (congrArg _ (σ.symm.surjective.range_comp (v ∘ a))).trans h1

/-- **Modules with connections near a slice**: if the module is free up to torsion on the slice,
then it has the same rank, and some members of it are a basis near the point `P`, up to torsion.
The endomorphism `T` commutes with the fields; if it vanishes on the slice, then it vanishes. -/
theorem exists_basis_of_slice {C O L E M W κ J : Type*} [CommRing C] (P : Ideal C) [P.IsPrime]
    [CommRing O] [IsRegularLocalRing O] [Algebra ℚ O] [Algebra C O] [IsLocalization.AtPrime O P]
    [Field L] [Algebra O L] [IsFractionRing O L] [CommRing E] [Algebra E O] [Algebra E L]
    [IsScalarTower E O L] [AddCommGroup M] [Module E M] [Module.Finite E M] [AddCommGroup W]
    [Module C W] [Module O W] [Module L W] [Module E W] [IsScalarTower C O W] [IsScalarTower O L W]
    [IsScalarTower E L W] {π : M →ₗ[E] W} (hπ : IsBaseChange L π) {n : ℕ} {y : Fin n → O}
    (hy : ∀ j, y j ∈ maximalIdeal O) (ξ : Fin n → Derivation ℤ O O)
    (hξ : IsUnit (Matrix.of fun i j => ξ i (y j)).det) (η : Fin n → Derivation ℤ E E)
    (hη : ∀ i f, ξ i (algebraMap E O f) = algebraMap E O (η i f)) (F : Fin n → M →+ M)
    (hF : ∀ i (f : E) m, F i (f • m) = η i f • m + f • F i m) [Fintype J] (e : J → O ⊗[E] M)
    (he : ∀ m, ∃ s ∉ Ideal.span (Set.range y), ∃ a : J → O,
      s • (m - ∑ i, a i • e i) ∈ Ideal.span (Set.range y) • (⊤ : Submodule O (O ⊗[E] M)))
    (he' : ∀ s ∉ Ideal.span (Set.range y), ∀ a : J → O,
      s • ∑ i, a i • e i ∈ Ideal.span (Set.range y) • (⊤ : Submodule O (O ⊗[E] M)) →
        ∀ i, a i ∈ Ideal.span (Set.range y)) {S : Set (End E M)}
    (hF' : ∀ T ∈ S, ∀ i m, F i (T m) = T (F i m))
    (hS : ∀ T ∈ S, ∀ m, ∃ s ∉ Ideal.span (Set.range y),
      s • T.baseChange O m ∈ Ideal.span (Set.range y) • (⊤ : Submodule O (O ⊗[E] M)))
    [Fintype κ] [DecidableEq κ] (B : Basis κ L W) :
    finrank L W = Fintype.card J ∧ (∀ T ∈ S, ∀ m, π (T m) = 0) ∧
      ∃ e : κ → M, B.det (fun i => π (e i)) ≠ 0 ∧
        ∀ m, ∃ f ∉ P, f • π m ∈ Submodule.span C (Set.range fun i => π (e i)) := by
  have : IsScalarTower E O W := .of_algebraMap_smul fun f w => by
    rw [← algebraMap_smul L (algebraMap E O f), ← IsScalarTower.algebraMap_apply, algebraMap_smul]
  have hO := TensorProduct.isBaseChange E M O
  choose D hD _ hDT using fun i => exists_connection_baseChange hO (hη i) (F i) (hF i)
  obtain ⟨ξ', D', hξ', hD', hDT'⟩ := exists_connection_dual ξ hξ D hD
  -- the lattice near the point
  let ψ : O ⊗[E] M →ₗ[O] W := hO.lift π
  have hψ (m : M) : ψ (1 ⊗ₜ m) = π m := hO.lift_eq π m
  have hN : LinearMap.range ψ = Submodule.span O (Set.range π) := by
    refine le_antisymm ?_ (Submodule.span_le.2 ?_)
    · rintro _ ⟨m, rfl⟩
      induction m using hO.inductionOn with
      | zero => simp
      | tmul m => exact Submodule.subset_span ⟨m, (hψ m).symm⟩
      | smul a m hm => exact map_smul ψ a m ▸ Submodule.smul_mem _ a hm
      | add m m' hm hm' => exact map_add ψ m m' ▸ add_mem hm hm'
    · rintro _ ⟨m, rfl⟩
      exact ⟨_, hψ m⟩
  have : IsLocalizedModule (nonZeroDivisors O) ψ :=
    (isLocalizedModule_iff_isBaseChange _ L ψ).2 (hO.of_comp (by rwa [hO.lift_comp]))
  have : IsTorsionFree O W := .trans_faithfulSMul O L W
  obtain ⟨h1, h2⟩ := linearIndependent_and_span_eq_top_of_slice hy ξ' hξ' D' hD' e
    (N := LinearMap.range ψ) (π := ψ.rangeRestrict) ψ.surjective_rangeRestrict (fun m hm => by
      obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors O) ψ).1
        (congrArg Subtype.val hm)
      exact ⟨s, nonZeroDivisors.ne_zero s.2, hs⟩) he he'
  have : Module.Free O (LinearMap.range ψ) := .of_basis (Basis.mk h1 h2.ge)
  have hJ : finrank O (LinearMap.range ψ) = Fintype.card J :=
    finrank_eq_card_basis (Basis.mk h1 h2.ge)
  have : Module.Finite O (LinearMap.range ψ) := .range ψ
  rw [hN] at *
  obtain ⟨hr, e, he, he'⟩ := exists_basis_of_span (O := O) (v := π) (L := L) (by
    refine Submodule.eq_top_iff'.2 fun w => ?_
    induction w using hπ.inductionOn with
    | zero => exact zero_mem _
    | tmul m => exact Submodule.subset_span ⟨m, rfl⟩
    | smul c w hw => exact Submodule.smul_mem _ c hw
    | add w w' hw hw' => exact add_mem hw hw') B
  refine ⟨hr.trans hJ, fun T hT m => ?_, e, he, fun m => ?_⟩
  · have := IsRegularLocalRing.isDomain O
    obtain ⟨s, hs, h⟩ := exists_smul_eq_zero_of_slice (isPrime_span_range_of_slice hy ξ hξ) ξ'
      hξ' D' hD' (hDT' (T.baseChange O) fun i => hDT i T _ (fun _ => rfl) (hF' T hT i)) (hS T hT)
      (1 ⊗ₜ m)
    refine (smul_eq_zero.1 (?_ : s • π (T m) = 0)).resolve_left fun h0 => hs (h0 ▸ zero_mem _)
    rw [← hψ, ← map_smul]
    exact (congrArg ψ h).trans (map_zero ψ)
  · obtain ⟨w, hw, f, h⟩ := (IsLocalization.mem_span_iff P.primeCompl).1
      (he'.ge (Submodule.subset_span ⟨m, rfl⟩))
    refine ⟨f, f.2, ?_⟩
    rwa [show π m = _ from h, ← IsScalarTower.smul_assoc, Algebra.smul_def,
      IsLocalization.mk'_spec', map_one, one_smul]

end StatementNotions.GenusOne
