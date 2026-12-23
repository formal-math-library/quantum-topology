import Canon.Lemmas.LanglandsStatement.Satake.WeightSlots
import Canon.Lemmas.LanglandsStatement.WeightParity
import Canon.Lemmas.SatakeCategory.DualGroup.HighestWeightObjects

/-!
# Irreducible representations that separate coweights

Finitely many coweights of a reductive group take different values at some dominant weight `w`.  On
the weights of the irreducible representation with highest weight `w` a dominant coweight has its
largest value at `w`.  So one representation tells the given dominant coweights apart.

## Main results

* `SatakeTheory.MainEquivalence.exists_forall_ne_zero`: an element off finitely many hyperplanes.
* `SatakeTheory.MainEquivalence.exists_isDominantWeight_injOn`: the weight.
* `SatakeTheory.MainEquivalence.exists_isDominantWeight_pos`: weights where a coweight is positive.
* `SatakeTheory.MainEquivalence.exists_highestWeightFrame`: the representation.
-/

noncomputable section

universe u

open HopfAlgebra

namespace SatakeTheory.MainEquivalence

/-- Finitely many non-zero additive functions on a commutative monoid have a common place where none
of them vanishes. -/
theorem exists_forall_ne_zero {M : Type*} [AddCommMonoid M] (D : Finset (M →+ ℤ))
    (hD : ∀ d ∈ D, d ≠ 0) : ∃ x, ∀ d ∈ D, d x ≠ 0 := by
  classical
  induction D using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert d D _ ih =>
    obtain ⟨x, hx⟩ := ih fun e he => hD e (Finset.mem_insert_of_mem he)
    by_cases hdx : d x = 0
    swap
    · exact ⟨x, (Finset.forall_mem_insert _ _ _).2 ⟨hdx, hx⟩⟩
    obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 (hD d (Finset.mem_insert_self _ _))
    have hfin : {t : ℕ | ∃ e ∈ D, (t : ℤ) * e x + e y = 0}.Finite := by
      refine (Set.Finite.biUnion D.finite_toSet (t := fun e => {t : ℕ | (t : ℤ) * e x + e y = 0})
        fun e he => Set.Subsingleton.finite fun s hs t ht => ?_).subset fun t ht => by
          simpa using ht
      have h : ((s : ℤ) - t) * e x = 0 := by
        have hs : (s : ℤ) * e x + e y = 0 := hs
        have ht : (t : ℤ) * e x + e y = 0 := ht
        linear_combination hs - ht
      exact_mod_cast sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right (hx e he))
    obtain ⟨t, ht⟩ := hfin.exists_notMem
    refine ⟨t • x + y, (Finset.forall_mem_insert _ _ _).2 ⟨by simpa [hdx] using hy, fun e he h =>
      ht ⟨e, he, by simpa using h⟩⟩⟩

section Weights

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {R : RootDatum ι X Y} [Finite ι]
  (b : R.Base)

/-- Each weight becomes dominant when a large multiple of the sum of the positive roots is added. -/
theorem exists_forall_coroot_nonneg (x : X) : ∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ i ∈ b.support,
    0 ≤ R.coroot' i (t • (∑ᶠ (l) (_ : b.flip.IsPos l), R.root l) + x) := by
  refine ⟨∑ i ∈ b.support, (R.coroot' i x).natAbs, fun t ht i hi => ?_⟩
  have h₁ := Finset.single_le_sum (f := fun i => (R.coroot' i x).natAbs) (fun _ _ => Nat.zero_le _)
    hi
  have h₂ : R.coroot' i (∑ᶠ (l) (_ : b.flip.IsPos l), R.root l) = 2 :=
    b.flip.toLinearMap_simpleRoot_sum_posCoroot hi
  rw [map_add, map_nsmul, h₂, nsmul_eq_mul]
  lia

/-- **A dominant coweight is positive at a dominant weight**, if it is not zero. -/
theorem exists_dominant_pos [R.IsReduced] {l : X →+ ℤ} (hl : ∀ i, b.IsPos i → 0 ≤ l (R.root i))
    (h : l ≠ 0) : ∃ w : X, (∀ i ∈ b.support, 0 ≤ R.coroot' i w) ∧ 0 < l w := by
  obtain ⟨x, hx⟩ : ∃ x, 0 < l x := by
    obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 h
    rcases lt_or_gt_of_ne hx with h | h
    · exact ⟨-x, (map_neg l x).symm ▸ neg_pos.2 h⟩
    · exact ⟨x, h⟩
  obtain ⟨t, ht⟩ := exists_forall_coroot_nonneg b x
  refine ⟨_, ht t le_rfl, ?_⟩
  rw [map_add, map_nsmul]
  refine add_pos_of_nonneg_of_pos (nsmul_nonneg ?_ t) hx
  exact finsum_mem_induction (fun w => 0 ≤ l w) (map_zero l).ge
    (fun _ _ h h' => (map_add l _ _).symm ▸ add_nonneg h h') fun i hi =>
      hl i ((b.isPos_flip_iff i).1 hi)

/-- **Finitely many coweights take different values at a dominant weight.** -/
theorem exists_dominant_injOn (N : Finset (X →+ ℤ)) :
    ∃ w : X, (∀ i ∈ b.support, 0 ≤ R.coroot' i w) ∧ Set.InjOn (fun l : X →+ ℤ => l w) N := by
  classical
  let M : AddSubmonoid X :=
    { carrier := {w | ∀ i ∈ b.support, 0 ≤ R.coroot' i w}
      add_mem' := fun h h' i hi => by
        rw [map_add]
        exact add_nonneg (h i hi) (h' i hi)
      zero_mem' := fun i _ => (map_zero _).ge }
  have hgen (d : X →+ ℤ) (h : d.comp M.subtype = 0) : d = 0 := by
    refine AddMonoidHom.ext fun x => ?_
    obtain ⟨t, ht⟩ := exists_forall_coroot_nonneg b x
    have h₁ := DFunLike.congr_fun h ⟨_, ht t le_rfl⟩
    have h₂ := DFunLike.congr_fun h ⟨_, ht (t + 1) t.le_succ⟩
    simp only [AddMonoidHom.comp_apply, AddSubmonoid.coe_subtype, map_add, map_nsmul, nsmul_eq_mul,
      AddMonoidHom.zero_apply, Nat.cast_add, Nat.cast_one] at h₁ h₂
    exact (by linear_combination ((t : ℤ) + 1) * h₁ - t * h₂ : d x = 0)
  obtain ⟨w, hw⟩ := exists_forall_ne_zero
    (((N ×ˢ N).filter fun p => p.1 ≠ p.2).image fun p => (p.1 - p.2).comp M.subtype) (by
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, forall_exists_index,
        and_imp, Prod.forall]
      rintro _ l l' - - hne rfl h
      exact hne (sub_eq_zero.1 (hgen _ h)))
  refine ⟨w, w.2, fun l hl l' hl' h => ?_⟩
  by_contra hne
  exact hw _ (Finset.mem_image_of_mem (fun p : (X →+ ℤ) × (X →+ ℤ) => (p.1 - p.2).comp M.subtype)
    (a := (l, l')) (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hl, hl'⟩, hne⟩)) (sub_eq_zero.2 h)

end Weights

/-- A representation has a basis of weight vectors; the weights of this basis are all weights. -/
theorem exists_weightFrame_coeff {k H X : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
    [AddCommGroup X] (T : H →ₐc[k] AddMonoidAlgebra k X) (V : FDComod k H) :
    ∃ (n : ℕ) (c : Fin n → Fin n → H) (_ : FDComod.IsComatrix (k := k) c)
      (F : FDComod.WeightFrame T c), Set.range F.weight = {χ | FDComod.weightSpace T V χ ≠ ⊥} := by
  classical
  have hint := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (FDComod.iSupIndep_weightSpace T V) (FDComod.iSup_weightSpace T V)
  let b₀ := hint.collectedBasis fun χ => Module.finBasis k _
  have := Module.Finite.finite_basis b₀
  have := Fintype.ofFinite (Σ χ, Fin (Module.finrank k (FDComod.weightSpace T V χ)))
  let e := Fintype.equivFin (Σ χ, Fin (Module.finrank k (FDComod.weightSpace T V χ)))
  let b := b₀.reindex e
  refine ⟨_, FDComod.coeff V b, FDComod.isComatrix_coeff V b,
    ⟨1, 1, fun i => (e.symm i).1, one_mul 1, one_mul 1, fun i j => ?_⟩, Set.ext fun χ => ?_⟩
  · have hmem : b j ∈ FDComod.weightSpace T V (e.symm j).1 := by
      rw [Module.Basis.reindex_apply]
      exact hint.collectedBasis_mem _ (e.symm j)
    rw [FDComod.mem_weightSpace, FDComod.coact_basis V b] at hmem
    have h := congrArg (FDComod.coordTensor b (AddMonoidAlgebra k X) i) hmem
    simp only [map_sum, LinearMap.lTensor_tmul, FDComod.coordTensor_basis_tmul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true] at h
    have e₁ : ∑ p, ∑ q, ((1 : Matrix _ _ k) i p * (1 : Matrix _ _ k) q j) • FDComod.coeff V b p q =
        FDComod.coeff V b i j := by
      simp [Matrix.one_apply]
    rw [e₁]
    change T.toCoalgHom (FDComod.coeff V b i j) = _
    split_ifs with hij
    · subst hij
      simpa using h
    · simpa [hij] using h
  · rw [Set.mem_ofPred_eq, ← Submodule.one_le_finrank_iff]
    refine ⟨?_, fun h => ⟨e ⟨χ, ⟨0, h⟩⟩, by simp⟩⟩
    rintro ⟨i, rfl⟩
    exact (Nat.zero_le _).trans_lt (e.symm i).2.2

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hH : IsReductive k H) (P : BorelTorus k H X)

include hH

/-- **A representation for each dominant weight** `w`: on its weights dominant coweights have their
largest values at `w`. -/
theorem exists_highestWeightFrame {w : X} (hw : P.IsDominantWeight w) :
    ∃ (n : ℕ) (c : Fin n → Fin n → H) (_ : FDComod.IsComatrix (k := k) c)
      (F : FDComod.WeightFrame P.torus c),
        ∀ l : X →+ ℤ, P.IsDominant l → ∀ m, (∀ a, l (F.weight a) ≤ m) ↔ l w ≤ m := by
  have : Algebra.Smooth k H := hH.1
  obtain ⟨ι, _, R, -, _, ⟨G⟩⟩ := hH.exists_rootDecomposition P.torus_surjective fun _ hξ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus
      hH hξ
  have := Fintype.ofFinite ι
  obtain ⟨b, T, -, hpos, hT⟩ := G.exists_triangularFrame_borelLie
  obtain ⟨V, hV, hVw⟩ := BorelTorus.exists_simple_isHighestWeight G hw
  obtain ⟨x, hx, hx0⟩ := (BorelTorus.isHighestWeight_iff hT).1 hVw
  obtain ⟨n, c, hc, F, hF⟩ := exists_weightFrame_coeff P.torus V
  refine ⟨n, c, hc, F, fun l hl m => ⟨fun h => ?_, fun h a => ?_⟩⟩
  · obtain ⟨a, rfl⟩ : w ∈ Set.range F.weight := hF ▸ (Submodule.ne_bot_iff _).2 ⟨x, hx.mem, hx0⟩
    exact h a
  · have h₁ : F.weight a ∈ {χ | FDComod.weightSpace P.torus V χ ≠ ⊥} := hF ▸ ⟨a, rfl⟩
    have h₂ := (TriangularFrame.simple_iff_isSimple (F := T).1 hV).sub_mem_closure hx hx0 h₁
    have h₃ : 0 ≤ l (w - F.weight a) := (AddSubmonoid.closure_le.2 (by
      rintro _ ⟨i, hi, rfl⟩
      exact hl _ (hpos ▸ ⟨i, b.isPos_of_mem_support hi, rfl⟩)) :
        AddSubmonoid.closure (R.root '' b.support) ≤ (AddSubmonoid.nonneg ℤ).comap l) h₂
    rw [map_sub] at h₃
    lia

private theorem exists_base_aux :
    ∃ (ι : Type u) (_ : Finite ι) (R : RootDatum ι X (Module.Dual ℤ X)) (_ : R.IsReduced)
      (b : R.Base), P.positiveRoots = R.root '' {i | b.IsPos i} ∧
        ∀ {w}, P.IsDominantWeight w ↔ ∀ i ∈ b.support, 0 ≤ R.coroot' i w := by
  have : Algebra.Smooth k H := hH.1
  obtain ⟨ι, _, R, -, _, ⟨G⟩⟩ := hH.exists_rootDecomposition P.torus_surjective fun _ hξ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus
      hH hξ
  obtain ⟨b, -, hb, hpos, -⟩ := G.exists_triangularFrame_borelLie
  exact ⟨ι, inferInstance, R, inferInstance, b, hpos, BorelTorus.isDominantWeight_iff hb hpos⟩

/-- **Finitely many coweights take different values at a dominant weight.** -/
theorem exists_isDominantWeight_injOn (N : Finset (X →+ ℤ)) :
    ∃ w, P.IsDominantWeight w ∧ Set.InjOn (fun l : X →+ ℤ => l w) N := by
  obtain ⟨ι, _, R, _, b, -, hb⟩ := exists_base_aux hH P
  exact (exists_dominant_injOn b N).imp fun w => And.imp_left hb.2

/-- **A dominant coweight is positive at a dominant weight**, if it is not zero. -/
theorem exists_isDominantWeight_pos {l : X →+ ℤ} (hl : P.IsDominant l) (h : l ≠ 0) :
    ∃ w, P.IsDominantWeight w ∧ 0 < l w := by
  obtain ⟨ι, _, R, _, b, hpos, hb⟩ := exists_base_aux hH P
  exact (exists_dominant_pos b (fun i hi => hl _ (hpos ▸ ⟨i, hi, rfl⟩)) h).imp fun w =>
    And.imp_left hb.2

end SatakeTheory.MainEquivalence

end
