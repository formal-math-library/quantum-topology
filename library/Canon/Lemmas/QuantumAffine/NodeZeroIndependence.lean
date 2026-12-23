import Canon.Lemmas.QuantumAffine.LoopExistence.TopVectors
import Canon.Lemmas.QuantumAffine.TensorCoproduct
import Canon.QuantumGroup.QuantumAffineBorel
import Canon.QuantumGroup.QuantumAffineRepGroup

/-!
# Independence of `e₀` and `f₀` of the path to the highest root

In an algebra at central charge one, such as the quantum loop algebra, with `C` indecomposable of
finite type and `q` generic, the images of `e₀` along any two paths to the highest root differ by a
nonzero scalar,
and so do those of `f₀`: both lie in a weight space of dimension at most one, and they vanish
together.  Consequently the coproduct formulas of a tensor product hold along every path, under
the same identification, and one path suffices to generate the Borel algebra.

## Main statements

* `QuantumGroup.QuantumAffine.exists_map_eZero_eq_smul`, `exists_map_fZero_eq_smul`.
* `QuantumGroup.QuantumAffine.IsTensorAction.of_path`.
* `QuantumGroup.QuantumAffine.IsTensorProduct.forall_path`.
* `QuantumGroup.QuantumAffine.borel_eq_adjoin_of_path`.
-/

open Module QuantumGroup TensorProduct

namespace QuantumAffine

variable {I K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Two vectors of a space of dimension at most one that vanish together are proportional by a
nonzero scalar. -/
theorem exists_units_smul_eq_of_finrank_le_one {S : Submodule K V} [Module.Finite K S] (hS : finrank
    K S ≤ 1)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) (h : x = 0 ↔ y = 0) : ∃ c : Kˣ, y = (c : K) • x := by
  by_cases hx0 : x = 0
  · exact ⟨1, by rw [h.1 hx0, hx0, smul_zero]⟩
  · have hspan := Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).2 hx)
      (by rwa [finrank_span_singleton hx0])
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (hspan.symm ▸ hy)
    have hc : c ≠ 0 := fun hc => hx0 (h.2 (by rw [hc, zero_smul]))
    exact ⟨Units.mk0 c hc, rfl⟩

end QuantumAffine

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

omit [Fintype I] [DecidableEq I] in
/-- Lowering along a path from zero gives zero. -/
theorem foldr_end_zero {V : Type*} [AddCommGroup V] [Module ℂ V] (F : I → End ℂ V) (l : List I) :
    l.foldr (fun i => ⇑(F i)) (0 : V) = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.foldr_cons, ih, map_zero]

/-- All paths to the highest root give the same `k_θ`. -/
theorem kTheta_eq_of_path {l l' : List I} {j j' : I} (h : IsHighestRootPath C l j)
    (h' : IsHighestRootPath C l' j') (s : ℤˣ) : kTheta C q l j s = kTheta C q l' j' s := by
  simp [kTheta, h.2, h'.2]

section Algebra

variable {A : Type*} [Ring A] [Algebra ℂ A] {π : QuantumAffine C q →ₐ[ℂ] A}
  (hπ : π (cHalf C q 1) = 1)
include hπ

omit [DecidableEq I] in
/-- If one `x⁻_{i,1}` acts as zero, so do all of them. -/
theorem forall_map_x_lowering_eq_zero (hind : C.IsIndecomposable)
    (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i)) {i₀ : I} (h : π (x C q (-1) i₀ 1) = 0) (i : I) :
    π (x C q (-1) i 1) = 0 := by
  classical
  have hall : Finset.univ.filter (fun a => π (x C q (-1) a 1) = 0) = Finset.univ := by
    refine hind.2 _ ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩ fun a ha b hb => ?_
    by_contra hab
    refine hb (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
    have hh := adRaise_lowering hπ hq a
    rw [(Finset.mem_filter.1 ha).2, map_zero] at hh
    have hcomm := map_h_commutator_x hπ (-1) a b ⟨1, one_ne_zero⟩ 0
    rw [← hh, zero_mul, mul_zero, sub_zero] at hcomm
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, inv_one, mul_one, one_mul,
      add_zero, neg_mul, neg_smul, zero_eq_neg] at hcomm
    exact (smul_eq_zero.1 hcomm).resolve_left (_root_.QuantumAffine.qInt_ne_zero (hq a) hab)
  exact (Finset.mem_filter.1 (hall.symm ▸ Finset.mem_univ i :)).2

omit [DecidableEq I] in
/-- If one `x⁺_{i,-1}` acts as zero, so do all of them. -/
theorem forall_map_x_raising_eq_zero (hind : C.IsIndecomposable)
    (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i)) {i₀ : I} (h : π (x C q 1 i₀ (-1)) = 0) (i : I) :
    π (x C q 1 i (-1)) = 0 := by
  classical
  have hall : Finset.univ.filter (fun a => π (x C q 1 a (-1)) = 0) = Finset.univ := by
    refine hind.2 _ ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩ fun a ha b hb => ?_
    by_contra hab
    refine hb (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
    have hh := adRaise_raising hπ hq a
    rw [(Finset.mem_filter.1 ha).2, map_zero, zero_eq_neg] at hh
    have hcomm := map_h_commutator_x hπ 1 a b ⟨-1, by decide⟩ 0
    rw [hh, zero_mul, mul_zero, sub_zero] at hcomm
    simp only [Units.val_one, Int.cast_neg, Int.cast_one, inv_neg, inv_one, one_mul, add_zero,
      neg_mul, qInt_neg, neg_neg] at hcomm
    exact (smul_eq_zero.1 hcomm.symm).resolve_left (_root_.QuantumAffine.qInt_ne_zero (hq a) hab)
  exact (Finset.mem_filter.1 (hall.symm ▸ Finset.mem_univ i :)).2

variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
  (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i)) {l l' : List I} {j j' : I}
  (hpath : IsHighestRootPath C l j) (hpath' : IsHighestRootPath C l' j')
include hC hind hq hpath hpath'

/-- **`e₀` does not depend on the path, up to a nonzero scalar.** -/
theorem exists_map_eZero_eq_smul :
    ∃ c : ℂˣ, π (eZero C q l' j') = (c : ℂ) • π (eZero C q l j) := by
  have D := degreeOne_lowering hπ hC hq
  obtain ⟨h1, -, -⟩ := top_lowering hπ hC hind hq hpath
  obtain ⟨h1', -, -⟩ := top_lowering hπ hC hind hq hpath'
  set F : I → End ℂ A := fun i => adLower (π (x C q (-1) i 0)) (kImage π i)
  set X : I → A := fun i => π (x C q (-1) i 1)
  have hθ : pathSum l j = pathSum l' j' := hpath.2.trans hpath'.2.symm
  obtain ⟨c, hc⟩ : ∃ c : ℂˣ,
      l'.foldr (fun i => ⇑(F i)) (X j') = (c : ℂ) • l.foldr (fun i => ⇑(F i)) (X j) := by
    by_cases hX : ∀ i, X i ≠ 0
    · obtain ⟨hm, hne, -⟩ := D.foldr_F hC hX j l hpath.1
      obtain ⟨hm', hne', -⟩ := D.foldr_F hC hX j' l' hpath'.1
      rw [← hθ] at hm'
      refine exists_units_smul_eq_of_finrank_le_one ?_ hm hm' (iff_of_false hne hne')
      refine (D.finrank_part_le_one hC (fun x => ?_) (fun h0 => ?_) fun h0 => ?_).2
      · simp only [pathSum]
        split_ifs <;> positivity
      · have := congrFun h0 j
        simp [pathSum] at this
        omega
      · exact hne ((Submodule.eq_bot_iff _).1 h0 _ hm)
    · push Not at hX
      obtain ⟨i₀, h0⟩ := hX
      have hz : ∀ i, X i = 0 := forall_map_x_lowering_eq_zero hπ hind hq h0
      exact ⟨1, by rw [hz, hz, foldr_end_zero, foldr_end_zero, smul_zero]⟩
  refine ⟨c, ?_⟩
  have hK : kTheta C q l j 1 * kTheta C q l j (-1) = 1 := by
    rw [kTheta_one, kTheta_neg_one, kWeight_mul_neg]
  rw [← mul_one (eZero C q l' j'), ← mul_one (eZero C q l j), ← hK, ← mul_assoc, ← mul_assoc,
    map_mul, map_mul π (eZero C q l j * _), kTheta_eq_of_path hpath hpath' 1, h1', hc,
    ← kTheta_eq_of_path hpath hpath' 1, h1, smul_mul_assoc]

/-- **`f₀` does not depend on the path, up to a nonzero scalar.** -/
theorem exists_map_fZero_eq_smul :
    ∃ c : ℂˣ, π (fZero C q l' j') = (c : ℂ) • π (fZero C q l j) := by
  have D := degreeOne_raising hπ hC hq
  obtain ⟨h1, -, -⟩ := top_raising hπ hC hind hq hpath
  obtain ⟨h1', -, -⟩ := top_raising hπ hC hind hq hpath'
  set F : I → End ℂ A := fun i => adLower (π (x C q 1 i 0)) (kImage π i)⁻¹
  set X : I → A := fun i => π (x C q 1 i (-1))
  have hθ : pathSum l j = pathSum l' j' := hpath.2.trans hpath'.2.symm
  obtain ⟨c, hc⟩ : ∃ c : ℂˣ,
      l'.foldr (fun i => ⇑(F i)) (X j') = (c : ℂ) • l.foldr (fun i => ⇑(F i)) (X j) := by
    by_cases hX : ∀ i, X i ≠ 0
    · obtain ⟨hm, hne, -⟩ := D.foldr_F hC hX j l hpath.1
      obtain ⟨hm', hne', -⟩ := D.foldr_F hC hX j' l' hpath'.1
      rw [← hθ] at hm'
      refine exists_units_smul_eq_of_finrank_le_one ?_ hm hm' (iff_of_false hne hne')
      refine (D.finrank_part_le_one hC (fun x => ?_) (fun h0 => ?_) fun h0 => ?_).2
      · simp only [pathSum]
        split_ifs <;> positivity
      · have := congrFun h0 j
        simp [pathSum] at this
        omega
      · exact hne ((Submodule.eq_bot_iff _).1 h0 _ hm)
    · push Not at hX
      obtain ⟨i₀, h0⟩ := hX
      have hz : ∀ i, X i = 0 := forall_map_x_raising_eq_zero hπ hind hq h0
      exact ⟨1, by rw [hz, hz, foldr_end_zero, foldr_end_zero, smul_zero]⟩
  refine ⟨c, ?_⟩
  have hK : kTheta C q l j 1 * kTheta C q l j (-1) = 1 := by
    rw [kTheta_one, kTheta_neg_one, kWeight_mul_neg]
  rw [← one_mul (fZero C q l' j'), ← one_mul (fZero C q l j), ← hK, mul_assoc, mul_assoc,
    map_mul, map_mul π _ (kTheta C q l j (-1) * fZero C q l j),
    kTheta_eq_of_path hpath hpath' (-1), h1', hc, ← kTheta_eq_of_path hpath hpath' (-1), h1,
    mul_smul_comm]

end Algebra

section Tensor

variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i))
include hC hind hq

/-- **The coproduct of `e₀` and `f₀` has the same shape along every path.** -/
theorem IsTensorAction.of_path {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [Module (QuantumAffine C q) V] [IsScalarTower ℂ (QuantumAffine C q) V] [AddCommGroup W]
    [Module ℂ W] [Module (QuantumAffine C q) W] [IsScalarTower ℂ (QuantumAffine C q) W]
    {ρ : QuantumAffine C q →ₐ[ℂ] End ℂ (V ⊗[ℂ] W)} {l l' : List I} {j j' : I}
    (H : IsTensorAction C q ρ l j) (hpath' : IsHighestRootPath C l' j') :
    IsTensorAction C q ρ l' j' := by
  obtain ⟨c, hc⟩ := exists_map_eZero_eq_smul H.tripleHom_cHalf hC hind hq H.path hpath'
  obtain ⟨d, hd⟩ := exists_map_fZero_eq_smul H.tripleHom_cHalf hC hind hq H.path hpath'
  refine { H with path := hpath', eZero := ?_, fZero := ?_ }
  · rw [← kTheta_eq_of_path H.path hpath' (-1),
      show ρ (QuantumAffine.eZero C q l' j') = _ from congrArg (fun z => z.2.2) hc,
      show Algebra.lsmul ℂ ℂ V (QuantumAffine.eZero C q l' j') = _ from congrArg (fun z => z.1) hc,
      show Algebra.lsmul ℂ ℂ W (QuantumAffine.eZero C q l' j') = _ from
        congrArg (fun z => z.2.1) hc]
    simp [tripleHom, H.eZero, smul_add]
  · rw [← kTheta_eq_of_path H.path hpath' 1,
      show ρ (QuantumAffine.fZero C q l' j') = _ from congrArg (fun z => z.2.2) hd,
      show Algebra.lsmul ℂ ℂ V (QuantumAffine.fZero C q l' j') = _ from congrArg (fun z => z.1) hd,
      show Algebra.lsmul ℂ ℂ W (QuantumAffine.fZero C q l' j') = _ from
        congrArg (fun z => z.2.1) hd]
    simp [tripleHom, H.fZero, smul_add]

/-- **The path in a tensor product is harmless**: the formulas of `e₀` and `f₀` hold along every
path to the highest root, under one identification. -/
theorem IsTensorProduct.forall_path {V W T : TypeOneModule C q}
    (H : IsTensorProduct C q V W T) :
    ∃ φ : V ⊗[ℂ] W ≃ₗ[ℂ] T, ∀ (l : List I) (j : I), IsHighestRootPath C l j →
      ∀ (v : V) (w : W),
        (∀ i, x C q 1 i 0 • φ (v ⊗ₜ w) =
          φ ((x C q 1 i 0 • v) ⊗ₜ (k C q 1 i • w) + v ⊗ₜ (x C q 1 i 0 • w))) ∧
        (∀ i, x C q (-1) i 0 • φ (v ⊗ₜ w) =
          φ ((x C q (-1) i 0 • v) ⊗ₜ w + (k C q (-1) i • v) ⊗ₜ (x C q (-1) i 0 • w))) ∧
        (∀ s i, k C q s i • φ (v ⊗ₜ w) = φ ((k C q s i • v) ⊗ₜ (k C q s i • w))) ∧
        eZero C q l j • φ (v ⊗ₜ w) =
          φ ((eZero C q l j • v) ⊗ₜ (kTheta C q l j (-1) • w) + v ⊗ₜ (eZero C q l j • w)) ∧
        fZero C q l j • φ (v ⊗ₜ w) =
          φ ((fZero C q l j • v) ⊗ₜ w + (kTheta C q l j 1 • v) ⊗ₜ (fZero C q l j • w)) := by
  obtain ⟨l₀, j₀, hpath, φ, hφ⟩ := H
  refine ⟨φ, fun l j hpath' v w => ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hφ v w
  refine ⟨h₁, h₂, h₃, ?_, ?_⟩
  all_goals
    let π : QuantumAffine C q →ₐ[ℂ] End ℂ V × End ℂ W × End ℂ T :=
      (Algebra.lsmul ℂ ℂ V).prod ((Algebra.lsmul ℂ ℂ W).prod (Algebra.lsmul ℂ ℂ T))
    have hπ : π (cHalf C q 1) = 1 := Prod.ext (LinearMap.ext V.typeOne.1)
      (Prod.ext (LinearMap.ext W.typeOne.1) (LinearMap.ext T.typeOne.1))
  · obtain ⟨c, hc⟩ := exists_map_eZero_eq_smul hπ hC hind hq hpath hpath'
    have hV : ∀ x : V, eZero C q l j • x = (c : ℂ) • (eZero C q l₀ j₀ • x) := fun x =>
      LinearMap.congr_fun (congrArg Prod.fst hc) x
    have hW : ∀ x : W, eZero C q l j • x = (c : ℂ) • (eZero C q l₀ j₀ • x) := fun x =>
      LinearMap.congr_fun (congrArg (fun z => z.2.1) hc) x
    have hT : ∀ x : T, eZero C q l j • x = (c : ℂ) • (eZero C q l₀ j₀ • x) := fun x =>
      LinearMap.congr_fun (congrArg (fun z => z.2.2) hc) x
    rw [hT, hV, hW, h₄, ← map_smul, smul_add, TensorProduct.smul_tmul', ← TensorProduct.tmul_smul,
      kTheta_eq_of_path hpath' hpath]
  · obtain ⟨c, hc⟩ := exists_map_fZero_eq_smul hπ hC hind hq hpath hpath'
    have hV : ∀ x : V, fZero C q l j • x = (c : ℂ) • (fZero C q l₀ j₀ • x) := fun x =>
      LinearMap.congr_fun (congrArg Prod.fst hc) x
    have hW : ∀ x : W, fZero C q l j • x = (c : ℂ) • (fZero C q l₀ j₀ • x) := fun x =>
      LinearMap.congr_fun (congrArg (fun z => z.2.1) hc) x
    have hT : ∀ x : T, fZero C q l j • x = (c : ℂ) • (fZero C q l₀ j₀ • x) := fun x =>
      LinearMap.congr_fun (congrArg (fun z => z.2.2) hc) x
    rw [hT, hV, hW, h₅, ← map_smul, smul_add, TensorProduct.smul_tmul', ← TensorProduct.tmul_smul,
      kTheta_eq_of_path hpath' hpath]

end Tensor

section Loop

variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i))
  {l l' : List I} {j j' : I} (hpath : IsHighestRootPath C l j)
  (hpath' : IsHighestRootPath C l' j')
include hC hind hq hpath hpath'

/-- **`e₀` of the quantum loop algebra does not depend on the path, up to a nonzero scalar.** -/
theorem exists_toLoop_eZero_eq_smul :
    ∃ c : ℂˣ, toLoop C q (eZero C q l' j') = (c : ℂ) • toLoop C q (eZero C q l j) :=
  exists_map_eZero_eq_smul ((RingQuot.mkAlgHom_rel ℂ (s := LoopRel C q) ⟨rfl, rfl⟩).trans
    (map_one _)) hC hind hq hpath hpath'

/-- **`f₀` of the quantum loop algebra does not depend on the path, up to a nonzero scalar.** -/
theorem exists_toLoop_fZero_eq_smul :
    ∃ c : ℂˣ, toLoop C q (fZero C q l' j') = (c : ℂ) • toLoop C q (fZero C q l j) :=
  exists_map_fZero_eq_smul ((RingQuot.mkAlgHom_rel ℂ (s := LoopRel C q) ⟨rfl, rfl⟩).trans
    (map_one _)) hC hind hq hpath hpath'

omit hpath' in
/-- **One path gives the Borel algebra**: `U_q(𝔟)` is generated by the `k_i^{±1}`, the `e_i` and
`e₀` along any one path to the highest root. -/
theorem borel_eq_adjoin_of_path :
    borel C q = Algebra.adjoin ℂ ({a | (∃ s i, a = toLoop C q (k C q s i)) ∨
      (∃ i, a = toLoop C q (x C q 1 i 0))} ∪ {toLoop C q (eZero C q l j)}) := by
  refine le_antisymm (Algebra.adjoin_le fun a ha => ?_) (Algebra.adjoin_le fun a ha => ?_)
  · rcases ha with h | h | ⟨l', j', hpath', rfl⟩
    · exact Algebra.subset_adjoin (Or.inl (Or.inl h))
    · exact Algebra.subset_adjoin (Or.inl (Or.inr h))
    · obtain ⟨c, hc⟩ := exists_toLoop_eZero_eq_smul hC hind hq hpath hpath'
      rw [hc, Algebra.smul_def]
      exact mul_mem (Subalgebra.algebraMap_mem _ _)
        (Algebra.subset_adjoin (Set.mem_union_right _ rfl))
  · refine Algebra.subset_adjoin ?_
    rcases ha with (h | h) | rfl
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨l, j, hpath, rfl⟩)

end Loop

end QuantumGroup.QuantumAffine
