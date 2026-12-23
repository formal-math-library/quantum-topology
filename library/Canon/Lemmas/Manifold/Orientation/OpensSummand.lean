/-
The summands of a disjoint union of manifolds, as open subsets with the restricted orientation.
-/
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Manifold.Orientation.Sum
import Canon.Manifold.OrientedDiffeomorphic
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# The summands of a disjoint union as open subsets

The image of `M` in the disjoint union `M ⊕ M'` of two manifolds is an open subset, and with
its structure of an open subset it is diffeomorphic to `M`; the diffeomorphism carries an
orientation `o` of `M` to the restriction of `o.sum o'`.  The same holds for `M'`.

## Main definitions

* `Manifold.opensRangeInl M M'`, `Manifold.opensRangeInr M M'`: the two summands, as open
  subsets of `M ⊕ M'`.
* `Manifold.diffeomorphOpensRangeInl I M M'`, `Manifold.diffeomorphOpensRangeInr I M M'`:
  the smooth diffeomorphisms from `M` and from `M'` onto them.

## Main results

* `Manifold.Orientation.Preserves.of_subtype_val_comp`: a map to an open subset preserves
  orientation for the restricted orientation when its composition with the inclusion does.
* `Manifold.Orientation.diffeomorphic_restrictOpens_opensRangeInl`,
  `Manifold.Orientation.diffeomorphic_restrictOpens_opensRangeInr`: a summand with its
  orientation is diffeomorphic, as an oriented manifold, to the corresponding open subset of
  the disjoint union with the restricted orientation.
-/

open scoped Manifold Topology ContDiff
open Module

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]

/-- A differentiable map `f` to an open subset `U` of `M` preserves orientation, for the
restriction to `U` of an orientation of `M`, when its composition with the inclusion of `U`
preserves orientation. -/
theorem Orientation.Preserves.of_subtype_val_comp [IsManifold I 1 M] [IsManifold I 1 N]
    {oN : Orientation I N} {o : Orientation I M} {U : TopologicalSpace.Opens M} {f : N → U}
    (hf : MDifferentiable I I f) (h : oN.Preserves o (Subtype.val ∘ f)) :
    oN.Preserves (o.restrictOpens U) f := by
  rw [Orientation.preserves_iff] at h ⊢
  intro x
  obtain ⟨A, hA, hAo⟩ := h x
  refine ⟨A, fun v => ?_, hAo⟩
  have hval : MDifferentiableAt I I (Subtype.val : U → M) (f x) :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have hc : mfderiv I I (Subtype.val ∘ f) x = mfderiv I I f x := by
    rw [mfderiv_comp x hval (hf x), mfderiv_opens_subtype_val]
    exact ContinuousLinearMap.id_comp _
  exact (hA v).trans (congrArg (fun L => L v) hc)

variable (M M') in
/-- The left summand of the disjoint union `M ⊕ M'`, as an open subset. -/
def opensRangeInl : TopologicalSpace.Opens (M ⊕ M') :=
  ⟨Set.range Sum.inl, isOpen_range_inl⟩

variable (M M') in
/-- The right summand of the disjoint union `M ⊕ M'`, as an open subset. -/
def opensRangeInr : TopologicalSpace.Opens (M ⊕ M') :=
  ⟨Set.range Sum.inr, isOpen_range_inr⟩

/-- As a set, `opensRangeInl M M'` is the range of `Sum.inl`. -/
@[simp]
theorem coe_opensRangeInl : (opensRangeInl M M' : Set (M ⊕ M')) = Set.range Sum.inl := rfl

/-- As a set, `opensRangeInr M M'` is the range of `Sum.inr`. -/
@[simp]
theorem coe_opensRangeInr : (opensRangeInr M M' : Set (M ⊕ M')) = Set.range Sum.inr := rfl

/-- The map from the left summand of `M ⊕ M'`, an open subset, back to `M` is smooth. -/
theorem contMDiff_choose_opensRangeInl (n : WithTop ℕ∞) :
    ContMDiff I I n (fun y : ↥(opensRangeInl M M') => Classical.choose y.2) := fun y₀ => by
  have h : (fun y : ↥(opensRangeInl M M') => Classical.choose y.2) =
      (Sum.elim id fun _ : M' => Classical.choose y₀.2) ∘ Subtype.val := by
    funext y
    exact congrArg (Sum.elim id fun _ : M' => Classical.choose y₀.2)
      (Classical.choose_spec y.2)
  rw [h]
  exact ((ContMDiff.sumElim contMDiff_id contMDiff_const).comp contMDiff_subtype_val) y₀

/-- The map from the right summand of `M ⊕ M'`, an open subset, back to `M'` is smooth. -/
theorem contMDiff_choose_opensRangeInr (n : WithTop ℕ∞) :
    ContMDiff I I n (fun y : ↥(opensRangeInr M M') => Classical.choose y.2) := fun y₀ => by
  have h : (fun y : ↥(opensRangeInr M M') => Classical.choose y.2) =
      (Sum.elim (fun _ : M => Classical.choose y₀.2) id) ∘ Subtype.val := by
    funext y
    exact congrArg (Sum.elim (fun _ : M => Classical.choose y₀.2) id)
      (Classical.choose_spec y.2)
  rw [h]
  exact ((ContMDiff.sumElim contMDiff_const contMDiff_id).comp contMDiff_subtype_val) y₀

variable (I M M') in
/-- The diffeomorphism from a manifold `M` onto the left summand of `M ⊕ M'`, an open subset of
the disjoint union. -/
noncomputable def diffeomorphOpensRangeInl :
    M ≃ₘ^∞⟮I, I⟯ ↥(opensRangeInl M M') where
  toFun x := ⟨Sum.inl x, Set.mem_range_self x⟩
  invFun y := Classical.choose y.2
  left_inv x := Sum.inl_injective
    (Classical.choose_spec (⟨Sum.inl x, Set.mem_range_self x⟩ : ↥(opensRangeInl M M')).2)
  right_inv y := Subtype.ext (Classical.choose_spec y.2)
  contMDiff_toFun :=
    (ContMDiff.subtypeVal_comp_iff (I := I) (I' := I) (opensRangeInl M M')
      (fun x : M => (⟨Sum.inl x, Set.mem_range_self x⟩ : ↥(opensRangeInl M M')))).1
      ContMDiff.inl
  contMDiff_invFun := contMDiff_choose_opensRangeInl ∞

variable (I M M') in
/-- The diffeomorphism from a manifold `M'` onto the right summand of `M ⊕ M'`, an open subset
of the disjoint union. -/
noncomputable def diffeomorphOpensRangeInr :
    M' ≃ₘ^∞⟮I, I⟯ ↥(opensRangeInr M M') where
  toFun x := ⟨Sum.inr x, Set.mem_range_self x⟩
  invFun y := Classical.choose y.2
  left_inv x := Sum.inr_injective
    (Classical.choose_spec (⟨Sum.inr x, Set.mem_range_self x⟩ : ↥(opensRangeInr M M')).2)
  right_inv y := Subtype.ext (Classical.choose_spec y.2)
  contMDiff_toFun :=
    (ContMDiff.subtypeVal_comp_iff (I := I) (I' := I) (opensRangeInr M M')
      (fun x : M' => (⟨Sum.inr x, Set.mem_range_self x⟩ : ↥(opensRangeInr M M')))).1
      ContMDiff.inr
  contMDiff_invFun := contMDiff_choose_opensRangeInr ∞

variable [IsManifold I ∞ M] [IsManifold I ∞ M']

/-- The diffeomorphism from `M` onto the left summand of `M ⊕ M'` carries an orientation `o` of
`M` to the restriction of `o.sum o'`. -/
theorem Orientation.preserves_diffeomorphOpensRangeInl (o : Orientation I M)
    (o' : Orientation I M') :
    o.Preserves ((o.sum o').restrictOpens (opensRangeInl M M'))
      (diffeomorphOpensRangeInl I M M') :=
  Orientation.Preserves.of_subtype_val_comp
    ((diffeomorphOpensRangeInl I M M').contMDiff.mdifferentiable (by simp))
    (Orientation.preserves_inl o o')

/-- The diffeomorphism from `M'` onto the right summand of `M ⊕ M'` carries an orientation `o'`
of `M'` to the restriction of `o.sum o'`. -/
theorem Orientation.preserves_diffeomorphOpensRangeInr (o : Orientation I M)
    (o' : Orientation I M') :
    o'.Preserves ((o.sum o').restrictOpens (opensRangeInr M M'))
      (diffeomorphOpensRangeInr I M M') :=
  Orientation.Preserves.of_subtype_val_comp
    ((diffeomorphOpensRangeInr I M M').contMDiff.mdifferentiable (by simp))
    (Orientation.preserves_inr o o')

/-- A manifold `M` with an orientation `o` is diffeomorphic, as an oriented manifold, to the
left summand of `M ⊕ M'` with the restriction of `o.sum o'`. -/
theorem Orientation.diffeomorphic_restrictOpens_opensRangeInl (o : Orientation I M)
    (o' : Orientation I M') :
    o.Diffeomorphic ((o.sum o').restrictOpens (opensRangeInl M M')) :=
  ⟨diffeomorphOpensRangeInl I M M', o.preserves_diffeomorphOpensRangeInl o'⟩

/-- A manifold `M'` with an orientation `o'` is diffeomorphic, as an oriented manifold, to the
right summand of `M ⊕ M'` with the restriction of `o.sum o'`. -/
theorem Orientation.diffeomorphic_restrictOpens_opensRangeInr (o : Orientation I M)
    (o' : Orientation I M') :
    o'.Diffeomorphic ((o.sum o').restrictOpens (opensRangeInr M M')) :=
  ⟨diffeomorphOpensRangeInr I M M', o.preserves_diffeomorphOpensRangeInr o'⟩

end Manifold
