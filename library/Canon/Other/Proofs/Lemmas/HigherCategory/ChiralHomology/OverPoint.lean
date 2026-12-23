import Canon.Other.Proofs.HigherCategory.FactorizationHomology.BordismManifold
import Canon.Other.Proofs.HigherCategory.FactorizationHomology.FactorizationExtension

/-!
# Open subsets of framed manifolds as families over the point

A framed `n`-manifold in `ℝ^N × ℝ^n` and its open subsets are included into `ℝ^∞ × ℝ^n` as framed
families of `n`-manifolds over the zero-simplex, the members from which universal chiral homology
is evaluated on them.

## Main definitions

* `Canon.FramedSubmanifold.overPoint`: the family over the point of an open subset.
* `Canon.FramedSubmanifold.overPointFraming`: its framing.
-/

open CategoryTheory Set

namespace Canon.FramedSubmanifold

open Bordism

variable {n N : ℕ} (M : FramedSubmanifold n ((Fin N → ℝ) × (Fin n → ℝ)))
  (U : TopologicalSpace.Opens M.carrier)

/-- The points of an open subset, in `ℝ^∞ × ℝ^n` over the zero-simplex. -/
def overPoint : Set (Point n 0) := {p | ∃ v ∈ M.openPoints U, inclLinear n N v = p.1}

theorem inclPoint_mem_overPoint
    {q : ((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex 0} :
    inclPoint N q ∈ M.overPoint U ↔ q.1 ∈ M.openPoints U := by
  rw [inclPoint_eq]
  refine ⟨fun ⟨v, hv, e⟩ ↦ ?_, fun h ↦ ⟨q.1, h, rfl⟩⟩
  rwa [← Function.LeftInverse.injective projLinear_inclLinear e]

theorem eq_zero_of_mem_overPoint {p : Point n 0} (hp : p ∈ M.overPoint U) {j : ℕ} (hj : N ≤ j) :
    p.1.1 j = 0 := by
  obtain ⟨v, -, hv⟩ := hp
  rw [← hv]
  simp [inclLinear, hj.not_gt]

/-- It is a fibrewise submanifold in `ℝ^N × ℝ^n`. -/
theorem isFibrewiseSubmanifold_overPoint :
    IsFibrewiseSubmanifold n (inclPoint N ⁻¹' M.overPoint U) := by
  have h := (M.restrictOpen U).isSubmanifold.preimage
    (continuous_const (X := TopologicalSimplex 0) (y := PUnit.unit.{1}))
  convert h using 1
  ext q
  exact (M.inclPoint_mem_overPoint U).trans (by simp [restrictOpen])

theorem exists_eq_inclPoint {p : Point n 0} (hp : p ∈ M.overPoint U) :
    ∃ v ∈ M.openPoints U, p = (inclLinear n N v, p.2) := by
  obtain ⟨v, hv, e⟩ := hp
  exact ⟨v, hv, Prod.ext e.symm rfl⟩

theorem projLinear_mem {p : Point n 0} (hp : p ∈ M.overPoint U) :
    projLinear n N p.1 ∈ M.carrier := by
  obtain ⟨v, hv, e⟩ := hp
  rw [← e, projLinear_inclLinear]
  exact M.openPoints_subset U hv

/-- The point of the manifold under a point of the family. -/
noncomputable def underPoint (p : M.overPoint U) : M.carrier :=
  ⟨projLinear n N p.1.1, M.projLinear_mem U p.2⟩

theorem continuous_underPoint : Continuous (M.underPoint U) :=
  ((projLinear n N).continuous.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _

theorem underPoint_mem (p : M.overPoint U) : M.underPoint U p ∈ U := by
  obtain ⟨v, ⟨w, hw, rfl⟩, e⟩ := p.2
  have h : M.underPoint U p = w := Subtype.ext (by
    show projLinear n N p.1.1 = _
    rw [← e, projLinear_inclLinear])
  rwa [h]

theorem inclLinear_underPoint (p : M.overPoint U) :
    inclLinear n N (M.underPoint U p).1 = p.1.1 := by
  obtain ⟨v, -, e⟩ := p.2
  show inclLinear n N (projLinear n N p.1.1) = _
  rw [← e, projLinear_inclLinear]

theorem verticalTangent_overPoint (p : M.overPoint U) :
    verticalTangent (M.overPoint U) p.1 =
      (Submodule.span ℝ (range (M.vec (M.underPoint U p)))).map
        (inclLinear n N).toLinearMap := by
  have hp : inclPoint N ((M.underPoint U p).1, p.1.2) = p.1 := by
    rw [inclPoint_eq]
    exact Prod.ext (M.inclLinear_underPoint U p) rfl
  have hv : (M.underPoint U p).1 ∈ M.openPoints U := ⟨_, M.underPoint_mem U p, rfl⟩
  conv_lhs => rw [← hp]
  rw [verticalTangent_inclPoint (fun q hq j ↦ M.eq_zero_of_mem_overPoint U hq)]
  have hs : {v | (v, p.1.2) ∈ inclPoint N ⁻¹' M.overPoint U} = M.openPoints U :=
    Set.ext fun v ↦ M.inclPoint_mem_overPoint U
  rw [hs]
  exact congrArg _ ((M.restrictOpen U).span_eq ⟨_, hv⟩).symm

/-- The framing of the family over the point, included from that of the manifold. -/
noncomputable def overPointFraming :
    Framing (a := SimplexCategory.mk 0) (M.overPoint U) where
  vec p i := inclLinear n N (M.vec (M.underPoint U p) i)
  continuous_vec := continuous_pi fun i ↦ (inclLinear n N).continuous.comp
    ((continuous_apply i).comp (M.continuous_vec.comp (M.continuous_underPoint U)))
  linearIndependent p := (M.linearIndependent (M.underPoint U p)).map'
    (inclLinear n N).toLinearMap
    (LinearMap.ker_eq_bot.2 (Function.LeftInverse.injective projLinear_inclLinear))
  span_eq p := by
    rw [M.verticalTangent_overPoint U p, Submodule.map_span, ← Set.range_comp]
    rfl

theorem overPoint_mono {V : TopologicalSpace.Opens M.carrier} (h : U ≤ V) :
    M.overPoint U ⊆ M.overPoint V :=
  fun _ ⟨v, ⟨w, hw, e⟩, hv⟩ ↦ ⟨v, ⟨w, h hw, e⟩, hv⟩

theorem disjoint_overPoint {V : TopologicalSpace.Opens M.carrier} (h : Disjoint U V) :
    Disjoint (M.overPoint U) (M.overPoint V) := by
  rw [Set.disjoint_left]
  intro p hp hp'
  refine Set.disjoint_left.1 (TopologicalSpace.Opens.coe_disjoint.2 h)
    (M.underPoint_mem U ⟨p, hp⟩) ?_
  exact M.underPoint_mem V ⟨p, hp'⟩

theorem exists_isOpen_overPoint {V : TopologicalSpace.Opens M.carrier} (h : U ≤ V) :
    ∃ W : Set (Point n 0), IsOpen W ∧ M.overPoint U = M.overPoint V ∩ W := by
  obtain ⟨W, hW, hUW⟩ := M.exists_isOpen_openPoints U
  refine ⟨(fun p ↦ projLinear n N p.1) ⁻¹' W,
    hW.preimage ((projLinear n N).continuous.comp continuous_fst), Set.ext fun p ↦ ⟨?_, ?_⟩⟩
  · intro hp
    refine ⟨M.overPoint_mono U h hp, ?_⟩
    obtain ⟨v, hv, e⟩ := hp
    show projLinear n N p.1 ∈ W
    rw [← e, projLinear_inclLinear]
    exact (hUW ▸ hv : v ∈ M.carrier ∩ W).2
  · rintro ⟨⟨v, hv, e⟩, hp⟩
    refine ⟨v, ?_, e⟩
    rw [hUW]
    refine ⟨M.openPoints_subset V hv, ?_⟩
    have hp' : projLinear n N p.1 ∈ W := hp
    rwa [← e, projLinear_inclLinear] at hp'

variable {U} in
/-- A smaller open subset gives an open part of the family of a larger one. -/
theorem isOpenPullback_overPoint {V : TopologicalSpace.Opens M.carrier} (h : U ≤ V) :
    IsOpenPullback (𝟙 (SimplexCategory.mk 0)) (M.overPoint U) (M.overPoint V) := by
  obtain ⟨W, hW, hUV⟩ := M.exists_isOpen_overPoint U h
  intro p hp
  refine ⟨by simpa using M.overPoint_mono U h hp, ?_⟩
  filter_upwards [hW.mem_nhds (hUV ▸ hp : p ∈ M.overPoint V ∩ W).2] with q hq
  simp [hUV, hq]

variable {U} in
/-- The framings of the families of open subsets restrict to each other. -/
theorem overPointFraming_pull {V : TopologicalSpace.Opens M.carrier} (h : U ≤ V) :
    (M.overPointFraming V).pull (M.isOpenPullback_overPoint h) = M.overPointFraming U := by
  refine Framing.ext (funext fun p ↦ funext fun i ↦ ?_)
  show inclLinear n N (M.vec (M.underPoint V _) i) = inclLinear n N (M.vec (M.underPoint U p) i)
  rfl

end Canon.FramedSubmanifold
