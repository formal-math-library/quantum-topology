/-
Slices of a product with the circle or with the unit interval are bicollared.
-/
import Canon.Lemmas.Manifold3.BicollarNhd
import Canon.Manifold3.TwoSided
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.UnitInterval

/-!
# Bicollars of the slices of a product

For every space `X` the slice `X × {u}` of `X × S¹` is bicollared: push it along the arc
`t ↦ u * exp t`, `t ∈ [-1, 1]`, of the circle.  In the same way the middle slice `X × {1/2}` of
`X × [0, 1]` is bicollared.  These are the bicollars of the fibre of a product bundle over the
circle (for instance of the spanning disc of the solid torus `D² × S¹`) and of a level surface of
a product `F × [0, 1]`.

## Main statements

* `Topology.isEmbedding_circle_arc`: the arc `t ↦ u * exp t`, `t ∈ [-1, 1]`, is embedded.
* `Topology.isBicollared_slice_circle`: `X × {u}` is bicollared in `X × S¹`.
* `Topology.isBicollared_slice_unitInterval`: `X × {1/2}` is bicollared in `X × [0, 1]`.
* `Manifold3.isTwoSidedRel_slice_circle`: `X × {u}` is two-sided in `X × S¹` with respect to any
  boundary of the form `B₀ × S¹`.
-/

open Set

namespace Topology

variable (X : Type*) [TopologicalSpace X]

/-- The arc `t ↦ u * exp t`, `t ∈ [-1, 1]`, of the circle is a topological embedding. -/
theorem isEmbedding_circle_arc (u : Circle) :
    IsEmbedding (fun t : Icc (-1 : ℝ) 1 => u * Circle.exp t) := by
  refine (Continuous.isClosedEmbedding (by fun_prop) ?_).isEmbedding
  intro s t h
  have h' : Circle.exp (s : ℝ) = Circle.exp (t : ℝ) := mul_left_cancel h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h'
  have hs := s.2
  have ht := t.2
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hm0 : m = 0 := by
    have h1 : (-1 : ℝ) < m := by
      by_contra hcon
      have : (m : ℝ) ≤ -1 := not_lt.1 hcon
      nlinarith [hs.1, hs.2, ht.1, ht.2]
    have h2 : (m : ℝ) < 1 := by
      by_contra hcon
      have : (1 : ℝ) ≤ m := not_lt.1 hcon
      nlinarith [hs.1, hs.2, ht.1, ht.2]
    have h1' : (-1 : ℤ) < m := by exact_mod_cast h1
    have h2' : m < (1 : ℤ) := by exact_mod_cast h2
    omega
  apply Subtype.ext
  rw [hm, hm0]
  simp

/-- The slice `X × {u}` of `X × S¹` is homeomorphic to `X`. -/
noncomputable def sliceCircleHomeomorph (u : Circle) : {p : X × Circle | p.2 = u} ≃ₜ X where
  toFun p := p.1.1
  invFun x := ⟨(x, u), rfl⟩
  left_inv p := Subtype.ext (Prod.ext rfl (Eq.symm p.2))
  right_inv _ := rfl
  continuous_toFun := continuous_fst.comp continuous_subtype_val
  continuous_invFun := Continuous.subtype_mk (by fun_prop) _

/-- The slice `X × {u}` of `X × S¹` is bicollared: the bicollar is `((x, u), t) ↦ (x, u * exp t)`. -/
theorem isBicollared_slice_circle (u : Circle) :
    IsBicollared (Subtype.val : {p : X × Circle | p.2 = u} → X × Circle) := by
  refine ⟨fun q => (q.1.1.1, u * Circle.exp q.2), ?_, ?_⟩
  · exact (IsEmbedding.id.prodMap (isEmbedding_circle_arc u)).comp
      ((sliceCircleHomeomorph X u).isEmbedding.prodMap IsEmbedding.id)
  · intro x t ht
    refine Prod.ext rfl ?_
    change u * Circle.exp (t : ℝ) = x.1.2
    rw [ht, Circle.exp_zero, mul_one]
    exact Eq.symm x.2

/-- The segment `t ↦ 1/2 + t/4`, `t ∈ [-1, 1]`, of the unit interval. -/
noncomputable def midSegment (t : Icc (-1 : ℝ) 1) : unitInterval :=
  ⟨1 / 2 + (t : ℝ) / 4, by
    have ht := t.2
    constructor <;> linarith [ht.1, ht.2]⟩

theorem isEmbedding_midSegment : IsEmbedding midSegment := by
  refine (Continuous.isClosedEmbedding (Continuous.subtype_mk (by fun_prop) _) ?_).isEmbedding
  intro s t h
  have h' : 1 / 2 + (s : ℝ) / 4 = 1 / 2 + (t : ℝ) / 4 := congrArg Subtype.val h
  exact Subtype.ext (by linarith)

/-- The middle level `1/2` of the unit interval. -/
noncomputable def midLevel : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The slice `X × {1/2}` of `X × [0, 1]` is homeomorphic to `X`. -/
noncomputable def sliceUnitIntervalHomeomorph :
    {p : X × unitInterval | p.2 = midLevel} ≃ₜ X where
  toFun p := p.1.1
  invFun x := ⟨(x, midLevel), rfl⟩
  left_inv p := Subtype.ext (Prod.ext rfl (Eq.symm p.2))
  right_inv _ := rfl
  continuous_toFun := continuous_fst.comp continuous_subtype_val
  continuous_invFun := Continuous.subtype_mk (by fun_prop) _

/-- The middle slice `X × {1/2}` of `X × [0, 1]` is bicollared: the bicollar is
`((x, 1/2), t) ↦ (x, 1/2 + t/4)`. -/
theorem isBicollared_slice_unitInterval :
    IsBicollared (Subtype.val : {p : X × unitInterval | p.2 = midLevel} → X × unitInterval) := by
  refine ⟨fun q => (q.1.1.1, midSegment q.2), ?_, ?_⟩
  · exact (IsEmbedding.id.prodMap isEmbedding_midSegment).comp
      ((sliceUnitIntervalHomeomorph X).isEmbedding.prodMap IsEmbedding.id)
  · intro x t ht
    refine Prod.ext rfl ?_
    have h1 : midSegment t = midLevel := Subtype.ext (by simp [midSegment, midLevel, ht])
    change midSegment t = x.1.2
    rw [h1]
    exact Eq.symm x.2

end Topology

namespace Manifold3

open Topology

/-- The slice `X × {u}` of `X × S¹` is two-sided with respect to a boundary of the form
`B₀ × S¹`: the bicollar `((x, u), t) ↦ (x, u * exp t)` covers a neighbourhood of the slice, because
the exponential is an open map, and it preserves the first coordinate. -/
theorem isTwoSidedRel_slice_circle (X : Type*) [TopologicalSpace X] (B₀ : Set X) (u : Circle) :
    IsTwoSidedRel {p : X × Circle | p.1 ∈ B₀} {p : X × Circle | p.2 = u} := by
  refine ⟨fun q => (q.1.1.1, u * Circle.exp q.2), ?_, ?_, ?_, ?_⟩
  · exact (IsEmbedding.id.prodMap (isEmbedding_circle_arc u)).comp
      ((sliceCircleHomeomorph X u).isEmbedding.prodMap IsEmbedding.id)
  · intro x t ht
    refine Prod.ext rfl ?_
    change u * Circle.exp (t : ℝ) = x.1.2
    rw [ht, Circle.exp_zero, mul_one]
    exact Eq.symm x.2
  · have hopen : IsOpenMap fun t : ℝ => u * Circle.exp t :=
      (Homeomorph.mulLeft u).isOpenMap.comp Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap
    refine mem_nhdsSet_iff_exists.2
      ⟨{p : X × Circle | p.2 ∈ (fun t : ℝ => u * Circle.exp t) '' Ioo (-1 : ℝ) 1}, ?_, ?_, ?_⟩
    · exact (hopen _ isOpen_Ioo).preimage continuous_snd
    · intro p hp
      refine ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
      change u * Circle.exp 0 = p.2
      rw [Circle.exp_zero, mul_one]
      exact Eq.symm hp
    · rintro p ⟨t, ht, htp⟩
      refine ⟨(⟨(p.1, u), rfl⟩, ⟨t, ht.1.le, ht.2.le⟩), ?_⟩
      exact Prod.ext rfl htp
  · ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨q, rfl⟩, hq⟩
    · rintro ⟨⟨q, rfl⟩, hq⟩
      exact ⟨q, hq, rfl⟩

end Manifold3
