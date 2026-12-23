/-
The values of a one-cocycle on curves.
-/
import Canon.Lemmas.CassonGordon.ZeroSurgery.CircleClasses
import Canon.Lemmas.SingularCohomology.FirstCohomology

/-!
# The values of a one-cocycle on curves

A singular one-cocycle has a value on every curve between two parameters.  A curve read in a real
vector space has the value of the segment between its ends, and on one period of a periodic map
the value does not depend on the place.  Every homomorphism on the first homology gives the values
of a cocycle on closed curves.

## Main results

* `SingularHomology.integralH1.map_circleGenerator_eq_loopClass`: the class of a closed curve.
* `SingularCochain.map_seg_comp`: curves in a vector space.
* `SingularCochain.map_seg_period`, `SingularCochain.map_seg_units_period`: one period.
* `SingularCochain.exists_forall_seg_eq_map_circleGenerator`: the cocycle of a homomorphism.
-/

open AlgebraicTopology FundamentalGroup SingularHomology SingularSimplex
open scoped Real

namespace SingularHomology.integralH1

/-- The class of a closed curve is that of every element of the fundamental group which represents
it. -/
theorem map_circleGenerator_eq_loopClass {X : Type} [TopologicalSpace X] {x : X}
    {u : FundamentalGroup X x} {γ : C(Circle, X)} (h : RepresentsLoop u γ) :
    map γ circleGenerator = Hurewicz.loopClass (coeffEquiv.{0} ℤ) x (Additive.ofMul u) := by
  obtain ⟨q, hq⟩ := h
  rw [map_circleGenerator, circleClass, ← hq]
  exact Hurewicz.loopClass_fundamentalGroupMulEquivOfPath _ q (Additive.ofMul u)

end SingularHomology.integralH1

namespace SingularCochain

section

variable {X : Type*} [TopologicalSpace X] {A : Type*} [AddCommGroup A]
  {φ : (TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op (SimplexCategory.mk 1)) → A}
  {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E]

/-- Curves which agree between two parameters give one simplex. -/
theorem seg_congr {g g' : C(ℝ, X)} {a b : ℝ} (hab : a ≤ b) (h : ∀ s ∈ Set.Icc a b, g s = g' s) :
    seg g a b = seg g' a b := by
  have hmem : ∀ t : unitInterval, (1 - (t : ℝ)) • a + (t : ℝ) • b ∈ Set.Icc a b := fun t => by
    constructor <;> simp only [smul_eq_mul] <;> nlinarith [t.2.1, t.2.2]
  let p : Path (g a) (g b) :=
    { toFun := fun t => g ((1 - (t : ℝ)) • a + (t : ℝ) • b)
      source' := by simp
      target' := by simp }
  rw [seg_eq_ofPath g a b p fun t => rfl,
    seg_eq_ofPath g' a b p fun t => (h _ (hmem t)).symm]

variable (hφ : φ ∈ oneCocycles X A)
include hφ

/-- A curve in a vector space has the value of the segment between its ends. -/
theorem map_seg_comp (g : C(E, X)) (L : C(ℝ, E)) (a b : ℝ) :
    φ (seg (g.comp L) a b) = φ (seg g (L a) (L b)) := by
  let p : Path (L a) (L b) :=
    { toFun := fun t => L ((1 - (t : ℝ)) • a + (t : ℝ) • b)
      source' := by simp
      target' := by simp }
  let q : Path (L a) (L b) :=
    { toFun := fun t => (1 - (t : ℝ)) • L a + (t : ℝ) • L b
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  rw [seg_eq_ofPath (g.comp L) a b (p.map g.continuous) fun t => rfl,
    seg_eq_ofPath g (L a) (L b) (q.map g.continuous) fun t => rfl]
  exact map_ofPath_eq_of_homotopic hφ ((SimplyConnectedSpace.paths_homotopic p q).map g)

/-- On one period of a periodic map a cocycle has the same value everywhere. -/
theorem map_seg_period (g : C(E, X)) {v : E} (hg : ∀ x, g (x + v) = g x) (P Q : E) :
    φ (seg g P (P + v)) = φ (seg g Q (Q + v)) := by
  let q : Path (g P) (g Q) :=
    { toFun := fun t => g ((1 - (t : ℝ)) • P + (t : ℝ) • Q)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  have h : seg g (P + v) (Q + v) = seg g P Q := by
    rw [seg_eq_ofPath g P Q q fun t => rfl, seg_eq_ofPath g (P + v) (Q + v) q fun t => ?_]
    rw [show (1 - (t : ℝ)) • (P + v) + (t : ℝ) • (Q + v) =
      (1 - (t : ℝ)) • P + (t : ℝ) • Q + v by module]
    exact hg _
  have h₁ := map_seg_add hφ g P (P + v) (Q + v)
  rw [h, map_seg_add hφ g P Q (Q + v), add_comm] at h₁
  exact (add_right_cancel h₁).symm

/-- On one period of a periodic map, run forwards or backwards, a cocycle has the value on one
period anywhere, with the sign of the direction. -/
theorem map_seg_units_period (g : C(E, X)) {v : E} (hg : ∀ x, g (x + v) = g x) (ε : ℤˣ)
    (P Q : E) : φ (seg g P (P + (ε : ℤ) • v)) = (ε : ℤ) • φ (seg g Q (Q + v)) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simpa using map_seg_period hφ g hg P Q
  · have h := map_seg_add hφ g P (P - v) P
    have hv := map_seg_period hφ g hg (P - v) Q
    rw [sub_add_cancel] at hv
    rw [map_seg_self hφ, hv] at h
    simpa [sub_eq_add_neg] using eq_neg_of_add_eq_zero_left h.symm

end

/-- **The cocycle of a homomorphism on first homology**: its value on one turn of a closed curve is
that of the homomorphism on the class of the curve. -/
theorem exists_forall_seg_eq_map_circleGenerator {X : Type} [TopologicalSpace X]
    [PathConnectedSpace X] {A : Type*} [AddCommGroup A] (α : integralH1 X →+ A) :
    ∃ φ ∈ oneCocycles X A, ∀ (μ : C(Circle, X)) (γ : C(ℝ, X)),
      (∀ t, γ t = μ (Circle.exp (2 * π * t))) →
        φ (seg γ 0 1) = α (integralH1.map μ integralH1.circleGenerator) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  let f : Additive (FundamentalGroup X x) →+ A := α.comp (Hurewicz.loopClass (coeffEquiv.{0} ℤ) x)
  refine ⟨homCochain x f, homCochain_mem_oneCocycles x f, fun μ γ h => ?_⟩
  let p : Path x (μ 1) := PathConnectedSpace.somePath x (μ 1)
  have hp : fundamentalGroupMulEquivOfPath p.symm (circleClass μ) =
      fromPath (((Path.Homotopic.Quotient.mk p).trans (Path.Homotopic.Quotient.mk
        (circleLoop μ))).trans (Path.Homotopic.Quotient.mk p).symm) := by
    rw [Path.Homotopic.Quotient.trans_assoc, fundamentalGroupMulEquivOfPath_eq_comp]
    show (Path.Homotopic.Quotient.mk p.symm).symm.trans
      ((Path.Homotopic.Quotient.mk (circleLoop μ)).trans (Path.Homotopic.Quotient.mk p.symm)) =
      (Path.Homotopic.Quotient.mk p).trans _
    rw [← Path.Homotopic.Quotient.mk_symm, Path.symm_symm, Path.Homotopic.Quotient.mk_symm]
  rw [seg_eq_ofPath γ 0 1 (circleLoop μ) fun t => ?_, homCochain_ofPath,
    integralH1.map_circleGenerator_eq_loopClass ((representsLoop_mulEquivOfPath_iff p.symm).2
      (representsLoop_circleClass μ))]
  · exact (congrArg (fun c => f (Additive.ofMul c)) hp).symm
  · rw [h]
    simp [circleLoop]

end SingularCochain
