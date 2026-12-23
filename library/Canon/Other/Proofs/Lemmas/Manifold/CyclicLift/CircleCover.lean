import Canon.Other.Proofs.Lemmas.Manifold.PullbackManifold
import Canon.Other.Proofs.Lemmas.Topology.FlowLevel
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The infinite cyclic cover of a map to the circle

The pullback of the exponential covering of the circle carries a real height, proper over a compact
base. A map homotopic to the given one lifts by adding a bounded function to the height, and its
fibre lifts homeomorphically to the zero set.

## Main definitions

* `Canon.CircleCover`
* `Canon.CircleCover.zeroSetHomeomorph`

## Main results

* `Canon.CircleCover.isCoveringMap_proj`
* `Canon.CircleCover.isCompact_abs_height_le`
* `Canon.CircleCover.contMDiff_lift`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon

variable {N : Type*} [TopologicalSpace N]

/-- The points with a choice of angle for their value under a map to the circle. -/
abbrev CircleCover (φ : C(N, Circle)) := {y : N × ℝ // φ y.1 = Circle.exp y.2}

namespace CircleCover

variable (φ : C(N, Circle))

/-- The projection of the cover to the base. -/
def proj : C(CircleCover φ, N) := ⟨fun e => e.1.1, by fun_prop⟩

/-- The chosen angle. -/
def height : C(CircleCover φ, ℝ) := ⟨fun e => e.1.2, by fun_prop⟩

/-- The projection is a covering. -/
theorem isCoveringMap_proj : IsCoveringMap (proj φ) :=
  IsCoveringMap.pullback_fst Circle.isCoveringMap_exp φ

/-- Every angle of the value at a point gives exactly one point over it. -/
theorem existsUnique_of_exp_eq {x : N} {s : ℝ} (h : φ x = Circle.exp s) :
    ∃! e, proj φ e = x ∧ height φ e = s :=
  ⟨⟨(x, s), h⟩, ⟨rfl, rfl⟩, fun _ he => Subtype.ext (Prod.ext he.1 he.2)⟩

/-- Over a compact base the height is proper. -/
theorem isCompact_abs_height_le [CompactSpace N] (B : ℝ) :
    IsCompact {e | |height φ e| ≤ B} := by
  refine Topology.IsInducing.subtypeVal.isCompact_iff.2 ?_
  refine (isCompact_univ.prod (isCompact_Icc (a := -B) (b := B))).of_isClosed_subset ?_ ?_
  · refine cast (congrArg IsClosed (Set.ext fun y => ?_ :
        {y : N × ℝ | φ y.1 = Circle.exp y.2} ∩ {y | |y.2| ≤ B} =
          Subtype.val '' {e : CircleCover φ | |height φ e| ≤ B})) ?_
    · exact ⟨fun h => ⟨⟨y, h.1⟩, h.2, rfl⟩, fun ⟨e, he, hy⟩ => hy ▸ ⟨e.2, he⟩⟩
    exact (isClosed_eq (by fun_prop) (by fun_prop)).inter
      (isClosed_le (by fun_prop) continuous_const)
  · rintro _ ⟨e, he, rfl⟩
    exact ⟨mem_univ _, abs_le.1 (show |e.1.2| ≤ B from he)⟩

variable {φ} {q : C(N, Circle)} {h : C(N, ℝ)}

/-- The height corrected by a function on the base lifts the map turned by that function. -/
theorem exp_height_add (hq : ∀ x, Circle.exp (h x) * φ x = q x) (e : CircleCover φ) :
    Circle.exp (height φ e + h (proj φ e)) = q (proj φ e) := by
  rw [Circle.exp_add, mul_comm, ← hq]
  exact congrArg (Circle.exp (h (proj φ e)) * ·) e.2.symm

/-- The zero set of a corrected height is a copy of a fibre of the turned map. -/
def zeroSetHomeomorph (hq : ∀ x, Circle.exp (h x) * φ x = q x) :
    {e : CircleCover φ | height φ e + h (proj φ e) = 0} ≃ₜ {x | q x = 1} where
  toFun e := ⟨proj φ e.1, (exp_height_add hq e.1).symm.trans
    ((congrArg Circle.exp e.2).trans Circle.exp_zero)⟩
  invFun x := ⟨⟨(x, -h x), by
    show φ x = Circle.exp (-h x)
    rw [Circle.exp_neg]
    exact eq_inv_of_mul_eq_one_right ((hq x).trans x.2)⟩, neg_add_cancel (h x)⟩
  left_inv e := Subtype.ext <| Subtype.ext <| Prod.ext rfl
    (neg_eq_of_add_eq_zero_left (show height φ e + h (proj φ e) = 0 from e.2))
  right_inv _ := rfl
  continuous_toFun := ((proj φ).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    fun_prop

/-- A continuous angle of a smooth map to the circle is smooth. -/
theorem contMDiff_lift {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X] {n : ℕ∞}
    {θ : X → ℝ} (hθ : Continuous θ) {f : X → ℂ} (hf : ContMDiff I 𝓘(ℝ, ℂ) n f)
    (h : ∀ x, (Circle.exp (θ x) : ℂ) = f x) : ContMDiff I 𝓘(ℝ, ℝ) n θ := by
  intro x₀
  set a := (Circle.exp (-θ x₀) : ℂ)
  have hslit : a * f x₀ ∈ Complex.slitPlane := by
    rw [← h, ← Circle.coe_mul, ← Circle.exp_add, neg_add_cancel, Circle.exp_zero]
    simp
  have hg : ContDiffAt ℝ n (fun z : ℂ => θ x₀ + (Complex.log (a * z)).im) (f x₀) :=
    contDiffAt_const.add (Complex.imCLM.contDiff.contDiffAt.comp _
      (((Complex.contDiffAt_log hslit).restrict_scalars ℝ).comp _
        (contDiffAt_const.mul contDiffAt_id)))
  refine (hg.contMDiffAt.comp x₀ (hf x₀)).congr_of_eventuallyEq ?_
  filter_upwards [hθ.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ Real.pi_pos)] with x hx
  have hx' : |θ x - θ x₀| < Real.pi := by simpa [Real.dist_eq] using hx
  show θ x = θ x₀ + (Complex.log (a * f x)).im
  rw [← h, ← Circle.coe_mul, ← Circle.exp_add, Complex.log_im, neg_add_eq_sub,
    Circle.arg_exp (abs_lt.1 hx').1 (abs_lt.1 hx').2.le]
  ring

end CircleCover

end Canon

end
