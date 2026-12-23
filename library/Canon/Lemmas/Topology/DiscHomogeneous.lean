import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Homogeneity of the unit disc relative to its boundary and a finite set

The closed unit disc of the complex plane is homogeneous in a strong sense: any finite set of
points of the open disc can be moved onto any other finite set with the same number of points
by a homeomorphism of the closed disc that fixes the boundary circle pointwise.

The homeomorphisms are built from local pushes.  The push `DiscHomogeneous.push a r v` moves the
point `a` to `a + v`, moves no point at a distance of at least `r` from `a`, and is a bijection
of the plane as soon as `|v| < r`.  A point of the open disc outside a finite set `F` can be
moved by such a push to any point close to it, without moving the points of `F` or of the
circle; as the open disc without `F` is connected, it can be moved to any other point of the
open disc outside `F`.

## Main results

* `DiscHomogeneous.exists_homeo_apply_eq`: a homeomorphism of the disc that fixes the circle and
  a finite set pointwise and moves a given point to another one.
* `DiscHomogeneous.exists_homeo_image_eq`: a homeomorphism of the disc that fixes the circle and
  maps a finite set onto another finite set with the same number of points.
-/

open Metric Set

namespace DiscHomogeneous

/-! ### Local pushes of the plane -/

/-- The bump about `a` of radius `r`: the function `z ↦ max 0 (1 - |z - a| / r)`, which is `1`
at `a`, decreases affinely with the distance to `a`, and vanishes at the distance `r` and
beyond. -/
noncomputable def bump (a : ℂ) (r : ℝ) (z : ℂ) : ℝ :=
  max 0 (1 - ‖z - a‖ / r)

/-- The bump takes nonnegative values. -/
theorem bump_nonneg (a : ℂ) (r : ℝ) (z : ℂ) : 0 ≤ bump a r z :=
  le_max_left _ _

/-- The bump takes values at most `1`. -/
theorem bump_le_one (a : ℂ) {r : ℝ} (hr : 0 < r) (z : ℂ) : bump a r z ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (div_nonneg (norm_nonneg _) hr.le))

/-- The bump is `1` at its centre. -/
theorem bump_self (a : ℂ) (r : ℝ) : bump a r a = 1 := by
  simp [bump]

/-- The bump vanishes at the distance `r` from its centre and beyond. -/
theorem bump_of_le (a : ℂ) {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : r ≤ ‖z - a‖) : bump a r z = 0 := by
  rw [bump, max_eq_left]
  rw [sub_nonpos, le_div_iff₀ hr]
  linarith

/-- Inside the distance `r` the bump is `1 - |z - a| / r`. -/
theorem bump_of_le' (a : ℂ) {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : ‖z - a‖ ≤ r) :
    bump a r z = 1 - ‖z - a‖ / r := by
  rw [bump, max_eq_right]
  rw [sub_nonneg, div_le_iff₀ hr]
  linarith

/-- The bump is a continuous function. -/
theorem continuous_bump (a : ℂ) (r : ℝ) : Continuous (bump a r) := by
  unfold bump
  fun_prop

/-- The bump of radius `r` is Lipschitz with constant `1 / r`. -/
theorem abs_bump_sub_le (a : ℂ) {r : ℝ} (hr : 0 < r) (z z' : ℂ) :
    |bump a r z - bump a r z'| ≤ ‖z - z'‖ / r := by
  have h1 : |bump a r z - bump a r z'| ≤ |(1 - ‖z - a‖ / r) - (1 - ‖z' - a‖ / r)| := by
    unfold bump
    rw [max_comm 0, max_comm 0]
    exact abs_max_sub_max_le_abs _ _ _
  have h2 : (1 - ‖z - a‖ / r) - (1 - ‖z' - a‖ / r) = (‖z' - a‖ - ‖z - a‖) / r := by ring
  have h3 : |‖z' - a‖ - ‖z - a‖| ≤ ‖z - z'‖ := by
    have h := abs_norm_sub_norm_le (z' - a) (z - a)
    rw [sub_sub_sub_cancel_right] at h
    rw [norm_sub_rev z z']
    exact h
  rw [h2, abs_div, abs_of_pos hr] at h1
  exact h1.trans (div_le_div_of_nonneg_right h3 hr.le)

/-- The push about `a` of radius `r` by the vector `v`: the map `z ↦ z + bump a r z * v`.  It
moves `a` to `a + v`, and it moves no point at a distance of at least `r` from `a`. -/
noncomputable def push (a : ℂ) (r : ℝ) (v z : ℂ) : ℂ :=
  z + (bump a r z : ℂ) * v

/-- The push moves the centre `a` to `a + v`. -/
theorem push_self (a : ℂ) (r : ℝ) (v : ℂ) : push a r v a = a + v := by
  simp [push, bump_self]

/-- The push moves no point at a distance of at least `r` from its centre. -/
theorem push_of_le (a : ℂ) {r : ℝ} (hr : 0 < r) (v : ℂ) {z : ℂ} (hz : r ≤ ‖z - a‖) :
    push a r v z = z := by
  simp [push, bump_of_le a hr hz]

/-- The push is a continuous map. -/
theorem continuous_push (a : ℂ) (r : ℝ) (v : ℂ) : Continuous (push a r v) := by
  unfold push
  exact continuous_id.add ((Complex.continuous_ofReal.comp (continuous_bump a r)).mul
    continuous_const)

/-- A push by a vector shorter than its radius is injective. -/
theorem push_injective (a : ℂ) {r : ℝ} (hr : 0 < r) {v : ℂ} (hv : ‖v‖ < r) :
    Function.Injective (push a r v) := by
  intro z z' h
  by_contra hne
  have hpos : 0 < ‖z - z'‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have h1 : z - z' = ((bump a r z' - bump a r z : ℝ) : ℂ) * v := by
    unfold push at h
    push_cast
    linear_combination h
  have h2 : ‖z - z'‖ ≤ ‖z - z'‖ / r * ‖v‖ := by
    calc ‖z - z'‖ = |bump a r z' - bump a r z| * ‖v‖ := by
          rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ‖z - z'‖ / r * ‖v‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)
          rw [abs_sub_comm]
          exact abs_bump_sub_le a hr z z'
  have h3 : ‖z - z'‖ / r * ‖v‖ < ‖z - z'‖ := by
    have h4 : ‖z - z'‖ / r * ‖v‖ = ‖z - z'‖ * (‖v‖ / r) := by ring
    rw [h4]
    have h5 : ‖v‖ / r < 1 := (div_lt_one hr).2 hv
    nlinarith
  linarith

/-- A push is surjective: every point `w` is the image of a point of the segment from `w` to
`w - v`. -/
theorem exists_push_eq (a : ℂ) {r : ℝ} (hr : 0 < r) (v w : ℂ) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ bump a r (w - t * v) = t ∧ push a r v (w - t * v) = w := by
  have hc : ContinuousOn (fun t : ℝ => bump a r (w - t * v) - t) (Icc 0 1) := by
    refine Continuous.continuousOn ?_
    exact ((continuous_bump a r).comp (by fun_prop)).sub continuous_id
  have h0 : (0 : ℝ) ∈ Icc (bump a r (w - ((1 : ℝ) : ℂ) * v) - 1)
      (bump a r (w - ((0 : ℝ) : ℂ) * v) - 0) := by
    constructor
    · linarith [bump_le_one a hr (w - ((1 : ℝ) : ℂ) * v)]
    · linarith [bump_nonneg a r (w - ((0 : ℝ) : ℂ) * v)]
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' zero_le_one hc h0
  have ht' : bump a r (w - t * v) = t := by
    have : bump a r (w - t * v) - t = 0 := ht0
    linarith
  refine ⟨t, ht.1, ht.2, ht', ?_⟩
  unfold push
  rw [ht']
  ring

/-- A push about a centre `a` by a vector of length at most the radius `r` maps the closed disc
of radius `r` about `a` into itself. -/
theorem norm_push_sub_le (a : ℂ) {r : ℝ} (hr : 0 < r) {v : ℂ} (hv : ‖v‖ ≤ r) {z : ℂ}
    (hz : ‖z - a‖ ≤ r) : ‖push a r v z - a‖ ≤ r := by
  have h1 : push a r v z - a = (z - a) + (bump a r z : ℂ) * v := by
    unfold push
    ring
  have h2 : ‖(bump a r z : ℂ) * v‖ ≤ (1 - ‖z - a‖ / r) * r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (bump_nonneg a r z),
      bump_of_le' a hr hz]
    exact mul_le_mul_of_nonneg_left hv (by rw [sub_nonneg, div_le_iff₀ hr]; linarith)
  have h3 : (1 - ‖z - a‖ / r) * r = r - ‖z - a‖ := by
    field_simp
  calc ‖push a r v z - a‖ ≤ ‖z - a‖ + ‖(bump a r z : ℂ) * v‖ := by
        rw [h1]
        exact norm_add_le _ _
    _ ≤ ‖z - a‖ + (r - ‖z - a‖) := by linarith
    _ = r := by ring

/-! ### Pushes of the unit disc -/

/-- A push about a centre `a` with `|a| + r ≤ 1`, by a vector of length at most `r`, maps the
closed unit disc into itself. -/
theorem norm_push_le {a : ℂ} {r : ℝ} (hr : 0 < r) (ha : ‖a‖ + r ≤ 1) {v : ℂ} (hv : ‖v‖ ≤ r)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖push a r v z‖ ≤ 1 := by
  rcases le_total r ‖z - a‖ with h | h
  · rwa [push_of_le a hr v h]
  · have h1 := norm_push_sub_le a hr hv h
    calc ‖push a r v z‖ = ‖a + (push a r v z - a)‖ := by rw [add_sub_cancel]
      _ ≤ ‖a‖ + ‖push a r v z - a‖ := norm_add_le _ _
      _ ≤ 1 := by linarith

/-- A push about a centre `a` with `|a| + r ≤ 1` fixes the unit circle pointwise. -/
theorem push_of_norm_eq_one {a : ℂ} {r : ℝ} (hr : 0 < r) (ha : ‖a‖ + r ≤ 1) (v : ℂ) {z : ℂ}
    (hz : ‖z‖ = 1) : push a r v z = z := by
  apply push_of_le a hr
  have h1 : ‖z‖ ≤ ‖z - a‖ + ‖a‖ := by
    calc ‖z‖ = ‖(z - a) + a‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - a‖ + ‖a‖ := norm_add_le _ _
  linarith

/-- A push about a centre `a` with `|a| + r ≤ 1`, by a vector shorter than `r`, is a
homeomorphism of the closed unit disc. -/
theorem exists_homeo_push {a : ℂ} {r : ℝ} (hr : 0 < r) (ha : ‖a‖ + r ≤ 1) {v : ℂ}
    (hv : ‖v‖ < r) :
    ∃ φ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1, ∀ z, (φ z : ℂ) = push a r v z := by
  let f : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun z =>
    ⟨push a r v z, mem_closedBall_zero_iff.2
      (norm_push_le hr ha hv.le (mem_closedBall_zero_iff.1 z.2))⟩
  have hf : Continuous f :=
    ((continuous_push a r v).comp continuous_subtype_val).subtype_mk _
  have hbij : Function.Bijective f := by
    constructor
    · intro z z' h
      exact Subtype.ext (push_injective a hr hv (congrArg Subtype.val h))
    · intro w
      obtain ⟨t, ht0, ht1, htb, htw⟩ := exists_push_eq a hr v (w : ℂ)
      have hw : ‖(w : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 w.2
      have hz : ‖(w : ℂ) - t * v‖ ≤ 1 := by
        rcases le_total r ‖(w : ℂ) - t * v - a‖ with h | h
        · have h1 := push_of_le a hr v h
          rw [htw] at h1
          rw [← h1]
          exact hw
        · calc ‖(w : ℂ) - t * v‖ = ‖a + ((w : ℂ) - t * v - a)‖ := by rw [add_sub_cancel]
            _ ≤ ‖a‖ + ‖(w : ℂ) - t * v - a‖ := norm_add_le _ _
            _ ≤ 1 := by linarith
      exact ⟨⟨(w : ℂ) - t * v, mem_closedBall_zero_iff.2 hz⟩, Subtype.ext htw⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij) hf, fun z => rfl⟩

/-! ### Moving a point of the disc -/

/-- The open unit disc without a finite set of points is connected. -/
theorem isPreconnected_ball_diff {F : Set ℂ} (hF : F.Finite) :
    IsPreconnected (ball (0 : ℂ) 1 \ F) := by
  let e : ℂ → ℂ := fun z => ((Homeomorph.unitBall z : ball (0 : ℂ) 1) : ℂ)
  have he : Continuous e :=
    continuous_subtype_val.comp (Homeomorph.unitBall (E := ℂ)).continuous
  have hinj : Function.Injective e :=
    Subtype.val_injective.comp (Homeomorph.unitBall (E := ℂ)).injective
  have h1 : IsPathConnected (e ⁻¹' F)ᶜ :=
    Set.Countable.isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num) (hF.preimage hinj.injOn).countable
  have h2 : ball (0 : ℂ) 1 \ F = e '' (e ⁻¹' F)ᶜ := by
    ext w
    constructor
    · rintro ⟨hw, hwF⟩
      have hew : e ((Homeomorph.unitBall (E := ℂ)).symm ⟨w, hw⟩) = w := by
        show ((Homeomorph.unitBall ((Homeomorph.unitBall (E := ℂ)).symm ⟨w, hw⟩) :
          ball (0 : ℂ) 1) : ℂ) = w
        rw [Homeomorph.apply_symm_apply]
      refine ⟨(Homeomorph.unitBall (E := ℂ)).symm ⟨w, hw⟩, ?_, hew⟩
      show e _ ∉ F
      rw [hew]
      exact hwF
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(Homeomorph.unitBall z).2, hz⟩
  rw [h2]
  exact (h1.image he).isConnected.isPreconnected

/-- **Homogeneity of the disc.**  Let `F` be a finite set of points of the plane and `a`, `b`
two points of the open unit disc outside `F`.  There is a homeomorphism of the closed unit
disc that fixes every point of the unit circle and every point of `F` and moves `a` to `b`. -/
theorem exists_homeo_apply_eq {F : Set ℂ} (hF : F.Finite) {a b : ℂ} (ha : ‖a‖ < 1)
    (haF : a ∉ F) (hb : ‖b‖ < 1) (hbF : b ∉ F) :
    ∃ φ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1,
      (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → φ z = z) ∧
      (∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ∈ F → φ z = z) ∧
      ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = a → (φ z : ℂ) = b := by
  -- the points to which `a` can be moved
  let S : Set ℂ := {y | ∃ φ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1,
    (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → φ z = z) ∧
    (∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ∈ F → φ z = z) ∧
    ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = a → (φ z : ℂ) = y}
  -- near a point of the disc outside `F`, membership in `S` does not change
  have key : ∀ x ∈ ball (0 : ℂ) 1 \ F, ∃ r : ℝ, 0 < r ∧ ∀ y ∈ ball x r,
      y ∈ ball (0 : ℂ) 1 \ F ∧ (x ∈ S → y ∈ S) ∧ (y ∈ S → x ∈ S) := by
    rintro x ⟨hx, hxF⟩
    have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.1 hx
    obtain ⟨r₁, hr₁, hr₁F⟩ := Metric.isOpen_iff.1 hF.isClosed.isOpen_compl x hxF
    have hr : 0 < min r₁ (1 - ‖x‖) := lt_min hr₁ (by linarith)
    have hxr : ‖x‖ + min r₁ (1 - ‖x‖) ≤ 1 := by
      have := min_le_right r₁ (1 - ‖x‖)
      linarith
    refine ⟨min r₁ (1 - ‖x‖), hr, fun y hy => ?_⟩
    have hyx : ‖y - x‖ < min r₁ (1 - ‖x‖) := by
      rw [← dist_eq_norm]
      exact hy
    have hy1 : ‖y‖ < 1 := by
      calc ‖y‖ = ‖x + (y - x)‖ := by rw [add_sub_cancel]
        _ ≤ ‖x‖ + ‖y - x‖ := norm_add_le _ _
        _ < 1 := by linarith
    have hyF : y ∉ F := hr₁F (ball_subset_ball (min_le_left _ _) hy)
    obtain ⟨ψ, hψ⟩ := exists_homeo_push hr hxr hyx
    have hψcirc : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → ψ z = z := fun z hz =>
      Subtype.ext (by rw [hψ]; exact push_of_norm_eq_one hr hxr _ hz)
    have hψF : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ∈ F → ψ z = z := by
      intro z hz
      refine Subtype.ext ?_
      rw [hψ]
      apply push_of_le x hr
      by_contra hcon
      rw [not_le, ← dist_eq_norm] at hcon
      exact hr₁F (ball_subset_ball (min_le_left _ _) hcon) hz
    have hψx : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = x → (ψ z : ℂ) = y := by
      intro z hz
      rw [hψ, hz, push_self]
      ring
    refine ⟨⟨mem_ball_zero_iff.2 hy1, hyF⟩, ?_, ?_⟩
    · rintro ⟨φ, hφcirc, hφF, hφa⟩
      refine ⟨φ.trans ψ, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
      · show ψ (φ z) = z
        rw [hφcirc z hz, hψcirc z hz]
      · show ψ (φ z) = z
        rw [hφF z hz, hψF z hz]
      · exact hψx (φ z) (hφa z hz)
    · rintro ⟨φ, hφcirc, hφF, hφa⟩
      refine ⟨φ.trans ψ.symm, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
      · show ψ.symm (φ z) = z
        rw [hφcirc z hz, Homeomorph.symm_apply_eq, hψcirc z hz]
      · show ψ.symm (φ z) = z
        rw [hφF z hz, Homeomorph.symm_apply_eq, hψF z hz]
      · show ((ψ.symm (φ z) : closedBall (0 : ℂ) 1) : ℂ) = x
        have hx' : x ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hx1.le
        have h1 : ψ ⟨x, hx'⟩ = φ z := Subtype.ext ((hψx ⟨x, hx'⟩ rfl).trans (hφa z hz).symm)
        rw [← h1, Homeomorph.symm_apply_apply]
  -- the set of the points of the disc outside `F` that lie in `S` is open and relatively closed
  have hopen : IsOpen ((ball (0 : ℂ) 1 \ F) ∩ S) := by
    rw [Metric.isOpen_iff]
    rintro x ⟨hxU, hxS⟩
    obtain ⟨r, hr, hball⟩ := key x hxU
    exact ⟨r, hr, fun y hy => ⟨(hball y hy).1, (hball y hy).2.1 hxS⟩⟩
  have haS : a ∈ S :=
    ⟨Homeomorph.refl _, fun _ _ => rfl, fun _ _ => rfl, fun z hz => hz⟩
  have haU : a ∈ ball (0 : ℂ) 1 \ F := ⟨mem_ball_zero_iff.2 ha, haF⟩
  have hsub : ball (0 : ℂ) 1 \ F ⊆ (ball (0 : ℂ) 1 \ F) ∩ S := by
    refine (isPreconnected_ball_diff hF).subset_of_closure_inter_subset hopen
      ⟨a, haU, haU, haS⟩ ?_
    rintro x ⟨hxcl, hxU⟩
    obtain ⟨r, hr, hball⟩ := key x hxU
    obtain ⟨y, ⟨-, hyS⟩, hxy⟩ := Metric.mem_closure_iff.1 hxcl r hr
    have hy : y ∈ ball x r := by
      rw [mem_ball, dist_comm]
      exact hxy
    exact ⟨hxU, (hball y hy).2.2 hyS⟩
  exact (hsub ⟨mem_ball_zero_iff.2 hb, hbF⟩).2

/-- A homeomorphism of the closed unit disc that fixes the unit circle pointwise maps the open
disc into itself. -/
theorem norm_apply_lt_one {φ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1}
    (hφ : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → φ z = z) {z : closedBall (0 : ℂ) 1}
    (hz : ‖(z : ℂ)‖ < 1) : ‖(φ z : ℂ)‖ < 1 := by
  refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 (φ z).2) fun h1 => ?_
  have h2 : φ z = z := φ.injective (hφ (φ z) h1)
  rw [h2] at h1
  exact absurd h1 hz.ne

/-- **Finite sets of the same size in the disc.**  Let `A` and `B` be two finite sets of points
of the open unit disc with the same number of points.  There is a homeomorphism of the closed
unit disc that fixes every point of the unit circle and maps `A` onto `B`: a point of the disc
belongs to `A` exactly when its image belongs to `B`. -/
theorem exists_homeo_image_eq (A B : Finset ℂ) (hA : ∀ z ∈ A, ‖z‖ < 1)
    (hB : ∀ z ∈ B, ‖z‖ < 1) (hcard : A.card = B.card) :
    ∃ φ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1,
      (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → φ z = z) ∧
      ∀ z : closedBall (0 : ℂ) 1, (φ z : ℂ) ∈ B ↔ (z : ℂ) ∈ A := by
  induction B using Finset.induction_on generalizing A with
  | empty =>
    have hA0 : A = ∅ := Finset.card_eq_zero.1 (by simpa using hcard)
    subst hA0
    exact ⟨Homeomorph.refl _, fun _ _ => rfl, fun z => by simp⟩
  | insert q B' hq ih =>
    rw [Finset.card_insert_of_notMem hq] at hcard
    have hAne : A.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨p, hp⟩ := hAne
    have hcard' : (A.erase p).card = B'.card := by
      rw [Finset.card_erase_of_mem hp]
      omega
    obtain ⟨φ', hφ'circ, hφ'⟩ := ih (A.erase p) (fun z hz => hA z (Finset.mem_of_mem_erase hz))
      (fun z hz => hB z (Finset.mem_insert_of_mem hz)) hcard'
    have hp1 : ‖p‖ < 1 := hA p hp
    let p' : closedBall (0 : ℂ) 1 := ⟨p, mem_closedBall_zero_iff.2 hp1.le⟩
    have ha1 : ‖(φ' p' : ℂ)‖ < 1 := norm_apply_lt_one hφ'circ hp1
    have haB : (φ' p' : ℂ) ∉ (B' : Set ℂ) := by
      intro h
      have h1 := (hφ' p').1 (Finset.mem_coe.1 h)
      exact absurd rfl (Finset.ne_of_mem_erase h1)
    obtain ⟨ψ, hψcirc, hψF, hψa⟩ := exists_homeo_apply_eq B'.finite_toSet ha1 haB
      (hB q (Finset.mem_insert_self q B')) (fun h => hq (Finset.mem_coe.1 h))
    refine ⟨φ'.trans ψ, fun z hz => ?_, fun z => ?_⟩
    · show ψ (φ' z) = z
      rw [hφ'circ z hz, hψcirc z hz]
    · show (ψ (φ' z) : ℂ) ∈ insert q B' ↔ (z : ℂ) ∈ A
      rw [Finset.mem_insert]
      constructor
      · rintro (h | h)
        · have h1 : ψ (φ' z) = ψ (φ' p') := Subtype.ext (h.trans (hψa (φ' p') rfl).symm)
          have h2 : z = p' := φ'.injective (ψ.injective h1)
          rw [h2]
          exact hp
        · have h1 : ψ (ψ (φ' z)) = ψ (φ' z) := hψF _ (Finset.mem_coe.2 h)
          have h2 : ψ (φ' z) = φ' z := ψ.injective h1
          rw [h2] at h
          exact Finset.mem_of_mem_erase ((hφ' z).1 h)
      · intro hz
        by_cases hzp : (z : ℂ) = p
        · left
          have h1 : z = p' := Subtype.ext hzp
          rw [h1]
          exact hψa (φ' p') rfl
        · right
          have h1 : (φ' z : ℂ) ∈ B' := (hφ' z).2 (Finset.mem_erase.2 ⟨hzp, hz⟩)
          rw [hψF (φ' z) (Finset.mem_coe.2 h1)]
          exact h1

end DiscHomogeneous
