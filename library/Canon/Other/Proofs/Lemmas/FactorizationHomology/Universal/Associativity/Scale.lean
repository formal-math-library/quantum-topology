import Canon.Other.Proofs.FactorizationHomology.PunctureInterval

/-!
# Composed pushes away from a puncture

In depths below the radius `3/4` the radial push for time `t` is the multiplication by `1 - t / 2`,
so pushes commute and several pushes are one scaling of the depths.

## Main definitions

* `Canon.DiscEmbeddings.radius`: the radius in the coordinates of a disc, `1` off it;
* `Canon.DiscEmbeddings.scaleStage`: a family of discs with depths scaled by a factor in `[1/4, 1]`.
-/

open Set Metric Topology
open scoped unitInterval

noncomputable section

namespace Canon

theorem pushRadius_pushRadius {u v r : ℝ} (hv : v ≤ 2) :
    pushRadius u (pushRadius v r) = pushRadius (u + v - u * v / 2) r := by
  rcases le_total r (3 / 4) with h | h
  · have : pushRadius v r ≤ 3 / 4 := by rw [pushRadius_of_le h]; nlinarith
    rw [pushRadius_of_le this, pushRadius_of_le h, pushRadius_of_le h]
    ring
  · rw [pushRadius_of_ge h, pushRadius_of_ge h, pushRadius_of_ge h]

theorem radialPush_radialPush {u v : ℝ} (hv₀ : 0 ≤ v) (hv : v ≤ 2) {z : ℂ} (hz : z ≠ 0) :
    radialPush u (radialPush v z) = radialPush (u + v - u * v / 2) z := by
  have hp : 0 < pushRadius v ‖z‖ := pushRadius_pos hv₀ (norm_pos_iff.2 hz)
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  rw [radialPush, norm_radialPush hv₀ hz, pushRadius_pushRadius hv, radialPush, radialPush,
    ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  field_simp

theorem radialPush_mem_ball {v : ℝ} (hv₀ : 0 ≤ v) (hv : v ≤ 2) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : radialPush v z ∈ ball (0 : ℂ) 1 := by
  rcases eq_or_ne z 0 with rfl | h
  · simp [radialPush]
  · rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_radialPush hv₀ h]
    rcases le_total ‖z‖ (3 / 4) with h' | h'
    · rw [pushRadius_of_le h']
      nlinarith [norm_nonneg z]
    · rwa [pushRadius_of_ge h']

namespace DiscEmbeddings

universe u

variable {S : Type u} [TopologicalSpace S] {o : SurfaceOrientation S} (d : DiscEmbeddings o 1)

theorem pushPoint_pushPoint {u v : ℝ} (hv₀ : 0 ≤ v) (hv : v ≤ 2) {y : S}
    (hy : y ≠ d.centrePoint) :
    d.pushPoint u (d.pushPoint v y) = d.pushPoint (u + v - u * v / 2) y := by
  by_cases h : y ∈ d.coord.source
  · have hm : radialPush v (d.coord y) ∈ d.coord.target :=
      d.coord_target.symm ▸ radialPush_mem_ball hv₀ hv (d.coord_mem_ball h)
    rw [d.pushPoint_of_mem v h, d.pushPoint_of_mem u (d.coord.map_target hm),
      d.coord.right_inv hm, radialPush_radialPush hv₀ hv (d.coord_ne_zero h hy),
      d.pushPoint_of_mem _ h]
  · rw [d.pushPoint_of_notMem v h, d.pushPoint_of_notMem u h, d.pushPoint_of_notMem _ h]

open scoped Classical in
/-- The radius in the coordinates of the disc, and `1` off it. -/
def radius (y : S) : ℝ :=
  if y ∈ d.coord.source then ‖d.coord y‖ else 1

theorem radius_coord_symm {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : d.radius (d.coord.symm z) = ‖z‖ := by
  have h : z ∈ d.coord.target := d.coord_target.symm ▸ hz
  rw [radius, if_pos (d.coord.map_target h), d.coord.right_inv h]

theorem radius_pos {y : S} (hy : y ≠ d.centrePoint) : 0 < d.radius y := by
  unfold radius
  split_ifs with h
  · exact norm_pos_iff.2 (d.coord_ne_zero h hy)
  · exact one_pos

theorem radius_pushPoint {v : ℝ} (hv₀ : 0 ≤ v) (hv : v ≤ 2) {y : S} (hy : y ≠ d.centrePoint) :
    d.radius (d.pushPoint v y) = pushRadius v (d.radius y) := by
  by_cases h : y ∈ d.coord.source
  · rw [d.pushPoint_of_mem v h,
      d.radius_coord_symm (radialPush_mem_ball hv₀ hv (d.coord_mem_ball h)),
      norm_radialPush hv₀ (d.coord_ne_zero h hy), radius, if_pos h]
  · rw [d.pushPoint_of_notMem v h, radius, if_neg h, pushRadius_of_ge (by norm_num)]

variable [T2Space S]

/-- The time of the first of the two pushes which scale the depths by a factor. -/
def firstTime (c : ℝ) : I :=
  projIcc 0 1 zero_le_one (2 - 2 * c)

/-- The time of the second of the two pushes which scale the depths by a factor. -/
def secondTime (c : ℝ) : I :=
  projIcc 0 1 zero_le_one (2 - 4 * c)

/-- The pushes of the surface without the centre which scale the depths by a factor in
`[1/4, 1]`. -/
def scalePush (c : ℝ) : C(({d.centrePoint}ᶜ : Set S), ({d.centrePoint}ᶜ : Set S)) :=
  (d.puncturePush.curry (secondTime c)).comp (d.puncturePush.curry (firstTime c))

theorem scalePush_coe {c : ℝ} (h₀ : 1 / 4 ≤ c) (h₁ : c ≤ 1) (y : ({d.centrePoint}ᶜ : Set S)) :
    (d.scalePush c y : S) = d.pushPoint (2 - 2 * c) y := by
  change d.pushPoint (secondTime c : ℝ) (d.pushPoint (firstTime c : ℝ) y) = _
  rw [d.pushPoint_pushPoint (firstTime c).2.1 ((firstTime c).2.2.trans one_le_two) y.2]
  congr 1
  rcases le_total c (1 / 2) with h | h
  · rw [firstTime, secondTime, projIcc_of_right_le (x := 2 - 2 * c) _ (by linarith),
      projIcc_of_mem (x := 2 - 4 * c) _ ⟨by linarith, by linarith⟩]
    simp only
    ring
  · rw [firstTime, secondTime, projIcc_of_mem (x := 2 - 2 * c) _ ⟨by linarith, by linarith⟩,
      projIcc_of_le_left (x := 2 - 4 * c) _ (by linarith)]
    simp only
    ring

theorem radius_scalePush {c : ℝ} (h₀ : 1 / 4 ≤ c) (h₁ : c ≤ 1) (y : ({d.centrePoint}ᶜ : Set S)) :
    d.radius (d.scalePush c y : S) = pushRadius (2 - 2 * c) (d.radius y) := by
  rw [d.scalePush_coe h₀ h₁, d.radius_pushPoint (by linarith) (by linarith) y.2]

theorem scalePush_one (y : ({d.centrePoint}ᶜ : Set S)) : d.scalePush 1 y = y := by
  refine Subtype.ext ?_
  rw [d.scalePush_coe (by norm_num) le_rfl, show (2 : ℝ) - 2 * 1 = (0 : I) by norm_num]
  exact congrArg Subtype.val (d.puncturePush_zero y)

/-- A push after a scaling is a scaling. -/
theorem puncturePush_scalePush {c : ℝ} (h₀ : 1 / 2 ≤ c) (h₁ : c ≤ 1) (t : I)
    (y : ({d.centrePoint}ᶜ : Set S)) :
    d.puncturePush (t, d.scalePush c y) = d.scalePush (c * (1 - t / 2)) y := by
  refine Subtype.ext ?_
  change d.pushPoint t (d.scalePush c y : S) = _
  rw [d.scalePush_coe (by linarith) h₁, d.pushPoint_pushPoint (by linarith) (by linarith) y.2,
    d.scalePush_coe (by nlinarith [t.2.1, t.2.2]) (by nlinarith [t.2.1, t.2.2])]
  congr 1
  ring

/-- A family of discs with the depths scaled by a factor. -/
def scaleStage (c : ℝ) {r : ℕ}
    (e : DiscEmbeddings (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) r) :
    DiscEmbeddings (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) r :=
  d.punctureInterval.pushStage (secondTime c) (d.punctureInterval.pushStage (firstTime c) e)

end DiscEmbeddings

end Canon

end
