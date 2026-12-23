import Canon.Other.Proofs.Lemmas.Analysis.RadialScale
import Canon.Other.Proofs.Lemmas.Manifold.FourPuncturedSphere.Section

/-!
# Pushing the punctured plane off discs about the three points

The plane without the three points is pushed radially off a disc of radius `1 / 10` about each of
them and into the disc of radius `33 / 20`, fixing all other points of the disc of radius
`31 / 20` at distance at least `1 / 5` from them. The push is injective, smooth and orientation
preserving.

## Main definitions

* `Canon.FourPuncturedSphere.pushOff`: the push.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff InnerProductSpace

namespace Canon.FourPuncturedSphere

/-- The new distance from one of the three points. -/
def innerRadius (r : ℝ) : ℝ := 1 / 5 - boundedPush (1 / 5 - r)

/-- The new distance from the origin. -/
def outerRadius (r : ℝ) : ℝ := 31 / 20 + boundedPush (r - 31 / 20)

/-- The new distance from a point is above one tenth. -/
theorem one_tenth_lt_innerRadius (r : ℝ) : 1 / 10 < innerRadius r := by
  have := boundedPush_lt (1 / 5 - r)
  unfold innerRadius; linarith

/-- From one fifth on the distance from a point is kept. -/
theorem innerRadius_of_le {r : ℝ} (h : 1 / 5 ≤ r) : innerRadius r = r := by
  rw [innerRadius, boundedPush_of_nonpos (sub_nonpos.2 h)]
  ring

/-- Below one fifth the new distance from a point stays below one fifth. -/
theorem innerRadius_lt {r : ℝ} (h : r < 1 / 5) : innerRadius r < 1 / 5 :=
  sub_lt_self _ (boundedPush_pos (sub_pos.2 h))

/-- The new distance from the origin is below `33 / 20`. -/
theorem outerRadius_lt (r : ℝ) : outerRadius r < 33 / 20 := by
  have := boundedPush_lt (r - 31 / 20)
  unfold outerRadius; linarith

/-- Up to `31 / 20` the distance from the origin is kept. -/
theorem outerRadius_of_le {r : ℝ} (h : r ≤ 31 / 20) : outerRadius r = r := by
  rw [outerRadius, boundedPush_of_nonpos (sub_nonpos.2 h)]
  ring

/-- Beyond `31 / 20` the new distance from the origin stays beyond. -/
theorem lt_outerRadius {r : ℝ} (h : 31 / 20 < r) : 31 / 20 < outerRadius r :=
  lt_add_of_pos_right _ (boundedPush_pos (sub_pos.2 h))

/-- The new distance from a point increases strictly. -/
theorem strictMono_innerRadius : StrictMono innerRadius := fun a b h => by
  have := strictMono_boundedPush (show 1 / 5 - b < 1 / 5 - a by linarith)
  unfold innerRadius; linarith

/-- The new distance from the origin increases strictly. -/
theorem strictMono_outerRadius : StrictMono outerRadius := fun a b h => by
  have := strictMono_boundedPush (show a - 31 / 20 < b - 31 / 20 by linarith)
  unfold outerRadius; linarith

/-- The new distance from the origin is positive at positive radii. -/
theorem outerRadius_pos {r : ℝ} (h : 0 < r) : 0 < outerRadius r := by
  rcases le_or_gt r (31 / 20) with h' | h'
  · rwa [outerRadius_of_le h']
  · linarith [lt_outerRadius h']

/-- The new distance from a point is smooth. -/
theorem contDiff_innerRadius : ContDiff ℝ ∞ innerRadius :=
  contDiff_const.sub (contDiff_boundedPush.comp (contDiff_const.sub contDiff_id))

/-- The new distance from the origin is smooth. -/
theorem contDiff_outerRadius : ContDiff ℝ ∞ outerRadius :=
  contDiff_const.add (contDiff_boundedPush.comp (contDiff_id.sub contDiff_const))

/-- The push: radially away from each point and radially into the disc. -/
def pushOff (z : ℂ) : ℂ :=
  z + ∑ p ∈ points,
    (rescaleRadius innerRadius (z - p) - (z - p)) + (rescaleRadius outerRadius z - z)

/-- Two of the points are at distance at least one, and each is within one of the origin. -/
theorem points_spacing {p : ℂ} (hp : p ∈ points) :
    ‖p‖ ≤ 1 ∧ ∀ q ∈ points, q ≠ p → 1 ≤ ‖q - p‖ := by
  simp only [points, Finset.mem_insert, Finset.mem_singleton] at hp ⊢
  refine ⟨by rcases hp with rfl | rfl | rfl <;> simp, fun q hq hne => ?_⟩
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> first
    | exact absurd rfl hne
    | norm_num

/-- The radial push about a point fixes what is at distance at least one fifth from it. -/
theorem rescaleRadius_innerRadius_of_le {w : ℂ}
    (h : 1 / 5 ≤ ‖w‖) : rescaleRadius innerRadius w = w :=
  rescaleRadius_eq_self (innerRadius_of_le h)

/-- Near one of the points the push is radial about it. -/
theorem pushOff_eq_add_rescaleRadius {z p : ℂ} (hp : p ∈ points) (h : ‖z - p‖ < 1 / 4) :
    pushOff z = p + rescaleRadius innerRadius (z - p) := by
  obtain ⟨hp1, hsep⟩ := points_spacing hp
  have hz : ‖z‖ ≤ 31 / 20 := by linarith [norm_le_norm_add_norm_sub' z p]
  rw [pushOff, rescaleRadius_eq_self (outerRadius_of_le hz), Finset.sum_eq_single_of_mem p hp
    fun q hq hne => sub_eq_zero.2 (rescaleRadius_innerRadius_of_le ?_)]
  · ring
  · linarith [hsep q hq hne, norm_sub_le_norm_sub_add_norm_sub q z p, norm_sub_rev q z]

/-- Far from the origin the push is radial about it. -/
theorem pushOff_eq_rescaleRadius {z : ℂ} (h : 3 / 2 ≤ ‖z‖) :
    pushOff z = rescaleRadius outerRadius z := by
  rw [pushOff, Finset.sum_eq_zero fun q hq => sub_eq_zero.2 (rescaleRadius_innerRadius_of_le ?_)]
  · ring
  · linarith [(points_spacing hq).1, norm_le_norm_add_norm_sub' z q]

/-- The push fixes the points of the disc of radius `31 / 20` at distance at least one fifth from
the three points. -/
theorem pushOff_eq_self {z : ℂ} (h : ‖z‖ ≤ 31 / 20) (h' : ∀ p ∈ points, 1 / 5 ≤ ‖z - p‖) :
    pushOff z = z := by
  rw [pushOff, rescaleRadius_eq_self (outerRadius_of_le h),
    Finset.sum_eq_zero fun q hq => sub_eq_zero.2 (rescaleRadius_innerRadius_of_le (h' q hq))]
  ring

/-- Within one fifth of a point the push multiplies the offset by one function of the distance,
the same for the three points. -/
theorem pushOff_eq_add_smul {z p : ℂ} (hp : p ∈ points) (h : ‖z - p‖ < 1 / 5) :
    pushOff z = p + (innerRadius ‖z - p‖ / ‖z - p‖) • (z - p) :=
  pushOff_eq_add_rescaleRadius hp (by linarith)

/-- Within one fifth of a point the push lands between one tenth and one fifth from it. -/
theorem norm_pushOff_sub {z p : ℂ} (hp : p ∈ points) (h : ‖z - p‖ < 1 / 5) (hz : z ≠ p) :
    1 / 10 < ‖pushOff z - p‖ ∧ ‖pushOff z - p‖ < 1 / 5 := by
  rw [pushOff_eq_add_rescaleRadius hp (by linarith), add_sub_cancel_left,
    norm_rescaleRadius (sub_ne_zero.2 hz) (by linarith [one_tenth_lt_innerRadius ‖z - p‖])]
  exact ⟨one_tenth_lt_innerRadius _, innerRadius_lt h⟩

/-- Beyond `31 / 20` the push keeps directions and lands below `33 / 20`. -/
theorem norm_pushOff {z : ℂ} (h : 31 / 20 ≤ ‖z‖) :
    31 / 20 ≤ ‖pushOff z‖ ∧ ‖pushOff z‖ < 33 / 20 := by
  have h0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
  rw [pushOff_eq_rescaleRadius (by linarith), norm_rescaleRadius h0
    (outerRadius_pos (by linarith)).le]
  refine ⟨?_, outerRadius_lt _⟩
  calc (31 / 20 : ℝ) = outerRadius (31 / 20) := (outerRadius_of_le le_rfl).symm
    _ ≤ outerRadius ‖z‖ := strictMono_outerRadius.monotone h

/-- The three kinds of points and their images. -/
theorem pushOff_cases {z : ℂ} (hz : z ∉ points) :
    (∃ p ∈ points, ‖z - p‖ < 1 / 5 ∧ 1 / 10 < ‖pushOff z - p‖ ∧ ‖pushOff z - p‖ < 1 / 5) ∨
      (31 / 20 < ‖z‖ ∧ 31 / 20 < ‖pushOff z‖ ∧ ‖pushOff z‖ < 33 / 20) ∨
      (‖z‖ ≤ 31 / 20 ∧ (∀ p ∈ points, 1 / 5 ≤ ‖z - p‖) ∧ pushOff z = z) := by
  by_cases hA : ∃ p ∈ points, ‖z - p‖ < 1 / 5
  · obtain ⟨p, hp, h⟩ := hA
    exact .inl ⟨p, hp, h, norm_pushOff_sub hp h fun e => hz (e ▸ hp)⟩
  push Not at hA
  rcases le_or_gt ‖z‖ (31 / 20) with h | h
  · exact .inr (.inr ⟨h, hA, pushOff_eq_self h hA⟩)
  · refine .inr (.inl ⟨h, ?_, (norm_pushOff h.le).2⟩)
    rw [pushOff_eq_rescaleRadius (by linarith),
      norm_rescaleRadius (norm_pos_iff.1 (by linarith)) (outerRadius_pos (by linarith)).le]
    exact lt_outerRadius h

/-- The push lands in the disc of radius `33 / 20`, off the discs of radius `1 / 10`. -/
theorem pushOff_mem {z : ℂ} (hz : z ∉ points) :
    ‖pushOff z‖ < 33 / 20 ∧ ∀ p ∈ points, 1 / 10 < ‖pushOff z - p‖ := by
  rcases pushOff_cases hz with ⟨p, hp, -, h1, h2⟩ | ⟨-, h1, h2⟩ | ⟨h1, h2, e⟩
  · obtain ⟨hp1, hsep⟩ := points_spacing hp
    refine ⟨by linarith [norm_le_norm_add_norm_sub' (pushOff z) p], fun q hq => ?_⟩
    rcases eq_or_ne q p with rfl | hne
    · exact h1
    · linarith [hsep q hq hne, norm_sub_le_norm_sub_add_norm_sub q (pushOff z) p,
        norm_sub_rev q (pushOff z)]
  · exact ⟨h2, fun q hq => by
      linarith [(points_spacing hq).1, norm_le_norm_add_norm_sub' (pushOff z) q]⟩
  · rw [e]
    exact ⟨by linarith, fun q hq => by linarith [h2 q hq]⟩

/-- The push is injective on the punctured plane. -/
theorem injOn_pushOff : InjOn pushOff (points : Set ℂ)ᶜ := by
  intro z hz w hw e
  have hfar : ∀ {x p : ℂ}, p ∈ points → ‖x - p‖ < 1 / 5 → ‖x‖ < 31 / 20 := fun {x p} hp h => by
    linarith [(points_spacing hp).1, norm_le_norm_add_norm_sub' x p]
  rcases pushOff_cases (Finset.mem_coe.not.1 hz) with ⟨p, hp, hA, -, hA'⟩ | ⟨hB, hB', -⟩ |
      ⟨hC, hC', eC⟩ <;>
    rcases pushOff_cases (Finset.mem_coe.not.1 hw) with ⟨q, hq, hA₁, -, hA₁'⟩ | ⟨hB₁, hB₁', -⟩ |
      ⟨hC₁, hC₁', eC₁⟩
  · obtain rfl : p = q := by
      by_contra hne
      rw [← e] at hA₁'
      linarith [(points_spacing hq).2 p hp hne, norm_sub_le_norm_sub_add_norm_sub p (pushOff z) q,
        norm_sub_rev p (pushOff z)]
    rw [pushOff_eq_add_rescaleRadius hp (by linarith),
      pushOff_eq_add_rescaleRadius hp (by linarith)] at e
    exact sub_left_inj.1 (injOn_rescaleRadius strictMono_innerRadius
      (fun r _ => by linarith [one_tenth_lt_innerRadius r])
      (sub_ne_zero.2 fun h : z = p => hz (h ▸ hp)) (sub_ne_zero.2 fun h : w = p => hw (h ▸ hp))
      (add_left_cancel e))
  · linarith [e ▸ hfar hp hA']
  · rw [e, eC₁] at hA'
    linarith [hC₁' p hp]
  · linarith [e ▸ hB', hfar hq hA₁']
  · rw [pushOff_eq_rescaleRadius (by linarith), pushOff_eq_rescaleRadius (by linarith)] at e
    exact injOn_rescaleRadius strictMono_outerRadius (fun r hr => outerRadius_pos hr)
      (norm_pos_iff.1 (by linarith : (0 : ℝ) < ‖z‖))
        (norm_pos_iff.1 (by linarith : (0 : ℝ) < ‖w‖)) e
  · rw [e, eC₁] at hB'
    linarith
  · rw [← e, eC] at hA₁'
    linarith [hC' q hq]
  · rw [← e, eC] at hB₁'
    linarith
  · rwa [eC, eC₁] at e

/-- The push is smooth on the punctured plane. -/
theorem contDiffAt_pushOff {z : ℂ} (hz : z ∉ points) : ContDiffAt ℝ ∞ pushOff z := by
  refine (contDiffAt_id.add (ContDiffAt.sum fun p hp => ?_)).add ?_
  · have hd : ContDiffAt ℝ ∞ (fun x : ℂ => x - p) z := contDiffAt_id.sub contDiffAt_const
    exact ((contDiffAt_rescaleRadius contDiff_innerRadius
      (sub_ne_zero.2 fun e : z = p => hz (e ▸ hp))).comp (f := fun x : ℂ => x - p) z hd).sub hd
  · exact (contDiffAt_rescaleRadius contDiff_outerRadius
      fun e : z = 0 => hz (e ▸ by simp [points])).sub contDiffAt_id

/-- The push preserves orientation. -/
theorem det_fderiv_pushOff_pos {z : ℂ} (hz : z ∉ points) :
    0 < LinearMap.det (fderiv ℝ pushOff z).toLinearMap := by
  by_cases hA : ∃ p ∈ points, ‖z - p‖ < 1 / 4
  · obtain ⟨p, hp, h⟩ := hA
    have he : pushOff =ᶠ[𝓝 z] fun x => p + rescaleRadius innerRadius (x - p) := by
      filter_upwards [(isOpen_lt (continuous_id.sub continuous_const).norm
        continuous_const).mem_nhds h] with x hx using pushOff_eq_add_rescaleRadius hp hx
    have hne : z - p ≠ 0 := sub_ne_zero.2 fun e => hz (e ▸ hp)
    rw [he.fderiv_eq, fderiv_const_add, fderiv_comp_sub (f := rescaleRadius innerRadius)]
    refine det_fderiv_rescaleRadius_pos ((contDiff_innerRadius.differentiable (by simp)) _)
      (by linarith [one_tenth_lt_innerRadius ‖z - p‖]) ?_ hne
    rw [show innerRadius = fun r => 1 / 5 - boundedPush (1 / 5 - r) from rfl,
      deriv_const_sub, deriv_comp_const_sub, neg_neg]
    exact deriv_boundedPush_pos _
  push Not at hA
  rcases lt_or_ge ‖z‖ (31 / 20) with h | h
  · have he : pushOff =ᶠ[𝓝 z] id := by
      have hO : ∀ᶠ x in 𝓝 z, ∀ p ∈ points, 1 / 5 < ‖x - p‖ :=
        (Finset.eventually_all points).2 fun p hp => (isOpen_lt continuous_const
          (continuous_id.sub continuous_const).norm).mem_nhds (by
            show 1 / 5 < ‖z - p‖; linarith [hA p hp])
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h, hO] with x hx hx'
      exact pushOff_eq_self (le_of_lt hx) fun p hp => (hx' p hp).le
    simp [he.fderiv_eq]
  · have he : pushOff =ᶠ[𝓝 z] rescaleRadius outerRadius := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
        (show 3 / 2 < ‖z‖ by linarith)] with x hx using pushOff_eq_rescaleRadius (le_of_lt hx)
    rw [he.fderiv_eq]
    refine det_fderiv_rescaleRadius_pos ((contDiff_outerRadius.differentiable (by simp)) _)
      (outerRadius_pos (by linarith)) ?_ (norm_pos_iff.1 (by linarith))
    rw [show outerRadius = fun r => 31 / 20 + boundedPush (r - 31 / 20) from rfl,
      deriv_const_add, deriv_comp_sub_const]
    exact deriv_boundedPush_pos _

end Canon.FourPuncturedSphere

end
