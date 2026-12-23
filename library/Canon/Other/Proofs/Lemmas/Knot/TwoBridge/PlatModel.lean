import Canon.Other.Proofs.Knot.Link.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# A plat model of two-bridge links

Two circles in the planes `y = ± 1`, straightened near the plane `z = 0`, meet that plane at
right angles in the four points `(± 1, ± 1)`. Gluing the upper half to the image of the lower half
under a diffeomorphism of the plane that permutes the four points gives a plat. Half twists about
pairs of neighbouring points give the diffeomorphisms that are needed for two-bridge links.

## Main definitions

* `Canon.PlatModel.straighten`
* `Canon.PlatModel.lowerMap`
* `Canon.PlatModel.platSet`
* `Canon.PlatModel.planeTwist`
-/

noncomputable section

open scoped Manifold ContDiff
open Real

namespace Canon.PlatModel

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The four points `(± 1, ± 1)` of the plane. -/
def endPoints : Set (ℝ × ℝ) := {p | p.1 ^ 2 = 1 ∧ p.2 ^ 2 = 1}

/-- The two unit circles in the planes `y = ± 1`, centred on the `y`-axis. -/
def cups : Set E := {q | q 0 ^ 2 + q 2 ^ 2 = 1 ∧ q 1 ^ 2 = 1}

lemma isClosed_cups : IsClosed cups :=
  (isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq (by fun_prop) continuous_const)

/-- The square `s` of a height, times a cut-off that is one for `s ≤ 1/16` and zero for
`1/4 ≤ s`. -/
def heightCutoff (s : ℝ) : ℝ := s * smoothTransition ((1 / 4 - s) / (1 / 4 - 1 / 16))

lemma heightCutoff_le (s : ℝ) (hs : 0 ≤ s) : heightCutoff s ≤ 1 / 4 := by
  rcases le_total (1 / 4) s with h | h
  · rw [heightCutoff, smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by linarith) (by norm_num)), mul_zero]
    norm_num
  · exact (mul_le_of_le_one_right hs (smoothTransition.le_one _)).trans h

lemma heightCutoff_of_le {s : ℝ} (h : s ≤ 1 / 16) : heightCutoff s = s := by
  rw [heightCutoff, smoothTransition.one_of_one_le, mul_one]
  rw [le_div_iff₀ (by norm_num)]
  linarith

/-- The horizontal stretch at height `z` that makes the circles vertical near `z = 0`. -/
def verticalStretch (z : ℝ) : ℝ := (√(1 - heightCutoff (z ^ 2)))⁻¹

lemma one_sub_heightCutoff_pos (z : ℝ) : 0 < 1 - heightCutoff (z ^ 2) := by
  linarith [heightCutoff_le _ (sq_nonneg z)]

lemma verticalStretch_pos (z : ℝ) : 0 < verticalStretch z :=
  inv_pos.2 (Real.sqrt_pos.2 (one_sub_heightCutoff_pos z))

lemma contDiff_verticalStretch : ContDiff ℝ ∞ verticalStretch := by
  have h : ContDiff ℝ ∞ fun z : ℝ => 1 - heightCutoff (z ^ 2) :=
    contDiff_const.sub ((contDiff_id.pow 2).mul
      (smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)))
  exact (h.sqrt fun z => (one_sub_heightCutoff_pos z).ne').inv fun z =>
    (Real.sqrt_pos.2 (one_sub_heightCutoff_pos z)).ne'

lemma verticalStretch_sq {z : ℝ} (hz : |z| ≤ 1 / 4) : verticalStretch z ^ 2 * (1 - z ^ 2) = 1 := by
  have h : z ^ 2 ≤ 1 / 16 := by
    nlinarith [sq_abs z, abs_nonneg z]
  rw [verticalStretch, inv_pow, Real.sq_sqrt (one_sub_heightCutoff_pos z).le,
    heightCutoff_of_le h]
  exact inv_mul_cancel₀ (by linarith)

/-- The diffeomorphism `(x, y, z) ↦ (λ(z) x, y, z)` that straightens the circles. -/
def straighten : E ≃ₘ[ℝ] E where
  toFun q := !₂[verticalStretch (q 2) * q 0, q 1, q 2]
  invFun q := !₂[(verticalStretch (q 2))⁻¹ * q 0, q 1, q 2]
  left_inv q := by
    ext i; fin_cases i <;> simp [(verticalStretch_pos _).ne']
  right_inv q := by
    ext i; fin_cases i <;> simp [(verticalStretch_pos _).ne']
  contMDiff_toFun := by
    refine ContDiff.contMDiff (contDiff_euclidean.2 fun i => ?_)
    have h := contDiff_verticalStretch
    fin_cases i <;> simp <;> fun_prop
  contMDiff_invFun := by
    refine ContDiff.contMDiff (contDiff_euclidean.2 fun i => ?_)
    have h : ContDiff ℝ ∞ fun z => (verticalStretch z)⁻¹ :=
      contDiff_verticalStretch.inv fun z => (verticalStretch_pos z).ne'
    fin_cases i <;> simp
    · exact (h.comp (by fun_prop)).mul (by fun_prop)
    all_goals fun_prop

lemma straighten_apply (q : E) :
    straighten q = !₂[verticalStretch (q 2) * q 0, q 1, q 2] := rfl

@[simp] lemma straighten_apply_one (q : E) : straighten q 1 = q 1 := rfl

@[simp] lemma straighten_apply_two (q : E) : straighten q 2 = q 2 := rfl

/-- Near height zero the straightened circles are the vertical lines over the four points. -/
lemma straighten_mem_endPoints {q : E} (hz : |q 2| ≤ 1 / 4) :
    ((straighten q 0, straighten q 1) ∈ endPoints) ↔ q ∈ cups := by
  have h := verticalStretch_sq hz
  have h0 : straighten q 0 = verticalStretch (q 2) * q 0 := rfl
  simp only [endPoints, cups, Set.mem_ofPred_eq, straighten_apply_one, h0, mul_pow]
  refine and_congr_left fun _ => ⟨fun e => ?_, fun e => ?_⟩
  · nlinarith [pow_pos (verticalStretch_pos (q 2)) 2]
  · nlinarith [pow_pos (verticalStretch_pos (q 2)) 2]

/-- A diffeomorphism of the plane, applied at every height. -/
def planeLift (f : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)) : E ≃ₘ[ℝ] E where
  toFun q := !₂[(f (q 0, q 1)).1, (f (q 0, q 1)).2, q 2]
  invFun q := !₂[(f.symm (q 0, q 1)).1, (f.symm (q 0, q 1)).2, q 2]
  left_inv q := by ext i; fin_cases i <;> simp
  right_inv q := by ext i; fin_cases i <;> simp
  contMDiff_toFun := by
    have h := f.contDiff
    refine ContDiff.contMDiff (contDiff_euclidean.2 fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  contMDiff_invFun := by
    have h := f.symm.contDiff
    refine ContDiff.contMDiff (contDiff_euclidean.2 fun i => ?_)
    fin_cases i <;> simp <;> fun_prop

lemma planeLift_apply (f : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)) (q : E) :
    planeLift f q = !₂[(f (q 0, q 1)).1, (f (q 0, q 1)).2, q 2] := rfl

/-- The map that carries the circles to the lower part of the plat of `f`. -/
def lowerMap (f : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)) : E ≃ₘ[ℝ] E :=
  straighten.trans (planeLift f)

lemma lowerMap_apply (f : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)) (q : E) :
    lowerMap f q = planeLift f (straighten q) := rfl

@[simp] lemma lowerMap_apply_two (f : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)) (q : E) :
    lowerMap f q 2 = q 2 := rfl

/-- The plat of a plane diffeomorphism: the straightened circles at `z ≥ 0` and their image under
the diffeomorphism at `z ≤ 0`. -/
def platSet (f : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)) : Set E :=
  straighten '' (cups ∩ {q | 0 ≤ q 2}) ∪ lowerMap f '' (cups ∩ {q | q 2 ≤ 0})

variable {f : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)} (hf : f '' endPoints = endPoints)
include hf

lemma mem_endPoints_iff (p : ℝ × ℝ) : f p ∈ endPoints ↔ p ∈ endPoints := by
  conv_lhs => rw [← hf]
  exact f.injective.mem_set_image

/-- Near height zero both halves of the plat are vertical over the four points, so either
description holds on a neighbourhood of the plane. -/
lemma straighten_mem_image_iff {q : E} (hz : |q 2| ≤ 1 / 4) :
    q ∈ straighten '' cups ↔ q ∈ lowerMap f '' cups := by
  obtain ⟨a, rfl⟩ : ∃ a, straighten a = q := straighten.surjective q
  obtain ⟨b, hb⟩ : ∃ b, lowerMap f b = straighten a := (lowerMap f).surjective (straighten a)
  have hab : b 2 = a 2 := by
    have := congrArg (fun v : E => v 2) hb
    simpa using this
  rw [straighten_apply_two] at hz
  conv_rhs => rw [← hb]
  rw [(show Function.Injective straighten from straighten.injective).mem_set_image,
    (show Function.Injective (lowerMap f) from (lowerMap f).injective).mem_set_image,
    ← straighten_mem_endPoints hz, ← straighten_mem_endPoints (q := b) (hab.symm ▸ hz), ← hb]
  exact mem_endPoints_iff hf (straighten b 0, straighten b 1)

/-- At heights `≥ 0` the plat is that of the straightened circles. -/
lemma mem_platSet_iff_of_nonneg {q : E} (hz : 0 ≤ q 2) :
    q ∈ platSet f ↔ q ∈ straighten '' cups := by
  constructor
  · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact ⟨a, ha.1, rfl⟩
    · have h0 : a 2 = 0 := le_antisymm ha.2 (by simpa using hz)
      exact (straighten_mem_image_iff hf (by simp [h0])).2 ⟨a, ha.1, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact .inl ⟨a, ⟨ha, by simpa using hz⟩, rfl⟩

/-- At heights `≤ 1/4` the plat is the image of the circles under the lower map. -/
lemma mem_platSet_iff_of_le {q : E} (hz : q 2 ≤ 1 / 4) :
    q ∈ platSet f ↔ q ∈ lowerMap f '' cups := by
  rcases le_total (q 2) 0 with h | h
  · constructor
    · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
      · have h0 : a 2 = 0 := le_antisymm (by simpa using h) ha.2
        exact (straighten_mem_image_iff hf (by simp [h0])).1 ⟨a, ha.1, rfl⟩
      · exact ⟨a, ha.1, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact .inr ⟨a, ⟨ha, by simpa using h⟩, rfl⟩
  · rw [mem_platSet_iff_of_nonneg hf h, straighten_mem_image_iff hf (abs_le.2 ⟨by linarith, hz⟩)]

omit hf

/-- The cut-off of a half twist: one for `s ≤ 5/4` and zero for `2 ≤ s`. -/
def twistCutoff (s : ℝ) : ℝ := smoothTransition ((2 - s) / (2 - 5 / 4))

/-- The map that turns the plane about `c` through `k` half turns times the cut-off of the
squared distance. -/
def twistFun (c : ℝ × ℝ) (k : ℤ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let a := k * π * twistCutoff ((p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2)
  (c.1 + (cos a * (p.1 - c.1) - sin a * (p.2 - c.2)),
    c.2 + (sin a * (p.1 - c.1) + cos a * (p.2 - c.2)))

lemma contDiff_twistFun (c : ℝ × ℝ) (k : ℤ) : ContDiff ℝ ∞ (twistFun c k) := by
  have h : ContDiff ℝ ∞ twistCutoff :=
    smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  unfold twistFun
  fun_prop

lemma twistFun_radius (c : ℝ × ℝ) (k : ℤ) (p : ℝ × ℝ) :
    ((twistFun c k p).1 - c.1) ^ 2 + ((twistFun c k p).2 - c.2) ^ 2 =
      (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 := by
  simp only [twistFun, add_sub_cancel_left]
  linear_combination ((p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2) *
    Real.sin_sq_add_cos_sq (k * π * twistCutoff ((p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2))

lemma twistFun_twistFun (c : ℝ × ℝ) (j k : ℤ) (p : ℝ × ℝ) :
    twistFun c j (twistFun c k p) = twistFun c (j + k) p := by
  have h := twistFun_radius c k p
  conv_lhs => rw [twistFun]
  simp only [h]
  simp only [twistFun, Int.cast_add, add_mul, cos_add, sin_add, add_sub_cancel_left,
    Prod.mk.injEq]
  constructor <;> ring

lemma twistFun_zero (c : ℝ × ℝ) (p : ℝ × ℝ) : twistFun c 0 p = p := by
  simp [twistFun]

/-- The `k`-th power of the half twist about `c`, supported in the disc of radius `√2`. -/
def planeTwist (c : ℝ × ℝ) (k : ℤ) : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ) where
  toFun := twistFun c k
  invFun := twistFun c (-k)
  left_inv p := by rw [twistFun_twistFun, neg_add_cancel, twistFun_zero]
  right_inv p := by rw [twistFun_twistFun, add_neg_cancel, twistFun_zero]
  contMDiff_toFun := (contDiff_twistFun c k).contMDiff
  contMDiff_invFun := (contDiff_twistFun c (-k)).contMDiff

lemma planeTwist_apply (c : ℝ × ℝ) (k : ℤ) (p : ℝ × ℝ) : planeTwist c k p = twistFun c k p :=
  rfl

lemma planeTwist_planeTwist (c : ℝ × ℝ) (j k : ℤ) (p : ℝ × ℝ) :
    planeTwist c j (planeTwist c k p) = planeTwist c (j + k) p :=
  twistFun_twistFun c j k p

/-- Outside the disc of radius `√2` about its centre a half twist is the identity. -/
lemma planeTwist_of_two_le {c p : ℝ × ℝ} (k : ℤ)
    (h : 2 ≤ (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2) : planeTwist c k p = p := by
  have : twistCutoff ((p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2) = 0 :=
    smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
  simp [planeTwist_apply, twistFun, this]

/-- Within distance `√(5/4)` of its centre a single half twist is the point reflection. -/
lemma planeTwist_one_of_le {c p : ℝ × ℝ}
    (h : (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 ≤ 5 / 4) :
    planeTwist c 1 p = (2 * c.1 - p.1, 2 * c.2 - p.2) := by
  have : twistCutoff ((p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2) = 1 :=
    smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith)
  simp only [planeTwist_apply, twistFun, this, Int.cast_one, one_mul,
    mul_one, cos_pi, sin_pi]
  ext <;> ring

lemma planeTwist_image_of_one {c : ℝ × ℝ} (h : ∀ p ∈ endPoints, planeTwist c 1 p ∈ endPoints)
    (k : ℤ) : planeTwist c k '' endPoints = endPoints := by
  have hfin : endPoints.Finite := by
    refine (({1, -1} : Set ℝ).toFinite.prod ({1, -1} : Set ℝ).toFinite).subset fun p hp => ?_
    simpa [endPoints, sq_eq_one_iff] using hp
  have h1 : planeTwist c 1 '' endPoints = endPoints :=
    Set.eq_of_subset_of_ncard_le (Set.image_subset_iff.2 h)
      (Set.ncard_image_of_injective _ (planeTwist c 1).injective).ge hfin
  induction k using Int.induction_on with
  | zero => exact (Set.image_congr fun p _ => twistFun_zero c p).trans (Set.image_id' _)
  | succ n ih =>
    conv_rhs => rw [← ih, ← h1]
    rw [Set.image_image]
    exact Set.image_congr fun p _ => (planeTwist_planeTwist c _ _ p).symm
  | pred n ih =>
    conv_rhs => rw [← ih]
    conv_lhs => rw [← h1]
    rw [Set.image_image]
    exact Set.image_congr fun p _ =>
      (planeTwist_planeTwist c _ _ p).trans (by rw [sub_add_cancel])

/-- The half twists of the two ends of the circle in `y = -1` permute the four points. -/
lemma planeTwist_horizontal_image (k : ℤ) : planeTwist (0, -1) k '' endPoints = endPoints := by
  refine planeTwist_image_of_one (fun p hp => ?_) k
  obtain ⟨h1, h2⟩ := hp
  rcases sq_eq_one_iff.1 h2 with e | e
  · rw [planeTwist_of_two_le _ (by rw [e]; nlinarith)]
    exact ⟨h1, h2⟩
  · rw [planeTwist_one_of_le (by rw [e]; nlinarith)]
    constructor <;> norm_num [e, h1]

/-- The half twists of the two ends in `x = 1` permute the four points. -/
lemma planeTwist_vertical_image (k : ℤ) : planeTwist (1, 0) k '' endPoints = endPoints := by
  refine planeTwist_image_of_one (fun p hp => ?_) k
  obtain ⟨h1, h2⟩ := hp
  rcases sq_eq_one_iff.1 h1 with e | e
  · rw [planeTwist_one_of_le (by rw [e]; nlinarith)]
    constructor <;> simp [e, h2]
    norm_num
  · rw [planeTwist_of_two_le _ (by rw [e]; nlinarith)]
    exact ⟨h1, h2⟩

end Canon.PlatModel

end
