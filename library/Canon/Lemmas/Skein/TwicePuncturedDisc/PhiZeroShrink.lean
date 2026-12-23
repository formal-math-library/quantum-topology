/-
The shrinking of the thickened twice-punctured disc for the curve `Φ₀`.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc.PhiArcKnots
import Canon.Lemmas.Skein.TwicePuncturedDisc.PolarLoop

/-!
# The shrinking for the curve `Φ₀`

The curve `Φ₀` on the boundary of the thickened twice-punctured disc changes faces along the
walls of the two holes, at the points `(1, 0)` and `(-1, 0)`.  Before the curve is inserted next
to a link, the link is moved out of its way by `Skein.TwicePuncturedDisc.phiZeroShrink`: the
heights are squeezed into `(-1 / 4, 1 / 4)`, and inside the strip `|y| < 3 / 4` the points
between the two holes are pushed towards the middle, away from the two walls.

This file proves what the insertion needs from that map.

* The profile `phiZeroProfile` of the push is smooth and strictly increasing, it fixes
  `[-1 / 2, 1 / 2]`, and the pushes with parameter in `[0, 1]` keep the interior of the
  twice-punctured disc inside itself (`stripPush_phiZeroProfile_mem`).
* The shrinking is a smooth injective orientation-preserving map of the thickened disc into
  itself (`contMDiff_phiZeroShrink`, `injective_phiZeroShrink`, `preserves_phiZeroShrink`), and
  it induces the identity of the skein module (`map_phiZeroShrink`).
* Its range misses the band `phiZeroBand` of the pushed-in curve
  (`disjoint_range_phiZeroShrink`): at heights below `1 / 4` in absolute value the band lies
  over points `(x, y)` with `|y| < 1 / 16` and `3 / 4 ≤ |x| < 2`, and no pushed point lies over
  such a point (`stripPush_phiZeroProfile_notMem`).
-/

open scoped Manifold ContDiff
open Set Real Function TopologicalSpace

noncomputable section

namespace Skein.TwicePuncturedDisc

/-! ### The profile -/

/-- On the right of `-1 / 2` the profile is the push to the left at `1 / 2`. -/
theorem phiZeroProfile_of_ge {x : ℝ} (h : -1 / 2 ≤ x) :
    phiZeroProfile x = pushLeft (1 / 2) x := by
  unfold phiZeroProfile
  rw [pushRight_of_ge h]

/-- On the left of `-1 / 2` the profile is the push to the right at `-1 / 2`. -/
theorem phiZeroProfile_of_le {x : ℝ} (h : x ≤ -1 / 2) :
    phiZeroProfile x = pushRight (-1 / 2) x := by
  unfold phiZeroProfile
  rcases eq_or_lt_of_le h with rfl | h'
  · rw [pushRight_of_ge le_rfl, pushLeft_of_le (by norm_num)]
  · exact pushLeft_of_le (by linarith [pushRight_lt h'])

/-- The profile fixes the points of `[-1 / 2, 1 / 2]`. -/
theorem phiZeroProfile_of_mem {x : ℝ} (h : x ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    phiZeroProfile x = x := by
  rw [phiZeroProfile_of_ge h.1, pushLeft_of_le h.2]

/-- The profile is smooth. -/
theorem contDiff_phiZeroProfile : ContDiff ℝ ∞ phiZeroProfile :=
  (contDiff_pushLeft _).comp (contDiff_pushRight _)

/-- The profile has positive derivative. -/
theorem deriv_phiZeroProfile_pos (x : ℝ) : 0 < deriv phiZeroProfile x :=
  Collar.deriv_comp_pos ((contDiff_pushLeft _).differentiable (by simp))
    ((contDiff_pushRight _).differentiable (by simp)) (deriv_pushLeft_pos _)
    (deriv_pushRight_pos _) x

/-- The profile is strictly increasing. -/
theorem strictMono_phiZeroProfile : StrictMono phiZeroProfile :=
  strictMono_of_deriv_pos deriv_phiZeroProfile_pos

/-! ### The pushes of the plane -/

/-- The pushes of the plane by the profile, with parameter in `[0, 1]`, map the interior of the
twice-punctured disc into itself. -/
theorem stripPush_phiZeroProfile_mem {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ Opens.interior twicePuncturedDisc) :
    stripPush phiZeroProfile (u, p) ∈ Opens.interior twicePuncturedDisc := by
  rcases le_or_gt (3 / 4) |p 1| with hy | hy
  · rwa [stripPush_of_le_abs _ _ hy]
  rw [← euclidean_two_eta p] at hp
  obtain ⟨h16, h1, h2⟩ := sq_lt_of_mk_mem_interior_twicePuncturedDisc hp
  have hb : p 1 ^ 2 < 9 / 16 := by
    have := abs_nonneg (p 1)
    rw [← sq_abs]
    nlinarith
  obtain ⟨s, hs, hx⟩ := exists_stripPush_apply_zero phiZeroProfile hu p
  rw [← euclidean_two_eta (stripPush phiZeroProfile (u, p)), stripPush_apply_one, hx]
  have hs1 : 0 ≤ 1 - s := sub_nonneg.2 hs.2
  have hfix : (1 - s) * p 0 + s * p 0 = p 0 := by ring
  rcases le_or_gt (p 0) (-1 / 2) with ha | ha
  · rw [phiZeroProfile_of_le ha]
    rcases le_or_gt (p 0) (-5 / 2) with hc | hc
    · -- the point is on the left of the left hole and is fixed
      rw [pushRight_of_le (by linarith), hfix]
      exact mk_mem_interior_twicePuncturedDisc h16 h1 h2
    · -- the point is on the right of the left hole and is pushed to the right
      have e1 := le_pushRight (-1 / 2) (p 0)
      have e2 : pushRight (-1 / 2) (p 0) ≤ -1 / 2 := by
        rcases eq_or_lt_of_le ha with h | h
        · rw [h, pushRight_of_ge le_rfl]
        · exact (pushRight_lt h).le
      have l1 : p 0 ≤ (1 - s) * p 0 + s * pushRight (-1 / 2) (p 0) := by nlinarith [hs.1]
      have l2 : (1 - s) * p 0 + s * pushRight (-1 / 2) (p 0) ≤ -1 / 2 := by nlinarith [hs.1]
      have hright : -2 < p 0 := by nlinarith
      generalize (1 - s) * p 0 + s * pushRight (-1 / 2) (p 0) = x' at l1 l2 ⊢
      refine mk_mem_interior_twicePuncturedDisc ?_ ?_ ?_
      · nlinarith [mul_self_le_mul_self (by linarith : 0 ≤ -x') (by linarith : -x' ≤ -p 0)]
      · nlinarith [mul_self_le_mul_self (by linarith : 0 ≤ p 0 + 2)
          (by linarith : p 0 + 2 ≤ x' + 2)]
      · nlinarith [sq_nonneg (p 1)]
  rcases le_or_gt (p 0) (1 / 2) with ha' | ha'
  · -- the point is fixed
    rw [phiZeroProfile_of_mem ⟨ha.le, ha'⟩, hfix]
    exact mk_mem_interior_twicePuncturedDisc h16 h1 h2
  · rw [phiZeroProfile_of_ge ha.le]
    rcases le_or_gt (5 / 2) (p 0) with hc | hc
    · -- the point is on the right of the right hole and is fixed
      rw [pushLeft_of_ge (by linarith), hfix]
      exact mk_mem_interior_twicePuncturedDisc h16 h1 h2
    · -- the point is on the left of the right hole and is pushed to the left
      have e1 := pushLeft_le (1 / 2) (p 0)
      have e2 := lt_pushLeft ha'
      have l1 : (1 - s) * p 0 + s * pushLeft (1 / 2) (p 0) ≤ p 0 := by nlinarith [hs.1]
      have l2 : 1 / 2 < (1 - s) * p 0 + s * pushLeft (1 / 2) (p 0) := by nlinarith [hs.1]
      have hleft : p 0 < 2 := by nlinarith
      generalize (1 - s) * p 0 + s * pushLeft (1 / 2) (p 0) = x' at l1 l2 ⊢
      refine mk_mem_interior_twicePuncturedDisc ?_ ?_ ?_
      · nlinarith [mul_self_le_mul_self (by linarith : 0 ≤ x') l1]
      · nlinarith [sq_nonneg (p 1)]
      · nlinarith [mul_self_le_mul_self (by linarith : 0 ≤ 2 - p 0)
          (by linarith : 2 - p 0 ≤ 2 - x')]

/-- The push of the plane by the profile, with parameter `1`, sends no point of the interior of
the twice-punctured disc to a point `(x, y)` with `|y| ≤ 5 / 8` and `3 / 4 ≤ x < 2` or
`-2 < x ≤ -3 / 4`. -/
theorem stripPush_phiZeroProfile_notMem {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ Opens.interior twicePuncturedDisc)
    (hy : |stripPush phiZeroProfile (1, p) 1| ≤ 5 / 8) :
    ¬ (3 / 4 ≤ stripPush phiZeroProfile (1, p) 0 ∧ stripPush phiZeroProfile (1, p) 0 < 2) ∧
      ¬ (-2 < stripPush phiZeroProfile (1, p) 0 ∧
        stripPush phiZeroProfile (1, p) 0 ≤ -3 / 4) := by
  rw [stripPush_apply_one] at hy
  rw [← euclidean_two_eta p] at hp
  obtain ⟨h16, h1, h2⟩ := sq_lt_of_mk_mem_interior_twicePuncturedDisc hp
  have hb : p 1 ^ 2 ≤ 25 / 64 := by
    have := abs_nonneg (p 1)
    rw [← sq_abs]
    nlinarith
  have e : stripPush phiZeroProfile (1, p) 0 = phiZeroProfile (p 0) := by
    rw [stripPush_one_of_abs_le _ hy]
    rfl
  rw [e]
  rcases le_or_gt (p 0) (-1 / 2) with ha | ha
  · rw [phiZeroProfile_of_le ha]
    rcases le_or_gt (p 0) (-5 / 2) with hc | hc
    · rw [pushRight_of_le (by linarith)]
      exact ⟨fun h => by linarith [h.1], fun h => by linarith [h.1]⟩
    · have hright : -3 / 2 ≤ p 0 := by nlinarith
      have e1 : -1 / 2 - 1 / 4 < pushRight (-1 / 2) (p 0) := lt_pushRight (by linarith)
      have e2 : pushRight (-1 / 2) (p 0) ≤ -1 / 2 := by
        rcases eq_or_lt_of_le ha with h | h
        · rw [h, pushRight_of_ge le_rfl]
        · exact (pushRight_lt h).le
      exact ⟨fun h => by linarith [h.1], fun h => by linarith [h.2]⟩
  rcases le_or_gt (p 0) (1 / 2) with ha' | ha'
  · rw [phiZeroProfile_of_mem ⟨ha.le, ha'⟩]
    exact ⟨fun h => by linarith [h.1], fun h => by linarith [h.2]⟩
  · rw [phiZeroProfile_of_ge ha.le]
    rcases le_or_gt (5 / 2) (p 0) with hc | hc
    · rw [pushLeft_of_ge (by linarith)]
      exact ⟨fun h => by linarith [h.2], fun h => by linarith [h.2]⟩
    · have hleft : p 0 ≤ 3 / 2 := by nlinarith
      have e1 : pushLeft (1 / 2) (p 0) < 1 / 2 + 1 / 4 := pushLeft_lt (by linarith)
      have e2 := lt_pushLeft ha'
      exact ⟨fun h => by linarith [h.1], fun h => by linarith [h.2]⟩

/-! ### The shrinking -/

/-- The parameter `1` of the families of pushes lies in `[0, 1]`. -/
private theorem one_mem_Icc_zero_one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩

/-- The point of the plane under the image of a point by the shrinking. -/
theorem coe_phiZeroShrink_fst (q : Opens.interior twicePuncturedDisc × ℝ) :
    ((phiZeroShrink q).1 : EuclideanSpace ℝ (Fin 2)) = stripPush phiZeroProfile (1, q.1) :=
  coe_ofPlaneMap_fst (fun _ hp => stripPush_phiZeroProfile_mem one_mem_Icc_zero_one hp) _ q

/-- The height of the image of a point by the shrinking. -/
theorem phiZeroShrink_snd (q : Opens.interior twicePuncturedDisc × ℝ) :
    (phiZeroShrink q).2 = heightSquash (1, q.2) :=
  rfl

/-- The shrinking is smooth. -/
theorem contMDiff_phiZeroShrink :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ phiZeroShrink :=
  contMDiff_ofPlaneMap
    ((contDiff_stripPush contDiff_phiZeroProfile).comp (contDiff_const.prodMk contDiff_id))
    (fun _ hp => stripPush_phiZeroProfile_mem one_mem_Icc_zero_one hp)
    (contDiff_heightSquash.comp (contDiff_const.prodMk contDiff_id))

/-- The shrinking is injective. -/
theorem injective_phiZeroShrink : Injective phiZeroShrink :=
  injective_ofPlaneMap (fun _ hp => stripPush_phiZeroProfile_mem one_mem_Icc_zero_one hp)
    (injective_stripPush strictMono_phiZeroProfile one_mem_Icc_zero_one).injOn
    (strictMono_heightSquash one_mem_Icc_zero_one).injective

/-- The shrinking preserves the orientation of the thickened disc. -/
theorem preserves_phiZeroShrink :
    (thickenedOrientation orientation).Preserves (thickenedOrientation orientation)
      phiZeroShrink :=
  preserves_ofPlaneMap
    ((contDiff_stripPush contDiff_phiZeroProfile).comp (contDiff_const.prodMk contDiff_id))
    (fun _ hp => stripPush_phiZeroProfile_mem one_mem_Icc_zero_one hp)
    (fun p _ => det_fderiv_stripPush_pos contDiff_phiZeroProfile deriv_phiZeroProfile_pos
      one_mem_Icc_zero_one p)
    (contDiff_heightSquash.comp (contDiff_const.prodMk contDiff_id))
    (deriv_heightSquash_pos one_mem_Icc_zero_one)

/-- **The shrinking is isotopic to the identity**: it induces the identity of the skein module
of the thickened twice-punctured disc. -/
theorem map_phiZeroShrink (R : Type*) [CommRing R] (A : Rˣ) :
    SkeinModule.map (thickenedOrientation orientation) (thickenedOrientation orientation) R A
      phiZeroShrink = LinearMap.id := by
  have key := map_ofPlaneMap_eq_of_family A (contDiff_stripPush contDiff_phiZeroProfile)
    contDiff_heightSquash (fun u hu _ hp => stripPush_phiZeroProfile_mem hu hp)
    (fun u hu => (injective_stripPush strictMono_phiZeroProfile hu).injOn)
    (fun u hu p _ => det_fderiv_stripPush_pos contDiff_phiZeroProfile deriv_phiZeroProfile_pos
      hu p)
    (fun u hu => deriv_heightSquash_pos hu)
  have e : ofPlaneMap (fun p => stripPush phiZeroProfile (0, p)) (fun z => heightSquash (0, z)) =
      id := by
    funext q
    refine Prod.ext (Subtype.ext ?_) (heightSquash_zero q.2)
    rw [coe_ofPlaneMap_fst (fun p hp => by rwa [stripPush_zero]), stripPush_zero]
    rfl
  rw [e, SkeinModule.map_id] at key
  exact key.symm

/-- The image of the shrinking lies at heights of absolute value less than `1 / 4`. -/
theorem abs_phiZeroShrink_snd_lt (q : Opens.interior twicePuncturedDisc × ℝ) :
    |(phiZeroShrink q).2| < 1 / 4 :=
  abs_heightSquash_one_lt q.2

/-- **The range of the shrinking does not meet the pushed-in curve.**  A point of the band at a
height of absolute value less than `1 / 4` lies over a point `(x, y)` with `|y| ≤ 5 / 8` and
`3 / 4 ≤ x < 2` or `-2 < x ≤ -3 / 4`, and the shrinking sends no point over such a point. -/
theorem disjoint_range_phiZeroShrink :
    Disjoint (range phiZeroShrink) (bandSet fun _ : Fin 1 => phiZeroBand) := by
  rw [Set.disjoint_left]
  rintro _ ⟨q, rfl⟩ ⟨_, t, s, hs, hq⟩
  have hz := abs_phiZeroShrink_snd_lt q
  have hx := coe_phiZeroShrink_fst q
  rw [← hq] at hz hx
  rw [phiZeroBand_snd] at hz
  rw [coe_phiZeroBand_fst] at hx
  have hx0 : stripPush phiZeroProfile (1, (q.1 : EuclideanSpace ℝ (Fin 2))) 0 =
      15 / 16 * cos (2 * π * t) := by
    rw [← hx]
    rfl
  have hx1 : stripPush phiZeroProfile (1, (q.1 : EuclideanSpace ℝ (Fin 2))) 1 =
      1 / 4 * sin (2 * π * t) := by
    rw [← hx]
    rfl
  have hcs := sin_sq_add_cos_sq (2 * π * t)
  rw [abs_lt] at hz
  rw [abs_le] at hs
  have hsin : |sin (2 * π * t)| < 1 / 4 := by
    rw [abs_lt]
    constructor <;> linarith
  have hsin2 : sin (2 * π * t) ^ 2 < 1 / 16 := by
    have := abs_nonneg (sin (2 * π * t))
    rw [← sq_abs]
    nlinarith
  have hy : |stripPush phiZeroProfile (1, (q.1 : EuclideanSpace ℝ (Fin 2))) 1| ≤ 5 / 8 := by
    rw [hx1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    linarith
  obtain ⟨h1, h2⟩ := stripPush_phiZeroProfile_notMem q.1.2 hy
  rw [hx0] at h1 h2
  have hcos2 : 15 / 16 < cos (2 * π * t) ^ 2 := by linarith
  rcases le_or_gt 0 (cos (2 * π * t)) with hc | hc
  · refine h1 ⟨?_, ?_⟩
    · nlinarith
    · nlinarith [cos_le_one (2 * π * t)]
  · refine h2 ⟨?_, ?_⟩
    · nlinarith [neg_one_le_cos (2 * π * t)]
    · nlinarith

end Skein.TwicePuncturedDisc
