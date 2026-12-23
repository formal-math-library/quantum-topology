/-
The shrinking of the thickened twice-punctured disc for the curve `Φ₁`.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc.PhiArcKnots
import Canon.Lemmas.Skein.TwicePuncturedDisc.PolarLoop

/-!
# The shrinking for the curve `Φ₁`

The arc `α₁` joins the outer circle at `(-4, 0)` to the left hole at `(-3, 0)`, and the curve
`Φ₁` pushed into the thickened disc is the knot `Skein.TwicePuncturedDisc.phiOneBand` over a thin
ellipse about `(-7 / 2, 0)`.  Before this knot is put next to a link, the link is moved by
`Skein.TwicePuncturedDisc.phiOneShrink`: the heights are squeezed into `(-1 / 4, 1 / 4)` and, in
the strip `|y| < 3 / 4`, the first coordinate is reparametrised by
`Skein.TwicePuncturedDisc.phiOneProfile`, which draws the points on both sides of `-7 / 2`
towards `-7 / 2`, away from the two walls at the ends of the arc.

This file checks what the insertion of the curve needs from the shrinking.

## Main results

* `Skein.TwicePuncturedDisc.stripPush_phiOneProfile_mem`: the pushes by the profile keep the
  interior of the twice-punctured disc.
* `Skein.TwicePuncturedDisc.stripPush_phiOneProfile_notMem`: after the full push no point of the
  strip `|y| ≤ 5 / 8` has first coordinate `≤ -15 / 4` or in `[-13 / 4, -3]`.
* `Skein.TwicePuncturedDisc.contMDiff_phiOneShrink`, `injective_phiOneShrink`,
  `preserves_phiOneShrink`: the shrinking is a smooth injective map that preserves the
  orientation.
* `Skein.TwicePuncturedDisc.map_phiOneShrink`: it acts as the identity on the skein module.
* `Skein.TwicePuncturedDisc.disjoint_range_phiOneShrink`: its range misses the band of `Φ₁`.
-/

open scoped Manifold ContDiff
open Set Real Function TopologicalSpace

noncomputable section

namespace Skein.TwicePuncturedDisc

/-! ### The profile -/

/-- On the right of `-7 / 2` the profile is the push to the left at `-7 / 2`. -/
theorem phiOneProfile_of_ge {x : ℝ} (h : -7 / 2 ≤ x) :
    phiOneProfile x = pushLeft (-7 / 2) x := by
  unfold phiOneProfile
  rw [pushRight_of_ge h]

/-- On the left of `-7 / 2` the push to the right at `-7 / 2` stays on the left of `-7 / 2`. -/
theorem pushRight_phiOne_le {x : ℝ} (h : x ≤ -7 / 2) : pushRight (-7 / 2) x ≤ -7 / 2 := by
  rcases eq_or_lt_of_le h with rfl | h'
  · rw [pushRight_of_ge le_rfl]
  · exact (pushRight_lt h').le

/-- On the left of `-7 / 2` the profile is the push to the right at `-7 / 2`. -/
theorem phiOneProfile_of_le {x : ℝ} (h : x ≤ -7 / 2) :
    phiOneProfile x = pushRight (-7 / 2) x := by
  unfold phiOneProfile
  exact pushLeft_of_le (pushRight_phiOne_le h)

/-- The profile is smooth. -/
theorem contDiff_phiOneProfile : ContDiff ℝ ∞ phiOneProfile :=
  (contDiff_pushLeft _).comp (contDiff_pushRight _)

/-- The profile has positive derivative. -/
theorem deriv_phiOneProfile_pos (x : ℝ) : 0 < deriv phiOneProfile x :=
  Collar.deriv_comp_pos ((contDiff_pushLeft _).differentiable (by simp))
    ((contDiff_pushRight _).differentiable (by simp)) (deriv_pushLeft_pos _)
    (deriv_pushRight_pos _) x

/-- The profile is strictly increasing. -/
theorem strictMono_phiOneProfile : StrictMono phiOneProfile :=
  strictMono_of_deriv_pos deriv_phiOneProfile_pos

/-! ### The pushes of the plane by the profile -/

/-- The pushes of the plane by the profile, with parameter in `[0, 1]`, map the interior of the
twice-punctured disc into itself. -/
theorem stripPush_phiOneProfile_mem {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ Opens.interior twicePuncturedDisc) :
    stripPush phiOneProfile (u, p) ∈ Opens.interior twicePuncturedDisc := by
  rcases le_or_gt (3 / 4) |p 1| with hy | hy
  · rwa [stripPush_of_le_abs _ _ hy]
  rw [← euclidean_two_eta p] at hp
  obtain ⟨h16, h1, h2⟩ := sq_lt_of_mk_mem_interior_twicePuncturedDisc hp
  have hb : p 1 ^ 2 < 9 / 16 := by
    have := abs_nonneg (p 1)
    rw [← sq_abs]
    nlinarith
  obtain ⟨s, hs, hx⟩ := exists_stripPush_apply_zero phiOneProfile hu p
  rw [← euclidean_two_eta (stripPush phiOneProfile (u, p)), stripPush_apply_one, hx]
  have hs1 : 0 ≤ 1 - s := sub_nonneg.2 hs.2
  rcases le_or_gt (p 0) (-7 / 2) with ha | ha
  · -- next to the outer wall: the point moves to the right and does not pass `-7 / 2`
    rw [phiOneProfile_of_le ha]
    have e1 := le_pushRight (-7 / 2) (p 0)
    have e2 := pushRight_phiOne_le ha
    have l1 : p 0 ≤ (1 - s) * p 0 + s * pushRight (-7 / 2) (p 0) := by nlinarith [hs.1]
    have l2 : (1 - s) * p 0 + s * pushRight (-7 / 2) (p 0) ≤ -7 / 2 := by nlinarith [hs.1]
    refine mk_mem_interior_twicePuncturedDisc ?_ ?_ ?_ <;> nlinarith
  · rw [phiOneProfile_of_ge ha.le]
    rcases le_or_gt (-3 / 2) (p 0) with hc | hc
    · -- far from the arc nothing moves
      rw [pushLeft_of_ge (by linarith)]
      have e : (1 - s) * p 0 + s * p 0 = p 0 := by ring
      rw [e]
      exact mk_mem_interior_twicePuncturedDisc h16 h1 h2
    · -- next to the left hole: the point moves to the left and does not pass `-7 / 2`
      have e1 := pushLeft_le (-7 / 2) (p 0)
      have e2 := lt_pushLeft ha
      have l1 : (1 - s) * p 0 + s * pushLeft (-7 / 2) (p 0) ≤ p 0 := by nlinarith [hs.1]
      have l2 : -7 / 2 < (1 - s) * p 0 + s * pushLeft (-7 / 2) (p 0) := by nlinarith [hs.1]
      have hleft : p 0 < -2 := by nlinarith
      refine mk_mem_interior_twicePuncturedDisc ?_ ?_ ?_ <;> nlinarith

/-- The push of the plane by the profile, with parameter `1`, sends no point of the interior of
the twice-punctured disc to a point `(x, y)` with `|y| ≤ 5 / 8` and `x ≤ -15 / 4` or
`-13 / 4 ≤ x ≤ -3`. -/
theorem stripPush_phiOneProfile_notMem {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ Opens.interior twicePuncturedDisc)
    (hy : |stripPush phiOneProfile (1, p) 1| ≤ 5 / 8) :
    ¬ (stripPush phiOneProfile (1, p) 0 ≤ -15 / 4) ∧
      ¬ (-13 / 4 ≤ stripPush phiOneProfile (1, p) 0 ∧
        stripPush phiOneProfile (1, p) 0 ≤ -3) := by
  rw [stripPush_apply_one] at hy
  rw [← euclidean_two_eta p] at hp
  obtain ⟨h16, h1, h2⟩ := sq_lt_of_mk_mem_interior_twicePuncturedDisc hp
  have hb : p 1 ^ 2 ≤ 25 / 64 := by
    have := abs_nonneg (p 1)
    rw [← sq_abs]
    nlinarith
  have e : stripPush phiOneProfile (1, p) 0 = phiOneProfile (p 0) := by
    rw [stripPush_one_of_abs_le _ hy]
    rfl
  rw [e]
  rcases le_or_gt (p 0) (-7 / 2) with ha | ha
  · rw [phiOneProfile_of_le ha]
    have e1 : -7 / 2 - 1 / 4 < pushRight (-7 / 2) (p 0) := lt_pushRight (by nlinarith)
    have e2 := pushRight_phiOne_le ha
    exact ⟨fun h => by linarith, fun h => by linarith [h.1]⟩
  · rw [phiOneProfile_of_ge ha.le]
    rcases le_or_gt (-3 / 2) (p 0) with hc | hc
    · rw [pushLeft_of_ge (by linarith)]
      exact ⟨fun h => by linarith, fun h => by linarith [h.2]⟩
    · have hleft : p 0 ≤ -5 / 2 := by nlinarith
      have e1 : pushLeft (-7 / 2) (p 0) < -7 / 2 + 1 / 4 := pushLeft_lt (by linarith)
      have e2 := lt_pushLeft ha
      exact ⟨fun h => by linarith, fun h => by linarith [h.1]⟩

/-! ### The shrinking -/

/-- The parameter `1` of the families of pushes lies in `[0, 1]`. -/
private theorem phiOne_one_mem_Icc : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩

/-- The point of the plane under the image of a point by the shrinking. -/
theorem coe_phiOneShrink_fst (q : Opens.interior twicePuncturedDisc × ℝ) :
    ((phiOneShrink q).1 : EuclideanSpace ℝ (Fin 2)) = stripPush phiOneProfile (1, q.1) :=
  coe_ofPlaneMap_fst (fun _ hp => stripPush_phiOneProfile_mem phiOne_one_mem_Icc hp) _ q

/-- The height of the image of a point by the shrinking. -/
theorem phiOneShrink_snd (q : Opens.interior twicePuncturedDisc × ℝ) :
    (phiOneShrink q).2 = heightSquash (1, q.2) :=
  rfl

/-- The shrinking is smooth. -/
theorem contMDiff_phiOneShrink :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ phiOneShrink :=
  contMDiff_ofPlaneMap
    ((contDiff_stripPush contDiff_phiOneProfile).comp (contDiff_const.prodMk contDiff_id))
    (fun _ hp => stripPush_phiOneProfile_mem phiOne_one_mem_Icc hp)
    (contDiff_heightSquash.comp (contDiff_const.prodMk contDiff_id))

/-- The shrinking is injective. -/
theorem injective_phiOneShrink : Injective phiOneShrink :=
  injective_ofPlaneMap (fun _ hp => stripPush_phiOneProfile_mem phiOne_one_mem_Icc hp)
    (injective_stripPush strictMono_phiOneProfile phiOne_one_mem_Icc).injOn
    (strictMono_heightSquash phiOne_one_mem_Icc).injective

/-- The shrinking preserves the orientation of the thickened disc. -/
theorem preserves_phiOneShrink :
    (thickenedOrientation orientation).Preserves (thickenedOrientation orientation)
      phiOneShrink :=
  preserves_ofPlaneMap
    ((contDiff_stripPush contDiff_phiOneProfile).comp (contDiff_const.prodMk contDiff_id))
    (fun _ hp => stripPush_phiOneProfile_mem phiOne_one_mem_Icc hp)
    (fun p _ => det_fderiv_stripPush_pos contDiff_phiOneProfile deriv_phiOneProfile_pos
      phiOne_one_mem_Icc p)
    (contDiff_heightSquash.comp (contDiff_const.prodMk contDiff_id))
    (deriv_heightSquash_pos phiOne_one_mem_Icc)

/-- **The shrinking is isotopic to the identity**: it induces the identity of the skein module
of the thickened twice-punctured disc. -/
theorem map_phiOneShrink (R : Type*) [CommRing R] (A : Rˣ) :
    SkeinModule.map (thickenedOrientation orientation) (thickenedOrientation orientation) R A
      phiOneShrink = LinearMap.id := by
  have key := map_ofPlaneMap_eq_of_family A (contDiff_stripPush contDiff_phiOneProfile)
    contDiff_heightSquash (fun u hu _ hp => stripPush_phiOneProfile_mem hu hp)
    (fun u hu => (injective_stripPush strictMono_phiOneProfile hu).injOn)
    (fun u hu p _ => det_fderiv_stripPush_pos contDiff_phiOneProfile deriv_phiOneProfile_pos
      hu p)
    (fun u hu => deriv_heightSquash_pos hu)
  have e : ofPlaneMap (fun p => stripPush phiOneProfile (0, p)) (fun z => heightSquash (0, z)) =
      id := by
    funext q
    refine Prod.ext (Subtype.ext ?_) (heightSquash_zero q.2)
    rw [coe_ofPlaneMap_fst (fun p hp => by rwa [stripPush_zero]), stripPush_zero]
    rfl
  rw [e, SkeinModule.map_id] at key
  exact key.symm

/-- The image of the shrinking lies at heights of absolute value less than `1 / 4`. -/
theorem abs_phiOneShrink_snd_lt (q : Opens.interior twicePuncturedDisc × ℝ) :
    |(phiOneShrink q).2| < 1 / 4 :=
  abs_heightSquash_one_lt q.2

/-- **The range of the shrinking does not meet the pushed-in curve.**  A point of the band at a
height of absolute value less than `1 / 4` has `|sin θ| < 1 / 4`; it lies over a point `(x, y)`
with `|y| ≤ 5 / 8` and `x ≤ -15 / 4` or `-13 / 4 ≤ x ≤ -3`, and the shrinking sends no point
over such a point. -/
theorem disjoint_range_phiOneShrink :
    Disjoint (range phiOneShrink) (bandSet fun _ : Fin 1 => phiOneBand) := by
  rw [Set.disjoint_left]
  rintro _ ⟨q, rfl⟩ ⟨_, t, s, hs, hq⟩
  have hz := abs_phiOneShrink_snd_lt q
  have hx := coe_phiOneShrink_fst q
  rw [← hq] at hz hx
  rw [phiOneBand_snd] at hz
  rw [coe_phiOneBand_fst] at hx
  have hx0 : stripPush phiOneProfile (1, (q.1 : EuclideanSpace ℝ (Fin 2))) 0 =
      -7 / 2 + 7 / 16 * cos (2 * π * t) := by
    rw [← hx]
    rfl
  have hx1 : stripPush phiOneProfile (1, (q.1 : EuclideanSpace ℝ (Fin 2))) 1 =
      1 / 8 * sin (2 * π * t) := by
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
  have hy : |stripPush phiOneProfile (1, (q.1 : EuclideanSpace ℝ (Fin 2))) 1| ≤ 5 / 8 := by
    rw [hx1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    linarith
  obtain ⟨h1, h2⟩ := stripPush_phiOneProfile_notMem q.1.2 hy
  rw [hx0] at h1 h2
  have hcos2 : 15 / 16 < cos (2 * π * t) ^ 2 := by linarith
  rcases le_or_gt 0 (cos (2 * π * t)) with hc | hc
  · -- the end of the ellipse next to the left hole
    refine h2 ⟨?_, ?_⟩
    · nlinarith
    · nlinarith [cos_le_one (2 * π * t)]
  · -- the end of the ellipse next to the outer wall
    refine h1 ?_
    nlinarith

end Skein.TwicePuncturedDisc
