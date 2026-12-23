/-
The shrinking of the thickened twice-punctured disc for the curve `Φ₃`.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc.PhiArcKnots
import Canon.Lemmas.Skein.TwicePuncturedDisc.PolarLoop

/-!
# The shrinking for the curve `Φ₃`

The curve `Φ₃` changes faces of the thickened twice-punctured disc along the outer wall, at the
two ends `(0, 4)` and `(0, -4)` of the vertical diameter.  Before the curve is inserted next to
a link, the link is moved out of its way by `Skein.TwicePuncturedDisc.phiThreeShrink`: every
height is squeezed into `(-1 / 4, 1 / 4)`, and inside the strip `|x| < 3 / 4` about the vertical
axis the points next to the two ends of the diameter slide along the vertical lines towards the
centre.  The strip stays clear of both holes, so only the outer circle has to be watched.

The map of the plane used here is the push along the first coordinate of
`Canon/Lemmas/Skein/TwicePuncturedDisc/StripPush.lean`, conjugated by the exchange of the two
coordinates.  The exchange is a linear involution, so that the conjugate inherits smoothness,
injectivity and the sign of the Jacobian determinant from the push.

## Main results

* `Skein.TwicePuncturedDisc.swapPush_phiThreeProfile_mem`: the conjugated pushes map the
  interior of the twice-punctured disc into itself.
* `Skein.TwicePuncturedDisc.swapPush_phiThreeProfile_notMem`: the pushed disc misses the points
  `(x, y)` with `|x| ≤ 5 / 8` and `15 / 4 ≤ |y|`.
* `Skein.TwicePuncturedDisc.contMDiff_phiThreeShrink`, `injective_phiThreeShrink`,
  `preserves_phiThreeShrink`: the shrinking is a smooth injective map which preserves the
  orientation.
* `Skein.TwicePuncturedDisc.map_phiThreeShrink`: it induces the identity of the skein module.
* `Skein.TwicePuncturedDisc.disjoint_range_phiThreeShrink`: its range does not meet the band of
  the pushed-in curve.
-/

open scoped Manifold ContDiff
open Set Real Function TopologicalSpace

noncomputable section

namespace Skein.TwicePuncturedDisc

/-! ### The profile -/

/-- Above `-7 / 2` the profile is the push to the left at `7 / 2`. -/
theorem phiThreeProfile_of_ge {y : ℝ} (h : -7 / 2 ≤ y) :
    phiThreeProfile y = pushLeft (7 / 2) y := by
  unfold phiThreeProfile
  rw [pushRight_of_ge h]

/-- Below `-7 / 2` the profile is the push to the right at `-7 / 2`. -/
theorem phiThreeProfile_of_le {y : ℝ} (h : y ≤ -7 / 2) :
    phiThreeProfile y = pushRight (-7 / 2) y := by
  unfold phiThreeProfile
  rcases eq_or_lt_of_le h with rfl | h'
  · rw [pushRight_of_ge le_rfl, pushLeft_of_le (by norm_num)]
  · exact pushLeft_of_le (by linarith [pushRight_lt h'])

/-- The profile fixes the points of `[-7 / 2, 7 / 2]`. -/
theorem phiThreeProfile_of_mem {y : ℝ} (h : y ∈ Icc (-7 / 2 : ℝ) (7 / 2)) :
    phiThreeProfile y = y := by
  rw [phiThreeProfile_of_ge h.1, pushLeft_of_le h.2]

/-- The profile is smooth. -/
theorem contDiff_phiThreeProfile : ContDiff ℝ ∞ phiThreeProfile :=
  (contDiff_pushLeft _).comp (contDiff_pushRight _)

/-- The profile has positive derivative. -/
theorem deriv_phiThreeProfile_pos (x : ℝ) : 0 < deriv phiThreeProfile x :=
  Collar.deriv_comp_pos ((contDiff_pushLeft _).differentiable (by simp))
    ((contDiff_pushRight _).differentiable (by simp)) (deriv_pushLeft_pos _)
    (deriv_pushRight_pos _) x

/-- The profile is strictly increasing. -/
theorem strictMono_phiThreeProfile : StrictMono phiThreeProfile :=
  strictMono_of_deriv_pos deriv_phiThreeProfile_pos

/-- The profile keeps the points below `-7 / 2` below `-7 / 2`. -/
theorem phiThreeProfile_le_of_le {y : ℝ} (h : y ≤ -7 / 2) : phiThreeProfile y ≤ -7 / 2 := by
  have h' := strictMono_phiThreeProfile.monotone h
  rwa [phiThreeProfile_of_mem ⟨le_rfl, by norm_num⟩] at h'

/-! ### The exchange of the two coordinates -/

/-- The exchange of the two coordinates is an involution. -/
theorem coordSwap_coordSwap (p : EuclideanSpace ℝ (Fin 2)) : coordSwap (coordSwap p) = p :=
  euclidean_two_eta p

/-- The exchange of the two coordinates as a continuous linear map of the plane. -/
def coordSwapCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := coordSwap
      map_add' := fun p q => by
        ext i
        fin_cases i <;> simp [coordSwap]
      map_smul' := fun c p => by
        ext i
        fin_cases i <;> simp [coordSwap] }

/-- The exchange of the two coordinates is smooth. -/
theorem contDiff_coordSwap : ContDiff ℝ ∞ coordSwap :=
  coordSwapCLM.contDiff

/-- The exchange of the two coordinates has determinant of square `1`. -/
theorem det_coordSwapCLM_mul_self :
    LinearMap.det (coordSwapCLM : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) *
      LinearMap.det (coordSwapCLM : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      1 := by
  have h : (coordSwapCLM : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ∘ₗ
      (coordSwapCLM : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = LinearMap.id :=
    LinearMap.ext coordSwap_coordSwap
  rw [← LinearMap.det_comp, h, LinearMap.det_id]

/-! ### The pushes along the second coordinate -/

/-- The family of the pushes along the second coordinate by a smooth reparametrisation is smooth
in the parameter and the point together. -/
theorem contDiff_swapPush {P : ℝ → ℝ} (hP : ContDiff ℝ ∞ P) :
    ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 2) =>
      coordSwap (stripPush P (q.1, coordSwap q.2)) :=
  contDiff_coordSwap.comp
    ((contDiff_stripPush hP).comp (contDiff_fst.prodMk (contDiff_coordSwap.comp contDiff_snd)))

/-- The pushes along the second coordinate by a strictly increasing reparametrisation, with
parameter in `[0, 1]`, are injective. -/
theorem injective_swapPush {P : ℝ → ℝ} (hP : StrictMono P) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    Injective fun p : EuclideanSpace ℝ (Fin 2) => coordSwap (stripPush P (u, coordSwap p)) :=
  have hs : Injective coordSwap := LeftInverse.injective coordSwap_coordSwap
  hs.comp ((injective_stripPush hP hu).comp hs)

/-- The pushes along the second coordinate by a smooth reparametrisation with positive
derivative, with parameter in `[0, 1]`, have positive Jacobian determinant: the determinant is
that of the push along the first coordinate at the exchanged point. -/
theorem det_fderiv_swapPush_pos {P : ℝ → ℝ} (hP : ContDiff ℝ ∞ P) (hd : ∀ x, 0 < deriv P x)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (p : EuclideanSpace ℝ (Fin 2)) :
    0 < (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 2) =>
      coordSwap (stripPush P (u, coordSwap p))) p).det := by
  have hf : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) => stripPush P (u, x))
      (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 2) => stripPush P (u, x)) (coordSwap p))
      (coordSwap p) :=
    (hasFDerivAt_stripPush hP u (coordSwap p)).differentiableAt.hasFDerivAt
  have h : HasFDerivAt
      (fun p : EuclideanSpace ℝ (Fin 2) => coordSwap (stripPush P (u, coordSwap p)))
      (coordSwapCLM.comp ((fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 2) => stripPush P (u, x))
        (coordSwap p)).comp coordSwapCLM)) p :=
    coordSwapCLM.hasFDerivAt.comp p (hf.comp p coordSwapCLM.hasFDerivAt)
  have hpos := det_fderiv_stripPush_pos hP hd hu (coordSwap p)
  rw [ContinuousLinearMap.det] at hpos
  rw [h.fderiv, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, LinearMap.det_comp, mul_left_comm,
    det_coordSwapCLM_mul_self, mul_one]
  exact hpos

/-- The pushes of the plane along the second coordinate by the profile, with parameter in
`[0, 1]`, map the interior of the twice-punctured disc into itself. -/
theorem swapPush_phiThreeProfile_mem {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ Opens.interior twicePuncturedDisc) :
    coordSwap (stripPush phiThreeProfile (u, coordSwap p)) ∈
      Opens.interior twicePuncturedDisc := by
  rcases le_or_gt (3 / 4) |p 0| with hx | hx
  · rwa [stripPush_of_le_abs _ _ (p := coordSwap p) hx, coordSwap_coordSwap]
  rw [← euclidean_two_eta p] at hp
  obtain ⟨h16, -, -⟩ := sq_lt_of_mk_mem_interior_twicePuncturedDisc hp
  have hb : p 0 ^ 2 < 9 / 16 := by
    have := abs_nonneg (p 0)
    rw [← sq_abs]
    nlinarith
  obtain ⟨s, hs, hy⟩ := exists_stripPush_apply_zero phiThreeProfile hu (coordSwap p)
  have hy' : stripPush phiThreeProfile (u, coordSwap p) 0 =
      (1 - s) * p 1 + s * phiThreeProfile (p 1) := hy
  have e : coordSwap (stripPush phiThreeProfile (u, coordSwap p)) =
      !₂[p 0, (1 - s) * p 1 + s * phiThreeProfile (p 1)] := by
    rw [← hy']
    rfl
  rw [e]
  have hs1 : 0 ≤ 1 - s := sub_nonneg.2 hs.2
  rcases le_or_gt (p 1) (-7 / 2) with ha | ha
  · -- the point is pushed up, and stays below `-7 / 2`
    have e1 : p 1 ≤ phiThreeProfile (p 1) := by
      rw [phiThreeProfile_of_le ha]
      exact le_pushRight _ _
    have e2 := phiThreeProfile_le_of_le ha
    have l1 : p 1 ≤ (1 - s) * p 1 + s * phiThreeProfile (p 1) := by nlinarith [hs.1]
    have l2 : (1 - s) * p 1 + s * phiThreeProfile (p 1) ≤ -7 / 2 := by nlinarith [hs.1]
    refine mk_mem_interior_twicePuncturedDisc ?_ ?_ ?_ <;> nlinarith
  rcases le_or_gt (p 1) (7 / 2) with ha' | ha'
  · -- the point is fixed
    rw [phiThreeProfile_of_mem ⟨ha.le, ha'⟩]
    have e' : (1 - s) * p 1 + s * p 1 = p 1 := by ring
    rwa [e']
  · -- the point is pushed down, and stays above `7 / 2`
    rw [phiThreeProfile_of_ge ha.le]
    have e1 := pushLeft_le (7 / 2) (p 1)
    have e2 := lt_pushLeft ha'
    have l1 : (1 - s) * p 1 + s * pushLeft (7 / 2) (p 1) ≤ p 1 := by nlinarith [hs.1]
    have l2 : 7 / 2 < (1 - s) * p 1 + s * pushLeft (7 / 2) (p 1) := by nlinarith [hs.1]
    refine mk_mem_interior_twicePuncturedDisc ?_ ?_ ?_ <;> nlinarith

/-- The push of the plane along the second coordinate by the profile, with parameter `1`, sends
no point of the interior of the twice-punctured disc to a point `(x, y)` with `|x| ≤ 5 / 8` and
`15 / 4 ≤ y` or `y ≤ -15 / 4`. -/
theorem swapPush_phiThreeProfile_notMem {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ Opens.interior twicePuncturedDisc)
    (hx : |coordSwap (stripPush phiThreeProfile (1, coordSwap p)) 0| ≤ 5 / 8) :
    ¬ (15 / 4 ≤ coordSwap (stripPush phiThreeProfile (1, coordSwap p)) 1) ∧
      ¬ (coordSwap (stripPush phiThreeProfile (1, coordSwap p)) 1 ≤ -15 / 4) := by
  have hx' : |coordSwap p 1| ≤ 5 / 8 := hx
  rw [← euclidean_two_eta p] at hp
  obtain ⟨h16, -, -⟩ := sq_lt_of_mk_mem_interior_twicePuncturedDisc hp
  have e : coordSwap (stripPush phiThreeProfile (1, coordSwap p)) 1 =
      phiThreeProfile (p 1) := by
    rw [stripPush_one_of_abs_le _ hx']
    rfl
  rw [e]
  have hlo : -4 < p 1 := by nlinarith [sq_nonneg (p 0)]
  have hhi : p 1 < 4 := by nlinarith [sq_nonneg (p 0)]
  rcases le_or_gt (p 1) (-7 / 2) with ha | ha
  · have e1 : -7 / 2 - 1 / 4 < phiThreeProfile (p 1) := by
      rw [phiThreeProfile_of_le ha]
      exact lt_pushRight (by linarith)
    have e2 := phiThreeProfile_le_of_le ha
    exact ⟨not_le.2 (by linarith), not_le.2 (by linarith)⟩
  rcases le_or_gt (p 1) (7 / 2) with ha' | ha'
  · rw [phiThreeProfile_of_mem ⟨ha.le, ha'⟩]
    exact ⟨not_le.2 (by linarith), not_le.2 (by linarith)⟩
  · rw [phiThreeProfile_of_ge ha.le]
    have e1 : pushLeft (7 / 2) (p 1) < 7 / 2 + 1 / 4 := pushLeft_lt (by linarith)
    have e2 := lt_pushLeft ha'
    exact ⟨not_le.2 (by linarith), not_le.2 (by linarith)⟩

/-! ### The shrinking -/

/-- The point of the plane under the image of a point by the shrinking. -/
theorem coe_phiThreeShrink_fst (q : Opens.interior twicePuncturedDisc × ℝ) :
    ((phiThreeShrink q).1 : EuclideanSpace ℝ (Fin 2)) =
      coordSwap (stripPush phiThreeProfile (1, coordSwap q.1)) :=
  coe_ofPlaneMap_fst
    (fun _ hp => swapPush_phiThreeProfile_mem (right_mem_Icc.2 zero_le_one) hp) _ q

/-- The height of the image of a point by the shrinking. -/
theorem phiThreeShrink_snd (q : Opens.interior twicePuncturedDisc × ℝ) :
    (phiThreeShrink q).2 = heightSquash (1, q.2) :=
  rfl

/-- The shrinking is smooth. -/
theorem contMDiff_phiThreeShrink :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ phiThreeShrink :=
  contMDiff_ofPlaneMap
    ((contDiff_swapPush contDiff_phiThreeProfile).comp (contDiff_const.prodMk contDiff_id))
    (fun _ hp => swapPush_phiThreeProfile_mem (right_mem_Icc.2 zero_le_one) hp)
    (contDiff_heightSquash.comp (contDiff_const.prodMk contDiff_id))

/-- The shrinking is injective. -/
theorem injective_phiThreeShrink : Injective phiThreeShrink :=
  injective_ofPlaneMap
    (fun _ hp => swapPush_phiThreeProfile_mem (right_mem_Icc.2 zero_le_one) hp)
    (injective_swapPush strictMono_phiThreeProfile (right_mem_Icc.2 zero_le_one)).injOn
    (strictMono_heightSquash (right_mem_Icc.2 zero_le_one)).injective

/-- The shrinking preserves the orientation of the thickened disc. -/
theorem preserves_phiThreeShrink :
    (thickenedOrientation orientation).Preserves (thickenedOrientation orientation)
      phiThreeShrink :=
  preserves_ofPlaneMap
    ((contDiff_swapPush contDiff_phiThreeProfile).comp (contDiff_const.prodMk contDiff_id))
    (fun _ hp => swapPush_phiThreeProfile_mem (right_mem_Icc.2 zero_le_one) hp)
    (fun p _ => det_fderiv_swapPush_pos contDiff_phiThreeProfile deriv_phiThreeProfile_pos
      (right_mem_Icc.2 zero_le_one) p)
    (contDiff_heightSquash.comp (contDiff_const.prodMk contDiff_id))
    (deriv_heightSquash_pos (right_mem_Icc.2 zero_le_one))

/-- **The shrinking is isotopic to the identity**: it induces the identity of the skein module
of the thickened twice-punctured disc. -/
theorem map_phiThreeShrink (R : Type*) [CommRing R] (A : Rˣ) :
    SkeinModule.map (thickenedOrientation orientation) (thickenedOrientation orientation) R A
      phiThreeShrink = LinearMap.id := by
  have key := map_ofPlaneMap_eq_of_family A (contDiff_swapPush contDiff_phiThreeProfile)
    contDiff_heightSquash (fun u hu _ hp => swapPush_phiThreeProfile_mem hu hp)
    (fun u hu => (injective_swapPush strictMono_phiThreeProfile hu).injOn)
    (fun u hu p _ => det_fderiv_swapPush_pos contDiff_phiThreeProfile deriv_phiThreeProfile_pos
      hu p)
    (fun u hu => deriv_heightSquash_pos hu)
  have e : ofPlaneMap (fun p => coordSwap (stripPush phiThreeProfile (0, coordSwap p)))
      (fun z => heightSquash (0, z)) = id := by
    funext q
    refine Prod.ext (Subtype.ext ?_) (heightSquash_zero q.2)
    rw [coe_ofPlaneMap_fst (fun p hp => by rwa [stripPush_zero, coordSwap_coordSwap]),
      stripPush_zero, coordSwap_coordSwap]
    rfl
  rw [e, SkeinModule.map_id] at key
  exact key.symm

/-- The image of the shrinking lies at heights of absolute value less than `1 / 4`. -/
theorem abs_phiThreeShrink_snd_lt (q : Opens.interior twicePuncturedDisc × ℝ) :
    |(phiThreeShrink q).2| < 1 / 4 :=
  abs_heightSquash_one_lt q.2

/-- **The range of the shrinking does not meet the pushed-in curve.**  A point of the band at a
height of absolute value less than `1 / 4` lies over a point `(x, y)` with `|x| ≤ 5 / 8` and
`15 / 4 ≤ y` or `y ≤ -15 / 4`, and the shrinking sends no point over such a point. -/
theorem disjoint_range_phiThreeShrink :
    Disjoint (range phiThreeShrink) (bandSet fun _ : Fin 1 => phiThreeBand) := by
  rw [Set.disjoint_left]
  rintro _ ⟨q, rfl⟩ ⟨_, t, s, hs, hq⟩
  have hz := abs_phiThreeShrink_snd_lt q
  have hx := coe_phiThreeShrink_fst q
  rw [← hq] at hz hx
  rw [phiThreeBand_snd] at hz
  rw [coe_phiThreeBand_fst] at hx
  have hx0 : coordSwap (stripPush phiThreeProfile
      (1, coordSwap (q.1 : EuclideanSpace ℝ (Fin 2)))) 0 = 1 / 4 * cos (2 * π * t) := by
    rw [← hx]
    rfl
  have hx1 : coordSwap (stripPush phiThreeProfile
      (1, coordSwap (q.1 : EuclideanSpace ℝ (Fin 2)))) 1 = 63 / 16 * sin (2 * π * t) := by
    rw [← hx]
    rfl
  have hcs := sin_sq_add_cos_sq (2 * π * t)
  rw [abs_lt] at hz
  rw [abs_le] at hs
  have hcos : |cos (2 * π * t)| < 1 / 4 := by
    rw [abs_lt]
    constructor <;> linarith
  have hcos2 : cos (2 * π * t) ^ 2 < 1 / 16 := by
    have := abs_nonneg (cos (2 * π * t))
    rw [← sq_abs]
    nlinarith
  have hxabs : |coordSwap (stripPush phiThreeProfile
      (1, coordSwap (q.1 : EuclideanSpace ℝ (Fin 2)))) 0| ≤ 5 / 8 := by
    rw [hx0, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    linarith
  obtain ⟨h1, h2⟩ := swapPush_phiThreeProfile_notMem q.1.2 hxabs
  rw [hx1] at h1 h2
  have hsin2 : 15 / 16 < sin (2 * π * t) ^ 2 := by linarith
  rcases le_or_gt 0 (sin (2 * π * t)) with hc | hc
  · exact h1 (by nlinarith)
  · exact h2 (by nlinarith)

end Skein.TwicePuncturedDisc
