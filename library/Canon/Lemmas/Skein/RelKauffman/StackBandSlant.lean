/-
A slanted band between two framed points of the cylinder at different heights.
-/
import Canon.Skein.RelativeKauffman
import Canon.Lemmas.Skein.RelKauffman.StackBand

/-!
# A slanted band between framed points at different heights

In the cylinder `D² × I`, the set of points `p` of `ℝ³` with `p 0 ^ 2 + p 1 ^ 2 ≤ 1` and
`0 ≤ p 2 ≤ 1`, a band in the plane `x = 0` whose centre line is the graph `z = c + h y` of a
smooth function joins the interval about the height `c + h 1` on the top line `x = 0`, `y = 1`
to the interval about the height `c + h (-1)` on the bottom line `x = 0`, `y = -1`.  For the
function `h y = (c₁ - c₀) σ(y)`, where `σ(y) = Real.smoothTransition (1 / 2 - y)` is `0` for
`y ≥ 1 / 2` and `1` for `y ≤ -1 / 2`, this is a slanted band from the height `c₀` on the top line
to the height `c₁` on the bottom line, which runs along the chords near its two ends.  The stack
of the slanted band from `c₀` to `c₁` on the slanted band from `c₁` to `c₂` is again a band of
this kind, from `c₀` to `c₂`.

## Main definitions and results

* `Skein.StackBand.curveBand c w h`: the rectangle of the band with the centre line `z = c + h y`.
* `Skein.StackBand.isRelLinkParam_curveBand`, `Skein.StackBand.arcSet_curveBand`,
  `Skein.StackBand.isStraightLink_curveSet`: it is a relative framed link of the cylinder,
  straight near its ends when its centre line is level there.
* `Skein.StackBand.isStraightLink_slantSet`: the slanted band is a relative framed link which is
  straight near its ends.
* `Skein.StackBand.stackUp_image_slantSet_union`, `Skein.StackBand.stackUp_image_slantSet_inter`,
  `Skein.StackBand.stackDown_image_slantSet_inter`: the stack of two slanted bands and the traces
  of the two copies on the middle plane.
* `Skein.StackBand.isStraightLink_slantStack`: the stack is a relative framed link of the
  cylinder for the upper framed point of the first band and the lower framed point of the
  second, straight near its ends.
* `Skein.StackBand.endPoints_apply_zero`, `Skein.StackBand.endPoints_injective`,
  `Skein.StackBand.exists_endPoints_eq_of_lower`, `Skein.StackBand.exists_endPoints_eq_of_upper`,
  `Skein.StackBand.not_exists_endPoints_eq_of_ne`: the two framed points of such a band.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein

namespace StackBand

/-! ## The two framed points -/

/-- The two framed points of a band from the height `a` on the top line to the height `b` on the
bottom line lie in the plane `x = 0`, on the lines `y = 1` and `y = -1`. -/
theorem endPoints_apply_zero (a b w : ℝ) (i : Fin 2) (t : ℝ) :
    (![points a w 0, points b w 1] : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)) i t 0 = 0 ∧
      |(![points a w 0, points b w 1] : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)) i t 1| = 1 := by
  fin_cases i <;> simp [points]

/-- The two framed points of a band from the height `a` to the height `b` are embedded and
disjoint. -/
theorem endPoints_injective (a b : ℝ) {w : ℝ} (hw : w ≠ 0) (i j : Fin 2) (t t' : ℝ)
    (h : (![points a w 0, points b w 1] : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)) i t =
      (![points a w 0, points b w 1] : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)) j t') :
    i = j ∧ t = t' := by
  have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  fin_cases i <;> fin_cases j <;> simp [points] at e1 e2 ⊢
  · exact e2.resolve_right hw
  · norm_num at e1
  · norm_num at e1
  · exact e2.resolve_right hw

/-- The lower framed point of a band from `a` to `b` is the upper framed point of a band from
`b` to `c`, moved down by `2` and run through backwards. -/
theorem exists_endPoints_eq_of_lower (a b c w : ℝ) (i : Fin 2)
    (hi : ∀ t ∈ Icc (-1 : ℝ) 1,
      (![points a w 0, points b w 1] : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)) i t 1 = -1) :
    ∃ j, ∀ t ∈ Icc (-1 : ℝ) 1,
      (![points b w 0, points c w 1] : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)) j t =
        !₂[0, 1,
          (![points a w 0, points b w 1] : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)) i (-t) 2] := by
  have h0 := hi 0 ⟨by norm_num, by norm_num⟩
  have hi1 : i = 1 := by
    by_contra hne
    have : i = 0 := by omega
    subst this
    simp [points] at h0
    norm_num at h0
  subst hi1
  refine ⟨0, fun t _ => ?_⟩
  ext l
  fin_cases l <;> simp [points]

/-- The upper framed point of a band from `b` to `c` is the lower framed point of a band from
`a` to `b`, moved up by `2` and run through backwards. -/
theorem exists_endPoints_eq_of_upper (a b c w : ℝ) (j : Fin 2)
    (hj : ∀ t ∈ Icc (-1 : ℝ) 1,
      (![points b w 0, points c w 1] : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)) j t 1 = 1) :
    ∃ i, ∀ t ∈ Icc (-1 : ℝ) 1,
      (![points a w 0, points b w 1] : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)) i t =
        !₂[0, -1,
          (![points b w 0, points c w 1] : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)) j (-t) 2] := by
  have h0 := hj 0 ⟨by norm_num, by norm_num⟩
  have hj0 : j = 0 := by
    by_contra hne
    have : j = 1 := by omega
    subst this
    simp [points] at h0
    norm_num at h0
  subst hj0
  refine ⟨1, fun t _ => ?_⟩
  ext l
  fin_cases l <;> simp [points]
  ring

/-- The lower framed point of a band from `a` to `b` is not an upper framed point of a band that
starts at another height `a' ≠ b`: moved up by `2` and run through backwards, it is none of the
framed points of that band. -/
theorem not_exists_endPoints_eq_of_ne {a b a' b' : ℝ} (w : ℝ) (h : b ≠ a') :
    ¬ ∃ j, ∀ t ∈ Icc (-1 : ℝ) 1,
      (![points a' w 0, points b' w 1] : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)) j t =
        !₂[0, 1,
          (![points a w 0, points b w 1] : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)) 1 (-t) 2] := by
  rintro ⟨j, hj⟩
  have h0 := hj 0 ⟨by norm_num, by norm_num⟩
  have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h0
  have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h0
  fin_cases j <;> simp [points] at e1 e2
  · exact h e2.symm
  · norm_num at e1

/-! ## A band with a smooth centre line -/

/-- The rectangle of the band in the plane `x = 0` whose centre line is the graph `z = c + h y`:
the lengthwise variable `s` runs from the line `y = 1` to the line `y = -1` and the second
variable `t` across the band. -/
def curveBand (c w : ℝ) (h : ℝ → ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[0, profile p.1, c - w * p.2 + h (profile p.1)]

@[simp]
theorem curveBand_apply_zero (c w : ℝ) (h : ℝ → ℝ) (p : ℝ × ℝ) : curveBand c w h p 0 = 0 := by
  simp [curveBand]

@[simp]
theorem curveBand_apply_one (c w : ℝ) (h : ℝ → ℝ) (p : ℝ × ℝ) :
    curveBand c w h p 1 = profile p.1 := by
  simp [curveBand]

@[simp]
theorem curveBand_apply_two (c w : ℝ) (h : ℝ → ℝ) (p : ℝ × ℝ) :
    curveBand c w h p 2 = c - w * p.2 + h (profile p.1) := by
  simp [curveBand]

/-- The band near its first end, where it runs at unit speed from the line `y = 1`. -/
theorem curveBand_of_le (c w : ℝ) (h : ℝ → ℝ) {s : ℝ} (hs : s ≤ 1 / 4) (t : ℝ) :
    curveBand c w h (s, t) = !₂[0, 1 - s, c - w * t + h (1 - s)] := by
  simp only [curveBand, profile_of_le hs]

/-- The band near its second end, where it runs at unit speed to the line `y = -1`. -/
theorem curveBand_of_ge (c w : ℝ) (h : ℝ → ℝ) {s : ℝ} (hs : 3 / 4 ≤ s) (t : ℝ) :
    curveBand c w h (s, t) = !₂[0, -s, c - w * t + h (-s)] := by
  simp only [curveBand, profile_of_ge hs]

/-- The band is a smooth map. -/
theorem contDiff_curveBand (c w : ℝ) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (curveBand c w h) := by
  have hp : ContDiff ℝ ∞ fun p : ℝ × ℝ => profile p.1 := contDiff_profile.comp contDiff_fst
  have hhp : ContDiff ℝ ∞ fun p : ℝ × ℝ => h (profile p.1) := hh.comp hp
  rw [contDiff_piLp]
  intro l
  fin_cases l
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ => curveBand c w h p 0
    simp only [curveBand_apply_zero]
    fun_prop
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ => curveBand c w h p 1
    simp only [curveBand_apply_one]
    exact hp
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ => curveBand c w h p 2
    simp only [curveBand_apply_two]
    exact (contDiff_const.sub (contDiff_const.mul contDiff_snd)).add hhp

/-- The level and the position across the band, read off from a point of the band. -/
theorem coords_curveBand (c : ℝ) (h : ℝ → ℝ) {w : ℝ} (hw : w ≠ 0) (p : ℝ × ℝ) :
    (curveBand c w h p 1, (c + h (curveBand c w h p 1) - curveBand c w h p 2) / w) =
      (profile p.1, p.2) := by
  simp only [curveBand_apply_one, curveBand_apply_two, Prod.mk.injEq, true_and]
  field_simp
  ring

/-- The band is an injective map. -/
theorem curveBand_injective (c : ℝ) (h : ℝ → ℝ) {w : ℝ} (hw : w ≠ 0) :
    Function.Injective (curveBand c w h) := by
  intro p q hpq
  have hp := coords_curveBand c h hw p
  rw [hpq, coords_curveBand c h hw q] at hp
  exact Prod.ext (strictAnti_profile.injective (congrArg Prod.fst hp).symm)
    (congrArg Prod.snd hp).symm

/-- The differential of the band is injective at every point of the rectangle. -/
theorem injective_mfderivWithin_curveBand (c : ℝ) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) {w : ℝ}
    (hw : w ≠ 0) {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (curveBand c w h) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p) := by
  have h1 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q 1 :=
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have h2 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q 2 :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have hh1 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => h (q 1) := hh.comp h1
  -- the coordinates `(y, t)` of the plane of the band
  set G : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ := fun q =>
    (q 1, (c + h (q 1) - q 2) / w) with hG
  have hGs : ContDiff ℝ ∞ G :=
    h1.prodMk (((contDiff_const.add hh1).sub h2).div_const w)
  have hbd : DifferentiableAt ℝ (curveBand c w h) p :=
    (contDiff_curveBand c w hh).differentiable (by simp) p
  have hGd : DifferentiableAt ℝ G (curveBand c w h p) := hGs.differentiable (by simp) _
  have hcomp : G ∘ curveBand c w h = Prod.map profile id := by
    funext q
    exact coords_curveBand c h hw q
  have hprof : HasFDerivAt (Prod.map profile (id : ℝ → ℝ))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv profile p.1)).prodMap
        (ContinuousLinearMap.id ℝ ℝ)) p :=
    HasFDerivAt.prodMap p
      ((contDiff_profile.differentiable (by simp)).differentiableAt.hasDerivAt.hasFDerivAt)
      (hasFDerivAt_id p.2)
  have hchain : fderiv ℝ (Prod.map profile (id : ℝ → ℝ)) p =
      (fderiv ℝ G (curveBand c w h p)).comp (fderiv ℝ (curveBand c w h) p) := by
    rw [← hcomp]
    exact fderiv_comp p hGd hbd
  have hinj : Function.Injective (fderiv ℝ (curveBand c w h) p) := by
    intro u v huv
    have h3 : fderiv ℝ (Prod.map profile (id : ℝ → ℝ)) p u =
        fderiv ℝ (Prod.map profile (id : ℝ → ℝ)) p v := by
      rw [hchain]
      show fderiv ℝ G (curveBand c w h p) (fderiv ℝ (curveBand c w h) p u) =
        fderiv ℝ G (curveBand c w h p) (fderiv ℝ (curveBand c w h) p v)
      rw [huv]
    rw [hprof.fderiv] at h3
    have h4 : (u.1 = v.1 ∨ deriv profile p.1 = 0) ∧ u.2 = v.2 := by
      have h5 := congrArg Prod.fst h3
      have h6 := congrArg Prod.snd h3
      exact ⟨by simpa using h5, by simpa using h6⟩
    exact Prod.ext (h4.1.resolve_right (deriv_profile_neg p.1).ne) h4.2
  rw [mfderivWithin_eq_fderivWithin,
    hbd.fderivWithin ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num)) p hp)]
  exact hinj

/-- The band lies strictly between the two lids of the cylinder, when its centre line keeps the
distance `w` from them. -/
theorem curveBand_apply_two_mem {c w : ℝ} {h : ℝ → ℝ} (hw : 0 < w)
    (hz : ∀ y ∈ Icc (-1 : ℝ) 1, w < c + h y ∧ c + h y + w < 1) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    0 < curveBand c w h p 2 ∧ curveBand c w h p 2 < 1 := by
  have hy := abs_le.1 (abs_profile_le hp.1)
  obtain ⟨hz0, hz1⟩ := hz (profile p.1) ⟨hy.1, hy.2⟩
  have hwt : |w * p.2| ≤ w := by
    rw [abs_mul, abs_of_pos hw]
    exact mul_le_of_le_one_right hw.le (abs_le.2 hp.2)
  have a := abs_le.1 hwt
  rw [curveBand_apply_two]
  constructor <;> linarith

/-- **The band with a smooth centre line is a relative framed link of the cylinder**, with the
intervals about the height `a = c + h 1` on the top line and about the height `b = c + h (-1)`
on the bottom line as its framed points, when it fits strictly between the two lids. -/
theorem isRelLinkParam_curveBand {c w a b : ℝ} {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hw : 0 < w)
    (hz : ∀ y ∈ Icc (-1 : ℝ) 1, w < c + h y ∧ c + h y + w < 1) (ha : c + h 1 = a)
    (hb : c + h (-1) = b) :
    IsRelLinkParam 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1}
      ![points a w 0, points b w 1]
      (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => curveBand c w h) := by
  subst ha hb
  refine ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0⟩, fun i => i.elim0,
    fun _ => (contDiff_curveBand c w hh).contMDiff.contMDiffOn,
    fun _ p hp => injective_mfderivWithin_curveBand c hh hw.ne' hp,
    fun j j' p _ p' _ h' => ⟨Subsingleton.elim j j', curveBand_injective c h hw.ne' h'⟩,
    fun i => i.elim0, fun _ p hp => ?_, fun _ => ⟨0, 1, fun t _ => ⟨?_, ?_⟩⟩, fun i => ⟨0, ?_⟩⟩
  · -- in the cylinder, on its boundary exactly at the two ends
    obtain ⟨hz0, hz1⟩ := curveBand_apply_two_mem hw hz hp
    have hy := abs_le.1 (abs_profile_le hp.1)
    have hy2 : profile p.1 ^ 2 ≤ 1 := by nlinarith
    have hmem : curveBand c w h p ∈ {p : EuclideanSpace ℝ (Fin 3) |
        p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1} := by
      refine ⟨?_, hz0.le, hz1.le⟩
      rw [curveBand_apply_zero, curveBand_apply_one]
      linarith
    refine ⟨hmem, ?_⟩
    rw [mem_regionBoundary_cyl_iff, ← profile_sq_eq_one_iff hp.1]
    constructor
    · rintro ⟨-, h' | h' | h'⟩
      · rw [curveBand_apply_zero, curveBand_apply_one] at h'
        linarith
      · linarith
      · linarith
    · intro h'
      refine ⟨hmem, Or.inl ?_⟩
      rw [curveBand_apply_zero, curveBand_apply_one, h']
      norm_num
  · -- the first end is the upper framed point, run through backwards
    show curveBand c w h (0, t) = points (c + h 1) w 0 (-t)
    rw [curveBand_of_le c w h (by norm_num), points_zero]
    congr 1
    ext l
    fin_cases l <;> simp
    ring
  · -- the second end is the lower framed point
    show curveBand c w h (1, t) = points (c + h (-1)) w 1 t
    rw [curveBand_of_ge c w h (by norm_num), points_one]
    congr 1
    ext l
    fin_cases l <;> simp
    ring
  · -- every framed point is an end
    fin_cases i
    · left
      show curveBand c w h (0, 0) = points (c + h 1) w 0 0
      rw [curveBand_of_le c w h (by norm_num), points_zero]
      congr 1
      ext l
      fin_cases l <;> simp
    · right
      show curveBand c w h (1, 0) = points (c + h (-1)) w 1 0
      rw [curveBand_of_ge c w h (by norm_num), points_one]
      congr 1
      ext l
      fin_cases l <;> simp

/-- **The set swept out by the band**: the points of the plane `x = 0` at the levels between
`-1` and `1` whose height differs by at most `w` from the height `c + h y` of the centre line. -/
theorem arcSet_curveBand (c : ℝ) (h : ℝ → ℝ) {w : ℝ} (hw : 0 < w) :
    arcSet (fun _ : Fin 1 => curveBand c w h) =
      {p : EuclideanSpace ℝ (Fin 3) | p 0 = 0 ∧ |p 1| ≤ 1 ∧ |p 2 - c - h (p 1)| ≤ w} := by
  ext p
  constructor
  · rintro ⟨-, s, t, hs0, hs1, ht, rfl⟩
    refine ⟨curveBand_apply_zero c w h _, ?_, ?_⟩
    · rw [curveBand_apply_one]
      exact abs_profile_le ⟨hs0, hs1⟩
    · rw [curveBand_apply_one, curveBand_apply_two]
      have : c - w * t + h (profile s) - c - h (profile s) = -(w * t) := by ring
      rw [this, abs_neg, abs_mul, abs_of_pos hw]
      exact mul_le_of_le_one_right hw.le ht
  · rintro ⟨hp0, hp1, hp2⟩
    obtain ⟨s, hs, hsy⟩ := exists_profile_eq hp1
    refine ⟨0, s, -(p 2 - c - h (p 1)) / w, hs.1, hs.2, ?_, ?_⟩
    · rw [abs_div, abs_neg, abs_of_pos hw, div_le_one hw]
      exact hp2
    · ext l
      fin_cases l
      · simp [hp0]
      · simp [hsy]
      · simp only [curveBand, hsy]
        simp
        field_simp
        ring

/-- **The band with a smooth centre line is straight near its ends** when the centre line is
level there, at the height `a` for `y ≥ 3 / 4` and at the height `b` for `y ≤ -3 / 4`: as a
set it is a relative framed link of the cylinder with the intervals about the height `a` on the
top line and about the height `b` on the bottom line as its framed points, and it runs along
the chords over its two ends to the depth `1 / 4`. -/
theorem isStraightLink_curveSet {c w a b : ℝ} {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hw : 0 < w)
    (hz : ∀ y ∈ Icc (-1 : ℝ) 1, w < c + h y ∧ c + h y + w < 1)
    (ha : ∀ y : ℝ, 3 / 4 ≤ y → c + h y = a) (hb : ∀ y : ℝ, y ≤ -3 / 4 → c + h y = b) :
    IsStraightLink ![points a w 0, points b w 1] (1 / 4)
      {p : EuclideanSpace ℝ (Fin 3) | p 0 = 0 ∧ |p 1| ≤ 1 ∧ |p 2 - c - h (p 1)| ≤ w} := by
  refine ⟨0, 1, fun i => i.elim0, fun _ => curveBand c w h,
    isRelLinkParam_curveBand hh hw hz (ha 1 (by norm_num)) (hb (-1) (by norm_num)), ?_, ?_⟩
  · intro j s hs t _
    have h1s : (3 : ℝ) / 4 ≤ 1 - s := by linarith [hs.2]
    show curveBand c w h (s, t) = chordPoint s (curveBand c w h (0, t)) ∧
      curveBand c w h (1 - s, t) = chordPoint s (curveBand c w h (1, t))
    rw [curveBand_of_le c w _ hs.2, curveBand_of_le c w _ (by norm_num : (0 : ℝ) ≤ 1 / 4),
      curveBand_of_ge c w _ h1s, curveBand_of_ge c w _ (by norm_num : (3 : ℝ) / 4 ≤ 1)]
    have e1 : h (1 - s) = h (1 - 0) := by
      have u1 := ha (1 - s) h1s
      have u2 := ha (1 - 0) (by norm_num)
      linarith
    have e2 : h (-(1 - s)) = h (-1) := by
      have u1 := hb (-(1 - s)) (by linarith)
      have u2 := hb (-1) (by norm_num)
      linarith
    rw [e1, e2]
    constructor <;> ext i <;> fin_cases i <;> simp [chordPoint]
  · have hb : bandSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))) = ∅ := by
      ext x
      simp [bandSet]
    rw [hb, empty_union, arcSet_curveBand c h hw]

/-! ## The slanted band -/

/-- The step `σ(y) = Real.smoothTransition (1 / 2 - y)` vanishes for `y ≥ 1 / 2`. -/
theorem smoothTransition_half_sub_of_ge {y : ℝ} (hy : 1 / 2 ≤ y) :
    Real.smoothTransition (1 / 2 - y) = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The step `σ(y) = Real.smoothTransition (1 / 2 - y)` is `1` for `y ≤ -1 / 2`. -/
theorem smoothTransition_half_sub_of_le {y : ℝ} (hy : y ≤ -1 / 2) :
    Real.smoothTransition (1 / 2 - y) = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- A point between two heights that keep the distance `w` from the lids keeps it too. -/
theorem lt_add_mul_smoothTransition {c₀ c₁ w : ℝ} (h0 : w < c₀) (h0' : c₀ + w < 1) (h1 : w < c₁)
    (h1' : c₁ + w < 1) (u : ℝ) :
    w < c₀ + (c₁ - c₀) * Real.smoothTransition u ∧
      c₀ + (c₁ - c₀) * Real.smoothTransition u + w < 1 := by
  have hn := Real.smoothTransition.nonneg u
  have hl := Real.smoothTransition.le_one u
  rcases le_total c₀ c₁ with hc | hc
  · have a1 : 0 ≤ (c₁ - c₀) * Real.smoothTransition u := mul_nonneg (by linarith) hn
    have a2 : (c₁ - c₀) * Real.smoothTransition u ≤ c₁ - c₀ :=
      mul_le_of_le_one_right (by linarith) hl
    constructor <;> linarith
  · have a1 : 0 ≤ (c₀ - c₁) * Real.smoothTransition u := mul_nonneg (by linarith) hn
    have a2 : (c₀ - c₁) * Real.smoothTransition u ≤ c₀ - c₁ :=
      mul_le_of_le_one_right (by linarith) hl
    constructor <;> linarith

/-- The slanted band is smooth: its centre line is the graph of a smooth function. -/
theorem contDiff_slant (c₀ c₁ : ℝ) :
    ContDiff ℝ ∞ fun y : ℝ => (c₁ - c₀) * Real.smoothTransition (1 / 2 - y) :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

/-- **The slanted band is straight near its ends.**  The band in the plane `x = 0` from the
height `c₀` on the top line to the height `c₁` on the bottom line, with the centre line
`z = c₀ + (c₁ - c₀) σ(y)`, is a relative framed link of the cylinder with the intervals of
half-length `w` about these heights as its framed points, and it runs along the chords over its
two ends to the depth `1 / 4`. -/
theorem isStraightLink_slantSet {c₀ c₁ w : ℝ} (hw : 0 < w) (h0 : w < c₀) (h0' : c₀ + w < 1)
    (h1 : w < c₁) (h1' : c₁ + w < 1) :
    IsStraightLink ![points c₀ w 0, points c₁ w 1] (1 / 4)
      {p : EuclideanSpace ℝ (Fin 3) | p 0 = 0 ∧ |p 1| ≤ 1 ∧
        |p 2 - c₀ - (c₁ - c₀) * Real.smoothTransition (1 / 2 - p 1)| ≤ w} := by
  refine isStraightLink_curveSet (c := c₀)
    (h := fun y : ℝ => (c₁ - c₀) * Real.smoothTransition (1 / 2 - y)) (contDiff_slant c₀ c₁) hw
    (fun y _ => lt_add_mul_smoothTransition h0 h0' h1 h1' _) (fun y hy => ?_) (fun y hy => ?_)
  · simp only [smoothTransition_half_sub_of_ge (by linarith : (1 : ℝ) / 2 ≤ y)]
    ring
  · simp only [smoothTransition_half_sub_of_le (by linarith : y ≤ -1 / 2)]
    ring

/-! ## The stack of two slanted bands -/

/-- **The upper half-size copy of the slanted band** from `c₀` to `c₁`. -/
theorem stackUp_image_slantSet (c₀ c₁ w : ℝ) :
    stackUp '' {p : EuclideanSpace ℝ (Fin 3) | p 0 = 0 ∧ |p 1| ≤ 1 ∧
        |p 2 - c₀ - (c₁ - c₀) * Real.smoothTransition (1 / 2 - p 1)| ≤ w} =
      {p | p 0 = 0 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1 ∧
        |p 2 - c₀ - (c₁ - c₀) * Real.smoothTransition (3 / 2 - 2 * p 1)| ≤ w} := by
  ext q
  constructor
  · rintro ⟨p, ⟨h0, h1, h2⟩, rfl⟩
    have := abs_le.1 h1
    refine ⟨by simp [stackUp, h0], by simp [stackUp]; linarith, by simp [stackUp]; linarith, ?_⟩
    have h3 : (3 / 2 - 2 * ((p 1 + 1) / 2) : ℝ) = 1 / 2 - p 1 := by ring
    simpa [stackUp, h3] using h2
  · rintro ⟨h0, h1, h1', h2⟩
    refine ⟨!₂[0, 2 * q 1 - 1, q 2], ⟨by simp, ?_, ?_⟩, ?_⟩
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [abs_le]
      constructor <;> linarith
    · have h3 : (1 / 2 - (2 * q 1 - 1) : ℝ) = 3 / 2 - 2 * q 1 := by ring
      show |q 2 - c₀ - (c₁ - c₀) * Real.smoothTransition (1 / 2 - (2 * q 1 - 1))| ≤ w
      rw [h3]
      exact h2
    · ext l
      fin_cases l
      · simp [stackUp, h0]
      · simp [stackUp]
      · simp [stackUp]

/-- **The lower half-size copy of the slanted band** from `c₁` to `c₂`. -/
theorem stackDown_image_slantSet (c₁ c₂ w : ℝ) :
    stackDown '' {p : EuclideanSpace ℝ (Fin 3) | p 0 = 0 ∧ |p 1| ≤ 1 ∧
        |p 2 - c₁ - (c₂ - c₁) * Real.smoothTransition (1 / 2 - p 1)| ≤ w} =
      {p | p 0 = 0 ∧ -1 ≤ p 1 ∧ p 1 ≤ 0 ∧
        |p 2 - c₁ - (c₂ - c₁) * Real.smoothTransition (-1 / 2 - 2 * p 1)| ≤ w} := by
  ext q
  constructor
  · rintro ⟨p, ⟨h0, h1, h2⟩, rfl⟩
    have := abs_le.1 h1
    refine ⟨by simp [stackDown, h0], by simp [stackDown]; linarith,
      by simp [stackDown]; linarith, ?_⟩
    have h3 : (-1 / 2 - 2 * ((p 1 - 1) / 2) : ℝ) = 1 / 2 - p 1 := by ring
    simpa [stackDown, h3] using h2
  · rintro ⟨h0, h1, h1', h2⟩
    refine ⟨!₂[0, 2 * q 1 + 1, q 2], ⟨by simp, ?_, ?_⟩, ?_⟩
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [abs_le]
      constructor <;> linarith
    · have h3 : (1 / 2 - (2 * q 1 + 1) : ℝ) = -1 / 2 - 2 * q 1 := by ring
      show |q 2 - c₁ - (c₂ - c₁) * Real.smoothTransition (1 / 2 - (2 * q 1 + 1))| ≤ w
      rw [h3]
      exact h2
    · ext l
      fin_cases l
      · simp [stackDown, h0]
      · simp [stackDown]
      · simp [stackDown]

/-- **The stack of two slanted bands.**  The union of the upper half-size copy of the slanted
band from `c₀` to `c₁` and the lower half-size copy of the slanted band from `c₁` to `c₂` is
the band in the plane `x = 0` whose centre line descends from `c₀` to `c₁` over the upper half
and from `c₁` to `c₂` over the lower half. -/
theorem stackUp_image_slantSet_union (c₀ c₁ c₂ w : ℝ) :
    stackUp '' {p : EuclideanSpace ℝ (Fin 3) | p 0 = 0 ∧ |p 1| ≤ 1 ∧
        |p 2 - c₀ - (c₁ - c₀) * Real.smoothTransition (1 / 2 - p 1)| ≤ w} ∪
      stackDown '' {p : EuclideanSpace ℝ (Fin 3) | p 0 = 0 ∧ |p 1| ≤ 1 ∧
        |p 2 - c₁ - (c₂ - c₁) * Real.smoothTransition (1 / 2 - p 1)| ≤ w} =
      {p | p 0 = 0 ∧ |p 1| ≤ 1 ∧
        |p 2 - c₀ - ((c₁ - c₀) * Real.smoothTransition (3 / 2 - 2 * p 1) +
          (c₂ - c₁) * Real.smoothTransition (-1 / 2 - 2 * p 1))| ≤ w} := by
  rw [stackUp_image_slantSet, stackDown_image_slantSet]
  ext q
  simp only [mem_union, mem_ofPred_eq]
  have hup : 0 ≤ q 1 → Real.smoothTransition (-1 / 2 - 2 * q 1) = 0 := fun h =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hdown : q 1 ≤ 0 → Real.smoothTransition (3 / 2 - 2 * q 1) = 1 := fun h =>
    Real.smoothTransition.one_of_one_le (by linarith)
  constructor
  · rintro (⟨h0, h1, h1', h2⟩ | ⟨h0, h1, h1', h2⟩)
    · refine ⟨h0, abs_le.2 ⟨by linarith, h1'⟩, ?_⟩
      rw [hup h1]
      simpa [sub_sub] using h2
    · refine ⟨h0, abs_le.2 ⟨h1, by linarith⟩, ?_⟩
      rw [hdown h1']
      have e : q 2 - c₀ - ((c₁ - c₀) * 1 + (c₂ - c₁) * Real.smoothTransition (-1 / 2 - 2 * q 1)) =
          q 2 - c₁ - (c₂ - c₁) * Real.smoothTransition (-1 / 2 - 2 * q 1) := by ring
      rw [e]
      exact h2
  · rintro ⟨h0, h1, h2⟩
    obtain ⟨h1a, h1b⟩ := abs_le.1 h1
    rcases le_total 0 (q 1) with h | h
    · left
      refine ⟨h0, h, h1b, ?_⟩
      rw [hup h] at h2
      simpa [sub_sub] using h2
    · right
      refine ⟨h0, h1a, h, ?_⟩
      rw [hdown h] at h2
      have e : q 2 - c₀ - ((c₁ - c₀) * 1 + (c₂ - c₁) * Real.smoothTransition (-1 / 2 - 2 * q 1)) =
          q 2 - c₁ - (c₂ - c₁) * Real.smoothTransition (-1 / 2 - 2 * q 1) := by ring
      rw [e] at h2
      exact h2

/-- **The trace of the upper copy on the middle plane**: the upper half-size copy of the slanted
band from `c₀` to `c₁` meets the plane `y = 0` in the interval of half-length `w` about the
height `c₁` on the axis. -/
theorem stackUp_image_slantSet_inter (c₀ c₁ w : ℝ) :
    stackUp '' {p : EuclideanSpace ℝ (Fin 3) | p 0 = 0 ∧ |p 1| ≤ 1 ∧
        |p 2 - c₀ - (c₁ - c₀) * Real.smoothTransition (1 / 2 - p 1)| ≤ w} ∩ {p | p 1 = 0} =
      {p | p 0 = 0 ∧ p 1 = 0 ∧ |p 2 - c₁| ≤ w} := by
  rw [stackUp_image_slantSet]
  have e : Real.smoothTransition (3 / 2 - 2 * (0 : ℝ)) = 1 :=
    Real.smoothTransition.one_of_one_le (by norm_num)
  ext q
  constructor
  · rintro ⟨⟨h0, -, -, h2⟩, h1⟩
    have h1' : q 1 = 0 := h1
    rw [h1', e] at h2
    refine ⟨h0, h1', ?_⟩
    have e' : q 2 - c₀ - (c₁ - c₀) * 1 = q 2 - c₁ := by ring
    rwa [e'] at h2
  · rintro ⟨h0, h1, h2⟩
    refine ⟨⟨h0, h1.ge, by rw [h1]; norm_num, ?_⟩, h1⟩
    rw [h1, e]
    have e' : q 2 - c₀ - (c₁ - c₀) * 1 = q 2 - c₁ := by ring
    rwa [e']

/-- **The trace of the lower copy on the middle plane**: the lower half-size copy of the slanted
band from `c₁` to `c₂` meets the plane `y = 0` in the interval of half-length `w` about the
height `c₁` on the axis. -/
theorem stackDown_image_slantSet_inter (c₁ c₂ w : ℝ) :
    stackDown '' {p : EuclideanSpace ℝ (Fin 3) | p 0 = 0 ∧ |p 1| ≤ 1 ∧
        |p 2 - c₁ - (c₂ - c₁) * Real.smoothTransition (1 / 2 - p 1)| ≤ w} ∩ {p | p 1 = 0} =
      {p | p 0 = 0 ∧ p 1 = 0 ∧ |p 2 - c₁| ≤ w} := by
  rw [stackDown_image_slantSet]
  have e : Real.smoothTransition (-1 / 2 - 2 * (0 : ℝ)) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by norm_num)
  ext q
  constructor
  · rintro ⟨⟨h0, -, -, h2⟩, h1⟩
    have h1' : q 1 = 0 := h1
    rw [h1', e] at h2
    refine ⟨h0, h1', ?_⟩
    have e' : q 2 - c₁ - (c₂ - c₁) * 0 = q 2 - c₁ := by ring
    rwa [e'] at h2
  · rintro ⟨h0, h1, h2⟩
    refine ⟨⟨h0, by rw [h1]; norm_num, h1.le, ?_⟩, h1⟩
    rw [h1, e]
    have e' : q 2 - c₁ - (c₂ - c₁) * 0 = q 2 - c₁ := by ring
    rwa [e']

/-- **The stack of two slanted bands is straight near its ends**: it is a relative framed link
of the cylinder for the upper framed point of the first band, at the height `c₀`, and the lower
framed point of the second, at the height `c₂`, and it runs along the chords over them to the
depth `1 / 4`.  The framed points at the height `c₁`, along which the two bands are joined, are
no framed points of the stack. -/
theorem isStraightLink_slantStack {c₀ c₁ c₂ w : ℝ} (hw : 0 < w) (h0 : w < c₀) (h0' : c₀ + w < 1)
    (h1 : w < c₁) (h1' : c₁ + w < 1) (h2 : w < c₂) (h2' : c₂ + w < 1) :
    IsStraightLink ![points c₀ w 0, points c₂ w 1] (1 / 4)
      {p : EuclideanSpace ℝ (Fin 3) | p 0 = 0 ∧ |p 1| ≤ 1 ∧
        |p 2 - c₀ - ((c₁ - c₀) * Real.smoothTransition (3 / 2 - 2 * p 1) +
          (c₂ - c₁) * Real.smoothTransition (-1 / 2 - 2 * p 1))| ≤ w} := by
  have hh : ContDiff ℝ ∞ fun y : ℝ => (c₁ - c₀) * Real.smoothTransition (3 / 2 - 2 * y) +
      (c₂ - c₁) * Real.smoothTransition (-1 / 2 - 2 * y) :=
    (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul contDiff_id)))).add
    (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul contDiff_id))))
  refine isStraightLink_curveSet (c := c₀)
    (h := fun y : ℝ => (c₁ - c₀) * Real.smoothTransition (3 / 2 - 2 * y) +
      (c₂ - c₁) * Real.smoothTransition (-1 / 2 - 2 * y)) hh hw (fun y _ => ?_)
    (fun y hy => ?_) (fun y hy => ?_)
  · -- the centre line stays between the heights of its ends
    rcases le_total 0 y with hy | hy
    · have e : Real.smoothTransition (-1 / 2 - 2 * y) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      simp only [e, mul_zero, add_zero]
      exact lt_add_mul_smoothTransition h0 h0' h1 h1' _
    · have e : Real.smoothTransition (3 / 2 - 2 * y) = 1 :=
        Real.smoothTransition.one_of_one_le (by linarith)
      have e' : c₀ + ((c₁ - c₀) * 1 + (c₂ - c₁) * Real.smoothTransition (-1 / 2 - 2 * y)) =
          c₁ + (c₂ - c₁) * Real.smoothTransition (-1 / 2 - 2 * y) := by ring
      simp only [e]
      rw [e']
      exact lt_add_mul_smoothTransition h1 h1' h2 h2' _
  · have e1 : Real.smoothTransition (3 / 2 - 2 * y) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    have e2 : Real.smoothTransition (-1 / 2 - 2 * y) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    simp only [e1, e2]
    ring
  · have e1 : Real.smoothTransition (3 / 2 - 2 * y) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    have e2 : Real.smoothTransition (-1 / 2 - 2 * y) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    simp only [e1, e2]
    ring

end StackBand

end Skein
