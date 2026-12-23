/-
A meridian of the first handle of the standard handlebody: a framed link of `ℝ³` off the
neighbourhood of the handlebody, and the brackets of the links of the model together with it.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.BlockBrackets

/-!
# A meridian of the first handle

The standard surface of genus `g` bounds a handlebody in `ℝ³`; its hole `0` is the round hole of
radius `ρ = 1 / (3 g)` about the point `c₀ = -1 + 3 ρ` of the `x`-axis.  A thin elliptic annulus
in the plane `y = 0`, about the ellipse with centre `(-1 + ρ, 0, 0)`, horizontal half axis
`3/2 ρ` and vertical half axis `3 ^ (g + 1)`, passes through the left half of the hole and round
the left end of the surface: it is a meridian of the first handle, pushed off the handlebody.
It is a clasp of the surface (`Surface.StandardModel.IsSheetClasp`) over the segment
`[-1 - ρ/2, -1 + 5/2 ρ]` of the `x`-axis: the flat annuli of the model that run round the hole
`0`, or round the holes `0` and `1`, pass once through it, and the others do not meet its disc.

## Main definitions and statements

* `Surface.StandardModel.handleMeridian`: the meridian, a framed link of `ℝ³`.
* `Surface.StandardModel.exists_forall_disjoint_handleSet_handleMeridian`: it does not meet the
  neighbourhoods `handleSet g ε` of the handlebody with `ε` small.
* `Surface.StandardModel.isSheetClasp_meridianBand`: its band is a clasp of the surface.
* `Surface.StandardModel.bracket_blockZero_union_handleMeridian`,
  `Surface.StandardModel.bracket_blockOne_union_handleMeridian`,
  `Surface.StandardModel.bracket_blockTwo_union_handleMeridian`: the Kauffman brackets of the
  three links `u ∪ v₁`, `v₁ ∪ v₁' ∪ v₂`, `v₂` of the block
  (`Surface.StandardModel.exists_block_links`) together with the meridian: with
  `δ = -A² - A⁻²` and `λ = -A⁴ - A⁻⁴` they are `δ λ²`, `δ² λ²` and `δ²`, the third row of the
  matrix whose first two rows are in `Canon/Lemmas/QuantumRep/InfiniteImage/BlockBrackets.lean`.
-/

open Set Function Real
open scoped Manifold ContDiff

noncomputable section

namespace Surface.StandardModel

open Skein Skein.PlanarAnnuli Skein.CircleBand

variable {g : ℕ}

/-! ### The profile on the axis, to the left of the first hole -/

/-- The centre of the hole `0` is `3 ρ` to the right of `-1`. -/
theorem holeCentre_zero_eq (hg : 0 < g) : holeCentre g 0 = -1 + 3 * holeRadius g := by
  have : (0 : ℝ) < g := Nat.cast_pos.2 hg
  unfold holeCentre holeRadius
  field_simp
  simp

/-- The point `x₀` half-way between the holes `0` and `1` is `6 ρ` to the right of `-1`. -/
theorem neckCentre_eq (hg : 0 < g) : neckCentre g = -1 + 6 * holeRadius g := by
  have : (0 : ℝ) < g := Nat.cast_pos.2 hg
  unfold neckCentre holeRadius
  field_simp
  ring

/-- The square of `3 ^ (g + 1)`. -/
theorem sq_three_pow_succ (g : ℕ) : ((3 : ℝ) ^ (g + 1)) ^ 2 = 9 * 9 ^ g := by
  have h3 : (9 : ℝ) = 3 ^ 2 := by norm_num
  rw [h3, ← pow_mul, ← pow_mul, ← pow_add]
  congr 1
  ring

/-- On the `x`-axis to the left of the centre of the hole `0` the profile is non-negative only
between `-1` and the hole, and there it is at most `5 ^ g`. -/
theorem le_of_profile_nonneg_of_lt_holeCentre (hg : 0 < g) {x : ℝ} (hx : x < holeCentre g 0)
    (hP : 0 ≤ profile g x 0) :
    -1 ≤ x ∧ x ≤ -1 + 2 * holeRadius g ∧ profile g x 0 ≤ 5 ^ g := by
  obtain ⟨hu, hholes⟩ := profile_nonneg_iff.1 hP
  have hρ := holeRadius_pos hg
  rw [holeCentre_zero_eq hg] at hx
  have hx1 : -1 ≤ x :=
    (abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith))).1
  have h0 : 0 ≤ (x - (-1 + 3 * holeRadius g)) ^ 2 - holeRadius g ^ 2 := by
    have h := hholes ⟨0, hg⟩
    have e := holeCentre_zero_eq hg
    unfold hole at h
    unfold holeCentre holeRadius at e
    unfold holeRadius
    simp only [Nat.cast_zero, mul_zero, zero_add] at h e
    rw [← e]
    linarith
  have hx2 : x ≤ -1 + 2 * holeRadius g := by
    by_contra hcon
    push Not at hcon
    have := sq_lt_sq' (show -holeRadius g < x - (-1 + 3 * holeRadius g) by linarith)
      (show x - (-1 + 3 * holeRadius g) < holeRadius g by linarith)
    linarith
  refine ⟨hx1, hx2, ?_⟩
  rw [profile_eq]
  have hprod : ∏ i : Fin g, hole g i x 0 ≤ 5 ^ g := by
    calc ∏ i : Fin g, hole g i x 0 ≤ ∏ _i : Fin g, (5 : ℝ) :=
          Finset.prod_le_prod (fun i _ => hholes i) (fun i _ => hole_le_five i hu)
      _ = 5 ^ g := by simp
  have hprod0 : 0 ≤ ∏ i : Fin g, hole g i x 0 := Finset.prod_nonneg fun i _ => hholes i
  have hu1 : 1 - x ^ 2 - 0 ^ 2 ≤ 1 := by nlinarith
  calc (1 - x ^ 2 - 0 ^ 2) * ∏ i : Fin g, hole g i x 0 ≤ 1 * 5 ^ g :=
        mul_le_mul hu1 hprod hprod0 zero_le_one
    _ = 5 ^ g := one_mul _

/-! ### The meridian -/

/-- The affine map of the plane `ℂ` onto the plane `y = 0` of `ℝ³` that carries the unit circle
to the ellipse with centre `(-1 + ρ, 0, 0)`, horizontal half axis `3/2 ρ` and vertical half axis
`3 ^ (g + 1)`, where `ρ` is the radius of the holes. -/
def meridianMap (g : ℕ) (w : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-1 + holeRadius g + 3 / 2 * holeRadius g * w.re, 0, 3 ^ (g + 1) * w.im]

/-- The first coordinate of a point of the plane of the meridian. -/
@[simp]
theorem meridianMap_apply_zero (g : ℕ) (w : ℂ) :
    meridianMap g w 0 = -1 + holeRadius g + 3 / 2 * holeRadius g * w.re :=
  rfl

/-- The plane of the meridian is the plane `y = 0`. -/
@[simp]
theorem meridianMap_apply_one (g : ℕ) (w : ℂ) : meridianMap g w 1 = 0 :=
  rfl

/-- The third coordinate of a point of the plane of the meridian. -/
@[simp]
theorem meridianMap_apply_two (g : ℕ) (w : ℂ) : meridianMap g w 2 = 3 ^ (g + 1) * w.im :=
  rfl

/-- The map onto the plane of the meridian is smooth. -/
theorem contDiff_meridianMap (g : ℕ) : ContDiff ℝ ∞ (meridianMap g) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_const.add (contDiff_const.mul Complex.reCLM.contDiff)
  · exact contDiff_const
  · exact contDiff_const.mul Complex.imCLM.contDiff

/-- The map onto the plane of the meridian has a smooth left inverse: its inverse, extended to
`ℝ³` by the projection along the `y`-axis. -/
theorem exists_contDiff_leftInverse_meridianMap (hg : 0 < g) :
    ∃ P : EuclideanSpace ℝ (Fin 3) → ℂ, ContDiff ℝ ∞ P ∧ ∀ w, P (meridianMap g w) = w := by
  have hρ := holeRadius_pos hg
  refine ⟨fun q => Complex.equivRealProdCLM.symm
    ((q 0 - (-1 + holeRadius g)) / (3 / 2 * holeRadius g), q 2 / 3 ^ (g + 1)), ?_, fun w => ?_⟩
  · exact Complex.equivRealProdCLM.symm.contDiff.comp
      ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.sub contDiff_const).div_const _).prodMk
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.div_const _))
  · apply Complex.ext
    · simp only [meridianMap_apply_zero, meridianMap_apply_two,
        Complex.equivRealProdCLM_symm_apply_re]
      field_simp
      ring
    · simp only [meridianMap_apply_zero, meridianMap_apply_two,
        Complex.equivRealProdCLM_symm_apply_im]
      field_simp

/-- The map onto the plane of the meridian is injective. -/
theorem injective_meridianMap (hg : 0 < g) : Injective (meridianMap g) := by
  obtain ⟨P, -, hP⟩ := exists_contDiff_leftInverse_meridianMap hg
  intro w w' h
  rw [← hP w, h, hP]

/-- The map onto the plane of the meridian is an immersion. -/
theorem injective_fderiv_meridianMap (hg : 0 < g) (w : ℂ) :
    Injective (fderiv ℝ (meridianMap g) w) := by
  obtain ⟨P, hPs, hP⟩ := exists_contDiff_leftInverse_meridianMap hg
  have h1 : fderiv ℝ (P ∘ meridianMap g) w =
      (fderiv ℝ P (meridianMap g w)).comp (fderiv ℝ (meridianMap g) w) :=
    fderiv_comp w (hPs.differentiable (by simp) _)
      ((contDiff_meridianMap g).differentiable (by simp) _)
  have h2 : P ∘ meridianMap g = id := funext hP
  rw [h2, fderiv_id] at h1
  have key : ∀ v, fderiv ℝ P (meridianMap g w) (fderiv ℝ (meridianMap g) w v) = v := fun v =>
    (DFunLike.congr_fun h1 v).symm
  intro v v' hvv'
  rw [← key v, ← key v', hvv']

/-- The band of the meridian of the first handle: the image of the round annulus between the
radii `9/10` and `11/10` under the map onto the plane of the meridian. -/
def meridianBand (g : ℕ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  meridianMap g (annulusBand 0 (9 / 10) (11 / 10) p)

/-- The band of the meridian is an embedded annulus. -/
theorem isBandFamily_meridianBand (hg : 0 < g) :
    IsBandFamily (𝓡 3) fun _ : Fin 1 => meridianBand g := by
  have h := isBandFamily_annuli (n := 1) (c := fun _ => (0 : ℂ)) (ρ₁ := fun _ => 9 / 10)
    (ρ₂ := fun _ => 11 / 10) (fun _ => by norm_num) (fun _ => by norm_num)
    (fun i j _ _ _ _ _ => Subsingleton.elim i j)
  exact h.comp_of_injOn (contDiff_meridianMap g).contMDiff (injective_meridianMap hg).injOn
    (fun w _ => by rw [mfderiv_eq_fderiv]; exact injective_fderiv_meridianMap hg w)
    (fun _ _ => BoundarylessManifold.isInteriorPoint)

/-- The band of the meridian sweeps out the image of the round annulus. -/
theorem bandSet_meridianBand (g : ℕ) :
    bandSet (fun _ : Fin 1 => meridianBand g) =
      meridianMap g '' {w : ℂ | 9 / 10 ≤ ‖w‖ ∧ ‖w‖ ≤ 11 / 10} := by
  have h := bandSet_comp (meridianMap g) fun _ : Fin 1 => annulusBand 0 (9 / 10) (11 / 10)
  have h2 := bandSet_annulusBand (n := 1) (c := fun _ => (0 : ℂ)) (ρ₁ := fun _ => 9 / 10)
    (ρ₂ := fun _ => 11 / 10) (fun _ => by norm_num) (fun _ => by norm_num)
  rw [h2] at h
  refine h.trans (congrArg (fun T => meridianMap g '' T) ?_)
  ext w
  simp

/-- **The meridian of the first handle**, pushed off the standard handlebody of genus `g > 0`:
the framed link of `ℝ³` swept out by the thin elliptic annulus in the plane `y = 0` about the
ellipse with centre `(-1 + ρ, 0, 0)`, horizontal half axis `3/2 ρ` and vertical half axis
`3 ^ (g + 1)`, where `ρ = 1 / (3 g)` is the radius of the holes.  It passes through the left half
of the hole `0` and round the left end of the standard surface.  (For `g = 0` the annulus
degenerates and the link is not meant to be used.) -/
def handleMeridian (g : ℕ) : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  FramedLink.ofSet (𝓡 3) (bandSet fun _ : Fin 1 => meridianBand g)

/-- The meridian is swept out by its band. -/
theorem coe_handleMeridian (hg : 0 < g) :
    (handleMeridian g : Set (EuclideanSpace ℝ (Fin 3))) =
      bandSet fun _ : Fin 1 => meridianBand g :=
  FramedLink.coe_ofSet_bandSet (isBandFamily_meridianBand hg)

/-- **The meridian is outside the handlebody**: the function cutting out the standard surface is
positive on it. -/
theorem defect_meridianMap_pos (hg : 0 < g) {w : ℂ} (h1 : 9 / 10 ≤ ‖w‖) (h2 : ‖w‖ ≤ 11 / 10) :
    0 < defect g (meridianMap g w) := by
  have hρ := holeRadius_pos hg
  have hnorm : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hre := abs_le.1 ((Complex.abs_re_le_norm w).trans h2)
  by_contra hcon
  push Not at hcon
  have hdef : defect g (meridianMap g w) = (3 ^ (g + 1) * w.im) ^ 2 -
      profile g (-1 + holeRadius g + 3 / 2 * holeRadius g * w.re) 0 := rfl
  rw [hdef] at hcon
  have hP : 0 ≤ profile g (-1 + holeRadius g + 3 / 2 * holeRadius g * w.re) 0 := by
    nlinarith [sq_nonneg (3 ^ (g + 1) * w.im)]
  have hx : -1 + holeRadius g + 3 / 2 * holeRadius g * w.re < holeCentre g 0 := by
    rw [holeCentre_zero_eq hg]
    nlinarith [hre.2]
  obtain ⟨hx1, hx2, hP5⟩ := le_of_profile_nonneg_of_lt_holeCentre hg hx hP
  have hre1 : -(2 / 3) ≤ w.re := by
    by_contra hc
    push Not at hc
    nlinarith
  have hre2 : w.re ≤ 2 / 3 := by
    by_contra hc
    push Not at hc
    nlinarith
  have hre3 : w.re ^ 2 ≤ 4 / 9 := by nlinarith
  have h81 : (9 / 10 : ℝ) ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
  have him : 1 / 3 ≤ w.im ^ 2 := by nlinarith
  have h9 : (0 : ℝ) < 9 ^ g := by positivity
  have h59 : (5 : ℝ) ^ g ≤ 9 ^ g := pow_le_pow_left₀ (by norm_num) (by norm_num) g
  rw [mul_pow, sq_three_pow_succ] at hcon
  nlinarith

/-- The points of the meridian lie off the closed set on which the weight of the neighbourhood
of the handlebody is not constant. -/
theorem meridianMap_notMem_handleSupport (hg : 2 ≤ g) {w : ℂ} (h2 : ‖w‖ ≤ 11 / 10) :
    meridianMap g w ∉ handleSupport g := by
  have hg0 : 0 < g := two_pos.trans_le hg
  have hρ := holeRadius_pos hg0
  obtain ⟨-, -, e3, -, -⟩ := twist_consts hg
  obtain ⟨-, e724, -, -, -, e1718⟩ := cutoff_consts g
  have hρg : holeRadius g = 1 / (g : ℝ) / 3 := e3
  have hre := abs_le.1 ((Complex.abs_re_le_norm w).trans h2)
  have hx : meridianMap g w 0 - neckCentre g ≤ -(67 / 20 * holeRadius g) := by
    rw [meridianMap_apply_zero, neckCentre_eq hg0]
    nlinarith [hre.2]
  rintro (hq | hq)
  · have hq' : |meridianMap g w 0 - neckCentre g| ≤ 7 / (24 * (g : ℝ)) := hq
    rw [e724] at hq'
    linarith [(abs_le.1 hq').1]
  · have hq' : |meridianMap g w 0 - neckCentre g| ≤ 17 / (18 * (g : ℝ)) := hq.2
    rw [e1718] at hq'
    linarith [(abs_le.1 hq').1]

/-- **The meridian lies off the neighbourhoods of the handlebody.**  For `g ≥ 2` the meridian of
the first handle does not meet the neighbourhood `handleSet g ε` of the standard handlebody, as
soon as `ε` is small enough. -/
theorem exists_forall_disjoint_handleSet_handleMeridian (hg : 2 ≤ g) :
    ∃ ε₀ > 0, ∀ ε ≤ ε₀, Disjoint (handleSet g ε)
      (handleMeridian g : Set (EuclideanSpace ℝ (Fin 3))) := by
  have hg0 : 0 < g := two_pos.trans_le hg
  have hcomp : IsCompact {w : ℂ | 9 / 10 ≤ ‖w‖ ∧ ‖w‖ ≤ 11 / 10} := by
    refine (isCompact_closedBall (0 : ℂ) (11 / 10)).of_isClosed_subset ?_ fun w hw => ?_
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    · rw [mem_closedBall_zero_iff]
      exact hw.2
  have hne : {w : ℂ | 9 / 10 ≤ ‖w‖ ∧ ‖w‖ ≤ 11 / 10}.Nonempty :=
    ⟨1, by
      show 9 / 10 ≤ ‖(1 : ℂ)‖ ∧ ‖(1 : ℂ)‖ ≤ 11 / 10
      rw [norm_one]
      norm_num⟩
  have hcont : ContinuousOn (fun w => defect g (meridianMap g w))
      {w : ℂ | 9 / 10 ≤ ‖w‖ ∧ ‖w‖ ≤ 11 / 10} :=
    ((contDiff_defect g).continuous.comp (contDiff_meridianMap g).continuous).continuousOn
  obtain ⟨w₀, hw₀, hmin⟩ := hcomp.exists_isMinOn hne hcont
  refine ⟨defect g (meridianMap g w₀), defect_meridianMap_pos hg0 hw₀.1 hw₀.2, fun ε hε => ?_⟩
  rw [Set.disjoint_left, coe_handleMeridian hg0, bandSet_meridianBand]
  rintro _ hq ⟨w, hw, rfl⟩
  have h1 := (mem_handleSet_iff_of_notMem hg (meridianMap_notMem_handleSupport hg hw.2)).1 hq
  have h2 := isMinOn_iff.1 hmin w hw
  linarith

/-! ### The meridian as a clasp -/

/-- **The meridian is a clasp of the standard surface** over the segment
`[-1 - ρ/2, -1 + 5/2 ρ]` of the `x`-axis, which runs from the outside of the surface to the
inside of the hole `0`: its band is an embedded annulus in the plane `y = 0` off the surface, its
core is an ellipse, and the part of the surface in the plane `y = 0` over the segment lies
inside the ellipse. -/
theorem isSheetClasp_meridianBand (hg : 0 < g) :
    IsSheetClasp g (meridianBand g) (-1 - holeRadius g / 2) (-1 + 5 / 2 * holeRadius g) where
  isBandFamily := isBandFamily_meridianBand hg
  disjoint := by
    rw [bandSet_meridianBand, Set.disjoint_left]
    rintro _ hq ⟨w, hw, rfl⟩
    have h1 := defect_meridianMap_pos hg hw.1 hw.2
    have h0 : defect g (meridianMap g w) = 0 := (Set.ext_iff.1 (carrier_eq_zeroSet g) _).1 hq
    linarith
  apply_one := fun p => meridianMap_apply_one g _
  exists_chart := by
    have hρ := holeRadius_pos hg
    refine ⟨fun X => -1 + holeRadius g + 3 / 2 * holeRadius g * X, fun _ => 3 ^ (g + 1), univ, 1,
      one_pos, isOpen_univ, subset_univ _,
      (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn, contDiffOn_const,
      fun X _ => ?_, fun _ _ => by positivity, by ring, by ring, fun s => ?_, fun X hX => ?_⟩
    · have hd : HasDerivAt (fun X : ℝ => -1 + holeRadius g + 3 / 2 * holeRadius g * X)
          (3 / 2 * holeRadius g) X := by
        simpa using ((hasDerivAt_id X).const_mul (3 / 2 * holeRadius g)).const_add
          (-1 + holeRadius g)
      rw [hd.deriv]
      positivity
    · have e : annulusBand 0 (9 / 10) (11 / 10) (s, 0) = curve s := by
        simp only [annulusBand, radius]
        norm_num
      rw [meridianBand, e, meridianMap, re_curve, im_curve, one_mul, one_mul]
    · have hX2 : 0 < 1 ^ 2 - X ^ 2 := by nlinarith [hX.1, hX.2]
      have h9 : (0 : ℝ) < 9 ^ g := by positivity
      show profile g (-1 + holeRadius g + 3 / 2 * holeRadius g * X) 0 <
        ((3 : ℝ) ^ (g + 1)) ^ 2 * (1 ^ 2 - X ^ 2)
      rw [sq_three_pow_succ]
      rcases lt_or_ge (profile g (-1 + holeRadius g + 3 / 2 * holeRadius g * X) 0) 0 with
        hneg | hnn
      · have hpos : 0 < 9 * 9 ^ g * (1 ^ 2 - X ^ 2) := by positivity
        linarith
      · have hxc : -1 + holeRadius g + 3 / 2 * holeRadius g * X < holeCentre g 0 := by
          rw [holeCentre_zero_eq hg]
          nlinarith [hX.2]
        obtain ⟨hx1, hx2, hP5⟩ := le_of_profile_nonneg_of_lt_holeCentre hg hxc hnn
        have hX1 : -(2 / 3) ≤ X := by
          by_contra hc
          push Not at hc
          nlinarith
        have hX3 : X ≤ 2 / 3 := by
          by_contra hc
          push Not at hc
          nlinarith
        have hX4 : 5 / 9 ≤ 1 ^ 2 - X ^ 2 := by nlinarith
        have h59 : (5 : ℝ) ^ g ≤ 9 ^ g := pow_le_pow_left₀ (by norm_num) (by norm_num) g
        nlinarith

/-! ### The three links of the block -/

/-- **The bracket of `u ∪ v₁` with the meridian**: `(-A² - A⁻²) (-A⁴ - A⁻⁴)²`.  Both annuli
pass through the meridian of the first handle. -/
theorem bracket_blockZero_union_handleMeridian (hg : 2 ≤ g) (A : ℂˣ)
    {K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hK : (K : Set (EuclideanSpace ℝ (Fin 3))) =
      sheet g 1 '' (neckAnnulus g ∪ holeAnnulus g 0 (6 / 5) (7 / 5)) ∪
        (handleMeridian g : Set (EuclideanSpace ℝ (Fin 3)))) :
    K.bracket A = (-(A : ℂ) ^ 2 - (A : ℂ)⁻¹ ^ 2) * (-(A : ℂ) ^ 4 - (A : ℂ)⁻¹ ^ 4) ^ 2 := by
  have hg0 : 0 < g := two_pos.trans_le hg
  have hρ := holeRadius_pos hg0
  have hx₀ := neckCentre_eq hg0
  have hc₀ := holeCentre_zero hg0
  have key := bracket_eq_of_annuliInRegion_of_isSheetClasp A (annuliInRegion_blockZero hg)
    (isSheetClasp_meridianBand hg0) (η := holeRadius g / 10) (st := id) (σ := fun _ => -1)
    (by positivity)
    (fun i => by
      fin_cases i
      · show 2 * (holeRadius g / 10) ≤ (26 / 5 * holeRadius g + 11 / 2 * holeRadius g) / 2
        linarith
      · show 2 * (holeRadius g / 10) ≤ (6 / 5 * holeRadius g + 7 / 5 * holeRadius g) / 2
        linarith)
    injective_id (fun _ => Or.inr rfl)
    (fun j => by
      fin_cases j
      · show -1 - holeRadius g / 2 + holeRadius g / 10 ≤
            neckCentre g + -1 * ((26 / 5 * holeRadius g + 11 / 2 * holeRadius g) / 2) ∧
          neckCentre g + -1 * ((26 / 5 * holeRadius g + 11 / 2 * holeRadius g) / 2) +
            holeRadius g / 10 ≤ -1 + 5 / 2 * holeRadius g
        constructor <;> linarith
      · show -1 - holeRadius g / 2 + holeRadius g / 10 ≤
            holeCentre g 0 + -1 * ((6 / 5 * holeRadius g + 7 / 5 * holeRadius g) / 2) ∧
          holeCentre g 0 + -1 * ((6 / 5 * holeRadius g + 7 / 5 * holeRadius g) / 2) +
            holeRadius g / 10 ≤ -1 + 5 / 2 * holeRadius g
        constructor <;> linarith)
    (fun i s hs _ hhi => by
      fin_cases i <;> rcases hs with rfl | rfl
      · exfalso
        have hhi' : neckCentre g + 1 * ((26 / 5 * holeRadius g + 11 / 2 * holeRadius g) / 2) <
            -1 + 5 / 2 * holeRadius g + holeRadius g / 10 := hhi
        linarith
      · exact ⟨0, rfl, rfl⟩
      · exfalso
        have hhi' : holeCentre g 0 + 1 * ((6 / 5 * holeRadius g + 7 / 5 * holeRadius g) / 2) <
            -1 + 5 / 2 * holeRadius g + holeRadius g / 10 := hhi
        linarith
      · exact ⟨1, rfl, rfl⟩)
    (fun j j' hjj' => by
      fin_cases j <;> fin_cases j'
      · exact absurd hjj' (by decide)
      · show neckCentre g + -1 * ((26 / 5 * holeRadius g + 11 / 2 * holeRadius g) / 2) +
            holeRadius g / 10 <
          holeCentre g 0 + -1 * ((6 / 5 * holeRadius g + 7 / 5 * holeRadius g) / 2)
        linarith
      · exact absurd hjj' (by decide)
      · exact absurd hjj' (by decide))
    (by norm_num) (K := K) (by rw [hK, coe_handleMeridian hg0, blockZero_eq])
  rw [key, Units.val_inv_eq_inv_val]
  ring

/-- **The bracket of `v₁ ∪ v₁' ∪ v₂` with the meridian**: `(-A² - A⁻²)² (-A⁴ - A⁻⁴)²`.  The two
annuli about the hole `0` pass through the meridian of the first handle, the third does not. -/
theorem bracket_blockOne_union_handleMeridian (hg : 2 ≤ g) (A : ℂˣ)
    {K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hK : (K : Set (EuclideanSpace ℝ (Fin 3))) =
      sheet g 1 '' (holeAnnulus g 0 (6 / 5) (7 / 5) ∪ holeAnnulus g 0 (8 / 5) (9 / 5) ∪
          holeAnnulus g 1 (6 / 5) (7 / 5)) ∪
        (handleMeridian g : Set (EuclideanSpace ℝ (Fin 3)))) :
    K.bracket A = (-(A : ℂ) ^ 2 - (A : ℂ)⁻¹ ^ 2) ^ 2 * (-(A : ℂ) ^ 4 - (A : ℂ)⁻¹ ^ 4) ^ 2 := by
  have hg0 : 0 < g := two_pos.trans_le hg
  have hρ := holeRadius_pos hg0
  have hx₀ := neckCentre_eq hg0
  have hc₀ := holeCentre_zero hg0
  have hc₁ := holeCentre_one hg0
  have key := bracket_eq_of_annuliInRegion_of_isSheetClasp A (annuliInRegion_three hg)
    (isSheetClasp_meridianBand hg0) (η := holeRadius g / 10) (st := ![1, 0])
    (σ := fun _ => -1) (by positivity)
    (fun i => by
      fin_cases i
      · show 2 * (holeRadius g / 10) ≤ (6 / 5 * holeRadius g + 7 / 5 * holeRadius g) / 2
        linarith
      · show 2 * (holeRadius g / 10) ≤ (8 / 5 * holeRadius g + 9 / 5 * holeRadius g) / 2
        linarith
      · show 2 * (holeRadius g / 10) ≤ (6 / 5 * holeRadius g + 7 / 5 * holeRadius g) / 2
        linarith)
    (by decide) (fun _ => Or.inr rfl)
    (fun j => by
      fin_cases j
      · show -1 - holeRadius g / 2 + holeRadius g / 10 ≤
            holeCentre g 0 + -1 * ((8 / 5 * holeRadius g + 9 / 5 * holeRadius g) / 2) ∧
          holeCentre g 0 + -1 * ((8 / 5 * holeRadius g + 9 / 5 * holeRadius g) / 2) +
            holeRadius g / 10 ≤ -1 + 5 / 2 * holeRadius g
        constructor <;> linarith
      · show -1 - holeRadius g / 2 + holeRadius g / 10 ≤
            holeCentre g 0 + -1 * ((6 / 5 * holeRadius g + 7 / 5 * holeRadius g) / 2) ∧
          holeCentre g 0 + -1 * ((6 / 5 * holeRadius g + 7 / 5 * holeRadius g) / 2) +
            holeRadius g / 10 ≤ -1 + 5 / 2 * holeRadius g
        constructor <;> linarith)
    (fun i s hs _ hhi => by
      fin_cases i <;> rcases hs with rfl | rfl
      · exfalso
        have hhi' : holeCentre g 0 + 1 * ((6 / 5 * holeRadius g + 7 / 5 * holeRadius g) / 2) <
            -1 + 5 / 2 * holeRadius g + holeRadius g / 10 := hhi
        linarith
      · exact ⟨1, rfl, rfl⟩
      · exfalso
        have hhi' : holeCentre g 0 + 1 * ((8 / 5 * holeRadius g + 9 / 5 * holeRadius g) / 2) <
            -1 + 5 / 2 * holeRadius g + holeRadius g / 10 := hhi
        linarith
      · exact ⟨0, rfl, rfl⟩
      · exfalso
        have hhi' : holeCentre g 1 + 1 * ((6 / 5 * holeRadius g + 7 / 5 * holeRadius g) / 2) <
            -1 + 5 / 2 * holeRadius g + holeRadius g / 10 := hhi
        linarith
      · exfalso
        have hhi' : holeCentre g 1 + -1 * ((6 / 5 * holeRadius g + 7 / 5 * holeRadius g) / 2) <
            -1 + 5 / 2 * holeRadius g + holeRadius g / 10 := hhi
        linarith)
    (fun j j' hjj' => by
      fin_cases j <;> fin_cases j'
      · exact absurd hjj' (by decide)
      · show holeCentre g 0 + -1 * ((8 / 5 * holeRadius g + 9 / 5 * holeRadius g) / 2) +
            holeRadius g / 10 <
          holeCentre g 0 + -1 * ((6 / 5 * holeRadius g + 7 / 5 * holeRadius g) / 2)
        linarith
      · exact absurd hjj' (by decide)
      · exact absurd hjj' (by decide))
    (by norm_num) (K := K) (by rw [hK, coe_handleMeridian hg0, blockOne_eq])
  rw [key, Units.val_inv_eq_inv_val]

/-- **The bracket of `v₂` with the meridian**: `(-A² - A⁻²)²`.  The annulus about the hole `1`
and the meridian of the first handle are not linked. -/
theorem bracket_blockTwo_union_handleMeridian (hg : 2 ≤ g) (A : ℂˣ)
    {K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hK : (K : Set (EuclideanSpace ℝ (Fin 3))) =
      sheet g 1 '' holeAnnulus g 1 (6 / 5) (7 / 5) ∪
        (handleMeridian g : Set (EuclideanSpace ℝ (Fin 3)))) :
    K.bracket A = (-(A : ℂ) ^ 2 - (A : ℂ)⁻¹ ^ 2) ^ 2 := by
  have hg0 : 0 < g := two_pos.trans_le hg
  have hρ := holeRadius_pos hg0
  have hx₀ := neckCentre_eq hg0
  have hc₁ := holeCentre_one hg0
  have key := bracket_eq_of_annuliInRegion_of_isSheetClasp A (annuliInRegion_blockTwo hg)
    (isSheetClasp_meridianBand hg0) (η := holeRadius g / 10) (st := Fin.elim0) (σ := Fin.elim0)
    (by positivity)
    (fun _ => by
      show 2 * (holeRadius g / 10) ≤ (6 / 5 * holeRadius g + 7 / 5 * holeRadius g) / 2
      linarith)
    (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0)
    (fun i s hs _ hhi => by
      exfalso
      rcases hs with rfl | rfl
      · have hhi' : holeCentre g 1 + 1 * ((6 / 5 * holeRadius g + 7 / 5 * holeRadius g) / 2) <
            -1 + 5 / 2 * holeRadius g + holeRadius g / 10 := hhi
        linarith
      · have hhi' : holeCentre g 1 + -1 * ((6 / 5 * holeRadius g + 7 / 5 * holeRadius g) / 2) <
            -1 + 5 / 2 * holeRadius g + holeRadius g / 10 := hhi
        linarith)
    (fun j => j.elim0) (by norm_num) (K := K)
    (by rw [hK, coe_handleMeridian hg0, blockTwo_eq])
  rw [key, Units.val_inv_eq_inv_val]
  simp

end Surface.StandardModel
