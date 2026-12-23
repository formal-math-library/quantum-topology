import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.EdgeModel

/-!
# Collar coordinates of the rounded rectangles

Near the rounded rectangles of the slices `x₂ = const` of the strip between two walls, the
direction from the middle of the slice, the slice and the level are coordinates: the point with
direction `u`, slice `ζ` and level `r` is sent to `(r, (1 + 4 ζ) u)`. They map the points of the
thin strip with level less than one diffeomorphically onto `|z₀| < 1`, `0 < ‖(z₁, z₂)‖ < 2`.

## Main definitions

* `Canon.Smoothing.edgeCoord`: the coordinates.
* `Canon.Smoothing.edgeCollar`: their inverse.
-/

noncomputable section

open Set Filter Function Real
open scoped ContDiff Manifold Topology

namespace Canon.Smoothing

attribute [-simp] Cone.planeProj_apply Cone.join_apply

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The projection of space to the coordinates in a slice. -/
def sliceProj : E3 →L[ℝ] E2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => !₂[z 0, z 1]
      map_add' := fun z w => by ext l; fin_cases l <;> simp
      map_smul' := fun c z => by ext l; fin_cases l <;> simp }

theorem sliceProj_apply (z : E3) : sliceProj z = !₂[z 0, z 1] := rfl

/-- The vector in its slice from the middle to a point. -/
def sliceVector (x : E3) : E2 := sliceProj (edgeRadial x)

theorem sliceVector_apply (x : E3) : sliceVector x = !₂[x 0, x 1 - 5 / 2] := by
  simp [sliceVector, sliceProj_apply, edgeRadial_apply]

theorem contDiff_sliceVector : ContDiff ℝ ∞ sliceVector := by
  have h : sliceVector = fun x => sliceProj x - !₂[(0 : ℝ), 5 / 2] := funext fun x => by
    ext i; fin_cases i <;> simp [sliceVector_apply, sliceProj_apply]
  rw [h]
  exact sliceProj.contDiff.sub contDiff_const

/-- The coordinates near the rounded rectangles: the level and, with the length `1 + 4 x₂`, the
direction from the middle of the slice. -/
def edgeCoord (a b : ℝ) (x : E3) : E3 :=
  Cone.join (edgeLevel a b x, (1 + 4 * x 2) • ‖sliceVector x‖⁻¹ • sliceVector x)

/-- The points of the thin strip with level strictly between `-1` and `1`. -/
def edgeBand (a b : ℝ) : Set E3 := edgeDomain a b ∩ {x | edgeLevel a b x < 1}

/-- The image of the coordinates. -/
def edgeTarget : Set E3 :=
  {z | |z 0| < 1 ∧ 0 < ‖Cone.planeProj z‖ ∧ ‖Cone.planeProj z‖ < 2}

variable {a b : ℝ}

section Bounds

variable (ha : 0 < a) (ha' : a ≤ 1 / 2) (hb : 0 < b) (hb' : b ≤ 1 / 2)

include ha ha' hb hb' in
theorem isOpen_edgeBand : IsOpen (edgeBand a b) := by
  have hc := (contDiff_edgeLevel ha ha' hb hb').continuous
  have h1 := (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).continuous
  have h2 := (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).continuous
  exact ((isOpen_lt continuous_const h1).inter ((isOpen_lt h1 continuous_const).inter
    ((isOpen_lt h2.abs continuous_const).inter (isOpen_lt continuous_const hc)))).inter
    (isOpen_lt hc continuous_const)

include ha ha' hb hb' in
theorem sliceVector_ne_zero {x : E3} (hx : x ∈ edgeBand a b) : sliceVector x ≠ 0 := fun h => by
  have h0 : x 0 = 0 := by simpa [sliceVector_apply] using congrArg (fun v : E2 => v 0) h
  have h1 : x 1 - 5 / 2 = 0 := by simpa [sliceVector_apply] using congrArg (fun v : E2 => v 1) h
  exact hx.2.ne (edgeLevel_eq_one ha ha' hb hb' (by rw [h0, abs_zero]; norm_num)
    ⟨by linarith, by linarith⟩)

theorem one_add_four_mul_pos {x : E3} (hx : x ∈ edgeBand a b) : 0 < 1 + 4 * x 2 := by
  linarith [(abs_lt.1 hx.1.2.2.1).1]

include ha ha' hb hb' in
theorem norm_planeProj_edgeCoord {x : E3} (hx : x ∈ edgeBand a b) :
    ‖Cone.planeProj (edgeCoord a b x)‖ = 1 + 4 * x 2 := by
  rw [edgeCoord, Cone.planeProj_join, norm_smul, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (sliceVector_ne_zero ha ha' hb hb' hx)), mul_one,
    Real.norm_of_nonneg (one_add_four_mul_pos hx).le]

theorem edgeCoord_zero (x : E3) : edgeCoord a b x 0 = edgeLevel a b x := by
  simp [edgeCoord, Cone.join_apply]

include ha ha' hb hb' in
theorem contDiffOn_edgeCoord : ContDiffOn ℝ ∞ (edgeCoord a b) (edgeBand a b) := fun x hx => by
  have hv := contDiff_sliceVector.contDiffAt (x := x)
  have hn := sliceVector_ne_zero ha ha' hb hb' hx
  exact (Cone.join.contDiff.contDiffAt.comp x
    ((contDiff_edgeLevel ha ha' hb hb').contDiffAt.prodMk
      ((contDiffAt_const.add (contDiffAt_const.mul
        (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).contDiff.contDiffAt)).smul
          (((hv.norm ℝ hn).inv (norm_ne_zero_iff.2 hn)).smul hv)))).contDiffWithinAt

include ha ha' hb hb' in
/-- The coordinates separate the points of the strip. -/
theorem injOn_edgeCoord : InjOn (edgeCoord a b) (edgeBand a b) := by
  intro x hx y hy h
  wlog hle : ‖sliceVector x‖ ≤ ‖sliceVector y‖ generalizing x y
  · exact (this hy hx h.symm (le_of_not_ge hle)).symm
  have hlev : edgeLevel a b x = edgeLevel a b y := by
    rw [← edgeCoord_zero x, ← edgeCoord_zero y, h]
  have h2 : x 2 = y 2 := by
    have := norm_planeProj_edgeCoord ha ha' hb hb' hx
    rw [h, norm_planeProj_edgeCoord ha ha' hb hb' hy] at this
    linarith
  have hdir : ‖sliceVector x‖⁻¹ • sliceVector x = ‖sliceVector y‖⁻¹ • sliceVector y := by
    have := congrArg Cone.planeProj h
    simp only [edgeCoord, Cone.planeProj_join, h2] at this
    exact smul_right_injective E2 (one_add_four_mul_pos hy).ne' this
  have hxn := norm_pos_iff.2 (sliceVector_ne_zero ha ha' hb hb' hx)
  have hyn := norm_pos_iff.2 (sliceVector_ne_zero ha ha' hb hb' hy)
  set s := ‖sliceVector x‖ / ‖sliceVector y‖ with hs
  have hv : sliceVector x = s • sliceVector y := by
    rw [hs, div_eq_mul_inv, mul_smul, ← hdir, smul_inv_smul₀ hxn.ne']
  have hpt : edgeMiddle (y 2) + s • edgeRadial y = x := by
    have e0 : x 0 = s * y 0 := by
      simpa [sliceVector_apply] using congrArg (fun v : E2 => v 0) hv
    have e1 : x 1 - 5 / 2 = s * (y 1 - 5 / 2) := by
      simpa [sliceVector_apply] using congrArg (fun v : E2 => v 1) hv
    obtain ⟨g0, g1, g2⟩ := segment_edgeMiddle_apply y s
    ext i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, g0, g1, g2] <;> linarith
  have hs1 := eq_of_edgeLevel_eq ha ha' hb hb' hy.1 (s := s)
    ⟨div_nonneg hxn.le hyn.le, (div_le_one hyn).2 hle⟩ (by rw [hpt, hlev]) hy.2
  rw [← hpt, hs1, one_smul, edgeRadial, add_sub_cancel]

include ha ha' hb hb' in
/-- Every value of the coordinates is taken. -/
theorem surjOn_edgeCoord : SurjOn (edgeCoord a b) (edgeBand a b) edgeTarget := by
  intro z hz
  set q := Cone.planeProj z with hq
  have hqn : 0 < ‖q‖ := hz.2.1
  set u : E2 := ‖q‖⁻¹ • q with hu
  have hun : ‖u‖ = 1 := by rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hqn.ne']
  set ζ := (‖q‖ - 1) / 4 with hζ
  set v : E3 := !₂[u 0, u 1, 0] with hv
  have hv0 : v 0 = u 0 := by simp [hv]
  have hv1 : v 1 = u 1 := by simp [hv]
  have hv2 : v 2 = 0 := by simp [hv]
  have hm : edgeMiddle ζ 0 = 0 ∧ edgeMiddle ζ 1 = 5 / 2 ∧ edgeMiddle ζ 2 = ζ := by
    simp [edgeMiddle]
  set m := max (|u 0| / 5) (|u 1| / (7 / 4)) with hmdef
  have hm0 : 0 < m := by
    by_contra hle
    push Not at hle
    have h0 : u 0 = 0 := abs_eq_zero.1 (le_antisymm (by
      have := (le_max_left _ _).trans hle
      linarith [(div_le_iff₀ (by norm_num : (0 : ℝ) < 5)).1 this]) (abs_nonneg _))
    have h1 : u 1 = 0 := abs_eq_zero.1 (le_antisymm (by
      have := (le_max_right _ _).trans hle
      linarith [(div_le_iff₀ (by norm_num : (0 : ℝ) < 7 / 4)).1 this]) (abs_nonneg _))
    have : u = 0 := by ext i; fin_cases i <;> simpa
    rw [this, norm_zero] at hun
    exact zero_ne_one hun
  let φ : ℝ → ℝ := fun l => edgeLevel a b (edgeMiddle ζ + l • v)
  have hφc : Continuous φ := (contDiff_edgeLevel ha ha' hb hb').continuous.comp (by fun_prop)
  have hζ2 : |ζ| < 1 / 4 := by
    rw [hζ, abs_lt]; constructor <;> linarith [hz.2.1, hz.2.2]
  have hco : ∀ l, (edgeMiddle ζ + l • v) 0 = l * u 0 ∧
      (edgeMiddle ζ + l • v) 1 = 5 / 2 + l * u 1 ∧ (edgeMiddle ζ + l • v) 2 = ζ := fun l => by
    simp [hv0, hv1, hv2, hm.1, hm.2.1, hm.2.2]
  have hstrip : ∀ l ∈ Icc (0 : ℝ) m⁻¹, |l * u 1| ≤ 7 / 4 := fun l hl => by
    rw [abs_mul, abs_of_nonneg hl.1]
    have h1 : |u 1| ≤ 7 / 4 * m :=
      (div_le_iff₀' (by norm_num : (0 : ℝ) < 7 / 4)).1 (le_max_right _ _)
    calc l * |u 1| ≤ m⁻¹ * (7 / 4 * m) := mul_le_mul hl.2 h1 (abs_nonneg _) (inv_nonneg.2 hm0.le)
      _ = 7 / 4 := by field_simp
  have hstart : φ 0 = 1 := edgeLevel_eq_one ha ha' hb hb'
    (by rw [(hco 0).1, zero_mul, abs_zero]; norm_num)
      (by rw [(hco 0).2.1]; constructor <;> norm_num)
  have hend : φ m⁻¹ ≤ -1 := by
    refine edgeLevel_le_neg_one ha ha' hb hb' (by rw [(hco _).2.2]; exact hζ2) ?_
    rw [(hco _).1, (hco _).2.1]
    rcases max_choice (|u 0| / 5) (|u 1| / (7 / 4)) with h | h
    · right; right
      rw [abs_mul, abs_inv, abs_of_pos hm0, hmdef, h, inv_div, div_mul_cancel₀]
      exact fun h0 => hm0.ne' (by rw [hmdef, h, h0, zero_div])
    · have habs : |m⁻¹ * u 1| = 7 / 4 := by
        rw [abs_mul, abs_inv, abs_of_pos hm0, hmdef, h, inv_div, div_mul_cancel₀]
        exact fun h0 => hm0.ne' (by rw [hmdef, h, h0, zero_div])
      rcases le_or_gt 0 (m⁻¹ * u 1) with hp | hp
      · rw [abs_of_nonneg hp] at habs
        right; left; constructor <;> linarith
      · rw [abs_of_neg hp] at habs
        left; constructor <;> linarith
  obtain ⟨l, hl, hlz⟩ := intermediate_value_Icc' (inv_nonneg.2 hm0.le) hφc.continuousOn
    (show z 0 ∈ Icc (φ m⁻¹) (φ 0) from
      ⟨hend.trans (abs_lt.1 hz.1).1.le, hstart ▸ (abs_lt.1 hz.1).2.le⟩)
  have hl0 : 0 < l := hl.1.lt_of_ne fun h => by
    rw [← h, hstart] at hlz
    linarith [(abs_lt.1 hz.1).2]
  set x := edgeMiddle ζ + l • v
  have hsl : sliceVector x = l • u := by
    ext i; fin_cases i <;> simp [sliceVector_apply, x, hv0, hv1, hm.1, hm.2.1]
  have hxb : x ∈ edgeBand a b := by
    obtain ⟨hlo, hhi⟩ := abs_le.1 (hstrip l hl)
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [(hco l).2.1]; linarith
    · rw [(hco l).2.1]; linarith
    · rw [(hco l).2.2]; exact hζ2
    · rw [show edgeLevel a b x = z 0 from hlz]; exact (abs_lt.1 hz.1).1
    · show edgeLevel a b x < 1
      rw [show edgeLevel a b x = z 0 from hlz]; exact (abs_lt.1 hz.1).2
  refine ⟨x, hxb, ?_⟩
  rw [edgeCoord, show edgeLevel a b x = z 0 from hlz, hsl, norm_smul, hun, mul_one,
    Real.norm_of_nonneg hl0.le, inv_smul_smul₀ hl0.ne', (hco l).2.2, hζ]
  conv_rhs => rw [← Cone.join_planeProj z]
  congr 2
  rw [show 1 + 4 * ((‖q‖ - 1) / 4) = ‖q‖ by ring, hu, smul_inv_smul₀ hqn.ne']

include ha ha' hb hb' in
theorem bijective_mfderiv_edgeCoord {x : E3} (hx : x ∈ edgeBand a b) :
    Bijective (mfderiv (𝓡 3) 𝓘(ℝ, E3) (edgeCoord a b) x) := by
  have hopen := (isOpen_edgeBand ha ha' hb hb').mem_nhds hx
  have hd : DifferentiableAt ℝ (edgeCoord a b) x :=
    ((contDiffOn_edgeCoord ha ha' hb hb').differentiableOn (by simp)).differentiableAt hopen
  rw [mfderiv_eq_fderiv]
  have hinj : Injective (fderiv ℝ (edgeCoord a b) x).toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    set Q : E3 → E2 := fun y => Cone.planeProj (edgeCoord a b y)
    have hQ : HasFDerivAt Q (Cone.planeProj.comp (fderiv ℝ (edgeCoord a b) x)) x :=
      Cone.planeProj.hasFDerivAt.comp x hd.hasFDerivAt
    have hQw : Cone.planeProj.comp (fderiv ℝ (edgeCoord a b) x) w = 0 := by
      show Cone.planeProj (fderiv ℝ (edgeCoord a b) x w) = 0
      rw [show fderiv ℝ (edgeCoord a b) x w = 0 from hw, map_zero]
    -- the level does not change along `w`
    have hlev : fderiv ℝ (edgeLevel a b) x w = 0 := by
      have h0 : HasFDerivAt (fun y => edgeCoord a b y 0)
          ((EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).comp
            (fderiv ℝ (edgeCoord a b) x)) x :=
        (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt.comp x hd.hasFDerivAt
      rw [show (fun y => edgeCoord a b y 0) = edgeLevel a b from funext edgeCoord_zero] at h0
      rw [h0.fderiv]
      show (fderiv ℝ (edgeCoord a b) x w) 0 = 0
      rw [show fderiv ℝ (edgeCoord a b) x w = 0 from hw]
      simp
    -- nor does the slice
    set p2 : E3 →L[ℝ] ℝ := EuclideanSpace.proj 2
    have hw2 : w 2 = 0 := by
      have he : (fun y => ‖Q y‖ ^ 2) =ᶠ[𝓝 x] fun y => (1 + 4 * p2 y) ^ 2 :=
        eventually_of_mem hopen fun y hy => by
          show ‖Q y‖ ^ 2 = _
          rw [norm_planeProj_edgeCoord ha ha' hb hb' hy]
          rfl
      have h2 : HasFDerivAt (fun y => (1 + 4 * p2 y) ^ 2)
          ((2 * (1 + 4 * x 2)) • ((4 : ℝ) • p2)) x := by
        refine (((p2.hasFDerivAt (x := x)).const_mul 4).const_add 1 |>.pow 2).congr_fderiv ?_
        ext v
        simp [p2]
        left
        ring
      have := congrArg (fun L : E3 →L[ℝ] ℝ => L w)
        ((hQ.norm_sq.congr_of_eventuallyEq he.symm).unique h2)
      simp only [ContinuousLinearMap.coe_comp, comp_apply, smul_apply] at this
      rw [show Cone.planeProj (fderiv ℝ (edgeCoord a b) x w) = 0 from hQw, map_zero,
        nsmul_zero] at this
      have hne := (one_add_four_mul_pos hx).ne'
      simpa [p2, hne] using this.symm
    -- so `w` is radial
    set f : E3 → ℝ := fun y => ‖sliceVector y‖ * (1 + 4 * p2 y)⁻¹
    have hf : DifferentiableAt ℝ f x := by
      have hne : (fun y => 1 + 4 * p2 y) x ≠ 0 := (one_add_four_mul_pos hx).ne'
      have hnum := (contDiff_sliceVector.differentiable (by simp) x).norm ℝ
        (sliceVector_ne_zero ha ha' hb hb' hx)
      have hden : DifferentiableAt ℝ (fun y => 1 + 4 * p2 y) x :=
        (p2.differentiableAt.const_mul 4).const_add 1
      exact hnum.fun_mul (hden.inv hne)
    have hvQ : sliceVector =ᶠ[𝓝 x] fun y => f y • Q y := eventually_of_mem hopen fun y hy => by
      show sliceVector y = f y • Cone.planeProj (edgeCoord a b y)
      rw [edgeCoord, Cone.planeProj_join, smul_smul, smul_smul]
      conv_lhs => rw [← one_smul ℝ (sliceVector y)]
      congr 1
      have := one_add_four_mul_pos hy
      have := norm_pos_iff.2 (sliceVector_ne_zero ha ha' hb hb' hy)
      simp only [f, p2, PiLp.proj_apply]
      field_simp
    have hvw : sliceProj w = (fderiv ℝ f x w) • Q x := by
      have hsl : HasFDerivAt sliceVector sliceProj x := by
        have e : sliceVector = fun y => sliceProj y - !₂[(0 : ℝ), 5 / 2] := funext fun y => by
          ext i; fin_cases i <;> simp [sliceVector_apply, sliceProj_apply]
        rw [e]
        exact sliceProj.hasFDerivAt.sub_const _
      have := congrArg (fun L : E3 →L[ℝ] E2 => L w)
        (hsl.unique ((hf.hasFDerivAt.fun_smul hQ).congr_of_eventuallyEq hvQ))
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] at this
      rwa [hQw, smul_zero, zero_add] at this
    obtain ⟨c, hc⟩ : ∃ c : ℝ, w = c • edgeRadial x := by
      have hfx : f x ≠ 0 := (mul_pos (norm_pos_iff.2 (sliceVector_ne_zero ha ha' hb hb' hx))
        (inv_pos.2 (one_add_four_mul_pos hx))).ne'
      refine ⟨fderiv ℝ f x w / f x, ?_⟩
      have e : sliceProj w = (fderiv ℝ f x w / f x) • sliceVector x := by
        rw [hvw, hvQ.self_of_nhds, smul_smul, div_mul_cancel₀ _ hfx]
      have e0 := congrArg (fun v : E2 => v 0) e
      have e1 := congrArg (fun v : E2 => v 1) e
      simp only [sliceProj_apply, sliceVector_apply] at e0 e1
      ext i
      fin_cases i <;> simp_all [edgeRadial_apply]
    have hneg := (fderiv_edgeLevel_edgeRadial ha ha' hb hb' hx.1.1 hx.1.2.1).2
      ⟨hx.1.2.2.2, hx.2⟩
    rw [hc, map_smul, smul_eq_mul, mul_eq_zero] at hlev
    rw [hc, hlev.resolve_right hneg.ne, zero_smul]
  exact ⟨hinj, (fderiv ℝ (edgeCoord a b) x).toLinearMap.injective_iff_surjective.1 hinj⟩

/-- The point with given coordinates. -/
def edgeCollar (a b : ℝ) : E3 → E3 := invFunOn (edgeCoord a b) (edgeBand a b)

include ha ha' hb hb' in
theorem edgeCollar_mem {z : E3} (hz : z ∈ edgeTarget) :
    edgeCollar a b z ∈ edgeBand a b ∧ edgeCoord a b (edgeCollar a b z) = z :=
  ⟨invFunOn_mem (surjOn_edgeCoord ha ha' hb hb' hz),
    invFunOn_eq (surjOn_edgeCoord ha ha' hb hb' hz)⟩

include ha ha' hb hb' in
theorem edgeCollar_edgeCoord {x : E3} (hx : x ∈ edgeBand a b) :
    edgeCollar a b (edgeCoord a b x) = x :=
  (injOn_edgeCoord ha ha' hb hb').leftInvOn_invFunOn hx

include ha ha' hb hb' in
theorem edgeLevel_edgeCollar {z : E3} (hz : z ∈ edgeTarget) :
    edgeLevel a b (edgeCollar a b z) = z 0 := by
  rw [← edgeCoord_zero, (edgeCollar_mem ha ha' hb hb' hz).2]

include ha ha' hb hb' in
theorem isLocalDiffeomorphAt_edgeCoord {x : E3} (hx : x ∈ edgeBand a b) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (edgeCoord a b) x :=
  Canon.isLocalDiffeomorphAt_of_bijective_mfderiv (isOpen_edgeBand ha ha' hb hb')
    (contDiffOn_edgeCoord ha ha' hb hb').contMDiffOn hx
    (bijective_mfderiv_edgeCoord ha ha' hb hb' hx)

include ha ha' hb hb' in
theorem isLocalDiffeomorphAt_edgeCollar {z : E3} (hz : z ∈ edgeTarget) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (edgeCollar a b) z := by
  obtain ⟨hx, hxz⟩ := edgeCollar_mem ha ha' hb hb' hz
  obtain ⟨Φ, hΦ, he⟩ := isLocalDiffeomorphAt_edgeCoord ha ha' hb hb' hx
  have he' : edgeCoord a b (edgeCollar a b z) = Φ (edgeCollar a b z) := he hΦ
  have hzt : z ∈ Φ.target := by rw [← hxz, he']; exact Φ.map_source hΦ
  refine IsLocalDiffeomorphAt.congr_of_eventuallyEq ⟨Φ.symm, hzt, fun _ _ => rfl⟩ ?_
  have hsym : Φ.symm z = edgeCollar a b z := by
    conv_lhs => rw [← hxz, he']
    exact Φ.left_inv hΦ
  filter_upwards [Φ.open_target.mem_nhds hzt,
    (Φ.contMDiffOn_invFun.continuousOn.continuousAt (Φ.open_target.mem_nhds hzt)).preimage_mem_nhds
      ((isOpen_edgeBand ha ha' hb hb').mem_nhds (by rw [show Φ.invFun z = _ from hsym]; exact hx))]
    with w hw hwband
  show edgeCollar a b w = Φ.symm w
  have hsrc : Φ.symm w ∈ Φ.source := Φ.map_target hw
  have : edgeCoord a b (Φ.symm w) = w := (he hsrc).trans (Φ.right_inv hw)
  conv_lhs => rw [← this]
  exact edgeCollar_edgeCoord ha ha' hb hb' hwband

end Bounds

end Canon.Smoothing

end
