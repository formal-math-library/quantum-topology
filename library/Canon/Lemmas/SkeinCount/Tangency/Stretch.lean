/-
Stretching the cube to space along the boundaries of the tangency model.
-/
import Canon.Lemmas.SkeinCount.Tangency.Triangular
import Canon.Lemmas.SkeinCount.Walls.FramingChangeModel

/-!
# Stretching the cube

The boundary of the tangency model of parameter `s`, contracted, runs through the open cube.  Here
the cube is carried to the whole space by diffeomorphisms that take these arcs to the whole arcs of
the model, of the parameters `s / (1 - s²)`.

## Main results

* `SkeinsOnBranes.isAxialFamily_stretchCube`: the diffeomorphisms.
* `SkeinsOnBranes.stretchCube_arc`: they carry arcs to arcs.
-/

open Set
open scoped ContDiff

noncomputable section

namespace SkeinsOnBranes

/-- The open interval from `-1` to `1` stretched to the line. -/
def stretchLine (u : ℝ) : ℝ :=
  u / (1 - u ^ 2)

/-- The interval stretched to the line in such a way that the squares are stretched by
`stretchLine`. -/
def stretchRoot (z : ℝ) : ℝ :=
  z * (√(1 - z ^ 4))⁻¹

/-- The factor by which the inverses contract. -/
def contraction (r : ℝ) : ℝ :=
  √(2 / (1 + √(1 + 4 * r ^ 2)))

theorem contraction_spec (r : ℝ) :
    0 < contraction r ∧ 1 - contraction r ^ 4 * r ^ 2 = contraction r ^ 2 := by
  have h : 0 ≤ 1 + 4 * r ^ 2 := by positivity
  set S := √(1 + 4 * r ^ 2) with hS
  have hS2 : S ^ 2 = 1 + 4 * r ^ 2 := Real.sq_sqrt h
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hu : 0 < 2 / (1 + S) := by positivity
  refine ⟨Real.sqrt_pos.2 hu, ?_⟩
  have h2 : contraction r ^ 2 = 2 / (1 + S) := Real.sq_sqrt hu.le
  rw [show contraction r ^ 4 = (contraction r ^ 2) ^ 2 by ring, h2]
  field_simp
  linarith

theorem one_sub_sq_pos {u : ℝ} (hu : u ∈ Ioo (-1) 1) : 0 < 1 - u ^ 2 := by
  nlinarith [hu.1, hu.2]

theorem hasDerivAt_stretchLine {u : ℝ} (hu : u ∈ Ioo (-1) 1) :
    HasDerivAt stretchLine ((1 + u ^ 2) / (1 - u ^ 2) ^ 2) u := by
  have h := (hasDerivAt_id' u).fun_div ((hasDerivAt_pow 2 u).const_sub 1) (one_sub_sq_pos hu).ne'
  refine h.congr_deriv ?_
  congr 1
  simp
  ring

theorem contDiffAt_stretchLine {u : ℝ} (hu : u ∈ Ioo (-1) 1) : ContDiffAt ℝ ∞ stretchLine u :=
  contDiffAt_id.div (contDiffAt_const.sub (contDiffAt_id.pow 2)) (one_sub_sq_pos hu).ne'

theorem bijOn_stretchLine : BijOn stretchLine (Ioo (-1) 1) univ := by
  refine ⟨mapsTo_univ _ _, fun u hu v hv huv => ?_, fun r _ => ?_⟩
  · have h1 : u * (1 - v ^ 2) = v * (1 - u ^ 2) :=
      (div_eq_div_iff (one_sub_sq_pos hu).ne' (one_sub_sq_pos hv).ne').1 huv
    have h2 : 0 < 1 + u * v := by nlinarith [hu.1, hu.2, hv.1, hv.2]
    exact sub_eq_zero.1 ((mul_eq_zero.1 (show (1 + u * v) * (u - v) = 0 by linarith)).resolve_left
      h2.ne')
  · obtain ⟨h1, h2⟩ := contraction_spec r
    have h3 : 1 - (contraction r ^ 2 * r) ^ 2 = contraction r ^ 2 := by linarith
    refine ⟨contraction r ^ 2 * r, abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 (by nlinarith)), ?_⟩
    rw [stretchLine, h3]
    field_simp

theorem one_sub_pow_four_pos {z : ℝ} (hz : z ∈ Ioo (-1) 1) : 0 < 1 - z ^ 4 := by
  have h1 := one_sub_sq_pos hz
  nlinarith [sq_nonneg z]

theorem exists_hasDerivAt_stretchRoot {z : ℝ} (hz : z ∈ Ioo (-1) 1) :
    ∃ d, 0 < d ∧ HasDerivAt stretchRoot d z := by
  have h0 := one_sub_pow_four_pos hz
  have h1 : 0 < √(1 - z ^ 4) := Real.sqrt_pos.2 h0
  have h2 := (hasDerivAt_id' z).fun_mul
    ((((hasDerivAt_pow 4 z).const_sub 1).sqrt h0.ne').fun_inv h1.ne')
  refine ⟨_, ?_, h2⟩
  have h3 : 0 ≤ z * (-(-(((4 : ℕ) : ℝ) * z ^ (4 - 1)) / (2 * √(1 - z ^ 4))) /
      √(1 - z ^ 4) ^ 2) := by
    rw [show z * (-(-(((4 : ℕ) : ℝ) * z ^ (4 - 1)) / (2 * √(1 - z ^ 4))) / √(1 - z ^ 4) ^ 2) =
      2 * z ^ 4 / (√(1 - z ^ 4) * √(1 - z ^ 4) ^ 2) by field_simp; norm_num; ring]
    positivity
  have h4 := inv_pos.2 h1
  linarith

theorem contDiffAt_stretchRoot {z : ℝ} (hz : z ∈ Ioo (-1) 1) : ContDiffAt ℝ ∞ stretchRoot z :=
  have h := one_sub_pow_four_pos hz
  contDiffAt_id.mul (((contDiffAt_const.sub (contDiffAt_id.pow 4)).sqrt h.ne').inv
    (Real.sqrt_pos.2 h).ne')

/-- The inverse of `stretchRoot`. -/
def shrinkRoot (r : ℝ) : ℝ :=
  contraction (r ^ 2) * r

theorem shrinkRoot_mem (r : ℝ) : shrinkRoot r ∈ Ioo (-1) 1 := by
  obtain ⟨h1, h2⟩ := contraction_spec (r ^ 2)
  have h3 : shrinkRoot r ^ 4 < 1 := by
    rw [shrinkRoot, mul_pow]
    nlinarith [sq_pos_of_pos h1]
  have h4 : shrinkRoot r ^ 2 < 1 := by nlinarith [sq_nonneg (shrinkRoot r)]
  exact abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 h4)

theorem stretchRoot_shrinkRoot (r : ℝ) : stretchRoot (shrinkRoot r) = r := by
  obtain ⟨h1, h2⟩ := contraction_spec (r ^ 2)
  have h3 : 1 - shrinkRoot r ^ 4 = contraction (r ^ 2) ^ 2 := by
    rw [← h2, shrinkRoot]
    ring
  rw [stretchRoot, h3, Real.sqrt_sq h1.le, shrinkRoot]
  field_simp

theorem bijOn_stretchRoot : BijOn stretchRoot (Ioo (-1) 1) univ := by
  refine ⟨mapsTo_univ _ _, ?_, fun r _ => ⟨_, shrinkRoot_mem r, stretchRoot_shrinkRoot r⟩⟩
  choose! d hd hd' using fun z => exists_hasDerivAt_stretchRoot (z := z)
  refine (strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun z hz => (hd' z hz).continuousAt.continuousWithinAt) fun z hz => ?_).injOn
  rw [interior_Ioo] at hz
  rw [(hd' z hz).deriv]
  exact hd z hz

theorem contDiff_shrinkRoot : ContDiff ℝ ∞ shrinkRoot := by
  refine contDiff_iff_contDiffAt.2 fun r => ContDiffAt.mul ?_ contDiffAt_id
  have h : 0 < 1 + 4 * (r ^ 2) ^ 2 := by positivity
  exact (contDiffAt_const.div (contDiffAt_const.add ((contDiffAt_const.add
    (contDiffAt_const.mul ((contDiffAt_id.pow 2).pow 2))).sqrt h.ne'))
      (add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _)).ne').sqrt
        (div_pos two_pos (add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _))).ne'

theorem deriv_shrinkRoot_pos (r : ℝ) : 0 < deriv shrinkRoot r := by
  obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_stretchRoot (shrinkRoot_mem r)
  have h1 := hd'.comp r (contDiff_shrinkRoot.differentiable (by simp) r).hasDerivAt
  rw [show stretchRoot ∘ shrinkRoot = id from funext stretchRoot_shrinkRoot] at h1
  exact (mul_pos_iff_of_pos_left hd).1 (one_pos.trans_eq ((hasDerivAt_id r).unique h1))

/-- The open cube. -/
def openCube : Set (Fin 3 → ℝ) :=
  {v | ∀ i, v i ∈ Ioo (-1) 1}

theorem isOpen_openCube : IsOpen openCube := by
  convert isOpen_set_pi (s := fun _ : Fin 3 => Ioo (-1 : ℝ) 1) finite_univ fun _ _ => isOpen_Ioo
  ext v
  simp [openCube]

/-- The factor of the second coordinate, for the arc of parameter `s`. -/
def cubeFactor (q : ℝ × ℝ) : ℝ :=
  3 * (√(1 - q.2 ^ 2))⁻¹ ^ 3 * ((1 - q.1 * q.2) * (1 - q.2 * (q.2 + q.1) ^ 2 / 9) / (1 - q.1 ^ 2))

/-- The cube stretched to space. -/
def stretchCube (s : ℝ) : (Fin 3 → ℝ) → Fin 3 → ℝ :=
  triangular stretchLine (fun x => cubeFactor (s, x)) (fun _ => 0) stretchLine stretchRoot

theorem arc_sq_lt {s p : ℝ} (hs : s ∈ Ioo (-1) 1) (hp : p ∈ Ioo (-1) 1) :
    p * (p + s) ^ 2 / 9 < 1 := by
  have h1 : (p + s) ^ 2 < 4 := by nlinarith [hs.1, hs.2, hp.1, hp.2]
  have h2 := mul_le_of_le_one_left (sq_nonneg (p + s)) hp.2.le
  linarith

theorem cubeFactor_pos {s p : ℝ} (hs : s ∈ Ioo (-1) 1) (hp : p ∈ Ioo (-1) 1) :
    0 < cubeFactor (s, p) := by
  have h1 := inv_pos.2 (Real.sqrt_pos.2 (one_sub_sq_pos hp))
  have h2 : 0 < 1 - s * p := by nlinarith [hs.1, hs.2, hp.1, hp.2]
  have h3 := sub_pos.2 (arc_sq_lt hs hp)
  have h4 := one_sub_sq_pos hs
  unfold cubeFactor
  positivity

theorem contDiffAt_cubeFactor {s p : ℝ} (hs : s ∈ Ioo (-1) 1) (hp : p ∈ Ioo (-1) 1) :
    ContDiffAt ℝ ∞ cubeFactor (s, p) := by
  have h1 := one_sub_sq_pos hp
  refine (contDiffAt_const.mul ((((contDiffAt_const.sub (contDiffAt_snd.pow 2)).sqrt h1.ne').inv
    (Real.sqrt_pos.2 h1).ne').pow 3)).mul (ContDiffAt.div (ContDiff.contDiffAt ?_)
      (contDiffAt_const.sub (contDiffAt_fst.pow 2)) (one_sub_sq_pos hs).ne')
  fun_prop

/-- **The cube is stretched to space** by diffeomorphisms which preserve the direction of the third
axis. -/
theorem isAxialFamily_stretchCube {T : Set ℝ} (hT : IsOpen T) {s : ℝ → ℝ} (hs : ContDiff ℝ ∞ s)
    (hsT : ∀ t ∈ T, s t ∈ Ioo (-1) 1) :
    IsAxialFamily T (fun _ => openCube) (fun _ => univ) fun t => stretchCube (s t) := by
  have hst : ∀ t x : ℝ, ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => (s q.1, q.2)) (t, x) := fun t x =>
    (hs.contDiffAt.comp (t, x) contDiffAt_fst).prodMk contDiffAt_snd
  refine isAxialFamily_triangular (a := fun q => stretchLine q.2)
    (n := fun q => cubeFactor (s q.1, q.2)) (m := fun _ => 0) (c := fun q => stretchRoot q.2)
    (hT.prod isOpen_openCube)
    (fun t ht v hv => ⟨(contDiffAt_stretchLine (hv 0)).comp (t, v 0) contDiffAt_snd,
      ContDiffAt.comp (g := cubeFactor) (t, v 0) (contDiffAt_cubeFactor (hsT t ht) (hv 0))
        (hst t (v 0)), contDiffAt_const,
      contDiffAt_stretchLine (hv 1), (contDiffAt_stretchRoot (hv 2)).comp (t, v 2) contDiffAt_snd⟩)
    (fun t ht => ⟨mapsTo_univ _ _, fun v hv w hw hvw => ?_, fun w _ => ?_⟩) fun t ht v hv => ?_
  · have h0 : v 0 = w 0 := bijOn_stretchLine.injOn (hv 0) (hw 0) (congrFun hvw 0)
    have h1 : cubeFactor (s t, v 0) * stretchLine (v 1) + 0 =
      cubeFactor (s t, w 0) * stretchLine (w 1) + 0 := congrFun hvw 1
    rw [h0, add_zero, add_zero] at h1
    have h2 : v 1 = w 1 := bijOn_stretchLine.injOn (hv 1) (hw 1)
      (mul_left_cancel₀ (cubeFactor_pos (hsT t ht) (hw 0)).ne' h1)
    have h3 : v 2 = w 2 := bijOn_stretchRoot.injOn (hv 2) (hw 2) (congrFun hvw 2)
    funext i
    fin_cases i
    exacts [h0, h2, h3]
  · obtain ⟨x, hx, hxw⟩ := bijOn_stretchLine.surjOn (mem_univ (w 0))
    obtain ⟨y, hy, hyw⟩ := bijOn_stretchLine.surjOn (mem_univ (w 1 / cubeFactor (s t, x)))
    obtain ⟨z, hz, hzw⟩ := bijOn_stretchRoot.surjOn (mem_univ (w 2))
    refine ⟨![x, y, z], fun i => by fin_cases i; exacts [hx, hy, hz], funext fun i => ?_⟩
    fin_cases i
    · exact hxw
    · show cubeFactor (s t, x) * stretchLine y + 0 = w 1
      rw [hyw, add_zero, mul_div_cancel₀ _ (cubeFactor_pos (hsT t ht) hx).ne']
    · exact hzw
  · obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_stretchRoot (hv 2)
    have h0 := one_sub_sq_pos (hv 0)
    have h1 := one_sub_sq_pos (hv 1)
    have h2 := cubeFactor_pos (hsT t ht) (hv 0)
    rw [hd'.deriv, (hasDerivAt_stretchLine (hv 0)).deriv, (hasDerivAt_stretchLine (hv 1)).deriv]
    positivity

/-- **The arcs are carried to arcs.** -/
theorem stretchCube_arc {e s y : ℝ} (he : e = 1 ∨ e = -1) (hs : s ∈ Ioo (-1) 1)
    (hy : y ∈ Ioo (-1) 1) : stretchCube s ![y ^ 2, y * (y ^ 2 + s) / 3, e * y] =
      tangencyArc e (stretchLine s) (stretchRoot y) := by
  have h0 := one_sub_pow_four_pos hy
  have h1 := one_sub_sq_pos hs
  have h2 : y ^ 2 ∈ Ioo (-1) 1 := ⟨by nlinarith, by nlinarith [one_sub_sq_pos hy]⟩
  have h3 : 0 < 1 - (y * (y ^ 2 + s) / 3) ^ 2 := by
    have h3 := arc_sq_lt hs h2
    rw [show (y * (y ^ 2 + s) / 3) ^ 2 = y ^ 2 * (y ^ 2 + s) ^ 2 / 9 by ring]
    linarith
  have hw : (√(1 - y ^ 4))⁻¹ ^ 2 * (1 - y ^ 4) = 1 := by
    rw [inv_pow, Real.sq_sqrt h0.le, inv_mul_cancel₀ h0.ne']
  have hw' : √(1 - (y ^ 2) ^ 2) = √(1 - y ^ 4) := by rw [← pow_mul]
  funext i
  fin_cases i
  · show y ^ 2 / (1 - (y ^ 2) ^ 2) = (y * (√(1 - y ^ 4))⁻¹) ^ 2
    rw [← pow_mul, div_eq_iff h0.ne', mul_pow, mul_assoc, hw, mul_one]
  · show cubeFactor (s, y ^ 2) * (y * (y ^ 2 + s) / 3 / (1 - (y * (y ^ 2 + s) / 3) ^ 2)) + 0 =
      (y * (√(1 - y ^ 4))⁻¹) ^ 3 + s / (1 - s ^ 2) * (y * (√(1 - y ^ 4))⁻¹)
    simp only [cubeFactor, hw']
    generalize (√(1 - y ^ 4))⁻¹ = w at hw
    rw [show y ^ 2 * (y ^ 2 + s) ^ 2 / 9 = (y * (y ^ 2 + s) / 3) ^ 2 by ring]
    generalize 1 - (y * (y ^ 2 + s) / 3) ^ 2 = D at h3
    field_simp
    linear_combination s * y * w * hw
  · show stretchRoot (e * y) = e * stretchRoot y
    rcases he with rfl | rfl
    · rw [one_mul, one_mul]
    · simp [stretchRoot, show (-y) ^ 4 = y ^ 4 by ring]

end SkeinsOnBranes
