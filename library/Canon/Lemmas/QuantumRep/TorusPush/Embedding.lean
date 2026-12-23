/-
The thickened torus with two holes in space, and a thin unknot that runs through the holes.
-/
import Canon.Lemmas.QuantumRep.TorusPush.Chart
import Canon.Lemmas.Skein.FlatUnknot
import Canon.Lemmas.Skein.ThickTorusEmbedding
import Canon.QuantumRep.OperatorSpace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A thin unknot through two holes of the thickened torus

The thickened torus is put into `ℝ³` as a thin shell around a small circle that crosses the
circle of radius `3 / 2` of the plane of the first two coordinates once, at a right angle.  The
band `thinBand` is a thin vertical annulus on that big circle.  It meets the shell only over the
points of `window`, two small squares of the torus.  The square around `(-i, 1)` is removed from
the torus to give the open surface `holedTorus`, a torus with one hole, and the square around
`topPoint` is avoided by opening a hole at that point with `openPoint`.

* `puncturedShell`: the resulting map of the thickened holed torus punctured at a point `x₀` over
  `topPoint`, with `contMDiff_puncturedShell`, `injective_puncturedShell`,
  `preserves_puncturedShell` and `disjoint_range_puncturedShell_thinBand`.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace QuantumRep.TorusPush

/-- The two small squares of the torus over which the thin band can cross the shell. -/
def window : Set (Circle × Circle) :=
  {p | |(p.1 : ℂ).re| ≤ 1 / 10 ∧ |(p.2 : ℂ).im| ≤ 1 / 10 ∧ 0 ≤ (p.2 : ℂ).re}

/-- The torus without the square of `window` around `(-i, 1)`, an open surface. -/
def holedTorus : TopologicalSpace.Opens (Circle × Circle) :=
  ⟨(window ∩ {p | (p.1 : ℂ).im ≤ 0})ᶜ, by
    have hr : ∀ f : Circle × Circle → Circle, Continuous f →
        Continuous (fun p => (f p : ℂ).re) ∧ Continuous fun p => (f p : ℂ).im := fun f hf =>
      ⟨Complex.continuous_re.comp (continuous_subtype_val.comp hf),
        Complex.continuous_im.comp (continuous_subtype_val.comp hf)⟩
    refine (IsClosed.inter ?_ (isClosed_le (hr _ continuous_fst).2 continuous_const)).isOpen_compl
    exact (isClosed_le (hr _ continuous_fst).1.abs continuous_const).inter
      ((isClosed_le (hr _ continuous_snd).2.abs continuous_const).inter
        (isClosed_le continuous_const (hr _ continuous_snd).1))⟩

/-- The height used in the thickened torus, between `-1` and `1`. -/
def level (t : ℝ) : ℝ :=
  Real.arctan t / 2

/-- The similarity of ratio `1 / 100` that puts the core of the torus across the big circle. -/
def place (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[3 / 2 + (v 2 - 4) / 100, v 0 / 100, v 1 / 100]

/-- The thickened torus as a shell in `ℝ³`. -/
def shell (q : (Circle × Circle) × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  place (Skein.TorusChart.thickTorusEmbedding (q.1, level q.2))

/-- The flattening of the flat unknot onto its upper edge. -/
def thin (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[v 0, v 1, (v 2 - 1) / 5000]

/-- The thin band over the circle of radius `3 / 2`, of heights between `-1 / 2500` and `0`. -/
def thinBand : Fin 1 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
  fun i p => thin (Skein.flatUnknotBand i p)

/-- The thickened holed torus punctured at `x₀`, in space, with a hole opened at `topPoint`. -/
def puncturedShell {x₀ : holedTorus} (q : punctured ({x₀} : Set holedTorus) × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  shell (openPoint ((q.1 : holedTorus) : Circle × Circle), q.2)

/-- The tube radius of the shell lies between `1` and `3`. -/
theorem radius_level_mem (t : ℝ) : Skein.TorusChart.radius (level t) ∈ Ioo (1 : ℝ) 3 := by
  have h1 : level t < 1 := by
    unfold level
    linarith [Real.arctan_lt_pi_div_two t, Real.pi_lt_four]
  have h2 : -1 < level t := by
    unfold level
    linarith [Real.neg_pi_div_two_lt_arctan t, Real.pi_lt_four]
  have h3 := Real.arctan_strictMono h1
  have h4 := Real.arctan_strictMono h2
  rw [Real.arctan_one] at h3
  rw [Real.arctan_neg, Real.arctan_one] at h4
  constructor <;> unfold Skein.TorusChart.radius <;> linarith [Real.pi_lt_four]

/-- A point of the circle has the squares of its two coordinates summing to `1`. -/
theorem re_sq_add_im_sq (a : Circle) : (a : ℂ).re ^ 2 + (a : ℂ).im ^ 2 = 1 := by
  have h := Circle.normSq_coe a
  rw [Complex.normSq_apply] at h
  linarith

/-- **The window.**  A point of the shell of tube radius between `1` and `3` that is near the
plane of the circle and nearly at the distance of the core lies over `window`. -/
theorem mem_window {p : Circle × Circle} {r : ℝ} (hr : r ∈ Ioo (1 : ℝ) 3)
    (hY : |(4 + r * (p.1 : ℂ).re) * (p.2 : ℂ).im| ≤ 1 / 25)
    (hZ : |(4 + r * (p.1 : ℂ).re) * (p.2 : ℂ).re - 4| ≤ 9 / 250) : p ∈ window := by
  set c := (p.1 : ℂ).re
  set u := (p.2 : ℂ).re
  set v := (p.2 : ℂ).im
  have hc : |c| ≤ 1 := (Complex.abs_re_le_norm _).trans (Circle.norm_coe p.1).le
  rw [abs_le] at hc
  have hR : 1 ≤ 4 + r * c := by nlinarith [hr.1, hr.2]
  have hv : |v| ≤ 1 / 25 := by
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 4 + r * c by linarith)] at hY
    nlinarith [abs_nonneg v]
  rw [abs_le] at hv hZ
  have huv : u ^ 2 + v ^ 2 = 1 := re_sq_add_im_sq p.2
  have hu : 0 ≤ u := by
    by_contra h
    nlinarith
  have hu1 : u ≤ 1 := by nlinarith
  have hu2 : 1 - 1 / 625 ≤ u := by nlinarith
  have hc' : |c| ≤ 1 / 10 := by
    rw [abs_le]
    constructor <;> by_contra h <;> rw [not_le] at h
    · nlinarith [mul_le_mul hr.1.le hu2 (by norm_num) (by linarith [hr.1] : (0 : ℝ) ≤ r)]
    · nlinarith [mul_le_mul hr.1.le hu2 (by norm_num) (by linarith [hr.1] : (0 : ℝ) ≤ r)]
  exact ⟨hc', abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩, hu⟩

/-- The coordinates of a point of the shell. -/
theorem shell_apply (p : Circle × Circle) (t : ℝ) :
    shell (p, t) = !₂[3 / 2 + ((4 + Skein.TorusChart.radius (level t) * (p.1 : ℂ).re) *
        (p.2 : ℂ).re - 4) / 100,
      Skein.TorusChart.radius (level t) * (p.1 : ℂ).im / 100,
      (4 + Skein.TorusChart.radius (level t) * (p.1 : ℂ).re) * (p.2 : ℂ).im / 100] :=
  rfl

/-- A point of the shell near the circle of radius `3 / 2` lies over `window`. -/
theorem mem_window_of_shell {p : Circle × Circle} {t : ℝ}
    (hz : |shell (p, t) 2| ≤ 1 / 2500)
    (hxy : shell (p, t) 0 ^ 2 + shell (p, t) 1 ^ 2 = 9 / 4) : p ∈ window := by
  have hr := radius_level_mem t
  refine mem_window hr ?_ ?_
  · rw [shell_apply] at hz
    simp only [Fin.isValue, Matrix.cons_val] at hz
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 100 by norm_num),
      div_le_iff₀ (by norm_num : (0 : ℝ) < 100)] at hz
    linarith
  · rw [shell_apply] at hxy
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at hxy
    set r := Skein.TorusChart.radius (level t)
    set m := (4 + r * (p.1 : ℂ).re) * (p.2 : ℂ).re - 4 with hm
    have hc : |(p.1 : ℂ).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (Circle.norm_coe p.1).le
    have hu : |(p.2 : ℂ).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (Circle.norm_coe p.2).le
    have hs := re_sq_add_im_sq p.1
    rw [abs_le] at hc hu
    have hR : 1 ≤ 4 + r * (p.1 : ℂ).re ∧ 4 + r * (p.1 : ℂ).re ≤ 7 := by
      constructor <;> nlinarith [hr.1, hr.2]
    have hm1 : -11 ≤ m ∧ m ≤ 3 := by
      constructor <;> nlinarith [hm, mul_le_mul_of_nonneg_left hu.1 (le_trans zero_le_one hR.1),
        mul_le_mul_of_nonneg_left hu.2 (le_trans zero_le_one hR.1)]
    have he : m * (3 + m / 100) = -((r * (p.1 : ℂ).im) ^ 2 / 100) := by
      linear_combination 100 * hxy
    have hX : (r * (p.1 : ℂ).im) ^ 2 ≤ 9 := by
      rw [mul_pow]
      have h1 : r ^ 2 ≤ 9 := by nlinarith [hr.1, hr.2]
      nlinarith [sq_nonneg (p.1 : ℂ).re, sq_nonneg (p.1 : ℂ).im]
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (r * (p.1 : ℂ).im)]

/-- The thin band lies close below the circle of radius `3 / 2`. -/
theorem mem_bandSet_thinBand {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ Skein.bandSet thinBand) :
    x 0 ^ 2 + x 1 ^ 2 = 9 / 4 ∧ |x 2| ≤ 1 / 2500 := by
  have hx : x ∈ Skein.bandSet fun i p => thin (Skein.flatUnknotBand i p) := hx
  rw [Skein.bandSet_comp thin Skein.flatUnknotBand] at hx
  obtain ⟨v, hv, rfl⟩ := hx
  rw [Skein.bandSet_flatUnknotBand] at hv
  refine ⟨by simpa [thin] using hv.1, ?_⟩
  have h2 := abs_le.1 hv.2
  simp only [thin, Fin.isValue, PiLp.toLp_apply, Matrix.cons_val]
  rw [abs_le]
  constructor <;> linarith

/-- A point of the shell off the window misses the thin band. -/
theorem shell_notMem_thinBand {p : Circle × Circle} (hp : p ∉ window) (t : ℝ) :
    shell (p, t) ∉ Skein.bandSet thinBand := fun h =>
  hp (mem_window_of_shell (mem_bandSet_thinBand h).2 (mem_bandSet_thinBand h).1)

/-- A small angle is bounded by its sine. -/
theorem abs_le_of_abs_sin_le {x : ℝ} (h1 : |x| ≤ Real.pi / 2) (h2 : |Real.sin x| ≤ 1 / 10) :
    |x| ≤ 11 / 100 := by
  by_contra h
  rw [not_le] at h
  have h3 : Real.sin (11 / 100) ≤ Real.sin |x| :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h1 h.le
  have h4 := Real.sin_gt_sub_cube (show (0 : ℝ) < 11 / 100 by norm_num)
  have h5 : Real.sin |x| ≤ |Real.sin x| := by
    rcases abs_choice x with e | e <;> rw [e]
    · exact le_abs_self _
    · rw [Real.sin_neg]
      exact neg_le_abs _
  linarith

/-- The coordinates of a value of `cover`. -/
theorem re_im_cover (z : ℂ) :
    ((cover z).1 : ℂ).re = -Real.sin z.re ∧ ((cover z).1 : ℂ).im = Real.cos z.re ∧
      ((cover z).2 : ℂ).re = Real.cos z.im ∧ ((cover z).2 : ℂ).im = Real.sin z.im := by
  have e1 : (cover z).1 = Circle.exp (Real.pi / 2 + z.re) := by
    simp [cover, topPoint, Circle.exp_add]
  have e2 : (cover z).2 = Circle.exp z.im := by simp [cover, topPoint]
  rw [e1, e2, Circle.coe_exp, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    add_comm, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- A short vector is sent into the upper half `Im a > 0` of the torus. -/
theorem im_cover_pos {z : ℂ} (h : ‖z‖ ≤ 4 / 5) : 0 < ((cover z).1 : ℂ).im := by
  have h1 := abs_le.1 ((Complex.abs_re_le_norm z).trans h)
  rw [(re_im_cover z).2.1]
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩

/-- The images of the vectors of norm between `1 / 5` and `4 / 5` lie off the window. -/
theorem cover_notMem_window {z : ℂ} (h1 : 1 / 5 ≤ ‖z‖) (h2 : ‖z‖ ≤ 4 / 5) :
    cover z ∉ window := by
  rintro ⟨ha, hb, -⟩
  obtain ⟨ea, -, -, eb⟩ := re_im_cover z
  rw [ea, abs_neg] at ha
  rw [eb] at hb
  have hx := abs_le_of_abs_sin_le
    (((Complex.abs_re_le_norm z).trans h2).trans (by linarith [Real.pi_gt_three])) ha
  have hy := abs_le_of_abs_sin_le
    (((Complex.abs_im_le_norm z).trans h2).trans (by linarith [Real.pi_gt_three])) hb
  have h := Complex.normSq_eq_norm_sq z
  rw [Complex.normSq_apply] at h
  rw [abs_le] at hx hy
  nlinarith

/-- The hole at `topPoint` and the hole of `holedTorus` keep the image off the window. -/
theorem openPoint_notMem_window {p : Circle × Circle} (hp : p ∈ holedTorus)
    (hp0 : p ≠ topPoint) : openPoint p ∉ window := by
  have h0 : 0 < ‖angles p‖ := norm_pos_iff.2 (mt angles_eq_zero_iff.1 hp0)
  by_cases h : ‖angles p‖ ≤ 4 / 5
  · have hle := strictMono_holeRadius.monotone h
    rw [holeRadius_of_ge le_rfl] at hle
    refine cover_notMem_window ?_ ?_ <;> rw [norm_openHole (norm_pos_iff.1 h0)]
    · exact (one_fifth_lt_holeRadius h0).le
    · exact hle
  rw [not_le] at h
  rw [openPoint, openHole_of_ge h.le, cover_angles]
  intro hw
  have hpos : 0 < (p.1 : ℂ).im := not_le.1 fun h' => hp ⟨hw, h'⟩
  obtain ⟨ea, eb, ec, ed⟩ := re_im_cover (angles p)
  rw [cover_angles] at ea eb ec ed
  obtain ⟨ha, hb, hc⟩ := hw
  rw [ea, abs_neg] at ha
  rw [ed] at hb
  rw [eb] at hpos
  rw [ec] at hc
  have key : ∀ x : ℝ, x ∈ Ioc (-Real.pi) Real.pi → 0 ≤ Real.cos x → |x| ≤ Real.pi / 2 := by
    intro x hx hcos
    by_contra hne
    rw [not_le] at hne
    have := Real.cos_neg_of_pi_div_two_lt_of_lt hne
      (by linarith [abs_le.2 ⟨hx.1.le, hx.2⟩, Real.pi_pos])
    rw [Real.cos_abs] at this
    linarith
  have hx := abs_le_of_abs_sin_le
    (key (angles p).re ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩ hpos.le) ha
  have hy := abs_le_of_abs_sin_le
    (key (angles p).im ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩ hc) hb
  linarith [Complex.norm_le_abs_re_add_abs_im (angles p)]

/-- The height function is smooth. -/
theorem contDiff_level : ContDiff ℝ ∞ level :=
  Real.contDiff_arctan.div_const _

/-- The similarity is smooth. -/
theorem contDiff_place : ContDiff ℝ ∞ place := by
  have h : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) =>
      ![3 / 2 + (v 2 - 4) / 100, v 0 / 100, v 1 / 100] := by
    refine contDiff_pi.2 fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp h

/-- The flattening is smooth. -/
theorem contDiff_thin : ContDiff ℝ ∞ thin := by
  have h : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => ![v 0, v 1, (v 2 - 1) / 5000] := by
    refine contDiff_pi.2 fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp h

/-- The similarity is injective. -/
theorem injective_place : Injective place := by
  intro v w h
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
  have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
  simp [place] at h0 h1 h2
  ext i
  fin_cases i <;> simp <;> linarith

/-- The flattening is injective. -/
theorem injective_thin : Injective thin := by
  intro v w h
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
  have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
  simp [thin] at h0 h1 h2
  ext i
  fin_cases i <;> simp <;> linarith

/-- A map of `ℝ³` with constant derivative given by a matrix of positive determinant preserves
orientation. -/
theorem preserves_of_eq_add_matrix {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {c : EuclideanSpace ℝ (Fin 3)} {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : 0 < M.det)
    (hf : ∀ v, f v = c + M.toEuclideanLin v) :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) f := by
  intro p
  have hd : HasFDerivAt f (LinearMap.toContinuousLinearMap M.toEuclideanLin) p := by
    have h := ((LinearMap.toContinuousLinearMap M.toEuclideanLin).hasFDerivAt (x := p)).const_add c
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall hf)
  refine Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl
    (mfderiv_eq_fderiv.trans hd.fderiv) ?_
  show 0 < LinearMap.det M.toEuclideanLin
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_eq_toLin, LinearMap.det_toLin]
  exact hM

/-- The similarity preserves orientation. -/
theorem preserves_place :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) place := by
  refine preserves_of_eq_add_matrix (c := !₂[3 / 2 - 4 / 100, 0, 0])
    (M := !![0, 0, 1 / 100; 1 / 100, 0, 0; 0, 1 / 100, 0])
    (by simp [Matrix.det_fin_three, Matrix.cons_val]) fun v => ?_
  ext i
  fin_cases i <;>
    simp [place, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three] <;>
    ring

/-- The flattening preserves orientation. -/
theorem preserves_thin :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) thin := by
  refine preserves_of_eq_add_matrix (c := !₂[0, 0, -1 / 5000])
    (M := !![1, 0, 0; 0, 1, 0; 0, 0, 1 / 5000])
    (by simp [Matrix.det_fin_three, Matrix.cons_val]) fun v => ?_
  ext i
  fin_cases i <;>
    (simp [thin, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]; try ring)

/-- The thin band is a family of one band. -/
theorem isBandFamily_thinBand : Skein.IsBandFamily (𝓡 3) thinBand :=
  Skein.isBandFamily_flatUnknotBand.comp_of_preserves contDiff_thin.contMDiff injective_thin
    preserves_thin

/-- The shell is smooth. -/
theorem contMDiff_shell : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ shell :=
  contDiff_place.contMDiff.comp (Skein.TorusChart.contMDiff_thickTorusEmbedding.comp
    (contMDiff_fst.prodMk (contDiff_level.contMDiff.comp contMDiff_snd)))

/-- The height function is injective. -/
theorem injective_level : Injective level := fun _ _ h =>
  Real.arctan_injective ((div_left_inj' (two_ne_zero' ℝ)).1 h)

/-- The shell is injective. -/
theorem injective_shell : Injective shell := by
  rintro ⟨p, t⟩ ⟨p', t'⟩ h
  have h' := Skein.TorusChart.injective_thickTorusEmbedding (injective_place h)
  rw [Prod.mk.injEq] at h'
  exact Prod.ext h'.1 (injective_level h'.2)

/-- The shell preserves orientation. -/
theorem preserves_shell :
    (Surface.torusOrientation.prod Manifold3.realLine).Preserves
      (Manifold.Orientation.euclidean 3) shell := by
  have hl : Manifold3.realLine.Preserves Manifold3.realLine level := by
    intro t
    refine Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl
      (mfderiv_eq_fderiv) ?_
    have hd : HasDerivAt level (1 / (1 + t ^ 2) / 2) t := (Real.hasDerivAt_arctan t).div_const 2
    rw [hd.hasFDerivAt.fderiv]
    simp
    positivity
  have hp := Manifold.Orientation.Preserves.prodMap
    (Manifold.Orientation.Preserves.id Surface.torusOrientation) hl mdifferentiable_id
    (contDiff_level.contMDiff.mdifferentiable (by simp))
  intro q
  exact ((preserves_place _).comp
    ((Skein.TorusChart.preserves_thickTorusEmbedding _).comp (hp q)
      (Skein.TorusChart.contMDiff_thickTorusEmbedding.mdifferentiableAt (by simp))
      ((contMDiff_id.prodMap contDiff_level.contMDiff).mdifferentiableAt (by simp)))
    (contDiff_place.contMDiff.mdifferentiableAt (by simp))
    ((Skein.TorusChart.contMDiff_thickTorusEmbedding.comp
      (contMDiff_id.prodMap contDiff_level.contMDiff)).mdifferentiableAt (by simp)))

section Punctured

variable {x₀ : holedTorus}

/-- A point of the punctured holed torus is not `topPoint`, when `x₀` lies over it. -/
theorem coe_ne_topPoint (hx₀ : (x₀ : Circle × Circle) = topPoint)
    (q : punctured ({x₀} : Set holedTorus)) : ((q : holedTorus) : Circle × Circle) ≠ topPoint := by
  have h := q.2
  rw [mem_punctured, closure_singleton] at h
  exact fun h' => h (Subtype.ext (h'.trans hx₀.symm))

/-- The punctured shell is smooth. -/
theorem contMDiff_puncturedShell (hx₀ : (x₀ : Circle × Circle) = topPoint) :
    ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (puncturedShell (x₀ := x₀)) := fun q =>
  (contMDiff_shell _).comp q
    (((contMDiffAt_openPoint (coe_ne_topPoint hx₀ q.1)).comp q
      ((contMDiff_subtype_val.comp contMDiff_subtype_val).comp contMDiff_fst q)).prodMk
        (contMDiff_snd q))

/-- The punctured shell is injective. -/
theorem injective_puncturedShell (hx₀ : (x₀ : Circle × Circle) = topPoint) :
    Injective (puncturedShell (x₀ := x₀)) := by
  rintro ⟨p, t⟩ ⟨p', t'⟩ h
  have h' := injective_shell h
  rw [Prod.mk.injEq] at h'
  exact Prod.ext (Subtype.ext (Subtype.ext (injOn_openPoint (coe_ne_topPoint hx₀ p)
    (coe_ne_topPoint hx₀ p') h'.1))) h'.2

/-- The punctured shell preserves orientation. -/
theorem preserves_puncturedShell (hx₀ : (x₀ : Circle × Circle) = topPoint) :
    (Skein.thickenedOrientation
      ((Surface.torusOrientation.restrictOpens holedTorus).restrictOpens
        (punctured ({x₀} : Set holedTorus)))).Preserves
      (Manifold.Orientation.euclidean 3) (puncturedShell (x₀ := x₀)) := by
  set f : punctured ({x₀} : Set holedTorus) → Circle × Circle :=
    fun q => openPoint ((q : holedTorus) : Circle × Circle) with hf
  have hfd : MDifferentiable ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) f := fun q =>
    ((contMDiffAt_openPoint (coe_ne_topPoint hx₀ q)).comp q
      ((contMDiff_subtype_val.comp contMDiff_subtype_val) q)).mdifferentiableAt (by simp)
  have hfo : ((Surface.torusOrientation.restrictOpens holedTorus).restrictOpens
      (punctured ({x₀} : Set holedTorus))).Preserves Surface.torusOrientation f := by
    intro q
    set w : punctured ({x₀} : Set holedTorus) → Circle × Circle :=
      fun q => ((q : holedTorus) : Circle × Circle) with hw
    have hwd : MDifferentiableAt ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) w q :=
      ((contMDiff_subtype_val (n := 1)).comp contMDiff_subtype_val).mdifferentiableAt one_ne_zero
    have hwo : ((Surface.torusOrientation.restrictOpens holedTorus).restrictOpens
        (punctured ({x₀} : Set holedTorus))).PreservesAt Surface.torusOrientation w q :=
      Manifold.Orientation.PreservesAt.comp
        (Surface.torusOrientation.restrictOpens_preserves holedTorus (q : holedTorus))
        ((Surface.torusOrientation.restrictOpens holedTorus).restrictOpens_preserves
          (punctured ({x₀} : Set holedTorus)) q)
        ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
        ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    exact Manifold.Orientation.PreservesAt.comp (g := openPoint) (f := w)
      (preservesAt_openPoint (coe_ne_topPoint hx₀ q)) hwo
      ((contMDiffAt_openPoint (coe_ne_topPoint hx₀ q)).mdifferentiableAt (by simp)) hwd
  have hp := Manifold.Orientation.Preserves.prodMap hfo
    (Manifold.Orientation.Preserves.id Manifold3.realLine) hfd mdifferentiable_id
  exact fun q => (preserves_shell _).comp (hp q)
    (contMDiff_shell.mdifferentiableAt (by simp)) ((hfd.prodMap mdifferentiable_id) q)

/-- The punctured shell misses the thin band. -/
theorem disjoint_range_puncturedShell_thinBand (hx₀ : (x₀ : Circle × Circle) = topPoint) :
    Disjoint (range (puncturedShell (x₀ := x₀))) (Skein.bandSet thinBand) := by
  rw [Set.disjoint_left]
  rintro x ⟨⟨q, t⟩, rfl⟩
  exact shell_notMem_thinBand (openPoint_notMem_window (q : holedTorus).2 (coe_ne_topPoint hx₀ q)) t

end Punctured

end QuantumRep.TorusPush
