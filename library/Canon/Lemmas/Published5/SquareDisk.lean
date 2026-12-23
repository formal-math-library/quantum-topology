/-
A map of the disk with four marked points onto a square, in the plane and on the torus.
-/
import Canon.Lemmas.FloerAnalysis.Triangle.PlaneSym
import Canon.Lemmas.HeegaardFloer.Degree
import Canon.Lemmas.HeegaardFloer.PlaneModel

/-!
# A square in the plane and on the torus

For a point `f` of the unit circle between `-1` and `i` the map `squareMap f` sends the closed unit
disk onto the unit square, the points `-i`, `-1`, `f`, `i` to the corners `0`, `i`, `1 + i`, `1` and
the arcs between them to the edges.

## Main results

* `Published5.squareDisk`: the map, with `Published5.squareMap_corners` and
  `Published5.squareMap_mem`.
* `Published5.hasMultiplicity_square_one`, `Published5.hasMultiplicity_square_zero`: its
  multiplicities.
* `Published5.hasMultiplicity_onTorus`: they are those of its image on the torus of two angles.
-/

noncomputable section

open Complex Metric Set Filter
open HeegaardFloer HeegaardFloer.PlaneModel HeegaardFloer.ModelDisk HeegaardFloer.AngleTorus
open scoped Real Topology Manifold

namespace Published5

/-- The image of a point of the disk in the square. -/
def squareMap (f z : ℂ) : ℂ :=
  ⟨max 0 (min 1 (z.im / f.im)), max 0 (min 1 (z.re / f.re))⟩

/-- The map of the disk onto the square. -/
def squareDisk (f : ℂ) : C(closedBall (0 : ℂ) 1, ℂ) :=
  ⟨fun z => squareMap f z, by
    refine (Complex.equivRealProdCLM.symm.continuous.comp
      (f := fun z : closedBall (0 : ℂ) 1 => (max 0 (min 1 ((z : ℂ).im / f.im)),
        max 0 (min 1 ((z : ℂ).re / f.re)))) (by fun_prop)).congr fun z => ?_
    apply Complex.ext <;> simp [squareMap]⟩

/-- The value of the map. -/
theorem squareDisk_apply (f : ℂ) (z : closedBall (0 : ℂ) 1) : squareDisk f z = squareMap f z := rfl

/-- The image lies in the square. -/
theorem squareMap_mem_Icc (f z : ℂ) :
    (squareMap f z).re ∈ Icc (0 : ℝ) 1 ∧ (squareMap f z).im ∈ Icc (0 : ℝ) 1 :=
  ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, le_max_left _ _,
    max_le zero_le_one (min_le_left _ _)⟩

variable {f z w : ℂ}

/-- The corners of the square. -/
theorem squareMap_corners (hf : ‖f‖ = 1) (hre : f.re < 0) (him : 0 < f.im) :
    squareMap f (-I) = 0 ∧ squareMap f (-1) = I ∧ squareMap f f = 1 + I ∧ squareMap f I = 1 := by
  have h1 := (abs_le.1 ((Complex.abs_re_le_norm f).trans hf.le)).1
  have h2 := (abs_le.1 ((Complex.abs_im_le_norm f).trans hf.le)).2
  have h3 : 1 ≤ -1 / f.re := by rw [le_div_iff_of_neg hre]; linarith
  have h4 : 1 ≤ 1 / f.im := (one_le_div him).2 h2
  have h5 : -1 / f.im ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) him.le
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Complex.ext <;> simp only [squareMap]
  · simp [h5]
  · simp
  · simp
  · simp [h3]
  · rw [div_self him.ne']; simp
  · rw [div_self hre.ne]; simp
  · rw [I_im, min_eq_left h4, max_eq_right zero_le_one, one_re]
  · simp

/-- The four arcs go to the four edges. -/
theorem squareMap_mem (hf : ‖f‖ = 1) (hre : f.re < 0) (him : 0 < f.im) (hz : ‖z‖ = 1) :
    (0 ≤ z.re → (squareMap f z).im = 0) ∧ (z.im ≤ 0 → (squareMap f z).re = 0) ∧
      (z.re ≤ 0 → 0 ≤ z.im → z.im ≤ f.im → (squareMap f z).im = 1) ∧
      (f.im ≤ z.im → (squareMap f z).re = 1) := by
  have hsq : ∀ {w : ℂ}, ‖w‖ = 1 → w.re ^ 2 + w.im ^ 2 = 1 := fun {w} hw => by
    have := Complex.sq_norm w
    rw [hw, Complex.normSq_apply] at this
    nlinarith
  refine ⟨fun h => ?_, fun h => ?_, fun h h' h'' => ?_, fun h => ?_⟩ <;> simp only [squareMap]
  · rw [max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonneg_of_nonpos h hre.le))]
  · rw [max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg h him.le))]
  · have h1 : z.re ≤ f.re := by
      have := hsq hf
      have := hsq hz
      nlinarith
    rw [min_eq_left ((le_div_iff_of_neg hre).2 (by linarith)), max_eq_right zero_le_one]
  · rw [min_eq_left ((one_le_div him).2 h), max_eq_right zero_le_one]

/-- A point inside the square has exactly one preimage. -/
theorem squareMap_eq_iff (hre : f.re < 0) (him : 0 < f.im) (hr : w.re ∈ Ioo (0 : ℝ) 1)
    (hi : w.im ∈ Ioo (0 : ℝ) 1) : squareMap f z = w ↔ z = ⟨w.im * f.re, w.re * f.im⟩ := by
  have key : ∀ {s t : ℝ}, t ∈ Ioo (0 : ℝ) 1 → (max 0 (min 1 s) = t ↔ s = t) := by
    intro s t ht
    constructor
    · intro h
      rcases le_total s 0 with h0 | h0
      · rw [min_eq_right (h0.trans zero_le_one), max_eq_left h0] at h
        exact absurd h ht.1.ne
      · rcases le_total 1 s with h1 | h1
        · rw [min_eq_left h1, max_eq_right zero_le_one] at h
          exact absurd h ht.2.ne'
        · rwa [min_eq_right h1, max_eq_right h0] at h
    · rintro rfl
      rw [min_eq_right ht.2.le, max_eq_right ht.1.le]
  rw [Complex.ext_iff, Complex.ext_iff]
  simp only [squareMap]
  rw [key hr, key hi, div_eq_iff him.ne', div_eq_iff hre.ne, and_comm]

/-- The multiplicity of the square at its interior points is `1`, and no other number. -/
theorem hasMultiplicity_square_one (hf : ‖f‖ = 1) (hre : f.re < 0) (him : 0 < f.im)
    (hr : w.re ∈ Ioo (0 : ℝ) 1) (hi : w.im ∈ Ioo (0 : ℝ) 1) {n : ℤ} :
    HasMultiplicity (fun p : Fin 1 → ℂ => p) w (planeDisk (squareDisk f)) n ↔ n = 1 := by
  set z₀ : ℂ := ⟨w.im * f.re, w.re * f.im⟩ with hz₀
  have hn : ‖z₀‖ < 1 := by
    have h1 : f.re ^ 2 + f.im ^ 2 = 1 := by
      have := Complex.sq_norm f
      rw [hf, Complex.normSq_apply] at this
      nlinarith
    have h2 : w.im ^ 2 < 1 := by nlinarith [hi.1, hi.2]
    have h3 : w.re ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
    refine (sq_lt_one_iff₀ (norm_nonneg _)).1 ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [hz₀]
    nlinarith [mul_pos (sub_pos.2 h2) (sq_pos_of_neg hre),
      mul_nonneg (sub_nonneg.2 h3) (sq_nonneg f.im)]
  have hext : ∀ {z : ℂ}, z ∈ closedBall (0 : ℂ) 1 →
      diskExtension (squareDisk f) z = squareMap f z := fun hz => dif_pos hz
  set L : ℂ →L[ℝ] ℂ := (f.im⁻¹ • imCLM).smulRight (1 : ℂ) + (f.re⁻¹ • reCLM).smulRight I with hL
  refine hasMultiplicity_iff_of_crossing hn (fun z hz => by
    rw [hext hz]; exact squareMap_eq_iff hre him hr hi) (L := L) ?_ (Or.inl rfl) ?_
  · have hev : diskExtension (squareDisk f) =ᶠ[𝓝 z₀] L := by
      have o : IsOpen {z : ℂ | z.im / f.im ∈ Ioo (0 : ℝ) 1 ∧ z.re / f.re ∈ Ioo (0 : ℝ) 1} :=
        (isOpen_Ioo.preimage (continuous_im.div_const _)).inter
          (isOpen_Ioo.preimage (continuous_re.div_const _))
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hn), o.mem_nhds
        (show z₀ ∈ _ from ⟨by simpa [hz₀, him.ne'] using hr, by simpa [hz₀, hre.ne] using hi⟩)]
        with z hz hzo
      obtain ⟨h1, h2⟩ := hzo
      rw [hext (ball_subset_closedBall hz), squareMap, min_eq_right h1.2.le, max_eq_right h1.1.le,
        min_eq_right h2.2.le, max_eq_right h2.1.le]
      apply Complex.ext <;> simp [hL] <;> ring
    exact L.hasFDerivAt.congr_of_eventuallyEq hev
  · have h : L.det = -(f.im⁻¹ * f.re⁻¹) := by
      rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
      simp [hL, LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
        mul_comm]
    rw [h, Int.cast_one, one_mul, neg_pos]
    exact mul_neg_of_pos_of_neg (inv_pos.2 him) (inv_lt_zero.2 hre)

/-- The multiplicity of the square at a point outside is `0`, and no other number. -/
theorem hasMultiplicity_square_zero (h : w.re ∉ Icc (0 : ℝ) 1 ∨ w.im ∉ Icc (0 : ℝ) 1) {n : ℤ} :
    HasMultiplicity (fun p : Fin 1 → ℂ => p) w (planeDisk (squareDisk f)) n ↔ n = 0 := by
  refine hasMultiplicity_iff_of_forall_ne fun z hz => ?_
  obtain ⟨h1, h2⟩ := squareMap_mem_Icc f z
  rw [squareDisk_apply] at hz
  rw [hz] at h1 h2
  exact h.elim (fun h => h h1) fun h => h h2

/-! ### The torus -/

/-- The image on the torus of two angles, stretched `π` times, of a disk of the plane. -/
def onTorus (u : C(closedBall (0 : ℂ) 1, ℂ)) : C(closedBall (0 : ℂ) 1, Fin 1 → AngleTorus) :=
  ⟨fun z _ => proj (π * u z),
    continuous_pi fun _ => continuous_proj.comp (continuous_const.mul u.continuous)⟩

/-- Points of the plane of a distance less than a period have different images. -/
theorem proj_pi_mul_eq_iff {a b : ℂ} (hre : |a.re - b.re| < 2) (him : |a.im - b.im| < 2) :
    proj (π * a) = proj (π * b) ↔ a = b := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have key : ∀ s t : ℝ, |s - t| < 2 → Circle.exp (π * s) = Circle.exp (π * t) → s = t := by
    intro s t hst he
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 he
    obtain ⟨h1, h2⟩ := abs_lt.1 hst
    have hπ := Real.pi_pos
    have e : s - t = 2 * n := mul_left_cancel₀ hπ.ne' (by linarith)
    have hn1 : (n : ℝ) < 1 := by linarith
    have hn2 : -1 < (n : ℝ) := by linarith
    have hn0 : n = 0 := by
      have i1 : n < 1 := by exact_mod_cast hn1
      have i2 : -1 < n := by exact_mod_cast hn2
      omega
    rw [hn0] at e
    simpa [sub_eq_zero] using e
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  refine Complex.ext (key _ _ hre ?_) (key _ _ him ?_)
  · simpa [proj, AngleTorus.mk] using h1
  · simpa [proj, AngleTorus.mk] using h2

/-- The multiplicities of the image of a disk in the unit square are those of the disk. -/
theorem hasMultiplicity_onTorus {u : C(closedBall (0 : ℂ) 1, ℂ)}
    (hu : ∀ z, (u z).re ∈ Icc (0 : ℝ) 1 ∧ (u z).im ∈ Icc (0 : ℝ) 1) {a : ℂ}
    (hre : a.re ∈ Ioo (-1 : ℝ) 2) (him : a.im ∈ Ioo (-1 : ℝ) 2) {n : ℤ}
    (h : HasMultiplicity (fun p : Fin 1 → ℂ => p) a (planeDisk u) n) :
    HasMultiplicity (fun p : Fin 1 → AngleTorus => p) (proj (π * a)) (onTorus u) n := by
  obtain ⟨Z, ε, hZ, hcr, h1⟩ := PlaneModel.hasMultiplicity_iff.1 h
  have hext : ∀ z ∈ closedBall (0 : ℂ) 1,
      diskExtension (onTorus u) z = fun _ => proj (π * diskExtension u z) := fun z hz => by
    unfold diskExtension
    rw [dif_pos hz, dif_pos hz]
    rfl
  have hpre : ∀ z ∈ closedBall (0 : ℂ) 1,
      proj (π * diskExtension u z) = proj (π * a) ↔ diskExtension u z = a := by
    intro z hz
    have e : diskExtension u z = u ⟨z, hz⟩ := dif_pos hz
    obtain ⟨⟨r0, r1⟩, i0, i1⟩ := hu ⟨z, hz⟩
    rw [e]
    exact proj_pi_mul_eq_iff (abs_lt.2 ⟨by linarith [hre.2], by linarith [hre.1]⟩)
      (abs_lt.2 ⟨by linarith [him.2], by linarith [him.1]⟩)
  refine ⟨Z, ε, fun z hz => ?_, fun z₀ hz₀ => ⟨(hcr z₀ hz₀).1, ?_⟩, h1⟩
  · rw [← hZ z hz, ← hpre z hz, hext z hz]
    exact ⟨fun ⟨p, hp, k, hk⟩ => (congrFun hp k).symm.trans hk, fun h => ⟨_, rfl, 0, h⟩⟩
  · obtain ⟨hn, L, hL, hε, hdet⟩ := hcr z₀ hz₀
    have hzb : z₀ ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hn.le
    have he : diskExtension u z₀ = a := (hZ z₀ hzb).2 hz₀
    have hπL : HasFDerivAt (fun z => (π : ℂ) * diskExtension u z) ((π : ℂ) • L) z₀ :=
      hL.const_mul _
    obtain ⟨c, hc⟩ := AngleTorus.eventually_chart_proj (proj (π * a)) (π * a) (mem_chart_source ℂ _)
    have hd : HasFDerivAt (fun z => chartAt ℂ (proj (π * a)) (proj (π * diskExtension u z)))
        ((π : ℂ) • L) z₀ := by
      refine (hπL.add_const c).congr_of_eventuallyEq ?_
      have hcont : Tendsto (fun z => (π : ℂ) * diskExtension u z) (𝓝 z₀) (𝓝 (π * a)) := by
        rw [← he]
        exact hπL.continuousAt
      exact (hcont.eventually hc).mono fun z hz => hz
    refine ⟨fun p hp => ?_, fun z => proj (π * diskExtension u z), (π : ℂ) • L,
      by show proj _ = _; rw [he], continuous_proj.continuousAt.comp hπL.continuousAt, ?_, hd, hε,
      ?_⟩
    · rw [hext z₀ hzb] at hp
      refine ⟨0, ?_, fun k _ => Subsingleton.elim _ _⟩
      rw [← he]
      exact congrFun hp 0
    · filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hn)] with z hz
      exact ⟨_, (hext z (ball_subset_closedBall hz)).symm, 0, rfl⟩
    · rw [clm_det_smul, Complex.normSq_ofReal]
      have : (ε z₀ : ℝ) * (π * π * L.det) = π * π * (ε z₀ * L.det) := by ring
      rw [this]
      positivity

end Published5
