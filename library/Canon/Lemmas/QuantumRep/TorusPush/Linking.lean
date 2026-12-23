/-
Linking numbers of loops of the shell with the thin unknot through the holes.
-/
import Canon.Lemmas.QuantumRep.TorusPush.Embedding
import Canon.Lemmas.QuantumRep.FatHole
import Canon.Lemmas.QuantumRep.FatTubeLoop
import Canon.Lemmas.Skein.BandLoopLinking

/-!
# Loops of the shell around the thin unknot

A loop of the shell off the window is moved into the half plane `y = 0`, `x > 0`, that the thin
unknot pierces once, and there its linking number with the upper edge of the unknot is read from
the direction `centred` of its projection.  Three loops are computed: a small circle around
`topPoint` links the edge an odd number of times, so does a meridian that has been pushed once
along the longitude in its upper part only, and the meridian opposite to the window does not
link it.
-/

open Set Function Metric
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace QuantumRep.TorusPush

/-- The point of the half plane `y = 0` with the coordinate `w` around the point `(3 / 2, 0, 0)`. -/
def halfPlane (w : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[3 / 2 + w.re, 0, w.im]

/-- The two coordinates of a point of the shell in the plane across the thin unknot. -/
def centred (p : Circle × Circle) (t : ℝ) : ℂ :=
  ⟨(4 + Skein.TorusChart.radius (level t) * (p.1 : ℂ).re) * (p.2 : ℂ).re - 4,
    (4 + Skein.TorusChart.radius (level t) * (p.1 : ℂ).re) * (p.2 : ℂ).im⟩

/-- The upper edge of the thin band, with period `2π`. -/
def thinEdge (x : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  thinBand 0 ((2 * Real.pi)⁻¹ * x, 1)

/-- The upper edge is the circle of radius `3 / 2` of the plane. -/
theorem thinEdge_apply (x : ℝ) :
    thinEdge x = !₂[3 / 2 * Real.cos x, 3 / 2 * Real.sin x, 0] := by
  ext i
  fin_cases i <;> simp [thinEdge, thinBand, thin, Skein.flatUnknotBand] <;> congr 1 <;>
    field_simp

/-- The points of the upper edge. -/
theorem mem_range_thinEdge {v : EuclideanSpace ℝ (Fin 3)} (h : v ∈ range thinEdge) :
    v 0 ^ 2 + v 1 ^ 2 = 9 / 4 ∧ v 2 = 0 := by
  obtain ⟨x, rfl⟩ := h
  rw [thinEdge_apply]
  simp
  linear_combination (9 / 4 : ℝ) * Real.sin_sq_add_cos_sq x

/-- The upper edge is continuously differentiable. -/
theorem contDiff_thinEdge : ContDiff ℝ 1 thinEdge :=
  isBandFamily_thinBand.contDiff_edge_two_pi

/-- The upper edge has period `2π`. -/
theorem periodic_thinEdge : Periodic thinEdge (2 * Real.pi) :=
  isBandFamily_thinBand.periodic_edge_two_pi

/-- The linking number of the upper edge with a loop in its complement. -/
abbrev edgeLinking (ℓ : C(Circle, ↥(range thinEdge)ᶜ)) : ℤ :=
  Knot.loopLinking contDiff_thinEdge periodic_thinEdge ℓ

/-- Loops joined by a homotopy that misses the upper edge have the same linking number. -/
theorem edgeLinking_eq_of_homotopy {ℓ ℓ' : C(Circle, ↥(range thinEdge)ᶜ)}
    (H : I × Circle → EuclideanSpace ℝ (Fin 3)) (hc : Continuous H)
    (hH : ∀ q, H q ∉ range thinEdge) (h0 : ∀ ζ, H (0, ζ) = ℓ ζ) (h1 : ∀ ζ, H (1, ζ) = ℓ' ζ) :
    edgeLinking ℓ = edgeLinking ℓ' :=
  Knot.loopLinking_eq_of_homotopic _ _
    ⟨{ toContinuousMap := ⟨fun q => ⟨H q, hH q⟩, hc.subtype_mk _⟩
       map_zero_left := fun ζ => Subtype.ext (h0 ζ)
       map_one_left := fun ζ => Subtype.ext (h1 ζ) }⟩

/-- The half plane misses the upper edge away from the centre. -/
theorem halfPlane_notMem {w : ℂ} (h : -(3 / 2) < w.re) (h0 : w ≠ 0) :
    halfPlane w ∉ range thinEdge := by
  intro hm
  obtain ⟨h1, h2⟩ := mem_range_thinEdge hm
  simp [halfPlane] at h1 h2
  refine h0 (Complex.ext ?_ ?_)
  · show w.re = 0
    nlinarith
  · exact h2

/-- The coordinates in the half plane are continuous. -/
theorem continuous_halfPlane : Continuous halfPlane := by
  have h : Continuous fun w : ℂ => ![3 / 2 + w.re, 0, w.im] := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp h

/-- The small meridian `ζ ↦ halfPlane (ζ / 100)` as a loop in the complement of the edge. -/
def meridian : C(Circle, ↥(range thinEdge)ᶜ) :=
  ⟨fun ζ => ⟨halfPlane ((1 / 100 : ℝ) • (ζ : ℂ)), halfPlane_notMem (by
      have h := neg_le_of_abs_le ((Complex.abs_re_le_norm (ζ : ℂ)).trans (Circle.norm_coe ζ).le)
      simp
      linarith) (smul_ne_zero (by norm_num) (Circle.coe_ne_zero ζ))⟩,
    (continuous_halfPlane.comp (continuous_subtype_val.const_smul (1 / 100 : ℝ))).subtype_mk _⟩

/-- The meridian links the edge once. -/
theorem edgeLinking_meridian : edgeLinking meridian = 1 ∨ edgeLinking meridian = -1 := by
  have hc : ∀ ζ : Circle, fatCollar (ζ : ℂ) = ζ := fun ζ =>
    fatCollar_of_norm_eq_one (Circle.norm_coe ζ)
  have hcore : ∀ x : ℝ, thinEdge x = fatTube (x + 0, 0) := by
    intro x
    rw [thinEdge_apply]
    ext i
    fin_cases i <;> simp [fatTube, fatRadial]
  have hout : ∀ (s : ℝ) (ζ : Circle), fatTube (s, (ζ : ℂ)) ∉ range thinEdge := by
    rintro s ζ ⟨x, hx⟩
    rw [hcore] at hx
    exact Circle.coe_ne_zero ζ (fatTube_eq_imp hx).1.symm
  set ℓ₁ : C(Circle, ↥(range thinEdge)ᶜ) :=
    ⟨fun ζ => ⟨fatTube (Real.arctan 1, (ζ : ℂ)), hout _ ζ⟩,
      (contDiff_fatTube.continuous.comp
        (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩ with hℓ₁
  set ℓ₀ : C(Circle, ↥(range thinEdge)ᶜ) :=
    ⟨fun ζ => ⟨fatTube (0, (ζ : ℂ)), hout _ ζ⟩,
      (contDiff_fatTube.continuous.comp
        (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩ with hℓ₀
  have h := loopLinking_fatTube_disc contDiff_thinEdge periodic_thinEdge contDiff_fatTube
    fatTube_add_two_pi (fun s t w w' h => fatTube_eq_imp h)
    (Or.inr linkingIntegral_fatTube_meridian) (w₁ := 0) (by norm_num) hcore (e := id) rfl
    continuousOn_id (injOn_id _) ℓ₁ fun ζ => by
      show fatTube (Real.arctan 1, (ζ : ℂ)) = _
      rw [id, hc]
  have h10 : edgeLinking ℓ₁ = edgeLinking ℓ₀ :=
    edgeLinking_eq_of_homotopy
      (fun q => fatTube ((1 - (q.1 : ℝ)) * Real.arctan 1, (q.2 : ℂ)))
      (contDiff_fatTube.continuous.comp (((continuous_const.sub
        (continuous_subtype_val.comp continuous_fst)).mul continuous_const).prodMk
          (continuous_subtype_val.comp continuous_snd)))
      (fun q => hout _ q.2) (fun ζ => by simp [hℓ₁]) (fun ζ => by simp; rfl)
  have h01 : edgeLinking ℓ₀ = edgeLinking meridian := by
    set r : ℝ := 3 / Real.sqrt 5 with hr
    have hr5 : 1 / 100 ≤ r ∧ r < 3 / 2 := by
      have h1 : 2 < Real.sqrt 5 := by
        rw [Real.lt_sqrt (by norm_num)]
        norm_num
      have h2 : Real.sqrt 5 ≤ 3 := by
        rw [Real.sqrt_le_iff]
        norm_num
      rw [hr, le_div_iff₀ (by linarith), div_lt_iff₀ (by linarith)]
      constructor <;> linarith
    refine edgeLinking_eq_of_homotopy
      (fun q => halfPlane (((1 - (q.1 : ℝ)) * r + (q.1 : ℝ) * (1 / 100)) • (q.2 : ℂ)))
      (continuous_halfPlane.comp (Continuous.smul
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          continuous_const).add ((continuous_subtype_val.comp continuous_fst).mul continuous_const))
        (continuous_subtype_val.comp continuous_snd))) (fun q => ?_) (fun ζ => ?_)
      (fun ζ => by simp [meridian])
    · have hl := q.1.2
      have hre := (Complex.abs_re_le_norm (q.2 : ℂ)).trans (Circle.norm_coe q.2).le
      rw [abs_le] at hre
      have hlo : 1 / 100 ≤ (1 - (q.1 : ℝ)) * r + (q.1 : ℝ) * (1 / 100) := by
        nlinarith [hl.1, hl.2]
      have hhi : (1 - (q.1 : ℝ)) * r + (q.1 : ℝ) * (1 / 100) < 3 / 2 := by
        nlinarith [hl.1, hl.2]
      refine halfPlane_notMem ?_ (smul_ne_zero (by linarith) (Circle.coe_ne_zero _))
      rw [Complex.smul_re, smul_eq_mul]
      nlinarith
    · show halfPlane _ = fatTube (0, (ζ : ℂ))
      have hrad : fatRadial (ζ : ℂ) = r • (ζ : ℂ) := by
        rw [fatRadial, Circle.norm_coe, hr]
        norm_num
      ext i
      fin_cases i <;> simp [halfPlane, fatTube, hrad]
  rw [← h01, ← h10]
  exact h

/-- Off the window a point of the shell is not at the centre, even after the correction of the
first coordinate by a fraction of a small non-negative number. -/
theorem centred_add_ne_zero {p : Circle × Circle} (hp : p ∉ window) {t Q μ : ℝ}
    (hQ : Q ∈ Icc (0 : ℝ) (9 / 250)) (hμ : μ ∈ Icc (0 : ℝ) 1)
    (h : (centred p t).im = 0) : (centred p t).re + μ * Q ≠ 0 := by
  intro h0
  refine hp (mem_window (radius_level_mem t) ?_ ?_)
  · show |(centred p t).im| ≤ 1 / 25
    rw [h]
    norm_num
  · show |(centred p t).re| ≤ 9 / 250
    rw [abs_le]
    constructor <;> nlinarith [hQ.1, hQ.2, hμ.1, hμ.2]

/-- A point of the shell off the window is off the upper edge. -/
theorem shell_notMem_thinEdge {p : Circle × Circle} (hp : p ∉ window) (t : ℝ) :
    shell (p, t) ∉ range thinEdge := fun h =>
  hp (mem_window_of_shell (by rw [(mem_range_thinEdge h).2]; norm_num) (mem_range_thinEdge h).1)

/-- The first coordinate of the shell is positive, and the excess of the distance from the axis
over it is small. -/
theorem shell_bounds (p : Circle × Circle) (t : ℝ) :
    1 < shell (p, t) 0 ∧
      Real.sqrt (shell (p, t) 0 ^ 2 + shell (p, t) 1 ^ 2) - shell (p, t) 0 ∈
        Icc (0 : ℝ) (9 / 25000) := by
  have hr := radius_level_mem t
  rw [shell_apply]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  set r := Skein.TorusChart.radius (level t)
  set m := (4 + r * (p.1 : ℂ).re) * (p.2 : ℂ).re - 4 with hm
  set n := r * (p.1 : ℂ).im / 100 with hn
  have hc := abs_le.1 ((Complex.abs_re_le_norm _).trans (Circle.norm_coe p.1).le)
  have hs := abs_le.1 ((Complex.abs_im_le_norm _).trans (Circle.norm_coe p.1).le)
  have hu := abs_le.1 ((Complex.abs_re_le_norm _).trans (Circle.norm_coe p.2).le)
  have hR : 1 ≤ 4 + r * (p.1 : ℂ).re ∧ 4 + r * (p.1 : ℂ).re ≤ 7 := by
    constructor <;> nlinarith [hr.1, hr.2]
  have hm1 : -11 ≤ m ∧ m ≤ 3 := by
    constructor <;> nlinarith [hm, mul_le_mul_of_nonneg_left hu.1 (le_trans zero_le_one hR.1),
      mul_le_mul_of_nonneg_left hu.2 (le_trans zero_le_one hR.1)]
  have hn2 : n ^ 2 ≤ 9 / 10000 := by
    have h1 : -3 ≤ r * (p.1 : ℂ).im := by nlinarith [hr.1, hr.2]
    have h2 : r * (p.1 : ℂ).im ≤ 3 := by nlinarith [hr.1, hr.2]
    rw [hn, div_pow]
    nlinarith
  set x := 3 / 2 + m / 100 with hx
  have hx0 : 139 / 100 ≤ x := by linarith [hm1.1]
  refine ⟨by linarith, ?_, ?_⟩
  · have : x ≤ Real.sqrt (x ^ 2 + n ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
    linarith
  · have : Real.sqrt (x ^ 2 + n ^ 2) ≤ x + 9 / 25000 := by
      rw [Real.sqrt_le_iff]
      constructor
      · linarith
      · nlinarith
    linarith

/-- **Reduction to the half plane.**  Let a loop `γ` of the torus miss the window, and let the
segments from its centred coordinates at the height `t` to the values of `τ` miss `0`.  Then
its image in the shell links the edge as `τ`, shrunk by `100`, does in the half plane. -/
theorem edgeLinking_shell (γ : C(Circle, Circle × Circle)) (hγ : ∀ ζ, γ ζ ∉ window) {t : ℝ}
    (ℓ : C(Circle, ↥(range thinEdge)ᶜ))
    (hℓ : ∀ ζ, (ℓ ζ : EuclideanSpace ℝ (Fin 3)) = shell (γ ζ, t)) (τ : C(Circle, ℂ))
    (hτ : ∀ ζ, ‖τ ζ‖ ≤ 1)
    (hne : ∀ ζ, ∀ μ ∈ Icc (0 : ℝ) 1, (1 - μ) • centred (γ ζ) t + μ • τ ζ ≠ 0)
    (m : C(Circle, ↥(range thinEdge)ᶜ))
    (hm : ∀ ζ, (m ζ : EuclideanSpace ℝ (Fin 3)) = halfPlane ((1 / 100 : ℝ) • τ ζ)) :
    edgeLinking ℓ = edgeLinking m := by
  set X : Circle → EuclideanSpace ℝ (Fin 3) := fun ζ => shell (γ ζ, t) with hX
  have hXc : Continuous X :=
    contMDiff_shell.continuous.comp (γ.continuous.prodMk continuous_const)
  have hXi : ∀ i, Continuous fun ζ => X ζ i := fun i => (PiLp.continuous_apply 2 _ i).comp hXc
  set d : Circle → ℝ := fun ζ => Real.sqrt (X ζ 0 ^ 2 + X ζ 1 ^ 2) with hd
  have hdc : Continuous d := (((hXi 0).pow 2).add ((hXi 1).pow 2)).sqrt
  have hcen : ∀ ζ, centred (γ ζ) t = ⟨100 * (X ζ 0 - 3 / 2), 100 * X ζ 2⟩ := by
    intro ζ
    rw [hX, Complex.ext_iff]
    simp [centred, shell_apply]
    constructor <;> ring
  -- first the loop is turned about the axis into the half plane
  have hA : ∀ q : I × Circle,
      (!₂[Real.sqrt (d q.2 ^ 2 - ((1 - (q.1 : ℝ)) * X q.2 1) ^ 2), (1 - (q.1 : ℝ)) * X q.2 1,
        X q.2 2] : EuclideanSpace ℝ (Fin 3)) ∉ range thinEdge := by
    rintro ⟨l, ζ⟩ hmem
    obtain ⟨h1, h2⟩ := mem_range_thinEdge hmem
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2
    have hnn : 0 ≤ X ζ 0 ^ 2 + X ζ 1 ^ 2 := by positivity
    rw [hd, Real.sq_sqrt hnn] at h1
    have hle : ((1 - (l : ℝ)) * X ζ 1) ^ 2 ≤ X ζ 1 ^ 2 := by
      rw [mul_pow]
      refine mul_le_of_le_one_left (sq_nonneg _) ?_
      nlinarith [l.2.1, l.2.2]
    rw [Real.sq_sqrt (by nlinarith [sq_nonneg (X ζ 0)])] at h1
    exact hγ ζ (mem_window_of_shell (t := t) (by rw [show shell (γ ζ, t) 2 = 0 from h2]; norm_num)
      (by linear_combination h1))
  have hAc : Continuous fun q : I × Circle =>
      (!₂[Real.sqrt (d q.2 ^ 2 - ((1 - (q.1 : ℝ)) * X q.2 1) ^ 2), (1 - (q.1 : ℝ)) * X q.2 1,
        X q.2 2] : EuclideanSpace ℝ (Fin 3)) := by
    have hl : Continuous fun q : I × Circle => (1 - (q.1 : ℝ)) * X q.2 1 :=
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        ((hXi 1).comp continuous_snd)
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (((hdc.comp continuous_snd).pow 2).sub (hl.pow 2)).sqrt
    · exact hl
    · exact (hXi 2).comp continuous_snd
  set w : Circle → ℂ := fun ζ => ⟨d ζ - 3 / 2, X ζ 2⟩ with hw
  have hwc : Continuous w := Complex.equivRealProdCLM.symm.continuous.comp
    ((hdc.sub continuous_const).prodMk (hXi 2))
  have hB₀ : ∀ ζ, halfPlane (w ζ) ∉ range thinEdge := by
    intro ζ
    have h := hA (1, ζ)
    have hsq : 0 ≤ d ζ := Real.sqrt_nonneg _
    simpa [halfPlane, hw, Real.sqrt_sq hsq] using h
  set ℓ₁ : C(Circle, ↥(range thinEdge)ᶜ) :=
    ⟨fun ζ => ⟨halfPlane (w ζ), hB₀ ζ⟩, (continuous_halfPlane.comp hwc).subtype_mk _⟩ with hℓ₁
  have h1 : edgeLinking ℓ = edgeLinking ℓ₁ := by
    refine edgeLinking_eq_of_homotopy _ hAc hA (fun ζ => ?_) (fun ζ => ?_)
    · rw [hℓ]
      have hpos := (shell_bounds (γ ζ) t).1
      have he : d ζ ^ 2 - ((1 - ((0 : I) : ℝ)) * X ζ 1) ^ 2 = X ζ 0 ^ 2 := by
        rw [hd, Real.sq_sqrt (by positivity)]
        simp
      ext i
      fin_cases i
      · show Real.sqrt _ = _
        rw [he, Real.sqrt_sq (zero_le_one.trans hpos.le)]
        rfl
      · simp [hX]
      · simp [hX]
    · have hsq : 0 ≤ d ζ := Real.sqrt_nonneg _
      simp [hℓ₁, halfPlane, hw, Real.sqrt_sq hsq]
  -- then straight to the centred coordinates
  have hv : ∀ (ζ : Circle) (μ : ℝ), μ ∈ Icc (0 : ℝ) 1 →
      -(3 / 2) < ((1 - μ) • w ζ + μ • (1 / 100 : ℝ) • centred (γ ζ) t).re ∧
        (1 - μ) • w ζ + μ • (1 / 100 : ℝ) • centred (γ ζ) t ≠ 0 := by
    intro ζ μ hμ
    obtain ⟨hpos, hQ⟩ := shell_bounds (γ ζ) t
    have hre : ((1 - μ) • w ζ + μ • (1 / 100 : ℝ) • centred (γ ζ) t).re =
        X ζ 0 - 3 / 2 + (1 - μ) * (d ζ - X ζ 0) := by
      simp [hw, hcen]
      ring
    have him : ((1 - μ) • w ζ + μ • (1 / 100 : ℝ) • centred (γ ζ) t).im = X ζ 2 := by
      simp [hw, hcen]
      ring
    refine ⟨?_, fun h0 => ?_⟩
    · rw [hre]
      have : 0 ≤ (1 - μ) * (d ζ - X ζ 0) := mul_nonneg (by linarith [hμ.2]) hQ.1
      have : 1 < X ζ 0 := hpos
      linarith
    · rw [h0] at hre him
      simp only [Complex.zero_re, Complex.zero_im] at hre him
      refine centred_add_ne_zero (hγ ζ) (t := t) (Q := 100 * (d ζ - X ζ 0)) (μ := 1 - μ)
        ⟨by linarith [hQ.1], by linarith [hQ.2]⟩ ⟨by linarith [hμ.2], by linarith [hμ.1]⟩ ?_ ?_
      · rw [hcen]
        simp [← him]
      · rw [hcen]
        simp only
        linarith
  have hmc : ∀ ζ, halfPlane ((1 / 100 : ℝ) • centred (γ ζ) t) ∉ range thinEdge := fun ζ => by
    obtain ⟨a, b⟩ := hv ζ 1 ⟨zero_le_one, le_rfl⟩
    simp only [sub_self, zero_smul, zero_add, one_smul] at a b
    exact halfPlane_notMem a b
  have hcc : Continuous fun ζ => centred (γ ζ) t := by
    simp only [hcen]
    exact Complex.equivRealProdCLM.symm.continuous.comp
      ((continuous_const.mul ((hXi 0).sub continuous_const)).prodMk
        (continuous_const.mul (hXi 2)))
  set ℓ₂ : C(Circle, ↥(range thinEdge)ᶜ) :=
    ⟨fun ζ => ⟨halfPlane ((1 / 100 : ℝ) • centred (γ ζ) t), hmc ζ⟩,
      (continuous_halfPlane.comp (hcc.const_smul (1 / 100 : ℝ))).subtype_mk _⟩ with hℓ₂
  have h2 : edgeLinking ℓ₁ = edgeLinking ℓ₂ :=
    edgeLinking_eq_of_homotopy
      (fun q => halfPlane
        ((1 - (q.1 : ℝ)) • w q.2 + (q.1 : ℝ) • (1 / 100 : ℝ) • centred (γ q.2) t))
      (continuous_halfPlane.comp
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (hwc.comp continuous_snd)).add ((continuous_subtype_val.comp continuous_fst).smul
            ((hcc.comp continuous_snd).const_smul (1 / 100 : ℝ)))))
      (fun q => halfPlane_notMem (hv q.2 _ q.1.2).1 (hv q.2 _ q.1.2).2)
      (fun ζ => by simp [hℓ₁]) (fun ζ => by simp [hℓ₂])
  -- and straight to the target
  have h3 : edgeLinking ℓ₂ = edgeLinking m := by
    refine edgeLinking_eq_of_homotopy
      (fun q => halfPlane
        ((1 / 100 : ℝ) • ((1 - (q.1 : ℝ)) • centred (γ q.2) t + (q.1 : ℝ) • τ q.2)))
      (continuous_halfPlane.comp
        ((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (hcc.comp continuous_snd)).add ((continuous_subtype_val.comp continuous_fst).smul
            (τ.continuous.comp continuous_snd))).const_smul (1 / 100 : ℝ)))
      (fun q => ?_) (fun ζ => by simp [hℓ₂]) (fun ζ => by simp [hm])
    refine halfPlane_notMem ?_ (smul_ne_zero (by norm_num) (hne q.2 _ q.1.2))
    have hpos := (shell_bounds (γ q.2) t).1
    have ht := abs_le.1 ((Complex.abs_re_le_norm _).trans (hτ q.2))
    have hre : (centred (γ q.2) t).re = 100 * (X q.2 0 - 3 / 2) := by rw [hcen]
    simp only [Complex.smul_re, Complex.add_re, smul_eq_mul, hre]
    have : 1 < X q.2 0 := hpos
    nlinarith [q.1.2.1, q.1.2.2]
  rw [h1, h2, h3]

/-- The circle map `ζ ↦ -ζ⁻¹` as a loop into the complex numbers. -/
def turnedBack : C(Circle, Circle) :=
  ⟨fun ζ => Circle.exp Real.pi * ζ⁻¹, continuous_const.mul continuous_inv⟩

/-- The map `ζ ↦ -ζ⁻¹` has degree `-1`. -/
theorem degree_turnedBack : Circle.degree turnedBack = -1 := by
  refine Circle.degree_eq_of_lift (F := fun t => Real.pi - t) (by fun_prop) (fun t => ?_)
    (t := 0) ?_
  · simp only [turnedBack, ContinuousMap.coe_mk]
    rw [Circle.exp_sub, div_eq_mul_inv]
  · push_cast
    ring

/-- An image of a loop of the shell with the values of a circle map as target. -/
theorem edgeLinking_shell_circle (γ : C(Circle, Circle × Circle)) (hγ : ∀ ζ, γ ζ ∉ window)
    {t : ℝ} (ℓ : C(Circle, ↥(range thinEdge)ᶜ))
    (hℓ : ∀ ζ, (ℓ ζ : EuclideanSpace ℝ (Fin 3)) = shell (γ ζ, t)) (u : C(Circle, Circle))
    (hne : ∀ ζ, ∀ μ ∈ Icc (0 : ℝ) 1, (1 - μ) • centred (γ ζ) t + μ • (u ζ : ℂ) ≠ 0) :
    edgeLinking ℓ = edgeLinking meridian * Circle.degree u := by
  rw [← Knot.loopLinking_comp]
  exact edgeLinking_shell γ hγ ℓ hℓ
    ⟨fun ζ => (u ζ : ℂ), continuous_subtype_val.comp u.continuous⟩
    (fun ζ => (Circle.norm_coe _).le) hne (meridian.comp u) fun ζ => rfl

/-- A convex combination of two positive numbers is positive. -/
theorem combination_pos {a b μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) (ha : 0 < a) (hb : 0 < b) :
    0 < (1 - μ) * a + μ * b :=
  convex_Ioi (0 : ℝ) ha hb (sub_nonneg.2 hμ.2) hμ.1 (sub_add_cancel 1 μ)

/-- The small circle `ζ ↦ cover (c ζ)` around `topPoint`. -/
def ringLoop (c : ℝ) : C(Circle, Circle × Circle) :=
  ⟨fun ζ => cover (c • (ζ : ℂ)),
    continuous_cover.comp (continuous_subtype_val.const_smul c)⟩

/-- **The circle around `topPoint` links the edge an odd number of times.** -/
theorem odd_edgeLinking_ringLoop {c : ℝ} (hc : c ∈ Icc (1 / 5 : ℝ) (4 / 5)) {t : ℝ}
    (ℓ : C(Circle, ↥(range thinEdge)ᶜ))
    (hℓ : ∀ ζ, (ℓ ζ : EuclideanSpace ℝ (Fin 3)) = shell (ringLoop c ζ, t)) :
    Odd (edgeLinking ℓ) := by
  have hn : ∀ ζ : Circle, ‖c • (ζ : ℂ)‖ = c := fun ζ => by
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (by linarith [hc.1])]
  have hγ : ∀ ζ, ringLoop c ζ ∉ window := fun ζ =>
    cover_notMem_window (by rw [hn]; exact hc.1) (by rw [hn]; exact hc.2)
  rw [edgeLinking_shell_circle (ringLoop c) hγ ℓ hℓ turnedBack ?_, degree_turnedBack]
  · rcases edgeLinking_meridian with h | h <;> rw [h] <;> decide
  intro ζ μ hμ h0
  obtain ⟨e1, e2, e3, e4⟩ := re_im_cover (c • (ζ : ℂ))
  have hr := radius_level_mem t
  have hxy := re_sq_add_im_sq ζ
  have hu : ((turnedBack ζ : Circle) : ℂ) = ⟨-(ζ : ℂ).re, (ζ : ℂ).im⟩ := by
    simp [turnedBack, Circle.coe_exp, Complex.exp_pi_mul_I]
    apply Complex.ext <;> simp
  rw [Complex.ext_iff] at h0
  simp [centred, ringLoop, hu] at h0
  simp at e1 e2 e3 e4
  rw [e1, e3, e4] at h0
  generalize (ζ : ℂ).re = x, (ζ : ℂ).im = y at h0 hxy
  obtain ⟨h1, h2⟩ := h0
  set R := Skein.TorusChart.radius (level t)
  have hR : 0 < 4 + R * -Real.sin (c * x) := by
    nlinarith [hr.1, hr.2, Real.sin_le_one (c * x), Real.neg_one_le_sin (c * x)]
  have hπ := Real.pi_gt_three
  have hyb : y ^ 2 ≤ 1 := by nlinarith
  have hy0 : y = 0 := by
    rcases lt_trichotomy y 0 with h | h | h
    · have hs : Real.sin (c * y) < 0 :=
        Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith [hc.1]) (by nlinarith [hc.1, hc.2])
      have := combination_pos hμ (neg_pos.2 (mul_neg_of_pos_of_neg hR hs)) (neg_pos.2 h)
      linarith
    · exact h
    · have hs : 0 < Real.sin (c * y) :=
        Real.sin_pos_of_pos_of_lt_pi (by nlinarith [hc.1]) (by nlinarith [hc.1, hc.2])
      have := combination_pos hμ (mul_pos hR hs) h
      linarith
  rw [hy0] at hxy h1
  simp at h1
  rcases sq_eq_one_iff.1 (show x ^ 2 = 1 by nlinarith) with h | h
  · rw [h] at h1
    have hs : 0 < Real.sin c :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hc.1]) (by linarith [hc.2])
    simp at h1
    have := combination_pos hμ (mul_pos (show 0 < R by linarith [hr.1]) hs) one_pos
    linarith
  · rw [h] at h1
    have hs : 0 < Real.sin c :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hc.1]) (by linarith [hc.2])
    simp at h1
    have := combination_pos hμ (mul_pos (show 0 < R by linarith [hr.1]) hs) one_pos
    linarith

/-- The meridian opposite to the window, pushed along the longitude by the amount `φ (Im a)` of
turns. -/
def sweptLoop (φ : C(ℝ, ℝ)) : C(Circle, Circle × Circle) :=
  ⟨fun ζ => (ζ, Circle.exp (Real.pi + 2 * Real.pi * φ (ζ : ℂ).im)),
    continuous_id.prodMk (Circle.exp.continuous.comp (continuous_const.add (continuous_const.mul
      (φ.continuous.comp (Complex.continuous_im.comp continuous_subtype_val)))))⟩

/-- A pushed meridian misses the window if it is pushed by nearly no turn at the bottom and by
nearly one turn at the top. -/
theorem sweptLoop_notMem_window {φ : C(ℝ, ℝ)}
    (hlo : ∀ s ∈ Icc (-1 : ℝ) (-99 / 100), |φ s| ≤ 1 / 100)
    (hhi : ∀ s ∈ Icc (99 / 100 : ℝ) 1, |φ s - 1| ≤ 1 / 100) (ζ : Circle) :
    sweptLoop φ ζ ∉ window := by
  rintro ⟨ha, -, hc⟩
  simp only [sweptLoop, ContinuousMap.coe_mk] at ha hc
  have hs := re_sq_add_im_sq ζ
  rw [abs_le] at ha
  have hπ := Real.pi_pos
  have hneg : ∀ a : ℝ, |a| ≤ 1 / 100 → Real.cos (Real.pi + 2 * Real.pi * a) < 0 := by
    intro a ha
    rw [abs_le] at ha
    rw [add_comm, Real.cos_add_pi, neg_lt_zero]
    exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at hc
  have h1 : (99 / 100 : ℝ) ^ 2 ≤ (ζ : ℂ).im ^ 2 := by nlinarith
  rcases le_or_gt (99 / 100) (ζ : ℂ).im with h | h
  · have := hneg (φ (ζ : ℂ).im - 1) (hhi (ζ : ℂ).im ⟨h, by nlinarith⟩)
    rw [show Real.pi + 2 * Real.pi * φ (ζ : ℂ).im =
      Real.pi + 2 * Real.pi * (φ (ζ : ℂ).im - 1) + 2 * Real.pi by ring, Real.cos_add_two_pi] at hc
    linarith
  · have := hneg (φ (ζ : ℂ).im) (hlo (ζ : ℂ).im ⟨by nlinarith, by nlinarith⟩)
    linarith

/-- **The pushed meridian links the edge an odd number of times.** -/
theorem odd_edgeLinking_sweptLoop {φ : C(ℝ, ℝ)}
    (hlo : ∀ s ∈ Icc (-1 : ℝ) (-99 / 100), |φ s| ≤ 1 / 100)
    (hhi : ∀ s ∈ Icc (99 / 100 : ℝ) 1, |φ s - 1| ≤ 1 / 100) {t : ℝ}
    (ℓ : C(Circle, ↥(range thinEdge)ᶜ))
    (hℓ : ∀ ζ, (ℓ ζ : EuclideanSpace ℝ (Fin 3)) = shell (sweptLoop φ ζ, t)) :
    Odd (edgeLinking ℓ) := by
  set ψ : C(ℝ, ℝ) := ⟨fun s => (1 + s) / 2, by fun_prop⟩ with hψ
  have hmix : ∀ (μ : ℝ), μ ∈ Icc (0 : ℝ) 1 → ∀ ζ,
      sweptLoop ⟨fun s => (1 - μ) * φ s + μ * ψ s, by fun_prop⟩ ζ ∉ window := by
    intro μ hμ
    refine sweptLoop_notMem_window (fun s hs => ?_) fun s hs => ?_
    · have h1 := abs_le.1 (hlo s hs)
      rw [abs_le]
      simp [hψ]
      constructor <;> nlinarith [hs.1, hs.2, hμ.1, hμ.2]
    · have h1 := abs_le.1 (hhi s hs)
      rw [abs_le]
      simp [hψ]
      constructor <;> nlinarith [hs.1, hs.2, hμ.1, hμ.2]
  have hγ : ∀ ζ, sweptLoop ψ ζ ∉ window := by
    refine sweptLoop_notMem_window (fun s hs => ?_) fun s hs => ?_ <;>
      · rw [abs_le]
        simp [hψ]
        constructor <;> linarith [hs.1, hs.2]
  set ℓ' : C(Circle, ↥(range thinEdge)ᶜ) :=
    ⟨fun ζ => ⟨shell (sweptLoop ψ ζ, t), shell_notMem_thinEdge (hγ ζ) t⟩,
      (contMDiff_shell.continuous.comp
        ((sweptLoop ψ).continuous.prodMk continuous_const)).subtype_mk _⟩ with hℓ'
  have h1 : edgeLinking ℓ = edgeLinking ℓ' := by
    refine edgeLinking_eq_of_homotopy
      (fun q => shell (((q.2 : Circle), Circle.exp (Real.pi + 2 * Real.pi *
        ((1 - (q.1 : ℝ)) * φ (q.2 : ℂ).im + (q.1 : ℝ) * ψ (q.2 : ℂ).im))), t))
      (contMDiff_shell.continuous.comp ((continuous_snd.prodMk
        (Circle.exp.continuous.comp (by fun_prop))).prodMk continuous_const))
      (fun q => shell_notMem_thinEdge (hmix _ q.1.2 q.2) t)
      (fun ζ => by rw [hℓ]; simp [sweptLoop]) (fun ζ => by simp [hℓ', sweptLoop])
  rw [h1, edgeLinking_shell_circle (sweptLoop ψ) hγ ℓ' (fun ζ => rfl) (ContinuousMap.id _) ?_,
    Circle.degree_id, mul_one]
  · rcases edgeLinking_meridian with h | h <;> rw [h] <;> decide
  intro ζ μ hμ h0
  have hxy := re_sq_add_im_sq ζ
  have he : ∀ y : ℝ, 2 * Real.pi * ((1 + y) / 2) = Real.pi * y + Real.pi := fun y => by ring
  have hr := radius_level_mem t
  rw [Complex.ext_iff] at h0
  simp [centred, sweptLoop, hψ, Circle.coe_exp, Complex.exp_re, Complex.exp_im] at h0
  generalize (ζ : ℂ).re = x, (ζ : ℂ).im = y at h0 hxy
  rw [he, Real.cos_add_pi, Real.sin_add_pi] at h0
  simp only [mul_neg, neg_neg] at h0
  obtain ⟨h1, h2⟩ := h0
  set R := Skein.TorusChart.radius (level t)
  have hx1 : -1 ≤ x ∧ x ≤ 1 := by constructor <;> nlinarith
  have hR : 0 < 4 + R * x := by nlinarith [hr.1, hr.2, hx1.1, hx1.2]
  have hyb : y ^ 2 ≤ 1 := by nlinarith
  have hπ := Real.pi_pos
  rcases eq_or_ne y 0 with hy | hy
  · rw [hy] at h1 hxy
    simp at h1
    rcases sq_eq_one_iff.1 (show x ^ 2 = 1 by nlinarith) with h | h
    · rw [h] at h1
      nlinarith [hμ.1, hμ.2, hr.1]
    · rw [h] at h1
      nlinarith [hμ.1, hμ.2, hr.1]
  rcases eq_or_ne (y ^ 2) 1 with hy1 | hy1
  · have hx : x = 0 := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (by linarith)
    rcases sq_eq_one_iff.1 hy1 with h | h <;> rw [h] at h1 h2 <;> rw [hx] at h1 <;>
      simp at h1 h2 <;> norm_num [h2] at h1
  have hlt : y ^ 2 < 1 := lt_of_le_of_ne hyb hy1
  rcases lt_or_gt_of_ne hy with h | h
  · have hs : Real.sin (Real.pi * y) < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith) (by nlinarith [show -1 < y by nlinarith])
    have := combination_pos hμ (neg_pos.2 (mul_neg_of_pos_of_neg hR hs)) (neg_pos.2 h)
    linarith
  · have hs : 0 < Real.sin (Real.pi * y) :=
      Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith [show y < 1 by nlinarith])
    have := combination_pos hμ (mul_pos hR hs) h
    linarith

/-- **The meridian opposite to the window does not link the edge.** -/
theorem edgeLinking_sweptLoop_zero {t : ℝ} (ℓ : C(Circle, ↥(range thinEdge)ᶜ))
    (hℓ : ∀ ζ, (ℓ ζ : EuclideanSpace ℝ (Fin 3)) = shell (sweptLoop 0 ζ, t)) :
    edgeLinking ℓ = 0 := by
  have hγ : ∀ ζ, sweptLoop 0 ζ ∉ window := by
    intro ζ h
    have := h.2.2
    simp [sweptLoop, Circle.coe_exp] at this
    linarith
  rw [edgeLinking_shell_circle (sweptLoop 0) hγ ℓ hℓ
    (ContinuousMap.const Circle (Circle.exp Real.pi)) ?_, Circle.degree_const, mul_zero]
  intro ζ μ hμ h0
  have hr := radius_level_mem t
  have hc := abs_le.1 ((Complex.abs_re_le_norm _).trans (Circle.norm_coe ζ).le)
  rw [Complex.ext_iff] at h0
  simp [centred, sweptLoop, Circle.coe_exp] at h0
  have hR : 0 < 4 + Skein.TorusChart.radius (level t) * (ζ : ℂ).re := by nlinarith [hr.1, hr.2]
  nlinarith [hμ.1, hμ.2]

end QuantumRep.TorusPush
