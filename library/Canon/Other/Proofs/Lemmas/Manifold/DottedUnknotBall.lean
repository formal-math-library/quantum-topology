import Canon.Other.Proofs.Knot.Sphere.Basic
import Canon.Other.Proofs.Lemmas.Analysis.DecreasingZeros
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.SampleDiscs
import Canon.Other.Proofs.Manifold.KirbyDiagram

/-!
# The ball less a pushed disc

The open 4-ball less the pushed flat disc of the unknot is diffeomorphic to `(ℂ ∖ 0) × ℂ`. The
removed disc is the zero set of `(x₂, x₃ + height)`, where the height is a smoothing, away from that
disc, of the corner at the radius `1 / 2`; dividing by the distance to the sphere gives the first
coordinate.
-/

noncomputable section

open Set Metric Filter Module
open scoped Manifold ContDiff Topology

namespace Canon.DottedUnknot

/-- The squared length of the last two coordinates. -/
def sqFibre (x : EuclideanSpace ℝ (Fin 4)) : ℝ := x 2 ^ 2 + x 3 ^ 2

/-- One less the squared length of the first two coordinates. -/
def sqWidth (x : EuclideanSpace ℝ (Fin 4)) : ℝ := 1 - (x 0 ^ 2 + x 1 ^ 2)

/-- What the height is the square root of. -/
def heightSq (t h : ℝ) : ℝ := (1023 / 1024 * t + √((1023 / 1024 * t) ^ 2 + h ^ 2 / 256)) / 2

/-- The height by which the point `(x₂, x₃)` is moved, in terms of `t = 1 / 4 - x₀² - x₁²` and
`h = x₂² + x₃²`. -/
def height (t h : ℝ) : ℝ := √(heightSq t h)

/-- The height at a point. -/
def heightAt (x : EuclideanSpace ℝ (Fin 4)) : ℝ := height (sqWidth x - 3 / 4) (sqFibre x)

/-- The open ball less the zero set of `(x₂, x₃ + height)`. -/
def carvedBall : Set (EuclideanSpace ℝ (Fin 4)) :=
  {x | sqFibre x < sqWidth x ∧ ¬(x 2 = 0 ∧ x 3 + heightAt x = 0)}

/-- The coordinates `(w, z)` of a point of the carved ball. -/
def coords (x : EuclideanSpace ℝ (Fin 4)) : ℂ × ℂ :=
  ((√(sqWidth x - sqFibre x))⁻¹ • Complex.mk (x 2) (x 3 + heightAt x),
    (√(sqWidth x))⁻¹ • Complex.mk (x 0) (x 1))

theorem heightSq_nonneg (t h : ℝ) : 0 ≤ heightSq t h := by
  have h1 : |1023 / 1024 * t| ≤ √((1023 / 1024 * t) ^ 2 + h ^ 2 / 256) :=
    Real.abs_le_sqrt (le_add_of_nonneg_right (by positivity))
  unfold heightSq
  linarith [neg_abs_le (1023 / 1024 * t)]

theorem height_nonneg (t h : ℝ) : 0 ≤ height t h := Real.sqrt_nonneg _

theorem sq_height (t h : ℝ) : height t h ^ 2 = heightSq t h :=
  Real.sq_sqrt (heightSq_nonneg t h)

theorem heightSq_le {t h : ℝ} (hh : 0 ≤ h) : heightSq t h ≤ max t 0 + h / 32 := by
  have h1 : √((1023 / 1024 * t) ^ 2 + h ^ 2 / 256) ≤ |1023 / 1024 * t| + h / 16 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [sq_abs (1023 / 1024 * t), mul_nonneg (abs_nonneg (1023 / 1024 * t)) hh]
  unfold heightSq
  rcases abs_cases (1023 / 1024 * t) with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rw [h2] at h1 <;>
    linarith [le_max_left t 0, le_max_right t 0]

theorem heightSq_pos {t h : ℝ} (hth : 0 < h ∨ 0 < t) : 0 < heightSq t h := by
  have h1 := heightSq_nonneg t h
  rcases h1.eq_or_lt with h0 | h0
  · exfalso
    unfold heightSq at h0
    rcases hth with hp | hp
    · have : |1023 / 1024 * t| < √((1023 / 1024 * t) ^ 2 + h ^ 2 / 256) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ (by positivity))
      linarith [neg_abs_le (1023 / 1024 * t)]
    · linarith [Real.sqrt_nonneg ((1023 / 1024 * t) ^ 2 + h ^ 2 / 256)]
  · exact h0

/-- The derivative of the height in `h`. -/
def heightDeriv (t h : ℝ) : ℝ :=
  h / (1024 * height t h * √((1023 / 1024 * t) ^ 2 + h ^ 2 / 256))

theorem radicand_pos {t h : ℝ} (hth : 0 < h ∨ 0 < t) :
    0 < (1023 / 1024 * t) ^ 2 + h ^ 2 / 256 := by
  rcases hth with hp | hp <;> positivity

theorem hasDerivAt_height {t h : ℝ} (hth : 0 < h ∨ 0 < t) :
    HasDerivAt (height t) (heightDeriv t h) h := by
  have hr := radicand_pos hth
  have hs : heightSq t h ≠ 0 := (heightSq_pos hth).ne'
  have h1 := ((((hasDerivAt_pow 2 h).div_const 256).const_add ((1023 / 1024 * t) ^ 2)).sqrt
    hr.ne').const_add (1023 / 1024 * t) |>.div_const 2 |>.sqrt hs
  refine h1.congr_deriv ?_
  show _ = h / (1024 * √(heightSq t h) * _)
  have hs' : √(heightSq t h) ≠ 0 := (Real.sqrt_pos.2 (heightSq_pos hth)).ne'
  have hr' : √((1023 / 1024 * t) ^ 2 + h ^ 2 / 256) ≠ 0 := (Real.sqrt_pos.2 hr).ne'
  simp only [heightSq] at hs' ⊢
  push_cast
  field_simp
  ring

theorem heightDeriv_bound {t h : ℝ} (hh : 0 ≤ h) (hth : 0 < h ∨ 0 < t) :
    h * heightDeriv t h ^ 2 ≤ 1 / 64 := by
  have hr := radicand_pos hth
  set D := √((1023 / 1024 * t) ^ 2 + h ^ 2 / 256) with hD
  have hD2 : D ^ 2 = (1023 / 1024 * t) ^ 2 + h ^ 2 / 256 := Real.sq_sqrt hr.le
  have hD0 : 0 < D := Real.sqrt_pos.2 hr
  have hs := heightSq_pos hth
  have hd : h / 16 ≤ D := by nlinarith [sq_nonneg (1023 / 1024 * t)]
  have hk : D - 1023 / 1024 * t ≤ 2 * D := by
    have : |1023 / 1024 * t| ≤ D := Real.abs_le_sqrt (le_add_of_nonneg_right (by positivity))
    linarith [neg_abs_le (1023 / 1024 * t)]
  have he : h ^ 3 / (heightSq t h * (1024 * D) ^ 2) =
      h * (D - 1023 / 1024 * t) / (2048 * D ^ 2) := by
    have hkey : heightSq t h * (D - 1023 / 1024 * t) = h ^ 2 / 512 := by
      simp only [heightSq, ← hD]
      linear_combination hD2 / 2
    field_simp
    linear_combination -1048576 * h * hkey
  calc h * heightDeriv t h ^ 2 = h ^ 3 / (heightSq t h * (1024 * D) ^ 2) := by
        rw [heightDeriv, ← hD, div_pow, mul_pow, mul_pow, sq_height]
        ring
    _ = _ := he
    _ ≤ h * (2 * D) / (2048 * D ^ 2) := by
        gcongr
    _ = h / (1024 * D) := by field_simp; ring
    _ ≤ 1 / 64 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith

/-- On the ball, the quantity that makes the coordinates injective is positive. -/
theorem slope_pos {c h v : ℝ} (hc : c ≤ 1) (hh : 0 ≤ h) (hlt : h < c) (hv : v ^ 2 ≤ h)
    (hth : 0 < h ∨ 0 < c - 3 / 4) :
    0 < h + v * height (c - 3 / 4) h + (c - h) * (1 + 2 * v * heightDeriv (c - 3 / 4) h) := by
  set σ := height (c - 3 / 4) h
  set d := heightDeriv (c - 3 / 4) h
  have hσ : σ ^ 2 ≤ c / 4 + h / 32 := by
    rw [sq_height]
    refine (heightSq_le hh).trans (add_le_add_left ?_ _)
    exact max_le (by linarith) (by linarith)
  have hd : h * d ^ 2 ≤ 1 / 64 := heightDeriv_bound hh hth
  have hvd : (v * d) ^ 2 ≤ 1 / 64 := by nlinarith [mul_le_mul_of_nonneg_right hv (sq_nonneg d)]
  have hvd' : -(1 / 8) ≤ v * d := by nlinarith
  nlinarith [sq_nonneg (v + 2 * σ), mul_le_mul_of_nonneg_left hvd' (sub_pos.2 hlt).le]

theorem sqWidth_le (x : EuclideanSpace ℝ (Fin 4)) : sqWidth x ≤ 1 := by
  unfold sqWidth; nlinarith

theorem sqFibre_nonneg (x : EuclideanSpace ℝ (Fin 4)) : 0 ≤ sqFibre x := by
  unfold sqFibre; positivity

theorem sqWidth_pos {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ carvedBall) : 0 < sqWidth x :=
  (sqFibre_nonneg x).trans_lt hx.1

/-- The height is smooth at every point of the carved ball. -/
theorem pos_or_of_mem {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ carvedBall) :
    0 < sqFibre x ∨ 0 < sqWidth x - 3 / 4 := by
  by_contra h
  simp only [not_or, not_lt] at h
  have hf : sqFibre x = 0 := le_antisymm h.1 (sqFibre_nonneg x)
  have h2 : x 2 = 0 ∧ x 3 = 0 := by
    unfold sqFibre at hf
    constructor <;> nlinarith
  refine hx.2 ⟨h2.1, ?_⟩
  rw [h2.2, zero_add, heightAt, hf, height, heightSq]
  simp [Real.sqrt_sq_eq_abs, abs_of_nonpos (show 1023 / 1024 * (sqWidth x - 3 / 4) ≤ 0 by linarith)]

theorem continuous_sqFibre : Continuous sqFibre := by unfold sqFibre; fun_prop

theorem continuous_sqWidth : Continuous sqWidth := by unfold sqWidth; fun_prop

theorem continuous_heightAt : Continuous heightAt := by
  unfold heightAt height heightSq sqWidth sqFibre
  fun_prop

theorem isOpen_carvedBall : IsOpen carvedBall :=
  (isOpen_lt continuous_sqFibre continuous_sqWidth).inter
    (((isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq ((by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 4) => x 3).add
        continuous_heightAt) continuous_const)).isOpen_compl)

theorem contDiffAt_heightAt {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ carvedBall) :
    ContDiffAt ℝ ∞ heightAt x := by
  have h := pos_or_of_mem hx
  have hq := heightSq_pos h
  have hr := radicand_pos h
  unfold heightAt height heightSq sqWidth sqFibre at *
  refine ContDiffAt.sqrt ?_ hq.ne'
  refine ContDiffAt.div_const (ContDiffAt.add (by fun_prop) (ContDiffAt.sqrt (by fun_prop) ?_)) _
  exact hr.ne'

theorem contDiffAt_coords {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ carvedBall) :
    ContDiffAt ℝ ∞ coords x := by
  have hσ := contDiffAt_heightAt hx
  have hc : ∀ i : Fin 4, ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 4) => y i) x :=
    fun i => by fun_prop
  have hmk : ∀ f g : EuclideanSpace ℝ (Fin 4) → ℝ, ContDiffAt ℝ ∞ f x → ContDiffAt ℝ ∞ g x →
      ContDiffAt ℝ ∞ (fun y => Complex.mk (f y) (g y)) x := fun f g hf hg => by
    exact (Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp x
      (hf.prodMk hg)).congr_of_eventuallyEq
      (.of_forall fun y => Complex.ext (by simp) (by simp))
  have hW : ContDiffAt ℝ ∞ sqWidth x := by unfold sqWidth; fun_prop
  have hF : ContDiffAt ℝ ∞ sqFibre x := by unfold sqFibre; fun_prop
  exact (((hW.sub hF).sqrt (sub_pos.2 hx.1).ne').inv
    (Real.sqrt_pos.2 (sub_pos.2 hx.1)).ne' |>.smul (hmk _ _ (hc 2) ((hc 3).add hσ))).prodMk
      (((hW.sqrt (sqWidth_pos hx).ne').inv (Real.sqrt_pos.2 (sqWidth_pos hx)).ne').smul
        (hmk _ _ (hc 0) (hc 1)))

/-- The first two coordinates, recovered from the second complex coordinate. -/
def plane (z : ℂ) : ℂ := (√(1 + Complex.normSq z))⁻¹ • z

theorem plane_coords {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ carvedBall) :
    plane (coords x).2 = Complex.mk (x 0) (x 1) := by
  have hc := sqWidth_pos hx
  have hn : 1 + Complex.normSq (coords x).2 = (sqWidth x)⁻¹ := by
    simp [coords, Complex.normSq_apply]
    field_simp
    rw [Real.sq_sqrt hc.le]
    unfold sqWidth
    ring
  rw [plane, hn, Real.sqrt_inv, inv_inv, coords, smul_smul,
    mul_inv_cancel₀ (Real.sqrt_pos.2 hc).ne', one_smul]

theorem coords_fst_ne_zero {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ carvedBall) :
    (coords x).1 ≠ 0 := fun h => by
  have hl := Real.sqrt_pos.2 (sub_pos.2 hx.1)
  rw [coords, smul_eq_zero] at h
  obtain h | h := h
  · exact hl.ne' (inv_eq_zero.1 h)
  · exact hx.2 ⟨congrArg Complex.re h, congrArg Complex.im h⟩

/-- The function of `h` whose zero gives the preimage of `w` over fixed first coordinates. -/
def gap (c : ℝ) (w : ℂ) (h : ℝ) : ℝ :=
  (w.re * √(c - h)) ^ 2 + (w.im * √(c - h) - height (c - 3 / 4) h) ^ 2 - h

theorem exists_gap_deriv_neg {c h : ℝ} {w : ℂ} (hc : c ≤ 1) (hh : 0 ≤ h) (hlt : h < c)
    (hth : 0 < h ∨ 0 < c - 3 / 4) (hz : gap c w h = 0) :
    ∃ d, d < 0 ∧ HasDerivAt (gap c w) d h := by
  have hl : 0 < c - h := sub_pos.2 hlt
  have hL : HasDerivAt (fun h => √(c - h)) (-1 / (2 * √(c - h))) h :=
    ((hasDerivAt_id h).const_sub c).sqrt hl.ne'
  refine ⟨_, ?_, (((hL.const_mul w.re).pow 2).add
    (((hL.const_mul w.im).sub (hasDerivAt_height hth)).pow 2)).sub (hasDerivAt_id h)⟩
  set L := √(c - h) with hLdef
  have hLp : 0 < L := Real.sqrt_pos.2 hl
  have hL2 : L ^ 2 = c - h := Real.sq_sqrt hl.le
  set v := w.im * L - height (c - 3 / 4) h with hv
  have hz' : (w.re * L) ^ 2 + v ^ 2 = h := sub_eq_zero.1 hz
  have hq := slope_pos (v := v) hc hh hlt (by nlinarith) hth
  set σ := height (c - 3 / 4) h
  set d := heightDeriv (c - 3 / 4) h
  have key : L ^ 2 * ((2 : ℕ) * (w.re * L) ^ (2 - 1) * (w.re * (-1 / (2 * L))) +
      (2 : ℕ) * v ^ (2 - 1) * (w.im * (-1 / (2 * L)) - d) - 1) =
      -(h + v * σ + (c - h) * (1 + 2 * v * d)) := by
    rw [← hL2, ← hz']
    push_cast
    field_simp
    rw [hv]
    ring
  simp only [Pi.sub_apply, ← hLdef]
  nlinarith [pow_pos hLp 2]

theorem coords_injOn : InjOn coords carvedBall := by
  intro x hx y hy he
  have hp := plane_coords hx
  rw [he, plane_coords hy] at hp
  have h0 : y 0 = x 0 := congrArg Complex.re hp
  have h1 : y 1 = x 1 := congrArg Complex.im hp
  have hc : sqWidth y = sqWidth x := by simp [sqWidth, h0, h1]
  have split : ∀ u ∈ carvedBall, u 2 = (coords u).1.re * √(sqWidth u - sqFibre u) ∧
      u 3 = (coords u).1.im * √(sqWidth u - sqFibre u) -
        height (sqWidth u - 3 / 4) (sqFibre u) := by
    intro u hu
    have hl := Real.sqrt_pos.2 (sub_pos.2 hu.1)
    constructor <;> simp [coords, heightAt] <;> field_simp
    ring
  have root : ∀ u ∈ carvedBall, gap (sqWidth u) (coords u).1 (sqFibre u) = 0 := by
    intro u hu
    obtain ⟨e2, e3⟩ := split u hu
    rw [gap, ← e2, ← e3, sub_eq_zero]
    rfl
  set w := (coords x).1 with hw
  set c := sqWidth x with hcdef
  have rx : gap c w (sqFibre x) = 0 := root x hx
  have ry : gap c w (sqFibre y) = 0 := by
    have h := root y hy
    rwa [hc, ← he] at h
  have hcont : Continuous (gap c w) := by unfold gap height heightSq; fun_prop
  have key : ∀ a b : EuclideanSpace ℝ (Fin 4), a ∈ carvedBall → sqWidth a = c →
      gap c w (sqFibre a) = 0 → gap c w (sqFibre b) = 0 → sqFibre b < c →
      sqFibre a ≤ sqFibre b → sqFibre a = sqFibre b := by
    intro a b ha hca hga hgb hb hab
    refine eq_of_zero_of_deriv_neg hab hga hgb hcont.continuousOn fun h ⟨ha', hb'⟩ hz =>
      exists_gap_deriv_neg (hcdef ▸ sqWidth_le x) ((sqFibre_nonneg a).trans ha')
        (hb'.trans_lt hb) ?_ hz
    exact (pos_or_of_mem ha).imp (fun h' => h'.trans_le ha') (fun h' => hca ▸ h')
  have hF : sqFibre x = sqFibre y := by
    rcases le_total (sqFibre x) (sqFibre y) with h | h
    · exact key x y hx rfl rx ry (hc ▸ hy.1) h
    · exact (key y x hy hc ry rx hx.1 h).symm
  obtain ⟨ex2, ex3⟩ := split x hx
  obtain ⟨ey2, ey3⟩ := split y hy
  ext i
  fin_cases i
  · exact h0.symm
  · exact h1.symm
  · show x 2 = y 2
    rw [ex2, ey2, hc, hF, he]
  · show x 3 = y 3
    rw [ex3, ey3, hc, hF, he]

/-- The coordinates have injective differential. -/
theorem injective_fderiv_coords {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ carvedBall) :
    Function.Injective (fderiv ℝ coords x) := by
  refine (injective_iff_map_eq_zero _).2 fun d hd => ?_
  have hD := ((contDiffAt_coords hx).differentiableAt (by simp)).hasFDerivAt
  have hline : ∀ i : Fin 4, HasDerivAt (fun s : ℝ => (x + s • d) i) (d i) 0 := fun i => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (d i)).const_add (x i)
  have hγ : HasDerivAt (fun s : ℝ => x + s • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
  have hC : HasDerivAt (fun s : ℝ => coords (x + s • d)) 0 0 := by
    have := hD.comp_hasDerivAt_of_eq (0 : ℝ) hγ (by simp)
    rwa [hd] at this
  have hin : ∀ᶠ s in 𝓝 (0 : ℝ), x + s • d ∈ carvedBall :=
    hγ.continuousAt.preimage_mem_nhds (isOpen_carvedBall.mem_nhds (by simpa using hx))
  have hG : DifferentiableAt ℝ plane (coords x).2 := by
    have hn : ContDiff ℝ ∞ fun z : ℂ => Complex.normSq z := by
      simp only [Complex.normSq_eq_norm_sq]
      exact contDiff_norm_sq ℝ
    have hp : 0 < 1 + Complex.normSq (coords x).2 := by
      linarith [Complex.normSq_nonneg (coords x).2]
    exact ((((contDiffAt_const.add hn.contDiffAt).sqrt hp.ne').inv
      (Real.sqrt_pos.2 hp).ne').smul contDiffAt_id).differentiableAt (by simp)
  have hpl : HasDerivAt (fun s : ℝ => Complex.mk ((x + s • d) 0) ((x + s • d) 1)) 0 0 := by
    have h2 : HasDerivAt (fun s : ℝ => (coords (x + s • d)).2) 0 0 :=
      (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hC |>.congr_deriv
        (by simp)
    have := hG.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h2 (by simp)
    rw [map_zero] at this
    exact this.congr_of_eventuallyEq (hin.mono fun s hs => (plane_coords hs).symm)
  have d0 : d 0 = 0 := ((hline 0).unique
    ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hpl).congr_deriv (map_zero _)))
  have d1 : d 1 = 0 := ((hline 1).unique
    ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hpl).congr_deriv (map_zero _)))
  have hW : ∀ s : ℝ, sqWidth (x + s • d) = sqWidth x := fun s => by simp [sqWidth, d0, d1]
  have h1 : HasDerivAt (fun s : ℝ => (coords (x + s • d)).1) 0 0 :=
    (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hC |>.congr_deriv
      (by simp)
  have hp := pos_or_of_mem hx
  have hl : 0 < sqWidth x - sqFibre x := sub_pos.2 hx.1
  have hF : HasDerivAt (fun s : ℝ => sqFibre (x + s • d)) (2 * (x 2 * d 2 + x 3 * d 3)) 0 := by
    refine (((hline 2).pow 2).add ((hline 3).pow 2)).congr_deriv ?_
    simp
    ring
  have hσ := (hasDerivAt_height hp).comp_of_eq (0 : ℝ) hF (by simp)
  have hL := (hF.const_sub (sqWidth x)).sqrt (by simpa using hl.ne')
  have e2 : (fun s : ℝ => (x + s • d) 2) =ᶠ[𝓝 0] fun s =>
      Complex.reCLM (coords (x + s • d)).1 * √(sqWidth x - sqFibre (x + s • d)) := by
    filter_upwards [hin] with s hs
    have := Real.sqrt_pos.2 (sub_pos.2 hs.1)
    rw [hW] at this
    simp [coords, hW]
    field_simp
  have e3 : (fun s : ℝ => (x + s • d) 3) =ᶠ[𝓝 0] fun s =>
      Complex.imCLM (coords (x + s • d)).1 * √(sqWidth x - sqFibre (x + s • d)) -
        height (sqWidth x - 3 / 4) (sqFibre (x + s • d)) := by
    filter_upwards [hin] with s hs
    have := Real.sqrt_pos.2 (sub_pos.2 hs.1)
    rw [hW] at this
    simp [coords, heightAt, hW]
    field_simp
    ring
  have r2 := (hline 2).unique (((Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1).mul
    hL).congr_of_eventuallyEq e2)
  have r3 := (hline 3).unique ((((Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1).mul
    hL).sub hσ).congr_of_eventuallyEq e3)
  simp only [map_zero, zero_mul, zero_add, zero_smul, add_zero, Function.comp_apply] at r2 r3
  set L := √(sqWidth x - sqFibre x) with hLdef
  have hLp : 0 < L := Real.sqrt_pos.2 hl
  have hL2 : L ^ 2 = sqWidth x - sqFibre x := Real.sq_sqrt hl.le
  set g := heightDeriv (sqWidth x - 3 / 4) (sqFibre x) with hg
  set m := x 2 * d 2 + x 3 * d 3 with hm
  simp [coords, ← hLdef, heightAt] at r2 r3
  have q2 : d 2 * L ^ 2 = -(x 2 * m) := by rw [r2]; field_simp
  have q3 : d 3 * L ^ 2 = -((x 3 + height (sqWidth x - 3 / 4) (sqFibre x)) * m) -
      2 * g * m * L ^ 2 := by
    rw [r3]; field_simp
  have hQ := slope_pos (v := x 3) (sqWidth_le x) (sqFibre_nonneg x) hx.1
    (by unfold sqFibre; nlinarith) hp
  have hm0 : m = 0 := by
    refine (mul_eq_zero.1 (show m * (sqFibre x + x 3 * height (sqWidth x - 3 / 4) (sqFibre x) +
      (sqWidth x - sqFibre x) * (1 + 2 * x 3 * g)) = 0 from ?_)).resolve_right hQ.ne'
    have hsum : m * L ^ 2 = x 2 * (d 2 * L ^ 2) + x 3 * (d 3 * L ^ 2) := by rw [hm]; ring
    rw [q2, q3] at hsum
    rw [← hL2]
    have hs : sqFibre x = x 2 ^ 2 + x 3 ^ 2 := rfl
    linear_combination hsum + m * hs
  rw [hm0] at q2 q3
  simp [hLp.ne'] at q2 q3
  ext i
  fin_cases i
  exacts [d0, d1, q2, q3]

/-- The first two coordinates over a point `z`. -/
theorem exists_coords_eq {w z : ℂ} (hw : w ≠ 0) : ∃ x ∈ carvedBall, coords x = (w, z) := by
  have hn := Complex.normSq_nonneg z
  set c := (1 + Complex.normSq z)⁻¹ with hc
  have hc0 : 0 < c := by rw [hc]; positivity
  have hc1 : c ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hlast : gap c w c < 0 := by
    simp only [gap, sub_self, Real.sqrt_zero, mul_zero, zero_sub]
    rw [neg_sq, sq_height]
    have := heightSq_le (t := c - 3 / 4) hc0.le
    have : max (c - 3 / 4) 0 ≤ c / 2 := max_le (by linarith) (by linarith)
    nlinarith
  have hfirst : 0 ≤ gap c w 0 := by simp only [gap, sub_zero]; positivity
  obtain ⟨h, ⟨hh0, hhc⟩, hgh⟩ := intermediate_value_Icc' hc0.le
    (show Continuous (gap c w) by unfold gap height heightSq; fun_prop).continuousOn
    ⟨hlast.le, hfirst⟩
  have hhc : h < c := hhc.lt_of_ne fun e => hlast.ne (e ▸ hgh)
  set L := √(c - h) with hL
  have hLp : 0 < L := Real.sqrt_pos.2 (sub_pos.2 hhc)
  set σ := height (c - 3 / 4) h with hσ
  have hfib : (w.re * L) ^ 2 + (w.im * L - σ) ^ 2 = h := sub_eq_zero.1 hgh
  let x : EuclideanSpace ℝ (Fin 4) := !₂[√c * z.re, √c * z.im, w.re * L, w.im * L - σ]
  have hW : sqWidth x = c := by
    have h2 := Real.sq_sqrt hc0.le
    simp [sqWidth, x, mul_pow, h2]
    rw [hc]
    field_simp
    simp [Complex.normSq_apply]
    ring
  have hF : sqFibre x = h := by simpa [sqFibre, x] using hfib
  have hA : heightAt x = σ := by rw [heightAt, hW, hF]
  refine ⟨x, ⟨by rw [hW, hF]; exact hhc, fun ⟨e2, e3⟩ => hw ?_⟩, ?_⟩
  · rw [hA] at e3
    simp [x, hLp.ne'] at e2 e3
    exact Complex.ext e2 e3
  · have hcs := (Real.sqrt_pos.2 hc0).ne'
    rw [coords, hW, hF, hA, ← hL]
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [x] <;> field_simp

theorem image_coords : coords '' carvedBall = {p : ℂ × ℂ | p.1 ≠ 0} :=
  Subset.antisymm (image_subset_iff.2 fun _ hx => coords_fst_ne_zero hx) fun _ hp => by
    obtain ⟨x, hx, e⟩ := exists_coords_eq hp
    exact ⟨x, hx, e⟩

theorem bijective_mfderiv_coords {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ carvedBall) :
    Function.Bijective (mfderiv (𝓡 4) 𝓘(ℝ, ℂ × ℂ) coords x) := by
  rw [mfderiv_eq_fderiv]
  exact ⟨injective_fderiv_coords hx, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ coords x).toLinearMap) (by simp [Complex.finrank_real_complex])).1
      (injective_fderiv_coords hx)⟩

theorem isLocalDiffeomorphAt_coords {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ carvedBall) :
    IsLocalDiffeomorphAt (𝓡 4) 𝓘(ℝ, ℂ × ℂ) ∞ coords x := by
  refine isLocalDiffeomorphAt_of_injOn isOpen_carvedBall
    (fun y hy => (contDiffAt_coords hy).contMDiffAt.contMDiffWithinAt) coords_injOn
    (fun y hy => bijective_mfderiv_coords hy) hx

theorem isPreconnected_carvedBall : IsPreconnected carvedBall := by
  have hP : IsPreconnected {p : ℂ × ℂ | p.1 ≠ 0} := by
    rw [show {p : ℂ × ℂ | p.1 ≠ 0} = range (Prod.map Complex.exp id) by
      ext p; simp [Complex.range_exp, Set.range_prodMap]]
    exact isPreconnected_range (Complex.continuous_exp.prodMap continuous_id)
  rw [← coords_injOn.invFunOn_image subset_rfl, image_coords]
  refine hP.image _ fun p hp => ?_
  rw [← image_coords] at hp
  obtain ⟨y, hy, rfl⟩ := hp
  exact ((map_nhds_and_contMDiffAt_invFunOn (I := 𝓡 4) (J := 𝓘(ℝ, ℂ × ℂ)) isOpen_carvedBall
    (fun z hz => (contDiffAt_coords hz).contMDiffAt.contMDiffWithinAt) coords_injOn hy
    (bijective_mfderiv_coords hy)).2
      ).continuousAt.continuousWithinAt

/-- The carved ball is the open ball less the pushed flat disc. -/
theorem dottedBall_eq :
    (Link.unlink 1).dottedBall Finset.univ (fun _ => SampleDiscs.flatDisc) = carvedBall := by
  have hball : ∀ x : EuclideanSpace ℝ (Fin 4), ‖x‖ < 1 ↔ sqFibre x < sqWidth x := fun x => by
    rw [← sq_lt_one_iff₀ (norm_nonneg x), EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_four, sqFibre, sqWidth]
    constructor <;> intro h <;> linarith
  have hcurve : ∀ θ : ℝ, (toSphereThree (HopfPair.horizontalCircle θ)).1 =
      !₂[Real.cos (2 * Real.pi * θ), Real.sin (2 * Real.pi * θ), 0, 0] := fun θ => by
    have h : sqLength (HopfPair.horizontalCircle θ) = 1 := by
      simp [sqLength, HopfPair.horizontalCircle, Real.cos_sq_add_sin_sq]
    ext i
    fin_cases i <;> simp [toSphereThree, SphereThree.mk', h] <;>
      simp [HopfPair.horizontalCircle] <;> ring
  ext x
  refine ⟨fun hx => ⟨(hball x).1 (mem_ball_zero_iff.1 hx.1), fun ⟨e2, e3⟩ => hx.2 ?_⟩,
    fun hx => ⟨mem_ball_zero_iff.2 ((hball x).2 hx.1), fun hP => hx.2 ?_⟩⟩
  · have hlt := (mem_ball_zero_iff.1 hx.1)
    have hsq : height (sqWidth x - 3 / 4) (sqFibre x) ^ 2 = x 3 ^ 2 := by
      have : heightAt x = -x 3 := by linarith
      rw [← heightAt, this, neg_sq]
    have hF : sqFibre x = x 3 ^ 2 := by simp [sqFibre, e2]
    have hx3 : x 3 ≤ 0 := by
      have e3' : x 3 + height (sqWidth x - 3 / 4) (sqFibre x) = 0 := e3
      linarith [height_nonneg (sqWidth x - 3 / 4) (sqFibre x)]
    rw [sq_height, heightSq, hF] at hsq
    set t := sqWidth x - 3 / 4 with ht
    have hr := Real.sq_sqrt
      (show (0 : ℝ) ≤ (1023 / 1024 * t) ^ 2 + (x 3 ^ 2) ^ 2 / 256 by positivity)
    have hr0 := Real.sqrt_nonneg ((1023 / 1024 * t) ^ 2 + (x 3 ^ 2) ^ 2 / 256)
    have hroot : x 3 ^ 2 * (x 3 ^ 2 - t) = 0 := by
      rw [show √((1023 / 1024 * t) ^ 2 + (x 3 ^ 2) ^ 2 / 256) =
        2 * x 3 ^ 2 - 1023 / 1024 * t by linarith] at hr
      linear_combination 256 / 1023 * hr
    rcases eq_or_ne (x 3) 0 with h3 | h3
    · have htn : t ≤ 0 := by
        rw [h3] at hsq
        norm_num [Real.sqrt_sq_eq_abs] at hsq
        linarith [abs_nonneg t]
      refine Or.inl ⟨⟨0, Nat.zero_lt_one⟩, Finset.mem_univ _, ?_⟩
      rw [CircleSurgery.curve_unlink_one]
      set a : ℂ := ⟨x 0, x 1⟩ with ha
      have hn : ‖a‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ha, Complex.normSq_mk]; ring
      have hnx : ‖a‖ = ‖x‖ := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hn, EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_four, e2, h3]
      have hhalf : 1 / 2 ≤ ‖a‖ := by
        rw [ht, sqWidth, ← hn] at htn
        nlinarith [norm_nonneg a]
      have ha0 : a ≠ 0 := norm_pos_iff.1 (by linarith)
      refine ⟨a.arg / (2 * Real.pi), ‖a‖, ⟨hhalf, by linarith⟩, ?_⟩
      have hr : ∀ θ : ℝ, 2 * Real.pi * (θ / (2 * Real.pi)) = θ := fun θ => by field_simp
      rw [hcurve]
      ext i
      fin_cases i <;> simp [hr, e2, h3, Complex.cos_arg ha0, Complex.sin_arg] <;>
        field_simp [norm_ne_zero_iff.2 ha0] <;> simp [ha]
    · have hxt : x 3 ^ 2 = t := sub_eq_zero.1 ((mul_eq_zero.1 hroot).resolve_left
        (pow_ne_zero 2 h3))
      rw [ht, sqWidth] at hxt
      have hden : 0 < 1 / 2 - x 3 := by linarith
      set z : ℂ := ⟨x 0 / (1 / 2 - x 3), x 1 / (1 / 2 - x 3)⟩ with hz
      have hn : (x 0 / (1 / 2 - x 3)) ^ 2 + (x 1 / (1 / 2 - x 3)) ^ 2 =
          (1 / 2 + x 3) / (1 / 2 - x 3) := by
        rw [div_pow, div_pow, ← add_div, div_eq_div_iff (pow_ne_zero 2 hden.ne') hden.ne']
        linear_combination (1 / 2 - x 3) * hxt
      refine Or.inr ⟨⟨0, Nat.zero_lt_one⟩, Finset.mem_univ _, z, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, Complex.norm_def, Complex.normSq_apply, Real.sqrt_le_one]
        rw [hz, ← sq, ← sq, hn, div_le_one hden]
        linarith
      · have hne : 1 - 2 * x 3 ≠ 0 := by linarith
        have hne' : 1 - x 3 * 2 ≠ 0 := by linarith
        have hl : sqLength (SampleDiscs.flatDisc z) = (1 / 2 + x 3) / (1 / 2 - x 3) := by
          rw [← hn]; simp [sqLength, SampleDiscs.flatDisc, hz]
        ext i
        have hl1 : sqLength (SampleDiscs.flatDisc z) + 1 = (1 / 2 - x 3)⁻¹ := by
          rw [hl]; field_simp; ring
        have hl2 : sqLength (SampleDiscs.flatDisc z) - 1 = 2 * x 3 / (1 / 2 - x 3) := by
          rw [hl]; field_simp; ring
        fin_cases i <;> simp [toSphereThree, SphereThree.mk', hl1, hl2] <;>
          (try simp [SampleDiscs.flatDisc, hz, e2]) <;> field_simp
  · have hval : ∀ u : EuclideanSpace ℝ (Fin 4), u 2 = 0 → u 3 ≤ 0 →
        (u 3 = 0 ∧ sqWidth u - 3 / 4 ≤ 0 ∨ sqWidth u - 3 / 4 = u 3 ^ 2) →
        u 3 + heightAt u = 0 := by
      intro u h2 h3 hc
      have hF : sqFibre u = u 3 ^ 2 := by simp [sqFibre, h2]
      rw [heightAt, height, heightSq, hF]
      rcases hc with ⟨h30, ht⟩ | ht
      · rw [h30]
        simp [Real.sqrt_sq_eq_abs,
          abs_of_nonpos (show 1023 / 1024 * (sqWidth u - 3 / 4) ≤ 0 by linarith)]
      · rw [ht, show (1023 / 1024 * u 3 ^ 2) ^ 2 + (u 3 ^ 2) ^ 2 / 256 =
          (1025 / 1024 * u 3 ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity),
          show (1023 / 1024 * u 3 ^ 2 + 1025 / 1024 * u 3 ^ 2) / 2 = (-u 3) ^ 2 by ring,
          Real.sqrt_sq (by linarith)]
        ring
    rcases hP with ⟨i, -, θ, s, hs, hxs⟩ | ⟨i, -, z, hz, hxs⟩
    · obtain rfl : i = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim (α := Fin 1) _ _
      rw [CircleSurgery.curve_unlink_one] at hxs
      have c := fun j : Fin 4 => congrArg (fun u : EuclideanSpace ℝ (Fin 4) => u j) hxs
      have c0 := c 0
      have c1 := c 1
      have c2 := c 2
      have c3 := c 3
      simp [hcurve] at c0 c1 c2 c3
      refine ⟨c2, hval x c2 c3.le (Or.inl ⟨c3, ?_⟩)⟩
      have hsum : (s * Real.cos (2 * Real.pi * θ)) ^ 2 + (s * Real.sin (2 * Real.pi * θ)) ^ 2 =
          s ^ 2 := by
        linear_combination s ^ 2 * Real.cos_sq_add_sin_sq (2 * Real.pi * θ)
      rw [sqWidth, c0, c1, hsum]
      nlinarith [hs.1]
    · rw [mem_closedBall_zero_iff, Complex.norm_def, Real.sqrt_le_one, Complex.normSq_apply] at hz
      have c := fun j : Fin 4 => congrArg (fun u : EuclideanSpace ℝ (Fin 4) => u j) hxs
      have c0 := c 0
      have c1 := c 1
      have c2 := c 2
      have c3 := c 3
      simp [toSphereThree, SphereThree.mk', sqLength, SampleDiscs.flatDisc] at c0 c1 c2 c3
      have hp : 0 < z.re ^ 2 + z.im ^ 2 + 1 := by positivity
      refine ⟨c2, hval x c2 ?_ (Or.inr ?_)⟩
      · rw [c3]
        have : (z.re ^ 2 + z.im ^ 2 - 1) / (z.re ^ 2 + z.im ^ 2 + 1) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by nlinarith) hp.le
        linarith
      · rw [sqWidth, c0, c1, c3]
        field_simp
        ring

end Canon.DottedUnknot

end
