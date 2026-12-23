/-
Maximum principles on periodic slabs of three-space, with the derivatives along the axes.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.Model

/-!
# Maximum principles on periodic slabs

A continuous function with two periodic directions has a greatest value on every slab across the
third.  Where that is taken inside, its derivatives along the axes vanish and the second ones are
not positive.  So a non-negative function `G` is bounded at the middle of a slab of width two by a
bound of a function `W` when `Δ G` is bounded below by `G` and `Δ W` by `2 G` (Bernstein).

## Main definitions and results

* `SeibergWitten.Cylinder.axisDeriv`: the derivative along an axis, with its rules.
* `SeibergWitten.Cylinder.axisDeriv_of_isLocalMax`: the derivatives at a maximum.
* `SeibergWitten.Cylinder.exists_isMaxOn_slab`: maxima on slabs.
* `SeibergWitten.Cylinder.le_of_bernstein`: the interior bound.
-/

open scoped Topology ContDiff
open Set Filter

noncomputable section

namespace SeibergWitten.Cylinder

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The derivative along the `k`-th axis. -/
def axisDeriv (k : Fin 3) (f : (Fin 3 → ℝ) → W) (y : Fin 3 → ℝ) : W :=
  fderiv ℝ f y (coordVec k)

/-- It is the derivative along the line. -/
theorem hasDerivAt_axis {f : (Fin 3 → ℝ) → W} (hf : Differentiable ℝ f) (y : Fin 3 → ℝ)
    (k : Fin 3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (y + s • coordVec k)) (axisDeriv k f (y + t • coordVec k)) t := by
  have := (hf (y + t • coordVec k)).hasFDerivAt.comp_hasDerivAt t
    (((hasDerivAt_id t).smul_const (coordVec k)).const_add y)
  simpa [Function.comp_def, axisDeriv] using this

/-- It depends on the function near the point only. -/
theorem axisDeriv_congr {f g : (Fin 3 → ℝ) → W} {y : Fin 3 → ℝ} (h : f =ᶠ[𝓝 y] g) (k : Fin 3) :
    axisDeriv k f y = axisDeriv k g y := by
  rw [axisDeriv, axisDeriv, h.fderiv_eq]

/-- It loses one degree of differentiability. -/
theorem contDiff_axisDeriv {m n : WithTop ℕ∞} {f : (Fin 3 → ℝ) → W} (hf : ContDiff ℝ n f)
    (hmn : m + 1 ≤ n) (k : Fin 3) : ContDiff ℝ m (axisDeriv k f) :=
  (hf.fderiv_right hmn).clm_apply contDiff_const

/-- It commutes with translations. -/
theorem axisDeriv_add_right (k : Fin 3) (f : (Fin 3 → ℝ) → W) (l y : Fin 3 → ℝ) :
    axisDeriv k (fun x => f (x + l)) y = axisDeriv k f (y + l) := by
  rw [axisDeriv, axisDeriv, fderiv_comp_add_right]

/-- Of a sum. -/
theorem axisDeriv_add {f g : (Fin 3 → ℝ) → W} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (k : Fin 3) :
    axisDeriv k (fun y => f y + g y) = fun y => axisDeriv k f y + axisDeriv k g y := by
  funext y
  simp [axisDeriv, fderiv_fun_add (hf y) (hg y)]

/-- Of a constant. -/
theorem axisDeriv_const (k : Fin 3) (c : W) :
    axisDeriv k (fun _ : Fin 3 → ℝ => c) = fun _ => 0 := by
  funext y
  simp [axisDeriv]

/-- Of a product. -/
theorem axisDeriv_mul {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
    {f g : (Fin 3 → ℝ) → A} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (k : Fin 3) :
    axisDeriv k (fun y => f y * g y) = fun y => axisDeriv k f y * g y + f y * axisDeriv k g y := by
  funext y
  simp [axisDeriv, fderiv_fun_mul (hf y) (hg y), add_comm, mul_comm]

/-- Second derivatives along two axes commute. -/
theorem axisDeriv_comm {f : (Fin 3 → ℝ) → W} (hf : ContDiff ℝ 2 f) (k l : Fin 3)
    (y : Fin 3 → ℝ) : axisDeriv k (axisDeriv l f) y = axisDeriv l (axisDeriv k f) y := by
  have hD : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h1 : ∀ u v : Fin 3 → ℝ,
      fderiv ℝ (fun z => fderiv ℝ f z u) y v = fderiv ℝ (fderiv ℝ f) y v u := fun u v => by
    rw [fderiv_clm_apply (hD y) (differentiableAt_const u)]
    simp
  show fderiv ℝ (fun z => fderiv ℝ f z (coordVec l)) y (coordVec k) =
    fderiv ℝ (fun z => fderiv ℝ f z (coordVec k)) y (coordVec l)
  rw [h1, h1]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

/-- Along an axis line a function changes at most by the bound of its derivative. -/
theorem norm_sub_le_axis {f : (Fin 3 → ℝ) → W} (hf : Differentiable ℝ f) {D : ℝ}
    {y : Fin 3 → ℝ} {k : Fin 3} (hD : ∀ t : ℝ, ‖axisDeriv k f (y + t • coordVec k)‖ ≤ D) (s : ℝ) :
    ‖f (y + s • coordVec k) - f y‖ ≤ D * |s| := by
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hasDerivAt_axis hf y k t).hasDerivWithinAt) (fun t _ => hD t)
    (mem_univ (0 : ℝ)) (mem_univ s)
  simpa using h

/-- At a local maximum the derivatives along an axis vanish, resp. are not positive. -/
theorem axisDeriv_of_isLocalMax {f : (Fin 3 → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) {p : Fin 3 → ℝ}
    (hp : IsLocalMax f p) (k : Fin 3) :
    axisDeriv k f p = 0 ∧ axisDeriv k (axisDeriv k f) p ≤ 0 := by
  refine ⟨by simp [axisDeriv, hp.fderiv_eq_zero], not_lt.1 fun hpos => ?_⟩
  have hd : Differentiable ℝ (axisDeriv k f) :=
    (contDiff_axisDeriv (m := 1) hf (by norm_num) k).differentiable (by norm_num)
  refine not_isLocalMax_of_pos (h' := fun t => axisDeriv k f (p + t • coordVec k))
    (hasDerivAt_axis (hf.differentiable (by norm_num)) p k)
    (by simpa using hasDerivAt_axis hd p k 0) hpos ?_
  have hc : ContinuousAt (fun s : ℝ => p + s • coordVec k) 0 := by fun_prop
  exact IsLocalMax.comp_continuous (by simpa using hp) hc

variable {Lat : Set (Fin 3 → ℝ)} {R : ℝ}

/-- A function with two bounded periodic directions has a greatest value on a slab. -/
theorem exists_isMaxOn_slab
    (hbox : ∀ x : Fin 3 → ℝ, ∃ l ∈ Lat, |(x + l) 0| ≤ R ∧ |(x + l) 1| ≤ R ∧ l 2 = 0)
    {u : (Fin 3 → ℝ) → ℝ} {z₀ z₁ : ℝ} (hz : z₀ ≤ z₁)
    (hu : ContinuousOn u {x | x 2 ∈ Icc z₀ z₁})
    (hper : ∀ l ∈ Lat, l 2 = 0 → ∀ x : Fin 3 → ℝ, x 2 ∈ Icc z₀ z₁ → u (x + l) = u x) :
    ∃ p : Fin 3 → ℝ, p 2 ∈ Icc z₀ z₁ ∧ ∀ x : Fin 3 → ℝ, x 2 ∈ Icc z₀ z₁ → u x ≤ u p := by
  obtain ⟨l, -, h0, h1, -⟩ := hbox ![0, 0, z₀]
  have hR : 0 ≤ R := le_trans (abs_nonneg _) h0
  set K : Set (Fin 3 → ℝ) := Icc ![-R, -R, z₀] ![R, R, z₁]
  have hK : ∀ x, x ∈ K ↔ |x 0| ≤ R ∧ |x 1| ≤ R ∧ x 2 ∈ Icc z₀ z₁ := fun x => by
    simp only [K, mem_Icc, Pi.le_def, Fin.forall_fin_succ, abs_le]
    simp
    tauto
  have hsub : K ⊆ {x | x 2 ∈ Icc z₀ z₁} := fun x hx => ((hK x).1 hx).2.2
  obtain ⟨p, hp, hmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨![0, 0, z₀], (hK _).2 ⟨by simpa using hR, by simpa using hR, ⟨le_rfl, hz⟩⟩⟩
    (hu.mono hsub)
  refine ⟨p, hsub hp, fun x hx => ?_⟩
  obtain ⟨m, hm, hm0, hm1, hm2⟩ := hbox x
  have hmem : x + m ∈ K := (hK _).2 ⟨hm0, hm1, by simpa [hm2] using hx⟩
  rw [← hper m hm hm2 x hx]
  exact hmax hmem

/-- The coordinate along the line. -/
theorem axisDeriv_coord (k : Fin 3) :
    axisDeriv k (fun y : Fin 3 → ℝ => y 2) = fun _ => if k = 2 then 1 else 0 := by
  funext y
  show fderiv ℝ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) y (coordVec k) = _
  rw [ContinuousLinearMap.fderiv]
  simp [coordVec, Pi.single_apply, eq_comm]

/-- **The interior bound of Bernstein.** -/
theorem le_of_bernstein
    (hbox : ∀ x : Fin 3 → ℝ, ∃ l ∈ Lat, |(x + l) 0| ≤ R ∧ |(x + l) 1| ≤ R ∧ l 2 = 0)
    {G V H : (Fin 3 → ℝ) → ℝ} {z C S : ℝ} (hC : 0 ≤ C)
    (hG : ContDiff ℝ 2 G) (hV : ContDiff ℝ 2 V) (hG0 : ∀ y, 0 ≤ G y)
    (hper : ∀ l ∈ Lat, l 2 = 0 → ∀ y : Fin 3 → ℝ, y 2 ∈ Icc (z - 1) (z + 1) →
      G (y + l) = G y ∧ V (y + l) = V y)
    (hH : ∀ y : Fin 3 → ℝ, y 2 ∈ Ioo (z - 1) (z + 1) →
      0 ≤ H y ∧ axisDeriv 2 G y ^ 2 ≤ 4 * G y * H y ∧
      2 * (H y - C * G y - S) ≤ ∑ k, axisDeriv k (axisDeriv k G) y ∧
      2 * (G y - S) ≤ ∑ k, axisDeriv k (axisDeriv k V) y)
    (hV0 : ∀ y : Fin 3 → ℝ, y 2 ∈ Icc (z - 1) (z + 1) → 0 ≤ V y ∧ V y ≤ S)
    {x : Fin 3 → ℝ} (hx : x 2 = z) : G x ≤ (2 * C + 41) * S := by
  have hS : 0 ≤ S := (hV0 x ⟨by linarith, by linarith⟩).1.trans (hV0 x ⟨by linarith, by linarith⟩).2
  set K : ℝ := C + 20
  set χ : (Fin 3 → ℝ) → ℝ := fun y => 1 + -((y 2 + -z) * (y 2 + -z))
  set Φ : (Fin 3 → ℝ) → ℝ := fun y => χ y * χ y * G y + K * V y
  have hcoord : ContDiff ℝ 2 fun y : Fin 3 → ℝ => y 2 := by fun_prop
  have hχ : ContDiff ℝ 2 χ := by fun_prop
  have hΦ : ContDiff ℝ 2 Φ := ((hχ.mul hχ).mul hG).add (contDiff_const.mul hV)
  obtain ⟨p, hp, hmax⟩ := exists_isMaxOn_slab hbox (show z - 1 ≤ z + 1 by linarith)
    hΦ.continuous.continuousOn fun l hl hl2 y hy => by
      obtain ⟨e1, e2⟩ := hper l hl hl2 y hy
      simp [Φ, χ, hl2, e1, e2]
  obtain ⟨hVp0, hVp⟩ := hV0 p hp
  have hK0 : 0 ≤ K := by positivity
  have hKV : K * V p ≤ K * S := mul_le_mul_of_nonneg_left hVp hK0
  have hGx : G x ≤ Φ p := by
    have h := hmax x ⟨by linarith, by linarith⟩
    have hx0 : Φ x = G x + K * V x := by simp [Φ, χ, hx]
    nlinarith [(hV0 x ⟨by linarith, by linarith⟩).1, mul_nonneg hK0
      (hV0 x ⟨by linarith, by linarith⟩).1]
  refine hGx.trans ?_
  show χ p * χ p * G p + K * V p ≤ _
  by_cases hedge : p 2 = z - 1 ∨ p 2 = z + 1
  · have hχ0 : χ p = 0 := by
      rcases hedge with e | e <;> simp only [χ, e] <;> ring
    rw [hχ0]
    nlinarith
  simp only [not_or] at hedge
  have hpI : p 2 ∈ Ioo (z - 1) (z + 1) :=
    ⟨lt_of_le_of_ne hp.1 (Ne.symm hedge.1), lt_of_le_of_ne hp.2 hedge.2⟩
  obtain ⟨hH0, hG2, hΔG, hΔV⟩ := hH p hpI
  have hloc : IsLocalMax Φ p :=
    (((continuous_apply 2).continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hpI))).mono
      fun y hy => hmax y ⟨le_of_lt hy.1, le_of_lt hy.2⟩
  have hsum := Finset.sum_nonpos fun k (_ : k ∈ Finset.univ) =>
    (axisDeriv_of_isLocalMax hΦ hloc k).2
  have hd : ∀ {f : (Fin 3 → ℝ) → ℝ}, ContDiff ℝ 2 f → Differentiable ℝ f := fun h =>
    h.differentiable (by norm_num)
  have hd' : ∀ {f : (Fin 3 → ℝ) → ℝ}, ContDiff ℝ 2 f → ∀ k, Differentiable ℝ (axisDeriv k f) :=
    fun h k => (contDiff_axisDeriv (m := 1) h (by norm_num) k).differentiable (by norm_num)
  set s : (Fin 3 → ℝ) → ℝ := fun y => y 2 + -z
  set δ : Fin 3 → ℝ := fun k => if k = 2 then 1 else 0
  have hsd : Differentiable ℝ s := (hd hcoord).add_const _
  have hs1 : ∀ k, axisDeriv k s = fun _ => δ k := fun k => by
    rw [show s = fun y => y 2 + -z from rfl,
      axisDeriv_add (hd hcoord) (differentiable_const _) k, axisDeriv_coord, axisDeriv_const]
    simp [δ]
  have hχ1 : ∀ k, axisDeriv k χ = fun y => -(2 * δ k) * s y := fun k => by
    rw [show χ = fun y => 1 + (-1) * (s y * s y) from funext fun y => by simp [χ, s],
      axisDeriv_add (differentiable_const _) ((hsd.fun_mul hsd).const_mul (-1)) k,
      axisDeriv_mul (differentiable_const _) (hsd.fun_mul hsd) k, axisDeriv_const,
      axisDeriv_const, axisDeriv_mul hsd hsd k, hs1]
    funext y
    simp
    ring
  have hΦ1 : ∀ k, axisDeriv k Φ = fun y =>
      -(4 * δ k) * (s y * (χ y * G y)) + χ y * χ y * axisDeriv k G y +
        K * axisDeriv k V y := fun k => by
    rw [show Φ = fun y => χ y * χ y * G y + K * V y from rfl,
      axisDeriv_add (((hd hχ).fun_mul (hd hχ)).fun_mul (hd hG)) ((hd hV).const_mul K) k,
      axisDeriv_mul ((hd hχ).fun_mul (hd hχ)) (hd hG) k, axisDeriv_mul (hd hχ) (hd hχ) k,
      axisDeriv_mul (differentiable_const _) (hd hV) k, axisDeriv_const, hχ1]
    funext y
    ring
  have hΦ2 : ∀ k, axisDeriv k (axisDeriv k Φ) p =
      δ k * ((-4 * δ k * χ p + 8 * δ k * (s p * s p)) * G p -
        8 * (s p * χ p) * axisDeriv k G p) +
      χ p * χ p * axisDeriv k (axisDeriv k G) p + K * axisDeriv k (axisDeriv k V) p := fun k => by
    rw [hΦ1, axisDeriv_add (((hsd.fun_mul ((hd hχ).fun_mul (hd hG))).const_mul _).fun_add
        (((hd hχ).fun_mul (hd hχ)).fun_mul (hd' hG k))) ((hd' hV k).const_mul K) k,
      axisDeriv_add ((hsd.fun_mul ((hd hχ).fun_mul (hd hG))).const_mul _)
        (((hd hχ).fun_mul (hd hχ)).fun_mul (hd' hG k)) k,
      axisDeriv_mul (differentiable_const _) (hsd.fun_mul ((hd hχ).fun_mul (hd hG))) k,
      axisDeriv_mul hsd ((hd hχ).fun_mul (hd hG)) k, axisDeriv_mul (hd hχ) (hd hG) k,
      axisDeriv_mul ((hd hχ).fun_mul (hd hχ)) (hd' hG k) k, axisDeriv_mul (hd hχ) (hd hχ) k,
      axisDeriv_mul (differentiable_const _) (hd' hV k) k, axisDeriv_const, axisDeriv_const,
      hχ1, hs1]
    ring
  simp only [hΦ2] at hsum
  rw [Fin.sum_univ_three] at hsum hΔG hΔV
  simp only [δ, Fin.reduceEq, ↓reduceIte, zero_mul, one_mul, mul_one, zero_add] at hsum
  have hsb : |s p| ≤ 1 := abs_le.2 ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hs2 : s p * s p ≤ 1 := by
    have h := abs_mul_abs_self (s p)
    nlinarith [abs_nonneg (s p)]
  have hχb : 0 ≤ χ p ∧ χ p ≤ 1 :=
    ⟨by show 0 ≤ 1 + -(s p * s p); linarith, by
      show 1 + -(s p * s p) ≤ 1; nlinarith [mul_self_nonneg (s p)]⟩
  -- the mixed term
  have hmix : 8 * (s p * χ p) * axisDeriv 2 G p ≤ 2 * (χ p * χ p * H p) + 32 * G p := by
    refine le_of_abs_le (nonneg_le_nonneg_of_sq_le_sq ?_ ?_)
    · have := mul_nonneg (mul_nonneg hχb.1 hχb.1) hH0
      linarith [hG0 p]
    · rw [abs_mul_abs_self]
      have hcc : 0 ≤ χ p * χ p := mul_self_nonneg _
      have h1 : (8 * (s p * χ p) * axisDeriv 2 G p) * (8 * (s p * χ p) * axisDeriv 2 G p) ≤
          256 * (χ p * χ p) * (G p * H p) := by
        have := mul_le_mul (mul_le_of_le_one_left hcc hs2) hG2 (sq_nonneg _) hcc
        linarith
      linarith [sq_nonneg (χ p * χ p * H p - 16 * G p)]
  have hT := hG0 p
  have hχG := mul_le_mul_of_nonneg_left hΔG (mul_self_nonneg (χ p))
  have hKΔ := mul_le_mul_of_nonneg_left hΔV hK0
  have hc2 : χ p * χ p ≤ 1 := mul_le_one₀ hχb.2 hχb.1 hχb.2
  have hG1 : G p * (2 * K - 36 - 2 * C) ≤ (2 + 2 * K) * S := by
    have a1 : χ p * χ p * (C * G p) ≤ C * G p :=
      mul_le_of_le_one_left (mul_nonneg hC hT) hc2
    have a2 : χ p * χ p * S ≤ S := mul_le_of_le_one_left hS hc2
    have a3 : -4 * G p ≤ (-4 * χ p + 8 * (s p * s p)) * G p := by
      refine mul_le_mul_of_nonneg_right ?_ hT
      linarith [mul_self_nonneg (s p), hχb.2]
    linarith
  have hG2' : G p ≤ (C + 21) * S := by
    simp only [K] at hG1
    nlinarith
  have := mul_le_of_le_one_left hT hc2
  have hC3 : (C + 21) * S + (C + 20) * S ≤ (2 * C + 41) * S := le_of_eq (by ring)
  simp only [K] at hKV ⊢
  linarith

end SeibergWitten.Cylinder
