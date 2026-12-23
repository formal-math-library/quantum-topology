/-
Two monopoles near the constant solution on a neck differ in energy by their difference in `L²`.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndDecayUnitary

/-!
# The difference of two monopoles on a neck

In the unitary gauge the linearised equations of a monopole are quadratic in the variation and in
the derivatives of `α`.  So the linearised equations of the difference of two monopoles near the
constant solution are small against the energy of the difference, and the estimate for the
cut-off difference absorbs them: the energy on a piece is bounded by the square mean of the
difference on a slightly longer piece.  A sequence which converges in square mean on a piece of a
neck thus converges in energy inside it.

## Main results

* `SeibergWitten.Cylinder.linearisedSq_sub_le_of_unitary`: the pointwise bound.
* `SeibergWitten.Cylinder.exists_neckEnergy_sub_le_of_unitary`: the bound on pieces.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Quaternion Manifold MeasureTheory Real

noncomputable section

namespace SeibergWitten.Cylinder

/-- The difference of two products. -/
private theorem sq_mul_sub_mul_le {x x' y y' D e : ℝ} (hy : y ^ 2 ≤ e) (hx' : x' ^ 2 ≤ e)
    (hdx : (x - x') ^ 2 ≤ D) (hdy : (y - y') ^ 2 ≤ D) :
    (x * y - x' * y') ^ 2 ≤ 4 * e * D := by
  have he : 0 ≤ e := (sq_nonneg y).trans hy
  have h1 := mul_le_mul hdx hy (sq_nonneg y) ((sq_nonneg _).trans hdx)
  have h2 := mul_le_mul hx' hdy (sq_nonneg _) he
  linarith [sq_nonneg ((x - x') * y - x' * (y - y')),
    show (x * y - x' * y') ^ 2 + ((x - x') * y - x' * (y - y')) ^ 2 =
      2 * ((x - x') ^ 2 * y ^ 2) + 2 * (x' ^ 2 * (y - y') ^ 2) by ring]

/-- The square of a sum of four. -/
private theorem sq_add_four_le {a b c d B : ℝ} (ha : a ^ 2 ≤ B) (hb : b ^ 2 ≤ B) (hc : c ^ 2 ≤ B)
    (hd : d ^ 2 ≤ B) : (a + b + c + d) ^ 2 ≤ 16 * B := by
  linarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (b - c),
    sq_nonneg (b - d), sq_nonneg (c - d),
    show (a + b + c + d) ^ 2 + ((a - b) ^ 2 + (a - c) ^ 2 + (a - d) ^ 2 + (b - c) ^ 2
      + (b - d) ^ 2 + (c - d) ^ 2) = 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) by ring]

variable {r : ℝ} {η : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ}

/-- The squares of the components of a variation. -/
private theorem sq_components_le (u : ℍ[ℝ] × (Fin 3 → ℝ)) :
    u.1.re ^ 2 ≤ pairing u u ∧ u.1.imI ^ 2 ≤ pairing u u ∧ u.1.imJ ^ 2 ≤ pairing u u ∧
      u.1.imK ^ 2 ≤ pairing u u ∧ ∀ k, u.2 k ^ 2 ≤ pairing u u := by
  have h0 : ∀ k, u.2 k ^ 2 ≤ ∑ l, u.2 l * u.2 l := fun k => by
    rw [pow_two]
    exact Finset.single_le_sum (f := fun l => u.2 l * u.2 l) (fun l _ => mul_self_nonneg _)
      (Finset.mem_univ k)
  have h1 : 0 ≤ ∑ l, u.2 l * u.2 l := Finset.sum_nonneg fun l _ => mul_self_nonneg _
  simp only [pairing, pow_two] at h0 ⊢
  refine ⟨?_, ?_, ?_, ?_, fun k => ?_⟩ <;>
    first
    | linarith [mul_self_nonneg u.1.re, mul_self_nonneg u.1.imI, mul_self_nonneg u.1.imJ,
        mul_self_nonneg u.1.imK]
    | linarith [h0 k, mul_self_nonneg u.1.re, mul_self_nonneg u.1.imI, mul_self_nonneg u.1.imJ,
        mul_self_nonneg u.1.imK]

/-- The slice terms of two monopoles in the unitary gauge. -/
private theorem sq_slice_sub_le {u u' : ℍ[ℝ] × (Fin 3 → ℝ)}
    {du du' : Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ)} {σ σ' e : ℝ} (hr : 0 < r) (he : e ≤ r)
    (hS : (2 * √r + u.1.re) * σ = -2 * ∑ k, u.2 k * (du k).1.re)
    (hS' : (2 * √r + u'.1.re) * σ' = -2 * ∑ k, u'.2 k * (du' k).1.re)
    (hP : pairing u u ≤ e) (hP' : pairing u' u' ≤ e) (hG : ∑ k, (du k).1.re ^ 2 ≤ e)
    (hG' : ∑ k, (du' k).1.re ^ 2 ≤ e) :
    (σ - σ') ^ 2 ≤ 24 * e / r * (pairing (u - u') (u - u')
      + ∑ k, ((du k).1.re - (du' k).1.re) ^ 2) := by
  set D := pairing (u - u') (u - u') with hD
  set T := ∑ k, ((du k).1.re - (du' k).1.re) ^ 2 with hT
  set S := ∑ k, u.2 k * (du k).1.re
  set S' := ∑ k, u'.2 k * (du' k).1.re
  have hsum : ∀ v : ℍ[ℝ] × (Fin 3 → ℝ), ∑ k, v.2 k ^ 2 ≤ pairing v v := fun v => by
    simp only [pairing, pow_two]
    linarith [mul_self_nonneg v.1.re, mul_self_nonneg v.1.imI, mul_self_nonneg v.1.imJ,
      mul_self_nonneg v.1.imK]
  have he0 : 0 ≤ e := (pairing_self_nonneg u).trans hP
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hD0 : 0 ≤ D := pairing_self_nonneg _
  -- the products
  have h1 : (∑ k, (u - u').2 k * (du k).1.re) ^ 2 ≤ D * e :=
    (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
      (mul_le_mul (hsum _) hG (Finset.sum_nonneg fun k _ => sq_nonneg _) hD0)
  have h2 : (∑ k, u'.2 k * ((du k).1.re - (du' k).1.re)) ^ 2 ≤ e * T :=
    (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
      (mul_le_mul_of_nonneg_right ((hsum _).trans hP') hT0)
  have hsub : S - S' = ∑ k, (u - u').2 k * (du k).1.re
      + ∑ k, u'.2 k * ((du k).1.re - (du' k).1.re) := by
    simp only [S, S', Prod.snd_sub, Pi.sub_apply, Fin.sum_univ_three]
    ring
  have h3 : (S - S') ^ 2 ≤ 2 * (e * (D + T)) := by
    rw [hsub]
    set p := ∑ k, (u - u').2 k * (du k).1.re
    set q := ∑ k, u'.2 k * ((du k).1.re - (du' k).1.re)
    linarith [sq_nonneg (p - q), show (p + q) ^ 2 + (p - q) ^ 2 = 2 * p ^ 2 + 2 * q ^ 2 by ring]
  -- the value of `α`
  have hlow : ∀ v : ℍ[ℝ] × (Fin 3 → ℝ), pairing v v ≤ e →
      r ≤ (2 * √r + v.1.re) ^ 2 := fun v hv => by
    have h := abs_le_sqrt ((sq_components_le v).1.trans (hv.trans he))
    have h' : √r ≤ 2 * √r + v.1.re := by linarith [(abs_le.1 h).1]
    exact (Real.sq_sqrt hr.le).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg r) h' 2)
  have h4 : r * σ' ^ 2 ≤ 4 * (e * e) := by
    have h := (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u'.2 fun k => (du' k).1.re).trans
      (mul_le_mul ((hsum _).trans hP') hG' (Finset.sum_nonneg fun k _ => sq_nonneg _) he0)
    have h' := mul_le_mul_of_nonneg_right (hlow u' hP') (sq_nonneg σ')
    rw [← mul_pow, hS', mul_pow] at h'
    linarith
  have h5 : (u - u').1.re ^ 2 ≤ D := (sq_components_le _).1
  have hkey : (2 * √r + u.1.re) * (σ - σ') = -2 * (S - S') - (u - u').1.re * σ' := by
    simp only [Prod.fst_sub, Quaternion.re_sub]
    linear_combination hS - hS'
  have h6 : r * (σ - σ') ^ 2 ≤ 2 * (4 * (S - S') ^ 2) + 2 * ((u - u').1.re ^ 2 * σ' ^ 2) := by
    have h := mul_le_mul_of_nonneg_right (hlow u hP) (sq_nonneg (σ - σ'))
    rw [← mul_pow, hkey] at h
    set p := S - S'
    set q := (u - u').1.re * σ'
    have hq : (u - u').1.re ^ 2 * σ' ^ 2 = q ^ 2 := (mul_pow _ _ _).symm
    rw [hq]
    linarith [sq_nonneg (-2 * p + q),
      show (-2 * p - q) ^ 2 + (-2 * p + q) ^ 2 = 2 * (4 * p ^ 2) + 2 * q ^ 2 by ring]
  have h7 : r * ((u - u').1.re ^ 2 * σ' ^ 2) ≤ 4 * (e * r) * D := by
    calc r * ((u - u').1.re ^ 2 * σ' ^ 2) = (u - u').1.re ^ 2 * (r * σ' ^ 2) := by ring
      _ ≤ D * (4 * (e * e)) := mul_le_mul h5 h4 (by positivity) hD0
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left he (mul_nonneg he0 hD0)]
  have h8 : (u - u').1.re ^ 2 * σ' ^ 2 ≤ 4 * e * D :=
    le_of_mul_le_mul_left (h7.trans_eq (by ring)) hr
  rw [div_mul_eq_mul_div, le_div_iff₀ hr]
  have h9 : 0 ≤ e * T := mul_nonneg he0 hT0
  linarith

/-- **The pointwise bound**: the linearised equations of the difference of two monopoles in the
unitary gauge within `e` of the constant solution, with derivatives of `α` within `e`, are small
against the difference and its derivatives. -/
theorem linearisedSq_sub_le_of_unitary (hr : 0 < r)
    (hη : ∀ x k, η x ![stdFrame (k + 1) x, stdFrame (k + 2) x] =
      r * (Pi.single 0 1 : Fin 3 → ℝ) k)
    {w w' : (Fin 3 → ℝ) → ℍ[ℝ] × (Fin 3 → ℝ)} (hw : ContDiff ℝ 2 w) (hw' : ContDiff ℝ 2 w')
    {x : Fin 3 → ℝ} {e : ℝ} (her : e ≤ r)
    (h : ∀ᶠ y in 𝓝 x, (w y).1.imI = 0 ∧
      seibergWittenAt isLocalFrameOn_stdFrame (stdFrame 0) η y
        ((((2 * √r : ℝ) : ℍ[ℝ]) + (w y).1, (w y).2),
          fun i => ((fderiv ℝ w y (Pi.single i 1)).1, (fderiv ℝ w y (Pi.single i 1)).2)) = 0)
    (h' : ∀ᶠ y in 𝓝 x, (w' y).1.imI = 0 ∧
      seibergWittenAt isLocalFrameOn_stdFrame (stdFrame 0) η y
        ((((2 * √r : ℝ) : ℍ[ℝ]) + (w' y).1, (w' y).2),
          fun i => ((fderiv ℝ w' y (Pi.single i 1)).1, (fderiv ℝ w' y (Pi.single i 1)).2)) = 0)
    (hP : pairing (w x) (w x) ≤ e) (hP' : pairing (w' x) (w' x) ≤ e)
    (hG : ∑ k, (fderiv ℝ w x (Pi.single k 1)).1.re ^ 2 ≤ e)
    (hG' : ∑ k, (fderiv ℝ w' x (Pi.single k 1)).1.re ^ 2 ≤ e) :
    linearisedSq √r (w - w') x ≤ (112 + 24 / r) * e * energyDensity (w - w') x := by
  set u := w x
  set u' := w' x
  set du := fun j => fderiv ℝ w x (Pi.single j 1) with hdu
  set du' := fun j => fderiv ℝ w' x (Pi.single j 1) with hdu'
  set D := pairing (u - u') (u - u')
  set T := ∑ k, ((du k).1.re - (du' k).1.re) ^ 2
  have hd : ∀ j, fderiv ℝ (w - w') x (Pi.single j 1) = du j - du' j := fun j => by
    rw [fderiv_sub (hw.differentiable two_ne_zero x) (hw'.differentiable two_ne_zero x)]
    rfl
  have hσ := sq_slice_sub_le hr her (slice_eq_of_unitary hη hw h)
    (slice_eq_of_unitary hη hw' h') hP hP' hG hG'
  have hT : D + T ≤ energyDensity (w - w') x := by
    simp only [energyDensity, hd, Pi.sub_apply, D]
    refine add_le_add le_rfl (Finset.sum_le_sum fun k _ => ?_)
    have := (sq_components_le (du k - du' k)).1
    simpa using this
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hD0 : 0 ≤ D := pairing_self_nonneg _
  have he0 : 0 ≤ e := (pairing_self_nonneg u).trans hP
  -- the quadratic terms
  obtain ⟨⟨e0, e1, e2, e3⟩, f0, f1, f2⟩ := (seibergWittenAt_flat_eq_zero_iff x (hη x) _ u.2
    (fun i => (du i).1) fun i => (du i).2).1 h.self_of_nhds.2
  obtain ⟨⟨e0', e1', e2', e3'⟩, f0', f1', f2'⟩ := (seibergWittenAt_flat_eq_zero_iff x (hη x) _ u'.2
    (fun i => (du' i).1) fun i => (du' i).2).1 h'.self_of_nhds.2
  simp only [covDeriv, Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
    Quaternion.imK_add, Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe,
    Quaternion.imK_coe] at e0 e1 e2 e3 f0 f1 f2 e0' e1' e2' e3' f0' f1' f2'
  have hs := Real.sq_sqrt hr.le
  obtain ⟨a0, a1, a2, a3, a4⟩ := sq_components_le u
  obtain ⟨b0, b1, b2, b3, b4⟩ := sq_components_le u'
  obtain ⟨c0, c1, c2, c3, c4⟩ := sq_components_le (u - u')
  simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Quaternion.re_sub, Quaternion.imI_sub,
    Quaternion.imJ_sub, Quaternion.imK_sub] at c0 c1 c2 c3 c4
  set B := 4 * e * D
  -- products of components
  have m : ∀ {z z' v v' : ℝ}, v ^ 2 ≤ pairing u u → z' ^ 2 ≤ pairing u' u' → (z - z') ^ 2 ≤ D →
      (v - v') ^ 2 ≤ D → (z * v - z' * v') ^ 2 ≤ B := fun hv hz hdz hdv =>
    sq_mul_sub_mul_le (hv.trans hP) (hz.trans hP') hdz hdv
  have hB0 : 0 ≤ B := mul_nonneg (mul_nonneg (by norm_num) he0) hD0
  have hzero : (0 : ℝ) ^ 2 ≤ B := by simpa using hB0
  set L := linearised √r ((w - w') x) fun j => fderiv ℝ (w - w') x (Pi.single j 1) with hL
  -- the seven quadratic components
  have g0 : L.1.re = -(((u.2 0 * u.1.re - u'.2 0 * u'.1.re)) + (u.2 1 * u.1.imK - u'.2 1 * u'.1.imK)
      + -(u.2 2 * u.1.imJ - u'.2 2 * u'.1.imJ) + 0) / 2 := by
    simp only [hL, hd, Pi.sub_apply, linearised]
    simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Quaternion.imI_sub,
      Quaternion.imJ_sub, Quaternion.imK_sub]
    linarith
  have g1 : L.1.imI = -((u.2 0 * u.1.imI - u'.2 0 * u'.1.imI)
      + (u.2 1 * u.1.imJ - u'.2 1 * u'.1.imJ)
      + (u.2 2 * u.1.imK - u'.2 2 * u'.1.imK) + 0) / 2 := by
    simp only [hL, hd, Pi.sub_apply, linearised]
    simp only [Prod.fst_sub, Quaternion.re_sub,
      Quaternion.imJ_sub, Quaternion.imK_sub]
    linarith
  have g2 : L.1.imJ = ((u.2 0 * u.1.imJ - u'.2 0 * u'.1.imJ)
      + -(u.2 1 * u.1.imI - u'.2 1 * u'.1.imI)
      + (u.2 2 * u.1.re - u'.2 2 * u'.1.re) + 0) / 2 := by
    simp only [hL, hd, Pi.sub_apply, linearised]
    simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Quaternion.re_sub, Quaternion.imI_sub,
      Quaternion.imK_sub]
    linarith
  have g3 : L.1.imK = ((u.2 0 * u.1.imK - u'.2 0 * u'.1.imK) + -(u.2 1 * u.1.re - u'.2 1 * u'.1.re)
      + -(u.2 2 * u.1.imI - u'.2 2 * u'.1.imI) + 0) / 2 := by
    simp only [hL, hd, Pi.sub_apply, linearised]
    simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Quaternion.re_sub, Quaternion.imI_sub,
      Quaternion.imJ_sub]
    linarith
  have k0 : L.2.imI = ((u.1.re * u.1.re - u'.1.re * u'.1.re)
      + (u.1.imI * u.1.imI - u'.1.imI * u'.1.imI)
      + -(u.1.imJ * u.1.imJ - u'.1.imJ * u'.1.imJ) + -(u.1.imK * u.1.imK - u'.1.imK * u'.1.imK))
        / 4 := by
    simp only [hL, hd, Pi.sub_apply, linearised]
    simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Quaternion.re_sub]
    linear_combination f0 - f0'
  have k1 : L.2.imJ = ((u.1.imI * u.1.imJ - u'.1.imI * u'.1.imJ)
      + (u.1.re * u.1.imK - u'.1.re * u'.1.imK) + 0 + 0) / 2 := by
    simp only [hL, hd, Pi.sub_apply, linearised]
    simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Quaternion.imK_sub]
    linarith
  have k2 : L.2.imK = ((u.1.imI * u.1.imK - u'.1.imI * u'.1.imK)
      + -(u.1.re * u.1.imJ - u'.1.re * u'.1.imJ) + 0 + 0) / 2 := by
    simp only [hL, hd, Pi.sub_apply, linearised]
    simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Quaternion.imJ_sub]
    linarith
  have hre : L.2.re = (linearised √r u du).2.re - (linearised √r u' du').2.re := by
    simp only [hL, hd, Pi.sub_apply, linearised]
    simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Quaternion.imI_sub]
    ring
  have n0 := sq_add_four_le (m a0 (b4 0) (c4 0) c0) (m a3 (b4 1) (c4 1) c3)
    (by rw [neg_sq]; exact m a2 (b4 2) (c4 2) c2) hzero
  have n1 := sq_add_four_le (m a1 (b4 0) (c4 0) c1) (m a2 (b4 1) (c4 1) c2)
    (m a3 (b4 2) (c4 2) c3) hzero
  have n2 := sq_add_four_le (m a2 (b4 0) (c4 0) c2)
    (by rw [neg_sq]; exact m a1 (b4 1) (c4 1) c1) (m a0 (b4 2) (c4 2) c0) hzero
  have n3 := sq_add_four_le (m a3 (b4 0) (c4 0) c3)
    (by rw [neg_sq]; exact m a0 (b4 1) (c4 1) c0) (by rw [neg_sq]; exact m a1 (b4 2) (c4 2) c1)
    hzero
  have n4 := sq_add_four_le (m a0 b0 c0 c0) (m a1 b1 c1 c1)
    (by rw [neg_sq]; exact m a2 b2 c2 c2) (by rw [neg_sq]; exact m a3 b3 c3 c3)
  have n5 := sq_add_four_le (m a2 b1 c1 c2) (m a3 b0 c0 c3) hzero hzero
  have n6 := sq_add_four_le (m a3 b1 c1 c3) (by rw [neg_sq]; exact m a2 b0 c0 c2) hzero hzero
  have hD' : D ≤ energyDensity (w - w') x := by linarith
  have h24 : 0 ≤ 24 * e / r := by positivity
  calc linearisedSq √r (w - w') x = L.1.re ^ 2 + L.1.imI ^ 2 + L.1.imJ ^ 2 + L.1.imK ^ 2 +
        (L.2.re ^ 2 + L.2.imI ^ 2 + L.2.imJ ^ 2 + L.2.imK ^ 2) := by
        simp only [linearisedSq, pairingValue, hL, pow_two]
    _ ≤ 28 * B + 24 * e / r * (D + T) := by
        rw [g0, g1, g2, g3, hre, k0, k1, k2]
        simp only [neg_div, neg_sq, div_pow]
        linarith
    _ ≤ 28 * (4 * e * energyDensity (w - w') x) + 24 * e / r * energyDensity (w - w') x := by
        exact add_le_add (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hD' (by positivity)) (by norm_num))
          (mul_le_mul_of_nonneg_left hT h24)
    _ = _ := by ring

variable (A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))

/-- The part of the energy under a cut-off. -/
private theorem cut_energy_le {c : ℝ} {dc : Fin 3 → ℝ} (u : ℍ[ℝ] × (Fin 3 → ℝ))
    (du : Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ)) :
    c ^ 2 * (pairing u u + ∑ k, pairing (du k) (du k)) ≤
      2 * (pairing (c • u) (c • u) + ∑ k, pairing (c • du k + dc k • u) (c • du k + dc k • u)) +
        2 * (∑ k, dc k ^ 2) * pairing u u := by
  have hp : ∀ (s : ℝ) (v : ℍ[ℝ] × (Fin 3 → ℝ)), pairing (s • v) (s • v) = s ^ 2 * pairing v v :=
    fun s v => by
    simp only [pairing, Prod.smul_fst, Prod.smul_snd, Quaternion.re_smul, Quaternion.imI_smul,
      Quaternion.imJ_smul, Quaternion.imK_smul, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
    ring
  have hk : ∀ k, c ^ 2 * pairing (du k) (du k) ≤
      2 * pairing (c • du k + dc k • u) (c • du k + dc k • u) + 2 * (dc k ^ 2 * pairing u u) :=
    fun k => by
    have h := pairing_self_nonneg (c • du k + (2 : ℝ) • (dc k • u))
    rw [← hp c, ← hp (dc k)]
    simp only [pairing, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul,
      Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul, Fin.sum_univ_three] at h ⊢
    linarith
  have hs := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hk k
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.sum_mul, ← mul_assoc] at hs
  have h0 : 0 ≤ c ^ 2 * pairing u u := mul_nonneg (sq_nonneg c) (pairing_self_nonneg u)
  rw [hp, mul_add, mul_add]
  linarith

/-- **The difference on pieces**: for two monopoles in the unitary gauge within `δ` of the constant
solution on a neck, the energy of the difference on a piece is at most a multiple of the square
mean of the difference on the piece longer by two at both sides. -/
theorem exists_neckEnergy_sub_le_of_unitary (hA : ∀ y, A y 2 = y 2) (hr : 0 < r) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧
      ∀ η : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ,
      (∀ x k, η x ![stdFrame (k + 1) x, stdFrame (k + 2) x] =
        r * (Pi.single 0 1 : Fin 3 → ℝ) k) →
      ∀ w w' : (Fin 3 → ℝ) → ℍ[ℝ] × (Fin 3 → ℝ), ContDiff ℝ 2 w → ContDiff ℝ 2 w' →
      (∀ i : Fin 3, i ≠ 2 → ∀ x, w (x + A (Pi.single i 1)) = w x) →
      (∀ i : Fin 3, i ≠ 2 → ∀ x, w' (x + A (Pi.single i 1)) = w' x) →
      ∀ c N : ℝ,
      (∀ v ∈ ({w, w'} : Set ((Fin 3 → ℝ) → ℍ[ℝ] × (Fin 3 → ℝ))), ∀ y : Fin 3 → ℝ,
        |y 2 - c| < N → (v (A y)).1.imI = 0 ∧ pairing (v (A y)) (v (A y)) ≤ δ ∧
        (∑ k, (fderiv ℝ v (A y) (Pi.single k 1)).1.re ^ 2) ≤ δ ∧
        seibergWittenAt isLocalFrameOn_stdFrame (stdFrame 0) η (A y)
          ((((2 * √r : ℝ) : ℍ[ℝ]) + (v (A y)).1, (v (A y)).2),
            fun i => ((fderiv ℝ v (A y) (Pi.single i 1)).1,
              (fderiv ℝ v (A y) (Pi.single i 1)).2)) = 0) →
      ∀ R : ℝ, 0 ≤ R → R + 2 < N →
        neckEnergy A (w - w') (c - R) (c + R) ≤
          K * ∫ y in neckBox (c - (R + 2)) (c + (R + 2)),
            pairing ((w - w') (A y)) ((w - w') (A y)) := by
  obtain ⟨m, K, hm, -, hin⟩ := exists_neckEnergy_inner_le (Real.sqrt_ne_zero'.2 hr)
  set C := 112 + 24 / r
  have hC : 0 < C := by positivity
  set ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj 2).comp (A.symm : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ)
  set S : ℝ := 16 * ∑ j, ℓ (Pi.single j 1) ^ 2
  have hS : 0 ≤ S := by positivity
  set δ := min r (m / (16 * C)) with hδdef
  refine ⟨δ, (m / 2 * S + 16 * S) * (2 / m), lt_min hr (by positivity), by positivity,
    fun η hη w w' hw hw' hper hper' c N hyp R hR hRN => ?_⟩
  have hδ : 16 * (C * δ) ≤ m := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * C)).1
      (min_le_right r (m / (16 * C)) : δ ≤ m / (16 * C))
    linarith
  have hδ0 : 0 ≤ C * δ := by positivity
  set v := w - w' with hv
  have hv2 : ContDiff ℝ 2 v := hw.sub hw'
  -- the difference cut off
  set χ := neckCutoff (R + 1)
  have hχ : ContDiff ℝ 2 χ := (smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).mul
    (smoothTransition.contDiff.comp (contDiff_const.add contDiff_id))
  set W : (Fin 3 → ℝ) → ℍ[ℝ] × (Fin 3 → ℝ) := fun x => χ (ℓ x - c) • v x
  have hW : ContDiff ℝ 2 W := (hχ.comp (ℓ.contDiff.sub contDiff_const)).smul hv2
  have hℓA : ∀ y, ℓ (A y) = y 2 := fun y => by simp [ℓ]
  have hdW : ∀ x z, fderiv ℝ W x z =
      χ (ℓ x - c) • fderiv ℝ v x z + (deriv χ (ℓ x - c) * ℓ z) • v x := fun x z => by
    have hd : HasFDerivAt W _ x :=
      ((hχ.differentiable two_ne_zero (ℓ x - c)).hasDerivAt.comp_hasFDerivAt
        (f := fun z => ℓ z - c) x (ℓ.hasFDerivAt.sub_const c)).smul
        (hv2.differentiable two_ne_zero x).hasFDerivAt
    rw [hd.fderiv]
    simp
  have hWper : ∀ i : Fin 3, i ≠ 2 → ∀ x, W (x + A (Pi.single i 1)) = W x := fun i hi x => by
    simp only [W, v, Pi.sub_apply, map_add, hℓA, Pi.single_eq_of_ne hi.symm, add_zero,
      hper i hi, hper' i hi]
  -- the linearised equations of the cut-off difference
  have hlin : ∀ y : Fin 3 → ℝ, linearisedSq √r W (A y) ≤ 4 * (C * δ) * energyDensity W (A y) +
      (4 * (C * δ) + 8) * S * pairing (v (A y)) (v (A y)) := fun y => by
    set a := χ (y 2 - c)
    set b : Fin 3 → ℝ := fun j => deriv χ (y 2 - c) * ℓ (Pi.single j 1)
    have hbS : ∑ j, b j ^ 2 ≤ S := by
      simp only [b, S, mul_pow, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun j _ => sq_nonneg _)
      calc deriv χ (y 2 - c) ^ 2 ≤ 4 ^ 2 :=
            sq_le_sq' (abs_le.1 (neckCutoff_properties (R + 1) _).2.1).1
              (abs_le.1 (neckCutoff_properties (R + 1) _).2.1).2
        _ = 16 := by norm_num
    have hp0 := pairing_self_nonneg (v (A y))
    have hsmall : a ^ 2 * linearisedSq √r v (A y) ≤
        C * δ * (a ^ 2 * energyDensity v (A y)) := by
      by_cases hy : R + 1 ≤ |y 2 - c|
      · simp [a, χ, ((neckCutoff_properties (R + 1) (y 2 - c)).2.2.2 hy).1]
      have hlt : |y 2 - c| < N := by linarith
      have hopen : IsOpen {z : Fin 3 → ℝ | |A.symm z 2 - c| < N} :=
        isOpen_lt (by fun_prop) continuous_const
      have hev : ∀ f ∈ ({w, w'} : Set ((Fin 3 → ℝ) → ℍ[ℝ] × (Fin 3 → ℝ))), ∀ᶠ z in 𝓝 (A y),
          (f z).1.imI = 0 ∧ seibergWittenAt isLocalFrameOn_stdFrame (stdFrame 0) η z
            ((((2 * √r : ℝ) : ℍ[ℝ]) + (f z).1, (f z).2),
              fun i => ((fderiv ℝ f z (Pi.single i 1)).1,
                (fderiv ℝ f z (Pi.single i 1)).2)) = 0 := fun f hf => by
        filter_upwards [hopen.mem_nhds (by simpa using hlt)] with z hz
        have := hyp f hf (A.symm z) hz
        simp only [ContinuousLinearEquiv.apply_symm_apply] at this
        exact ⟨this.1, this.2.2.2⟩
      obtain ⟨-, hP, hG, -⟩ := hyp w (mem_insert _ _) y hlt
      obtain ⟨-, hP', hG', -⟩ := hyp w' (mem_insert_of_mem _ rfl) y hlt
      refine (mul_le_mul_of_nonneg_left (linearisedSq_sub_le_of_unitary hr hη hw hw'
        (min_le_left _ _) (hev w (mem_insert _ _)) (hev w' (mem_insert_of_mem _ rfl))
        hP hP' hG hG') (sq_nonneg a)).trans_eq ?_
      ring
    have h1 := pairingValue_linearised_smul_le √r a b (v (A y))
      fun j => fderiv ℝ v (A y) (Pi.single j 1)
    have h2 : a ^ 2 * energyDensity v (A y) ≤ 2 * energyDensity W (A y) +
        2 * (∑ k, b k ^ 2) * pairing (v (A y)) (v (A y)) := by
      refine (cut_energy_le (c := a) (dc := b) (v (A y))
        fun j => fderiv ℝ v (A y) (Pi.single j 1)).trans_eq ?_
      simp only [energyDensity, hdW, W, hℓA, a, b]
    have h3 : linearisedSq √r W (A y) = pairingValue
        (linearised √r (a • v (A y)) fun j => a • fderiv ℝ v (A y) (Pi.single j 1) + b j • v (A y))
        (linearised √r (a • v (A y)) fun j =>
          a • fderiv ℝ v (A y) (Pi.single j 1) + b j • v (A y)) := by
      simp only [linearisedSq, hdW, W, hℓA, a, b]
    rw [h3]
    simp only [linearisedSq] at hsmall
    have h4 := mul_le_mul_of_nonneg_right hbS hp0
    have h5 := mul_le_mul_of_nonneg_left h2 hδ0
    have h6 := mul_le_mul_of_nonneg_left h4 hδ0
    linarith
  have hec : Continuous fun y => energyDensity W (A y) :=
    (continuous_energyDensity (hW.of_le (by norm_num))).comp A.continuous
  have hpc : Continuous fun y => pairing (v (A y)) (v (A y)) :=
    continuous_pairing_self.comp (hv2.continuous.comp A.continuous)
  set P := ∫ y in neckBox (c - (R + 2)) (c + (R + 2)), pairing (v (A y)) (v (A y))
  have hP0 : 0 ≤ P := integral_nonneg fun y => pairing_self_nonneg _
  set EW := neckEnergy A W (c - (R + 1)) (c + (R + 1))
  have hEW0 : 0 ≤ EW := integral_nonneg fun y => energyDensity_nonneg _ _
  -- the cut-off difference vanishes beyond
  have hout : ∀ y : Fin 3 → ℝ, R + 1 ≤ |y 2 - c| → W (A y) = 0 ∧ energyDensity W (A y) = 0 :=
    fun y hy => by
    obtain ⟨h1, h2⟩ := (neckCutoff_properties (R + 1) (y 2 - c)).2.2.2 hy
    simp [energyDensity, hdW, W, hℓA, χ, h1, h2, pairing]
  have hends : ∀ a b : ℝ, (∀ t ∈ Icc a b, R + 1 ≤ |t - c|) →
      (∫ y in neckBox a b, pairing (W (A y)) (W (A y))) = 0 ∧
        (∫ y in neckBox a b, energyDensity W (A y)) = 0 := fun a b hab => by
    constructor <;> refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
    · simp [(hout y (hab _ (mem_neckBox.1 hy).2.2)).1, pairing]
    · exact (hout y (hab _ (mem_neckBox.1 hy).2.2)).2
  have hl : ∀ t ∈ Icc (c - (R + 2)) (c - (R + 1)), R + 1 ≤ |t - c| := fun t ht =>
    le_abs.2 (Or.inr (by linarith [ht.2]))
  have hr' : ∀ t ∈ Icc (c + (R + 1)) (c + (R + 2)), R + 1 ≤ |t - c| := fun t ht =>
    le_abs.2 (Or.inl (by linarith [ht.1]))
  have h := hin A hA W hW hWper c (R + 2) (by linarith)
  rw [show R + 2 - 1 = R + 1 by ring, (hends _ _ hl).1, (hends _ _ hr').1, add_zero, mul_zero,
    add_zero] at h
  have hwide : ∫ y in neckBox (c - (R + 2)) (c + (R + 2)), energyDensity W (A y) = EW := by
    rw [setIntegral_neckBox_add hec (show c - (R + 2) ≤ c - (R + 1) by linarith)
        (show c - (R + 1) ≤ c + (R + 2) by linarith),
      setIntegral_neckBox_add hec (show c - (R + 1) ≤ c + (R + 1) by linarith)
        (show c + (R + 1) ≤ c + (R + 2) by linarith), (hends _ _ hl).2, (hends _ _ hr').2]
    simp [EW, neckEnergy]
  have hint : ∫ y in neckBox (c - (R + 2)) (c + (R + 2)), linearisedSq √r W (A y) ≤
      4 * (C * δ) * EW + (4 * (C * δ) + 8) * S * P := by
    rw [← hwide]
    simp only [P]
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((integrableOn_neckBox hec _ _).const_mul _)
        ((integrableOn_neckBox hpc _ _).const_mul _)]
    exact setIntegral_mono (integrableOn_neckBox
      ((continuous_linearisedSq √r (hW.of_le (by norm_num))).comp A.continuous) _ _)
      (((integrableOn_neckBox hec _ _).const_mul _).add
        ((integrableOn_neckBox hpc _ _).const_mul _)) hlin
  have hE : EW ≤ (m / 2 * S + 16 * S) * (2 / m) * P := by
    have h1 := mul_le_mul_of_nonneg_right hδ hEW0
    have h2 := mul_le_mul_of_nonneg_right hδ (mul_nonneg hS hP0)
    have h3 : m * EW ≤ m / 2 * EW + (m / 2 * S + 16 * S) * P := by linarith
    rw [mul_assoc, mul_left_comm, div_mul_eq_mul_div, le_div_iff₀ hm]
    linarith
  refine le_trans ?_ hE
  refine le_of_eq_of_le (setIntegral_congr_fun measurableSet_Icc fun y hy => ?_)
    (setIntegral_neckBox_mono hec (fun y => energyDensity_nonneg _ _) (by linarith) (by linarith))
  obtain ⟨h1, h2⟩ := (neckCutoff_properties (R + 1) (y 2 - c)).2.2.1 (abs_le.2
    ⟨by linarith [(mem_neckBox.1 hy).2.2.1], by linarith [(mem_neckBox.1 hy).2.2.2]⟩)
  simp only [energyDensity, hdW, W, hℓA, χ, h1, h2, one_smul, zero_mul, zero_smul, add_zero]

end SeibergWitten.Cylinder

end
