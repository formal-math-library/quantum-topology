/-
The algebra behind the Bochner inequality for the energy density of maps of the sphere.
-/
import Canon.Lemmas.Riemannian.CurvatureNaturality
import Canon.Lemmas.Riemannian.Surgery.Width.Perturbed

/-!
# The Bochner terms of a two-jet

A two-jet of a map of the sphere into a space `E` with a metric `G` consists of a point `z` of
the plane, a point `x` of `E`, a first derivative `P` and a second derivative `H`.  Its energy
density `e`, the derivative of `e`, the tension `τ` and the defects `α = a - c - p₁ X + p₂ Y`,
`β = 2 b - p₁ Y - p₂ X` are functions of the jet; here `a`, `b`, `c` are the covariant second
derivatives, `X`, `Y` the first ones and `p` is the derivative of the logarithm of the round
density `ρ`.  Twice `ρ` times the derivative of `e` is the pairing of `τ` with `X`, `Y` plus the
pairing of the defects with them, which is all that the estimates below use.

## Main definitions

* `Riemannian.Width.jetTension`, `Riemannian.Width.defectSq`: the tension and the defects.
* `Riemannian.Width.jetEnergy`, `Riemannian.Width.jetEnergyDeriv`: `e` and its derivative.
* `Riemannian.Width.bochnerMargin`, `Riemannian.Width.bochnerFlux`: the two sides of the
  Bochner inequality for `(e + δ)^k / k`.

## Main results

* `Riemannian.Width.gradSq_jetEnergy_le`: `|de|² ≤ e (|τ|² + |α|² + |β|²) / ρ`.
* `Riemannian.Width.tensionSq_le_of_eq`: at a critical point of the perturbed energy the tension
  is small against the defects.
* `Riemannian.Width.le_bochnerMargin`: then the margin keeps a part of the defects.
-/

open Complex

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Width

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (G : E → E →L[ℝ] E →L[ℝ] ℝ) (k δ : ℝ) (z : ℂ) (x : E) (P : ℂ →L[ℝ] E)
  (H : ℂ →L[ℝ] ℂ →L[ℝ] E)

/-- The derivative of the logarithm of the round density. -/
def roundLogDeriv (v : ℂ) : ℝ :=
  -4 * (z.re * v.re + z.im * v.im) / (1 + normSq z)

/-- The covariant second derivative of a jet. -/
def jetHessian (v w : ℂ) : E :=
  H v w + christoffelCLM G x (P v) (P w)

/-- The tension of a jet: the trace of the covariant second derivative. -/
def jetTension : E :=
  jetHessian G x P H 1 1 + jetHessian G x P H I I

/-- The squared length of the tension. -/
def tensionSq : ℝ :=
  G x (jetTension G x P H) (jetTension G x P H)

/-- The first defect of a jet. -/
def defectFst : E :=
  jetHessian G x P H 1 1 - jetHessian G x P H I I - roundLogDeriv z 1 • P 1 +
    roundLogDeriv z I • P I

/-- The second defect of a jet. -/
def defectSnd : E :=
  (2 : ℝ) • jetHessian G x P H 1 I - roundLogDeriv z 1 • P I - roundLogDeriv z I • P 1

/-- The squared length of the defects. -/
def defectSq : ℝ :=
  G x (defectFst G z x P H) (defectFst G z x P H) + G x (defectSnd G z x P H) (defectSnd G z x P H)

/-- The energy density of a jet against the round area. -/
def jetEnergy : ℝ :=
  (G x (P 1) (P 1) + G x (P I) (P I)) / 2 / roundDensity z

/-- The derivative of the energy density against the round area. -/
def jetEnergyDeriv (v : ℂ) : ℝ :=
  (G x (jetHessian G x P H v 1) (P 1) + G x (jetHessian G x P H v I) (P I)) / roundDensity z -
    roundLogDeriv z v * jetEnergy G z x P

/-- The pairing of the tension with the first derivative, against the round area. -/
def jetCurrent (v : ℂ) : ℝ :=
  G x (jetTension G x P H) (P v) / roundDensity z

/-- The squared length of the derivative of the energy density. -/
def jetGradSq : ℝ :=
  jetEnergyDeriv G z x P H 1 ^ 2 + jetEnergyDeriv G z x P H I ^ 2

/-- The curvature of `G` on the first derivative of a jet, times its Gram determinant. -/
def jetCurvature : ℝ :=
  G x (curvature G x (P 1) (P I) (P I)) (P 1)

/-- The lower bound for the divergence of the Bochner flux. -/
def bochnerMargin : ℝ :=
  (jetEnergy G z x P + δ) ^ (k - 1) *
    ((k * defectSq G z x P H - tensionSq G x P H) / (2 * roundDensity z) +
      2 * roundDensity z * jetEnergy G z x P - 2 * jetCurvature G x P / roundDensity z)

/-- The derivative of `(e + δ)^k / k` less `(e + δ)^(k - 1)` times the current. -/
def bochnerFlux (v : ℂ) : ℝ :=
  (jetEnergy G z x P + δ) ^ (k - 1) * (jetEnergyDeriv G z x P H v - jetCurrent G z x P H v)

omit [FiniteDimensional ℝ E] in
/-- The energy density of the jet of a map is that of the map. -/
theorem jetEnergy_eq (u : ℂ → E) :
    jetEnergy G z (u z) (fderiv ℝ u z) = roundEnergyDensity G u z :=
  rfl

variable {G k δ z x P H}

/-- The covariant second derivative of a symmetric jet is symmetric. -/
theorem jetHessian_comm (hs : ∀ y v w, G y v w = G y w v) (hH : ∀ v w, H v w = H w v) (v w : ℂ) :
    jetHessian G x P H v w = jetHessian G x P H w v := by
  simp only [jetHessian, christoffelCLM_apply, hH v w, christoffel_comm hs x (P v) (P w)]

/-- Twice the round density times the derivative of the energy density, in the first direction. -/
theorem two_mul_jetEnergyDeriv_one (hs : ∀ v w, G x v w = G x w v) :
    2 * roundDensity z * jetEnergyDeriv G z x P H 1 = G x (jetTension G x P H) (P 1) +
      (G x (defectFst G z x P H) (P 1) + G x (defectSnd G z x P H) (P I)) := by
  have := (roundDensity_pos z).ne'
  simp only [jetEnergyDeriv, jetEnergy, jetTension, defectFst, defectSnd, map_add, map_sub,
    map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul, hs (P I) (P 1)]
  field_simp
  ring

/-- Twice the round density times the derivative of the energy density, in the second
direction. -/
theorem two_mul_jetEnergyDeriv_I (hs : ∀ v w, G x v w = G x w v)
    (hc : jetHessian G x P H I 1 = jetHessian G x P H 1 I) :
    2 * roundDensity z * jetEnergyDeriv G z x P H I = G x (jetTension G x P H) (P I) +
      (G x (defectSnd G z x P H) (P 1) - G x (defectFst G z x P H) (P I)) := by
  have := (roundDensity_pos z).ne'
  simp only [jetEnergyDeriv, jetEnergy, jetTension, defectFst, defectSnd, map_add, map_sub,
    map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul, hs (P I) (P 1), hc]
  field_simp
  ring

omit [FiniteDimensional ℝ E] in
/-- The pairings of two pairs of vectors in the manner of a complex product are bounded by the
product of their lengths. -/
theorem sq_add_sq_pairing_le {b : E →L[ℝ] E →L[ℝ] ℝ} (hs : ∀ v w, b v w = b w v)
    (hp : ∀ v, 0 ≤ b v v) (v w X Y : E) :
    (b v X + b w Y) ^ 2 + (b w X - b v Y) ^ 2 ≤ (b v v + b w w) * (b X X + b Y Y) := by
  set c := b v X + b w Y with hc
  set d := b w X - b v Y with hd
  set S := b X X + b Y Y with hS
  have h0 : 0 ≤ S * ((b v v + b w w) * S - (c ^ 2 + d ^ 2)) := by
    have h1 := hp (S • v - c • X + d • Y)
    have h2 := hp (S • w - c • Y - d • X)
    simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul,
      hs X v, hs X w, hs Y v, hs Y w, hs Y X] at h1 h2
    rw [hS, hc, hd] at h1 h2 ⊢
    linarith
  rcases (add_nonneg (hp X) (hp Y)).eq_or_lt with h | h
  · have hX : b X X = 0 := by linarith [hp X, hp Y]
    have hY : b Y Y = 0 := by linarith [hp X, hp Y]
    have hz : ∀ a : E, b a X = 0 ∧ b a Y = 0 := fun a => by
      have h1 := apply_sq_le hs hp a X
      have h2 := apply_sq_le hs hp a Y
      rw [hX, mul_zero] at h1
      rw [hY, mul_zero] at h2
      exact ⟨(sq_eq_zero_iff).1 (le_antisymm h1 (sq_nonneg _)),
        (sq_eq_zero_iff).1 (le_antisymm h2 (sq_nonneg _))⟩
    simp [hc, hd, hS, hX, hY, (hz v).1, (hz v).2, (hz w).1, (hz w).2]
  · exact sub_nonneg.1 ((mul_nonneg_iff_of_pos_left h).1 h0)

section Estimates

variable (hs : ∀ y v w, G y v w = G y w v) (hp : ∀ v, 0 ≤ G x v v) (hH : ∀ v w, H v w = H w v)
include hp

omit [FiniteDimensional ℝ E] in
/-- The energy density of a jet is not negative. -/
theorem jetEnergy_nonneg : 0 ≤ jetEnergy G z x P :=
  div_nonneg (div_nonneg (add_nonneg (hp _) (hp _)) zero_le_two) (roundDensity_pos z).le

include hs hH

/-- The derivative of the energy density against its excess over the current. -/
theorem deriv_mul_sub_current_le :
    jetEnergyDeriv G z x P H 1 * (jetEnergyDeriv G z x P H 1 - jetCurrent G z x P H 1) +
        jetEnergyDeriv G z x P H I * (jetEnergyDeriv G z x P H I - jetCurrent G z x P H I) ≤
      jetEnergy G z x P * defectSq G z x P H / (2 * roundDensity z) := by
  have hr := roundDensity_pos z
  have h1 := two_mul_jetEnergyDeriv_one (z := z) (P := P) (H := H) (hs x)
  have h2 := two_mul_jetEnergyDeriv_I (z := z) (P := P) (hs x) (jetHessian_comm hs hH I 1)
  have hb := sq_add_sq_pairing_le (hs x) hp (defectFst G z x P H) (defectSnd G z x P H) (P 1) (P I)
  set c := G x (defectFst G z x P H) (P 1) + G x (defectSnd G z x P H) (P I)
  set d := G x (defectSnd G z x P H) (P 1) - G x (defectFst G z x P H) (P I)
  simp only [jetCurrent]
  set t := G x (jetTension G x P H) (P 1)
  set s := G x (jetTension G x P H) (P I)
  rw [show jetEnergyDeriv G z x P H 1 = (t + c) / (2 * roundDensity z) by
      rw [eq_div_iff (by positivity)]; linarith,
    show jetEnergyDeriv G z x P H I = (s + d) / (2 * roundDensity z) by
      rw [eq_div_iff (by positivity)]; linarith]
  rw [show (t + c) / (2 * roundDensity z) *
        ((t + c) / (2 * roundDensity z) - t / roundDensity z) +
      (s + d) / (2 * roundDensity z) * ((s + d) / (2 * roundDensity z) - s / roundDensity z) =
      (c ^ 2 + d ^ 2 - t ^ 2 - s ^ 2) / (4 * roundDensity z ^ 2) by field_simp; ring,
    show jetEnergy G z x P * defectSq G z x P H / (2 * roundDensity z) =
      defectSq G z x P H * (G x (P 1) (P 1) + G x (P I) (P I)) / (4 * roundDensity z ^ 2) by
      rw [jetEnergy]; field_simp; ring]
  gcongr
  unfold defectSq
  nlinarith [sq_nonneg t, sq_nonneg s]

/-- The derivative of the energy density is bounded by the tension and the defects. -/
theorem gradSq_jetEnergy_le :
    jetGradSq G z x P H ≤
      jetEnergy G z x P * (tensionSq G x P H + defectSq G z x P H) / roundDensity z := by
  have hr := roundDensity_pos z
  have h1 := two_mul_jetEnergyDeriv_one (z := z) (P := P) (H := H) (hs x)
  have h2 := two_mul_jetEnergyDeriv_I (z := z) (P := P) (hs x) (jetHessian_comm hs hH I 1)
  have hb := sq_add_sq_pairing_le (hs x) hp (defectFst G z x P H) (defectSnd G z x P H) (P 1) (P I)
  have ht := apply_sq_le (hs x) hp (jetTension G x P H) (P 1)
  have hu := apply_sq_le (hs x) hp (jetTension G x P H) (P I)
  set c := G x (defectFst G z x P H) (P 1) + G x (defectSnd G z x P H) (P I)
  set d := G x (defectSnd G z x P H) (P 1) - G x (defectFst G z x P H) (P I)
  set t := G x (jetTension G x P H) (P 1)
  set s := G x (jetTension G x P H) (P I)
  rw [jetGradSq, show jetEnergyDeriv G z x P H 1 = (t + c) / (2 * roundDensity z) by
      rw [eq_div_iff (by positivity)]; linarith,
    show jetEnergyDeriv G z x P H I = (s + d) / (2 * roundDensity z) by
      rw [eq_div_iff (by positivity)]; linarith,
    show jetEnergy G z x P * (tensionSq G x P H + defectSq G z x P H) / roundDensity z =
      2 * (tensionSq G x P H + defectSq G z x P H) * (G x (P 1) (P 1) + G x (P I) (P I)) /
        (2 * roundDensity z) ^ 2 by rw [jetEnergy]; field_simp,
    div_pow, div_pow, ← add_div]
  gcongr
  unfold defectSq tensionSq
  nlinarith [sq_nonneg (t - c), sq_nonneg (s - d)]

/-- Where the tension is small against the derivative of the energy density, as it is at a
critical point of the perturbed energy, it is small against the defects. -/
theorem tensionSq_le {ε : ℝ} (hε : ε ^ 2 ≤ 1 / 4)
    (hτ : tensionSq G x P H * (1 + 2 * jetEnergy G z x P) ^ 2 ≤
      8 * ε ^ 2 * roundDensity z * jetEnergy G z x P * jetGradSq G z x P H) :
    tensionSq G x P H ≤ 4 * ε ^ 2 * defectSq G z x P H := by
  have hr := roundDensity_pos z
  have he := jetEnergy_nonneg (z := z) (P := P) hp
  have hg := gradSq_jetEnergy_le (z := z) (P := P) hs hp hH
  rw [le_div_iff₀ hr] at hg
  set T := tensionSq G x P H
  set D := defectSq G z x P H
  set e := jetEnergy G z x P
  have hT : 0 ≤ T := hp _
  have hD : 0 ≤ D := add_nonneg (hp _) (hp _)
  have h1 : T * (1 + 2 * e) ^ 2 ≤ 2 * ε ^ 2 * (T + D) * (1 + 2 * e) ^ 2 := by
    refine hτ.trans ?_
    calc 8 * ε ^ 2 * roundDensity z * e * jetGradSq G z x P H
        = 8 * ε ^ 2 * e * (jetGradSq G z x P H * roundDensity z) := by ring
      _ ≤ 8 * ε ^ 2 * e * (e * (T + D)) := by gcongr
      _ = 2 * ε ^ 2 * (T + D) * (2 * e) ^ 2 := by ring
      _ ≤ 2 * ε ^ 2 * (T + D) * (1 + 2 * e) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 2) ?_
        positivity
  have h2 := le_of_mul_le_mul_right h1 (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right hε hT]

/-- At a critical point of the perturbed energy the tension is small against the defects. -/
theorem tensionSq_le_of_eq {ε : ℝ} (hε : ε ^ 2 ≤ 1 / 4)
    (hτ : jetTension G x P H = -((2 * ε / (1 + 2 * jetEnergy G z x P)) •
      (jetEnergyDeriv G z x P H 1 • P 1 + jetEnergyDeriv G z x P H I • P I))) :
    tensionSq G x P H ≤ 4 * ε ^ 2 * defectSq G z x P H := by
  refine tensionSq_le hs hp hH hε ?_
  have hr := roundDensity_pos z
  have he : 0 < 1 + 2 * jetEnergy G z x P := by linarith [jetEnergy_nonneg (z := z) (P := P) hp]
  set a := jetEnergyDeriv G z x P H 1
  set b := jetEnergyDeriv G z x P H I
  have hab : G x (a • P 1 + b • P I) (a • P 1 + b • P I) ≤
      (a ^ 2 + b ^ 2) * (G x (P 1) (P 1) + G x (P I) (P I)) := by
    have h := hp (b • P 1 - a • P I)
    simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul,
      hs x (P I) (P 1)] at h ⊢
    nlinarith
  rw [show G x (P 1) (P 1) + G x (P I) (P I) = 2 * roundDensity z * jetEnergy G z x P by
    rw [jetEnergy]; field_simp] at hab
  simp only [tensionSq, jetGradSq, hτ, map_neg, map_smul, neg_apply, smul_apply, smul_eq_mul,
    neg_neg, mul_neg]
  calc _ = 4 * ε ^ 2 * G x (a • P 1 + b • P I) (a • P 1 + b • P I) := by field_simp; ring
    _ ≤ 4 * ε ^ 2 * ((a ^ 2 + b ^ 2) * (2 * roundDensity z * jetEnergy G z x P)) := by gcongr
    _ = _ := by ring

omit hs hH in
/-- Where the tension is small against the defects, the margin keeps a part of them. -/
theorem le_bochnerMargin {ε : ℝ} (hδ : 0 ≤ δ) (hk : 8 * ε ^ 2 ≤ k)
    (hτ : tensionSq G x P H ≤ 4 * ε ^ 2 * defectSq G z x P H) :
    (jetEnergy G z x P + δ) ^ (k - 1) * (k * defectSq G z x P H / (4 * roundDensity z) +
        2 * roundDensity z * jetEnergy G z x P - 2 * jetCurvature G x P / roundDensity z) ≤
      bochnerMargin G k δ z x P H := by
  have hr := roundDensity_pos z
  refine mul_le_mul_of_nonneg_left ?_
    (Real.rpow_nonneg (add_nonneg (jetEnergy_nonneg hp) hδ) _)
  have hD : 0 ≤ defectSq G z x P H := add_nonneg (hp _) (hp _)
  have : k * defectSq G z x P H / (4 * roundDensity z) ≤
      (k * defectSq G z x P H - tensionSq G x P H) / (2 * roundDensity z) := by
    rw [show k * defectSq G z x P H / (4 * roundDensity z) =
      (k * defectSq G z x P H / 2) / (2 * roundDensity z) by field_simp; ring]
    gcongr
    nlinarith [mul_le_mul_of_nonneg_right hk hD]
  linarith

end Estimates

end Riemannian.Width
