/-
The spinor `B` of a holomorphic curve is bounded by the derivatives of the unit field.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldDeriv
import Canon.Lemmas.SeibergWitten.VortexSurface.UniqueSections

/-!
# The spinor of a curve and the derivatives of the field

The spinor `B` of a normal section gives the part of the linearised equation of the holomorphic
curve that is not complex linear. It comes from the derivatives of the almost complex structure,
that is of the unit field. We show that at every point of the curve it is bounded by the covariant
derivatives of this field and its derivative in the time.

The proof compares two equations for the second covariant derivative of the section at a zero: it
is symmetric and has values in the line bundle up to derivatives of the field, and the Dirac
operator of the section is known to first order.

## Main result

* `SeibergWitten.VortexSurface.IsCurveSetting.norm_spinor_le`
-/

open Manifold SeibergWitten.LargeField Set
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

section Algebra

variable {v n : Fin 3 → ℝ} {τ ν w : ℍ[ℝ]}

/-- The symbol of the Dirac operator in a frame. -/
private theorem IsFlatFrame.sum_star_unit_mul (h : IsFlatFrame v n τ ν w) (F : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) :
    ∑ k, star (unit k) * F (unit k) = star τ * (F τ - imQ v * F (imQ v * τ)) +
      star ν * (F ν - imQ v * F (imQ v * ν)) := by
  let b : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] := LinearMap.mk₂ ℝ (fun x y => star x * F y)
    (fun x y z => by rw [star_add, add_mul])
    (fun c x y => by rw [Quaternion.star_smul, smul_mul_assoc])
    (fun x y z => by rw [map_add, mul_add]) fun c x y => by rw [map_smul, mul_smul_comm]
  have h1 := InnerProductSpace.canonicalCovariantTensor_eq_sum ℍ[ℝ] unitBasis
  rw [InnerProductSpace.canonicalCovariantTensor_eq_sum ℍ[ℝ] h.basis] at h1
  have h2 := (congrArg (TensorProduct.lift b) h1).symm
  simp only [map_sum, TensorProduct.lift.tmul, unitBasis_apply, b, LinearMap.mk₂_apply,
    h.coe_basis] at h2
  rw [h2, Fin.sum_univ_four]
  simp only [Matrix.cons_val, star_mul, star_imQ]
  noncomm_ring

/-- The algebra of the second covariant derivative `Q` at a zero where the first derivative is `D`.
It is symmetric, and has values in the line bundle up to terms of the size `ε`. The spinor `B` is
the value of the Dirac operator that is not complex linear. -/
private theorem IsFlatFrame.norm_le {B : ℍ[ℝ]} {ε : ℝ} (h : IsFlatFrame v n τ ν w)
    {Q : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]} (hQ : ∀ a b, Q a b = Q b a) {D : ℍ[ℝ] → ℍ[ℝ]}
    (hε : ∀ a b, ‖imQ v * Q a b - Q a b * imQ n‖ ≤ ε * (‖a‖ * ‖D b‖ + ‖b‖ * ‖D a‖))
    (hτ : D τ = 0 ∧ D (imQ v * τ) = 0) (hν : ‖D ν‖ = 1 ∧ ‖D (imQ v * ν)‖ = 1)
    (hQτ : ∑ k, star (unit k) * Q τ (unit k) = 0)
    (hQτ' : ∑ k, star (unit k) * Q (imQ v * τ) (unit k) = 0)
    (hQν : ∑ k, star (unit k) * (Q (imQ v * ν) (unit k) + Q ν (unit k) * imQ n) =
      (2 : ℝ) • (star ν * B * imQ n)) (hB : imQ v * B = -(B * imQ n)) : ‖B‖ ≤ 4 * ε := by
  have hm := imQ_mul_self_of_dotProduct_self h.spinorDirection
  have hmm (q : ℍ[ℝ]) : q * imQ n * imQ n = -q := by rw [mul_assoc, hm, mul_neg_one]
  have hVn (q : ℍ[ℝ]) : ‖imQ v * q‖ = ‖q‖ := by rw [norm_mul, norm_imQ h.direction, one_mul]
  have hmn (q : ℍ[ℝ]) : ‖q * imQ n‖ = ‖q‖ := by rw [norm_mul, norm_imQ h.spinorDirection, mul_one]
  obtain ⟨-, -, -, hJ, -, -, -, -⟩ := h.rules
  have hνν (q : ℍ[ℝ]) : ν * (star ν * q) = q := by
    rw [← mul_assoc, Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, h.norm_normal]
    simp
  have hJn (q : ℍ[ℝ]) : ‖ν * star τ * q‖ = ‖q‖ := by
    rw [norm_mul, norm_mul, norm_star, h.norm_normal, h.norm_base, one_mul, one_mul]
  -- the part of a spinor that is not in the line bundle
  set δ : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] := LinearMap.mulLeft ℝ (imQ v) - LinearMap.mulRight ℝ (imQ n)
  have hδ (q : ℍ[ℝ]) : δ q = imQ v * q - q * imQ n := rfl
  have hδV (q : ℍ[ℝ]) : δ (imQ v * q) = imQ v * δ q := by
    rw [hδ, hδ, mul_sub, mul_assoc (imQ v) q]
  have hδm (q : ℍ[ℝ]) : δ (q * imQ n) = δ q * imQ n := by
    rw [hδ, hδ, sub_mul, mul_assoc (imQ v) q]
  have hδn (q : ℍ[ℝ]) : ‖δ q‖ ≤ 2 * ‖q‖ := by
    rw [hδ]
    refine (norm_sub_le _ _).trans_eq ?_
    rw [hVn, hmn, two_mul]
  have hδQ (a b : ℍ[ℝ]) : ‖δ (Q a b)‖ ≤ ε * (‖a‖ * ‖D b‖ + ‖b‖ * ‖D a‖) := hε a b
  have hτ1 : ‖imQ v * τ‖ = 1 := by rw [hVn, h.norm_base]
  have hν1 : ‖imQ v * ν‖ = 1 := by rw [hVn, h.norm_normal]
  -- the second derivatives along the curve and across it
  have key {t : ℍ[ℝ]} (ht : D t = 0) (ht1 : ‖t‖ = 1)
      (hs : ∑ k, star (unit k) * Q t (unit k) = 0) :
      ‖Q (imQ v * ν) t + Q ν t * imQ n‖ ≤ 2 * ε := by
    have h0 {a : ℍ[ℝ]} (ha : D a = 0) : δ (Q t a) = 0 := by
      have h1 := hδQ t a
      rw [ha, ht, norm_zero, mul_zero, mul_zero, add_zero, mul_zero] at h1
      exact norm_le_zero_iff.1 h1
    set X := Q t ν - imQ v * Q t (imQ v * ν) with hX
    set Z := Q t τ - imQ v * Q t (imQ v * τ)
    have hZ : imQ v * Z = Z * imQ n := by
      rw [← sub_eq_zero, ← hδ, map_sub, hδV, h0 hτ.1, h0 hτ.2, mul_zero, sub_zero]
    have h1 : X = -(ν * star τ * Z) := by
      have h2 := congrArg (ν * ·) ((h.sum_star_unit_mul (Q t)).symm.trans hs)
      simp only [mul_add, hνν, mul_zero, ← mul_assoc ν (star τ)] at h2
      exact eq_neg_of_add_eq_zero_right h2
    have h2 : imQ v * X = -(X * imQ n) := by
      rw [h1, mul_neg, hJ, neg_neg, hZ, neg_mul, neg_neg, mul_assoc (ν * star τ)]
    have h3 : 2 * ‖X‖ ≤ 2 * ε := by
      have h4 : δ X = (2 : ℝ) • (imQ v * X) := by rw [hδ, h2, two_smul, sub_eq_add_neg]
      have h5 := hδQ t ν
      have h6 := hδQ t (imQ v * ν)
      rw [ht, norm_zero, mul_zero, add_zero, ht1, one_mul, hν.1, mul_one] at h5
      rw [ht, norm_zero, mul_zero, add_zero, ht1, one_mul, hν.2, mul_one] at h6
      have h7 : ‖δ X‖ = 2 * ‖X‖ := by rw [h4, norm_smul, hVn, Real.norm_two]
      rw [← h7, hX, map_sub, hδV]
      refine (norm_sub_le _ _).trans ?_
      rw [hVn]
      linarith
    have h4 : imQ v * (Q (imQ v * ν) t + Q ν t * imQ n) = δ (Q t ν) * imQ n - X := by
      rw [hQ _ t, hQ ν, hδ, hX, mul_add, sub_mul, hmm, mul_assoc]
      abel
    rw [← hVn, h4]
    refine (norm_sub_le _ _).trans ?_
    have h5 := hδQ t ν
    rw [ht, norm_zero, mul_zero, add_zero, ht1, one_mul, hν.1, mul_one] at h5
    rw [hmn]
    linarith
  have h1 := key hτ.1 h.norm_base hQτ
  have h2 := key hτ.2 hτ1 hQτ'
  set R : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] := Q (imQ v * ν) + LinearMap.mulRight ℝ (imQ n) ∘ₗ Q ν
  have hR (a : ℍ[ℝ]) : R a = Q (imQ v * ν) a + Q ν a * imQ n := rfl
  have h3 : (2 : ℝ) • (B * imQ n) = ν * star τ * (R τ - imQ v * R (imQ v * τ)) +
      (R ν - imQ v * R (imQ v * ν)) := by
    have h4 := congrArg (ν * ·) ((h.sum_star_unit_mul R).symm.trans hQν)
    simp only [mul_add, hνν, mul_smul_comm, ← mul_assoc ν (star τ), mul_assoc (star ν)] at h4
    exact h4.symm
  have h4 : δ ((2 : ℝ) • (B * imQ n)) = (4 : ℝ) • B := by
    rw [map_smul, hδm, hδ, hB, sub_mul, neg_mul, hmm]
    module
  have h5 {a : ℍ[ℝ]} (ha : ‖a‖ = 1) (ha1 : ‖D a‖ = 1) : ‖δ (R a)‖ ≤ 4 * ε := by
    have h6 := hδQ (imQ v * ν) a
    have h7 := hδQ ν a
    rw [ha, ha1, hν1, hν.2] at h6
    rw [ha, ha1, h.norm_normal, hν.1] at h7
    rw [hR, map_add, hδm]
    refine (norm_add_le _ _).trans ?_
    rw [hmn]
    linarith
  have h6 := h5 h.norm_normal hν.1
  have h7 := h5 hν1 hν.2
  have h8 : ‖(4 : ℝ) • B‖ ≤ 2 * (2 * ε + 2 * ε) + (4 * ε + 4 * ε) := by
    rw [← h4, h3, map_add]
    refine norm_add_le_of_le ((hδn _).trans ?_) ?_
    · rw [hJn]
      refine mul_le_mul_of_nonneg_left (norm_sub_le_of_le h1 ?_) zero_le_two
      rwa [hVn]
    · rw [map_sub, hδV]
      refine norm_sub_le_of_le h6 ?_
      rwa [hVn]
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at h8
  linarith

/-- Rotations do not change the symbol of the Dirac operator where it vanishes. -/
private theorem sum_star_unit_mul_sub {D : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]}
    (hD : ∑ k, star (unit k) * D (unit k) = 0) {g : ℍ[ℝ]} (hg : g.re = 0) :
    ∑ k, star (unit k) * (g * D (unit k) - D (g * unit k - unit k * g)) = 0 := by
  have h1 (x : ℍ[ℝ]) : D x = x.re • D (unit 0) + x.imI • D (unit 1) + x.imJ • D (unit 2) +
      x.imK • D (unit 3) := by
    obtain ⟨h0, h1, h2, h3⟩ := inner_unit_left x
    conv_lhs => rw [← sum_inner_unit_smul x, map_sum, Fin.sum_univ_four]
    simp only [map_smul, h0, h1, h2, h3]
  rw [Fin.sum_univ_four] at hD ⊢
  have h2 : D (unit 0) = unit 1 * D (unit 1) + unit 2 * D (unit 2) + unit 3 * D (unit 3) := by
    rw [← sub_eq_zero, ← hD]
    ext <;> simp [components_unit] <;> ring
  rw [h1 (g * unit 0 - _), h1 (g * unit 1 - _), h1 (g * unit 2 - _), h1 (g * unit 3 - _), h2]
  ext <;> simp [components_unit, hg] <;> ring

/-- The second covariant derivative of a section at a zero, for the second derivatives `S` and the
first ones `D`, with the connection `γ` of the frame and the derivatives `N` of the unit vector
`m`. -/
private def secondForm (S : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (D : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
    (γ N : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) (m : ℍ[ℝ]) : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] :=
  LinearMap.mk₂ ℝ (fun a b => S a b + (γ b * D a + γ a * D b) -
      (1 / 2 : ℝ) • ((D a * N b + D b * N a) * m) - D (γ a * b - b * γ a))
    (fun a a' b => by
      simp only [map_add, map_sub, add_apply, mul_add, add_mul, smul_add]
      abel)
    (fun c a b => by
      simp only [map_smul, map_sub, smul_apply, mul_smul_comm, smul_mul_assoc, ← smul_add]
      module)
    (fun a b b' => by
      simp only [map_add, map_sub, mul_add, add_mul, smul_add]
      abel)
    fun c a b => by
      simp only [map_smul, map_sub, mul_smul_comm, smul_mul_assoc, ← smul_add]
      module

/-- The symbol of the Dirac operator on the second covariant derivative. -/
private theorem sum_star_unit_mul_secondForm {S : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {D : ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
    (hD : ∑ k, star (unit k) * D (unit k) = 0) {γ : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]} (N : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ])
    (m : ℍ[ℝ]) {a : ℍ[ℝ]} (ha : (γ a).re = 0) :
    ∑ k, star (unit k) * secondForm S D γ N m a (unit k) = ∑ k, star (unit k) * S a (unit k) +
      ∑ k, star (unit k) * (γ (unit k) * D a - (1 / 2 : ℝ) • (D a * N (unit k) * m)) := by
  have h1 := sum_star_unit_mul_sub (D := D.toLinearMap) hD ha
  have h2 : ∑ k, star (unit k) * ((1 / 2 : ℝ) • (D (unit k) * N a * m)) = 0 := by
    simp only [mul_smul_comm, ← mul_assoc, ← Finset.sum_mul, ← Finset.smul_sum, hD, zero_mul,
      smul_zero]
  have h3 (k : Fin 4) : star (unit k) * secondForm S D γ N m a (unit k) =
      star (unit k) * S a (unit k) +
      star (unit k) * (γ (unit k) * D a - (1 / 2 : ℝ) • (D a * N (unit k) * m)) +
      (star (unit k) * (γ a * D (unit k) - D (γ a * unit k - unit k * γ a)) -
        star (unit k) * ((1 / 2 : ℝ) • (D (unit k) * N a * m))) := by
    simp only [secondForm, LinearMap.mk₂_apply, ← mul_add, ← mul_sub]
    congr 1
    rw [add_mul]
    module
  simp only [h3, Finset.sum_add_distrib, Finset.sum_sub_distrib, h2]
  rw [show ∑ k, star (unit k) * (γ a * D (unit k) - D (γ a * unit k - unit k * γ a)) = 0 from h1]
  abel

end Algebra

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

/-- The spin connection of the frame, along a tangent vector of the product. -/
private def spinForm (y : Y) : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] where
  toFun a := (1 / 2 : ℝ) • (a.imI • spinCoeff he 0 y + a.imJ • spinCoeff he 1 y +
    a.imK • spinCoeff he 2 y)
  map_add' a b := by
    simp only [Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add]
    module
  map_smul' c a := by
    simp only [Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul, smul_eq_mul,
      RingHom.id_apply]
    module

variable {he}

/-- The connection of the frame has no torsion. -/
private theorem sum_unitCommutator (y : Y) (a b : ℍ[ℝ]) :
    ∑ l, ∑ i, (⟪unit l, b⟫ * ⟪unit i, a⟫) • unitCommutator he i l y =
      spinForm he y a * b - b * spinForm he y a - (spinForm he y b * a - a * spinForm he y b) := by
  obtain ⟨h0, h1, h2, h3⟩ := inner_unit_left a
  obtain ⟨h0', h1', h2', h3'⟩ := inner_unit_left b
  have h (i j k : Fin 3) := structureFunction_swap he i j k y
  have h4 (i k : Fin 3) : structureFunction he i i k y = 0 := by linarith [h i i k]
  have h5 (j : Fin 4) : unitCommutator he 0 j y = 0 := rfl
  have h6 (j : Fin 3) : unitCommutator he j.succ 0 y = 0 := rfl
  have h7 (i j : Fin 3) : unitCommutator he i.succ j.succ y =
    ∑ l, structureFunction he i j l y • unit l.succ := rfl
  have h8 (i : Fin 3) : (spinCoeff he i y).re = 0 ∧
      (spinCoeff he i y).imI = frameLeviCivitaCoeff he i 1 2 y ∧
      (spinCoeff he i y).imJ = frameLeviCivitaCoeff he i 2 0 y ∧
      (spinCoeff he i y).imK = frameLeviCivitaCoeff he i 0 1 y := ⟨rfl, rfl, rfl, rfl⟩
  have h9 : (Fin.succ 0 : Fin 4) = 1 ∧ (Fin.succ 1 : Fin 4) = 2 ∧ (Fin.succ 2 : Fin 4) = 3 :=
    ⟨rfl, rfl, rfl⟩
  simp only [Fin.sum_univ_succ (n := 3), h5, h6, h7]
  simp only [Fin.sum_univ_three, h9, h0, h1, h2, h3, h0', h1', h2', h3', h4, h 1 0, h 2 0, h 2 1]
  ext <;> simp [components_unit, spinForm, h8]
  all_goals
    simp only [frameLeviCivitaCoeff, h4, h 1 0, h 2 0, h 2 1]
    ring

/-- The covariant derivatives of a moving field. -/
private theorem pathDeriv_add_spinForm {v : ℝ → Y → Fin 3 → ℝ}
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2) (t : ℝ)
    (y : Y) (a : ℍ[ℝ]) : pathDeriv e (fun s z => imQ (v s z)) t y a +
      (spinForm he y a * imQ (v t y) - imQ (v t y) * spinForm he y a) =
        a.re • imQ (deriv (fun s => v s y) t) + a.imI • imQ (fieldDeriv he (v t) y 0) +
          a.imJ • imQ (fieldDeriv he (v t) y 1) + a.imK • imQ (fieldDeriv he (v t) y 2) := by
  have h1 : pathDeriv e (fun s z => imQ (v s z)) t y a = imQ (pathDeriv e v t y a) := by
    refine (pathDeriv_comp (f := v) (hv.mdifferentiableAt (by simp)) imQCLM.differentiableAt
      a).trans ?_
    rw [imQCLM.fderiv]
    rfl
  have h2 (i : Fin 3) : (spinCoeff he i y).re = 0 ∧
      (spinCoeff he i y).imI = frameLeviCivitaCoeff he i 1 2 y ∧
      (spinCoeff he i y).imJ = frameLeviCivitaCoeff he i 2 0 y ∧
      (spinCoeff he i y).imK = frameLeviCivitaCoeff he i 0 1 y := ⟨rfl, rfl, rfl, rfl⟩
  have h (i j k : Fin 3) := structureFunction_swap he i j k y
  have h4 (i k : Fin 3) : structureFunction he i i k y = 0 := by linarith [h i i k]
  rw [h1]
  ext <;> simp [pathDeriv, fieldDeriv, spinForm, h2, imQ_re, imQ_imI, imQ_imJ, imQ_imK,
    Fin.sum_univ_three]
  all_goals
    simp only [frameLeviCivitaCoeff, h4, h 1 0, h 2 0, h 2 1]
    ring

/-- The terms of order zero of the Dirac operator. -/
private theorem pathDirac_const {u : (y : Y) → TangentSpace (𝓡 3) y} {P : ℝ → Y → ℍ[ℝ]} (w : ℍ[ℝ])
    (t : ℝ) (y : Y) : pathDirac he u P (fun _ _ => w) t y =
      ∑ k, star (unit k) * (spinForm he y (unit k) * w - (1 / 2 : ℝ) • (w *
        pathDeriv e (fun _ z => imQ (direction he u z)) t y (unit k) * imQ (direction he u y))) -
          (1 / 2 : ℝ) • (star (P t y) * w * imQ (direction he u y)) := by
  have h1 (k : Fin 3) : spinForm he y (unit k.succ) = (1 / 2 : ℝ) • spinCoeff he k y := by
    fin_cases k <;> simp [spinForm, unit]
  have h2 : spinForm he y (unit 0) = 0 := by simp [spinForm, unit]
  have h0 : unit = ![1, imQ ![1, 0, 0], imQ ![0, 1, 0], imQ ![0, 0, 1]] := rfl
  have h3 (k : Fin 3) : star (unit k.succ) = -imQ (Pi.single k 1) := by
    fin_cases k <;> ext <;> simp [h0, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  rw [Fin.sum_univ_succ, h2]
  simp only [h1, h3, pathDeriv_unit_succ, pathDeriv_unit_zero, deriv_const]
  simp [pathDirac, dirac, SeibergWitten.spinorDeriv, clifford, frameDeriv_fun_const]

variable {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {p : ℝ × Y}

/-- The second derivatives of a section of the line bundle at a zero. -/
private theorem imQ_mul_second_sub (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    (hσv : ∀ t y, imQ (v t y) * σ t y = σ t y * imQ (direction he u y)) (h0 : σ p.1 p.2 = 0)
    (a b : ℍ[ℝ]) : imQ (v p.1 p.2) * pathDeriv e (fun s z => derivMap e σ (s, z)) p.1 p.2 a b -
        pathDeriv e (fun s z => derivMap e σ (s, z)) p.1 p.2 a b * imQ (direction he u p.2) =
      derivMap e σ p a * pathDeriv e (fun _ z => imQ (direction he u z)) p.1 p.2 b +
        derivMap e σ p b * pathDeriv e (fun _ z => imQ (direction he u z)) p.1 p.2 a -
      (pathDeriv e (fun s z => imQ (v s z)) p.1 p.2 a * derivMap e σ p b +
        pathDeriv e (fun s z => imQ (v s z)) p.1 p.2 b * derivMap e σ p a) := by
  have hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => imQ (v p.1 p.2) :=
    imQCLM.contMDiff.comp hv
  have hM : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × Y => imQ (direction he u p.2) := imQCLM.contMDiff.comp (hn.comp contMDiff_snd)
  have hD {f g f' g' : ℝ → Y → ℍ[ℝ]}
      (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => f p.1 p.2)
      (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => g p.1 p.2)
      (hf' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => f' p.1 p.2)
      (hg' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => g' p.1 p.2) :
      pathDeriv e (fun s z => f s z * g s z + f' s z * g' s z) p.1 p.2 a =
        pathDeriv e f p.1 p.2 a * g p.1 p.2 + f p.1 p.2 * pathDeriv e g p.1 p.2 a +
          (pathDeriv e f' p.1 p.2 a * g' p.1 p.2 + f' p.1 p.2 * pathDeriv e g' p.1 p.2 a) := by
    have h1 := (hf.mdifferentiableAt (x := p) (by simp)).mul
      (hg.mdifferentiableAt (x := p) (by simp))
    have h2 := (hf'.mdifferentiableAt (x := p) (by simp)).mul
      (hg'.mdifferentiableAt (x := p) (by simp))
    rw [← pathDeriv_quaternion_mul (hf.mdifferentiableAt (by simp))
        (hg.mdifferentiableAt (by simp)),
      ← pathDeriv_quaternion_mul (hf'.mdifferentiableAt (by simp))
        (hg'.mdifferentiableAt (by simp))]
    exact pathDeriv_add (f := fun s z => f s z * g s z) (g := fun s z => f' s z * g' s z) h1 h2 a
  have hV1 := contMDiff_pathDeriv (f := fun s z => imQ (v s z)) he hV b
  have hM1 := contMDiff_pathDeriv (f := fun _ z => imQ (direction he u z)) he hM b
  have hA1 := contMDiff_pathDeriv he hσ b
  have h1 : (fun s z => pathDeriv e (fun s z => imQ (v s z)) s z b * σ s z +
      imQ (v s z) * pathDeriv e σ s z b) = fun s z => pathDeriv e σ s z b * imQ (direction he u z) +
        σ s z * pathDeriv e (fun _ z => imQ (direction he u z)) s z b :=
    funext fun s => funext fun z => pathDeriv_line hn hv hσ hσv (s, z) b
  have h2 := congrArg (fun f => pathDeriv e f p.1 p.2 a) h1
  rw [hD hV1 hσ hV hA1] at h2
  rw [hD hA1 hM hσ hM1, h0, ← pathDeriv_derivMap_apply hσ he] at h2
  simp only [mul_zero, zero_mul, zero_add, add_zero] at h2
  rw [derivMap_apply, derivMap_apply]
  linear_combination (norm := abel) h2

variable (hS : IsCurveSetting he u v Ω σ P B d foot R) (hp : p ∈ interior Ω) (h0 : σ p.1 p.2 = 0)

include hS hp h0

/-- The derivative of the Dirac operator along the curve. -/
private theorem sum_star_unit_mul_second_tangent {a : ℍ[ℝ]} (ha : derivMap e σ p a = 0) :
    ∑ k, star (unit k) * pathDeriv e (fun s z => derivMap e σ (s, z)) p.1 p.2 a (unit k) = 0 := by
  have hσ := hS.isNormalSection
  have hn := contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (hS.field_ne_zero y)
  obtain ⟨b, rfl⟩ := hS.isRetraction.exists_apply_eq hσ.contMDiff h0 ha
  let Φ : (ℍ[ℝ] →L[ℝ] ℍ[ℝ]) →L[ℝ] ℍ[ℝ] := ∑ k, (ContinuousLinearMap.mul ℝ ℍ[ℝ] (star (unit k))).comp
    (ContinuousLinearMap.apply ℝ ℍ[ℝ] (unit k))
  have hΦ (L : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) : Φ L = ∑ k, star (unit k) * L (unit k) := by simp [Φ]
  have hA := (contMDiff_derivMap (he := he) hσ.contMDiff).mdifferentiableAt (x := p) (by simp)
  have h1 := pathDeriv_comp (e := e) (f := fun s z => derivMap e σ (s, z)) (g := Φ) (t := p.1)
    (y := p.2) hA Φ.differentiableAt (R p.1 p.2 b)
  rw [Φ.fderiv, hΦ] at h1
  rw [← h1]
  refine hS.isRetraction.pathDeriv_eq_zero (g := fun s z => Φ (derivMap e σ (s, z)))
    (Φ.differentiableAt.mdifferentiableAt.comp p hA) hσ.contMDiff.continuous h0 ?_ b
  filter_upwards [isOpen_interior.mem_nhds hp] with q hq hq0
  rw [hΦ]
  exact sum_star_unit_mul_eq_zero (L := (derivMap e σ q).toLinearMap) (hS.dotProduct_self _ _)
    (hσ.derivMap_imQ_mul hn hn1 hS.contMDiff hS.dotProduct_self hq0 (interior_subset hq))

/-- The derivative of the Dirac operator along normal vectors. -/
private theorem sum_star_unit_mul_second_normal {w : ℍ[ℝ]}
    (hw : imQ (v p.1 p.2) * w = w * imQ (direction he u p.2)) :
    ∑ k, star (unit k) * pathDeriv e (fun s z => derivMap e σ (s, z)) p.1 p.2
      (normalVector e σ p.1 p.2 w) (unit k) = star (normalVector e σ p.1 p.2 w) * B p.1 p.2 -
        pathDirac he u P (fun _ _ => w) p.1 p.2 := by
  have hσ := hS.isNormalSection
  have hn := contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (hS.field_ne_zero y)
  let N (s : ℝ) (z : Y) : ℍ[ℝ] := alphaMap (v s z) (direction he u z) w
  have hNw : N p.1 p.2 = w := (isProj_alphaMap (hS.dotProduct_self p.1 p.2) (hn1 p.2)).map_id w hw
  have h1 := curveOperator_eq_sum hn hS.contMDiff hσ h0 hp (N := N)
    fun t y => imQ_mul_alphaPart (hS.dotProduct_self t y) (hn1 y)
  rw [curveOperator, pathDirac_eq_add, hNw] at h1
  simp only [_root_.sub_apply, mul_sub, Finset.sum_sub_distrib] at h1
  linear_combination (norm := abel) h1

/-- **The spinor `B`** at a point of the curve is bounded by the covariant derivatives of the unit
field and its derivative in the time. -/
theorem IsCurveSetting.norm_spinor_le : ‖B p.1 p.2‖ ≤
    4 * (∑ i, ‖imQ (fieldDeriv he (v p.1) p.2 i)‖ + ‖imQ (deriv (fun s => v s p.2) p.1)‖) := by
  have hσ := hS.isNormalSection
  have hv := hS.contMDiff
  have hv1 := hS.dotProduct_self
  have hp' := interior_subset hp
  have hn := contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (hS.field_ne_zero y)
  have hDv := hσ.derivMap_imQ_mul hn hn1 hv hv1 h0 hp'
  have hDn := hσ.imQ_mul_derivMap hn hv h0
  -- a frame at the point
  obtain ⟨w, hw, hw1⟩ : ∃ w : ℍ[ℝ], imQ (v p.1 p.2) * w = w * imQ (direction he u p.2) ∧
      ‖w‖ = 1 := by
    obtain ⟨q, hq⟩ := exists_alphaPart_ne_zero (v p.1 p.2) (direction he u p.2)
    exact ⟨‖alphaPart (v p.1 p.2) (direction he u p.2) q‖⁻¹ • alphaPart _ _ q, by
      rw [mul_smul_comm, imQ_mul_alphaPart (hv1 _ _) (hn1 _), smul_mul_assoc],
        norm_smul_inv_norm hq⟩
  set ν := normalVector e σ p.1 p.2 w with hν
  obtain ⟨τ, h⟩ := exists_isFlatFrame (hv1 p.1 p.2) (hn1 p.2)
    ((hσ.norm_normalVector h0 hp' hw).trans hw1) hw1 hw
  have hDν : derivMap e σ p ν = w := hσ.derivMap_normalVector hn hv h0 hp' hw
  have hDτ : derivMap e σ p τ = 0 := by
    rw [derivMap_apply, hσ.pathDeriv_eq_sub hn hn1 hv hv1 h0 hp' hw hw1, ← hν, real_inner_comm,
      h.inner_eq, inner_imQ_mul, real_inner_comm, h.inner_mul_eq]
    simp
  have hDτ' : derivMap e σ p (imQ (v p.1 p.2) * τ) = 0 := by rw [hDv, hDτ, mul_zero, neg_zero]
  have hDν' : derivMap e σ p (imQ (v p.1 p.2) * ν) = -(w * imQ (direction he u p.2)) := by
    rw [hDv, hDν, hw]
  have hD0 : ∑ k, star (unit k) * derivMap e σ p (unit k) = 0 :=
    sum_star_unit_mul_eq_zero (L := (derivMap e σ p).toLinearMap) (hv1 _ _) hDv
  have hγ (a : ℍ[ℝ]) : (spinForm he p.2 a).re = 0 := by
    have h1 (i : Fin 3) : (spinCoeff he i p.2).re = 0 := rfl
    simp [spinForm, h1]
  set m := imQ (direction he u p.2) with hm
  set N := pathDerivHom e (fun _ z => imQ (direction he u z)) p.1 p.2
  set S := pathDerivHom e (fun s z => derivMap e σ (s, z)) p.1 p.2
  have hm2 : m * m = -1 := imQ_mul_self_of_dotProduct_self (hn1 _)
  have hN (b : ℍ[ℝ]) : m * N b * m = N b := by
    have hM : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ])
        (fun q : ℝ × Y => imQ (direction he u q.2)) p :=
      ((imQCLM.contMDiff.comp hn).comp contMDiff_snd).mdifferentiable (by simp) _
    have h1 := pathDeriv_quaternion_mul (e := e) (f := fun _ z => imQ (direction he u z))
      (g := fun _ z => imQ (direction he u z)) hM hM b
    have h2 : (fun (_ : ℝ) z => imQ (direction he u z) * imQ (direction he u z)) =
        fun _ _ => (-1 : ℍ[ℝ]) := funext₂ fun _ z => imQ_mul_self_of_dotProduct_self (hn1 z)
    rw [h2, pathDeriv_const] at h1
    have h3 : m * N b = -(N b * m) := eq_neg_of_add_eq_zero_right h1.symm
    rw [h3, neg_mul, mul_assoc, hm2, mul_neg_one, neg_neg]
  -- the second covariant derivative
  have hSs (a b : ℍ[ℝ]) : S a b - S b a = derivMap e σ p (spinForm he p.2 a * b -
      b * spinForm he p.2 a - (spinForm he p.2 b * a - a * spinForm he p.2 b)) := by
    have h1 := pathDeriv_fieldCommutator he hσ.contMDiff (b := fun _ _ => a) (c := fun _ _ => b)
      contMDiff_const contMDiff_const p.1 p.2
    rw [fieldCommutator, pathDeriv_const, pathDeriv_const, sub_zero, zero_add, sum_unitCommutator,
      ← pathDeriv_derivMap_apply hσ.contMDiff he, ← pathDeriv_derivMap_apply hσ.contMDiff he,
      ← derivMap_apply] at h1
    exact h1.symm
  have hsum {w' : ℍ[ℝ]} (hw' : imQ (v p.1 p.2) * w' = w' * m) :
      ∑ k, star (unit k) * secondForm S (derivMap e σ p) (spinForm he p.2) N m
        (normalVector e σ p.1 p.2 w') (unit k) = star (normalVector e σ p.1 p.2 w') * B p.1 p.2 +
          (1 / 2 : ℝ) • (star (P p.1 p.2) * w' * m) := by
    have h1 : ∑ k, star (unit k) * S (normalVector e σ p.1 p.2 w') (unit k) =
        star (normalVector e σ p.1 p.2 w') * B p.1 p.2 -
          (∑ k, star (unit k) * (spinForm he p.2 (unit k) * w' - (1 / 2 : ℝ) •
            (w' * N (unit k) * m)) - (1 / 2 : ℝ) • (star (P p.1 p.2) * w' * m)) :=
      (sum_star_unit_mul_second_normal hS hp h0 hw').trans (by rw [pathDirac_const]; rfl)
    rw [sum_star_unit_mul_secondForm hD0 N m (hγ _), hσ.derivMap_normalVector hn hv h0 hp' hw', h1]
    abel
  have hSτ {a : ℍ[ℝ]} (ha : derivMap e σ p a = 0) : ∑ k, star (unit k) * S a (unit k) = 0 :=
    sum_star_unit_mul_second_tangent hS hp h0 ha
  have hE (a : ℍ[ℝ]) : ‖pathDeriv e (fun s z => imQ (v s z)) p.1 p.2 a + (spinForm he p.2 a *
      imQ (v p.1 p.2) - imQ (v p.1 p.2) * spinForm he p.2 a)‖ ≤ (∑ i, ‖imQ (fieldDeriv he (v p.1)
        p.2 i)‖ + ‖imQ (deriv (fun s => v s p.2) p.1)‖) * ‖a‖ := by
    have h1 (k : Fin 4) : |⟪unit k, a⟫| ≤ ‖a‖ := by
      refine (abs_real_inner_le_norm _ _).trans_eq ?_
      rw [← unitBasis_apply, unitBasis.norm_eq_one, one_mul]
    obtain ⟨h2, h3, h4, h5⟩ := inner_unit_left a
    rw [pathDeriv_add_spinForm hv, Fin.sum_univ_three, ← h2, ← h3, ← h4, ← h5]
    have h6 (k : Fin 4) (q : ℍ[ℝ]) : ‖⟪unit k, a⟫ • q‖ ≤ ‖a‖ * ‖q‖ := by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (h1 k) (norm_nonneg _)
    refine (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le (h6 _ _) (h6 _ _)) (h6 _ _))
      (h6 _ _)).trans_eq ?_
    ring
  refine h.norm_le (Q := secondForm S (derivMap e σ p) (spinForm he p.2) N m)
    (D := derivMap e σ p) (fun a b => ?_) (fun a b => ?_) ⟨hDτ, hDτ'⟩ ⟨?_, ?_⟩ ?_ ?_ ?_
    (hσ.imQ_mul_spinor _ _)
  · have h1 := hSs a b
    rw [map_sub] at h1
    simp only [secondForm, LinearMap.mk₂_apply]
    rw [add_comm (derivMap e σ p b * N a)]
    linear_combination (norm := abel) h1
  · have h1 : imQ (v p.1 p.2) * S a b - S a b * m =
        derivMap e σ p a * N b + derivMap e σ p b * N a -
          (pathDeriv e (fun s z => imQ (v s z)) p.1 p.2 a * derivMap e σ p b +
            pathDeriv e (fun s z => imQ (v s z)) p.1 p.2 b * derivMap e σ p a) :=
      imQ_mul_second_sub hn hv hσ.contMDiff hσ.imQ_mul h0 a b
    have h2 (g c : ℍ[ℝ]) :
        g * derivMap e σ p c * m = g * imQ (v p.1 p.2) * derivMap e σ p c := by
      rw [mul_assoc, ← hDn, mul_assoc]
    have h3 (c c' : ℍ[ℝ]) : imQ (v p.1 p.2) * (derivMap e σ p c * N c' * m) =
        derivMap e σ p c * N c' := by
      rw [← mul_assoc, ← mul_assoc, hDn, mul_assoc (derivMap e σ p c),
        mul_assoc (derivMap e σ p c), hN]
    have h4 (c c' : ℍ[ℝ]) : derivMap e σ p c * N c' * m * m = -(derivMap e σ p c * N c') := by
      rw [mul_assoc, hm2, mul_neg_one]
    have h5 : imQ (v p.1 p.2) * secondForm S (derivMap e σ p) (spinForm he p.2) N m a b -
        secondForm S (derivMap e σ p) (spinForm he p.2) N m a b * m =
      -((pathDeriv e (fun s z => imQ (v s z)) p.1 p.2 a + (spinForm he p.2 a *
        imQ (v p.1 p.2) - imQ (v p.1 p.2) * spinForm he p.2 a)) * derivMap e σ p b +
      (pathDeriv e (fun s z => imQ (v s z)) p.1 p.2 b + (spinForm he p.2 b *
        imQ (v p.1 p.2) - imQ (v p.1 p.2) * spinForm he p.2 b)) * derivMap e σ p a) := by
      simp only [secondForm, LinearMap.mk₂_apply, mul_add, mul_sub, add_mul, sub_mul,
        mul_smul_comm, smul_mul_assoc, hDn, h2, h3, h4, ← mul_assoc (imQ _) (spinForm he p.2 _)]
      linear_combination (norm := module) h1
    rw [h5, norm_neg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, mul_add, ← mul_assoc, ← mul_assoc]
    gcongr
    exacts [hE a, hE b]
  · rw [hDν, hw1]
  · rw [hDν', norm_neg, norm_mul, hw1, one_mul, norm_imQ (hn1 _)]
  · rw [sum_star_unit_mul_secondForm hD0 N m (hγ _), hDτ, hSτ hDτ]
    simp
  · rw [sum_star_unit_mul_secondForm hD0 N m (hγ _), hDτ', hSτ hDτ']
    simp
  · have h1 : normalVector e σ p.1 p.2 (-(w * m)) = imQ (v p.1 p.2) * ν := by
      rw [normalVector_eq_adjoint, map_neg, ← normalVector_eq_adjoint,
        hσ.normalVector_mul_imQ hn hn1 hv hv1 h0 hp' hw, neg_neg]
    have h2 := hsum hw
    have h3 := hsum (w' := -(w * m)) (by rw [mul_neg, ← mul_assoc, hw, neg_mul])
    rw [h1] at h3
    simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
    rw [h3, h2, star_mul, star_imQ, mul_neg, neg_mul, mul_assoc _ (imQ _), hσ.imQ_mul_spinor]
    simp only [add_mul, mul_neg, neg_mul, neg_neg, smul_mul_assoc, mul_assoc, hm2, ← hm]
    simp only [← mul_assoc]
    module

end SeibergWitten.VortexSurface
