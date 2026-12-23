/-
A sphere of representations in rank two and degree zero.
-/
import Canon.Lemmas.Supplements.PrequantumIntegrality.Irreducible
import Canon.Lemmas.Supplements.PrequantumIntegrality.TwistedSphere
import Canon.Lemmas.FurtherNotions.PrequantumIntegrality.Integrality
import Canon.Lemmas.QuantumRep.SUnBlock

/-!
# A sphere of representations in rank two and degree zero

Two matrices of `SU(2)` run from `1` to `-1` and from `1` to `1` so that their commutator runs once
through the diagonal matrices.  On the way they do not commute.  They are the values on one handle,
and the same matrices in the opposite order are those on another one.  The twists by the diagonal
matrices make a sphere whose two poles are central representations.

## Main results

* `Supplements.RankTwo.commutator_value`: the commutator.
* `Supplements.RankTwo.exists_int`: the area of the sphere under the curvature form of a line
  bundle over the moduli space.
-/

open FurtherTheory.Faithful FlatConnection Matrix QuantumRep.SUn Set
open FurtherNotions.PrequantumIntegrality Supplements.PrequantumIntegrality
open scoped commutatorElement ContDiff Manifold Matrix.Norms.L2Operator

noncomputable section

namespace Supplements.RankTwo

/-- The matrix of `SU(2)` with the first row `α`, `β`. -/
def ofRow (α β : ℂ) (h : α * star α + β * star β = 1) : specialUnitaryGroup (Fin 2) ℂ :=
  ⟨!![α, β; -star β, star α], by
    refine mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff.2 (Matrix.ext fun i j => ?_), ?_⟩
    · fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two] at h ⊢ <;>
        first | ring1 | linear_combination h
    · rw [det_fin_two_of]
      linear_combination h⟩

/-- Half of the angle of the commutator. -/
def angle (x : ℝ) : ℝ := Real.pi / 2 - 2 * Real.arctan (Real.cos x)

/-- A square root of the first eigenvalue of the commutator. -/
def phase (x : ℝ) : ℂ := Complex.exp (angle x * Complex.I)

/-- The phase is a unit. -/
theorem phase_mul_star (x : ℝ) : phase x * star (phase x) = 1 := by
  rw [phase, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp

/-- The phase is a rational function of the cosine. -/
theorem phase_mul (x : ℝ) : phase x * (1 + Real.cos x ^ 2) =
    2 * Real.cos x + Real.sin x ^ 2 * Complex.I := by
  have h1 := Real.cos_sq_arctan (Real.cos x)
  have h2 := Real.tan_mul_cos (Real.cos_arctan_pos (Real.cos x)).ne'
  have h3 : (0 : ℝ) < 1 + Real.cos x ^ 2 := by positivity
  rw [Real.tan_arctan] at h2
  have h4 : Real.cos (angle x) * (1 + Real.cos x ^ 2) = 2 * Real.cos x := by
    rw [angle, Real.cos_pi_div_two_sub, Real.sin_two_mul, ← h2]
    field_simp at h1
    linear_combination 2 * Real.cos x * h1
  have h5 : Real.sin (angle x) * (1 + Real.cos x ^ 2) = Real.sin x ^ 2 := by
    rw [angle, Real.sin_pi_div_two_sub, Real.cos_two_mul, h1, Real.sin_sq]
    field_simp
    ring
  rw [phase, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_pow (Real.sin x), ← h5]
  linear_combination (norm := (push_cast; ring)) congrArg Complex.ofReal h4

/-- The conjugate of the phase. -/
theorem star_phase_mul (x : ℝ) : star (phase x) * (1 + Real.cos x ^ 2) =
    2 * Real.cos x - Real.sin x ^ 2 * Complex.I := by
  have h := congrArg star (phase_mul x)
  simp only [star_mul', star_add, star_pow, Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
    map_one, Complex.conj_ofNat] at h
  rw [Complex.star_def, h]
  ring

/-- The first matrix. -/
def firstValue (x : ℝ) : specialUnitaryGroup (Fin 2) ℂ :=
  ofRow (Real.cos x + Real.sin x ^ 2 / 2 * Complex.I)
    (√3 * Real.sin x / 2 - Real.sin x * Real.cos x / 2 * Complex.I) (by
      have h1 : (√3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
      have h2 : (Real.sin x : ℂ) ^ 2 + Real.cos x ^ 2 = 1 := by
        exact_mod_cast Real.sin_sq_add_cos_sq x
      simp only [star_mul', star_add, star_sub, star_div₀, star_pow, Complex.star_def,
        Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofNat]
      linear_combination (1 + (Real.sin x : ℂ) ^ 2 / 4) * h2 + (Real.sin x : ℂ) ^ 2 / 4 * h1 -
        (Real.sin x ^ 4 / 4 + Real.sin x ^ 2 * Real.cos x ^ 2 / 4) * Complex.I_sq)

/-- The second matrix. -/
def secondValue (x : ℝ) : specialUnitaryGroup (Fin 2) ℂ :=
  ofRow (Real.cos x * star (phase x)) (Real.sin x * star (phase x)) (by
    have h2 : (Real.sin x : ℂ) ^ 2 + Real.cos x ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq x
    have h3 := phase_mul_star x
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_conj] at h3 ⊢
    linear_combination h2 + (Real.sin x ^ 2 + Real.cos x ^ 2) * h3)

/-- **The commutator of the two matrices** is diagonal. -/
theorem commutator_value (x : ℝ) : ⁅firstValue x, secondValue x⁆ =
    suExp ((2 * angle x / Real.pi) • torusVec (Pi.single 0 (1 : ℝ))) := by
  have h1 := phase_mul_star x
  have h2 := phase_mul x
  have h3 := star_phase_mul x
  have h5 : (suExp (torusVec ((2 * angle x / Real.pi) • Pi.single 0 (1 : ℝ)))).1 =
      !![phase x ^ 2, 0; 0, star (phase x) ^ 2] := by
    have h6 : ∀ y : Fin 2 → ℂ, diagonal y = !![y 0, 0; 0, y 1] := fun y => by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    have h7 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [coe_suExp_torusVec, h6, Complex.star_def, phase, ← Complex.exp_conj, ← Complex.exp_nat_mul,
      ← Complex.exp_nat_mul]
    simp
    constructor
    · congr 1
      field_simp
      ring
    · congr 1
      field_simp
  rw [commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, ← map_smul]
  refine Subtype.ext ?_
  rw [Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_mul, h5]
  simp only [firstValue, secondValue, ofRow, star_mul', star_add, star_sub, star_div₀, star_pow,
    Complex.star_def, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofNat,
    Complex.conj_conj] at h1 h3 ⊢
  generalize phase x = e at *
  generalize (starRingEnd ℂ) e = f at *
  generalize (Real.cos x : ℂ) = c at *
  generalize (Real.sin x : ℂ) = r at *
  generalize (√3 : ℂ) = q at *
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination c * (e / 2 * h3 - f / 2 * h2) - e * (c * (c + r ^ 2 / 2 * Complex.I) -
      r * (r * c / 2 * Complex.I + q * r / 2)) * h1
  · linear_combination r / 2 * (e * h3 - f * h2) - e * (c * (q * r / 2 - r * c / 2 * Complex.I) +
      r * (c - r ^ 2 / 2 * Complex.I)) * h1
  · linear_combination r / 2 * (e * h3 - f * h2) + f * (r * (c + r ^ 2 / 2 * Complex.I) +
      c * (r * c / 2 * Complex.I + q * r / 2)) * h1
  · linear_combination c / 2 * (f * h2 - e * h3) + f * (r * (q * r / 2 - r * c / 2 * Complex.I) -
      c * (c - r ^ 2 / 2 * Complex.I)) * h1

/-- The two matrices have no common invariants in the Lie algebra between the ends of the path. -/
theorem eq_zero_of_value {x : ℝ} (hx : Real.sin x ≠ 0) {B : suAlgebra 2}
    (h1 : suAd 2 (firstValue x) B = B) (h2 : suAd 2 (secondValue x) B = B) : B = 0 := by
  have h3 : ∀ {W : specialUnitaryGroup (Fin 2) ℂ}, suAd 2 W B = B → W.1 * B.1 = B.1 * W.1 :=
    fun {W} hW => by
      conv_rhs => rw [← hW]
      rw [coe_suAd, mul_assoc, su_star_mul, mul_one]
  have h4 := h3 h1
  have h5 := h3 h2
  have h6 := B.2.2
  have h7 := star_phase_mul x
  have h8 := phase_mul x
  have h9 : (Real.sin x : ℂ) ^ 2 + Real.cos x ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq x
  have hr : (Real.sin x : ℂ) ≠ 0 := by exact_mod_cast hx
  have hc : (2 + √3) * Real.cos x - Complex.I ≠ 0 := fun h => by
    simpa [-Complex.ofReal_cos] using congrArg Complex.im h
  have hq : √3 - Real.cos x * Complex.I ≠ 0 := fun h => by
    simpa [-Complex.ofReal_cos] using congrArg Complex.re h
  rw [trace_fin_two] at h6
  simp only [firstValue, secondValue, ofRow, star_mul', star_add, star_sub, star_div₀, star_pow,
    Complex.star_def, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofNat,
    Complex.conj_conj] at h4 h5 h7
  have e1 := congrFun (congrFun h4 0) 0
  have e2 := congrFun (congrFun h4 0) 1
  have e3 := congrFun (congrFun h5 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin] at e1 e2 e3
  generalize (starRingEnd ℂ) (phase x) = f at *
  generalize phase x = e at *
  generalize (Real.cos x : ℂ) = c at *
  generalize (Real.sin x : ℂ) = r at *
  generalize (√3 : ℂ) = q at *
  have hX : B.1 0 0 = 0 := by
    refine (mul_eq_zero.1 (?_ : B.1 0 0 * (r * ((2 + q) * c - Complex.I)) = 0)).resolve_right
      (mul_ne_zero hr hc)
    linear_combination -1 / 2 * ((1 + c ^ 2) * e3 - (c * B.1 0 1 + r * B.1 1 1 - r * B.1 0 0) * h7 +
      c * B.1 0 1 * h8 - r * (2 * c - r ^ 2 * Complex.I) * h6) -
      c * (e2 - (q * r / 2 - r * c / 2 * Complex.I) * h6) + r * B.1 0 0 * Complex.I * h9
  have hW : B.1 1 1 = 0 := by rwa [hX, zero_add] at h6
  have hY : B.1 0 1 = 0 := by
    refine (mul_eq_zero.1 (?_ : B.1 0 1 * (r ^ 2 * Complex.I) = 0)).resolve_right
      (mul_ne_zero (pow_ne_zero 2 hr) Complex.I_ne_zero)
    rw [hX, hW] at e2
    linear_combination e2
  have hZ : B.1 1 0 = 0 := by
    refine (mul_eq_zero.1 (?_ : B.1 1 0 * (r * (q - c * Complex.I)) = 0)).resolve_right
      (mul_ne_zero hr hq)
    rw [hX, hY] at e1
    linear_combination 2 * e1
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  fin_cases i <;> fin_cases j
  exacts [hX, hY, hZ, hW]

/-- The angle is smooth. -/
theorem contDiff_angle : ContDiff ℝ ∞ angle :=
  contDiff_const.sub (contDiff_const.mul (Real.contDiff_arctan.comp Real.contDiff_cos))

/-- A matrix with a smooth first row is smooth. -/
theorem contDiff_ofRow {α β : ℝ → ℂ} (h : ∀ x, α x * star (α x) + β x * star (β x) = 1)
    (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β) :
    ContDiff ℝ ∞ fun x => (ofRow (α x) (β x) (h x)).1 := by
  have h1 : ∀ {a : ℝ → ℂ}, ContDiff ℝ ∞ a → ContDiff ℝ ∞ fun x => star (a x) := fun ha =>
    (starL' ℝ : ℂ ≃L[ℝ] ℂ).contDiff.comp ha
  refine (Matrix.ofLinearEquiv ℝ : (Fin 2 → Fin 2 → ℂ) ≃ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
    |>.toLinearMap.toContinuousLinearMap.contDiff.comp
      (contDiff_pi.2 fun i => contDiff_pi.2 fun j => ?_)
  fin_cases i <;> fin_cases j
  exacts [hα, hβ, (h1 hβ).neg, h1 hα]

/-- The two matrices are smooth. -/
theorem contDiff_value : ContDiff ℝ ∞ (fun x => (firstValue x).1) ∧
    ContDiff ℝ ∞ fun x => (secondValue x).1 := by
  have hr : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun x => (f x : ℂ) := fun hf =>
    Complex.ofRealCLM.contDiff.comp hf
  have hc := hr Real.contDiff_cos
  have hs := hr Real.contDiff_sin
  have hp : ContDiff ℝ ∞ fun x => star (phase x) :=
    (starL' ℝ : ℂ ≃L[ℝ] ℂ).contDiff.comp
      (Complex.contDiff_exp.comp ((hr contDiff_angle).mul contDiff_const))
  exact ⟨contDiff_ofRow _ (hc.add (((hs.pow 2).div_const 2).mul contDiff_const))
    (((contDiff_const.mul hs).div_const 2).sub (((hs.mul hc).div_const 2).mul contDiff_const)),
    contDiff_ofRow _ (hc.mul hp) (hs.mul hp)⟩

/-- The two matrices are diagonal at the ends of the path. -/
theorem commute_value {x : ℝ} (hx : Real.sin x = 0) (y : Fin 2 → ℂ) :
    Commute (diagonal y) (firstValue x).1 ∧ Commute (diagonal y) (secondValue x).1 := by
  have h : ∀ α β h, β = 0 → Commute (diagonal y) (ofRow α β h).1 := fun α β h hβ => by
    subst hβ
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [ofRow, mul_comm]
  exact ⟨h _ _ _ (by simp [hx]), h _ _ _ (by simp [hx])⟩

variable {g : ℕ}

/-- The values at the generators: the two matrices on the first handle, and in the opposite order on
the second one. -/
def valueTuple (g : ℕ) (x : ℝ) : Tuple g 2 := fun i =>
  if i.1.val = 0 then ![firstValue x, secondValue x] i.2
  else if i.1.val = 1 then ![secondValue x, firstValue x] i.2 else 1

/-- The value at the relator. -/
theorem lift_valueTuple (hg : 2 ≤ g) (x : ℝ) :
    FreeGroup.lift (valueTuple g x) (FreeGroup.mk (surfaceWord g)) = 1 := by
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le' hg
  rw [lift_surfaceWord fun i k => by simp [valueTuple]]
  simp [valueTuple, commutatorElement_def, mul_assoc]

/-- The twists of the first handle are irreducible between the ends of the path. -/
theorem isIrreducible_twisted (hg : 0 < g) {f : ℝ → ℝ} {s : ℝ} (hs : Real.sin (f s) ≠ 0)
    (X : suAlgebra 2) (t : ℝ) :
    IsIrreducible (twisted (fun s => valueTuple g (f s)) (Pi.single ⟨0, hg⟩ 1) X (s, t)) := by
  refine (isIrreducible_iff two_pos _).2 fun B hB => ?_
  set u := suExp (t • X)
  have h1 : ∀ k, suAd 2 (![firstValue (f s), secondValue (f s)] k) (suAd 2 u⁻¹ B) = suAd 2 u⁻¹ B :=
    fun k => by
      have h2 : suAd 2 (u * ![firstValue (f s), secondValue (f s)] k * u⁻¹) B = B := by
        simpa [twisted, valueTuple] using hB (⟨0, hg⟩, k)
      conv_rhs => rw [← h2]
      simp only [← Module.End.mul_apply, ← map_mul, ← mul_assoc, inv_mul_cancel, one_mul]
  have h2 := congrArg (suAd 2 u) (eq_zero_of_value hs (h1 0) (h1 1))
  rwa [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply,
    map_zero] at h2

variable [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g 2))) (irreducibleModuli g 2 0)]
  [IsManifold (𝓡 (moduliDim g 2)) ∞ (irreducibleModuli g 2 0)] {K : ℝ}
  {Ω : Π m : irreducibleModuli g 2 0, TangentSpace (𝓡 (moduliDim g 2)) m →L[ℝ]
    TangentSpace (𝓡 (moduliDim g 2)) m →L[ℝ] ℝ} {P : Type*} [TopologicalSpace P] [T2Space P]
  [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g 2 + 1))) P]
  [IsManifold (𝓡 (moduliDim g 2 + 1)) ∞ P] [MulAction Circle P] {π : P → irreducibleModuli g 2 0}
  {θ : Π p : P, TangentSpace (𝓡 (moduliDim g 2 + 1)) p →L[ℝ] ℝ} {Y : Type*} [TopologicalSpace Y]
  [T2Space Y] [MulAction Circle Y] [ContinuousSMul Circle Y] {ι : P → Y}

/-- **The area of the sphere**: in rank two and degree zero, twice an integral multiple of the
pairing of Atiyah and Bott is the curvature form of a line bundle over the moduli space. -/
theorem exists_int (hA : IsModuliAtlas g 2 0) (hΩ : IsAtiyahBottForm K Ω) (hg : 2 ≤ g)
    (h : IsCircleConnection (E := EuclideanSpace ℝ (Fin (moduliDim g 2)))
      (fun (t : ℝ) (p : P) => Circle.exp t • p) π θ) (hπ : Function.Surjective π)
    (hc : HasCurvatureForm (𝓡 (moduliDim g 2 + 1)) θ fun p v w => Ω (π p)
      (mfderiv (𝓡 (moduliDim g 2 + 1)) (𝓡 (moduliDim g 2)) π p v)
      (mfderiv (𝓡 (moduliDim g 2 + 1)) (𝓡 (moduliDim g 2)) π p w))
    (hY : ∀ (c : Circle) (p : Y), c • p = p → c = 1) (hι : Function.Injective ι)
    (hιs : ∀ (c : Circle) p, ι (c • p) = c • ι p) (hL : HasHorizontalLifts π θ ι) :
    ∃ m : ℤ, K = 2 * m := by
  have hg' : 0 < g := by omega
  let f : ℝ → ℝ := fun s => Real.pi * Real.smoothTransition s
  have hf : ContDiff ℝ ∞ f := contDiff_const.mul Real.smoothTransition.contDiff
  have hf0 : ∀ s ≤ 0, f s = 0 := fun s hs => by
    simp [f, Real.smoothTransition.zero_of_nonpos hs]
  have hf1 : ∀ s, 1 ≤ s → f s = Real.pi := fun s hs => by
    simp [f, Real.smoothTransition.one_of_one_le hs]
  have hX := suExp_torusVec_intCast (Pi.single 0 1 : Fin 2 → ℤ)
  have hX' : (fun j => ((Pi.single 0 1 : Fin 2 → ℤ) j : ℝ)) = Pi.single 0 (1 : ℝ) := by
    funext j
    simp [Pi.single_apply]
  rw [hX'] at hX
  obtain ⟨m, hm⟩ := exists_int_of_twisted hA hΩ hg' h hπ hc hY hι hιs hL
    (p := fun s => valueTuple g (f s)) (X := torusVec (Pi.single 0 (1 : ℝ)))
    (L := torusVec (Pi.single 0 (1 : ℝ))) (γ := fun s => 2 * angle (f s) / Real.pi)
    (fun x => by
      obtain ⟨i, k⟩ := x
      have h1 := contDiff_value.1.comp hf
      have h2 := contDiff_value.2.comp hf
      simp only [valueTuple]
      split_ifs
      · fin_cases k
        exacts [h1, h2]
      · fin_cases k
        exacts [h2, h1]
      · exact contDiff_const)
    (fun s => (lift_valueTuple hg _).trans (Deformation.centre_zero 2).symm)
    ((contDiff_const.mul (contDiff_angle.comp hf)).div_const _)
    (fun s hs => by simp only [hf0 s hs, hf0 0 le_rfl])
    (fun s hs => by simp only [hf1 s hs, hf1 1 le_rfl])
    (fun s => commutator_value _) (Commute.refl _) (coe_torusVec _)
    (by rw [hX]; exact Subtype.prop _)
    (fun s hs k => by
      have h1 := commute_value (x := f s) (by rw [hf0 s hs, Real.sin_zero])
      fin_cases k
      exacts [(h1 _).1, (h1 _).2])
    (fun s hs x hx => by
      have h1 := commute_value (x := f s) (by rw [hf1 s hs, Real.sin_pi])
      obtain ⟨i, k⟩ := x
      have hx0 : i.val ≠ 0 := fun h0 => hx (Fin.ext h0)
      simp only [valueTuple, if_neg hx0]
      split_ifs
      · fin_cases k
        exacts [(h1 _).2, (h1 _).1]
      · exact Commute.one_right _)
    fun s hs t => isIrreducible_twisted hg' (Real.sin_pos_of_pos_of_lt_pi
      (mul_pos Real.pi_pos (Real.smoothTransition.pos_of_pos hs.1))
      (mul_lt_of_lt_one_right Real.pi_pos (Real.smoothTransition.lt_one_of_lt_one hs.2))).ne' _ t
  refine ⟨m, ?_⟩
  have h0 : angle 0 = 0 := by
    rw [angle, Real.cos_zero, Real.arctan_one]
    ring
  have h1 : angle Real.pi = Real.pi := by
    rw [angle, Real.cos_pi, Real.arctan_neg, Real.arctan_one]
    ring
  rw [suForm_torusVec, hf0 0 le_rfl, hf1 1 le_rfl, h0, h1] at hm
  have := Real.pi_ne_zero
  simp at hm
  field_simp at hm
  linarith

end Supplements.RankTwo
