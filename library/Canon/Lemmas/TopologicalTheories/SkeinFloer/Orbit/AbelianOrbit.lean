/-
Conjugation orbits of abelian, semisimple, non-central representations in SL(2,ℂ).
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Orbit.Quadric
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Orbit.SphereValues

/-!
# The orbit of an abelian representation

If `ρ : Γ →* SL₂(ℂ)` has a value `A₀ = ρ γ₀` with two different eigenvalues and all its values
commute with `A₀`, every value is a linear combination of `A₀` and `1`, so the conjugation orbit
of `ρ` is homeomorphic to that of `A₀`, the matrices with the trace of `A₀`.  This is the affine
quadric of dimension two, homotopy equivalent to the two-sphere.

## Main results

* `FarTopology.SkeinFloer.nonempty_homeomorph_orbit_traceLevel`: the orbit and the trace level.
* `FarTopology.SkeinFloer.nonempty_homotopyEquiv_abelianOrbit_sphere`: the orbit and the sphere.
* `FarTopology.SkeinFloer.singularCohomology_abelianOrbit`: `H²` has rank one, the other
  positive degrees vanish.
-/

open Matrix AlgebraicTopology

noncomputable section

namespace FarTopology.SkeinFloer

/-- A matrix of `SL₂(ℂ)` of trace `t`, `t² ≠ 4`, is conjugate in `SL₂(ℂ)` to the companion
matrix of its characteristic polynomial. -/
theorem exists_conj_eq_companion {A : SpecialLinearGroup (Fin 2) ℂ}
    (hA : Matrix.trace A.1 ^ 2 ≠ 4) :
    ∃ P : SpecialLinearGroup (Fin 2) ℂ, A.1 * P.1 = P.1 * !![0, -1; 1, Matrix.trace A.1] := by
  have hdet : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by rw [← det_fin_two]; exact A.2
  have hv : ∃ x y : ℂ,
      x * (A.1 1 0 * x + A.1 1 1 * y) - y * (A.1 0 0 * x + A.1 0 1 * y) ≠ 0 := by
    by_contra hc
    push Not at hc
    have h10 := hc 1 0
    have h01 := hc 0 1
    have h11 := hc 1 1
    refine hA ?_
    rw [trace_fin_two]
    have e10 : A.1 1 0 = 0 := by linear_combination h10
    have e01 : A.1 0 1 = 0 := by linear_combination (-1 : ℂ) * h01
    have e : A.1 0 0 = A.1 1 1 := by linear_combination (-1 : ℂ) * h11 + e10 - e01
    rw [e10, e01, e] at hdet
    rw [e]
    linear_combination (4 : ℂ) * hdet
  obtain ⟨x, y, hxy⟩ := hv
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq
    (x * (A.1 1 0 * x + A.1 1 1 * y) - y * (A.1 0 0 * x + A.1 0 1 * y)) two_pos
  have hr0 : r ≠ 0 := fun e => hxy (by rw [← hr, e]; ring)
  refine ⟨⟨!![x / r, (A.1 0 0 * x + A.1 0 1 * y) / r;
      y / r, (A.1 1 0 * x + A.1 1 1 * y) / r], ?_⟩, ?_⟩
  · rw [det_fin_two_of]
    field_simp
    linear_combination (-1 : ℂ) * hr
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two, trace_fin_two] <;>
      field_simp
    all_goals first
      | ring1
      | linear_combination (-x) * hdet
      | linear_combination (-y) * hdet

/-- Two matrices of `SL₂(ℂ)` with the same trace `t`, `t² ≠ 4`, are conjugate in `SL₂(ℂ)`. -/
theorem exists_conj_eq_of_trace_eq {A B : SpecialLinearGroup (Fin 2) ℂ}
    (hA : Matrix.trace A.1 ^ 2 ≠ 4) (h : Matrix.trace B.1 = Matrix.trace A.1) :
    ∃ P : SpecialLinearGroup (Fin 2) ℂ, P * A * P⁻¹ = B := by
  obtain ⟨P, hP⟩ := exists_conj_eq_companion hA
  obtain ⟨Q, hQ⟩ := exists_conj_eq_companion (A := B) (by rwa [h])
  let C : SpecialLinearGroup (Fin 2) ℂ := ⟨!![0, -1; 1, Matrix.trace A.1], by simp⟩
  have h₁ : A * P = P * C := Subtype.ext hP
  have h₂ : B * Q = Q * C := Subtype.ext (by rw [h] at hQ; exact hQ)
  refine ⟨Q * P⁻¹, ?_⟩
  calc Q * P⁻¹ * A * (Q * P⁻¹)⁻¹ = Q * P⁻¹ * (A * P) * Q⁻¹ := by group
    _ = Q * C * Q⁻¹ := by rw [h₁]; group
    _ = B := by rw [← h₂]; group

/-- A matrix commuting with a matrix of `SL₂(ℂ)` of trace `t`, `t² ≠ 4`, is a linear combination
of it and of the identity. -/
theorem exists_eq_smul_add_smul_one {A : SpecialLinearGroup (Fin 2) ℂ}
    (hA : Matrix.trace A.1 ^ 2 ≠ 4) {B : Matrix (Fin 2) (Fin 2) ℂ} (h : B * A.1 = A.1 * B) :
    ∃ a b : ℂ, B = a • A.1 + b • 1 := by
  obtain ⟨P, hP⟩ := exists_conj_eq_companion hA
  have hPP : P.1 * (P⁻¹).1 = 1 := by
    rw [← SpecialLinearGroup.coe_mul, mul_inv_cancel, SpecialLinearGroup.coe_one]
  have hPP' : (P⁻¹).1 * P.1 = 1 := by
    rw [← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one]
  generalize hC : (!![0, -1; 1, Matrix.trace A.1] : Matrix (Fin 2) (Fin 2) ℂ) = C at hP
  generalize (P⁻¹).1 = R at hPP hPP'
  generalize P.1 = S at hP hPP hPP'
  let B' : Matrix (Fin 2) (Fin 2) ℂ := R * B * S
  have hcomm : B' * C = C * B' := by
    calc B' * C = R * B * (S * C) := by simp [B', Matrix.mul_assoc]
      _ = R * (B * A.1) * S := by rw [← hP]; simp [Matrix.mul_assoc]
      _ = R * A.1 * (B * S) := by rw [h]; simp [Matrix.mul_assoc]
      _ = R * A.1 * (S * R * (B * S)) := by rw [hPP, Matrix.one_mul]
      _ = (R * (A.1 * S)) * B' := by simp [B', Matrix.mul_assoc]
      _ = C * B' := by rw [hP, ← Matrix.mul_assoc R S C, hPP', Matrix.one_mul]
  have hB' : B' = B' 1 0 • C + B' 0 0 • 1 := by
    have e00 := congrFun (congrFun hcomm 0) 0
    have e10 := congrFun (congrFun hcomm 1) 0
    simp [← hC, mul_apply, Fin.sum_univ_two] at e00 e10
    ext i j
    fin_cases i <;> fin_cases j <;> simp [← hC]
    · linear_combination e00
    · linear_combination e10
  refine ⟨B' 1 0, B' 0 0, ?_⟩
  calc B = S * B' * R := by
        simp only [B', ← Matrix.mul_assoc, hPP, Matrix.one_mul]
        rw [Matrix.mul_assoc, hPP, Matrix.mul_one]
    _ = S * (B' 1 0 • C + B' 0 0 • 1) * R := by rw [← hB']
    _ = _ := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, ← hP,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hPP, Matrix.mul_assoc, hPP,
          Matrix.mul_one]

variable {Γ : Type*} [Group Γ]

/-- The conjugation orbit of a representation, in the space of representations with the topology
of pointwise convergence. -/
abbrev pointwiseOrbit (ρ : Γ →* SpecialLinearGroup (Fin 2) ℂ) :
    Set (Γ → SpecialLinearGroup (Fin 2) ℂ) :=
  Set.range fun P γ => P * ρ γ * P⁻¹

/-- If `ρ γ₀` has two different eigenvalues and commutes with every value of `ρ`, evaluation at
`γ₀` is a homeomorphism from the orbit of `ρ` onto the matrices with the trace of `ρ γ₀`. -/
theorem nonempty_homeomorph_orbit_traceLevel (ρ : Γ →* SpecialLinearGroup (Fin 2) ℂ) (γ₀ : Γ)
    (h₀ : Matrix.trace (ρ γ₀).1 ^ 2 ≠ 4) (hc : ∀ γ, ρ γ * ρ γ₀ = ρ γ₀ * ρ γ) :
    Nonempty (pointwiseOrbit ρ ≃ₜ
      {A : SpecialLinearGroup (Fin 2) ℂ | Matrix.trace A.1 = Matrix.trace (ρ γ₀).1}) := by
  choose a b hab using fun γ =>
    exists_eq_smul_add_smul_one h₀ (congrArg Subtype.val (hc γ))
  have hval : ∀ (P : SpecialLinearGroup (Fin 2) ℂ) γ,
      (P * ρ γ * P⁻¹).1 = a γ • (P * ρ γ₀ * P⁻¹).1 + b γ • 1 := by
    intro P γ
    have hPP : P.1 * (P⁻¹).1 = 1 := by
      rw [← SpecialLinearGroup.coe_mul, mul_inv_cancel, SpecialLinearGroup.coe_one]
    simp only [SpecialLinearGroup.coe_mul]
    rw [hab γ, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hPP]
  have htr : ∀ s : pointwiseOrbit ρ, Matrix.trace (s.1 γ₀).1 = Matrix.trace (ρ γ₀).1 := by
    rintro ⟨s, P, rfl⟩
    simp only [SpecialLinearGroup.coe_mul]
    rw [trace_mul_comm, ← Matrix.mul_assoc, ← SpecialLinearGroup.coe_mul, inv_mul_cancel,
      SpecialLinearGroup.coe_one, Matrix.one_mul]
  let e : pointwiseOrbit ρ →
      {A : SpecialLinearGroup (Fin 2) ℂ | Matrix.trace A.1 = Matrix.trace (ρ γ₀).1} :=
    fun s => ⟨s.1 γ₀, htr s⟩
  have hdet : ∀ (A : {A : SpecialLinearGroup (Fin 2) ℂ |
      Matrix.trace A.1 = Matrix.trace (ρ γ₀).1}) γ,
      (a γ • A.1.1 + b γ • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 1 := by
    intro A γ
    obtain ⟨P, hP⟩ := exists_conj_eq_of_trace_eq h₀ A.2
    rw [← hP, ← hval P γ]
    exact (P * ρ γ * P⁻¹).2
  have hmem : ∀ A, (fun γ => (⟨_, hdet A γ⟩ : SpecialLinearGroup (Fin 2) ℂ)) ∈
      pointwiseOrbit ρ := by
    intro A
    obtain ⟨P, hP⟩ := exists_conj_eq_of_trace_eq h₀ A.2
    refine ⟨P, funext fun γ => Subtype.ext ?_⟩
    simp only [hval P γ, hP]
  have hinv : ∀ s : pointwiseOrbit ρ, ∀ γ, (s.1 γ).1 = a γ • (s.1 γ₀).1 + b γ • 1 := by
    rintro ⟨s, P, rfl⟩ γ
    exact hval P γ
  exact ⟨{
    toFun := e
    invFun := fun A => ⟨_, hmem A⟩
    left_inv := fun s => Subtype.ext (funext fun γ => Subtype.ext (hinv s γ).symm)
    right_inv := fun A => Subtype.ext (by
      obtain ⟨P, hP⟩ := hmem A
      obtain ⟨Q, hQ⟩ := exists_conj_eq_of_trace_eq h₀ A.2
      refine Subtype.ext ?_
      change a γ₀ • A.1.1 + b γ₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ) = A.1.1
      rw [← hQ, ← hval Q γ₀])
    continuous_toFun := by
      exact ((continuous_apply γ₀).comp continuous_subtype_val).subtype_mk _
    continuous_invFun := by
      refine (continuous_pi fun γ => Continuous.subtype_mk ?_ _).subtype_mk _
      fun_prop }⟩

/-- The orbit of an abelian, semisimple, non-central representation is homotopy equivalent to
the two-sphere. -/
theorem nonempty_homotopyEquiv_abelianOrbit_sphere (ρ : Γ →* SpecialLinearGroup (Fin 2) ℂ)
    (γ₀ : Γ) (h₀ : Matrix.trace (ρ γ₀).1 ^ 2 ≠ 4) (hc : ∀ γ, ρ γ * ρ γ₀ = ρ γ₀ * ρ γ) :
    Nonempty (ContinuousMap.HomotopyEquiv (pointwiseOrbit ρ)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  obtain ⟨e⟩ := nonempty_homeomorph_orbit_traceLevel ρ γ₀ h₀ hc
  obtain ⟨e'⟩ := nonempty_homeomorph_traceLevel_quadric h₀
  obtain ⟨h⟩ := nonempty_homotopyEquiv_quadric_sphere (F := EuclideanSpace ℝ (Fin 3))
  exact ⟨(e.trans e').toHomotopyEquiv.trans h⟩

/-- The second cohomology of the orbit of an abelian, semisimple, non-central representation is
free of rank one, and the positive degrees other than two vanish. -/
theorem singularCohomology_abelianOrbit {Γ : Type} [Group Γ] (R : Type*) [CommRing R]
    (ρ : Γ →* SpecialLinearGroup (Fin 2) ℂ) (γ₀ : Γ) (h₀ : Matrix.trace (ρ γ₀).1 ^ 2 ≠ 4)
    (hc : ∀ γ, ρ γ * ρ γ₀ = ρ γ₀ * ρ γ) :
    Nonempty (singularCohomologyB R (pointwiseOrbit ρ) R 2 ≃ₗ[R] R) ∧
      ∀ n, n ≠ 0 → n ≠ 2 → Subsingleton (singularCohomologyB R (pointwiseOrbit ρ) R n) := by
  obtain ⟨h⟩ := nonempty_homotopyEquiv_abelianOrbit_sphere ρ γ₀ h₀ hc
  obtain ⟨x, e, hx⟩ := exists_isSphereClass_sphere R 2
  obtain ⟨y, hy⟩ := hx.exists_of_homotopyEquiv h.symm
  exact ⟨nonempty_equiv_of_isSphereClass two_ne_zero hy,
    fun n h0 hn => subsingleton_of_isSphereClass hy h0 hn⟩

end FarTopology.SkeinFloer
