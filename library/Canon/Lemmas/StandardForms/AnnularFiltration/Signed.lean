/-
The Khovanov differential of a sign assignment and the three gradings of an annular diagram.
-/
import Canon.Lemmas.Khovanov.AnnularFiltration
import Canon.Lemmas.Khovanov.EdgeSigns

/-!
# The degrees of the differential of a sign assignment

* `StandardForms.AnnularFiltration.signedDifferential_mem`: the differential of any signs does
  not raise the annular grading.
* `StandardForms.AnnularFiltration.signedDifferential_degrees`: it raises the homological degree
  by one and keeps the quantum degree.
* `StandardForms.AnnularFiltration.signedDifferential_comp_self`: with a sign assignment it
  squares to zero.
-/

open Diagram KhovanovB

namespace StandardForms.AnnularFiltration

universe u

variable (R : Type u) [CommRing R]

/-- The differential of any signs maps each step of the annular filtration into itself. -/
theorem signedDifferential_mem (A : AnnularPD) (σ : A.toPD.State → A.toPD.Crossing → ℤ) (p : ℤ)
    (f : EnhancedState A.toPD → R) (hf : f ∈ annularFiltration R A p) :
    signedDifferential R A.toPD σ f ∈ annularFiltration R A p := by
  rw [signedDifferential, Matrix.vecMulLinear_apply]
  refine vecMul_mem_annularFiltration A (fun x y h => ?_) hf
  exact cubeIncidence_ne_zero_of_sum_ne_zero (sgn := σ x.state) fun h0 => h (by
    rw [Matrix.of_apply]
    exact (congrArg (Int.cast (R := R)) h0).trans Int.cast_zero)

/-- The differential of any signs raises the homological degree by one and keeps the quantum
degree. -/
theorem signedDifferential_degrees (D : PD) (o : D.Orientation)
    (σ : D.State → D.Crossing → ℤ) {f : EnhancedState D → R} {i j : ℤ}
    (hf : ∀ x, f x ≠ 0 → x.homologicalDegree o = i ∧ x.quantumDegree o = j)
    (y : EnhancedState D) (hy : signedDifferential R D σ f y ≠ 0) :
    y.homologicalDegree o = i + 1 ∧ y.quantumDegree o = j := by
  refine vecMul_apply_ne_zero
    (Q := fun y : EnhancedState D => y.homologicalDegree o = i + 1 ∧ y.quantumDegree o = j)
    (fun x y hxy hx => ?_) hf hy
  have hne : cubeIncidence mulCoeff comulCoeff D x y ≠ 0 :=
    cubeIncidence_ne_zero_of_sum_ne_zero (sgn := σ x.state) fun h0 => hxy (by
      rw [Matrix.of_apply]
      exact (congrArg (Int.cast (R := R)) h0).trans Int.cast_zero)
  obtain ⟨h1, h2⟩ := incidence_ne_zero D.isPlanar (x := x) (y := y) hne
  obtain ⟨hi, hj⟩ := hx
  subst hi hj
  simp only [EnhancedState.homologicalDegree, EnhancedState.quantumDegree,
    EnhancedState.pDegree, EnhancedState.qDegree, EnhancedState.height] at h1 h2 ⊢
  omega

/-- With a sign assignment the differential squares to zero. -/
theorem signedDifferential_comp_self (D : PD) (σ : D.State → D.Crossing → ℤ)
    (hσ : IsSignAssignment D σ) : signedDifferential R D σ ∘ₗ signedDifferential R D σ = 0 := by
  have h1 : ∀ s c, σ s c * σ s c = 1 := fun s c => by
    rcases hσ.1 s c with h | h <;> rw [h] <;> norm_num
  exact LinearMap.ext fun f => edgeSum_edgeSum D.isPlanar σ h1 hσ.2 f

end StandardForms.AnnularFiltration
