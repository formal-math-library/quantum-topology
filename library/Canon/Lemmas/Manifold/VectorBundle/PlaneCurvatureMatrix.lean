/-
Connection matrices and curvature matrices of the connections on the product bundle over the
plane.
-/
import Canon.Lemmas.Manifold.VectorBundle.CurvatureMatrix
import Canon.Lemmas.Manifold.VectorBundle.CurvatureTensor

/-!
# Curvature matrices over the plane

For the connection `d + a dx + (b + x c) dy` on the product bundle `ℝ² × F`
(`Bundle.Trivial.planeConnection`):

* `ComplexVectorBundle.Connection.isCurvatureMatrix_planeConnection_iff`: relative to the
  constant sections given by a basis `e` of `F`, the connection matrix is
  `ω_ij = (a e_i)_j dx + ((b + x c) e_i)_j dy` and the curvature matrix is
  `Ω_ij = ((c + [a, b + x c]) e_i)_j dx ∧ dy`;
* `ComplexVectorBundle.Connection.isCurvatureMatrix_planeConnection_I_fst_iff`: on the line
  bundle with the connection `d + i x dy`, relative to the section `x` where it does not vanish,
  the connection matrix is `dx / x + i x dy` and the curvature matrix is `i dx ∧ dy`.
-/

open Bundle Bundle.Trivial
open scoped Manifold Topology

noncomputable section

namespace ComplexVectorBundle.Connection

section Plane

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {ι : Type*} [Fintype ι]

/-- **The matrices of `d + a dx + (b + x c) dy` in a constant basis.**  Relative to the constant
sections given by a basis `e_1, …, e_n` of the fibre `F`, the connection
`d + a dx + (b + x c) dy` on the product bundle over the plane has the connection matrix
`ω_ij = (a e_i)_j dx + ((b + x c) e_i)_j dy` and the curvature matrix
`Ω_ij = ((c + [a, b + x c]) e_i)_j dx ∧ dy`, where `z_j` is the `j`-th coordinate of a vector
`z` in the basis. -/
theorem isCurvatureMatrix_planeConnection_iff (e : Module.Basis ι ℂ F) (a b c : F →L[ℂ] F)
    (ω : Matrix ι ι ((p : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) p [⋀^Fin 1]→L[ℝ] ℂ))
    (Ω : Matrix ι ι ((p : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) p [⋀^Fin 2]→L[ℝ] ℂ)) :
    (planeConnection a b c).IsCurvatureMatrix ⊤ (fun i _ => e i) ω Ω ↔
      (∀ (i j : ι) (p v : ℝ × ℝ), ω i j p ![v] =
          v.1 * e.repr (a (e i)) j + v.2 * e.repr ((b + p.1 • c) (e i)) j) ∧
        ∀ (i j : ι) (p v w : ℝ × ℝ), Ω i j p ![v, w] =
          (v.1 * w.2 - v.2 * w.1) *
            e.repr ((c + (a ∘L (b + p.1 • c) - (b + p.1 • c) ∘L a)) (e i)) j := by
  have hreal : ∀ (r : ℝ) (z : F) (j : ι), e.repr (r • z) j = r * e.repr z j := by
    intro r z j
    rw [← Complex.coe_smul r z, map_smul]
    simp
  -- the direct implication
  have key : ∀ {ω' : Matrix ι ι ((p : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) p [⋀^Fin 1]→L[ℝ] ℂ)}
      {Ω' : Matrix ι ι ((p : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) p [⋀^Fin 2]→L[ℝ] ℂ)},
      (planeConnection a b c).IsCurvatureMatrix ⊤ (fun i _ => e i) ω' Ω' →
      (∀ (i j : ι) (p v : ℝ × ℝ), ω' i j p ![v] =
          v.1 * e.repr (a (e i)) j + v.2 * e.repr ((b + p.1 • c) (e i)) j) ∧
        ∀ (i j : ι) (p v w : ℝ × ℝ), Ω' i j p ![v, w] =
          (v.1 * w.2 - v.2 * w.1) *
            e.repr ((c + (a ∘L (b + p.1 • c) - (b + p.1 • c) ∘L a)) (e i)) j := by
    intro ω' Ω' h
    refine ⟨fun i j p v => ?_, fun i j p v w => ?_⟩
    · have h1 := h.2.2.1 i p (TopologicalSpace.Opens.mem_top p) v
      rw [planeConnection_apply] at h1
      have h2 := congrArg (fun z => e.repr z j) h1
      simp only [Module.Basis.repr_sum_self] at h2
      rw [← h2]
      simp [hreal]
      ring
    · have h1 := (planeCurvature_apply a b c p v w (e i)).symm.trans
        (IsCurvatureTensor.apply_eq_sum (isCurvatureTensor_planeCurvature a b c) h
          (TopologicalSpace.Opens.mem_top p) i v w)
      have h2 := congrArg (fun z => e.repr z j) h1
      simp only [Module.Basis.repr_sum_self] at h2
      rw [← h2, hreal]
      simp
  refine ⟨key, fun hf => ?_⟩
  obtain ⟨ω₀, Ω₀, h₀⟩ := exists_isCurvatureMatrix (planeConnection a b c) ⊤
    (s := fun (i : ι) (_ : ℝ × ℝ) => e i)
    (fun i => (contMDiff_section_iff.2 contDiff_const).contMDiffOn)
    (fun p _ => ⟨e.linearIndependent, e.span_eq⟩)
  have hk := key h₀
  refine h₀.congr (fun i j p _ => ?_) (fun i j p _ => ?_)
  · exact ContinuousAlternatingMap.ext_fin_one fun v => (hf.1 i j p v).trans (hk.1 i j p v).symm
  · exact ContinuousAlternatingMap.ext_fin_two fun v w =>
      (hf.2 i j p v w).trans (hk.2 i j p v w).symm

end Plane

section Line

/-- The derivative of the function `x` on the plane, with complex values. -/
theorem fderiv_ofReal_fst (p v : ℝ × ℝ) : fderiv ℝ (fun q : ℝ × ℝ => (q.1 : ℂ)) p v = v.1 :=
  congrArg (fun L : ℝ × ℝ →L[ℝ] ℂ => L v)
    (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).hasFDerivAt.fderiv

/-- **A local basis which is not constant.**  On the product line bundle over the plane with the
connection `d + i x dy`, the section `x` is a basis over every open set `U` on which `x` does
not vanish.  Relative to it the connection matrix is `dx / x + i x dy` and the curvature matrix
is `i dx ∧ dy`. -/
theorem isCurvatureMatrix_planeConnection_I_fst_iff (U : TopologicalSpace.Opens (ℝ × ℝ))
    (hU : ∀ p ∈ U, p.1 ≠ 0)
    (ω : Matrix Unit Unit ((p : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) p [⋀^Fin 1]→L[ℝ] ℂ))
    (Ω : Matrix Unit Unit ((p : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) p [⋀^Fin 2]→L[ℝ] ℂ)) :
    (planeConnection 0 0 (Complex.I • ContinuousLinearMap.id ℂ ℂ)).IsCurvatureMatrix U
        (fun _ p => (p.1 : ℂ)) ω Ω ↔
      (∀ p ∈ U, ∀ v : ℝ × ℝ, ω () () p ![v] = v.1 / p.1 + Complex.I * p.1 * v.2) ∧
        ∀ p ∈ U, ∀ v w : ℝ × ℝ, Ω () () p ![v, w] = Complex.I * (v.1 * w.2 - v.2 * w.1) := by
  have key : ∀ {ω' : Matrix Unit Unit
        ((p : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) p [⋀^Fin 1]→L[ℝ] ℂ)}
      {Ω' : Matrix Unit Unit ((p : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) p [⋀^Fin 2]→L[ℝ] ℂ)},
      (planeConnection 0 0 (Complex.I • ContinuousLinearMap.id ℂ ℂ)).IsCurvatureMatrix U
        (fun _ p => (p.1 : ℂ)) ω' Ω' →
      (∀ p ∈ U, ∀ v : ℝ × ℝ, ω' () () p ![v] = v.1 / p.1 + Complex.I * p.1 * v.2) ∧
        ∀ p ∈ U, ∀ v w : ℝ × ℝ, Ω' () () p ![v, w] = Complex.I * (v.1 * w.2 - v.2 * w.1) := by
    intro ω' Ω' h
    refine ⟨fun p hp v => ?_, fun p hp v w => ?_⟩
    · have hp0 : (p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hU p hp)
      have h1 := h.2.2.1 () p hp v
      rw [planeConnection_apply, fderiv_ofReal_fst] at h1
      simp only [Finset.univ_unique, Finset.sum_singleton] at h1
      have h2 : ω' () () p ![v] * (p.1 : ℂ) = v.1 + v.2 * (p.1 * (Complex.I * p.1)) := by
        rw [← smul_eq_mul, ← h1]
        simp
      field_simp
      rw [h2]
      ring
    · have hp0 : (p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hU p hp)
      have h1 := (planeCurvature_apply 0 0 (Complex.I • ContinuousLinearMap.id ℂ ℂ) p v w
        (p.1 : ℂ)).symm.trans (IsCurvatureTensor.apply_eq_sum
          (isCurvatureTensor_planeCurvature 0 0 (Complex.I • ContinuousLinearMap.id ℂ ℂ)) h hp
          () v w)
      simp only [Finset.univ_unique, Finset.sum_singleton] at h1
      have h2 : Ω' () () p ![v, w] * (p.1 : ℂ) = (v.1 * w.2 - v.2 * w.1) * (Complex.I * p.1) := by
        rw [← smul_eq_mul, ← h1]
        simp
      have h3 : Ω' () () p ![v, w] * (p.1 : ℂ) =
          (Complex.I * (v.1 * w.2 - v.2 * w.1)) * (p.1 : ℂ) := by
        rw [h2]
        ring
      exact mul_right_cancel₀ hp0 h3
  refine ⟨key, fun hf => ?_⟩
  obtain ⟨ω₀, Ω₀, h₀⟩ := exists_isCurvatureMatrix
    (planeConnection 0 0 (Complex.I • ContinuousLinearMap.id ℂ ℂ)) U
    (s := fun (_ : Unit) (p : ℝ × ℝ) => (p.1 : ℂ))
    (fun _ => (contMDiff_section_iff.2
      (Complex.ofRealCLM.contDiff.comp contDiff_fst)).contMDiffOn)
    (fun p hp => by
      have hp0 : (p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hU p hp)
      refine ⟨linearIndependent_unique_iff.2 hp0, ?_⟩
      rw [Set.range_const]
      exact Ideal.span_singleton_eq_top.2 (isUnit_iff_ne_zero.2 hp0))
  have hk := key h₀
  refine h₀.congr (fun i j p hp => ?_) (fun i j p hp => ?_)
  · exact ContinuousAlternatingMap.ext_fin_one fun v => (hf.1 p hp v).trans (hk.1 p hp v).symm
  · exact ContinuousAlternatingMap.ext_fin_two fun v w =>
      (hf.2 p hp v w).trans (hk.2 p hp v w).symm

/-- **Not a basis.**  The section `x` of the product line bundle over the plane is not a basis
over an open set which meets the line `x = 0`: it has no connection matrix there. -/
theorem not_isCurvatureMatrix_fst (cov : ComplexVectorBundle.Connection 𝓘(ℝ, ℝ × ℝ) ℂ
      (Trivial (ℝ × ℝ) ℂ)) (U : TopologicalSpace.Opens (ℝ × ℝ)) {p : ℝ × ℝ} (hp : p ∈ U)
    (hp0 : p.1 = 0)
    (ω : Matrix Unit Unit ((p : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) p [⋀^Fin 1]→L[ℝ] ℂ))
    (Ω : Matrix Unit Unit ((p : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) p [⋀^Fin 2]→L[ℝ] ℂ)) :
    ¬ cov.IsCurvatureMatrix U (fun _ p => (p.1 : ℂ)) ω Ω := by
  intro h
  have h1 := (h.2.1 p hp).1.ne_zero ()
  simp [hp0] at h1

end Line

end ComplexVectorBundle.Connection
