/-
The sections of a Hermitian line bundle as functions on the circle bundle.
-/
import Canon.Lemmas.Manifold.HermitianLineConnection.UnitBundle.ConnectionForm
import Canon.QuantumRep.SUn.Prequantum

/-!
# Sections as functions on the circle bundle

The sections `S` of a Hermitian line bundle are the functions `⟪e, S⟫` on the circle bundle of its
unit vectors `e`, and the connection form of the circle bundle gives their covariant derivatives.

* `Manifold.HermitianLineConnection.unitVector`: the unit vectors.
* `Manifold.HermitianLineConnection.exists_inner_unitVector`: functions are sections.
* `Manifold.HermitianLineConnection.covDeriv_inner_unitVector`: their covariant derivatives.
* `Manifold.HermitianLineConnection.hasCurvatureForm_unitCovector`: the curvature.
-/

open Bundle Set QuantumRep.SUn
open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.HermitianLineConnection

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {B : HermitianLineConnection I M} {i : B.Index}

/-- The unit vectors of the lines. -/
def unitVector (p : B.UnitBundle) : B.Line p.proj :=
  (unitCoordinate (B.core.indexAt p.proj) p : ℂ) • B.frame (B.core.indexAt p.proj) p.proj

/-- A unit vector in a frame. -/
theorem unitVector_eq {p : B.UnitBundle} (hi : p.proj ∈ B.domain i) :
    unitVector p = (unitCoordinate i p : ℂ) • B.frame i p.proj := by
  rw [unitVector, frame_eq_transition_smul (i := B.core.indexAt p.proj) hi, smul_smul,
    coe_unitCoordinate_eq (B.core.mem_baseSet_at p.proj) hi, mul_comm]

/-- The unit vectors have norm one. -/
theorem norm_unitVector (p : B.UnitBundle) : ‖unitVector p‖ = 1 := by
  rw [unitVector, norm_smul, Circle.norm_coe, one_mul]
  exact B.norm_frame _ _ (B.core.mem_baseSet_at p.proj)

/-- The function of a section on the circle bundle. -/
theorem inner_unitVector {p : B.UnitBundle} (hi : p.proj ∈ B.domain i) (S : ∀ x, B.Line x) :
    ⟪unitVector p, S p.proj⟫_ℂ =
      conj (unitCoordinate i p : ℂ) * ⟪B.frame i p.proj, S p.proj⟫_ℂ := by
  rw [unitVector_eq hi, inner_smul_left]

/-- The unit vector of a rotated point. -/
theorem unitVector_smul (c : Circle) (p : B.UnitBundle) :
    unitVector (c • p) = (c : ℂ) • unitVector p := by
  change (unitCoordinate (B.core.indexAt p.proj) (c • p) : ℂ) • B.frame _ p.proj = _
  rw [unitCoordinate_smul, Circle.coe_mul, mul_smul]
  rfl

/-- The function of a section transforms with the inverse of the rotations. -/
theorem inner_unitVector_smul (c : Circle) (p : B.UnitBundle) (S : ∀ x, B.Line x) :
    ⟪unitVector (c • p), S p.proj⟫_ℂ * (c : ℂ) = ⟪unitVector p, S p.proj⟫_ℂ := by
  have h1 : conj (c : ℂ) * c = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe, Complex.ofReal_one]
  rw [unitVector_smul, inner_smul_left, mul_right_comm, h1, one_mul]

/-- The unit vector with a multiple as its coordinate. -/
theorem ofUnitCoordinate_mul (i : B.Index) (x : M) (c a : Circle) :
    B.ofUnitCoordinate i (x, c * a) = c • B.ofUnitCoordinate i (x, a) :=
  Bundle.TotalSpace.ext rfl
    (heq_of_eq (mul_left_comm (B.unitTransition i (B.core.indexAt x) x) c a))

/-- The functions on the circle bundle that transform like sections are given by sections. -/
theorem exists_inner_unitVector {s : B.UnitBundle → ℂ}
    (hs : ∀ (c : Circle) (p : B.UnitBundle), s (c • p) * c = s p) :
    ∃ S : ∀ x, B.Line x, ∀ p : B.UnitBundle, s p = ⟪unitVector p, S p.proj⟫_ℂ := by
  let q (x : M) : B.UnitBundle := B.ofUnitCoordinate (B.core.indexAt x) (x, 1)
  let S (x : M) : B.Line x := s (q x) • unitVector (q x)
  have h1 (c : Circle) (x : M) :
      s (c • q x) = ⟪unitVector (c • q x), S (c • q x).proj⟫_ℂ := by
    have h2 : s (q x) = ⟪unitVector (q x), S x⟫_ℂ := by
      change _ = ⟪unitVector (q x), s (q x) • unitVector (q x)⟫_ℂ
      rw [inner_smul_right, inner_self_eq_norm_sq_to_K, norm_unitVector]
      simp
    exact mul_right_cancel₀ (Circle.coe_ne_zero c)
      ((hs c (q x)).trans (h2.trans (inner_unitVector_smul c (q x) S).symm))
  refine ⟨S, fun p => ?_⟩
  have h2 : unitCoordinate (B.core.indexAt p.proj) p • q p.proj = p :=
    (ofUnitCoordinate_mul _ p.proj _ 1).symm.trans (by
      rw [mul_one]
      exact ofUnitCoordinate_eq (B.core.mem_baseSet_at p.proj))
  exact h2 ▸ h1 (unitCoordinate (B.core.indexAt p.proj) p) p.proj

/-- The function of a section is smooth if and only if the section is. -/
theorem contMDiff_inner_unitVector {S : ∀ x, B.Line x} :
    ContMDiff (I.prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ (fun p : B.UnitBundle => ⟪unitVector p, S p.proj⟫_ℂ) ↔
      ∀ i, ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (fun x => ⟪B.frame i x, S x⟫_ℂ) (B.domain i) := by
  constructor
  · intro h i x hi
    have h1 : ContMDiffAt I (I.prod (𝓡 1)) ∞ (fun x => B.ofUnitCoordinate i (x, 1)) x :=
      (contMDiffAt_ofUnitCoordinate (q := (x, 1)) hi).comp x
        (contMDiffAt_id.prodMk contMDiffAt_const)
    refine ((h.contMDiffAt.comp x h1).congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [(B.isOpen_domain i).mem_nhds hi] with y hy
    have h2 : unitCoordinate i (B.ofUnitCoordinate i (y, 1)) = 1 := congrArg Prod.snd
      ((B.circleCore.localTriv i).toOpenPartialHomeomorph.right_inv
        ((B.circleCore.mem_localTriv_target i (y, 1)).2 hy))
    refine Eq.symm ((inner_unitVector (p := B.ofUnitCoordinate i (y, 1)) hy S).trans ?_)
    rw [h2, Circle.coe_one, map_one, one_mul]
    rfl
  · intro h p
    have hi : p.proj ∈ B.domain (B.core.indexAt p.proj) := B.core.mem_baseSet_at p.proj
    set i := B.core.indexAt p.proj
    have h1 : ContMDiffAt (I.prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
        (fun q : B.UnitBundle => conj (unitCoordinate i q : ℂ)) p :=
      Complex.conjCLE.contDiff.contMDiff.contMDiffAt.comp p
        ((contMDiff_circle_coe (n := ∞)).contMDiffAt.comp p (contMDiffAt_unitCoordinate hi))
    have h2 : ContMDiffAt (I.prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
        (fun q : B.UnitBundle => ⟪B.frame i q.proj, S q.proj⟫_ℂ) p :=
      ((h i).contMDiffAt ((B.isOpen_domain i).mem_nhds hi)).comp p
        contMDiff_proj_unitBundle.contMDiffAt
    refine ((contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.contMDiffAt.comp p
      (h1.prodMk_space h2)).congr_of_eventuallyEq ?_
    exact (eventually_mem_domain hi).mono fun q hq => inner_unitVector hq S

variable (B) in
/-- The connection form as a field of covectors. -/
def unitCovector (p : B.UnitBundle) : TangentSpace (I.prod (𝓡 1)) p →L[ℝ] ℝ :=
  (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace (I.prod (𝓡 1)) p) ℝ
    (0 : Fin 1)).symm (B.unitForm p)

/-- Its values are those of the connection form. -/
theorem unitCovector_apply (p : B.UnitBundle) (v : TangentSpace (I.prod (𝓡 1)) p) :
    B.unitCovector p v = B.unitForm p ![v] :=
  congrArg (B.unitForm p) (funext fun k => by fin_cases k; rfl)

/-- The covariant derivative of a section, on the circle bundle. -/
theorem covDeriv_inner_unitVector {S : ∀ x, B.Line x} {p : B.UnitBundle}
    (hi : p.proj ∈ B.domain i)
    (hS : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun x => ⟪B.frame i x, S x⟫_ℂ) p.proj)
    (v : TangentSpace (I.prod (𝓡 1)) p) :
    QuantumRep.SUn.covDeriv (I.prod (𝓡 1)) B.unitCovector 1
        (fun q => ⟪unitVector q, S q.proj⟫_ℂ) p v =
      ((id (mfderiv I 𝓘(ℝ, ℂ) (fun x => ⟪B.frame i x, S x⟫_ℂ) p.proj
          (mfderiv (I.prod (𝓡 1)) I (TotalSpace.proj : B.UnitBundle → M) p v)) : ℂ) +
        Complex.I * (B.form i p.proj
            ![mfderiv (I.prod (𝓡 1)) I (TotalSpace.proj : B.UnitBundle → M) p v] : ℝ) *
          ⟪B.frame i p.proj, S p.proj⟫_ℂ) * ⟪unitVector p, B.frame i p.proj⟫_ℂ := by
  have hu := mdifferentiableAt_unitCoordinate hi
  have h1 := (Complex.conjCLE.toContinuousLinearMap.hasMFDerivAt.comp p hu.hasMFDerivAt).mul
    (hS.hasMFDerivAt.comp p ((contMDiff_proj_unitBundle (B := B)).mdifferentiableAt (x := p)
      (by simp)).hasMFDerivAt)
  have h2 := congrArg (fun T : E × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℂ => T v)
    (h1.congr_of_eventuallyEq ((eventually_mem_domain hi).mono fun q hq =>
      inner_unitVector hq S)).mfderiv
  have h3 : (id (mfderiv (I.prod (𝓡 1)) 𝓘(ℝ, ℂ) (fun q => ⟪unitVector q, S q.proj⟫_ℂ) p v) : ℂ) =
      conj (unitCoordinate i p : ℂ) * (id (mfderiv I 𝓘(ℝ, ℂ) (fun x => ⟪B.frame i x, S x⟫_ℂ) p.proj
          (mfderiv (I.prod (𝓡 1)) I (TotalSpace.proj : B.UnitBundle → M) p v)) : ℂ) +
        ⟪B.frame i p.proj, S p.proj⟫_ℂ * conj (id (mfderiv (I.prod (𝓡 1)) 𝓘(ℝ, ℂ)
          (fun q => (unitCoordinate i q : ℂ)) p v) : ℂ) := h2
  have h4 := mfderiv_unitCoordinate hi v
  rw [← unitForm_eq hi] at h4
  have h5 : ⟪unitVector p, B.frame i p.proj⟫_ℂ = conj (unitCoordinate i p : ℂ) := by
    rw [unitVector_eq hi, inner_smul_left, inner_self_eq_norm_sq_to_K, B.norm_frame i _ hi]
    simp
  change (id (mfderiv (I.prod (𝓡 1)) 𝓘(ℝ, ℂ) (fun q => ⟪unitVector q, S q.proj⟫_ℂ) p v) : ℂ) +
    ((1 : ℕ) * B.unitCovector p v : ℝ) * Complex.I * ⟪unitVector p, S p.proj⟫_ℂ = _
  rw [h3, h4, h5, unitCovector_apply, inner_unitVector hi]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

variable [I.Boundaryless] [FiniteDimensional ℝ E]

/-- The connection form is smooth on smooth fields. -/
theorem contMDiff_unitCovector {X : Π p : B.UnitBundle, TangentSpace (I.prod (𝓡 1)) p}
    (hX : ContMDiff (I.prod (𝓡 1)) (I.prod (𝓡 1)).tangent ∞
      fun p => (⟨p, X p⟩ : TangentBundle (I.prod (𝓡 1)) B.UnitBundle)) :
    ContMDiff (I.prod (𝓡 1)) 𝓘(ℝ) ∞ fun p => B.unitCovector p (X p) := by
  have : FiniteDimensional ℝ (E × EuclideanSpace ℝ (Fin 1)) := inferInstance
  simp only [unitCovector_apply]
  exact isSmoothForm_unitForm.contMDiff_apply_vectorField hX

/-- The curvature of the circle bundle is that of the line bundle. -/
theorem hasCurvatureForm_unitCovector {w : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hw : B.HasCurvature w) :
    HasCurvatureForm (I.prod (𝓡 1)) B.unitCovector fun p u v => w p.proj
      ![mfderiv (I.prod (𝓡 1)) I (TotalSpace.proj : B.UnitBundle → M) p u,
        mfderiv (I.prod (𝓡 1)) I (TotalSpace.proj : B.UnitBundle → M) p v] := fun X Y hX hY p => by
  have h1 := extDeriv_apply_vectorFields (isSmoothForm_unitForm (B := B)) (X := ![X, Y])
    (fun i => by fin_cases i; exacts [hX, hY]) 0 1 p
  rw [extDeriv_unitForm hw] at h1
  have h2 (Z : Π p : B.UnitBundle, TangentSpace (I.prod (𝓡 1)) p) :
      (fun q => B.unitCovector q (Z q)) = fun q => B.unitForm q ![Z q] :=
    funext fun q => unitCovector_apply q (Z q)
  rw [h2, h2]
  refine (congrArg₂ (· - ·) rfl (unitCovector_apply p _)).trans (h1.symm.trans ?_)
  rw [neg_mul]
  refine congrArg (fun r : ℝ => -(2 * Real.pi * r)) (congrArg (w p.proj) (funext fun k => ?_))
  fin_cases k <;> rfl

end Manifold.HermitianLineConnection
