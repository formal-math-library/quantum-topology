/-
Motions of a map with a given velocity.
-/
import Canon.Lemmas.Manifold.SmoothFlow
import Canon.Lemmas.Manifold.VectorBundle.SmoothExtension
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Motions along vector fields

The flows of vector fields with compact support move a map: the point `u p` goes along the field
`Y i` for the time `t β i p`.  At the time zero the velocity of this motion is the combination of
the fields with the coefficients `β i p`.

## Main results

* `Manifold.exists_contMDiff_vectorField_of_isCompact`: vector fields of compact support.
* `Manifold.exists_motion_of_fields`: the motion.
-/

open Set
open scoped Manifold ContDiff

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]

/-- Every tangent vector is the value of a smooth vector field of compact support. -/
theorem exists_contMDiff_vectorField_of_isCompact {x : X} (v : TangentSpace I x) :
    ∃ Y : ∀ x : X, TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle I X)) ∧
        (∃ C, IsCompact C ∧ ∀ x ∉ C, Y x = 0) ∧ Y x = v := by
  obtain ⟨Y, hY, hYx⟩ := exists_contMDiff_vectorField_eq I v
  obtain ⟨f⟩ : Nonempty (SmoothBumpFunction I x) := inferInstance
  exact ⟨(f : X → ℝ) • Y, f.contMDiff.smul_section hY, ⟨_, f.hasCompactSupport, fun y hy => by
    simp [image_eq_zero_of_notMem_tsupport hy]⟩, by simp [hYx]⟩

variable [BoundarylessManifold I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H' S]

/-- **A smooth map moves with every velocity that is a combination of vector fields** of compact
support with smooth coefficients.  It stays where all the coefficients are zero. -/
theorem exists_motion_of_fields {ι : Type*} {Y : ι → ∀ x : X, TangentSpace I x}
    (hY : ∀ i, ContMDiff I I.tangent ∞ fun x => (⟨x, Y i x⟩ : TangentBundle I X))
    (hYc : ∀ i, ∃ C, IsCompact C ∧ ∀ x ∉ C, Y i x = 0) {u : S → X} (hu : ContMDiff J I ∞ u)
    {β : ι → S → ℝ} (hβ : ∀ i, ContMDiff J 𝓘(ℝ, ℝ) ∞ (β i)) (s : Finset ι) :
    ∃ Φ : ℝ × S → X, ContMDiff (𝓘(ℝ, ℝ).prod J) I ∞ Φ ∧ (∀ p, Φ (0, p) = u p) ∧
      (∀ t p, (∀ i ∈ s, β i p = 0) → Φ (t, p) = u p) ∧
      ∀ p, (show E from mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => Φ (t, p)) 0 (1 : ℝ)) =
        ∑ i ∈ s, β i p • (show E from Y i (u p)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun q => u q.2, hu.comp contMDiff_snd, fun _ => rfl, fun _ _ _ => rfl, fun p => ?_⟩
    rw [Finset.sum_empty]
    exact DFunLike.congr_fun (mfderiv_const (I := 𝓘(ℝ, ℝ)) (I' := I) (c := u p) (x := (0 : ℝ)))
      (1 : ℝ)
  | insert i s hi ih =>
    obtain ⟨Φ, hΦ, hΦ0, hΦs, hΦ'⟩ := ih
    obtain ⟨C, hC, hCY⟩ := hYc i
    obtain ⟨Θ, hΘ, hΘ0, hΘY, -⟩ := exists_contMDiff_flow (hY i) hC
      (fun _ _ => BoundarylessManifold.isInteriorPoint) hCY
    refine ⟨fun q => Θ (q.1 * β i q.2) (Φ q), hΘ.comp ((contMDiff_fst.smul
      ((hβ i).comp contMDiff_snd)).prodMk hΦ), fun p => ?_, fun t p h => ?_, fun p => ?_⟩
    · show Θ (0 * β i p) (Φ (0, p)) = u p
      rw [zero_mul, hΘ0, hΦ0]
    · show Θ (t * β i p) (Φ (t, p)) = u p
      rw [h i (Finset.mem_insert_self i s), mul_zero, hΘ0,
        hΦs t p fun j hj => h j (Finset.mem_insert_of_mem hj)]
    · rw [Finset.sum_insert hi, ← hΦ' p]
      set b := β i p
      have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t * b) 0
          (ContinuousLinearMap.toSpanSingleton ℝ (1 * b)) :=
        ((hasDerivAt_id (0 : ℝ)).mul_const b).hasFDerivAt.hasMFDerivAt
      have h2 := ((hΦ.comp (contMDiff_id.prodMk (contMDiff_const (c := p)))).mdifferentiable
        (by simp) (0 : ℝ)).hasMFDerivAt
      have h3 := hΘ.mdifferentiable (by simp) (0 * b, Φ (0, p))
      have h0 : Θ (0 * b) = id := funext fun x => by rw [zero_mul, hΘ0, id]
      refine (DFunLike.congr_fun (h3.hasMFDerivAt.comp (0 : ℝ) (h1.prodMk h2)).mfderiv
        (1 : ℝ)).trans ((mfderiv_prod_eq_add_apply h3).trans ?_)
      refine congrArg₂ (fun v w : E => v + w) ?_ ?_
      · refine (DFunLike.congr_fun (hΘY (Φ (0, p)) (0 * b)).mfderiv _).trans ?_
        have h4 : Θ (0 * b) (Φ (0, p)) = u p := by rw [h0, id, hΦ0]
        show ((1 : ℝ) • (1 * b)) • (show E from Y i (Θ (0 * b) (Φ (0, p)))) = _
        rw [h4, one_smul, one_mul]
      · show (mfderiv I I (fun z => Θ (0 * b) z) (Φ (0, p))) _ = _
        rw [show (fun z => Θ (0 * b) z) = id from h0, mfderiv_id]
        rfl

end Manifold
