/-
Reeb orbits and their homology classes for a multiple of a contact form.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Linear
import Canon.Manifold3.ReebOrbit

/-!
# The Reeb dynamics of a multiple of a form

The Reeb vector of `c • α` is that of `α` divided by `c`.  So for `c > 0` the two forms have the
same closed orbits, run through in `c` times the time, and these have the same homology classes.

## Main results

* `Manifold3.IsReebOrbit.smul`: a closed orbit of `α`, slowed down, is one of `c • α`.
* `Manifold3.hasOrbitSetClass_smul_iff`: the class of an orbit set does not depend on the scale.
-/

universe u

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Manifold3

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {c : ℝ}

/-- The Reeb vector of `c • α` is that of `α` divided by `c`. -/
theorem IsReebVector.smul [IsManifold (𝓡 3) ∞ M] (hc : c ≠ 0) {x : M} {v : TangentSpace (𝓡 3) x}
    (h : IsReebVector α x v) : IsReebVector (fun y => c • α y) x (c⁻¹ • v) := by
  refine ⟨?_, fun w => ?_⟩
  · have e := (α x).map_smul_univ (fun _ => c⁻¹) (fun _ => v)
    rw [h.1] at e
    change c • α x (fun _ => c⁻¹ • v) = 1
    rw [e]
    simp [hc]
  · have e : Manifold.extDeriv (𝓡 3) α x ![c⁻¹ • v, w] = 0 :=
      (AlternatingMap.map_vecCons_smul (Manifold.extDeriv (𝓡 3) α x).toAlternatingMap ![w] c⁻¹
        v).trans ((congrArg (c⁻¹ • ·) (h.2 w)).trans (smul_zero _))
    change Manifold.extDeriv (𝓡 3) (c • α) x ![c⁻¹ • v, w] = 0
    rw [Manifold.extDeriv_smul]
    exact (congrArg (c • ·) e).trans (smul_zero _)

/-- A closed orbit of `α`, run through in `c` times the time, is one of `c • α`. -/
theorem IsReebOrbit.smul [IsManifold (𝓡 3) ∞ M] (hc : 0 < c) {γ : ℝ → M} {T : ℝ}
    (h : IsReebOrbit α γ T) :
    IsReebOrbit (fun y => c • α y) (fun t => γ (c⁻¹ * t)) (c * T) := by
  obtain ⟨hT, ⟨hd, hv⟩, hper, hinj⟩ := h
  have hm (t : ℝ) : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => c⁻¹ * r) t
      (c⁻¹ • ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id t).const_mul c⁻¹).hasMFDerivAt
  refine ⟨mul_pos hc hT, ⟨fun t => (hd _).comp t (hm t).mdifferentiableAt, fun t => ?_⟩,
    fun t => ?_, fun a ha b hb hab => ?_⟩
  · have e : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun r => γ (c⁻¹ * r)) t (1 : ℝ) =
        c⁻¹ • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ (c⁻¹ * t) (1 : ℝ) :=
      (DFunLike.congr_fun (HasMFDerivAt.comp (g := γ) t (hd (c⁻¹ * t)).hasMFDerivAt (hm t)).mfderiv
        (1 : ℝ)).trans ((mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ (c⁻¹ * t)).map_smul c⁻¹ (1 : ℝ))
    exact e ▸ (hv (c⁻¹ * t)).smul hc.ne'
  · simpa [mul_add, inv_mul_cancel_left₀ hc.ne'] using hper (c⁻¹ * t)
  · have key {x : ℝ} (hx : x ∈ Ico 0 (c * T)) : c⁻¹ * x ∈ Ico 0 T :=
      ⟨mul_nonneg (inv_nonneg.2 hc.le) hx.1, (inv_mul_lt_iff₀ hc).2 hx.2⟩
    exact mul_left_cancel₀ (inv_ne_zero hc.ne') (hinj (key ha) (key hb) hab)

/-- The homology class of a closed orbit does not depend on the scale of the form. -/
theorem HasOrbitClass.smul [IsManifold (𝓡 3) ∞ M] (hc : 0 < c) {C : Set M} {h}
    (H : HasOrbitClass α C h) : HasOrbitClass (fun y => c • α y) C h := by
  obtain ⟨γ, T, σ, hγ, rfl, hσ, hh⟩ := H
  refine ⟨_, _, σ, IsReebOrbit.smul hc hγ, ?_, fun s => ?_, hh⟩
  · exact (mul_left_surjective₀ (inv_ne_zero hc.ne')).range_comp γ
  · rw [hσ, mul_assoc, inv_mul_cancel_left₀ hc.ne']

/-- The homology class of an orbit set does not depend on the scale of the form. -/
theorem hasOrbitSetClass_smul_iff [IsManifold (𝓡 3) ∞ M] (hc : 0 < c) {R : Type*} [Semiring R]
    [Module R (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))] {m : Set M →₀ R} {Γ} :
    HasOrbitSetClass (fun y => c • α y) m Γ ↔ HasOrbitSetClass α m Γ := by
  have key {a : ℝ} (ha : 0 < a) {β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
      (h : HasOrbitSetClass β m Γ) : HasOrbitSetClass (fun y => a • β y) m Γ :=
    h.imp fun _ hf => ⟨fun C hC => (hf.1 C hC).smul ha, hf.2⟩
  refine ⟨fun h => ?_, key hc⟩
  have e : (fun y => c⁻¹ • c • α y) = α := funext fun y => inv_smul_smul₀ hc.ne' (α y)
  exact e ▸ key (inv_pos.2 hc) h

end Manifold3
