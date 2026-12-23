/-
The traces of holonomies as functions on the moduli space of flat SU(n)-connections.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Atlas

/-!
# Traces of holonomies

The trace of the holonomy around a loop is a smooth function on the irreducible locus of the moduli
space.  Its derivative along a curve of connections is the trace of the velocity times the holonomy.
This is stated for the real linear functions `L` of the trace, and for its real part.

## Main results

* `Supplements.TangentMap.exists_apply_trace`, `Supplements.TangentMap.exists_traceFunction`:
  the functions.
* `Supplements.TangentMap.mfderiv_apply_trace`, `Supplements.TangentMap.mfderiv_traceFunction`:
  their derivatives along a curve.
-/

open FlatConnection QuantumRep.SUn FurtherTheory.Faithful
open scoped ContDiff Manifold

noncomputable section

namespace Supplements.TangentMap

variable {g n : ℕ} {d : ZMod n}

/-- The trace of the holonomy around a loop depends only on the class of the connection. -/
theorem exists_apply_trace (L : ℂ →L[ℝ] ℝ) (w : FreeGroup (Fin g × Fin 2)) :
    ∃ f : irreducibleModuli g n d → ℝ, ∀ σ : IrreducibleRep g n d,
      f σ.toModuli = L (σ.holonomy w).trace := by
  choose ρ hρ using (isOpenQuotientMap_toModuli (g := g) (n := n) (d := d)).surjective
  refine ⟨fun m => L ((ρ m).holonomy w).trace, fun σ => congrArg L ?_⟩
  obtain ⟨k, hk⟩ := toModuli_eq_iff_tuple.1 (hρ σ.toModuli).symm
  have h := congrArg Subtype.val (lift_conjTuple k (tuple σ) w)
  rw [hk] at h
  change (ρ σ.toModuli).holonomy w = k.1 * σ.holonomy w * star k.1 at h
  rw [h, Matrix.trace_mul_comm, ← mul_assoc, su_star_mul, one_mul]

/-- The real part of the trace of the holonomy as a function of the class of the connection. -/
theorem exists_traceFunction (w : FreeGroup (Fin g × Fin 2)) :
    ∃ f : irreducibleModuli g n d → ℝ, ∀ σ : IrreducibleRep g n d,
      f σ.toModuli = (σ.holonomy w).trace.re :=
  exists_apply_trace Complex.reCLM w

/-- The velocity of a curve of connections is the derivative of the holonomy, moved to `1`. -/
theorem velocity_mul_holonomy (γ : ℝ → IrreducibleRep g n d) (w : FreeGroup (Fin g × Fin 2)) :
    velocity γ w * (γ 0).holonomy w =
      Matrix.of fun i j => deriv (fun t => (γ t).holonomy w i j) 0 := by
  rw [velocity, mul_assoc, mul_eq_one_comm.1 ((γ 0).holonomy_mul_star w), mul_one]

/-- The derivative of the trace of the holonomy along a curve of connections. -/
theorem hasDerivAt_apply_trace (L : ℂ →L[ℝ] ℝ) {γ : ℝ → IrreducibleRep g n d}
    (hγ : IsSmoothRepCurve γ) (w : FreeGroup (Fin g × Fin 2)) :
    HasDerivAt (fun t => L ((γ t).holonomy w).trace) (L (velocity γ w * (γ 0).holonomy w).trace)
      0 := by
  rw [velocity_mul_holonomy]
  exact L.hasFDerivAt.comp_hasDerivAt 0 (HasDerivAt.fun_sum fun i _ =>
    ((hγ.contDiff_holonomy w i i).differentiable (by simp) 0).hasDerivAt)

/-- The derivative of the real part of the trace of the holonomy along a curve of connections. -/
theorem hasDerivAt_trace {γ : ℝ → IrreducibleRep g n d} (hγ : IsSmoothRepCurve γ)
    (w : FreeGroup (Fin g × Fin 2)) : HasDerivAt (fun t => ((γ t).holonomy w).trace.re)
      (velocity γ w * (γ 0).holonomy w).trace.re 0 :=
  hasDerivAt_apply_trace Complex.reCLM hγ w

variable [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]
  (hA : IsModuliAtlas g n d) {w : FreeGroup (Fin g × Fin 2)} {f : irreducibleModuli g n d → ℝ}

include hA

/-- The real linear functions of the trace are smooth. -/
theorem contMDiff_apply_trace {L : ℂ →L[ℝ] ℝ}
    (hf : ∀ σ : IrreducibleRep g n d, f σ.toModuli = L (σ.holonomy w).trace) :
    ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ) ∞ f :=
  (hA f).2 fun σ hσ => by
    simp only [hf, Matrix.trace, Matrix.diag]
    exact L.contDiff.comp (ContDiff.sum fun i _ => hσ.contDiff_holonomy w i i)

variable [IsManifold (𝓡 (moduliDim g n)) ∞ (irreducibleModuli g n d)] (hg : 0 < g)

include hg

/-- **The derivative of a function of the trace** on the tangent vector of a curve of classes. -/
theorem mfderiv_apply_trace {L : ℂ →L[ℝ] ℝ}
    (hf : ∀ σ : IrreducibleRep g n d, f σ.toModuli = L (σ.holonomy w).trace)
    {γ : ℝ → IrreducibleRep g n d} (hγ : IsSmoothRepCurve γ) :
    (mfderiv (𝓡 (moduliDim g n)) 𝓘(ℝ) f (γ 0).toModuli
      (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ t).toModuli) 0 (1 : ℝ)) : ℝ) =
        L (velocity γ w * (γ 0).holonomy w).trace := by
  have h₁ := (hA.contMDiffAt_toModuli hg (isSmoothRepCurve_iff.1 hγ 0)).mdifferentiableAt (by simp)
  have h₂ := congrArg (fun A : ℝ →L[ℝ] ℝ => A 1) (mfderiv_comp (I := 𝓘(ℝ)) (0 : ℝ)
    ((contMDiff_apply_trace hA hf).mdifferentiableAt (by simp)) h₁)
  have h₃ : f ∘ (fun t => (γ t).toModuli) = fun t => L ((γ t).holonomy w).trace :=
    funext fun t => hf (γ t)
  rw [h₃] at h₂
  exact h₂.symm.trans ((congrArg (fun A : ℝ →L[ℝ] ℝ => A 1) mfderiv_eq_fderiv).trans
    (fderiv_apply_one_eq_deriv.trans (hasDerivAt_apply_trace L hγ w).deriv))

/-- **The derivative of the trace** on the tangent vector of a curve of classes. -/
theorem mfderiv_traceFunction
    (hf : ∀ σ : IrreducibleRep g n d, f σ.toModuli = (σ.holonomy w).trace.re)
    {γ : ℝ → IrreducibleRep g n d} (hγ : IsSmoothRepCurve γ) :
    (mfderiv (𝓡 (moduliDim g n)) 𝓘(ℝ) f (γ 0).toModuli
      (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ t).toModuli) 0 (1 : ℝ)) : ℝ) =
        (velocity γ w * (γ 0).holonomy w).trace.re :=
  mfderiv_apply_trace (L := Complex.reCLM) hA hg hf hγ

end Supplements.TangentMap

end
