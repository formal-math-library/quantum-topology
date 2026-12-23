/-
The tangent space of the irreducible locus as twisted first cohomology.
-/
import Canon.Lemmas.SU2Rep.LocusTangent

/-!
# The tangent map of the irreducible locus

At an irreducible representation `ρ` of a group with tangent charts, the quotient of the crossed
homomorphisms by the principal ones is linearly equivalent to the tangent space of the
irreducible locus at the class of `ρ`: the class of `u` goes to the tangent vector along which
the trace function of every `δ` has the derivative `Re tr (u δ * ρ δ)`.  These derivatives
separate tangent vectors, so they determine the equivalence.

## Main results

* `SU2Rep.mfderiv_repSpaceTrace`: the derivative of one trace function is the component of the
  derivative of trace coordinates.
* `SU2Rep.HasTangentCharts.eq_of_mfderiv_repSpaceTrace_eq`: trace functions separate tangent
  vectors.
* `SU2Rep.HasTangentCharts.exists_linearEquiv_tangentSpace`: the equivalence.
-/

open Matrix
open scoped Manifold ContDiff

namespace SU2Rep

variable {Γ : Type*} [Group Γ] {n : ℕ} [HasTraceCharts Γ n]

/-- The trace function of `δ` has as derivative the only component of the derivative of the
trace coordinate given by `δ`. -/
theorem mfderiv_repSpaceTrace (δ : Γ) (z : irreducibleLocus Γ) (v : TangentSpace (𝓡 n) z) :
    mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun w : irreducibleLocus Γ => RepSpace.trace δ w.1) z v =
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
        (mfderiv (𝓡 n) (𝓡 1) (traceCoord fun _ : Fin 1 => δ) z v) := by
  have hcoord : MDifferentiableAt (𝓡 n) (𝓡 1) (traceCoord fun _ : Fin 1 => δ) z :=
    (contMDiff_traceCoord_locus (n := n) _).mdifferentiableAt (by simp)
  have h := (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasMFDerivAt
    |>.comp z hcoord.hasMFDerivAt
  exact congrArg (fun L : TangentSpace (𝓡 n) z →L[ℝ] ℝ => L v) h.mfderiv

namespace HasTangentCharts

variable {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ}

/-- Along the tangent vector of a crossed homomorphism `f` the trace function of `δ` has
derivative `Re tr (f δ * ρ δ)`. -/
theorem mfderiv_repSpaceTrace_tangentOfCocycle (hΓ : HasTangentCharts Γ n)
    (hρ : RepSpace.mk ρ ∈ irreducibleLocus Γ) (δ : Γ) {f : Γ → Matrix (Fin 2) (Fin 2) ℂ}
    (hf : f ∈ cocycles ρ) :
    mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun z : irreducibleLocus Γ => RepSpace.trace δ z.1)
      ⟨RepSpace.mk ρ, hρ⟩ (tangentOfCocycle hρ f) = ((f δ * (ρ δ).1).trace).re :=
  (mfderiv_repSpaceTrace δ _ _).trans
    (congrArg (fun u : EuclideanSpace ℝ (Fin 1) => u 0) (hΓ.mfderiv_traceCoord hρ _ hf))

/-- Tangent vectors along which all trace functions have the same derivatives are equal. -/
theorem eq_of_mfderiv_repSpaceTrace_eq (hΓ : HasTangentCharts Γ n)
    (hρ : RepSpace.mk ρ ∈ irreducibleLocus Γ)
    {v w : TangentSpace (𝓡 n) (⟨RepSpace.mk ρ, hρ⟩ : irreducibleLocus Γ)}
    (h : ∀ δ : Γ,
      mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun z : irreducibleLocus Γ => RepSpace.trace δ z.1)
          ⟨RepSpace.mk ρ, hρ⟩ v =
        mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun z : irreducibleLocus Γ => RepSpace.trace δ z.1)
          ⟨RepSpace.mk ρ, hρ⟩ w) :
    v = w := by
  obtain ⟨f, hf, rfl⟩ := hΓ.exists_tangentOfCocycle_eq hρ v
  obtain ⟨f', hf', rfl⟩ := hΓ.exists_tangentOfCocycle_eq hρ w
  rw [← sub_eq_zero, ← map_sub, hΓ.tangentOfCocycle_eq_zero_iff hρ (sub_mem hf hf')]
  obtain ⟨γ₀, δ₀, hne⟩ :=
    (forall_invariant_iff_exists_not_commute ρ).1 (mk_mem_irreducibleLocus_iff.1 hρ)
  refine mem_coboundaries_of_re_trace_eq_zero hne (sub_mem hf hf') fun δ => ?_
  have h1 := h δ
  rw [hΓ.mfderiv_repSpaceTrace_tangentOfCocycle hρ δ hf,
    hΓ.mfderiv_repSpaceTrace_tangentOfCocycle hρ δ hf'] at h1
  rw [Pi.sub_apply, sub_mul, trace_sub, Complex.sub_re, sub_eq_zero]
  exact h1

/-- At an irreducible representation `ρ` the twisted first cohomology, crossed homomorphisms
modulo principal ones, is linearly equivalent to the tangent space of the irreducible locus: the
class of `u` goes to the vector along which the trace function of every `δ` has derivative
`Re tr (u δ * ρ δ)`. -/
theorem exists_linearEquiv_tangentSpace (hΓ : HasTangentCharts Γ n)
    (hρ : RepSpace.mk ρ ∈ irreducibleLocus Γ) :
    ∃ L : (cocycles ρ ⧸ (coboundaries ρ).submoduleOf (cocycles ρ)) ≃ₗ[ℝ]
        TangentSpace (𝓡 n) (⟨RepSpace.mk ρ, hρ⟩ : irreducibleLocus Γ),
      ∀ (u : cocycles ρ) (δ : Γ),
        mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun z : irreducibleLocus Γ => RepSpace.trace δ z.1)
            ⟨RepSpace.mk ρ, hρ⟩ (L (Submodule.Quotient.mk u)) =
          ((u.1 δ * (ρ δ).1).trace).re := by
  set T := (tangentOfCocycle (n := n) hρ).comp (cocycles ρ).subtype
  have hker : LinearMap.ker T = (coboundaries ρ).submoduleOf (cocycles ρ) := by
    ext u
    exact hΓ.tangentOfCocycle_eq_zero_iff hρ u.2
  have hsurj : Function.Surjective T := fun v =>
    (hΓ.exists_tangentOfCocycle_eq hρ v).elim fun f hf => ⟨⟨f, hf.1⟩, hf.2⟩
  refine ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (T.quotKerEquivOfSurjective hsurj),
    fun u δ => ?_⟩
  exact hΓ.mfderiv_repSpaceTrace_tangentOfCocycle hρ δ u.2

end HasTangentCharts

end SU2Rep
