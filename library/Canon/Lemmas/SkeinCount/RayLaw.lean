/-
The rays of a four-chain, read as covectors.
-/
import Canon.Geometry.SkeinCount.Brane

/-!
# The rays of the four-chain as covectors

A four-chain that starts along the rays `±Jv` at a Lagrangian starts along the rays of the covectors
which the symplectic form makes of `±Jv`.
-/

open Set
open scoped Manifold ContDiff

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]

/-- Rays along `±Jv` are the rays of the covectors `±ω(·, Jv)`. -/
theorem StartsAlongRays.startsAlongCovectors {σ : SymplecticForm 𝓘(ℝ, E) X} {W : Type}
    [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] {i : M → X}
    {v : ∀ m : M, TangentSpace IM m} {c : W → X} {j : M ⊕ M → W}
    {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (h : StartsAlongRays i v c j J) (hi : σ.IsLagrangianEmbedding IM i)
    {α : ∀ m : M, TangentSpace IM m →L[ℝ] ℝ}
    (hα : ∀ (m : M) (w : TangentSpace IM m), σ.toFun (i m) ![mfderiv IM 𝓘(ℝ, E) i m w,
      J (i m) (mfderiv IM 𝓘(ℝ, E) i m (v m))] = α m w) :
    StartsAlongCovectors σ i α c j := by
  intro m ν hν
  obtain ⟨r, u, hr, hu⟩ := h m ν hν
  refine ⟨r, hr, fun w => ?_⟩
  have key (f : E [⋀^Fin 2]→L[ℝ] ℝ) (a b c : E) (t : ℝ) :
      f ![a, t • b + c] = t * f ![a, b] + f ![a, c] := by
    have h (v : E) : (![a, v] : Fin 2 → E) = Function.update ![a, 0] 1 v := by
      ext i; fin_cases i <;> rfl
    rw [h, f.map_update_add, f.map_update_smul, ← h, ← h, smul_eq_mul]
  refine (congrArg (fun v : E => (σ.toFun _ : E [⋀^Fin 2]→L[ℝ] ℝ) ![_, v]) hu).trans ?_
  exact (key (σ.toFun _) _ _ _ _).trans ((congrArg₂ (· + ·) (congrArg _ (hα _ w))
    (hi.2.2 _ w u)).trans (add_zero _))

end SkeinsOnBranes
