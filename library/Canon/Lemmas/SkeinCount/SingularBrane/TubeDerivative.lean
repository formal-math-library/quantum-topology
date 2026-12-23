/-
The derivative of a cotangent neighbourhood of a Lagrangian.
-/
import Canon.Geometry.Manifold.Symplectic.Tame
import Canon.Lemmas.ComplementaryLemmas.Cotangent.BaseFunction
import Canon.Lemmas.ComplementaryLemmas.Cotangent.ZeroSection

/-!
# The derivative of a cotangent neighbourhood

A map of the cotangent bundle of a Lagrangian that extends its inclusion, and whose derivative along
the fibres is dual to the tangent spaces, is a local diffeomorphism along the zero section.

## Main results

* `SkeinsOnBranes.pairing_mfderiv_of_dual`: its derivative there is dual to the tangent spaces.
* `SkeinsOnBranes.bijective_mfderiv_of_dual`: it is bijective.
-/

open Function Manifold
open scoped ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : SymplecticForm 𝓘(ℝ, E) X} {i : M → X} {Φ : CotangentBundle IM M → X}

/-- The derivative along the zero section of a map of the cotangent bundle which is the inclusion of
the Lagrangian there. -/
theorem mfderiv_cotangent_apply {m : M}
    (hΦ : MDifferentiableAt (IM.prod 𝓘(ℝ, F →L[ℝ] ℝ)) 𝓘(ℝ, E) Φ ⟨m, 0⟩)
    (h0 : ∀ m, Φ ⟨m, 0⟩ = i m) (w : F) (α : F →L[ℝ] ℝ) :
    (show E from mfderiv (IM.prod 𝓘(ℝ, F →L[ℝ] ℝ)) 𝓘(ℝ, E) Φ ⟨m, 0⟩ (w, α)) =
      (show E from mfderiv IM 𝓘(ℝ, E) i m w) +
        show E from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => Φ ⟨m, t • α⟩) 0 (1 : ℝ) := by
  let D : F × (F →L[ℝ] ℝ) →L[ℝ] E := mfderiv (IM.prod 𝓘(ℝ, F →L[ℝ] ℝ)) 𝓘(ℝ, E) Φ ⟨m, 0⟩
  have h1 : D (w, 0) = mfderiv IM 𝓘(ℝ, E) i m w := by
    have h := (hΦ.hasMFDerivAt.comp m (ComplementaryLemmas.hasMFDerivAt_zeroSection m)).mfderiv
    rw [show (Φ ∘ fun y => (⟨y, 0⟩ : CotangentBundle IM M)) = i from funext h0] at h
    exact (DFunLike.congr_fun h w).symm
  have h2 : D (0, α) = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => Φ ⟨m, t • α⟩) 0 (1 : ℝ) := by
    have e : (⟨m, (0 : ℝ) • α⟩ : CotangentBundle IM M) = ⟨m, 0⟩ :=
      congrArg (fun β : F →L[ℝ] ℝ => (⟨m, β⟩ : CotangentBundle IM M)) (zero_smul ℝ α)
    have h3 : HasMFDerivAt (IM.prod 𝓘(ℝ, F →L[ℝ] ℝ)) 𝓘(ℝ, E) Φ ⟨m, (0 : ℝ) • α⟩ D := by
      rw [e]
      exact hΦ.hasMFDerivAt
    have h4 : HasDerivAt (fun t : ℝ => t • α) α 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const α
    have h5 := h3.comp (0 : ℝ) (hasMFDerivWithinAt_univ.1
      (ComplementaryLemmas.hasMFDerivWithinAt_fibre (x := m) h4.hasDerivWithinAt))
    exact ((DFunLike.congr_fun h5.mfderiv (1 : ℝ)).trans (congrArg D (one_smul ℝ _))).symm
  exact (congrArg D (by simp : (w, α) = (w, 0) + (0, α))).trans
    ((map_add D _ _).trans (congrArg₂ (· + ·) h1 h2))

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- A map of the cotangent bundle which is the inclusion of the Lagrangian on the zero section, and
dual to it along the fibres, is dual to it along the zero section. -/
theorem pairing_mfderiv_of_dual (hi : σ.IsLagrangianEmbedding IM i) {m : M}
    (hΦ : MDifferentiableAt (IM.prod 𝓘(ℝ, F →L[ℝ] ℝ)) 𝓘(ℝ, E) Φ ⟨m, 0⟩)
    (h0 : ∀ m, Φ ⟨m, 0⟩ = i m)
    (hd : ∀ (α : F →L[ℝ] ℝ) (w : TangentSpace IM m), σ.toFun (i m) ![mfderiv IM 𝓘(ℝ, E) i m w,
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => Φ ⟨m, t • α⟩) 0 (1 : ℝ)] = α w)
    (v w : F) (α : F →L[ℝ] ℝ) : σ.toFun (i m) ![mfderiv IM 𝓘(ℝ, E) i m v,
      mfderiv (IM.prod 𝓘(ℝ, F →L[ℝ] ℝ)) 𝓘(ℝ, E) Φ ⟨m, 0⟩ (w, α)] = α v := by
  have key (f : E [⋀^Fin 2]→L[ℝ] ℝ) (a b c : E) : f ![a, b + c] = f ![a, b] + f ![a, c] := by
    have h (v : E) : (![a, v] : Fin 2 → E) = update ![a, 0] 1 v := by
      ext i; fin_cases i <;> rfl
    rw [h, f.map_update_add, ← h, ← h]
  exact (congrArg (fun u : E => σ.toFun (i m) ![mfderiv IM 𝓘(ℝ, E) i m v, u])
    (mfderiv_cotangent_apply hΦ h0 w α)).trans ((key _ _ _ _).trans
      ((congrArg₂ (· + ·) (hi.2.2 m v w) (hd α v)).trans (zero_add _)))

/-- A map of the cotangent bundle which is the inclusion of the Lagrangian on the zero section, and
dual to it along the fibres, has a bijective derivative along the zero section. -/
theorem bijective_mfderiv_of_dual (hi : σ.IsLagrangianEmbedding IM i) {m : M}
    (hΦ : MDifferentiableAt (IM.prod 𝓘(ℝ, F →L[ℝ] ℝ)) 𝓘(ℝ, E) Φ ⟨m, 0⟩)
    (h0 : ∀ m, Φ ⟨m, 0⟩ = i m)
    (hd : ∀ (α : F →L[ℝ] ℝ) (w : TangentSpace IM m), σ.toFun (i m) ![mfderiv IM 𝓘(ℝ, E) i m w,
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => Φ ⟨m, t • α⟩) 0 (1 : ℝ)] = α w) :
    Bijective (mfderiv (IM.prod 𝓘(ℝ, F →L[ℝ] ℝ)) 𝓘(ℝ, E) Φ ⟨m, 0⟩) := by
  let D : F × (F →L[ℝ] ℝ) →L[ℝ] E := mfderiv (IM.prod 𝓘(ℝ, F →L[ℝ] ℝ)) 𝓘(ℝ, E) Φ ⟨m, 0⟩
  have hD : Injective D := by
    refine (injective_iff_map_eq_zero D).2 ?_
    rintro ⟨w, α⟩ h
    obtain rfl : α = 0 := ContinuousLinearMap.ext fun v =>
      (pairing_mfderiv_of_dual hi hΦ h0 hd v w α).symm.trans
        ((congrArg (fun u : E => σ.toFun (i m) ![mfderiv IM 𝓘(ℝ, E) i m v, u]) h).trans
          ((σ.toFun (i m)).map_coord_zero (1 : Fin 2) rfl))
    exact Prod.ext (hi.1.injective_mfderiv m (add_right_cancel (G := E)
      ((mfderiv_cotangent_apply hΦ h0 w 0).symm.trans (h.trans
        ((map_zero D).symm.trans (mfderiv_cotangent_apply hΦ h0 0 0)))))) rfl
  have h1 : Module.finrank ℝ (F →L[ℝ] ℝ) = Module.finrank ℝ F :=
    (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := F) (F' := ℝ)).finrank_eq.symm.trans
      Subspace.dual_finrank_eq
  exact ⟨hD, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (D : F × (F →L[ℝ] ℝ) →ₗ[ℝ] E)) (by rw [Module.finrank_prod, h1, hi.2.1, two_mul])).1 hD⟩

end SkeinsOnBranes
