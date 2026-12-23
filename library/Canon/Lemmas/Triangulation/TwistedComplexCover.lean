/-
The twisted chain complex of a triangulated space through its universal covering.
-/
import Canon.Lemmas.Triangulation.TwistedUniversal
import Canon.Triangulation.Torsion

/-!
# The twisted chain complex through the universal covering

* `TriangulationB.exists_iso_universalTwisted`: the twisted chain complex of a triangulated space
  `X` is `C_*(X̃) ⊗_{ℤ[π₁(X, x₀)]} F ^ k`, for the universal covering `X̃`.
-/

open Checks.TwistedUniversalCover
open scoped Matrix

namespace TriangulationB

variable {X : Type} [TopologicalSpace X] [T2Space X] [PathConnectedSpace X] (T : TriangulationB X)
  {x₀ : X} (γ : ∀ x, Path.Homotopic.Quotient x₀ x) {F : Type} [Field F] {k : ℕ}
  (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F)

/-- **The twisted chain complex is `C_*(X̃) ⊗_{ℤ[π₁(X, x₀)]} F ^ k`** for the universal covering
`X̃` of `X`. The function that is `1` at `(s, i)` and `0` elsewhere corresponds to `σ ⊗ eᵢ`, where
`σ` is the lift of the simplex `s` through the point `γ v` over its least vertex `v`. -/
theorem exists_iso_universalTwisted : ∃ e : T.twistedChainComplex ρ γ ≅ T.universalTwisted ρ,
    ∀ n (s : T.Simplex n) (i : Fin k), (e.hom.f n).hom (Pi.single (s, i) 1) =
      tmul (concatRep ρ) (liftedSimplex γ s) (Pi.single i 1) := by
  refine ⟨HomologicalComplex.Hom.isoOfComponents
    (fun n => (T.liftedBasis γ ρ n).equivFun.symm.toModuleIso) ?_, fun n s i => ?_⟩
  · rintro _ n rfl
    have hd : (T.twistedChainComplex ρ γ).d (n + 1) n =
        ModuleCat.ofHom (Matrix.mulVecLin (T.twistedBoundary ρ γ n)) :=
      ChainComplex.of_d (fun n => ModuleCat.of F (T.Simplex n × Fin k → F))
        (fun n => ModuleCat.ofHom (Matrix.mulVecLin (T.twistedBoundary ρ γ n))) n
    rw [hd]
    refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
    have h := LinearMap.toMatrix_mulVec_repr (T.liftedBasis γ ρ (n + 1)) (T.liftedBasis γ ρ n)
      ((T.universalTwisted ρ).d (n + 1) n).hom ((T.liftedBasis γ ρ (n + 1)).equivFun.symm v)
    rw [← T.twistedBoundary_eq_toMatrix] at h
    refine (LinearEquiv.eq_symm_apply _).2 (h.symm.trans (congrArg _ ?_))
    exact (T.liftedBasis γ ρ (n + 1)).equivFun.apply_symm_apply v
  · rw [← T.liftedBasis_apply]
    have h : Pi.single (s, i) 1 = (T.liftedBasis γ ρ n).equivFun (T.liftedBasis γ ρ n (s, i)) :=
      funext fun j => by rw [Module.Basis.equivFun_self, Pi.single_apply]; simp only [eq_comm]
    exact (LinearEquiv.symm_apply_eq _).2 h

end TriangulationB
