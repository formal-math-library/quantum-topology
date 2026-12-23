import Canon.Bridge.Proofs.BHMV.LagrangianExists
import Canon.Bridge.Proofs.BHMV.SplittingFinite
import Canon.Lemmas.FurtherNotions.QuantumAction.Proofs.Dimension
import Canon.Lemmas.FurtherNotions.QuantumAction.Proofs.SurfaceAction
import Canon.Lemmas.QuantumRep.HeegaardOperators

/-!
# Null skeins of a closed surface

Some proofs divide the skein algebra of a surface by its null skeins, those that act by zero on the
state spaces of all the standard handlebodies into whose boundary the surface embeds.  The official
operator space divides it by the radical, the skeins that vanish in every embedding of the thickened
surface into `ℝ³`.  The radical always consists of null skeins.  For a connected closed surface, at
a root of unity of order `2p`, every null skein lies in the radical.

## Main results

* `Published3.Links.NullSkeins.mem_nullSkeinIdeal_of_mem_radical`: the radical consists of null
  skeins.
* `Published3.Links.NullSkeins.mem_nullSkeinIdeal_iff_of_closed`: the null skeins of a connected
  closed surface.
-/

open Function Module Set
open scoped Manifold ContDiff
open FurtherNotions.QuantumAction Skein.OtherBridge

noncomputable section

namespace Published3.Links.NullSkeins

local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩

section Surface

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] [SecondCountableTopology F] (o : Manifold.Orientation (𝓡 2) F)
  (A : ℂˣ)

/-- **The radical consists of null skeins.** -/
theorem mem_nullSkeinIdeal_of_mem_radical {x : Canon.SkeinAlgebra o.toOther ℂ A}
    (hx : skeinAlgebraEquiv ℂ A o finrank_euclideanSpace_fin x ∈
      QuantumRep.radical (Skein.thickenedOrientation o) A) :
    x ∈ Canon.QuantumRep.nullSkeinIdeal o.toOther ℂ A :=
  QuantumRep.mem_nullSkeinIdeal_of_mem_radical o A hx

end Surface

/-- If two surjective linear maps have targets of the same dimension and the kernel of the one lies
in the kernel of the other, then the kernels are equal. -/
theorem ker_le_of_surjective_of_finrank_eq {K M V W : Type*} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] {σ : M →ₗ[K] V} {ρ : M →ₗ[K] W} (hσ : Surjective σ) (hρ : Surjective ρ)
    (h : LinearMap.ker σ ≤ LinearMap.ker ρ) (hVW : finrank K V = finrank K W) :
    LinearMap.ker ρ ≤ LinearMap.ker σ := by
  let φ := ((LinearMap.ker σ).liftQ ρ h).comp (σ.quotKerEquivOfSurjective hσ).symm.toLinearMap
  have hφ : ∀ y, φ (σ y) = ρ y := fun y => congrArg ((LinearMap.ker σ).liftQ ρ h)
    ((σ.quotKerEquivOfSurjective hσ).symm_apply_apply (Submodule.Quotient.mk y))
  have hφi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hVW).2 fun w =>
    let ⟨y, hy⟩ := hρ w
    ⟨σ y, (hφ y).trans hy⟩
  exact fun x hx => hφi ((hφ x).trans (hx.trans (map_zero φ).symm))

variable {p : ℕ} (hp : 3 ≤ p) {A : ℂˣ} (hA : orderOf A = 2 * p)
include hp hA

/-- The skeins of a connected closed surface that act by zero on the space of a splitting of its
dimension form the radical. -/
theorem mem_radical_of_skeinOperator_eq_zero (S : BordismB.ExtendedSurface)
    [ConnectedSpace S.surface.carrier] {g : ℕ}
    (s : WRT.HeegaardSplitting S.surface.orientation g)
    (hs : finrank ℂ (WRT.StateSpace p A S) = finrank ℂ (WRT.BHMVSpace s ℂ A))
    {x : Skein.SkeinAlgebra S.surface.orientation ℂ A} (hx : WRT.skeinOperator s ℂ A x = 0) :
    x ∈ QuantumRep.radical (Skein.thickenedOrientation S.surface.orientation) A := by
  have hA' : IsPrimitiveRoot (A : ℂ) (2 * p) :=
    IsPrimitiveRoot.coe_units_iff.2 (hA ▸ IsPrimitiveRoot.orderOf A)
  obtain ⟨ρ, hρ⟩ := s.exists_algHom_skeinOperator ℂ A
  have := s.finite_bhmvSpace hp hA'
  have : Nontrivial (WRT.BHMVSpace s ℂ A) := ⟨_, _, s.mk_mk_empty_ne_zero ℂ A⟩
  have : Module.Finite ℂ (WRT.StateSpace p A S) :=
    Module.finite_of_finrank_pos (hs ▸ finrank_pos)
  have hle : LinearMap.ker (surfaceMap hp hA S) ≤ LinearMap.ker ρ.toLinearMap := fun y hy =>
    LinearMap.mem_ker.2 ((hρ y).trans (s.skeinOperator_eq_zero_of_mem_radical A
      ((ker_surfaceMap hp hA S).le hy)))
  exact (ker_surfaceMap hp hA S).le (ker_le_of_surjective_of_finrank_eq
    (surjective_surfaceMap hp hA S) (fun T => by
      obtain ⟨y, rfl⟩ := Export.surjective_skeinOperator s hp hA' T
      exact ⟨y, hρ y⟩) hle (by rw [finrank_linearMap, finrank_linearMap, hs])
    (LinearMap.mem_ker.2 ((hρ x).trans hx)))

/-- **The null skeins of a connected closed surface** are the skeins of the radical. -/
theorem mem_nullSkeinIdeal_iff_of_closed (S : BordismB.ClosedOrientedManifold 2)
    [ConnectedSpace S.carrier] [SecondCountableTopology S.carrier]
    {x : Canon.SkeinAlgebra S.orientation.toOther ℂ A} :
    x ∈ Canon.QuantumRep.nullSkeinIdeal S.orientation.toOther ℂ A ↔
      skeinAlgebraEquiv ℂ A S.orientation finrank_euclideanSpace_fin x ∈
        QuantumRep.radical (Skein.thickenedOrientation S.orientation) A := by
  refine ⟨fun hx => ?_, mem_nullSkeinIdeal_of_mem_radical S.orientation A⟩
  have hA' : IsPrimitiveRoot (A : ℂ) (2 * p) :=
    IsPrimitiveRoot.coe_units_iff.2 (hA ▸ IsPrimitiveRoot.orderOf A)
  obtain ⟨L, hL⟩ := S.exists_isLagrangianB
  have : ConnectedSpace (BordismB.ExtendedSurface.mk S L hL).surface.carrier :=
    ‹ConnectedSpace S.carrier›
  obtain ⟨g, s, hs⟩ := exists_splitting_finrank_eq hp hA' ⟨S, L, hL⟩
  refine mem_radical_of_skeinOperator_eq_zero hp hA ⟨S, L, hL⟩ s hs ?_
  obtain ⟨c, hc, Θ, hΘs, hΘ⟩ := Export.exists_stateSpace_intertwiner s
    (skeinAlgebraEquiv ℂ A S.orientation finrank_euclideanSpace_fin).toAlgHom
    (skeinAlgebraEquiv_mk ℂ A S.orientation finrank_euclideanSpace_fin)
  have h0 : Canon.bhmvRepresentation ℂ A hc x = 0 := by
    have h := (Canon.QuantumRep.mem_nullSkeinIdeal _ ℂ A).1 hx S.toOther [g] c hc id contMDiff_id
      injective_id (Canon.isOrientationPreserving_id _)
    rwa [Canon.SkeinAlgebra.map_id_apply] at h
  refine LinearMap.ext fun w => ?_
  obtain ⟨v, rfl⟩ := hΘs w
  refine (hΘ _ (Canon.isTQFTOperator_bhmvRepresentation ℂ A hc) x v).trans ?_
  rw [h0, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]

end Published3.Links.NullSkeins
