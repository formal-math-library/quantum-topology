/-
Quasi-fibred classes as pointwise limits.
-/
import Canon.Lemmas.Covering.FiniteGeneration
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Manifold3.QuasiFibred
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Quasi-fibred classes as pointwise limits

The fundamental group of a compact 3-manifold is finitely generated, so the module topology of
its real first cohomology is that of convergence at each group element.

* `Manifold3.isQuasiFibred_of_forall_exists_near`
-/

open Topology
open scoped Manifold ContDiff

namespace Manifold3

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] {x₀ : M}

/-- A real class of a compact connected 3-manifold is quasi-fibred as soon as on every finite
family of loops it is approximated by positive multiples of fibred classes. -/
theorem isQuasiFibred_of_forall_exists_near (v : RealFirstCohomology M x₀)
    (h : ∀ F : Finset (FundamentalGroup M x₀), ∀ ε > (0 : ℝ),
      ∃ (t : ℝ) (φ : FundamentalGroup M x₀ →* Multiplicative ℤ), 0 < t ∧ IsSmoothlyFibred φ ∧
        ∀ g ∈ F, |v (Additive.ofMul g) - t * (φ g).toAdd| < ε) :
    IsQuasiFibred v := by
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  obtain ⟨S, hS, hSfin⟩ := Group.fg_iff.mp
    ((ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ 3) M).fundamentalGroup_fg x₀)
  have : Fintype S := hSfin.fintype
  let R : RealFirstCohomology M x₀ →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun w s => w (Additive.ofMul (s : FundamentalGroup M x₀))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hR : Function.Injective R := fun w w' e => by
    have e' : AddMonoidHom.toMultiplicativeRight w = AddMonoidHom.toMultiplicativeRight w' :=
      MonoidHom.eq_of_eqOn_dense hS fun s hs => congrArg Multiplicative.ofAdd (congrFun e ⟨s, hs⟩)
    exact AddMonoidHom.toMultiplicativeRight.injective e'
  obtain ⟨G, hG⟩ := LinearMap.exists_leftInverse_of_injective R (LinearMap.ker_eq_bot.mpr hR)
  let : TopologicalSpace (RealFirstCohomology M x₀) := moduleTopology ℝ _
  have : IsModuleTopology ℝ (RealFirstCohomology M x₀) := ⟨rfl⟩
  have : ContinuousAdd (RealFirstCohomology M x₀) := IsModuleTopology.toContinuousAdd ℝ _
  have hGc : Continuous G := IsModuleTopology.continuous_of_linearMap G
  have hGR : ∀ w, G (R w) = w := fun w => LinearMap.congr_fun hG w
  show v ∈ closure _
  rw [← hGR v]
  refine closure_mono (t := {w | ∃ (t : ℝ) (φ : FundamentalGroup M x₀ →* Multiplicative ℤ),
    0 < t ∧ IsSmoothlyFibred φ ∧ w = t • realClass φ}) ?_ (mem_closure_image hGc.continuousAt
      (s := R '' {w | ∃ (t : ℝ) (φ : FundamentalGroup M x₀ →* Multiplicative ℤ),
        0 < t ∧ IsSmoothlyFibred φ ∧ w = t • realClass φ}) ?_)
  · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    rwa [hGR]
  · rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨t, φ, ht, hφ, hF⟩ := h ((Finset.univ : Finset S).map ⟨Subtype.val, Subtype.val_injective⟩) ε hε
    refine ⟨R (t • realClass φ), ⟨_, ⟨t, φ, ht, hφ, rfl⟩, rfl⟩, (dist_pi_lt_iff hε).mpr fun s => ?_⟩
    rw [Real.dist_eq]
    exact hF s (Finset.mem_map.mpr ⟨s, Finset.mem_univ _, rfl⟩)

end Manifold3
