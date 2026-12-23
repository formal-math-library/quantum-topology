/-
The virtual fibring criterion from its group-theoretic core.
-/
import Canon.Lemmas.GroupTheory.BiOrder.RightAngledArtin
import Canon.Manifold3.VirtualFibringCriterion.Proofs.FibredClass
import Canon.Manifold3.VirtualFibringCriterion.Proofs.QuasiFibredLimit
import Mathlib.GroupTheory.Index
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.Covering.Basic

/-!
# The virtual fibring criterion from its group-theoretic core

Suppose a subgroup `K` of finite index of `π₁(M)`, without elements of order two, has a surjection
onto `ℤ` with finitely generated kernel, and every non-zero real character of `π₁(M)` is on `K`
a pointwise limit of positive multiples of such surjections.  If the covering of `K` is an
irreducible manifold, the conclusions of the criterion follow.

* `Manifold3.exists_finite_covering_fibred_of_characters`
* `SimpleGraph.RightAngledArtinGroup.eq_one_of_mul_self`: right-angled Artin groups have no
  elements of order two.
-/

open Topology
open scoped Manifold ContDiff

/-- A finitely generated right-angled Artin group has no element of order two. -/
theorem SimpleGraph.RightAngledArtinGroup.eq_one_of_mul_self {n : ℕ} {Γ : SimpleGraph (Fin n)}
    {g : Γ.RightAngledArtinGroup} (h : g * g = 1) : g = 1 := by
  obtain ⟨o, hl, hr⟩ := Group.BiOrder.exists_linearOrder
    (SimpleGraph.RightAngledArtinGroup.biOrderable Γ)
  let : LinearOrder Γ.RightAngledArtinGroup := o
  rcases lt_trichotomy g 1 with hg | hg | hg
  · exact absurd h (ne_of_lt ((mul_le_of_le_one_right' hg.le).trans_lt hg))
  · exact hg
  · exact absurd h (ne_of_gt (hg.trans_le (le_mul_of_one_le_right' hg.le)))

namespace Manifold3

/-- The conclusions of the virtual fibring criterion, from a subgroup `K` of finite index with
enough classes with finitely generated kernel and an irreducible covering manifold of `K`. -/
theorem exists_finite_covering_fibred_of_characters
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] (x₀ : M) (K : Subgroup (FundamentalGroup M x₀))
    (hK2 : ∀ g ∈ K, g * g = 1 → g = 1)
    (hfib : ∃ ψ : K →* Multiplicative ℤ, Function.Surjective ψ ∧ ψ.ker.FG)
    (hlim : ∀ v : RealFirstCohomology M x₀, v ≠ 0 → ∀ F : Finset K, ∀ ε > (0 : ℝ),
      ∃ (t : ℝ) (ψ : K →* Multiplicative ℤ), 0 < t ∧ Function.Surjective ψ ∧ ψ.ker.FG ∧
        ∀ g ∈ F, |v (Additive.ofMul (g : FundamentalGroup M x₀)) - t * (ψ g).toAdd| < ε)
    (hcov : ∃ (M' : Type) (_ : TopologicalSpace M') (_ : ChartedSpace (EuclideanHalfSpace 3) M')
      (_ : IsManifold (𝓡∂ 3) ∞ M') (p : C(M', M)) (y : M') (hy : p y = x₀),
      T2Space M' ∧ SecondCountableTopology M' ∧ CompactSpace M' ∧ ConnectedSpace M' ∧
        IsCoveringMap p ∧ Function.Surjective p ∧ (∀ x, (p ⁻¹' {x}).Finite) ∧
        IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ p ∧ IsIrreducible M' ∧
        Function.Injective (FundamentalGroup.mapOfEq p hy) ∧
        (FundamentalGroup.mapOfEq p hy).range = K) :
    (∃ (M' : Type) (_ : TopologicalSpace M') (_ : ChartedSpace (EuclideanHalfSpace 3) M')
      (_ : IsManifold (𝓡∂ 3) ∞ M') (p : C(M', M)),
      ConnectedSpace M' ∧ IsCoveringMap p ∧ Function.Surjective p ∧
        (∀ x, (p ⁻¹' {x}).Finite) ∧ IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ p ∧
        IsFibredOverCircle M') ∧
    ∀ v : RealFirstCohomology M x₀, v ≠ 0 →
      ∃ (M' : Type) (_ : TopologicalSpace M') (_ : ChartedSpace (EuclideanHalfSpace 3) M')
        (_ : IsManifold (𝓡∂ 3) ∞ M') (p : C(M', M)) (y : M') (hy : p y = x₀),
        ConnectedSpace M' ∧ IsCoveringMap p ∧ Function.Surjective p ∧
          (∀ x, (p ⁻¹' {x}).Finite) ∧ IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ p ∧
          IsQuasiFibred (v.comp (MonoidHom.toAdditive (FundamentalGroup.mapOfEq p hy))) := by
  obtain ⟨M', _, _, _, p, y, hy, _, _, _, _, hp, hps, hpf, hpd, hirr, hinj, hrange⟩ := hcov
  let e : FundamentalGroup M' y ≃* K :=
    (MonoidHom.ofInjective hinj).trans (MulEquiv.subgroupCongr hrange)
  have hef : ∀ γ, ((e γ : K) : FundamentalGroup M x₀) = FundamentalGroup.mapOfEq p hy γ :=
    fun _ => rfl
  have h2 : ∀ γ : FundamentalGroup M' y, γ * γ = 1 → γ = 1 := fun γ h => by
    apply hinj
    rw [map_one, ← hef]
    exact hK2 _ (e γ).2 (by rw [hef, ← map_mul, h, map_one])
  have key : ∀ ψ : K →* Multiplicative ℤ, Function.Surjective ψ → ψ.ker.FG →
      IsSmoothlyFibred (ψ.comp e.toMonoidHom) ∧ IsFibredOverCircle M' := fun ψ hψ hfg => by
    refine isSmoothlyFibred_and_isFibredOverCircle_of_fg_ker hirr (hψ.comp e.surjective) ?_ h2
    classical
    obtain ⟨S, hS⟩ := hfg
    refine ⟨S.image e.symm, ?_⟩
    have hker : (ψ.comp e.toMonoidHom).ker = ψ.ker.map e.symm.toMonoidHom := by
      ext γ
      simp only [Subgroup.mem_map, MonoidHom.mem_ker, MonoidHom.comp_apply,
        MulEquiv.coe_toMonoidHom]
      refine ⟨fun h => ⟨e γ, h, e.symm_apply_apply γ⟩, ?_⟩
      rintro ⟨k, hk, rfl⟩
      rwa [e.apply_symm_apply]
    rw [hker, ← hS, MonoidHom.map_closure, Finset.coe_image]
    rfl
  obtain ⟨ψ₀, hψ₀, hfg₀⟩ := hfib
  refine ⟨⟨M', inferInstance, inferInstance, inferInstance, p, inferInstance, hp, hps, hpf, hpd,
      (key ψ₀ hψ₀ hfg₀).2⟩, fun v hv => ⟨M', inferInstance, inferInstance, inferInstance, p, y, hy,
      inferInstance, hp, hps, hpf, hpd, isQuasiFibred_of_forall_exists_near _ fun F ε hε => ?_⟩⟩
  classical
  obtain ⟨t, ψ, ht, hψ, hfg, hF⟩ := hlim v hv (F.image e) ε hε
  exact ⟨t, ψ.comp e.toMonoidHom, ht, (key ψ hψ hfg).1, fun g hg =>
    hF (e g) (Finset.mem_image_of_mem e hg)⟩

end Manifold3
