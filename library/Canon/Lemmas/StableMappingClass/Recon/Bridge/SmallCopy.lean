/-
Small copies of the spaces of Deligne–Mumford data with their push-forwards.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.LiftedBall
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Duality

/-!
# Small copies

The spaces of Deligne–Mumford data are homeomorphic to compact orbifolds in `Type`, on which the
integral is evaluation on a cycle with duality on every open set.  The transport of classes along
such homeomorphisms commutes with pull-backs and carries push-forwards to push-forwards, so
statements about transfers of spaces in `Type` apply to the moduli spaces.

## Main results

* `StableMappingClass.cohomologyRingTransport_pullback_of_comp_eq`: the transport commutes with
  pull-backs.
* `StableMappingClass.IsPushforward.transport`: it carries push-forwards to push-forwards.
* `StableMappingClass.Recon.exists_smallCopy`: the copies.
-/

open AlgebraicTopology DirectSum ModuliIntersectionData StableMappingClass.Moduli

universe u v w

noncomputable section

namespace StableMappingClass

variable {R : Type} [CommRing R] {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]

/-- The transport along a homeomorphism is surjective. -/
theorem surjective_cohomologyRingTransport (e : X ≃ₜ Y) :
    Function.Surjective (cohomologyRingTransport R (e : C(X, Y))) := fun a =>
  ⟨cohomologyRingTransport R (e.symm : C(Y, X)) a, by
    rw [cohomologyRingTransport_cohomologyRingTransport,
      show (e.symm : C(Y, X)).comp (e : C(X, Y)) = ContinuousMap.id X from
        ContinuousMap.ext e.symm_apply_apply,
      cohomologyRingTransport_eq_map, singularCohomologyRingMap_id]
    rfl⟩

/-- **The transport commutes with pull-backs** along a commuting square of maps. -/
theorem cohomologyRingTransport_pullback_of_comp_eq {X Y : Type u} {X' Y' : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']
    {f : C(X, Y)} {f' : C(X', Y')} {a : C(X', X)} {b : C(Y', Y)} (h : f.comp a = b.comp f')
    (γ : ComplexCohomology Y) :
    cohomologyRingTransport ℂ a (ComplexCohomology.pullback f γ) =
      ComplexCohomology.pullback f' (cohomologyRingTransport ℂ b γ) := by
  rw [ComplexCohomology.pullback, ComplexCohomology.pullback, ← cohomologyRingTransport_eq_map,
    ← cohomologyRingTransport_eq_map, cohomologyRingTransport_cohomologyRingTransport,
    cohomologyRingTransport_cohomologyRingTransport, h]

end StableMappingClass

namespace StableMappingClass.Moduli

variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]

end StableMappingClass.Moduli

namespace StableMappingClass

/-- **Push-forwards pass to homeomorphic copies**, for the transported integrations. -/
theorem IsPushforward.transport {X Y : Type u} {X' Y' : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y'] {f : C(X, Y)}
    {f' : C(X', Y')} (a : X' ≃ₜ X) (b : Y' ≃ₜ Y)
    (hf : f.comp (a : C(X', X)) = (b : C(Y', Y)).comp f')
    {I : ComplexCohomology X →ₗ[ℂ] ℂ} {J : ComplexCohomology Y →ₗ[ℂ] ℂ}
    {I' : ComplexCohomology X' →ₗ[ℂ] ℂ} {J' : ComplexCohomology Y' →ₗ[ℂ] ℂ}
    (hI : ∀ x, I' (cohomologyRingTransport ℂ (a : C(X', X)) x) = I x)
    (hJ : ∀ y, J' (cohomologyRingTransport ℂ (b : C(Y', Y)) y) = J y)
    {α : ComplexCohomology X} {β : ComplexCohomology Y} (h : IsPushforward f I J α β) :
    IsPushforward f' I' J' (cohomologyRingTransport ℂ (a : C(X', X)) α)
      (cohomologyRingTransport ℂ (b : C(Y', Y)) β) := fun γ => by
  obtain ⟨δ, rfl⟩ := surjective_cohomologyRingTransport b γ
  rw [← map_mul, hJ, h δ, ← cohomologyRingTransport_pullback_of_comp_eq hf, ← map_mul, hI]

end StableMappingClass

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}}

/-- **Small copies of the spaces of Deligne–Mumford data**: compact orbifolds in `Type` whose
integral is the given one and is evaluation on a cycle with duality on every open set. -/
theorem exists_smallCopy (hM : M.IsDeligneMumford) {g n : ℕ} (hs : 2 < 2 * g + n)
    (hd : 3 * g + n - 3 ≠ 0) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CompactSpace X)
      (e : X ≃ₜ M.space g n) (weight : X → ℕ) (chart : X → OrbifoldChart (3 * g + n - 3) X)
      (h : IsOrbifoldAtlas weight chart) (z : singularChain X (2 * (3 * g + n - 3))) (L : ℤ)
      (hz : singularChainBoundary X (2 * (3 * g + n - 3)) z = 0),
      L ≠ 0 ∧ (∀ W : Set X, IsOpen W → IsCycleDualityOn z W) ∧
        h.integral = (L : ℂ)⁻¹ • evalCycle z hz ∧
        ∀ a, h.integral (cohomologyRingTransport ℂ (e : C(X, M.space g n)) a) =
          M.integral g n a := by
  obtain ⟨hT, hC, weight, chart, h, hint⟩ := exists_isOrbifoldAtlas_space hM hs hd
  have := h.small
  let e := Shrink.homeomorph.{0} (M.space g n)
  have : T2Space (Shrink.{0} (M.space g n)) := e.t2Space
  have : CompactSpace (Shrink.{0} (M.space g n)) := e.compactSpace
  obtain ⟨z, L, hz, hL, hdual, heval⟩ := (h.mapHomeomorph e).exists_integral_eq_evalCycle hd
  refine ⟨_, inferInstance, inferInstance, inferInstance, e.symm, _, _, h.mapHomeomorph e, z, L,
    hz, hL, hdual, heval, fun a => ?_⟩
  rw [h.integral_mapHomeomorph hd e, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    cohomologyRingTransport_cohomologyRingTransport,
    show (e.symm : C(Shrink.{0} (M.space g n), M.space g n)).comp (e : C(M.space g n, _)) =
      ContinuousMap.id (M.space g n) from ContinuousMap.ext e.symm_apply_apply,
    cohomologyRingTransport_eq_map, singularCohomologyRingMap_id, hint]
  rfl

end StableMappingClass.Recon
