/-
The automorphism of the completion at a commuting pair that belongs to the second loop.
-/
import Canon.Lemmas.StatementNotions.GenusOne.RigidTwist
import Canon.Lemmas.StatementNotions.GenusOne.TriangularRigidity
import Canon.Lemmas.StatementNotions.SurfaceRelations.Dimension

/-!
# The twist of the functions near a commuting pair of a reductive group

Let `p u` be the triangular factors of the commutator of two points near a commuting pair `(x, y)`
of a reductive group, `x` in the torus.  They are rigid, so conjugation by `u y` extends to an
automorphism of the functions near the pair.

## Main results

* `StatementNotions.GenusOne.exists_twist`
-/

open AffineGroup ChainFactorization ChainFactorization.ClassicalCharacterVariety QuantumGroup
open ShortProofs.GoodLocus StatementNotions.CommutingPairs

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ}

/-- The image of a triangular point is triangular. -/
theorem IsTriangular.map {S T : Type*} [CommRing S] [Algebra ℂ S] [CommRing T] [Algebra ℂ T]
    {N : AddSubmonoid Λ} {t : Λ → S} {u : Points ℂ (ClassicalFunctions G) S}
    (h : IsTriangular N t u) (π : S →ₐ[ℂ] T) : IsTriangular N (fun x ↦ π (t x)) (Points.map π u) :=
  fun M hM x y v hv ψ hψ ↦ by
    obtain ⟨h1, h2⟩ := h M hM x y v hv ψ hψ
    exact ⟨fun hxy ↦ (congrArg π (h1 hxy)).trans (map_smul π _ _),
      fun hxy ↦ (congrArg π (h2 hxy)).trans (map_zero π)⟩

/-- **The twist of the functions near a commuting pair** `(x, y)`, `x` in the torus.  Let `p u` be
the triangular factors of the commutator.  Conjugation by `u y` is an automorphism of the functions
that is trivial modulo an ideal which contains the relations of commuting pairs. -/
theorem exists_twist {φ₀ : ClassicalFunctions G →ₐc[ℂ] AddMonoidAlgebra ℂ Λ}
    (hφ₀ : IsWeightTorus G φ₀) {τ : Points ℂ (AddMonoidAlgebra ℂ Λ) ℂ}
    {χ : FramedRing (ClassicalFunctions G) 1 →ₐ[ℂ] ℂ}
    (hχ : relationIdeal (ClassicalFunctions G) 1 ≤ RingHom.ker χ)
    (hτ : (universalPoint (ClassicalFunctions G) 1 (.inl 0)).map χ = torusPoints φ₀ τ)
    {x y u p : Points ℂ (ClassicalFunctions G)
      (AdicCompletion (RingHom.ker χ) (FramedRing (ClassicalFunctions G) 1))}
    (hx : x = (universalPoint _ 1 (.inl 0)).map (IsScalarTower.toAlgHom ℂ _ _))
    (hy : y = (universalPoint _ 1 (.inr 0)).map (IsScalarTower.toAlgHom ℂ _ _))
    (hu : ∀ f, u.hom f - algebraMap ℂ _ (Coalgebra.counit f) ∈
      (RingHom.ker χ).map (algebraMap (FramedRing (ClassicalFunctions G) 1) _))
    {t : Λ → AdicCompletion (RingHom.ker χ) (FramedRing (ClassicalFunctions G) 1)}
    (hut : IsTriangular (.closure (Set.range fun i => -G.root i)) t u)
    (hpt : IsTriangular (.closure (Set.range G.root)) t p) (h : p * u = x * y * x⁻¹ * y⁻¹) :
    ∃ ψ : AdicCompletion (RingHom.ker χ) (FramedRing (ClassicalFunctions G) 1) ≃ₐ[ℂ]
        AdicCompletion (RingHom.ker χ) (FramedRing (ClassicalFunctions G) 1),
      x.map ψ.toAlgHom = (u * y) * x * (u * y)⁻¹ ∧
      (∀ s, ψ s - s ∈ Ideal.span (Set.range fun f => ψ (x.hom f) - x.hom f)) ∧
      (relationIdeal (ClassicalFunctions G) 1).map (algebraMap _ _) ≤
        Ideal.span (Set.range fun f => ψ (x.hom f) - x.hom f) := by
  have := finiteType_classicalFunctions G
  have := SurfaceRelations.smooth_framedRing (H := ClassicalFunctions G) 1
  have := Algebra.FiniteType.isNoetherianRing ℂ (FramedRing (ClassicalFunctions G) 1)
  subst hx hy
  refine exists_twist_of_isRigid hχ (fun T _ _ π m J hJm hmJ hx hu hp ↦ ?_) h hu
  refine eq_one_of_isTriangular hφ₀ (τ := τ) hJm hmJ (fun f ↦ ?_) hu (hut.map π) (hpt.map π) hp
  rw [← hτ]
  exact hx f

end StatementNotions.GenusOne
