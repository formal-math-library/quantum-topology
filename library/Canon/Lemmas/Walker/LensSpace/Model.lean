/-
Smooth oriented lens spaces and their standard splittings.
-/
import Canon.Lemmas.Manifold3.LensSpace.SmoothModel
import Canon.Lemmas.Walker.LensSpace.LensMarking
import Canon.Lemmas.Walker.LensSpace.Torus

/-!
# Lens spaces and their solid tori

For coprime `p > 0` and `q` there is an oriented 3-manifold that is the lens space `L(p, q)`, and
its two standard solid tori form a Heegaard splitting.

## Main results

* `ComparisonTheorems.Walker.exists_lensSpace`: existence.
* `ComparisonTheorems.Walker.range_comp_eq_solidTorus`: the representations that come from a solid torus.
* `ComparisonTheorems.Walker.exists_isMarking_lens_three`: the standard marking of `L(3, 2)`.
-/

open Set Manifold3 Matrix
open Casson.IsCassonOrientation
open Published3 (lensLower lensUpper)
open scoped Manifold ContDiff

namespace ComparisonTheorems.Walker

attribute [local instance] finrank_real_complexPlane_eq_three_add_one

/-- The lens space `L(p, q)` exists as an oriented manifold with its standard splitting. -/
theorem exists_lensSpace {p : ℕ} {q : ℤ} (hp : 0 < p) (hpq : IsCoprime (p : ℤ) q) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (_ : IsManifold (𝓡 3) ∞ M)
      (o : Manifold.Orientation (𝓡 3) M)
      (π : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M),
      IsLensSpaceProjection (𝓡 3) p q (π ∘ complexCoordinates) ∧
      (Manifold.sphereOrientation 3).Preserves o π ∧
      IsHeegaardSplitting 1 (lensLower (π ∘ complexCoordinates))
        (lensUpper (π ∘ complexCoordinates)) := by
  obtain ⟨cs, hM, hloc⟩ := LensSpace.exists_chartedSpace_isManifold_smooth p hp q hpq
  have h : IsLensSpaceProjection (𝓡 3) p q (LensSpace.mk p q) :=
    ⟨hloc, Quotient.mk_surjective, fun _ _ => Iff.rfl⟩
  have hT : T2Space (LensSpace p q) := ComplexSphere.t2Space_of_cyclic h.isQuotientMap
    (Circle.exp_two_pi_div_pow_self p) hp h.eq_iff_exists_zpow
  obtain ⟨o, ho⟩ := h.exists_orientation
  have e : (LensSpace.mk p q ∘ coordSphere.symm) ∘ complexCoordinates = LensSpace.mk p q :=
    funext fun x => congrArg _ (coordSphere.toEquiv.symm_apply_apply x)
  obtain ⟨h1, h2, h3⟩ := h.isHeegaardSplitting hp
  refine ⟨LensSpace p q, inferInstance, hT, cs, hM, o, _, ?_, ho, ?_⟩
  · rwa [e]
  · rw [e]
    exact ⟨union_comm _ _ ▸ h1, h3, h2⟩

/-- A free group with one generator is commutative. -/
theorem mul_comm_of_basis {G : Type*} [Group G] (x : FreeGroupBasis (Fin 1) G) (a b : G) :
    a * b = b * a :=
  (x.repr.trans FreeGroup.mulEquivIntOfUnique).injective (by rw [map_mul, map_mul, mul_comm])

/-- The representations that come from a solid torus in which the generators of the punctured torus
are powers of the core. -/
theorem range_comp_eq_solidTorus {F Γ G : Type*} [Group F] [Group Γ] [Group G]
    (c : FreeGroupBasis (Fin (2 * 1)) F) {p : F →* Γ} {j : Γ →* G} (x : FreeGroupBasis (Fin 1) G)
    {n : Fin (2 * 1) → ℤ} (h : ∀ k, j (p (c k)) = x 0 ^ n k) :
    range (fun σ : G →* specialUnitaryGroup (Fin 2) ℂ => (σ.comp j).comp p) =
      Torus.solidTorus c n := by
  ext ρ
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨σ (x 0), fun k => by simp [h]⟩
  · rintro ⟨C, hC⟩
    refine ⟨x.lift fun _ => C, c.ext_hom _ _ fun k => ?_⟩
    simp [h, hC]

section Three

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {π : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {W₁ W₂ : Set M}

/-- The standard splitting of the lens space `L(3, 2)` has a marking for which the generators of the
punctured torus are the powers `-2` and `1` of the core of the first solid torus, and the powers `1`
and `-2` of the core of the second one. -/
theorem exists_isMarking_lens_three
    (hπ : IsLensSpaceProjection (𝓡 3) 3 2 (π ∘ complexCoordinates))
    (ho : (Manifold.sphereOrientation 3).Preserves o π)
    (hW₁ : lensLower (π ∘ complexCoordinates) = W₁) (hW₂ : lensUpper (π ∘ complexCoordinates) = W₂)
    {x₀ : M} (hx₀ : x₀ ∈ W₁ ∩ W₂) :
    ∃ (ψ : EuclideanSpace ℝ (Fin 3) → M) (hψ : x₀ ∈ puncturedSurface W₁ W₂ ψ)
      (ℓ : C(Circle, ↥(puncturedSurface W₁ W₂ ψ)))
      (c : FreeGroupBasis (Fin (2 * 1)) (FundamentalGroup ↥(puncturedSurface W₁ W₂ ψ) ⟨x₀, hψ⟩))
      (x₁ : FreeGroupBasis (Fin 1) (FundamentalGroup ↥W₁ ⟨x₀, hx₀.1⟩))
      (x₂ : FreeGroupBasis (Fin 1) (FundamentalGroup ↥W₂ ⟨x₀, hx₀.2⟩)),
      IsMarking o W₁ W₂ x₀ hx₀ ψ hψ ℓ c x₁ x₂ ∧
      SU2Rep.IsStandardGenerators
        (fun i => FundamentalGroup.map
          (⟨inclusion fun _ hy => hy.1, continuous_inclusion fun _ hy => hy.1⟩ :
            C(↥(puncturedSurface W₁ W₂ ψ), ↥(W₁ ∩ W₂))) ⟨x₀, hψ⟩ (evenTerms c i))
        (fun i => FundamentalGroup.map
          (⟨inclusion fun _ hy => hy.1, continuous_inclusion fun _ hy => hy.1⟩ :
            C(↥(puncturedSurface W₁ W₂ ψ), ↥(W₁ ∩ W₂))) ⟨x₀, hψ⟩ (oddTerms c i)) ∧
      range (fun σ : FundamentalGroup ↥W₁ ⟨x₀, hx₀.1⟩ →* specialUnitaryGroup (Fin 2) ℂ =>
        (σ.comp (FundamentalGroup.map ⟨inclusion inter_subset_left,
          continuous_inclusion inter_subset_left⟩ ⟨x₀, hx₀⟩)).comp (FundamentalGroup.map
            ⟨inclusion sdiff_subset, continuous_inclusion sdiff_subset⟩ ⟨x₀, hψ⟩)) =
        Torus.solidTorus c ![-2, 1] ∧
      range (fun σ : FundamentalGroup ↥W₂ ⟨x₀, hx₀.2⟩ →* specialUnitaryGroup (Fin 2) ℂ =>
        (σ.comp (FundamentalGroup.map ⟨inclusion inter_subset_right,
          continuous_inclusion inter_subset_right⟩ ⟨x₀, hx₀⟩)).comp (FundamentalGroup.map
            ⟨inclusion sdiff_subset, continuous_inclusion sdiff_subset⟩ ⟨x₀, hψ⟩)) =
        Torus.solidTorus c ![1, -2] := by
  obtain ⟨ψ, hψ, ℓ, c, x₁, x₂, hm, h₁, h₂⟩ := exists_isMarking_lens (i := ![-2, 1]) (j := ![1, -2])
    three_pos hπ ho (by simp) (by decide) hW₁ hW₂ hx₀
  exact ⟨ψ, hψ, ℓ, c, x₁, x₂, hm, isStandardGenerators_lens three_pos hπ hW₁ hW₂ hm.1 hx₀ hψ c,
    range_comp_eq_solidTorus c x₁ fun k =>
      (FundamentalGroup.map_comp_apply _ _ _ _).symm.trans (h₁ k),
    range_comp_eq_solidTorus c x₂ fun k =>
      (FundamentalGroup.map_comp_apply _ _ _ _).symm.trans (h₂ k)⟩

end Three

end ComparisonTheorems.Walker
