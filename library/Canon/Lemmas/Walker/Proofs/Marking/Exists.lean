/-
Heegaard splittings of rational homology spheres have markings.
-/
import Canon.Bridge.Proofs.Casson.Heegaard.MarkingChoice
import Canon.Bridge.Proofs.Casson.Heegaard.MarkingGenerators
import Canon.Bridge.Proofs.Casson.Heegaard.MarkingPuncture
import Canon.Lemmas.Casson.MarkingOfChart
import Canon.Lemmas.Walker.Proofs.Marking.HomologyOrder

/-!
# Markings of splittings of rational homology spheres

Every Heegaard splitting of an oriented rational homology sphere has a marking at each point of the
Heegaard surface.  The determinant of the homology matrix of a marking is the order of the first
homology group.

## Main results

* `ComparisonTheorems.Walker.exists_isMarking`
* `ComparisonTheorems.Walker.det_homologyMatrix_of_isMarking`
-/

open Set
open scoped Manifold ContDiff
open Casson.IsCassonOrientation (puncturedSurface IsMarking IsDiscChart homologyMatrix)

namespace ComparisonTheorems.Walker

/-- A homomorphism from a group with finite abelianisation to the integers is trivial. -/
theorem eq_one_of_finite_abelianization {G : Type*} [Group G] [Finite (Abelianization G)]
    (f : G →* Multiplicative ℤ) : f = 1 := by
  refine MonoidHom.ext fun z => ?_
  have h := congrArg (Abelianization.lift f) (pow_card_eq_one' (x := Abelianization.of z))
  rw [map_pow, Abelianization.lift_apply_of, map_one] at h
  exact (pow_eq_one_iff_left Nat.card_pos.ne').1 h

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {g : ℕ} {H₁ H₂ : Set M} {x₀ : M}

/-- Homomorphisms from the groups of the two handlebodies of a splitting of a rational homology
sphere to the integers are trivial when they agree on the surface. -/
theorem eq_one_of_comp_eq (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M)
    (hs : Manifold3.IsHeegaardSplitting g H₁ H₂) (hx₀ : x₀ ∈ H₁ ∩ H₂)
    (f₁ : FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩ →* Multiplicative ℤ)
    (f₂ : FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩ →* Multiplicative ℤ)
    (h : f₁.comp (FundamentalGroup.map
        (⟨Set.inclusion inter_subset_left, continuous_inclusion inter_subset_left⟩ :
          C(↥(H₁ ∩ H₂), ↥H₁)) ⟨x₀, hx₀⟩) =
      f₂.comp (FundamentalGroup.map
        (⟨Set.inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩ :
          C(↥(H₁ ∩ H₂), ↥H₂)) ⟨x₀, hx₀⟩)) : f₁ = 1 ∧ f₂ = 1 := by
  have hs' : Canon.IsHeegaardSplitting g H₁ H₂ := Bridge.isHeegaardSplitting_iff_other.1 hs
  obtain ⟨ψ, h₁, h₂⟩ := hs'.exists_hom ⟨x₀, hx₀⟩ f₁ f₂ (DFunLike.congr_fun h)
  have := hs.connectedSpace
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M
  have := hM.2.2.2.2.2
  have : Finite (Abelianization (FundamentalGroup M x₀)) :=
    Finite.of_equiv _ ((Hurewicz.hurewiczAddEquiv (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
      ULift.moduleEquiv x₀).toEquiv.symm.trans Additive.toMul)
  have hψ : ψ = 1 := eq_one_of_finite_abelianization ψ
  exact ⟨MonoidHom.ext fun z => by rw [← h₁, hψ]; rfl,
    MonoidHom.ext fun z => by rw [← h₂, hψ]; rfl⟩

variable [IsManifold (𝓡 3) ∞ M]

/-- Every Heegaard splitting of an oriented rational homology sphere has a marking at each point of
the Heegaard surface. -/
theorem exists_isMarking (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M)
    (hs : Manifold3.IsHeegaardSplitting g H₁ H₂) (o : Manifold.Orientation (𝓡 3) M)
    (hx₀ : x₀ ∈ H₁ ∩ H₂) :
    ∃ (ψ : EuclideanSpace ℝ (Fin 3) → M) (hψ : x₀ ∈ puncturedSurface H₁ H₂ ψ)
      (ℓ : C(Circle, ↥(puncturedSurface H₁ H₂ ψ)))
      (c : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup ↥(puncturedSurface H₁ H₂ ψ) ⟨x₀, hψ⟩))
      (x₁ : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩))
      (x₂ : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩)),
      IsMarking o H₁ H₂ x₀ hx₀ ψ hψ ℓ c x₁ x₂ := by
  have := hs.connectedSpace
  have hs' : Canon.IsHeegaardSplitting g H₁ H₂ := Bridge.isHeegaardSplitting_iff_other.1 hs
  obtain ⟨m, hv⟩ := Bridge.exists_heegaardMarking_hasBoundaryBasis (o := o) hs'
  rcases g.eq_zero_or_pos with rfl | hg
  · obtain ⟨ψ, hψ, ℓ, c, x₁, x₂, hm, -⟩ := Bridge.exists_isMarking_of_det_pos m hv
      (by rw [Matrix.det_isEmpty]; exact one_pos) x₀ hx₀
    exact ⟨ψ, hψ, ℓ, c, x₁, x₂, hm⟩
  · obtain ⟨ψ, hψ, -, -, -, hd, -⟩ := hv.exists_puncturedSurface hs' x₀ hx₀
    obtain ⟨ℓ, c, x₁, x₂, hm, -⟩ := Casson.exists_isMarking_of_forall_eq_one hs hg hd hx₀ hψ
      (eq_one_of_comp_eq hM hs hx₀)
    exact ⟨ψ, hψ, ℓ, c, x₁, x₂, hm⟩

/-- The determinant of the homology matrix of a marking is the order of the first homology
group. -/
theorem det_homologyMatrix_of_isMarking (hs : Manifold3.IsHeegaardSplitting g H₁ H₂)
    {o : Manifold.Orientation (𝓡 3) M} {hx₀ : x₀ ∈ H₁ ∩ H₂} {ψ : EuclideanSpace ℝ (Fin 3) → M}
    {hψ : x₀ ∈ puncturedSurface H₁ H₂ ψ} {ℓ : C(Circle, ↥(puncturedSurface H₁ H₂ ψ))}
    {c : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup ↥(puncturedSurface H₁ H₂ ψ) ⟨x₀, hψ⟩)}
    {x₁ : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩)}
    {x₂ : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩)}
    (hm : IsMarking o H₁ H₂ x₀ hx₀ ψ hψ ℓ c x₁ x₂) :
    (homologyMatrix c x₁ x₂
      (FundamentalGroup.map
        ⟨Set.inclusion fun _ hy => hy.1.1, continuous_inclusion fun _ hy => hy.1.1⟩ ⟨x₀, hψ⟩)
      (FundamentalGroup.map
        ⟨Set.inclusion fun _ hy => hy.1.2, continuous_inclusion fun _ hy => hy.1.2⟩
        ⟨x₀, hψ⟩)).det = Manifold3.firstHomologyOrder M := by
  set p := FundamentalGroup.map
    (⟨Set.inclusion fun _ hy => hy.1, continuous_inclusion fun _ hy => hy.1⟩ :
      C(↥(puncturedSurface H₁ H₂ ψ), ↥(H₁ ∩ H₂))) ⟨x₀, hψ⟩
  have hp : Function.Surjective p := MonoidHom.range_eq_top.1 (eq_top_iff.2
    ((MonoidHom.range_eq_top.2 (Bridge.isStandardGenerators_of_isMarking hs hm).1).ge.trans
      (FreeGroup.range_lift_le (by
        rintro _ ⟨i | i, rfl⟩
        exacts [⟨_, rfl⟩, ⟨_, rfl⟩]))))
  have h := natAbs_det_homologyMatrix hs hx₀ p hp c (SU2Rep.closure_range_freeGroupBasis c) x₁ x₂
  rw [← h, ← abs_of_pos hm.2.2.2, Int.abs_eq_natAbs]
  have e : ∀ {H : Set M} (hH : H₁ ∩ H₂ ⊆ H), FundamentalGroup.map
      (⟨Set.inclusion fun _ hy => hH hy.1, continuous_inclusion fun _ hy => hH hy.1⟩ :
        C(↥(puncturedSurface H₁ H₂ ψ), ↥H)) ⟨x₀, hψ⟩ = (FundamentalGroup.map
      (⟨Set.inclusion hH, continuous_inclusion hH⟩ : C(↥(H₁ ∩ H₂), ↥H)) ⟨x₀, hx₀⟩).comp p :=
    fun hH => MonoidHom.ext fun z => by
      induction z using Path.Homotopic.Quotient.ind with | mk γ => rfl
  exact congrArg₂ (fun j₁ j₂ => ((homologyMatrix c x₁ x₂ j₁ j₂).det.natAbs : ℤ))
    (e inter_subset_left) (e inter_subset_right)

end ComparisonTheorems.Walker
