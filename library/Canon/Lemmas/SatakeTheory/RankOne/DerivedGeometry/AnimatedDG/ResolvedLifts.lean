import Canon.Lemmas.DerivedGeometry.AnimatedDG.ResolvedPoints
import Canon.Lemmas.DerivedGeometry.EtaleLift.ToAnimatedPiZero

/-!
# Dg algebras with discrete animated algebras

`H₀` of semifree algebras is naturally equivalent to `π₀` of their animated algebras.  So a family
of semifree algebras whose animated algebras have no higher homotopy has, up to natural
equivalence, the discrete animated algebras of its family of `H₀`.  This covers the families made
of resolutions of ordinary algebras.

## Main results

* `DerivedGeometry.areNaturallyEquivalent_dgAlgebraPiZero`: `H₀` is `π₀` of the animated algebra.
* `DerivedGeometry.areNaturallyEquivalent_toAnimated_of_isTruncated`: discrete families are the
  discrete animated algebras of their `H₀`.
* `DerivedGeometry.areNaturallyEquivalent_toAnimated_of_resolved`: the case of resolutions.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable (k : Type u) [CommRing k] [Algebra ℚ k]

/-- `H₀` of semifree algebras is `π₀` of their animated algebras, naturally. -/
theorem areNaturallyEquivalent_dgAlgebraPiZero :
    AreNaturallyEquivalent (dgAlgebraPiZero k) (toAnimated k ≫ animatedAlgebras.piZero k) := by
  obtain ⟨H, h₀, h₁, hH⟩ := exists_cylinder_of_natural.{u + 1, u} (dgAlgebraPiZero k)
    (toAnimated k ≫ animatedAlgebras.piZero k) (fun x => (toAnimatedPiZeroIso x).hom)
    fun e => naturalOnEdges_toAnimatedPiZeroIso e
  refine ⟨H, h₀, h₁, fun x => ?_⟩
  have hi : InfinityCat.IsInvertibleEdge (InfinityCat.componentEdge H h₀ h₁ x) :=
    (isInvertibleEdge_iff_isIso_homEquiv _).2
      ((hH x).symm ▸ (inferInstance : IsIso (toAnimatedPiZeroIso x).hom))
  exact isInvertibleEdge_of_edge_eq (f := InfinityCat.componentEdge H h₀ h₁ x)
    (component_eq_app_σ H x).symm hi

/-- A dg algebra that is the resolution of an ordinary algebra has a `0`-truncated animated
algebra. -/
theorem isTruncated_toAnimated_of_eq_resolvedObj {σ : (DGAlgebra k) _⦋0⦌} {R : CommAlgCat.{u} k}
    (h : simplexAlgebra σ (0 : Fin 1) = resolvedObj k R) :
    animatedAlgebras.IsTruncated 0 ((toAnimated k).app _ σ) := by
  refine isTruncated_toAnimated_of_boundaries k σ fun n hn => ?_
  rw [h]
  exact mem_homogeneousBoundaries_resolvedAlgebras k R hn

variable {k} {K : SSet.{u + 1}} {G : K ⟶ DGAlgebra k} {g : K ⟶ nerve (CommAlgCat.{u} k)}

/-- **A family of semifree algebras with discrete animated algebras gives the discrete animated
algebras of its `H₀`**, naturally. -/
theorem areNaturallyEquivalent_toAnimated_of_isTruncated
    (hG : ∀ v, animatedAlgebras.IsTruncated 0 ((toAnimated k).app _ (G.app _ v)))
    (hg : AreNaturallyEquivalent (G ≫ dgAlgebraPiZero k) g) :
    AreNaturallyEquivalent (G ≫ toAnimated k) (g ≫ animatedAlgebras.ofAlgebraFunctor k) := by
  have hq : Quasicategory (presheafQCat k).obj := (presheafQCat k).property
  have := animatedAlgebras.quasicategory k
  let D := InfinityCat.fullSubcomplex (presheafQCat k).obj (discreteVertices k)
  obtain ⟨J, hJ, -, -, G', -, hGJ⟩ := exists_isEquivalence_toDiscrete k
  let r : K ⟶ (D : SSet.{u + 1}) :=
    Subcomplex.lift (G ≫ toAnimated k ≫ animatedAlgebras.ι k)
      (range_le_fullSubcomplex _ fun v =>
        ⟨(InfinityCat.vertex_mem_fullSubcomplex_iff _).1
            ((toAnimated k).app _ (G.app _ v)).2,
          (animatedAlgebras.isTruncated_zero_iff _).1 (hG v)⟩)
  let i : (D : SSet.{u + 1}) ⟶ animatedAlgebras k :=
    Subcomplex.homOfLE fun m x hx v => (hx v).1
  have hi : J ≫ i = animatedAlgebras.ofAlgebraFunctor k :=
    (cancel_mono (InfinityCat.fullSubcomplex (presheafQCat k).obj (animatedVertices k)).ι).1
      ((Category.assoc _ _ _).trans hJ)
  have hr : r ≫ i = G ≫ toAnimated k :=
    (cancel_mono (InfinityCat.fullSubcomplex (presheafQCat k).obj (animatedVertices k)).ι).1
      ((Category.assoc _ _ _).trans
        ((Subcomplex.lift_ι _ _).trans (Category.assoc _ _ _).symm))
  -- the family is the discrete algebras of some algebras, which are then its components
  have h₁ : AreNaturallyEquivalent (G ≫ toAnimated k)
      ((r ≫ G') ≫ animatedAlgebras.ofAlgebraFunctor k) := by
    rw [← hr, ← hi]
    have h := ((hGJ.comp_left r).comp_right i).symm
    simpa using h
  have h₂ : AreNaturallyEquivalent (r ≫ G') g := by
    refine AreNaturallyEquivalent.trans ?_
      (((h₁.comp_right (animatedAlgebras.piZero k)).symm.trans ?_).trans hg)
    · simpa using ((areNaturallyEquivalent_ofAlgebraFunctor_piZero k).comp_left (r ≫ G')).symm
    · simpa using ((areNaturallyEquivalent_dgAlgebraPiZero k).comp_left G).symm
  exact h₁.trans (h₂.comp_right (animatedAlgebras.ofAlgebraFunctor k))

/-- A family of resolutions of ordinary algebras gives the discrete animated algebras of its
`H₀`, naturally. -/
theorem areNaturallyEquivalent_toAnimated_of_resolved
    (hG : ∀ v, ∃ R, simplexAlgebra (G.app (op ⦋0⦌) v) (0 : Fin 1) = resolvedObj k R)
    (hg : AreNaturallyEquivalent (G ≫ dgAlgebraPiZero k) g) :
    AreNaturallyEquivalent (G ≫ toAnimated k) (g ≫ animatedAlgebras.ofAlgebraFunctor k) :=
  areNaturallyEquivalent_toAnimated_of_isTruncated
    (fun v => (hG v).elim fun _ hR => isTruncated_toAnimated_of_eq_resolvedObj k hR) hg

end SatakeTheory.RankOne.DerivedGeometry

end
