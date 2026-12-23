import Canon.Lemmas.MainEquivalence.Push.ZeroSection
import Canon.Lemmas.MainEquivalence.Torsors.SplitReductions

/-!
# Bundles of a given type from a subgroup

Let `B ⟶ B' ⟶ T` be homomorphisms of groups, and let the first one have a section, for instance
from a Borel subgroup to that of a Levi subgroup. A bundle for `B'` of a given type induces one for
`B` of this type. It lies over the bundle for `B'`, with the same value of a function that does not
change along the section.

## Main results

* `MainEquivalence.exists_hom_retract`: inducing along a section and back.
* `MainEquivalence.BundlesOfType.exists_apply_section`: values at the induced bundle.
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open AlgebraicGeometry ClassicalLanglands LanglandsTheory.BunPicard MonoidalCategory

namespace MainEquivalence

variable {k : Type u} [CommRing k] {X B B' T : Over (Spec (CommRingCat.of k))} [GrpObj B]
  [GrpObj B'] [GrpObj T] {ρ : B ⟶ B'} {s : B' ⟶ B} {τ : B' ⟶ T} {π : B ⟶ T} [IsMonHom ρ]
  [IsMonHom s] [IsMonHom τ] [IsMonHom π] [IsAffineHom B.hom] [Flat B.hom]
  [LocallyOfFinitePresentation B.hom] [IsAffineHom B'.hom] [Flat B'.hom]
  [LocallyOfFinitePresentation B'.hom] [IsAffineHom T.hom] [Flat T.hom]
  [LocallyOfFinitePresentation T.hom]

/-- Inducing along a homomorphism and back along a retraction is the identity. -/
theorem exists_hom_retract (hs : s ≫ ρ = 𝟙 B') (W : BunPoint X B') :
    ∃ η : W ⟶ (inducedFunctor X ρ).obj ((inducedFunctor X s).obj W), η.map = 𝟙 W.algebra ∧
      toInducedAlong s W.torsor ≫ toInducedAlong ρ (inducedAlong s W.torsor) ≫ η.torsor.hom =
        𝟙 _ := by
  obtain ⟨θ, hθ⟩ := SatakeTheory.Tori.exists_mapOver_of_equivariant (𝟙 B') (E := W.torsor)
    (T := W.torsor) (f := X ◁ (algSpec (.of k)).map (𝟙 W.algebra).op) (by simp)
    (𝟙 W.torsor.tot) (Category.id_comp _) (by simp)
  let ν : W ⟶ (inducedFunctor X (𝟙 B')).obj W := ⟨𝟙 W.algebra, θ⟩
  obtain ⟨m, hm, -, hm'⟩ := BundlesOfType.exists_section hs (StructuredArrow.mk ν)
  exact ⟨m, hm, hm'.trans hθ⟩

omit [IsAffineHom B'.hom] [Flat B'.hom] [LocallyOfFinitePresentation B'.hom] in
/-- Maps to an induced bundle are determined by the points of the bundle. -/
theorem hom_ext_inducedFunctor {V : BunPoint X T} {W : BunPoint X B'}
    {m m' : V ⟶ (inducedFunctor X τ).obj W} (h : m.map = m'.map)
    (h' : toInducedAlong τ W.torsor ≫ m.torsor.hom = toInducedAlong τ W.torsor ≫ m'.torsor.hom) :
    m = m' := by
  obtain ⟨f, t⟩ := m
  obtain ⟨f', t'⟩ := m'
  obtain rfl : f = f' := h
  exact congrArg (BunPoint.Hom.mk f) (SatakeTheory.Tori.mapOver_ext_of_induced τ h')

variable (h : ρ ≫ τ = π) (h' : s ≫ π = τ)

omit [IsAffineHom B.hom] [Flat B.hom] [LocallyOfFinitePresentation B.hom] in
/-- The map of algebras of a bundle over a bundle of a given type. -/
theorem BundlesOfType.map_hom_tower {V : BunPoint X T} (e : BundlesOfType X τ V)
    (E : BundlesOfType X ρ e.right) :
    ((e.tower h).obj E).hom.map = e.hom.map ≫ E.hom.map :=
  (congrArg (fun f => e.hom.map ≫ E.hom.map ≫ f) (map_inducedSteps h E.right)).trans
    (congrArg (e.hom.map ≫ ·) (Category.comp_id _))

/-- **The bundle for `B` induced from one for `B'` of a given type** has the same value. -/
theorem BundlesOfType.exists_apply_section (hs : s ≫ ρ = 𝟙 B') {V : BunPoint X T}
    (e : BundlesOfType X τ V) :
    ∃ η : e.right ⟶ (inducedFunctor X ρ).obj ((inducedFunctor X s).obj e.right),
      η.map = 𝟙 e.right.algebra ∧ ∀ {ψ : ∀ E : BundlesOfType X π V, E.right.algebra}
        {ψ' : ∀ E : BundlesOfType X τ V, E.right.algebra},
        (∀ {E E' : BundlesOfType X τ V} (m : E ⟶ E'), m.right.map (ψ' E) = ψ' E') →
        (∀ (E : BundlesOfType X π V) (E' : BundlesOfType X s E.right),
          ψ' ((E.tower h').obj E') = E'.hom.map (ψ E)) →
        ψ ((e.tower h).obj (StructuredArrow.mk η)) = ψ' e := by
  obtain ⟨η, hη, hη'⟩ := exists_hom_retract hs e.right
  refine ⟨η, hη, fun {ψ ψ'} hψ' H => ?_⟩
  let E : BundlesOfType X π V := (e.tower h).obj (StructuredArrow.mk η)
  let I : BundlesOfType X s E.right := StructuredArrow.mk (𝟙 _)
  have key : ((E.tower h').obj I).hom = e.hom := by
    have h₁ : I.toType = toInducedAlong s e.right.torsor := Category.comp_id _
    refine hom_ext_inducedFunctor ?_ ?_
    · refine (E.map_hom_tower h' I).trans ((Category.comp_id _).trans
        ((e.map_hom_tower h (StructuredArrow.mk η)).trans ?_))
      exact (congrArg (e.hom.map ≫ ·) hη).trans (Category.comp_id _)
    · refine (toType_tower h' E I).trans ?_
      rw [h₁, e.toType_tower h]
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ e.toType) hη').trans (Category.id_comp _))
  have h₁ := H E I
  let m : (E.tower h').obj I ⟶ e := StructuredArrow.homMk (𝟙 e.right)
    ((congrArg (_ ≫ ·) ((inducedFunctor X τ).map_id _)).trans ((Category.comp_id _).trans key))
  have h₂ := hψ' m
  exact h₁.symm.trans h₂

end MainEquivalence

end
