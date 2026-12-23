import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingStack.Sections.Proofs.ExtensionEquivalence
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingStack.Sections.Proofs.ValueDerived

/-!
# The derived category of comodules and the sections over the trivial torsors

The derived category of representations of an affine group of finite type in characteristic zero
exists and is equivalent to the sections over the trivial torsors, so the derived category of
comodules is equivalent to the homotopy category of the sections, complexes going to their
sections.

## Main results

* `DerivedGeometry.PerfectStacks.exists_derived_sections_equivalence`: the equivalence.
-/

universe w u

open CategoryTheory Simplicial Opposite SSet InfinityCat InfinityFoundations
  DerivedGeometry.ComoduleTuple SatakeTheory.RankOne.DerivedGeometry.ComoduleTuple
  DerivedGeometry.TrivialTorsors

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.PerfectStacks

open _root_.DerivedGeometry

/-- **The derived category of comodules is the homotopy category of the sections** over the
trivial torsors. -/
theorem exists_derived_sections_equivalence (k : Type u) [Field k] [CharZero k] (H : Type u)
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [HasDerivedCategory.{w} (Comod.{u, u, u} k H)] [HasDerivedCategory.{w} (ModuleCat.{u} k)] :
    ∃ Φ : DerivedCategory (Comod.{u, u, u} k H) ⥤
        hoFunctor.obj (underlying (sectionsProj k H) : SSet.{u + 1}),
      Φ.IsEquivalence ∧
        Nonempty (toCochainFunctor k H ⋙ DerivedCategory.Q ⋙ Φ ≅ toSectionsHo k H) := by
  obtain ⟨L, p, l, -, hp, hl, hd, -⟩ := exists_isDerivedRepresentationCategory k H
  obtain ⟨U, hcons, hU⟩ := Comod.exists_valueDerived k H
  obtain ⟨Ĝ, -, -, hG, hGe, hlG, -⟩ := exists_equivalence_toSections hp hl hd hcons hU
  have := hp.isCoCartesianFibration.1
  have := (isSymmetricMonoidal_sectionsProj k H).isCoCartesianFibration.1
  have : Quasicategory (underlying p : SSet.{u + 1}) := quasicategory_fibre _ _
  have : Quasicategory (underlying (sectionsProj k H) : SSet.{u + 1}) := quasicategory_fibre _ _
  let Ĝ₁ : (underlying p : SSet.{u + 1}) ⟶ (underlying (sectionsProj k H) : SSet.{u + 1}) :=
    InfinityCat.fibreMap Ĝ hG.1 (NFin.pt 1)
  obtain ⟨l₁, h₁, -⟩ := id hd
  have hg : AreNaturallyEquivalent (((underlyingIso k H).hom ≫ l₁) ≫ Ĝ₁)
      (toSectionsUnderlying k H) := by
    have h := (hlG.fibreMap (p := proj k H) (hF := by rw [Category.assoc, hG.1, hl.1])
      (hG := toSections_proj k H) (NFin.pt 1)).comp_left (underlyingIso k H).hom
    convert h using 1
    · rw [← cancel_mono (underlying (sectionsProj k H)).ι]
      simp only [Ĝ₁, InfinityCat.fibreMap, Category.assoc, Subcomplex.lift_ι, reassoc_of% h₁]
    · rfl
  obtain ⟨e, hΦ⟩ := exists_derivedCategory_iso_toSectionsHo hd l₁ h₁ Ĝ₁ hg
  exact ⟨e.inverse ⋙ SSet.Truncated.mapHomotopyCategory ((truncation 2).map Ĝ₁),
    @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ e.isEquivalence_inverse
      (isEquivalence_hoFunctor_map ((hGe.isEquivalenceOver hp.isCoCartesianFibration
        (isSymmetricMonoidal_sectionsProj k H).isCoCartesianFibration
        hG.1).isEquivalence_fibreMap _)), hΦ⟩

end SatakeTheory.RankOne.DerivedGeometry.PerfectStacks

end
