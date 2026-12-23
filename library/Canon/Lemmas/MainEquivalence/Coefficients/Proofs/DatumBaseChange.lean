import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.BaseChange
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.OfType
import Canon.Lemmas.MainEquivalence.Coefficients.TypeBaseChange
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.SmoothCoproducts

/-!
# Base change of coefficients

The coefficients of half-twisted crystals for a family of bundles of a given type commute with
changes of the base.

## Main results

* `MainEquivalence.CoefficientDatum.Hom.exists_coefficient_iso_of_isPushout`
* `MainEquivalence.CoefficientDatum.Hom.exists_coefficient_iso`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement
open SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence

namespace MainEquivalence.CoefficientDatum

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X P M G : Over (Spec (.of k))} [GrpObj P] [GrpObj M] [GrpObj G] {π : P ⟶ M} [IsMonHom π]
  [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom] {j : P ⟶ G} [IsMonHom j]
  [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
  {L : StackLine (bunStack X G)} {D D' : CoefficientDatum π j L} [Algebra.Smooth k D.type.algebra]
  [Algebra.Smooth k D'.type.algebra]

/-- **Base change of coefficients**: on the base change of a bundle. -/
theorem Hom.exists_coefficient_iso_of_isPushout (m : D.Hom D') {b : BundlesOfType X π D.type}
    [Algebra.Smooth k ((squareRootGerbe L).p.obj (D.point.obj b))]
    (hs : b.hom.map.hom.toRingHom.Smooth) {b' : BundlesOfType X π D'.type}
    {β : b ⟶ (StructuredArrow.map m.type).obj b'}
    (hP : IsPushout b.hom.map m.type.map β.right.map b'.hom.map) :
    ∃ _ : Algebra.Smooth k ((squareRootGerbe L).p.obj (D'.point.obj b')),
      Nonempty (D'.coefficient b' ≅ D.coefficient b ⋙ Joint.derivedPullback m.type.map.hom) := by
  have hs' : b'.hom.map.hom.toRingHom.Smooth := smooth_of_isPushout hP.flip hs
  let μ : D.point.obj b ⟶ D'.point.obj b' := D.point.map β ≫ m.point.hom.app b'
  have hβ' : D.toPoint b ≫ (squareRootGerbe L).p.map (D.point.map β) =
      β.right.map ≫ D.toPoint ((StructuredArrow.map m.type).obj b') :=
    (congrArg BunPoint.Hom.map (D.iso.inv.naturality β)).symm
  have hμ : D.toPoint b ≫ (squareRootGerbe L).p.map μ = β.right.map ≫ D'.toPoint b' := by
    rw [Functor.map_comp, reassoc_of% hβ', ← m.toPoint_map]
  let ε : b.right.algebra ≅ (squareRootGerbe L).p.obj (D.point.obj b) :=
    (bunStack X G).p.mapIso (D.iso.symm.app b)
  let ε' : b'.right.algebra ≅ (squareRootGerbe L).p.obj (D'.point.obj b') :=
    (bunStack X G).p.mapIso (D'.iso.symm.app b')
  have hf : (b.hom.map ≫ D.toPoint b).hom.toRingHom.Smooth :=
    hs.comp (RingHom.Smooth.of_bijective (CommAlgCat.algEquivOfIso ε).bijective)
  have hf' : (b'.hom.map ≫ D'.toPoint b').hom.toRingHom.Smooth :=
    hs'.comp (RingHom.Smooth.of_bijective (CommAlgCat.algEquivOfIso ε').bijective)
  have : Algebra.Smooth k ((squareRootGerbe L).p.obj (D'.point.obj b')) := by
    refine RingHom.smooth_algebraMap.1 ?_
    rw [← AlgHom.comp_algebraMap (b'.hom.map ≫ D'.toPoint b').hom]
    exact (RingHom.smooth_algebraMap.2 ‹Algebra.Smooth k D'.type.algebra›).comp hf'
  have hP' : IsPushout (b.hom.map ≫ D.toPoint b) m.type.map ((squareRootGerbe L).p.map μ)
      (b'.hom.map ≫ D'.toPoint b') :=
    hP.of_iso (Iso.refl _) ε (Iso.refl _) ε' (Category.id_comp _).symm
      ((Category.comp_id _).trans (Category.id_comp _).symm) hμ.symm (Category.id_comp _).symm
  have hψ : (squareRootGerbe L).p.map μ (D.toPoint b (D.function b)) =
      D'.toPoint b' (D'.function b') := by
    rw [← m.function_map, ← D.map_function β]
    exact congr($(hμ).hom (D.function b))
  obtain ⟨i⟩ := Joint.nonempty_coefficient_comp_derivedPullback μ hf hP'
    (D.toPoint b (D.function b))
  rw [hψ] at i
  exact ⟨this, ⟨Functor.isoWhiskerLeft (ofHalfTwisted L) i.symm⟩⟩

/-- **Base change of coefficients**: on the base change of a free atlas. -/
theorem Hom.exists_coefficient_iso (m : D.Hom D') {b : BundlesOfType X π D.type}
    [Algebra.Smooth k ((squareRootGerbe L).p.obj (D.point.obj b))]
    (hb : IsFreeAtlas (BundlesOfType.toAlgebra X π D.type) b)
    (hs : b.hom.map.hom.toRingHom.Smooth) :
    ∃ (b' : BundlesOfType X π D'.type)
      (_ : Algebra.Smooth k ((squareRootGerbe L).p.obj (D'.point.obj b'))),
      IsFreeAtlas (BundlesOfType.toAlgebra X π D'.type) b' ∧ b'.hom.map.hom.toRingHom.Smooth ∧
        Nonempty (D'.coefficient b' ≅ D.coefficient b ⋙ Joint.derivedPullback m.type.map.hom) := by
  obtain ⟨b', β, hP, hβ⟩ := BundlesOfType.exists_baseChange m.type b
  obtain ⟨h, i⟩ := m.exists_coefficient_iso_of_isPushout hs hP
  exact ⟨b', h, hb.of_baseChange m.type hβ, smooth_of_isPushout hP.flip hs, i⟩

end MainEquivalence.CoefficientDatum

end
