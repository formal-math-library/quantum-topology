import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.FieldPoints.TorsorFamilies

/-!
# Restriction of a classified family of torsors

A map classifying a family of torsors over the tensor products of two diagrams, restricted along a
functor into the first diagram, classifies the restricted family.

## Main results

* `LanglandsSpectral.isClassifyingFamily_comp`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat SatakeTheory.RankOne.InfinityCat InfinityCat.mappingFibration SSet.ArrowRetraction
  DerivedGeometry SatakeTheory.RankOne.DerivedGeometry

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {C C' J : Type (u + 1)} [Category.{u} C] [Category.{u} C'] [Category.{u} J]
  {r : C ⥤ CommAlgCat.{u} k} {q : J ⥤ CommAlgCat.{u} k}
  {Φ : C × J ⥤ LocallyTrivialTorsor k H}
  {BG : Prestack k} {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
  {N : Over (animatedAlgebras k : SSet.{u + 1})}
  {ρ : arrowTriples N.hom (𝟙 _) ⟶ N.left}
  {hρ : ρ ≫ N.hom = arrowTriples.hom N.hom (𝟙 _)}
  {u' : Over.mk (nerveMap q ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ N}
  {f : Over.mk (nerveMap r ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ mappingFibration N BG.obj}

/-- The map of the first diagram, restricted along a functor. -/
abbrev restrictionMap (r : C ⥤ CommAlgCat.{u} k) (F : C' ⥤ C) :
    Over.mk (nerveMap (F ⋙ r) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
      Over.mk (nerveMap r ≫ animatedAlgebras.ofAlgebraFunctor k) :=
  Over.homMk (nerveMap F) rfl

/-- **Restrictions of classified families are classified.** -/
theorem isClassifyingFamily_comp (hf : IsClassifyingFamily r q ψ ρ hρ u' Φ f) (F : C' ⥤ C) :
    IsClassifyingFamily (F ⋙ r) q ψ ρ hρ u' (F.prod (𝟭 J) ⋙ Φ) (restrictionMap r F ≫ f) := by
  obtain ⟨K, hK₀, hK₁, hK⟩ := hf
  have hp : valuePairs (nerveMap (F ⋙ r)) q = (nerveMap F ▷ nerve J) ≫ valuePairs (nerveMap r) q :=
    (congrArg (· ≫ (nerveProdIso _ _).inv) ((congrArg (fun z => z ⊗ₘ nerveMap q)
      (show nerveMap (F ⋙ r) = nerveMap F ≫ nerveMap r from rfl)).trans
        (whiskerRight_comp_tensorHom _ _ _).symm)).trans (Category.assoc _ _ _)
  have ha : ∀ {A : CommAlgCat.{u} k × CommAlgCat.{u} k ⥤ CommAlgCat.{u} k}
      (η : A ⟶ MonoidalCategory.tensor (CommAlgCat.{u} k)),
      tensorArrows (nerveMap (F ⋙ r)) q η =
        (nerveMap F ▷ nerve J) ≫ tensorArrows (nerveMap r) q η :=
    fun η => (congrArg (· ≫ _) hp).trans (Category.assoc _ _ _)
  refine ⟨((nerveMap F ▷ nerve J) ▷ Δ[1]) ≫ K, ?_, ?_, ?_⟩
  · rw [SSet.ι₀_comp_assoc, hK₀]
    exact ((sectionsAdjunct_congr ρ hρ u' _ _ _ _ _ (ha _) (ha _) _).trans
      (sectionsAdjunct_comp ρ hρ u' _ _ _ _ _ (restrictionMap r F) f)).symm
  · rw [SSet.ι₁_comp_assoc, hK₁, torsorPoints, torsorPoints,
      show nerveMap (F.prod (𝟭 J) ⋙ Φ) = nerveMap (F.prod (𝟭 J)) ≫ nerveMap Φ from rfl]
    refine Eq.trans (Category.assoc _ _ _).symm (Eq.trans ?_
      ((congrArg ((nerveProdIso C' J).inv ≫ ·) (Category.assoc _ _ _)).trans
        (Category.assoc _ _ _).symm).symm)
    refine congrArg (· ≫ nerveMap Φ ≫ ψ.left) ?_
    rw [← tensorHom_nerveMap_inv, ← tensorHom_id]
    rfl
  · rw [Category.assoc, hK, whiskerRight_fst_assoc]
    exact congrArg (fst _ _ ≫ ·) (((Category.assoc _ _ _).symm).trans (congrArg (· ≫ _) hp.symm))

end SatakeTheory.RankOne.LanglandsSpectral
