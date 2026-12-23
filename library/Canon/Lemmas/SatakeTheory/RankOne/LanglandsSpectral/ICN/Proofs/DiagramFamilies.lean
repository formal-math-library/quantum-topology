import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.Atlas.ChartMap.FamilySections
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.FieldPoints.Proofs.FieldPointsEquivalence

/-!
# Families of torsors classified by maps out of diagrams of classical points

Over a family of algebras a map into the maps out of a diagram of classical points classifies a
family of torsors over the tensor products when its sections there are the torsors, up to homotopy
over the base.  Classifying maps exist, are unique up to homotopy over the base and are compatible
with changes of the family and of the diagram, in particular with the restriction of local systems.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry DerivedGeometry SatakeTheory.RankOne.DerivedGeometry InfinityCat
  SatakeTheory.RankOne.InfinityCat InfinityCat.mappingFibration
  SatakeTheory.RankOne.InfinityCat.mappingFibration
open InfinityCat.LeftLocalization SSet.ArrowRetraction LanglandsStatement

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

section

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] {C J : Type (u + 1)}
  [Category.{u} C] [Category.{u} J] {r : C ⥤ CommAlgCat.{u} k} {q : J ⥤ CommAlgCat.{u} k}
  {BG : Prestack k} {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
  {N : Over (animatedAlgebras k : SSet.{u + 1})} {ρ : arrowTriples N.hom (𝟙 _) ⟶ N.left}
  {hρ : ρ ≫ N.hom = arrowTriples.hom N.hom (𝟙 _)}
  {u' : Over.mk (nerveMap q ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ N}
  {Φ : C × J ⥤ LocallyTrivialTorsor k H}
  {f : Over.mk (nerveMap r ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ mappingFibration N BG.obj}

omit [CharZero k] in
/-- **A map classifies a family exactly when its sections are in the component of the torsors.** -/
theorem isClassifyingFamily_iff_π₀
    (hΦ : Φ ⋙ LocallyTrivialTorsor.forget k H =
      r.prod q ⋙ MonoidalCategory.tensor (CommAlgCat.{u} k)) :
    IsClassifyingFamily r q ψ ρ hρ u' Φ f ↔
      SSet.π₀.mk ((toSections (T := Over.mk (nerveMap r ≫ animatedAlgebras.ofAlgebraFunctor k))
          BG.obj ρ hρ u' (tensorArrows (nerveMap r) q (DerivedGeometry.tensorLeft k))
          (tensorArrows (nerveMap r) q (DerivedGeometry.tensorRight k))
          (tensorArrows_left_source _ q)
          (tensorArrows_right_source _ q) (tensorArrows_common_target _ q)).app (op ⦋0⦌)
          (vertexOfMap f.left (Over.w f))) =
        SSet.π₀.mk (vertexOfMap (torsorPoints ψ Φ)
          ((torsorPoints_hom r q hΦ ψ).trans (tensorArrows_target _ q
            (DerivedGeometry.tensorLeft k)).symm)) := by
  rw [toSections_vertexOfMap]
  constructor
  · rintro ⟨K, hK₀, hK₁, hK⟩
    exact SSet.π₀.sound (mapOverEdge _ _ K
      (hK.trans (congrArg (fst _ _ ≫ ·) (tensorArrows_target _ q
        (DerivedGeometry.tensorLeft k)).symm)) hK₀ hK₁)
  · intro h
    have := SSet.leftFibrations.kanComplex_mapOver BG.property
      (tensorArrows (nerveMap r) q (DerivedGeometry.tensorLeft k) ≫
        arrowTarget (animatedAlgebras k))
    obtain ⟨K, hK, hK₀, hK₁⟩ := exists_homotopy_of_mapOverEdge (SSet.exists_edge_of_π₀_eq h).some
    refine ⟨K, hK₀.trans ?_, hK₁.trans ?_,
      hK.trans (congrArg (fst _ _ ≫ ·) (tensorArrows_target _ q (DerivedGeometry.tensorLeft k)))⟩
        <;>
      simp [mapOverVertex]

/-- **Maps classifying homotopic families of torsors are homotopic over the base.** -/
theorem exists_homotopy_of_isClassifyingFamily (hflat : ∀ j, Module.Flat k (q.obj j))
    (hN : SSet.leftFibrations N.hom)
    (hρc : constTriple N.hom (𝟙 _) ≫ ρ = pullback.fst N.hom (𝟙 _))
    (hu : ∀ s, SSet.IsLocalAlong u' (mappingFibration (Over.mk (sliceEnd s)) BG.obj))
    (hΦ : Φ ⋙ LocallyTrivialTorsor.forget k H =
      r.prod q ⋙ MonoidalCategory.tensor (CommAlgCat.{u} k))
    {Φ' : C × J ⥤ LocallyTrivialTorsor k H}
    (hΦ' : Φ' ⋙ LocallyTrivialTorsor.forget k H =
      r.prod q ⋙ MonoidalCategory.tensor (CommAlgCat.{u} k))
    (hpt : SSet.π₀.mk (vertexOfMap (torsorPoints ψ Φ)
        ((torsorPoints_hom r q hΦ ψ).trans (tensorArrows_target _ q
          (DerivedGeometry.tensorLeft k)).symm)) =
      SSet.π₀.mk (vertexOfMap (torsorPoints ψ Φ')
        ((torsorPoints_hom r q hΦ' ψ).trans (tensorArrows_target _ q
          (DerivedGeometry.tensorLeft k)).symm)))
    {f' : Over.mk (nerveMap r ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
      mappingFibration N BG.obj}
    (hf : IsClassifyingFamily r q ψ ρ hρ u' Φ f)
    (hf' : IsClassifyingFamily r q ψ ρ hρ u' Φ' f') :
    ∃ K : nerve C ⊗ Δ[1] ⟶ (mappingFibration N BG.obj).left,
      SSet.ι₀ ≫ K = f.left ∧ SSet.ι₁ ≫ K = f'.left ∧
        K ≫ (mappingFibration N BG.obj).hom =
          fst _ _ ≫ nerveMap r ≫ animatedAlgebras.ofAlgebraFunctor k := by
  have := animatedAlgebras.quasicategory k
  rw [isClassifyingFamily_iff_π₀ hΦ] at hf
  rw [isClassifyingFamily_iff_π₀ hΦ'] at hf'
  have hw := isWeakEquivalence_toSections_tensor_family (nerveMap r) q ρ hρ u'
    (isEquivalence_toAnimated k) hflat hN BG.property hρc hu
  have hM : SSet.leftFibrations (mappingFibration N BG.obj).hom :=
    mappingFibration.leftFibrations_hom BG.property
  have := hM.kanComplex_mapOver
    (Over.mk (nerveMap r ≫ animatedAlgebras.ofAlgebraFunctor k)).hom
  have h : SSet.π₀.mk (vertexOfMap f.left (Over.w f)) =
      SSet.π₀.mk (vertexOfMap f'.left (Over.w f')) := hw.bijective_mapπ₀.1 (by
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    exact (hf.trans hpt).trans hf'.symm)
  obtain ⟨K, hK, hK₀, hK₁⟩ := exists_homotopy_of_mapOverEdge (SSet.exists_edge_of_π₀_eq h).some
  refine ⟨K, hK₀.trans ?_, hK₁.trans ?_, hK⟩ <;> simp [mapOverVertex]

end

end SatakeTheory.RankOne.LanglandsSpectral

end
