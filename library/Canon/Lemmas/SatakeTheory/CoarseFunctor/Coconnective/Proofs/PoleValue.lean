import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.ConnectionPrestack
import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.PoleTorsors
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.OpenPresentation
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.PointEvaluation
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.ClassifyingValue

/-!
# Values of connections with poles

Bundles with a connection with poles have a value at a point of the charts, and the value of a
local system, as a connection with poles, is its value.  At a point of the second chart the value
of a family of torsors on the charts is its torsor on the second chart, pushed along the evaluation
at the point.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.poleValue`, `openRestrictPole_poleValue`: values.
* `SatakeTheory.CoarseFunctor.chartTorsors`, `torsorsAtPoint`: the torsors on the second chart, at a
  point.
* `SatakeTheory.CoarseFunctor.exists_section_poleTorsors`: the theorem.
-/

universe u

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry Simplicial InfinityCat
open DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
open LanglandsSpectral LanglandsSpectral.PoleChart

noncomputable section

namespace SatakeTheory.CoarseFunctor

section

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  (P : PoleChart X) (Z : Prestack k) {ι : Type (u + 1)} (u : ι → (P.bundleStack Z).points _⦋0⦌)

/-- The value of bundles with a connection with poles at a point of the charts. -/
def poleValue (σ : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶
      diagramSupport P.poleDiagram) : P.openPole Z u ⟶ Z :=
  ObjectProperty.homMk (coveredPartι _ u ≫ mappingFibration.evalSection σ Z.obj)

variable {P Z u}

omit [CharZero k] in
/-- **The value of a local system as a connection with poles** is its value. -/
theorem openRestrictPole_poleValue (h : P.MeetsLocalSystems Z u)
    (σ : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ diagramSupport P.poleDiagram) :
    ObjectProperty.homMk (openRestrictPole h) ≫ poleValue P Z u σ =
      evaluationAt (ObjectProperty.homMk (σ ≫ diagramToDeRham P.poleDiagram)) Z := by
  refine ObjectProperty.hom_ext _ ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ mappingFibration.evalSection σ Z.obj)
    (coveredPartLift_ι (restrictToDiagram P.poleDiagram Z)
      (mem_openPole_of_meets h))).trans ?_)
  refine Over.OverMorphism.ext ?_
  have e := mappingFibration.comp_evalSection_precomp (W := Z.obj) (diagramToDeRham P.poleDiagram)
    σ (𝟙 _)
  rw [Category.id_comp, Category.id_comp] at e
  exact e.symm

end

variable {k : Type u} (H : Type u) [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] {X : Over (Spec (CommRingCat.of k))} (P : PoleChart X)

/-- The torsors on the second chart of families with a connection with poles. -/
abbrev chartTorsors : PoleFamily H P ⥤ LocallyTrivialTorsor k H :=
  ConnectionFamily.forget H P _ ⋙ Prod.sectL _ PoleVertex.chart₁ ⋙ vertexTorsors H P

variable (x : P.C.A₁ →ₐ[k] k)

/-- Functions on the second chart over the parameters, at a point. -/
def evaluationAtPoint : chartTorsors H P ⋙ LocallyTrivialTorsor.forget k H ⟶
    ConnectionFamily.forget H P _ ⋙ ChartFamily.algebra H P.C where
  app z := (z.family.base ◁ CommAlgCat.ofHom x) ≫ (ρ_ z.family.base).hom
  naturality _ _ φ := CommAlgCat.hom_ext (Algebra.TensorProduct.ext' fun r a ↦
    (map_smul φ.map.base.hom (x a) r).symm)

/-- **The torsors of families with a connection with poles at a point** of the second chart. -/
def torsorsAtPoint : PoleFamily H P ⥤ LocallyTrivialTorsor k H :=
  LanglandsSpectral.LocallyTrivialTorsor.pushDiagram (chartTorsors H P) (evaluationAtPoint H P x)

/-- The torsors along the diagram, at the point. -/
theorem exists_poleTorsors_atPoint :
    ∃ θ : Prod.sectL _ PoleVertex.chart₁ ⋙ poleTorsors H P ⟶ torsorsAtPoint H P x,
      ∀ z, (θ.app z).base = (z.family.base ◁ CommAlgCat.ofHom x) ≫ (ρ_ z.family.base).hom := by
  have h : ∀ z : PoleFamily H P, P.vertexValue z.family PoleVertex.chart₁ ≫
      (evaluationAtPoint H P x).app z = (evaluationAtPoint H P x).app z := fun z ↦
    CommAlgCat.hom_ext (Algebra.TensorProduct.ext' fun _ _ ↦ rfl)
  refine ⟨⟨fun z ↦ LanglandsSpectral.LocallyTrivialTorsor.pushLift
    (LanglandsSpectral.LocallyTrivialTorsor.pushHom ((chartTorsors H P).obj z)
      ((evaluationAtPoint H P x).app z)) ((evaluationAtPoint H P x).app z) (h z),
    fun z z' φ ↦ ?_⟩, fun z ↦ rfl⟩
  refine LanglandsSpectral.LocallyTrivialTorsor.hom_ext_of_comp
    (LanglandsSpectral.LocallyTrivialTorsor.pushHom ((chartTorsors H P).obj z)
      (P.vertexValue z.family PoleVertex.chart₁)) ?_ ?_
  · exact (evaluationAtPoint H P x).naturality φ
  · refine ((connectionLegs H P (𝟭 PoleVertex.{u})).pushHom_map_assoc
      ((φ, 𝟙 _) : (z, PoleVertex.chart₁) ⟶ (z', PoleVertex.chart₁)) _).trans ?_
    refine (Category.assoc _ _ _).trans ((congrArg ((chartTorsors H P).map φ ≫ ·)
      (LanglandsSpectral.LocallyTrivialTorsor.pushHom_pushLift _ _ (h z'))).trans ?_)
    exact (LanglandsSpectral.LocallyTrivialTorsor.pushHom_pushMap (chartTorsors H P)
      (evaluationAtPoint H P x) φ).symm.trans
        (LanglandsSpectral.LocallyTrivialTorsor.pushHom_pushLift_assoc _ _ (h z) _).symm

variable {H P} in
/-- **The value at a point of the second chart** of a family of torsors with a connection with poles
is its torsor at the point. -/
theorem exists_section_poleTorsors {BG : Prestack k}
    (ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj) :
    ∃ σ : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ diagramSupport P.poleDiagram,
      ∀ {f : (connectionFamilies H P (𝟭 PoleVertex.{u})).animatedPoints ⟶ (P.poleStack BG).obj},
        IsDiagramFamily P.poleDiagram (ConnectionFamily.forget H P _ ⋙ ChartFamily.algebra H P.C) ψ
            (poleTorsors H P) f →
          AreNaturallyEquivalentOver BG.obj.hom (f ≫ mappingFibration.evalSection σ BG.obj).left
            (nerveMap (torsorsAtPoint H P x) ≫ ψ.left) := by
  obtain ⟨σ, hσ⟩ := exists_section_classifying (BG := BG) (ψ := ψ)
    (hρ := diagramTransport_hom P.poleDiagram) (u' := diagramUnit P.poleDiagram)
    (leftFibrations_diagramSupport P.poleDiagram) (constTriple_diagramTransport P.poleDiagram)
    PoleVertex.chart₁ (CommAlgCat.ofHom x)
  obtain ⟨θ, hθ⟩ := exists_poleTorsors_atPoint H P x
  exact ⟨σ, fun hf ↦ hσ (poleTorsors_forget H P) hf rfl θ fun z ↦ heq_of_eq (hθ z)⟩

end SatakeTheory.CoarseFunctor

end
