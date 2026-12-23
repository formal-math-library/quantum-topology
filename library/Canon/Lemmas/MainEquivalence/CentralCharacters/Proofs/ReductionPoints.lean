import Canon.Lemmas.LanglandsSpectral.LS.Nilp.InducedBundles
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.LocalSystemPoints
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.StandardReductions

/-!
# Points above a local system are reductions

A map of groups gives a map of the stacks of local systems. A point over a field whose image lies
over a local system is a reduction of this local system.

## Main results

* `SatakeTheory.MainEquivalence.exists_reduction_of_edge`
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite AlgebraicGeometry ClassicalLanglands DerivedGeometry
  DerivedGeometry.Prestack InfinityCat InfinityCat.mappingFibration LanglandsStatement
  LanglandsSpectral HopfAlgebra SSet SatakeTheory.CoarseFunctor
open SSet.ArrowRetraction

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
  {H H' : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
  (hH : IsReductive k H) {BG Z : Prestack k}
  {η : classifyingPoints k H ⟶ BG.obj} (hη : IsClassifyingStack k H η)
  {η' : classifyingPoints k H' ⟶ Z.obj} (hη' : IsClassifyingStack k H' η')
  {f : Over.mk (nerveMap (localSystemAlgebras X H) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    (localSystems X BG).obj} (hf : IsLocalSystemDictionary η f)
  {π : H →ₐc[k] H'} {p : Z ⟶ BG} (hp : IsInducedClassifyingMap π η' η p)
  {K : CommAlgCat.{u} k} (hK : IsField K) {ζ : (localSystems X Z).points _⦋0⦌}
  (hζ : (localSystems X Z).proj.app _ ζ = (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
    (ComposableArrows.mk₀ K))

include hH hη hη' hf hp hK hζ

/-- **The image of a point over a field** is a local system with a reduction. -/
theorem exists_edge_reduction :
    ∃ a : Reduction π X, IsField a.bundle.toBunPoint.algebra ∧
      Nonempty (Edge ((Hom.points (localSystemsMap X p)).app _ ζ)
        (localSystemPoint f a.bundle).pt) := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory (localSystems X Z).points := Prestack.quasicategory_points _
  have : Quasicategory (localSystems X BG).points := Prestack.quasicategory_points _
  have : Algebra.Smooth k H := smooth_of_charZero
  obtain ⟨μ, hμ⟩ := hH.exists_isNormalizedIntegral
  obtain ⟨⟨ψ, ρ, hρ, hψ, hρc, hf⟩, -⟩ := hf
  obtain ⟨ψ', hψ', hψ'₁⟩ := exists_torsorsMap_fibrewise (isEquivalence_toAnimated k) hη'
    (isInitialOver_torsorArrows_of_finiteType hη')
  obtain ⟨g, hg, hgR⟩ := exists_classifyingFamily_connectionTorsors (H := H') (X := X) ⊤ ψ'
    hψ'₁ ρ hρ hρc
  obtain ⟨B, e, ⟨j⟩, he⟩ := exists_edge_localSystemPoint
    (⟨⟨ψ', ρ, hρ, hψ', hρc, hg⟩, fun R => hgR R fun _ _ => trivial⟩ : IsLocalSystemDictionary η' g)
    ⟨ζ, K, hζ⟩
  obtain ⟨P, c, w, hw⟩ := exists_inducedBundle π B.toBunPoint.torsor B.connection
  let a : Reduction π X :=
    ⟨⟨⟨B.toBunPoint.algebra, P⟩, c⟩, B.toBunPoint.torsor, B.connection, w, hw⟩
  have ha : IsField a.bundle.toBunPoint.algebra := (CommAlgCat.algEquivOfIso j).isField hK
  let i := ObjectProperty.ιOfLE (le_top : fieldBundles X H ≤ ⊤)
  let i' := ObjectProperty.ιOfLE (le_top : fieldBundles X H' ≤ ⊤)
  obtain ⟨K, h₀, h₁, -⟩ := exists_homotopy_fieldReductions hμ hη hp hψ hψ' hρc
    (isClassifyingFamily_comp hf i) (isClassifyingFamily_comp hg i')
  have e₀ : (nerveMap (reductionSmall π X) ≫
      (restrictionMap (localSystemAlgebras X H') i' ≫ g).left ≫
        (localSystemsMap X p).hom.left).app (op ⦋0⦌) (ComposableArrows.mk₀ ⟨a, ha⟩) =
      (Hom.points (localSystemsMap X p)).app _ (localSystemPoint g B).pt :=
    congrArg (fun v => (localSystemsMap X p).hom.left.app _ (g.left.app (op ⦋0⦌) v))
      (ComposableArrows.ext₀ rfl)
  have e₁ : (nerveMap (reductionBundle π X) ≫
      (restrictionMap (localSystemAlgebras X H) i ≫ f).left).app (op ⦋0⦌)
      (ComposableArrows.mk₀ ⟨a, ha⟩) = (localSystemPoint f a.bundle).pt :=
    congrArg (f.left.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  have := (CoreKan.isInvertibleEdge_iff_isIso e).1 ((isInvertibleEdge_iff_edge e).2 he)
  obtain ⟨v, -⟩ := TwoCells.exists_homMk_eq (inv (homotopyHom e))
  obtain ⟨d, -⟩ := TwoCells.exists_homMk_eq
    (homotopyHom (v.map (Hom.points (localSystemsMap X p))) ≫ homotopyHom
      ((MapEdge.component K h₀ h₁ (ComposableArrows.mk₀ ⟨a, ha⟩)).ofEq e₀ e₁))
  exact ⟨a, ha, ⟨d⟩⟩

/-- **Points above a local system are reductions**: if the image of a point over a field lies over a
local system, this local system has a reduction over a field. -/
theorem exists_reduction_of_edge
    {A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    (e : Edge (localSystemPoint f A).pt ((Hom.points (localSystemsMap X p)).app _ ζ)) :
    ∃ a : Reduction π X, IsField a.bundle.toBunPoint.algebra ∧ Nonempty (A ⟶ a.bundle) := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory (localSystems X BG).points := Prestack.quasicategory_points _
  obtain ⟨a, ha, ⟨d⟩⟩ := exists_edge_reduction hH hη hη' hf hp hK hζ
  obtain ⟨v, -⟩ := TwoCells.exists_homMk_eq (homotopyHom e ≫ homotopyHom d)
  let F := discreteImage (P := classicalLocalSystems X H) f
  have : IsIso (DiscretePoint.hom (x := F ⟨a.bundle, trivial⟩) (y := F ⟨a.bundle, trivial⟩)
      (Edge.id _)) := by
    rw [DiscretePoint.hom_id (F ⟨a.bundle, trivial⟩)]
    infer_instance
  obtain ⟨m, -⟩ := _root_.MainEquivalence.exists_hom_of_edges (P := classicalLocalSystems X H) f
    (fun R => isWeakEquivalence_fibre_of_fibreFamily (P := classicalLocalSystems X H) f R (hf.2 R))
    (c := F ⟨A, trivial⟩) (b := F ⟨a.bundle, trivial⟩) (Edge.id _) (Edge.id _) v
  exact ⟨a, ha, ⟨m.hom⟩⟩

end SatakeTheory.MainEquivalence

end
