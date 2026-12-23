import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassicalEmbed.QuasiCoherent.AffineCoCartesian
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.QCohComparison.ClassicalFamily
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.QCohComparison.PullbackCocartesian

/-!
# CoCartesian maps of tuples give coCartesian edges at points

A strongly coCartesian map of tuples of K-flat complexes is given by universal multilinear maps up
to an isomorphism of its target; so its pullbacks to affine points give coCartesian edges of the
family of modules, along any map of points.

## Main results

* `DerivedGeometry.isCoCartesianEdge_affineFamily_of_isStronglyCocartesian`;
* `DerivedGeometry.pointPairs.isCoCartesianEdge_family`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  SatakeTheory.RankOne.AlgebraicGeometry InfinityCat InfinityCat.RelativeLocalization SSet

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme.KFlatTuple

open _root_.AlgebraicGeometry.Scheme _root_.AlgebraicGeometry.Scheme.KFlatTuple
open _root_.AlgebraicGeometry.Scheme.Modules _root_.AlgebraicGeometry.Scheme.ComplexMultilinearMap
  SatakeTheory.RankOne.AlgebraicGeometry.Scheme.ComplexMultilinearMap

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)}

/-- A strongly coCartesian map is given by universal maps up to an isomorphism of its target that
stands still in the base. -/
theorem exists_universal_comp_iso {A B : KFlatTuple P} (φ : A ⟶ B)
    [(proj.{u} (P := P)).IsStronglyCocartesian ((proj.{u} (P := P)).map φ) φ] :
    ∃ (B' : KFlatTuple P) (ψ : A ⟶ B') (χ : B' ≅ B),
      B'.base = B.base ∧ (∀ j, (ψ.map j).IsUniversal) ∧ ψ ≫ χ.hom = φ := by
  let p := proj.{u} (P := P)
  let α : Fin A.arity → Option (Fin B.arity) := φ.index
  choose T u hT hu using fun j => exists_isUniversal φ.base.left
    (fun a : {a : Fin A.arity // α a = some j} => (A.complex a.1).obj)
    fun a => (A.complex a.1).property
  let B' : KFlatTuple P := ⟨B.base, B.arity, fun j => ⟨T j, hT j⟩⟩
  let ψ : A ⟶ B' := ⟨φ.base, α, u⟩
  have hψ : p.IsStronglyCocartesian (p.map φ) ψ := isStronglyCocartesian_of_isUniversal ψ hu
  exact ⟨B', ψ, Functor.IsCocartesian.codomainUniqueUpToIso p (p.map φ) ψ φ, rfl, hu,
    Functor.IsCocartesian.fac p (p.map φ) ψ φ⟩

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme.KFlatTuple

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

/-- **A coCartesian map in a diagram of tuples on spectra gives a coCartesian edge.** -/
theorem isCoCartesianEdge_affineFamily_of_isStronglyCocartesian {C : Type (u + 1)}
    [Category.{u} C] (G : C ⥤ Scheme.KFlatTuple (qcsSchemes k))
    (b : C ⥤ CommAlgCat.{u} k × FinPtd.{u + 1})
    (h : G ⋙ Scheme.KFlatTuple.proj = b ⋙ (affineSchemes k).prod (𝟭 FinPtd.{u + 1}))
    {c d : C} (f : c ⟶ d)
    [(Scheme.KFlatTuple.proj.{u} (P := qcsSchemes k)).IsStronglyCocartesian
      ((Scheme.KFlatTuple.proj.{u} (P := qcsSchemes k)).map (G.map f)) (G.map f)] :
    IsCoCartesianEdge (moduleFamilyProj k)
      ((affineFamily G b h).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) := by
  obtain ⟨B', ψ, χ, hB', hu, hfac⟩ := Scheme.KFlatTuple.exists_universal_comp_iso (G.map f)
  let F := ModuleTuple.toSemifreeTuples k
  let Γ := Scheme.KFlatTuple.globalSections (qcsSchemes k)
  refine isCoCartesianEdge_affineFamily_of_sections G b h f ?_
  change IsCoCartesianEdge (moduleFamilyProj k) (SemifreeTuples.edge (F.map (Γ.map (G.map f))))
  rw [show F.map (Γ.map (G.map f)) =
    (Iso.refl _).hom ≫ F.map (Γ.map ψ) ≫ (F.mapIso (Γ.mapIso χ)).hom by
      rw [← hfac, Γ.map_comp, F.map_comp]
      exact (Category.id_comp _).symm]
  exact isCoCartesianEdge_edge_iso_comp _ _ _
    (isCoCartesianEdge_toSemifreeTuples_sectionsTupleMap ψ (isAffineOpen_top_base G b h c)
      (hB'.symm ▸ isAffineOpen_top_base G b h d) hu (fun _ => 𝟙 _) fun _ _ _ _ => rfl)

namespace TuplePoint

variable {P : ObjectProperty (Over (Spec (CommRingCat.of k)))} (hP : P ≤ qcsSchemes k)
  (c : CocartesianLifts (Scheme.KFlatTuple.proj (P := qcsSchemes k)))

/-- A map of tuples with points that is coCartesian on tuples gives a coCartesian edge. -/
theorem isCoCartesianEdge_family {z w : TuplePoint hP} (θ : z ⟶ w)
    (hθ : (Scheme.KFlatTuple.proj.{u} (P := P)).IsStronglyCocartesian
      ((Scheme.KFlatTuple.proj.{u} (P := P)).map θ.left) θ.left) :
    IsCoCartesianEdge (moduleFamilyProj k)
      ((family hP c).app (op ⦋1⦌) (ComposableArrows.mk₁ θ)) := by
  let p := Scheme.KFlatTuple.proj (P := qcsSchemes k)
  have hθ' := isStronglyCocartesian_pullback hP c θ hθ
  have : p.IsStronglyCocartesian (p.map ((pullback hP c).map θ)) ((pullback hP c).map θ) := by
    have key : ∀ {A B : Scheme.KFlatTuple (qcsSchemes k)} {i j} (g : i ⟶ j) (φ : A ⟶ B),
        p.IsStronglyCocartesian g φ → p.IsStronglyCocartesian (p.map φ) φ := fun g φ h => by
      subst_hom_lift p g φ
      exact h
    exact key _ _ hθ'
  exact isCoCartesianEdge_affineFamily_of_isStronglyCocartesian (pullback hP c) (base hP)
    (pullback_proj hP c) θ

end TuplePoint

namespace pointPairs

variable (P : ObjectProperty (Over (Spec (CommRingCat.of k)))) (hP : P ≤ qcsSchemes k)
  (c : CocartesianLifts (Scheme.KFlatTuple.proj (P := qcsSchemes k)))

/-- **CoCartesian maps of tuples give coCartesian edges at points**, along any maps of points. -/
theorem isCoCartesianEdge_family (e : (pointPairs P : SSet.{u + 1}) _⦋1⦌)
    (he : (Scheme.KFlatTuple.proj.{u} (P := P)).IsStronglyCocartesian
      ((Scheme.KFlatTuple.proj.{u} (P := P)).map
        (show ComposableArrows (Scheme.KFlatTuple P) 1 from e.1.1).hom)
      (show ComposableArrows (Scheme.KFlatTuple P) 1 from e.1.1).hom) :
    IsCoCartesianEdge (moduleFamilyProj k) ((family P hP c).app _ e) := by
  obtain ⟨⟨σ, ⟨d, t⟩⟩, hd⟩ := e
  change σ ⋙ Scheme.KFlatTuple.proj ⋙ CategoryTheory.Prod.fst _ _ = d at hd
  subst hd
  have h := TuplePoint.isCoCartesianEdge_family hP c
    (show ComposableArrows (TuplePoint hP) 1 from chain hP σ t).hom he
  refine (congrArg (fun x => IsCoCartesianEdge (moduleFamilyProj k)
    ((TuplePoint.family hP c).app (op ⦋1⦌) x)) ?_).mp h
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

end pointPairs

end SatakeTheory.RankOne.DerivedGeometry

end
