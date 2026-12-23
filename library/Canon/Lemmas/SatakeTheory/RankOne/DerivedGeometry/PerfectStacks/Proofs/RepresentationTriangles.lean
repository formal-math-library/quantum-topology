import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Proofs.ShortExact
import Canon.Lemmas.InfinityCat.Stable.HomotopyTriangles
import Canon.Lemmas.InfinityCat.Stable.SquareTriangle
import Canon.Lemmas.InfinityCat.Stable.StableEquivalence
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape

/-!
# Short exact sequences of representations as triangles of sections

A representation is a complex in degree zero, so an object of the sections over the trivial
torsors, and so of every infinity-category equivalent to the sections.  When the latter is stable
a short exact sequence of representations goes to a distinguished triangle of its homotopy
category.

See more: BFN, proof of Proposition 3.21.

## Main definitions and results

* `DerivedGeometry.PerfectStacks.representationPoint`: a representation in degree zero;
* `DerivedGeometry.PerfectStacks.representationClass`: its class along a map from the sections;
* `DerivedGeometry.PerfectStacks.exists_distinguished_representationClass`: the triangles.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

open scoped ZeroObject
open CategoryTheory Limits Pretriangulated Opposite Simplicial SSet InfinityCat InfinityFoundations
  MonoidalCategory DerivedGeometry.ComoduleTuple DerivedGeometry.TrivialTorsors

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.PerfectStacks

open _root_.DerivedGeometry

/-- The image of a short complex under two functors in turn, when it is exact. -/
theorem exists_shortExact_map_map {A B C : Type*} [Category A] [Category B] [Category C]
    [HasZeroMorphisms A] [HasZeroMorphisms C] (P : A ⥤ B) (F : B ⥤ C)
    [(P ⋙ F).PreservesZeroMorphisms] {S : ShortComplex A} (hS : (S.map (P ⋙ F)).ShortExact) :
    ∃ h : F.map (P.map S.f) ≫ F.map (P.map S.g) = 0, (ShortComplex.mk _ _ h).ShortExact :=
  ⟨(S.map (P ⋙ F)).zero, hS⟩

variable (k : Type u) [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H]

/-- A representation, as a complex in degree zero. -/
def representationPoint : Comod.{u, u, u} k H ⥤ Point k H :=
  HomologicalComplex.single (Comod.{u, u, u} k H) (ComplexShape.up ℤ) 0 ⋙
    (toCochainFunctor k H).inv

variable [CharZero k] {C : SSet.{u + 1}}
  (g : (underlying (sectionsProj k H) : SSet.{u + 1}) ⟶ C)

/-- The class of a representation along a map out of the sections over the trivial torsors. -/
def representationClass : Comod.{u, u, u} k H ⥤ hoFunctor.obj C :=
  representationPoint k H ⋙ toSectionsHo k H ⋙ (hoFunctor.map g).toFunctor

variable {k H g}
  (hpres : ∀ R : {R : CommDGAlgCat.{u} k // IsSemifree R},
    ∃ h : Quasicategory (moduleCategory R), @InfinityCat.IsPresentable.{u} (moduleCategory R) h)
  [HasShift (hoFunctor.obj C) ℤ] [HasZeroObject (hoFunctor.obj C)] [Preadditive (hoFunctor.obj C)]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive] [Pretriangulated (hoFunctor.obj C)]
  (φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ)))
  (hd : ∀ T : Triangle (hoFunctor.obj C), T ∈ distTriang _ ↔ IsCofiberTriangle φ T)

include hpres hd in
/-- **Short exact sequences of representations give distinguished triangles** along an equivalence
of the sections with a stable infinity-category. -/
theorem exists_distinguished_representationClass (hC : IsStableCategory C)
    (hg : InfinityCat.IsEquivalence g) {S : ShortComplex (Comod.{u, u, u} k H)}
    (hS : S.ShortExact) :
    ∃ δ : (representationClass k H g).obj S.X₃ ⟶ ((representationClass k H g).obj S.X₁)⟦(1 : ℤ)⟧,
      Triangle.mk ((representationClass k H g).map S.f) ((representationClass k H g).map S.g) δ ∈
        distTriang _ := by
  have := hC.quasicategory
  have := (isStableCategory_sections k H hpres).quasicategory
  let F := toCochainFunctor k H
  let W := F.objPreimage 0
  have hW : IsZero (F.obj W) := (isZero_zero _).of_iso (F.objObjPreimageIso 0)
  let P := representationPoint k H
  let i := P.map S.f
  let p := P.map S.g
  let v : P.obj S.X₁ ⟶ W := F.preimage 0
  let q : W ⟶ P.obj S.X₃ := F.preimage 0
  have : (P ⋙ F).PreservesZeroMorphisms :=
    inferInstanceAs ((HomologicalComplex.single (Comod.{u, u, u} k H) (ComplexShape.up ℤ) 0 ⋙
      F.inv) ⋙ F).PreservesZeroMorphisms
  have hS' : (S.map ((HomologicalComplex.single (Comod.{u, u, u} k H) (ComplexShape.up ℤ) 0 ⋙
      F.inv) ⋙ F)).ShortExact := hS.map_of_exact _
  obtain ⟨h₀, hS''⟩ := exists_shortExact_map_map P F hS'
  have hsq : i ≫ p = v ≫ q := F.map_injective (by simp [v, q, i, p, h₀])
  obtain ⟨hpo, -⟩ := isPushoutSquare_and_isPullbackSquare_toSections hpres hsq hW h₀ hS''
  obtain ⟨h₁, h₂, h₃, -⟩ := sectionsSquare_edges hsq
  have hzero : IsZeroVertex (underlying (sectionsProj k H) : SSet.{u + 1})
      ((sectionsSquare hsq).app _ (unitSquareVertex 0 1)) := by
    have hv := congrArg ((underlying (sectionsProj k H) : SSet.{u + 1}).δ 0) h₂
    obtain ⟨M, hM⟩ := exists_eq_point W
    have e := ((unitSquareEdge 0 0 0 1).map (sectionsSquare hsq)).tgt_eq.symm.trans
      (hv.trans ((nerve.edgeMk v).map (toSectionsUnderlying k H)).tgt_eq)
    rw [e, hM]
    exact isZeroVertex_toSectionsUnderlying hpres (eq_zero_of_isZero (hM ▸ hW))
  let a : Edge _ _ := ((nerve.edgeMk i).map (toSectionsUnderlying k H)).map g
  let b : Edge _ _ := ((nerve.edgeMk p).map (toSectionsUnderlying k H)).map g
  have ha : (sectionsSquare hsq ≫ g).app _ (unitSquareEdge 0 0 1 0).edge = a.edge :=
    congrArg (g.app (op ⦋1⦌)) h₁
  have hb : (sectionsSquare hsq ≫ g).app _ (unitSquareEdge 1 0 1 1).edge = b.edge :=
    congrArg (g.app (op ⦋1⦌)) h₃
  obtain ⟨δ, hδ⟩ := exists_isCofiberTriangle_of_square hC φ (s := sectionsSquare hsq ≫ g)
    (hg.isZeroVertex_app hzero)
    (hg.isPushoutSquare_comp hpo) a b ha hb
  exact ⟨δ, (hd _).2 hδ⟩

end SatakeTheory.RankOne.DerivedGeometry.PerfectStacks
