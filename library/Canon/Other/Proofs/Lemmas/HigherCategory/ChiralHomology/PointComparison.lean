import Canon.Other.Proofs.HigherCategory.Morita.Category
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.InteriorComparison
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.PointEdges
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.SectionEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.SmallGridFinality
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.EquivalenceRestriction
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.EquivalenceTrans
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.Localisation

/-!
# The algebra of the point

If a composite algebra at the point is given by chiral homology of an algebra over little discs,
then its iterated algebra is equivalent to the one to which the algebra over discs restricts: on
small grids both are the algebra over discs, read in boxes and in discs, and small grids are final
over multi-simplices.

## Main results

* `Canon.DiscAlgebra.isEquivalentTo_algebra_point`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial

universe u

namespace Canon

/-- Equivalent sections over a map through a nerve are equivalent as sections of the restricted
diagram. -/
theorem NerveSection.IsEquivalentTo.toComp {I J : Type} [SmallCategory I] [SmallCategory J]
    {X : SSet.{0}} {q : X ⟶ nerve J} {G₀ : J ⥤ I} {F : I ⥤ SSet.{u}}
    {s t : NerveSection (q ≫ nerveMap G₀) F} (h : s.IsEquivalentTo t.app) :
    (NerveSection.toComp s).IsEquivalentTo (NerveSection.toComp t).app := by
  obtain ⟨H, h₀, h₁, hH⟩ := h
  exact ⟨NerveSection.toComp (q := CartesianMonoidalCategory.fst X (Δ[1] : SSet.{0}) ≫ q) H,
    fun x ↦ h₀ x, fun x ↦ h₁ x, fun x ↦ hH x⟩

open Bordism

namespace DiscAlgebra

variable {n : ℕ} {S : SymmetricMonoidalQuasicategory.{u}}

/-- An iterated algebra read over the tuples of edges. -/
noncomputable def labelledSection
    (t : NerveSection (nerveMap (𝟭 (MultiSimplex n)ᵒᵖ))
      ((S.gridDiagram n).obj (SegalGamma.mk 1))) :
    NerveSection (nerveMap (SegalGamma.ofSimplices n)) S.diagram :=
  NerveSection.ofComp (t.push (S.oneLabel n))

/-- An iterated algebra is determined up to equivalence by its reading over tuples of edges. -/
theorem isEquivalentTo_of_labelledSection
    {t t' : NerveSection (nerveMap (𝟭 (MultiSimplex n)ᵒᵖ))
      ((S.gridDiagram n).obj (SegalGamma.mk 1))}
    (h : (labelledSection t).IsEquivalentTo (labelledSection t').app) :
    t.IsEquivalentTo t'.app := by
  have h' := (NerveSection.IsEquivalentTo.toComp (q := nerveMap (𝟭 (MultiSimplex n)ᵒᵖ))
    (G₀ := SegalGamma.ofSimplices n) (s := labelledSection t) (t := labelledSection t') h).push
      (inv (S.oneLabel n))
  have key : ∀ {m : SimplexCategoryᵒᵖ} (a : (MultiSimplex n)ᵒᵖ)
      (z : (((S.gridDiagram n).obj (SegalGamma.mk 1)).obj a).obj m),
      ((inv (S.oneLabel n)).app a).app m (((S.oneLabel n).app a).app m z) = z := fun {m} a z ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (NatTrans.congr_app (IsIso.hom_inv_id (S.oneLabel n)) a) m) z
  have e : (NerveSection.toComp (q := nerveMap (𝟭 (MultiSimplex n)ᵒᵖ))
      (G₀ := SegalGamma.ofSimplices n) (labelledSection t)).push (inv (S.oneLabel n)) = t :=
    NerveSection.ext (funext fun _ ↦ funext fun x ↦ key _ (t.app x))
  obtain ⟨H, h₀, h₁, hH⟩ := h'
  exact ⟨H, fun x ↦ (h₀ x).trans (congrArg (fun u ↦ u.app x) e),
    fun x ↦ (h₁ x).trans (key _ (t'.app x)), hH⟩

variable (D : DiscAlgebra n S) {A : EnAlgebra ((S.gridDiagram n).obj (SegalGamma.mk 1))}

/-- The algebra of a composite algebra at the point given by chiral homology of `D` is equivalent to
the algebra to which `D` restricts. -/
theorem isEquivalentTo_algebra_point (hA : D.RestrictsTo A)
    (x : ((S.moritaGamma n).level 1).Object)
    {H : NerveSection (DiscsAndOpens.toGamma (pointManifold n)).toNerve S.diagram}
    (hH : D.IsChiralHomologyExtension (pointManifold n) H)
    (hx : (H.pullback (nerveMap (CutBoxes.pieces (pointManifold n) (MultiSimplex.zero n)
        (unitGrid (fun i ↦ (MultiSimplex.zero n i).len) 0)) ≫
          (DiscsAndOpens.ofOpens (pointManifold n)).ofNerve)).IsEquivalentTo
      fun {m} c ↦ (S.diagram.map (SegalGamma.oneSmash _)).app m
        ((x.1.atVertex 0 0).app (m := m)
          (c ⋙ CutBoxes.toOver (MultiSimplex.zero n)
            (unitGrid (fun i ↦ (MultiSimplex.zero n i).len) 0)))) :
    (EnAlgebra.ofObject (F := S.gridDiagram n) x).1.IsEquivalentTo A.1.app := by
  have hF := S.isQuasicategory
  let p := SmallGrid.toBase n
  let s := SmallGrid.underlyingSection H
  let a := labelledSection A.1
  let x' := labelledSection (EnAlgebra.ofObject (F := S.gridDiagram n) x).1
  let a₀ : NerveSection (nerveMap (p ⋙ SegalGamma.ofSimplices n)) S.diagram :=
    a.pullback (nerveMap p)
  let x₀ : NerveSection (nerveMap (p ⋙ SegalGamma.ofSimplices n)) S.diagram :=
    x'.pullback (nerveMap p)
  let sD : NerveSection (nerveMap (p ⋙ SegalGamma.ofSimplices n)) S.diagram :=
    s.pullback (nerveMap (SmallGrid.discs n))
  let sB : NerveSection (nerveMap (p ⋙ SegalGamma.ofSimplices n)) S.diagram :=
    s.pullback (nerveMap (SmallGrid.boxes n))
  have hDB : sD.IsEquivalentTo sB.app :=
    s.isEquivalentTo_of_natTrans (SmallGrid.discsToBoxes n)
      (SmallGrid.uncurry_discsToBoxes_underlying n)
      (fun X ↦ SmallGrid.isEquivalenceEdge_discsToBoxes hH X) sD (fun _ ↦ HEq.rfl) sB.app
      fun _ ↦ HEq.rfl
  have hDA : sD.IsEquivalentTo a₀.app := by
    have h := hA.pullback (nerveMap (SmallGrid.toGrid n))
    obtain ⟨K, h₀, h₁, hK⟩ := h
    exact ⟨K, fun c ↦ (h₀ c).trans (hH.restrict _).symm, fun c ↦ h₁ c, hK⟩
  have hBx : sB.IsEquivalentTo x₀.app := by
    obtain ⟨K, h₀, h₁, hK⟩ := hx.pullback (nerveMap (SmallGrid.toCutBoxes n))
    exact ⟨K, fun c ↦ h₀ c, fun c ↦ h₁ c, hK⟩
  have hxa : x₀.IsEquivalentTo a₀.app := ((hDB.trans hF hBx).symm hF).trans hF hDA
  exact isEquivalentTo_of_labelledSection (NerveSection.isEquivalentTo_of_pullback p hF
    (SmallGrid.toBase_surjective n) SmallGrid.isWeakEquivalence_nerve_structuredArrow_toOver
    (s := x') (t := a) hxa)

end DiscAlgebra

end Canon
