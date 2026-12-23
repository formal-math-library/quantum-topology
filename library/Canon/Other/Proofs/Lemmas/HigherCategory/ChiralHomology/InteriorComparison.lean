import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.BordismVertices
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.FamilyBoxesPointTuples
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.InteriorVertical
import Canon.Other.Proofs.Lemmas.HigherCategory.FactorizationHomology.OneSmash
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.Lifting
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.VerticalEquivalence

/-!
# Chiral homology of a bordism, read on interior boxes

A composite algebra is given by chiral homology of a bordism as soon as it is on the families of
interior boxes and chiral homology inverts the inclusions of interior boxes with the same index
into cut boxes.

## Main results

* `Canon.Bordism.CutBoxes.isEquivalentTo_pieces_of_interior`
* `Canon.DiscAlgebra.isChiralHomologyOfBordism_of_interior`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial

universe u

namespace Canon

/-- An edge of a nerve over an arrow between equal objects that is their identification is
degenerate, so goes to an equivalence under every section. -/
theorem NerveSection.isEquivalenceEdge_app_eqToHom {I D : Type} [SmallCategory I] [SmallCategory D]
    {G : D ⥤ I} {F : I ⥤ SSet.{u}} (s : NerveSection (nerveMap G) F) (e : ComposableArrows D 1)
    (h : e.left = e.right) (he : e.hom = eqToHom h) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app (m := op ⦋1⦌) e)) := by
  obtain ⟨x, y, f, rfl⟩ := e.mk₁_surjective
  change x = y at h
  subst h
  change f = 𝟙 x at he
  subst he
  refine NerveSection.isEquivalenceEdge_app_congr (s := s) ?_
    (isEquivalenceEdge_app_degenerate s (ComposableArrows.mk₀ x : (nerve D) _⦋0⦌))
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

open Bordism

/-- A section of the grids at one label which on interior boxes is equivalent to values at the
pieces of a manifold is so on all cut boxes, if these values send the inclusions of interior boxes
with the same index to equivalences. -/
theorem Bordism.CutBoxes.isEquivalentTo_pieces_of_interior {n : ℕ}
    {S : SymmetricMonoidalQuasicategory.{u}} {k : MultiSimplex n}
    {I : IntervalGrid (fun i ↦ (k i).len) 0}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : FramedSubmanifold n (E × (Fin n → ℝ))}
    {H : NerveSection (DiscsAndOpens.toGamma M).toNerve S.diagram}
    {x : NerveSection (nerveMap (Over.forget k).op) ((S.gridDiagram n).obj (SegalGamma.mk 1))}
    (hinv : ∀ {X Y : CutBoxes k I} (f : X ⟶ Y), CutBoxes.sameIndex f →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((H.pullback (nerveMap (CutBoxes.pieces M k I) ≫
        (DiscsAndOpens.ofOpens M).ofNerve)).app (m := op ⦋1⦌) (ComposableArrows.mk₁ f))))
    (h : (H.pullback (nerveMap ((CutBoxes.IsInterior (k := k) (I := I)).ι ⋙
        CutBoxes.pieces M k I) ≫ (DiscsAndOpens.ofOpens M).ofNerve)).IsEquivalentTo
      fun {m} c ↦ (S.diagram.map (SegalGamma.oneSmash _)).app m
        (x.app (m := m) ((c ⋙ (CutBoxes.IsInterior (k := k) (I := I)).ι) ⋙
          CutBoxes.toOver k I))) :
    (H.pullback (nerveMap (CutBoxes.pieces M k I) ≫
        (DiscsAndOpens.ofOpens M).ofNerve)).IsEquivalentTo
      fun {m} c ↦ (S.diagram.map (SegalGamma.oneSmash _)).app m
        (x.app (m := m) (c ⋙ CutBoxes.toOver k I)) := by
  let G : CutBoxes k I ⥤ SegalGamma :=
    CutBoxes.toOver k I ⋙ (Over.forget k).op ⋙ SegalGamma.ofSimplices n
  let s : NerveSection (nerveMap G) S.diagram :=
    H.pullback (nerveMap (CutBoxes.pieces M k I) ≫ (DiscsAndOpens.ofOpens M).ofNerve)
  let t : NerveSection (nerveMap G) S.diagram :=
    NerveSection.ofComp ((x.push (S.oneLabel n)).pullback (nerveMap (CutBoxes.toOver k I)))
  refine CutBoxes.isVerticalData_isInterior.isEquivalentTo_of_pullback S.isQuasicategory
    (fun _ _ e ↦ ObjectProperty.FullSubcategory.ext e) (s := s) (t := t) (fun e he ↦ ?_)
    (fun e he ↦ ?_) h
  · obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    exact hinv f he
  · obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    obtain ⟨-, hiso⟩ : CutBoxes.IsInterior X ∧ IsIso f.1 := he
    have hc : ∀ i, IsIso (f.1 i) := fun i ↦
      ⟨⟨inv f.1 i, congrFun (IsIso.hom_inv_id f.1) i, congrFun (IsIso.inv_hom_id f.1) i⟩⟩
    refine SSet.isEquivalenceEdge_mk'_app ?_ ((S.oneLabel n).app _)
    refine NerveSection.isEquivalenceEdge_app_eqToHom x _ ?_ ?_
    · obtain ⟨iY, oY, _, _, _, _, _, _⟩ := Y
      obtain ⟨θ, hθ, _⟩ := f
      obtain rfl : iY = X.index :=
        funext fun i ↦ SimplexCategory.skeletal ⟨@asIso _ _ _ _ (θ i) (hc i)⟩
      obtain rfl : θ = 𝟙 X.index :=
        funext fun i ↦ @SimplexCategory.eq_id_of_isIso _ (θ i) (hc i)
      obtain rfl : oY = X.over := hθ.symm.trans (Category.id_comp _)
      rfl
    · obtain ⟨iY, oY, _, _, _, _, _, _⟩ := Y
      obtain ⟨θ, hθ, _⟩ := f
      obtain rfl : iY = X.index :=
        funext fun i ↦ SimplexCategory.skeletal ⟨@asIso _ _ _ _ (θ i) (hc i)⟩
      obtain rfl : θ = 𝟙 X.index :=
        funext fun i ↦ @SimplexCategory.eq_id_of_isIso _ (θ i) (hc i)
      obtain rfl : oY = X.over := hθ.symm.trans (Category.id_comp _)
      rfl

namespace DiscAlgebra

variable {n : ℕ} {S : SymmetricMonoidalQuasicategory.{u}}

/-- A composite algebra which does not depend on the last index is given by chiral homology of a
framed bordism if, for some chiral homology extension, it is so on interior boxes, and the
extension sends the inclusions of interior boxes into cut boxes with the same index to
equivalences. -/
theorem isChiralHomologyOfBordism_of_interior (A : DiscAlgebra n S) (v : MultiSimplex (n + 1))
    (b : ((PBordFr n).obj (SegalGamma.mk 1, op ((MultiSimplex.firstIndices n).obj v))) _⦋0⦌)
    (x : ((S.moritaGamma n).obj (SegalGamma.mk 1, op v)) _⦋0⦌)
    (H : NerveSection (DiscsAndOpens.toGamma
      (b.family.isBordismFamily_total.thickenedManifold b.str)).toNerve S.diagram)
    (hH : A.IsChiralHomologyExtension
      (b.family.isBordismFamily_total.thickenedManifold b.str) H)
    (hinv : ∀ {X Y : CutBoxes ((MultiSimplex.firstIndices n).obj v) b.family.intervals}
      (f : X ⟶ Y), CutBoxes.sameIndex f → SSet.IsEquivalenceEdge_o (SSet.Edge.mk'
        ((H.pullback (nerveMap (CutBoxes.pieces
          (b.family.isBordismFamily_total.thickenedManifold b.str)
            ((MultiSimplex.firstIndices n).obj v) b.family.intervals) ≫
          (DiscsAndOpens.ofOpens
            (b.family.isBordismFamily_total.thickenedManifold b.str)).ofNerve)).app
          (m := op ⦋1⦌) (ComposableArrows.mk₁ f))))
    (hconst : ∀ {m : SimplexCategoryᵒᵖ}
      (σ : (nerve (Over ((MultiSimplex.firstIndices n).obj v))ᵒᵖ).obj m)
      (u : (SSet.stdSimplex.obj (v (Fin.last n))).obj m),
      (BimoduleFamily.ofCell x).toSection.app (m := m) (σ, u, SSet.stdSimplex.const 0 0 m) =
        ((BimoduleFamily.ofCell x).toSection.atVertex 0 0).app (m := m) σ)
    (h : (H.pullback (nerveMap ((CutBoxes.IsInterior (k := (MultiSimplex.firstIndices n).obj v)
        (I := b.family.intervals)).ι ⋙ CutBoxes.pieces
          (b.family.isBordismFamily_total.thickenedManifold b.str) _ _) ≫
        (DiscsAndOpens.ofOpens
          (b.family.isBordismFamily_total.thickenedManifold b.str)).ofNerve)).IsEquivalentTo
      fun {m} c ↦ (S.diagram.map (SegalGamma.oneSmash _)).app m
        (((BimoduleFamily.ofCell x).toSection.atVertex 0 0).app (m := m)
          ((c ⋙ (CutBoxes.IsInterior (k := (MultiSimplex.firstIndices n).obj v)
            (I := b.family.intervals)).ι) ⋙
              CutBoxes.toOver ((MultiSimplex.firstIndices n).obj v) b.family.intervals))) :
    A.IsChiralHomologyOfBordism v b x := by
  exact isChiralHomologyOfBordism_of_constant hH hconst
    (CutBoxes.isEquivalentTo_pieces_of_interior hinv h)

end DiscAlgebra

end Canon
