import Canon.LanglandsStatement.StackLine.Operations
import Canon.Lemmas.MainEquivalence.LeviTwist.LineIsos
import Canon.Lemmas.MainEquivalence.Lines.Transformations

/-!
# Squares of gerbes of square roots

Let a square of prestacks in groupoids commute up to a transformation, and let lines be given on its
members that are the inverse images of one line.  Then the gerbes of square roots of these lines
form such a square, too.

## Main definitions and results

* `SatakeTheory.MainEquivalence.sideIso`: the isomorphism of lines at the last side.
* `SatakeTheory.MainEquivalence.gerbeSquare`: the square of gerbes, with
  `SatakeTheory.MainEquivalence.isIso_gerbeSquare`.
* `SatakeTheory.MainEquivalence.sideIso_id`: composites.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry LanglandsStatement

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k] {W W' V : ClassicalPrestack k} {L : StackLine V}
  {M : StackLine W} {M' : StackLine W'} {G : W.toBasedCategory ⥤ᵇ V.toBasedCategory}
  {F : W'.toBasedCategory ⥤ᵇ V.toBasedCategory} {t : W.toBasedCategory ⥤ᵇ W'.toBasedCategory}
  (e : M.Iso (L.pullback G)) (e' : M'.Iso (L.pullback F)) (α : G ⟶ t.comp F)

/-- In a square of prestacks, the isomorphism of lines at the fourth side. -/
def sideIso : M.Iso (M'.pullback t) :=
  e.trans ((L.pullbackTransform α).trans ((L.pullbackCompIso t F).symm.trans (e'.pullback t).symm))

/-- The map between the two images of a square root. -/
def comparedRoot (P : SquareRootPoint M) : (SquareRootPoint.image G e P).Hom
    (SquareRootPoint.image F e' (SquareRootPoint.image t (sideIso e e' α) P)) where
  point := α.toNatTrans.app P.point
  root := AddMonoidHom.id P.root
  root_smul r x := by
    have h : eqToHom (G.w_obj P.point) = V.p.map (α.toNatTrans.app P.point) ≫
        eqToHom (F.w_obj (t.obj P.point)) ≫ eqToHom (t.w_obj P.point) := by
      rw [IsHomLift.fac' V.p (𝟙 (W.p.obj P.point)) (α.toNatTrans.app P.point), Category.id_comp,
        eqToHom_trans]
      exact ((congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans (eqToHom_trans _ _)).symm
    exact congrArg (fun f : V.p.obj (G.obj P.point) ⟶ W.p.obj P.point =>
      f.hom r • (show P.root from x)) h
  span_range_root := top_unique fun x _ => Submodule.subset_span ⟨x, rfl⟩
  map_square x y := ((e'.app _).apply_symm_apply _).symm

/-- **A square of prestacks with lines gives one of gerbes of square roots.** -/
def gerbeSquare : squareRootGerbeMap G e ⟶
    (squareRootGerbeMap t (sideIso e e' α)).comp (squareRootGerbeMap F e') where
  app P := comparedRoot e e' α P
  naturality _ _ m := SquareRootPoint.Hom.ext (α.toNatTrans.naturality m.point) rfl
  isHomLift' P := IsHomLift.of_fac' (SquareRootPoint.base L) _ _ _
    ((F.w_obj (t.obj P.point)).trans (t.w_obj P.point))
    (IsHomLift.fac' V.p (𝟙 (W.p.obj P.point)) (α.toNatTrans.app P.point))

/-- The transformation in the square of gerbes is invertible. -/
theorem isIso_gerbeSquare (P : (squareRootGerbe M).obj) :
    IsIso ((gerbeSquare e e' α).toNatTrans.app P) := by
  let β := (gerbeSquare e e' α).toNatTrans.app P
  have : IsIso ((squareRootGerbe L).p.map β) := by
    rw [IsHomLift.fac' (squareRootGerbe L).p (𝟙 ((squareRootGerbe M).p.obj P)) β]
    infer_instance
  have := (squareRootGerbe L).isStronglyCocartesian β
  exact Functor.IsStronglyCocartesian.isIso_of_base_isIso (squareRootGerbe L).p
    ((squareRootGerbe L).p.map β) β

/-- Composites of morphisms of prestacks. -/
theorem sideIso_id {Y : ClassicalPrestack k} (s : W.toBasedCategory ⥤ᵇ Y.toBasedCategory)
    (F : Y.toBasedCategory ⥤ᵇ V.toBasedCategory) :
    sideIso (L.pullbackCompIso s F) (.refl (L.pullback F)) (𝟙 (s.comp F)) = .refl _ := by
  have h (a : W.obj) : (sideIso (L.pullbackCompIso s F) (.refl (L.pullback F))
      (𝟙 (s.comp F))).app a = LinearEquiv.refl _ _ :=
    LinearEquiv.ext fun x => L.map_id _ x
  have ext {L₁ L₂ : StackLine W} {i j : L₁.Iso L₂} (h : i.app = j.app) : i = j := by
    cases i
    cases j
    cases h
    rfl
  exact ext (funext h)

end SatakeTheory.MainEquivalence
