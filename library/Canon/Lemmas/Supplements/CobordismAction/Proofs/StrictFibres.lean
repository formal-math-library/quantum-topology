import Canon.CobordismProgram.NaturalWeakEquivalence
import Canon.Lemmas.Bordism.Higher.ConstFunctorSpace
import Canon.Lemmas.HigherCat.CoherentStrictFamily
import Canon.Lemmas.HigherCat.HomotopyPullbackPasting
import Canon.Lemmas.HigherCat.SegalComposition
import Canon.Lemmas.InfinityCat.LocalCospanSquare
import Canon.Lemmas.InfinityCat.Monadicity.GoodVertices
import Canon.Lemmas.Supplements.CobordismAction.LiftComparison
import Canon.Lemmas.Supplements.CobordismAction.Proofs.LoopedComparison
import Canon.Lemmas.Supplements.CobordismAction.StrictFibres
import Canon.Lemmas.SimplicialPresheaf.HomotopyFunctionComplex.Left

/-!
# 2-endomorphisms as strict fibres

Let `q : E ⟶ D` be a levelwise Kan fibration of 3-uple simplicial spaces that is a weak equivalence
where one of the first two directions is trivial.  Then the 2-endomorphisms of the objects of `E`
over the identities of their images are the strict fibres of `q` over the constant cells, naturally
in the simplices of the space of objects: a cell over a constant one is constant, up to homotopy,
on the looped part.

## Main results

* `Supplements.isWeakEquivalence_toLooseFibres`: 2-endomorphisms are homotopy fibres.
* `Supplements.strictFibres.isWeakEquivalence_toLooseFibres`: so are strict fibres.
* `Supplements.areWeaklyEquivalent_strictFibres`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HigherBord HigherCat HigherFusion
open HomotopicalAlgebra SSet.modelCategoryQuillen
open CobordismSingularities.Pullback (
  isWeakEquivalence_hoPullback_lift_of_isPullback_of_fibration_left)
open InfinityCat (mapOver)

noncomputable section

/-- The values of the transformations that a transformation with parameters gives. -/
theorem HigherCat.coherentNat.curry_evalAt {D : Type} [SmallCategory D] {F G : D ⥤ SSet.{u}}
    {K : SSet.{u}} (τ : F ⊗ (Functor.const D).obj K ⟶ G) (d : D) (x : F.obj d _⦋0⦌) :
    coherentNat.curry τ ≫ coherentNat.evalAt d x = lift (SSet.const x) (𝟙 K) ≫ τ.app d := by
  ext q y
  have e : lift (SSet.const x) (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _)) ≫
      lift (fst _ _ ≫ F.map (𝟙 d)) (snd _ (Δ[0] ⊗ _) ≫ snd _ _ ≫ SSet.yonedaEquiv.symm y) =
        SSet.yonedaEquiv.symm y ≫ lift (SSet.const x) (𝟙 K) := by
    rw [F.map_id, Category.comp_id, comp_lift, comp_lift, lift_fst, lift_snd_assoc, lift_snd_assoc,
      Category.id_comp, Category.comp_id, SSet.comp_const]
  refine (congrArg (fun g => SSet.yonedaEquiv (g ≫ τ.app d)) e).trans ?_
  exact (congrArg SSet.yonedaEquiv (Category.assoc _ _ _)).trans ((SSet.yonedaEquiv_comp _ _).trans
    (congrArg _ (Equiv.apply_symm_apply _ _)))

/-- The value of maps over the base at a vertex. -/
theorem InfinityCat.mapOver.evalFibre_fst {K B W : SSet.{u}} (p : K ⟶ B) (q : W ⟶ B)
    (v : K _⦋0⦌) : mapOver.evalFibre p q v ≫ Limits.pullback.fst _ _ =
      lift (SSet.const v) (𝟙 _) ≫ mapOver.ev p q := by
  have e {A A' : SSet.{u}} (g : A ⟶ A') : g ≫ lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) =
      lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ Δ[0] ◁ g :=
    CartesianMonoidalCategory.hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)
  rw [mapOver.evalFibre, mapOver.pointIso, Category.assoc, Limits.pullback.lift_fst,
    reassoc_of% e, mapOver.whiskerLeft_precomp_ev, lift_whiskerRight_assoc, SSet.comp_const]

namespace Supplements

/-- Maps of a simplex over the base of a Kan fibration are a homotopy fibre of it. -/
theorem isHomotopyPullback_ev {n : ℕ} {B W : SSet.{u}} [SSet.KanComplex B] [SSet.KanComplex W]
    (p : Δ[n] ⟶ B) (q : W ⟶ B) [Fibration q] : IsHomotopyPullback
      (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ mapOver.ev p q)
      (SSet.stdSimplex.isTerminalObj₀.from _) q
      (SSet.const (p.app _ (SSet.stdSimplex.obj₀Equiv.symm 0))) := by
  have := kanComplex_stdSimplex_zero.{u}
  have h := (mapOver.isWeakEquivalence_evalFibre p q (leftFibrations_of_fibration q) _
    (InfinityCat.leftAnodyne_vertexZero n)).comp
      (isWeakEquivalence_hoPullback_lift_of_isPullback_of_fibration_left
        (IsPullback.of_hasPullback q _))
  rw [← mapOver.evalFibre_fst]
  refine .of_isWeakEquivalence_lift ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    Limits.pullback.condition).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))))) ((congrArg IsWeakEquivalence
        ((hoPullback.comp_lift _ _).trans (hoPullback.lift_congr _ rfl
          (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)))).mp h)

variable {E D : NUpleSimplicialSpace.{u} 3} (q : E ⟶ D)

/-- The empty shapes. -/
def emptyShape : (Fin 3 → SimplexCategory) × SimplexCategory ⥤ NUpleSimplicialSpace.{u} 3 :=
  (Functor.const _).obj ((Functor.const _).obj PEmpty ⋙ discrete)

/-- Maps from an empty shape are equal. -/
theorem emptyShape.hom_ext {j} {F : NUpleSimplicialSpace.{u} 3} (f g : emptyShape.obj j ⟶ F) :
    f = g :=
  NatTrans.ext <| funext fun _ => SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.elim

/-- The map from the empty shape. -/
def emptyShape.desc (F : (Fin 3 → SimplexCategory) × SimplexCategory ⥤ NUpleSimplicialSpace.{u} 3) :
    emptyShape ⟶ F where
  app _ :=
    { app := fun _ =>
        { app := fun _ => ↾PEmpty.elim
          naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun x => x.elim }
      naturality := fun _ _ _ =>
        SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.elim }
  naturality _ _ _ := emptyShape.hom_ext _ _

/-- The families of cells that lie over the constant ones up to homotopy. -/
def looseFibres : E.core.Elements × (Fin 3 → SimplexCategory)ᵒᵖ ⥤ SSet.{u} :=
  familyCells E ⋙ lifts q (emptyShape.desc familyShape) familyShape.param

/-- Families of 2-endomorphisms lie over the constant families. -/
def toLooseFibres : familyCells E ⋙ lifts q loopedFamilyShape.ι familyShape.param ⟶
    looseFibres q where
  app _ := liftSpace.restrict q ((emptyShape.desc loopedFamilyShape).app _) (𝟙 _) (𝟙 _)
    (emptyShape.hom_ext _ _) ((Category.comp_id _).trans (Category.id_comp _).symm)
    (precomp_id_apply _ _ _)
  naturality _ _ f :=
    have hc {A B : NUpleSimplicialSpace.{u} 3} (g : A ⟶ B) : 𝟙 A ≫ g = g ≫ 𝟙 B :=
      (Category.id_comp g).trans (Category.comp_id g).symm
    liftSpace.restrict_square q (emptyShape.hom_ext _ _) (hc _) (hc _)
      (loopedFamilyShape.ι.naturality _).symm (familyShape.param.naturality _).symm
      (emptyShape.hom_ext _ _) (hc _).symm (emptyShape.hom_ext _ _) (hc _).symm
      (emptyShape.hom_ext _ _) (familyShape.param.naturality _).symm
      ((familyCells E).map f).2 (precomp_id_apply _ _ _)
      (precomp_id_apply _ _ _) ((familyCells E).map f).2

/-- The families of cells over constant families, with their faces and degeneracies. -/
def strictFibres.cells (a : E.core.Elements × (Fin 3 → SimplexCategory)ᵒᵖ) :
    familyShape.obj (a.2.unop, a.1.1.unop) ⊗ (Functor.const _).obj ((strictFibres q).obj a) ⟶
      E where
  app c := (α_ _ _ _).hom ≫ discreteDesc fun θ => mapOver.ev _ _ ≫ E.map θ.down.op
  naturality c d f := by
    ext m ⟨⟨θ, s⟩, h⟩
    change (E.map (f.unop ≫ θ.down).op).app m _ = (E.map f).app m ((E.map θ.down.op).app m _)
    rw [op_comp, E.map_comp]
    rfl

/-- A family of transformations that becomes constant after `q` gives a constant map. -/
theorem curry_postcomp_eq_const {K : Type} [SmallCategory K] {F G G' : K ⥤ SSet.{u}} {M : SSet.{u}}
    (τ : F ⊗ (Functor.const K).obj M ⟶ G) (q : G ⟶ G') (γ : F ⟶ G') (h : τ ≫ q = fst _ _ ≫ γ) :
    coherentNat.curry τ ≫ coherentNat.postcomp F q = SSet.const (coherentNat.ofNatTrans γ) := by
  ext m y
  refine Subtype.ext (funext fun n => funext fun σ => ?_)
  ext l ⟨a, t, p⟩
  exact congrArg (fun g : F ⊗ (Functor.const K).obj M ⟶ G' => (g.app σ.right).app l
    ((F.map σ.hom).app l a, (SSet.yonedaEquiv.symm y).app l p)) h

/-- Strict families lie over the constant ones. -/
theorem strictFibres.cells_comp (a : E.core.Elements × (Fin 3 → SimplexCategory)ᵒᵖ) :
    strictFibres.cells q a ≫ q = fst _ _ ≫ familyShape.param.app (a.2.unop, a.1.1.unop) ≫
      ((Functor.const _).map (SSet.yonedaEquiv.symm a.1.2) ≫ degenerateCells E) ≫ q := by
  ext c m ⟨⟨θ, s⟩, h⟩
  have e : (mapOver.ev (constantCells q a) (q.app a.2) ≫ E.map θ.down.op) ≫ q.app c =
      fst _ _ ≫ SSet.yonedaEquiv.symm a.1.2 ≫ (degenerateCells E ≫ q).app c := by
    rw [Category.assoc, q.naturality, ← Category.assoc, mapOver.ev_comp, Category.assoc]
    exact congrArg (fst _ _ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (((degenerateCells E ≫ q).naturality θ.down.op).symm.trans (Category.id_comp _))))
  exact congrArg (fun g => g.app m (s, h)) e

/-- Maps to the transformations out of an empty shape are equal. -/
theorem emptyShape.eq_of_coherentNat {j} {F : NUpleSimplicialSpace.{u} 3} {W : SSet.{u}}
    (f g : W ⟶ coherentNat (emptyShape.obj j) F) : f = g := by
  have := coherentNat.isIso_of_isEmpty (P := (Functor.const _).obj PEmpty.{u + 1}) F
    fun _ => inferInstanceAs (IsEmpty PEmpty)
  exact (cancel_mono (SSet.stdSimplex.isTerminalObj₀.from
    (coherentNat ((Functor.const _).obj PEmpty ⋙ discrete) F))).1
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- The values of a restricted family. -/
theorem strictFibres.map_ev {a b : E.core.Elements × (Fin 3 → SimplexCategory)ᵒᵖ} (f : a ⟶ b) :
    _ ◁ (strictFibres q).map f ≫ mapOver.ev (constantCells q b) (q.app b.2) =
      SSet.stdSimplex.map f.1.1.unop ▷ _ ≫ mapOver.ev (constantCells q a) (q.app a.2) ≫
        E.map f.2 :=
  mapOver.whiskerLeft_curry_ev _ _ _ (map_ev_comp q f)

/-- Restricted families of cells. -/
theorem strictFibres.map_cells {a b : E.core.Elements × (Fin 3 → SimplexCategory)ᵒᵖ} (f : a ⟶ b) :
    familyShape.map (Prod.mkHom f.2.unop f.1.1.unop) ▷ _ ≫ strictFibres.cells q a =
      _ ◁ (Functor.const _).map ((strictFibres q).map f) ≫ strictFibres.cells q b := by
  ext c m ⟨⟨θ, s⟩, h⟩
  have e : SSet.stdSimplex.map f.1.1.unop ▷ _ ≫ mapOver.ev (constantCells q a) (q.app a.2) ≫
      E.map (f.2 ≫ θ.down.op) = (_ ◁ (strictFibres q).map f ≫ mapOver.ev _ _) ≫ E.map θ.down.op :=
    (congrArg (fun g => _ ≫ mapOver.ev (constantCells q a) (q.app a.2) ≫ g)
      (E.map_comp f.2 θ.down.op)).trans (Eq.symm ((congrArg (· ≫ _)
        (strictFibres.map_ev q f)).trans ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (Category.assoc _ _ _)))))
  exact congrArg (fun g => g.app m (s, h)) e

/-- As transformations strict families lie over the constant ones. -/
theorem strictFibres.curry_cells_postcomp (a : E.core.Elements × (Fin 3 → SimplexCategory)ᵒᵖ) :
    coherentNat.curry (strictFibres.cells q a) ≫ coherentNat.postcomp _ q = SSet.const
      ((coherentNat.postcomp _ q ≫ coherentNat.precomp (familyShape.param.app _) D).app _
        ((familyCells E).obj a).2) :=
  (curry_postcomp_eq_const _ _ _ (strictFibres.cells_comp q a)).trans
    (congrArg SSet.const (Eq.symm ((congrArg ((coherentNat.precomp _ D).app _)
      (coherentNat.postcomp_ofNatTrans _ _)).trans (coherentNat.precomp_ofNatTrans _ _))))

/-- Strict families lie over the constant ones. -/
def strictFibres.toLooseFibres : strictFibres q ⟶ looseFibres q where
  app a := liftSpace.ofStrict q _ _ _ (coherentNat.curry (strictFibres.cells q a))
    (emptyShape.eq_of_coherentNat _ _) (strictFibres.curry_cells_postcomp q a)
  naturality a b f := by
    refine Eq.symm (liftSpace.ofStrict_restrict q ((emptyShape.desc familyShape).naturality _).symm
      (familyShape.param.naturality _).symm ((familyCells E).map f).2 ?_ _ _ _ _)
    refine (coherentNat.curry_precomp _ _).trans (Eq.trans ?_ (coherentNat.comp_curry _ _).symm)
    exact congrArg coherentNat.curry (strictFibres.map_cells q f)

/-- Composition changes no transformation out of an empty shape. -/
instance emptyShape.isIso_postcomp (j) : IsIso (coherentNat.postcomp (emptyShape.{u}.obj j) q) := by
  have h (F : NUpleSimplicialSpace.{u} 3) := coherentNat.isIso_of_isEmpty
    (P := (Functor.const _).obj PEmpty.{u + 1}) F fun _ => inferInstanceAs (IsEmpty PEmpty)
  exact @IsIso.of_isIso_fac_right _ _ _ _ _ _ _ _ (h D) (h E)
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- The top cell of a family, over the first vertex of its parameters. -/
def topCell (j : (Fin 3 → SimplexCategory) × SimplexCategory) :
    (familyShape.{u}.obj j).obj (op j.1) _⦋0⦌ :=
  (⟨𝟙 j.1⟩, SSet.stdSimplex.obj₀Equiv.symm 0)

/-- A family of cells is determined by its value at the top cell, up to homotopy. -/
theorem isWeakEquivalence_evalAt_topCell (hE : ∀ k, SSet.KanComplex (E.obj k))
    (j : (Fin 3 → SimplexCategory) × SimplexCategory) :
    IsWeakEquivalence (coherentNat.evalAt (G := E) (op j.1) (topCell j)) := by
  let w : UniversalElement (yoneda.obj j.1 ⋙ uliftFunctor.{u}) (op j.1) :=
    { elt := ⟨𝟙 j.1⟩
      arrow := fun p => p.down.op
      map_arrow := fun p => ULift.ext _ _ (Category.comp_id p.down)
      arrow_map := fun f => Quiver.Hom.unop_inj (Category.comp_id f.unop) }
  have h : IsWeakEquivalence (coherentNat.precomp
      (fst ((yoneda ⋙ discreteCells.{u}).obj j.1) (familyParam.obj j)) E) :=
    HigherFusion.coherentNat.isWeakEquivalence_precomp _ (fun _ =>
      FurtherNotions.HomotopyFunctionComplex.isWeakEquivalence_fst_stdSimplex _ _) hE
  refine h.of_comp_left ?_
  have e := coherentNat.precomp_evalAt (G := E)
    (fst ((yoneda ⋙ discreteCells.{u}).obj j.1) (familyParam.obj j)) (op j.1) (topCell j)
  exact (congrArg IsWeakEquivalence e).mpr (w.isWeakEquivalence_evalAt E)

/-- **Strict families are the families up to homotopy.** -/
theorem strictFibres.isWeakEquivalence_toLooseFibres (hE : ∀ k, SSet.KanComplex (E.obj k))
    (hD : ∀ k, SSet.KanComplex (D.obj k)) (hq : ∀ k, Fibration (q.app k))
    (a : E.core.Elements × (Fin 3 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((strictFibres.toLooseFibres q).app a) := by
  let j := (a.2.unop, a.1.1.unop)
  let i : emptyShape.{u}.obj j ⟶ familyShape.obj j := (emptyShape.desc familyShape).app _
  have kE (F : NUpleSimplicialSpace.{u} 3) := coherentNat.kanComplex_of_kanComplex (F := F) hE
  have kD (F : NUpleSimplicialSpace.{u} 3) := coherentNat.kanComplex_of_kanComplex (F := F) hD
  have := hE a.2
  have := hD a.2
  have := hq a.2
  let m : hoPullback (coherentNat.postcomp (emptyShape.obj j) q) (coherentNat.precomp i D) ⟶
    D.obj a.2 := hoPullback.snd _ _ ≫ coherentNat.evalAt a.2 (topCell j)
  let v : (SSet.stdSimplex.obj a.1.1.unop : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  have w : liftData q i ≫ m = coherentNat.evalAt a.2 (topCell j) ≫ q.app a.2 :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hoPullback.lift_snd _)).trans
      (coherentNat.postcomp_evalAt q a.2 (topCell j)))
  refine liftSpace.isWeakEquivalence_ofStrict q hE hD i _ _ _ (emptyShape.eq_of_coherentNat _ _)
    (strictFibres.curry_cells_postcomp q a) (isWeakEquivalence_evalAt_topCell hE j) (γ := m)
    (y := (constantCells q a).app _ v) ((isWeakEquivalence_hoPullback_snd_of_isIso _ _).comp
      (isWeakEquivalence_evalAt_topCell hD j)) w ?_ ?_
  · refine (congrArg ((liftData q i ≫ m).app _) (coherentNat.precomp_ofNatTrans _ _)).trans ?_
    rw [w]
    exact congrArg ((q.app a.2).app _) (coherentNat.evalAt_ofNatTrans _ _ _)
  · have e : coherentNat.curry (strictFibres.cells q a) ≫ coherentNat.evalAt a.2 (topCell j) =
        lift (SSet.const v) (𝟙 _) ≫ mapOver.ev (constantCells q a) (q.app a.2) := by
      refine (coherentNat.curry_evalAt _ _ _).trans ?_
      ext l x
      change (E.map (𝟙 a.2)).app l _ = _
      rw [E.map_id]
      rfl
    exact (congrArg (IsHomotopyPullback · _ _ _) e).mpr (isHomotopyPullback_ev _ _)

/-- **Families of 2-endomorphisms are families over the constant ones**, up to homotopy, if `q` is a
weak equivalence where one of the first two directions is trivial. -/
theorem isWeakEquivalence_toLooseFibres (hE : ∀ k, SSet.KanComplex (E.obj k))
    (hD : ∀ k, SSet.KanComplex (D.obj k)) (h : ∀ k : Fin 3 → SimplexCategory,
      k 0 = ⦋0⦌ ∨ k 1 = ⦋0⦌ → IsWeakEquivalence (q.app (op k)))
    (a : E.core.Elements × (Fin 3 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((toLooseFibres q).app a) := by
  let j := (a.2.unop, a.1.1.unop)
  have hfst {F : NUpleSimplicialSpace.{u} 3} (hF : ∀ k, SSet.KanComplex (F.obj k)) :
      IsWeakEquivalence (coherentNat.precomp
        (fst ((loopedCell ⋙ discreteCells).obj j.1) (familyParam.obj j)) F) :=
    HigherFusion.coherentNat.isWeakEquivalence_precomp _ (fun _ =>
      FurtherNotions.HomotopyFunctionComplex.isWeakEquivalence_fst_stdSimplex _ _) hF
  exact isWeakEquivalence_liftSpace_restrict_part q hE hD _ ((hfst hE).of_comp_left
    ((congrArg IsWeakEquivalence (coherentNat.precomp_postcomp _ q)).mpr
      ((isWeakEquivalence_postcomp_looped hE hD q h j.1).comp (hfst hD))))
    (isWeakEquivalence_of_isIso _) _ ((Category.comp_id _).trans (Category.id_comp _).symm)
      (precomp_id_apply _ _ _)

/-- **2-endomorphisms are strict fibres.**  Let `q` be a levelwise Kan fibration of Kan complexes
that is a weak equivalence where one of the first two directions is trivial.  Then the
2-endomorphisms of the objects of `E` over the identities of their images are the strict fibres of
`q` over the constant cells, naturally in the simplices of the space of objects. -/
theorem areWeaklyEquivalent_strictFibres (hE : ∀ k, SSet.KanComplex (E.obj k))
    (hD : ∀ k, SSet.KanComplex (D.obj k)) (hq : ∀ k, Fibration (q.app k))
    (h : ∀ k : Fin 3 → SimplexCategory, k 0 = ⦋0⦌ ∨ k 1 = ⦋0⦌ → IsWeakEquivalence (q.app (op k))) :
    CobordismProgram.AreWeaklyEquivalent (strictFibres q)
      (Functor.uncurry.obj (twoEndomorphismFamilies q)) :=
  (congrArg (CobordismProgram.AreWeaklyEquivalent _) (Functor.uncurry_obj_curry_obj _)).mpr
    (.trans _ _ _ (.rel _ _ ⟨_, strictFibres.isWeakEquivalence_toLooseFibres q hE hD hq⟩)
      (.symm _ _ (.rel _ _ ⟨_, isWeakEquivalence_toLooseFibres q hE hD h⟩)))

end Supplements

end
