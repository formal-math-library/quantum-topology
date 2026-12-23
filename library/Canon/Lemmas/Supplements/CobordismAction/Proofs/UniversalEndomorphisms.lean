import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Diagrams.FirstObject
import Canon.Lemmas.CobordismGeneral.Localisation.SmallUniverse
import Canon.Lemmas.Supplements.CobordismAction.CellEndomorphisms
import Canon.Lemmas.Supplements.CobordismAction.LiftBaseChange
import Canon.Lemmas.Supplements.CobordismAction.Proofs.SegalFamilies

/-!
# The 2-endomorphisms of the universal family of spaces

The pointed spaces are the points of the universal family of spaces.  The 2-endomorphisms of a base
point, over the point, are the 2-endomorphisms of this object of the universal family, over its
space, naturally in the chains of pointed spaces.

## Main definition

* `Supplements.familyEndomorphisms`

## Main result

* `Supplements.isWeakEquivalence_familyEndomorphisms`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open CobordismGeneral.FirstVertex (firstObject)
open HigherBord HigherCat HigherFusion

noncomputable section

namespace Supplements

/-- A transformation of functors of pairs as a transformation of functors to functors. -/
def curryHom {A B A' C D : Type*} [Category* A] [Category* B] [Category* A'] [Category* C]
    [Category* D] {F : A ⥤ B} {P : B ⥤ C ⥤ D} {G : A ⥤ A'} {Q : A' × C ⥤ D}
    (τ : F.prod (𝟭 C) ⋙ Functor.uncurry.obj P ⟶ G.prod (𝟭 C) ⋙ Q) :
    F ⋙ P ⟶ G ⋙ Functor.curry.obj Q where
  app a :=
    { app c := τ.app (a, c)
      naturality c c' g := by simpa using τ.naturality (Prod.mkHom (𝟙 a) g) }
  naturality a a' f := NatTrans.ext (funext fun c => by
    simpa using τ.naturality (Prod.mkHom f (𝟙 c)))

/-- Constant diagrams of pointed spaces are diagrams of Kan complexes. -/
theorem kanComplex_constUple (X : PointedSpace) (K) : SSet.KanComplex ((constUple.{1} X).obj K) :=
  have := X.kanComplex
  CobordismGeneral.Localisation.kanComplex_ulift X.space

/-- The parameters in a simplex do not change the 2-endomorphisms of a base point. -/
theorem isWeakEquivalence_parameterEndomorphisms (X : PointedSpace) (K : Fin 3 → SimplexCategory)
    (l : SimplexCategory) : IsWeakEquivalence (parameterEndomorphisms X K l) := by
  have h (Y : SSet.{1}) : IsWeakEquivalence (fst Y (SSet.stdSimplex.obj l)) :=
    FurtherNotions.HomotopyFunctionComplex.isWeakEquivalence_fst_stdSimplex Y l.len
  exact isWeakEquivalence_liftSpace_restrict _ _ _ _ (kanComplex_constUple X)
    (fun _ => kanComplex_stdSimplex_zero) (fun _ => h _) (fun _ => h _) _ _ _


variable {U V : SSet.{1}} {q : U ⟶ V} (u : universalFamily ⟶ U)
  (v : nerve (AsSmall.{1} KanSpace) ⟶ V) (h : u ≫ q = homotopyColimit.toNerve _ ≫ v)

/-- The 2-endomorphisms of the first base point of a chain are natural in the chain. -/
theorem cellEndomorphisms_naturality {x x' : (nerve PointedSpace).Elements} (f : x ⟶ x')
    {K K' : (Fin 3 → SimplexCategory)ᵒᵖ} (γ : K ⟶ K') (hz) : cellEndomorphisms u v h x.2 K.unop ≫
    liftSpace.restrict ((Functor.const _).map q)
      (loopedFamilyShape.map (Prod.mkHom γ.unop f.1.unop))
      (familyShape.map (Prod.mkHom γ.unop f.1.unop)) (familyParam.map (Prod.mkHom γ.unop f.1.unop))
        (loopedFamilyShape.ι.naturality _).symm (familyShape.param.naturality _).symm hz =
    (pointEndomorphisms.{1}.map ((firstObject PointedSpace).map f)).app K ≫
      (pointEndomorphisms.{1}.obj _).map γ ≫ cellEndomorphisms u v h x'.2 K'.unop := by
  obtain ⟨l, c⟩ := x
  obtain ⟨l', c'⟩ := x'
  obtain ⟨(θ : l ⟶ l'), hθ⟩ := f
  change (nerve _).map θ c = c' at hθ
  subst hθ
  have e : (firstObject PointedSpace).map (X := ⟨l, c⟩) (Y := ⟨l', (nerve PointedSpace).map θ c⟩)
      ⟨θ, rfl⟩ = c.map (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0))) := Category.comp_id _
  have e' := congrArg (fun t => (pointEndomorphisms.{1}.map t).app K) e.symm
  exact (cellEndomorphisms_restrict u v h c γ.unop θ.unop hz).trans (congrArg (· ≫ _) e')

/-- The 2-endomorphisms of the base points of pointed spaces as 2-endomorphisms of the family `U` of
spaces, with the multi-indices. -/
def familyCellEndomorphisms :
    (firstObject PointedSpace).prod (𝟭 _) ⋙ Functor.uncurry.obj pointEndomorphisms.{1} ⟶
      (CategoryOfElements.map (pointedSpaces ≫ u)).prod (𝟭 _) ⋙
        familyCells ((Functor.const _).obj U) ⋙
          lifts ((Functor.const _).map q) loopedFamilyShape.ι familyShape.param where
  app a := cellEndomorphisms u v h a.1.2 a.2.unop
  naturality _ _ f := (Category.assoc _ _ _).trans (cellEndomorphisms_naturality u v h f.1 f.2
    (((CategoryOfElements.map (pointedSpaces ≫ u)).prod (𝟭 _) ⋙
      familyCells ((Functor.const _).obj U)).map f).2).symm

/-- The 2-endomorphisms of the base points of pointed spaces, as 2-endomorphisms of the family `U`
of spaces. -/
def familyEndomorphisms : firstObject PointedSpace ⋙ pointEndomorphisms.{1} ⟶
    endomorphismFamilies (E := (Functor.const _).obj U) (pointedSpaces ≫ u)
      ((Functor.const _).map q) :=
  curryHom (familyCellEndomorphisms u v h)

/-- A pointed space without its base point, in a larger universe. -/
abbrev spaceOf (X : PointedSpace) : AsSmall.{1} KanSpace :=
  AsSmall.up.obj (PointedSpace.forget.obj X)

/-- The points of one space in the family `U`. -/
theorem cellUple_mk₀ (X : PointedSpace) : cellUple u (ComposableArrows.mk₀ X) =
    fst _ _ ≫ (Functor.const _).map (homotopyColimit.ι _ (spaceOf X) ≫ u) := by
  refine NatTrans.ext (funext fun K => ?_)
  exact (congrArg (· ≫ u) (homotopyColimit.cell_zero _ (spaceOf X))).trans (Category.assoc _ _ _)

/-- One space as a point of `V`. -/
theorem chainUple_mk₀ (X : PointedSpace) : chainUple v (ComposableArrows.mk₀ X) =
    fst _ _ ≫ (Functor.const _).map (SSet.const (ComposableArrows.mk₀ (spaceOf X)) ≫ v) := by
  refine NatTrans.ext (funext fun K => ?_)
  have e : snd Δ[0] Δ[0] = fst (Δ[0] : SSet.{1}) Δ[0] := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  let σ : (nerve (AsSmall.{1} KanSpace)) _⦋0⦌ := ComposableArrows.mk₀ (spaceOf X)
  have e' : SSet.yonedaEquiv.symm σ = SSet.const σ := SSet.yonedaEquiv_symm_zero _
  exact congrArg₂ (fun s t => s ≫ t ≫ v) e e'

/-- The 2-endomorphisms of a base point are those of the object that it is in the family `U`. -/
theorem isWeakEquivalence_cellEndomorphisms_mk₀ (hU : SSet.KanComplex U) (hV : SSet.KanComplex V)
    (sq : ∀ X : AsSmall.{1} KanSpace, IsHomotopyPullback (homotopyColimit.ι _ X ≫ u)
      (SSet.stdSimplex.isTerminalObj₀.from _) q (SSet.const (ComposableArrows.mk₀ X) ≫ v))
    (X : PointedSpace) (K : Fin 3 → SimplexCategory) :
    IsWeakEquivalence (cellEndomorphisms u v h (ComposableArrows.mk₀ X) K) := by
  refine (isWeakEquivalence_parameterEndomorphisms X K ⦋0⦌).comp ?_
  have hm : toPointUple (constUple.{1} X) ≫
      (Functor.const _).map (SSet.const (ComposableArrows.mk₀ (spaceOf X)) ≫ v) =
        (Functor.const _).map (homotopyColimit.ι _ (spaceOf X) ≫ u) ≫ (Functor.const _).map q :=
    NatTrans.ext (funext fun K => (sq (spaceOf X)).w.symm)
  have hm' : (fst _ _ ≫ (Functor.const _).map (homotopyColimit.ι _ (spaceOf X) ≫ u)) ≫
      (Functor.const _).map q = toPointUple _ ▷ (Functor.const _).obj Δ[0] ≫ fst _ _ ≫
        (Functor.const _).map (SSet.const (ComposableArrows.mk₀ (spaceOf X)) ≫ v) := by
    rw [← cellUple_mk₀, ← chainUple_mk₀]
    exact cellUple_comp u v h _
  have z₁ := cellUple_mk₀ u X ▸ withParameter_baseObject u (ComposableArrows.mk₀ X)
  have z₂ := coherentNat.withParameter_fst
    (𝟙 ((Functor.const (Fin 3 → SimplexCategory)ᵒᵖ).obj Δ[0]))
    ((Functor.const _).map (homotopyColimit.ι _ (spaceOf X) ≫ u)) ▸ z₁
  refine (congrArg IsWeakEquivalence ((liftSpace.withParameter_congr (cellUple_mk₀ u X)
    (chainUple_mk₀ v X) _ hm' _ _ rfl _ z₁).trans
      (liftSpace.withParameter_fst _ _ hm hm' _ z₂ _))).mpr ?_
  exact isWeakEquivalence_liftSpace_of_isHomotopyPullback hm (kanComplex_constUple X)
    (fun _ => kanComplex_stdSimplex_zero) (fun _ => hU) (fun _ => hV) (fun _ => sq (spaceOf X))
    (loopedFamilyShape.ι.app (K, ⦋0⦌)) (familyShape.param.app (K, ⦋0⦌)) _

/-- **The 2-endomorphisms of base points are those of the points of the family `U`.** -/
theorem isWeakEquivalence_familyEndomorphisms (hU : SSet.KanComplex U) (hV : SSet.KanComplex V)
    (sq : ∀ X : AsSmall.{1} KanSpace, IsHomotopyPullback (homotopyColimit.ι _ X ≫ u)
      (SSet.stdSimplex.isTerminalObj₀.from _) q (SSet.const (ComposableArrows.mk₀ X) ≫ v))
    (x : (nerve PointedSpace).Elements) (K : (Fin 3 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (((familyEndomorphisms u v h).app x).app K) := by
  have hv (c : ComposableArrows PointedSpace 0) :
      IsWeakEquivalence (((familyEndomorphisms u v h).app ⟨op ⦋0⦌, c⟩).app K) := by
    obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective c
    exact isWeakEquivalence_cellEndomorphisms_mk₀ u v h hU hV sq X K.unop
  obtain ⟨l, (c : ComposableArrows PointedSpace l.unop.len)⟩ := x
  let f := CategoryOfElements.homMk (F := nerve PointedSpace) ⟨l, c⟩
    ⟨op ⦋0⦌, (nerve _).map (SimplexCategory.const ⦋0⦌ l.unop 0).op c⟩ _ rfl
  have hc : IsIso (c.map (homOfLE (Fin.zero_le (0 : Fin (l.unop.len + 1))))) := by
    rw [Subsingleton.elim (homOfLE _) (𝟙 (0 : Fin (l.unop.len + 1))), c.map_id]
    infer_instance
  have hf : IsIso ((firstObject PointedSpace).map f) := 
    IsIso.comp_isIso' hc (eqToIso rfl).isIso_hom
  have e := NatTrans.congr_app ((familyEndomorphisms u v h).naturality f) K
  refine .of_comp_right (isWeakEquivalence_twoEndomorphismFamilies_map ((Functor.const _).map q)
    (fun _ => hU) (fun _ => hV) ((CategoryOfElements.map (pointedSpaces ≫ u)).map f) K) ?_
  refine (congrArg IsWeakEquivalence e).mp ?_
  exact (isWeakEquivalence_of_isIso ((pointEndomorphisms.{1}.map
    ((firstObject PointedSpace).map f)).app K)).comp (hv _)

end Supplements

end
