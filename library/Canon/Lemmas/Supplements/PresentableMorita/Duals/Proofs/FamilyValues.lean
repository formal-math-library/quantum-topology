import Canon.Lemmas.Supplements.MoritaObjects.ChainStart
import Canon.Lemmas.Supplements.PresentableMorita.Duals.CellDiagram
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.ChainRows

/-!
# The diagrams of the arrows of a Morita category

The simplicial infinity-categories of algebras, with and without points, consist of the composite
and the lifted algebras of the shapes `(1, …, 1, k)`.  An algebra corresponds to the one that has
its diagram.

## Main results

* `Supplements.valueDiagram_cellsChainsIso`
* `Supplements.PointedMorita.exists_family_iso_diagrams`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherCat.Bridge InfinityCat
open AdditionalLemmas.InfinityTwo (homValue)
open AdditionalLemmas.SegalCompletion (classifyingFunctor)
open CobordismLurie.AnyUniverse (cellsFunctor)

noncomputable section

namespace Supplements

variable {n : ℕ}

/-- The first member of a chain in a member of a family. -/
def firstValue {𝒜 : (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
    (a : (Fin n → SimplexCategory)ᵒᵖ × SimplexCategoryᵒᵖ)
    (z : ((Functor.uncurry.obj (𝒜 ⋙ classifyingFunctor)).obj a) _⦋0⦌) : (𝒜.obj a.1) _⦋0⦌ :=
  homValue (K := SSet.stdSimplex.obj a.2.unop) (X := 𝒜.obj a.1) z.1 (𝟙 (op ⦋0⦌))
    (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ a.2.unop 0))

/-- Equal shapes. -/
theorem firstValue_eqToHom {𝒜 : (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
    {a a' : (Fin n → SimplexCategory)ᵒᵖ × SimplexCategoryᵒᵖ} (h : a = a')
    (z : ((Functor.uncurry.obj (𝒜 ⋙ classifyingFunctor)).obj a) _⦋0⦌) :
    firstValue a' (((Functor.uncurry.obj (𝒜 ⋙ classifyingFunctor)).map (eqToHom h)).app _ z) =
      (𝒜.map (eqToHom (congrArg Prod.fst h))).app _ (firstValue a z) := by
  subst h
  rw [eqToHom_refl, eqToHom_refl, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rfl

/-- The shape of the cells. -/
theorem op_initFunctor_cellIndex (k : SimplexCategory) :
    op ((initFunctor n).obj ((cellIndexFunctor n (n + 1)).obj (k, ⦋0⦌))) =
      op ((lastShape n).obj k) :=
  congrArg (fun F => op (F.obj (k, ⦋0⦌))) (cellIndexFunctor_comp_initFunctor n)

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}}
  {Q : ∀ I : Fin n → SimplexCategory,
    (NDelta.over.{u} I ⟶ (deltaPower q n (1 : ℕ) : SSet.{u})) → Prop}

/-- The diagram of an algebra in the first power. -/
def valueDiagram {I : Fin n → SimplexCategory}
    (y : (predAlg (deltaPower.proj q n (1 : ℕ)) Q I : SSet.{u}) _⦋0⦌) : NDelta.over.{u} I ⟶ V :=
  (homVertexEquiv _ _).symm y.1 ≫ (deltaPower q n (1 : ℕ)).ι ≫ fst _ _ ≫
    SSet.evalAt _ (nerveEquiv.symm (Under.mk (𝟙 _)))

variable (st : PredStable (deltaPower.proj q n (1 : ℕ)) Q)

/-- Equal shapes have equal diagrams. -/
theorem valueDiagram_eqToHom {I J : Fin n → SimplexCategory} (e : op I = op J)
    (y : (predAlg (deltaPower.proj q n (1 : ℕ)) Q I : SSet.{u}) _⦋0⦌) :
    valueDiagram (((restrAlgFunctor st).map (eqToHom e)).app _ y) =
      NDelta.overMap (eqToHom (op_injective e).symm) ≫ valueDiagram y := by
  obtain rfl := op_injective e
  rw [eqToHom_refl, eqToHom_refl, CategoryTheory.Functor.map_id, NDelta.overMap_id,
    Category.id_comp]
  rfl

/-- The first member of a chain of diagrams, in other values. -/
theorem symm_evalAt_map {A O X Y : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ V) (a : A _⦋0⦌)
    (z : ((ihom A).obj ((ihom O).obj X)) _⦋0⦌) :
    (homVertexEquiv O V).symm ((SSet.evalAt _ a ≫ (ihom O).map g).app _
      (((ihom A).map ((ihom O).map f)).app _ z)) =
        (homVertexEquiv O X).symm ((SSet.evalAt _ a).app _ z) ≫ f ≫ g := by
  have h₁ : (SSet.evalAt _ a).app _ (((ihom A).map ((ihom O).map f)).app _ z) =
      ((ihom O).map f).app _ ((SSet.evalAt _ a).app _ z) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (map_comp_evalAt ((ihom O).map f) a) (op ⦋0⦌)) z
  rw [NatTrans.comp_app_apply, h₁, homVertexEquiv_symm_ihom_map, homVertexEquiv_symm_ihom_map,
    Category.assoc]

/-- The diagram of the first member of a chain. -/
theorem valueDiagram_firstValue (K : Fin (n + 1) → SimplexCategory)
    (z : ((predUple st).obj (op K)) _⦋0⦌) :
    valueDiagram (Q := Q) (firstValue (𝒜 := restrAlgFunctor st)
      (op ((initFunctor n).obj K), op (K (Fin.last n))) z) =
        cellDiagram (V := V) ((((algAmbient n).map (deltaPower q n (1 : ℕ)).ι).app (op K)).app _
          (((predUpleIncl st).app (op K)).app _ z)) :=
  (symm_evalAt_map (deltaPower q n (1 : ℕ)).ι (fst _ _ ≫ SSet.evalAt V
    (nerveEquiv.symm (Under.mk (𝟙 _)))) (SSet.stdSimplex.objEquiv.symm
      (SimplexCategory.const ⦋0⦌ _ 0)) (((predUpleIncl st).app (op K)).app _ z)).symm

/-- **The algebra that a cell corresponds to** has the diagram of the cell. -/
theorem valueDiagram_cellsChainsIso {Y : NUpleSimplicialSpace.{u} (n + 1)} (b : Y ≅ predUple st)
    {ι : Y ⟶ (gammaAmbient V n).obj (1 : ℕ)}
    (hι : b.hom ≫ predUpleIncl st ≫ (algAmbient n).map (deltaPower q n (1 : ℕ)).ι = ι) {k : ℕ}
    (x : lastFamily Y _⦋k⦌ _⦋0⦌) :
    valueDiagram (Q := Q) (((pointsOfChainsIso (cellsChainsIso (b ≪≫ predUpleIso st))).hom.app
      (op ⦋k⦌)).app (op ⦋0⦌) x) =
        NDelta.overMap (eqToHom (op_injective (op_initFunctor_cellIndex ⦋k⦌)).symm) ≫
          cellDiagram (V := V) ((ι.app
            (op ((cellIndexFunctor n (n + 1)).obj (⦋k⦌, ⦋0⦌)))).app _ x) := by
  let K := (cellIndexFunctor n (n + 1)).obj (⦋k⦌, ⦋0⦌)
  let z : ((predUple st).obj (op K)) _⦋0⦌ := (b.hom.app (op K)).app _ x
  have h : ((op ((initFunctor n).obj K), op (K (Fin.last n))) :
      (Fin n → SimplexCategory)ᵒᵖ × SimplexCategoryᵒᵖ) = (op ((lastShape n).obj ⦋k⦌), op ⦋0⦌) :=
    Prod.ext (op_initFunctor_cellIndex ⦋k⦌)
      (congrArg (fun F => op (F.obj (⦋k⦌, ⦋0⦌))) (cellIndexFunctor_comp_eval_last n))
  have e : (cellShapesIso n).hom.app (op ⦋k⦌, op ⦋0⦌) = eqToHom h := by
    rw [cellShapesIso, eqToIso.hom, eqToHom_app]
    rfl
  have e₁ : ((pointsOfChainsIso (cellsChainsIso (b ≪≫ predUpleIso st))).hom.app
      (op ⦋k⦌)).app (op ⦋0⦌) x = firstValue (𝒜 := restrAlgFunctor st)
        (op ((lastShape n).obj ⦋k⦌), op ⦋0⦌) (((Functor.uncurry.obj (restrAlgFunctor st ⋙
          classifyingFunctor)).map ((cellShapesIso n).hom.app (op ⦋k⦌, op ⦋0⦌))).app _ z) :=
    congrArg₂ (homValue (K := SSet.stdSimplex.obj ⦋0⦌)
        (X := (restrAlgFunctor st).obj (op ((lastShape n).obj ⦋k⦌)))
        (((Functor.uncurry.obj (restrAlgFunctor st ⋙ classifyingFunctor)).map
          ((cellShapesIso n).hom.app (op ⦋k⦌, op ⦋0⦌))).app (op ⦋0⦌) z).1)
      (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
      (congrArg SSet.stdSimplex.objEquiv.symm (Subsingleton.elim _ _))
  have e₂ := e₁.trans ((congrArg (fun t :
      ((op ((initFunctor n).obj K), op (K (Fin.last n))) :
        (Fin n → SimplexCategory)ᵒᵖ × SimplexCategoryᵒᵖ) ⟶ (op ((lastShape n).obj ⦋k⦌), op ⦋0⦌) =>
    firstValue (𝒜 := restrAlgFunctor st)
    (op ((lastShape n).obj ⦋k⦌), op ⦋0⦌) (((Functor.uncurry.obj (restrAlgFunctor st ⋙
      classifyingFunctor)).map t).app (op ⦋0⦌) z)) e).trans
        (firstValue_eqToHom (𝒜 := restrAlgFunctor st) h z))
  refine (congrArg (valueDiagram (Q := Q)) e₂).trans ?_
  refine (valueDiagram_eqToHom st (op_initFunctor_cellIndex ⦋k⦌) _).trans
    (congrArg (NDelta.overMap _ ≫ ·) ((valueDiagram_firstValue st K z).trans ?_))
  rw [← hι]
  rfl

namespace PointedMorita

variable {W : SSet.{u}} {w : W ⟶ V} (P : PointedMorita q w n) (h : IsPointing q w) (hn : 1 ≤ n)

include h hn

/-- **The simplicial infinity-categories of algebras with and without points** are the lifted and
the composite algebras of the shapes `(1, …, 1, k)`, and cells correspond to algebras with the same
diagrams. -/
theorem exists_family_iso_diagrams :
    ∃ (α : lastFamily (P.pointed.obj (1 : ℕ)) ≅
        (lastShape n).op ⋙ h.isMonoidalFibration.liftedFamily hn (1 : ℕ))
      (β : lastFamily (P.plain.obj (1 : ℕ)) ≅
        (lastShape n).op ⋙ h.isMonoidalFibration.compositeFamily hn (1 : ℕ)),
      α.hom ≫ Functor.whiskerLeft _ (h.isMonoidalFibration.forgetFamily hn (1 : ℕ)) =
        Functor.whiskerRight ((cellsFunctor n).map (P.forget.app (1 : ℕ))) pointsOf ≫ β.hom ∧
      (∀ (k : ℕ) (x : lastFamily (P.pointed.obj (1 : ℕ)) _⦋k⦌ _⦋0⦌),
        valueDiagram ((α.hom.app (op ⦋k⦌)).app (op ⦋0⦌) x) =
          NDelta.overMap (eqToHom (op_injective (op_initFunctor_cellIndex ⦋k⦌)).symm) ≫
            cellDiagram (((P.pointedι.app (1 : ℕ)).app
              (op ((cellIndexFunctor n (n + 1)).obj (⦋k⦌, ⦋0⦌)))).app _ x)) ∧
      (∀ (k : ℕ) (x : lastFamily (P.plain.obj (1 : ℕ)) _⦋k⦌ _⦋0⦌),
        valueDiagram ((β.hom.app (op ⦋k⦌)).app (op ⦋0⦌) x) =
          NDelta.overMap (eqToHom (op_injective (op_initFunctor_cellIndex ⦋k⦌)).symm) ≫
            cellDiagram (((P.plainι.app (1 : ℕ)).app
              (op ((cellIndexFunctor n (n + 1)).obj (⦋k⦌, ⦋0⦌)))).app _ x)) ∧
      ∃ b : P.plain.obj (1 : ℕ) ≅ (h.isMonoidalFibration.algebras hn).obj (1 : ℕ),
        β = pointsOfChainsIso (cellsChainsIso (b ≪≫ predUpleIso _)) := by
  let h' := h.isMonoidalFibration
  have hV := h'.isAlgGammaEmbedding_algebrasIncl hn
  obtain ⟨a, ha⟩ := exists_natIso_of_range_eq P.pointedι (h'.liftedIncl hn)
    (fun k K => (P.isEmbedding_pointedι k K.unop).1)
    (fun k K => (h'.mono_and_range_liftedIncl k hn K.unop).1) fun k K =>
      (P.range_pointedι h k K.unop).trans (h'.mono_and_range_liftedIncl k hn K.unop).2.symm
  obtain ⟨b, hb⟩ := exists_natIso_of_range_eq P.plainι (h'.algebrasIncl hn)
    (fun k K => (P.isEmbedding_plainι k K.unop).1) (fun k K => (hV k K.unop).1) fun k K =>
      (P.isEmbedding_plainι k K.unop).2.trans (hV k K.unop).2.symm
  have : ∀ k, Mono ((h'.algebrasIncl hn).app k) := fun k =>
    @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ fun K => (hV k K.unop).1
  have := NatTrans.mono_of_mono_app (h'.algebrasIncl hn)
  have hab : a.hom ≫ h'.forget hn = P.forget ≫ b.hom := (cancel_mono (h'.algebrasIncl hn)).1 (by
    rw [Category.assoc, h'.forget_comp_algebrasIncl hn, reassoc_of% ha, Category.assoc, hb,
      P.forget_ι])
  exact ⟨pointsOfChainsIso (cellsChainsIso (a.app (1 : ℕ) ≪≫ predUpleIso _)),
    pointsOfChainsIso (cellsChainsIso (b.app (1 : ℕ) ≪≫ predUpleIso _)),
    pointsOfChainsIso_naturality (cellsChainsIso_naturality (CommSq.horiz_comp
      ⟨NatTrans.congr_app hab (1 : ℕ)⟩ ⟨h'.predUpleIso_naturality hn (1 : ℕ)⟩).w),
    fun k x => valueDiagram_cellsChainsIso _ (a.app (1 : ℕ)) (NatTrans.congr_app ha (1 : ℕ)) x,
    fun k x => valueDiagram_cellsChainsIso _ (b.app (1 : ℕ)) (NatTrans.congr_app hb (1 : ℕ)) x,
    b.app (1 : ℕ), rfl⟩

end PointedMorita

end Supplements

end
