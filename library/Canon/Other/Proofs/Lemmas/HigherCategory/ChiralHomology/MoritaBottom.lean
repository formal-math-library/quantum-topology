import Canon.Other.Proofs.HigherCategory.Morita.Category
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.Lifting
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# Composite algebras pushed along maps of finite pointed sets

A family over a simplex of composite algebras at `(⟨m⟩, k)` gives a section over the nerve of
the category of maps into `k`, vertices of the simplex and maps out of `⟨m⟩`: at the last vertex
of a chain it is the value of the family pushed along the map out of `⟨m⟩`. It is natural in all
three variables.

## Main definitions

* `Canon.NerveSection.pushAlong`
* `Canon.Bordism.bottomSection`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

noncomputable section

namespace Canon

/-- A section of a restricted diagram, pushed along a natural transformation to a section of the
diagram. -/
def NerveSection.pushAlong {D I J : Type} [SmallCategory D] [SmallCategory I] [SmallCategory J]
    {G : D ⥤ J} {K : J ⥤ I} {F : I ⥤ SSet.{u}} (s : NerveSection (nerveMap G) (K ⋙ F))
    {G' : D ⥤ I} (η : G ⋙ K ⟶ G') : NerveSection (nerveMap G') F where
  app σ := (F.map (η.app σ.right)).app _ (s.app σ)
  compat {d d'} g σ := by
    refine (Eq.trans ?_ (congrArg ((F.map (η.app σ.right)).app d') (s.compat g σ))).trans
      (NatTrans.naturality_apply (F.map (η.app σ.right)) g (s.app σ))
    have h := η.naturality
      (σ.map (homOfLE (Fin.le_last (g.unop.toOrderHom (Fin.last d'.unop.len)))))
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp _ _) d') _).symm.trans
      ((congrArg (fun u ↦ (F.map u).app d' _) ?_).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp _ _) d') _))
    exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans
      (h.symm.trans (congrArg (fun u ↦ K.map u ≫ _) (Category.id_comp _).symm))

namespace MultiSimplex

variable {n : ℕ}

/-- The identification of a multi-simplex with the first indices of its extension by `[0]`. -/
def toFirstSnoc (k : MultiSimplex n) : k ⟶ (firstIndices n).obj ((snocZero n).obj k) :=
  fun i ↦ eqToHom (snocZero_obj_castSucc k i).symm

theorem toFirstSnoc_naturality {k k' : MultiSimplex n} (g : k' ⟶ k) :
    g ≫ toFirstSnoc k = toFirstSnoc k' ≫ (firstIndices n).map ((snocZero n).map g) := by
  funext i
  have h := Functor.congr_hom (show snocZero n ⋙ Pi.eval _ i.castSucc =
      Pi.eval (fun _ : Fin n ↦ SimplexCategory) i by
    rw [snocZero, Functor.pi'_eval, Fin.lastCases_castSucc]) g
  simp only [Functor.comp_map, Pi.eval_map] at h
  change g i ≫ eqToHom _ = eqToHom _ ≫ (snocZero n).map g i.castSucc
  rw [h]
  erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rfl

end MultiSimplex

namespace Bordism

variable {n : ℕ} {S : SymmetricMonoidalQuasicategory.{u}} {m m' : SegalGamma}
  {k k' : MultiSimplex n} {a a' : SimplexCategory}

/-- The maps into a multi-simplex together with the vertices of a simplex. -/
abbrev Bottom (k : MultiSimplex n) (a : SimplexCategory) : Type := (Over k)ᵒᵖ × Fin (a.len + 1)

/-- The chains of maps into `k` and vertices of a simplex as parameters of composite algebras at
`(k, [0])`. -/
def toMoritaDomain (k : MultiSimplex n) (a : SimplexCategory) :
    nerve (Bottom k a) ⟶ moritaDomain ((MultiSimplex.snocZero n).obj k) a :=
  lift (nerveMap (CategoryTheory.Prod.fst _ _ ⋙ (Over.map (MultiSimplex.toFirstSnoc k)).op))
    (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))
      (nerveMap (CategoryTheory.Prod.snd _ _ ⋙ (ULift.orderIso.symm.monotone).functor) ≫
        (SSet.stdSimplex.isoNerve a.len).inv))

/-- The finite pointed set over a map into `k` and a map out of `⟨m⟩`: their smash product. -/
def bottomIndex (m : SegalGamma) (k : MultiSimplex n) (a : SimplexCategory) :
    Bottom k a × Under m ⥤ SegalGamma :=
  (CategoryTheory.Prod.snd _ _ ⋙ Under.forget m).prod'
    (CategoryTheory.Prod.fst _ _ ⋙ CategoryTheory.Prod.fst _ _ ⋙ (Over.forget k).op ⋙
      SegalGamma.ofSimplices n) ⋙
    SegalGamma.smash

/-- The maps out of `⟨m⟩`, smashed with the indices of the maps into `k`. -/
def toBottomIndex (m : SegalGamma) (k : MultiSimplex n) (a : SimplexCategory) :
    (CategoryTheory.Prod.fst _ _ ⋙ CategoryTheory.Prod.fst _ _ ⋙ (Over.forget k).op) ⋙
      ((Functor.const _).obj m).prod' (SegalGamma.ofSimplices n) ⋙ SegalGamma.smash ⟶
      bottomIndex m k a where
  app z := SegalGamma.smash.map ((z.2.hom, 𝟙 _) : (_, _) ⟶ (_, _))
  naturality z z' f := by
    refine (SegalGamma.smash.map_comp _ _).symm.trans
      ((congrArg SegalGamma.smash.map ?_).trans (SegalGamma.smash.map_comp _ _))
    refine Prod.ext ?_ ?_
    · exact (Category.id_comp _).trans (Under.w f.2).symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- A family of composite algebras at `(⟨m⟩, k)`, pushed along the maps out of `⟨m⟩`. -/
def bottomSection
    (x : NerveSection (moritaProjection ((MultiSimplex.snocZero n).obj k) a)
      ((S.gridDiagram n).obj m)) :
    NerveSection (nerveMap (bottomIndex m k a)) S.diagram :=
  NerveSection.pushAlong (K := ((Functor.const _).obj m).prod' (SegalGamma.ofSimplices n) ⋙
      SegalGamma.smash) (F := S.diagram)
    (G := CategoryTheory.Prod.fst _ _ ⋙ CategoryTheory.Prod.fst _ _ ⋙ (Over.forget k).op)
    (x.pullback (nerveMap (CategoryTheory.Prod.fst _ (Under m)) ≫ toMoritaDomain k a))
    (toBottomIndex m k a)

/-- The effect on the bottom of maps of finite pointed sets, indices and simplices. -/
def bottomMap (φ : m ⟶ m') (g : k' ⟶ k) (δ : a' ⟶ a) :
    Bottom k' a' × Under m' ⥤ Bottom k a × Under m :=
  ((Over.map g).op.prod δ.toOrderHom.monotone.functor).prod (Under.map φ)

/-- Pushing a family forward is natural in all variables. -/
theorem bottomSection_transport
    (x : NerveSection (moritaProjection ((MultiSimplex.snocZero n).obj k) a)
      ((S.gridDiagram n).obj m))
    (φ : m ⟶ m') (g : k' ⟶ k) (δ : a' ⟶ a) {d : SimplexCategoryᵒᵖ}
    (σ : (nerve (Bottom k' a' × Under m')).obj d) :
    HEq ((bottomSection (x.transport ((S.gridDiagram n).map φ)
        ((MultiSimplex.snocZero n).map g) δ)).app σ)
      ((bottomSection x).app ((nerveMap (bottomMap φ g δ)).app d σ)) := by
  have key : ∀ y z : (moritaDomain ((MultiSimplex.snocZero n).obj k) a).obj d, y = z →
      ∀ {Y : SegalGamma} (h : m' ⟶ Y), HEq
        ((S.diagram.map (SegalGamma.smash.map ((h, 𝟙 _) :
            (m', (SegalGamma.ofSimplices n).obj
              (NerveSection.chain (moritaProjection _ a) y).right) ⟶ (Y, _)))).app d
          ((((S.gridDiagram n).map φ).app _).app d (x.app y)))
        ((S.diagram.map (SegalGamma.smash.map ((φ ≫ h, 𝟙 _) :
            (m, (SegalGamma.ofSimplices n).obj
              (NerveSection.chain (moritaProjection _ a) z).right) ⟶ (Y, _)))).app d
          (x.app z)) := by
    rintro y _ rfl Y h
    refine heq_of_eq ((ConcreteCategory.congr_hom (NatTrans.congr_app
      (S.diagram.map_comp _ _) d) _).symm.trans ?_)
    refine congrArg (fun u ↦ (S.diagram.map u).app d _)
      ((SegalGamma.smash.map_comp _ _).symm.trans (congrArg SegalGamma.smash.map (Prod.ext rfl ?_)))
    exact (Category.comp_id _).trans ((SegalGamma.ofSimplices n).map_id _)
  dsimp only [bottomSection, NerveSection.pushAlong, NerveSection.transport, NerveSection.pullback,
    NerveSection.push]
  refine key ((moritaDomainMap ((MultiSimplex.snocZero n).map g) δ).app d
      ((toMoritaDomain k' a').app d (σ ⋙ CategoryTheory.Prod.fst _ _)))
    ((toMoritaDomain k a).app d ((σ ⋙ bottomMap φ g δ) ⋙ CategoryTheory.Prod.fst _ _)) ?_
    ((σ.right).2.hom)
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change σ ⋙ CategoryTheory.Prod.fst (Bottom k' a') (Under m') ⋙
        CategoryTheory.Prod.fst _ _ ⋙ (Over.map (MultiSimplex.toFirstSnoc k') ⋙
          Over.map ((MultiSimplex.firstIndices n).map ((MultiSimplex.snocZero n).map g))).op =
      σ ⋙ CategoryTheory.Prod.fst (Bottom k' a') (Under m') ⋙
        CategoryTheory.Prod.fst _ _ ⋙ (Over.map g ⋙ Over.map (MultiSimplex.toFirstSnoc k)).op
    rw [← Over.mapComp_eq, ← Over.mapComp_eq, MultiSimplex.toFirstSnoc_naturality g]
  · refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun _ ↦ ?_)))
    have : Subsingleton (Fin (((MultiSimplex.snocZero n).obj k (Fin.last n)).len + 1)) := by
      rw [MultiSimplex.snocZero_obj_last]
      exact inferInstanceAs (Subsingleton (Fin 1))
    exact Subsingleton.elim _ _
  · rfl


/-- The maps out of `⟨m⟩` restricted to the identity. -/
def bottomUnit (m : SegalGamma) (k : MultiSimplex n) (a : SimplexCategory) :
    Bottom k a ⥤ Bottom k a × Under m :=
  (𝟭 _).prod' ((Functor.const _).obj (Under.mk (𝟙 m)))

/-- Maps into the first indices of the extension by `[0]` are maps into the multi-simplex. -/
def ofFirstSnoc (k : MultiSimplex n) :
    (MultiSimplex.firstIndices n).obj ((MultiSimplex.snocZero n).obj k) ⟶ k :=
  fun i ↦ eqToHom (MultiSimplex.snocZero_obj_castSucc k i)

/-- The parameters of composite algebras at `(k, [0])` as chains at the bottom. -/
def ofMoritaDomain (k : MultiSimplex n) (a : SimplexCategory) :
    moritaDomain ((MultiSimplex.snocZero n).obj k) a ⟶ nerve (Bottom k a) where
  app d := ↾fun y ↦ (y.1 ⋙ (Over.map (ofFirstSnoc k)).op).prod'
    ((SSet.stdSimplex.asOrderHom y.2.2).monotone.functor)

theorem ofMoritaDomain_toMoritaDomain (k : MultiSimplex n) (a : SimplexCategory)
    {d : SimplexCategoryᵒᵖ} (σ : (nerve (Bottom k a)).obj d) :
    (ofMoritaDomain k a).app d ((toMoritaDomain k a).app d σ) = σ := by
  have h : MultiSimplex.toFirstSnoc k ≫ ofFirstSnoc k = 𝟙 k := funext fun i ↦ by
    show MultiSimplex.toFirstSnoc k i ≫ ofFirstSnoc k i = 𝟙 (k i)
    simp only [MultiSimplex.toFirstSnoc, ofFirstSnoc]
    erw [eqToHom_trans, eqToHom_refl]
  let τ : ComposableArrows (Bottom k a) d.unop.len := σ
  change ((τ ⋙ CategoryTheory.Prod.fst ((Over k)ᵒᵖ) (Fin (a.len + 1))) ⋙
      (Over.map (MultiSimplex.toFirstSnoc k) ⋙ Over.map (ofFirstSnoc k)).op).prod'
      (τ ⋙ CategoryTheory.Prod.snd ((Over k)ᵒᵖ) (Fin (a.len + 1))) = _
  rw [← Over.mapComp_eq, h, Over.mapId_eq]
  rfl

theorem toMoritaDomain_ofMoritaDomain (k : MultiSimplex n) (a : SimplexCategory)
    {d : SimplexCategoryᵒᵖ}
    (y : (moritaDomain ((MultiSimplex.snocZero n).obj k) a).obj d) :
    (toMoritaDomain k a).app d ((ofMoritaDomain k a).app d y) = y := by
  have h : ofFirstSnoc k ≫ MultiSimplex.toFirstSnoc k = 𝟙 _ := funext fun i ↦ by
    show ofFirstSnoc k i ≫ MultiSimplex.toFirstSnoc k i = 𝟙 _
    simp only [MultiSimplex.toFirstSnoc, ofFirstSnoc]
    erw [eqToHom_trans, eqToHom_refl]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · let τ : ComposableArrows (Over ((MultiSimplex.firstIndices n).obj
        ((MultiSimplex.snocZero n).obj k)))ᵒᵖ d.unop.len := y.1
    change τ ⋙ (Over.map (ofFirstSnoc k) ⋙ Over.map (MultiSimplex.toFirstSnoc k)).op = _
    rw [← Over.mapComp_eq, h, Over.mapId_eq]
    rfl
  · refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun _ ↦ ?_)))
    have : Subsingleton (Fin (((MultiSimplex.snocZero n).obj k (Fin.last n)).len + 1)) := by
      rw [MultiSimplex.snocZero_obj_last]
      exact inferInstanceAs (Subsingleton (Fin 1))
    exact Subsingleton.elim _ _
  · exact SSet.stdSimplex.ext _ _ fun _ ↦ rfl

/-- At the identity of `⟨m⟩` a family is not changed. -/
theorem bottomSection_app_unit
    (x : NerveSection (moritaProjection ((MultiSimplex.snocZero n).obj k) a)
      ((S.gridDiagram n).obj m)) {d : SimplexCategoryᵒᵖ} (σ : (nerve (Bottom k a)).obj d) :
    (bottomSection x).app ((nerveMap (bottomUnit m k a)).app d σ) =
      x.app ((toMoritaDomain k a).app d σ) :=
  (congrArg (fun u ↦ (S.diagram.map u).app d _) (SegalGamma.smash.map_id _)).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app (S.diagram.map_id _) d) _)

/-- Every section over the bottom at the identity of `⟨m⟩` is that of a family. -/
theorem exists_bottomSection
    (s : NerveSection (nerveMap (bottomUnit m k a ⋙ bottomIndex m k a)) S.diagram) :
    ∃ x : NerveSection (moritaProjection ((MultiSimplex.snocZero n).obj k) a)
        ((S.gridDiagram n).obj m),
      ∀ {d : SimplexCategoryᵒᵖ} (σ : (nerve (Bottom k a)).obj d),
        (bottomSection x).app ((nerveMap (bottomUnit m k a)).app d σ) = s.app σ := by
  let x : NerveSection (moritaProjection ((MultiSimplex.snocZero n).obj k) a)
      ((S.gridDiagram n).obj m) :=
    NerveSection.toComp (q := moritaProjection _ a)
      (G₀ := ((Functor.const _).obj m).prod' (SegalGamma.ofSimplices n) ⋙ SegalGamma.smash)
      (s.pullback (ofMoritaDomain k a))
  refine ⟨x, fun {d} σ ↦ (bottomSection_app_unit x σ).trans ?_⟩
  exact eq_of_heq (NerveSection.app_heq s (ofMoritaDomain_toMoritaDomain k a σ))

/-- A family is determined by its section at the identity of `⟨m⟩`. -/
theorem bottomSection_injective
    {x y : NerveSection (moritaProjection ((MultiSimplex.snocZero n).obj k) a)
      ((S.gridDiagram n).obj m)}
    (h : ∀ {d : SimplexCategoryᵒᵖ} (σ : (nerve (Bottom k a)).obj d),
      (bottomSection x).app ((nerveMap (bottomUnit m k a)).app d σ) =
        (bottomSection y).app ((nerveMap (bottomUnit m k a)).app d σ)) : x = y := by
  refine NerveSection.ext (funext fun d ↦ funext fun z ↦ ?_)
  have hz := toMoritaDomain_ofMoritaDomain k a z
  exact eq_of_heq ((NerveSection.app_heq x hz).symm.trans ((heq_of_eq
    ((bottomSection_app_unit x _).symm.trans ((h ((ofMoritaDomain k a).app d z)).trans
      (bottomSection_app_unit y _)))).trans (NerveSection.app_heq y hz)))

end Bordism

end Canon
