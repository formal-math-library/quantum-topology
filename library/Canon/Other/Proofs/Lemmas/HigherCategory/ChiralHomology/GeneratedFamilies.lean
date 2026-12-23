import Canon.Other.Proofs.HigherCategory.Morita.Category
import Canon.Other.Proofs.HigherCategory.Quasicategory.HigherMonoidal
import Canon.Other.Proofs.HigherCategory.SegalSpace.IteratedDelooping
import Canon.Other.Proofs.HigherCategory.SegalSpace.Truncation
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.FamilyValue
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.ObjectFamily

/-!
# The delooped classifying diagram among the composite algebras

The classifying diagram of a symmetric monoidal quasicategory at `⟨m⟩ ∧ ⟨k⟩` maps to the composite
algebras at `(⟨m⟩, k)`: a value at `k` gives the family of its images along the maps into `k`.

## Main definitions

* `Canon.SymmetricMonoidalQuasicategory.deloopedClassifying`
* `Canon.SymmetricMonoidalQuasicategory.generatedFamilies`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

namespace Canon

open MultiSimplex

namespace SymmetricMonoidalQuasicategory

variable (S : SymmetricMonoidalQuasicategory.{u}) (n : ℕ)

/-- The pair `(⟨m⟩ ∧ ⟨k⟩, [l])` of `(⟨m⟩, k, [l])`. -/
noncomputable def deloopPair :
    SegalGamma × (MultiSimplex (n + 1))ᵒᵖ ⥤ SegalGamma × (MultiSimplex (1 + 0))ᵒᵖ :=
  Functor.prod'
    ((𝟭 SegalGamma).prod ((firstIndices n).op ⋙ SegalGamma.ofSimplices n) ⋙ SegalGamma.smash)
    (CategoryTheory.Prod.snd _ _ ⋙ (innerProj n 1).op)

/-- The classifying diagram at `(⟨m⟩ ∧ ⟨k⟩, [l])`. -/
noncomputable def deloopedClassifying : GammaSpace.{u} (n + 1) :=
  deloopPair n ⋙ classifyingGamma (m := 0) (CategoryTheory.Prod.fst _ _ ⋙ S.diagram)

variable {S n} {m m' : SegalGamma} {v v' : MultiSimplex (n + 1)} {q q' : SimplexCategory}

/-- The values of a simplex of the delooped classifying diagram. -/
noncomputable def deloopedValue (x : ((S.deloopedClassifying n).obj (m, op v)).obj (op q)) :
    SSet.uliftFunctor.{u, 0}.obj (familyParameters v q) ⟶
      ((S.gridDiagram n).obj m).obj (op ((firstIndices n).obj v)) :=
  familyValue (l := v (Fin.last n)) x.1

/-- The values follow the maps. -/
theorem deloopedValue_map (f : m ⟶ m') (g : v' ⟶ v) (h : q' ⟶ q)
    (x : ((S.deloopedClassifying n).obj (m, op v)).obj (op q)) :
    deloopedValue (((S.deloopedClassifying n).map
        ((f, g.op) : ((m, op v) : SegalGamma × _) ⟶ (m', op v'))).app (op q')
        (((S.deloopedClassifying n).obj (m, op v)).map h.op x)) =
      SSet.uliftFunctor.map (SSet.stdSimplex.map (g (Fin.last n)) ⊗ₘ SSet.stdSimplex.map h) ≫
        deloopedValue x ≫ S.diagram.map (SegalGamma.smash.map
          ((f, (SegalGamma.ofSimplices n).map ((firstIndices n).map g).op) :
            ((m, _) : SegalGamma × SegalGamma) ⟶ (m', _))) := by
  let G := S.diagram.map (SegalGamma.smash.map
    ((f, (SegalGamma.ofSimplices n).map ((firstIndices n).map g).op) :
      ((m, _) : SegalGamma × SegalGamma) ⟶ (m', _)))
  let X := S.diagram.obj (SegalGamma.smash.obj
    (m, (SegalGamma.ofSimplices n).obj (op ((firstIndices n).obj v))))
  let P := MonoidalClosed.pre (SSet.stdSimplex.{u}.map (g (Fin.last n)))
  have hval : (((S.deloopedClassifying n).map
        ((f, g.op) : ((m, op v) : SegalGamma × _) ⟶ (m', op v'))).app (op q')
        (((S.deloopedClassifying n).obj (m, op v)).map h.op x)).1 =
      ((ihom (SSet.stdSimplex.obj (v' (Fin.last n)))).map G).app (op q')
        ((P.app X).app (op q')
          (((ihom (SSet.stdSimplex.obj (v (Fin.last n)))).obj X).map h.op x.1)) := by
    rfl
  show familyValue (l := v' (Fin.last n)) _ = _
  refine (congrArg (familyValue (l := v' (Fin.last n))) hval).trans ?_
  refine (familyValue_ihom_map _ G).trans ?_
  refine (congrArg (· ≫ G) ((familyValue_pre _ _).trans
    (congrArg (_ ≫ ·) (familyValue_map x.1 h)))).trans ?_
  rfl

/-- The values at a constant parameter go to equivalences. -/
theorem isEquivalenceEdge_deloopedValue
    (x : ((S.deloopedClassifying n).obj (m, op v)).obj (op q))
    (b : (familyParameters v q) _⦋1⦌)
    (hb : ∃ a, b.1 = (SSet.stdSimplex.obj _).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((deloopedValue x).app (op ⦋1⦌) ⟨b⟩)) := by
  obtain ⟨a, ha⟩ := hb
  let A := SSet.stdSimplex.{u}.obj (v (Fin.last n))
  let X := ((S.gridDiagram n).obj m).obj (op ((firstIndices n).obj v))
  let E : (ihom A).obj X ⟶ X :=
    lift (SSet.const (SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv a))) (𝟙 _) ≫
      (ihom.ev A).app X
  refine SSet.isEquivalenceEdge_of_edge_eq ?_
    (SSet.isEquivalenceEdge_mk'_app (x.2 (SSet.stdSimplex.objEquiv b.2)) E)
  show E.app _ (((ihom A).obj X).map (SSet.stdSimplex.objEquiv b.2).op x.1) =
    (familyValue (l := v (Fin.last n)) x.1).app (op ⦋1⦌) ⟨b⟩
  have hy : ((ihom A).obj X).map (SSet.stdSimplex.objEquiv b.2).op x.1 =
      (SSet.yonedaEquiv.symm x.1).app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv b.2)) := by
    rw [SSet.yonedaEquiv_symm_app_objEquiv_symm]
    rfl
  rw [hy]
  show _ = (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm x.1)).app (op ⦋1⦌)
    (SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv b.1),
      SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv b.2))
  rw [MonoidalClosed.uncurry_eq, ha]
  rfl

/-- The family of composite algebras generated by a simplex of the delooped classifying
diagram. -/
noncomputable def generatedFamily (x : ((S.deloopedClassifying n).obj (m, op v)).obj (op q)) :
    ((S.moritaGamma n).obj (m, op v)).obj (op q) :=
  ⟨NerveSection.spread (F := (S.gridDiagram n).obj m) (𝟙 _) (deloopedValue x),
    isMoritaFamily_spread (fun _ ↦ S.isQuasicategory _) _ _ (isEquivalenceEdge_deloopedValue x)⟩

/-- Generated families follow the maps. -/
theorem generatedFamily_map (f : m ⟶ m') (g : v' ⟶ v) (h : q' ⟶ q)
    (x : ((S.deloopedClassifying n).obj (m, op v)).obj (op q)) :
    (generatedFamily (((S.deloopedClassifying n).map
        ((f, g.op) : ((m, op v) : SegalGamma × _) ⟶ (m', op v'))).app (op q')
        (((S.deloopedClassifying n).obj (m, op v)).map h.op x))).1 =
      (generatedFamily x).1.transport ((S.gridDiagram n).map f) g h := by
  have ht := NerveSection.transport_spread (F := (S.gridDiagram n).obj m)
    (F' := (S.gridDiagram n).obj m') (𝟙 ((firstIndices n).obj v)) (deloopedValue x)
    ((S.gridDiagram n).map f) g h
  refine Eq.trans ?_ ht.symm
  show NerveSection.spread (F := (S.gridDiagram n).obj m') (𝟙 _) (deloopedValue _) = _
  rw [deloopedValue_map]
  refine NerveSection.ext (funext fun l ↦ funext fun y ↦ ?_)
  let e := NerveSection.endMap (show ComposableArrows _ l.unop.len from y.1)
  let w : ((S.gridDiagram n).obj m).obj (op ((firstIndices n).obj v)) |>.obj l :=
    (SSet.uliftFunctor.map (SSet.stdSimplex.map (g (Fin.last n)) ⊗ₘ SSet.stdSimplex.map h) ≫
      deloopedValue x).app l ⟨y.2⟩
  have hs : SegalGamma.smash.map ((f, (SegalGamma.ofSimplices n).map ((firstIndices n).map g).op) :
        ((m, _) : SegalGamma × SegalGamma) ⟶ (m', _)) ≫
      SegalGamma.smash.map ((𝟙 m', (SegalGamma.ofSimplices n).map (e ≫ 𝟙 _).op) :
        ((m', _) : SegalGamma × SegalGamma) ⟶ (m', _)) =
      SegalGamma.smash.map ((f, 𝟙 _) : ((m, _) : SegalGamma × SegalGamma) ⟶ (m', _)) ≫
      SegalGamma.smash.map ((𝟙 m', (SegalGamma.ofSimplices n).map
        (e ≫ (firstIndices n).map g ≫ 𝟙 _).op) :
        ((m', _) : SegalGamma × SegalGamma) ⟶ (m', _)) := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    refine congrArg SegalGamma.smash.map (Prod.ext rfl ?_)
    show _ ≫ _ = 𝟙 _ ≫ _
    rw [Category.id_comp, Category.comp_id, Category.comp_id, ← CategoryTheory.Functor.map_comp,
      op_comp]
  have hS := congrArg (fun a ↦ (S.diagram.map a).app l w) hs
  simp only [CategoryTheory.Functor.map_comp] at hS
  refine Eq.trans ?_ (hS.trans ?_)
  · rfl
  · exact congrArg (fun a ↦ (S.diagram.map (SegalGamma.smash.map ((𝟙 m',
      (SegalGamma.ofSimplices n).map (e ≫ (firstIndices n).map g ≫ 𝟙 _).op) :
        ((m', _) : SegalGamma × SegalGamma) ⟶ (m', _)))).app l
        ((S.diagram.map (SegalGamma.smash.map ((f, a) :
          ((m, _) : SegalGamma × SegalGamma) ⟶ (m', _)))).app l w))
      ((SegalGamma.ofSimplices n).map_id _).symm

variable (S n) in
/-- The map from the delooped classifying diagram to the composite algebras. -/
noncomputable def generatedFamilies : S.deloopedClassifying n ⟶ S.moritaGamma n where
  app p :=
    { app := fun q ↦ ↾fun x ↦ generatedFamily (m := p.1) (v := p.2.unop) (q := q.unop) x
      naturality := fun q q' h ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext (by
        refine Eq.trans ?_ (generatedFamily_map (𝟙 p.1) (𝟙 p.2.unop) h.unop x)
        exact congrArg (fun a ↦ (generatedFamily a).1) (ConcreteCategory.congr_hom
          (NatTrans.congr_app ((S.deloopedClassifying n).map_id p) q')
            (((S.deloopedClassifying n).obj p).map h x)).symm) }
  naturality p p' g := by
    refine NatTrans.ext (funext fun q ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_)
    refine Eq.trans ?_ (generatedFamily_map g.1 g.2.unop (𝟙 q.unop) x)
    have hx : x = ((S.deloopedClassifying n).obj p).map (𝟙 q.unop).op x :=
      by rw [op_id, CategoryTheory.Functor.map_id]; rfl
    exact congrArg (fun a ↦ (generatedFamily (m := p'.1) (v := p'.2.unop) (q := q.unop) a).1)
      (congrArg (((S.deloopedClassifying n).map g).app q) hx)

end SymmetricMonoidalQuasicategory

end Canon
