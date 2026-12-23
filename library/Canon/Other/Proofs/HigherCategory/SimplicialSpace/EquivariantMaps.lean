import Canon.Other.Proofs.HigherCategory.SimplicialSpace.SingularAction
import Canon.Other.Proofs.HigherCategory.SimplicialSpace.MappingSpace

/-!
# Equivariant maps and actions on mapping spaces

Actions are restricted along homomorphisms and act on mapping spaces by precomposition with the
inverse. The maps commuting with two actions form a simplicial set.
-/

open CategoryTheory Opposite MonoidalCategory

namespace Canon

namespace SingularAction

variable {G H : Type} [Monoid G] [TopologicalSpace G] [ContinuousMul G]
  [Monoid H] [TopologicalSpace H] [ContinuousMul H]

/-- Restriction of an action along a continuous monoid homomorphism.

-/
def comp {M : SSet.{0}} (A : SingularAction G M) (φ : H →* G) (hφ : Continuous φ) :
    SingularAction H M where
  smul _ g x := A.smul ((ContinuousMap.mk φ hφ).comp g) x
  one_smul _ x := by
    convert A.one_smul x
    ext s; simp
  mul_smul _ g h x := by
    rw [← A.mul_smul]; congr 1; ext s; simp
  map_smul _ _ f g x := A.map_smul f _ x

/-- The action by pointwise multiplication on the singular set of a space with a continuous action.

-/
noncomputable def ofMulAction (X : Type) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] :
    SingularAction G (TopCat.toSSet.obj (TopCat.of X)) where
  smul a g σ := (TopCat.toSSetObjEquiv _ a).symm
    ⟨fun s ↦ g s • TopCat.toSSetObjEquiv (TopCat.of X) a σ s,
      g.continuous.smul (TopCat.toSSetObjEquiv (TopCat.of X) a σ).continuous⟩
  one_smul a σ := (TopCat.toSSetObjEquiv _ a).symm_apply_eq.2
    (ContinuousMap.ext fun _ ↦ _root_.one_smul G _)
  mul_smul a g h σ := congrArg (TopCat.toSSetObjEquiv (TopCat.of X) a).symm
    (ContinuousMap.ext fun s ↦ by
      simp only [ContinuousMap.coe_mk, ContinuousMap.mul_apply, Equiv.apply_symm_apply]
      exact (smul_smul (g s) (h s) _).symm)
  map_smul _ _ _ _ _ := rfl

variable {M N : SSet.{0}}

/-- The simplicial set of equivariant maps: its `l`-simplices are the maps `M ⊗ Δ[l] ⟶ N`
commuting with the actions, the group acting trivially on `Δ[l]`.


-/
noncomputable def equivariantMaps (A : SingularAction G M) (B : SingularAction G N) : SSet.{0} where
  obj l := {φ : M ⊗ SSet.stdSimplex.obj l.unop ⟶ N // ∀ ⦃a : SimplexCategoryᵒᵖ⦄
    (g : C(TopologicalSimplex a.unop.len, G)) (x : M.obj a)
    (σ : (SSet.stdSimplex.{0}.obj l.unop).obj a),
    φ.app a (A.smul g x, σ) = B.smul g (φ.app a (x, σ))}
  map f := ↾fun φ ↦
    ⟨M ◁ SSet.stdSimplex.map f.unop ≫ φ.1, fun _ g x _ ↦ φ.2 g x _⟩
  map_id l := ConcreteCategory.hom_ext _ _ fun φ ↦ Subtype.ext <|
    (congrArg (M ◁ · ≫ φ.1) (SSet.stdSimplex.map_id _)).trans
      (by rw [whiskerLeft_id]; exact Category.id_comp _)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun φ ↦ Subtype.ext <|
    (congrArg (M ◁ · ≫ φ.1) (SSet.stdSimplex.map_comp g.unop f.unop)).trans
      (by rw [whiskerLeft_comp]; exact Category.assoc _ _ _)

end SingularAction

namespace DiagramAction

/-- Restriction of an action on a diagram along a continuous monoid homomorphism.

-/
def comp {G H : Type} [Monoid G] [TopologicalSpace G] [ContinuousMul G] [Monoid H]
    [TopologicalSpace H] [ContinuousMul H] {J : Type} [SmallCategory J] {P : J ⥤ SSet.{0}}
    (A : DiagramAction G P) (φ : H →* G) (hφ : Continuous φ) : DiagramAction H P where
  action j := (A.action j).comp φ hφ
  naturality _ _ u _ _ x := A.naturality u _ x

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {J : Type} [SmallCategory J] {P : J ⥤ SSet.{0}}

/-- The action on a mapping space induced by one on the source: `(g • F) x = F (g⁻¹ • x)`.


-/
noncomputable def onMapSpace (A : DiagramAction G P) (C : J ⥤ SSet.{0}) :
    SingularAction G (mapSpace P C) where
  smul l g φ :=
    { app := fun j ↦
        { app := fun a ↦ ↾fun p ↦ (φ.app j).app a ((A.action j).smul
            ((g⁻¹ : C(TopologicalSimplex l.unop.len, G)).comp
              (TopologicalSimplex.map (SSet.stdSimplex.objEquiv p.2))) p.1, p.2)
          naturality := fun a b f ↦ by
            ext ⟨x, σ⟩
            refine Eq.trans ?_ ((φ.app j).naturality_apply f _)
            refine congrArg ((φ.app j).app b) (Prod.ext ?_ rfl)
            refine Eq.trans ?_ ((A.action j).map_smul f _ _).symm
            show (A.action j).smul _ _ = (A.action j).smul _ _
            congr 1
            refine ContinuousMap.ext fun s ↦ congrArg (fun t ↦ (g t)⁻¹) ?_
            show TopologicalSimplex.map (f.unop ≫ SSet.stdSimplex.objEquiv σ) s = _
            rw [TopologicalSimplex.map_comp]; rfl }
      naturality := fun i j u ↦ by
        ext a ⟨x, σ⟩
        refine Eq.trans ?_ (congr_arg (fun (ψ : P.obj i ⊗ SSet.stdSimplex.obj l.unop ⟶ C.obj j) ↦
          ψ.app a ((A.action i).smul
          ((g⁻¹ : C(TopologicalSimplex l.unop.len, G)).comp
            (TopologicalSimplex.map (SSet.stdSimplex.objEquiv σ))) x, σ)) (φ.naturality u))
        exact congrArg ((φ.app j).app a) (Prod.ext (A.naturality u _ x).symm rfl) }
  one_smul l φ := by
    refine NatTrans.ext (funext fun j ↦ ?_)
    ext a ⟨x, σ⟩
    refine congrArg ((φ.app j).app a) (Prod.ext ?_ rfl)
    refine Eq.trans ?_ ((A.action j).one_smul x)
    show (A.action j).smul _ x = _
    congr 1
    ext s
    simp
  mul_smul l g h φ := by
    refine NatTrans.ext (funext fun j ↦ ?_)
    ext a ⟨x, σ⟩
    refine congrArg ((φ.app j).app a) (Prod.ext ?_ rfl)
    refine Eq.trans ?_ ((A.action j).mul_smul _ _ x)
    show (A.action j).smul _ x = _
    congr 1
    ext s
    simp
  map_smul l m f g φ := by
    refine NatTrans.ext (funext fun j ↦ ?_)
    ext a ⟨x, σ⟩
    refine congrArg ((φ.app j).app a) (Prod.ext ?_ rfl)
    show (A.action j).smul _ x = (A.action j).smul _ x
    congr 1
    refine ContinuousMap.ext fun s ↦ congrArg (fun t ↦ (g t)⁻¹) ?_
    show TopologicalSimplex.map (SSet.stdSimplex.objEquiv σ ≫ f.unop) s = _
    rw [TopologicalSimplex.map_comp]; rfl

end DiagramAction

end Canon
