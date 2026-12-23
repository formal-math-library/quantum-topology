import Canon.Lemmas.InfinityCat.CoherentStrictCoconeMaps
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.ShapeValuesSheaf
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.StrictCocone

/-!
# Maps out of the values of a diagram of spaces, as cocones

A map from the values of a diagram `G` of Kan complexes over a shape to a Kan complex `S` labels the
shape: a simplex gives a simplex of maps from the value at its first object to `S`. So it gives a
cocone with vertex `S` in the infinity-category of spaces, and the simplices of such maps give
simplices of cocones, naturally in the shape.

## Main definitions and results

* `SatakeTheory.AnimatedEquivalence.valuesToCocones G T`: the simplices of maps to `T`, as cocones.
* `SatakeTheory.AnimatedEquivalence.labellingOfMap κ`: the labelling of a map, with
  `SatakeTheory.AnimatedEquivalence.pre_valuesToCocones`, the maps out of its target.
-/

universe u

open CategoryTheory Simplicial Opposite SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory CoherentNerve InfinityCat SSet

noncomputable section

namespace SatakeTheory.AnimatedEquivalence

variable {A : Type} [Category.{u} A] {G : A ⥤ Kan.{u}}

/-- A simplex of maps out of the values over a shape, as maps of the values over its prism. -/
def prismLabelling (X : Over (nerve A)) {T : Kan.{u}} {m : SimplexCategory}
    (f : ((ihom (shapeValues G X)).obj T.obj).obj (op m)) :
    PointsLabelling G T (X.left ⊗ SSet.stdSimplex.obj m) where
  chain {d} z := X.hom.app d z.1
  chain_map θ z := NatTrans.naturality_apply X.hom θ z.1
  point {d} z :=
    { app := fun e φ => ↾fun g => f.app e ((SSet.stdSimplex.objEquiv z.2).op ≫ φ)
        (valueAt X z.1 φ g)
      naturality := fun {e e'} ψ φ => by
        refine ConcreteCategory.hom_ext _ _ fun g => ?_
        change f.app e' ((SSet.stdSimplex.objEquiv z.2).op ≫ φ ≫ ψ)
          (valueAt X z.1 (φ ≫ ψ) ((G.obj _).obj.map ψ g)) =
            T.obj.map ψ (f.app e ((SSet.stdSimplex.objEquiv z.2).op ≫ φ) (valueAt X z.1 φ g))
        rw [← map_valueAt]
        exact ConcreteCategory.congr_hom
          (f.naturality ψ ((SSet.stdSimplex.objEquiv z.2).op ≫ φ)) _ }
  map_point {d d'} θ z h := by
    refine Functor.functorHom_ext fun e φ => ConcreteCategory.hom_ext _ _ fun g => ?_
    change f.app e ((SSet.stdSimplex.objEquiv z.2).op ≫ θ ≫ φ) (valueAt X z.1 (θ ≫ φ) g) =
      f.app e ((SSet.stdSimplex.objEquiv z.2).op ≫ θ ≫ φ) (valueAt X (X.left.map θ z.1) φ
        ((G.map _).hom.app e g))
    exact congrArg _ (valueAt_map X z.1 θ φ h g).symm

variable (G) in
/-- A diagram of spaces on all chains of `A`. -/
def valueDiagram :
    SSet.uliftFunctor.{u + 1, u}.obj (nerve A) ⟶ SSet.infinityCategoryOfSpaces.{u} where
  app d := ↾fun s => (ofNerve Kan.{u}).app d ((s.down : ComposableArrows A _) ⋙ G)
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun s =>
    NatTrans.naturality_apply (ofNerve Kan.{u}) θ ((s.down : ComposableArrows A _) ⋙ G)

/-- Labellings with the same images of chains and the same points have the same cylinder. -/
theorem cylinder_congr {S : Kan.{u}} {K : SSet.{u}} (P P' : PointsLabelling G S K)
    (hc : ∀ {d : SimplexCategoryᵒᵖ} (x : K.obj d), P.chain x ⋙ G = P'.chain x ⋙ G)
    (hp : ∀ {d : SimplexCategoryᵒᵖ} (x : K.obj d),
      (⟨_, P.point x⟩ : Σ Q : Kan.{u}, (sHom Q S).obj d) = ⟨_, P'.point x⟩) :
    P.toStrictCocone.cylinder = P'.toStrictCocone.cylinder := by
  rw [PointsLabelling.cylinder_toStrictCocone, PointsLabelling.cylinder_toStrictCocone]
  exact congrArg (_ ≫ ·) (PointsLabelling.nerveMap_congr _ _ _ (fun x => hc _) fun x => hp _)

/-- The simplex of cocones of a simplex of maps out of the values over a shape. -/
def valuesPrism (X : Over (nerve A)) {T : Kan.{u}} {m : SimplexCategory}
    (f : ((ihom (shapeValues G X)).obj T.obj).obj (op m)) :
    (SSet.uliftFunctor.{u + 1, u}.obj X.left ⊗ SSet.stdSimplex.{u + 1}.obj m) ⊗ Δ[1] ⟶
      SSet.infinityCategoryOfSpaces.{u} :=
  StrictCocone.prismCylinder (p := shapeDiagram (valueDiagram G) X)
    (prismLabelling X f).toStrictCocone

variable (X X' : Over (nerve A)) {T : Kan.{u}} {m m' : SimplexCategory}
  (f : ((ihom (shapeValues G X)).obj T.obj).obj (op m))

theorem ι₀_valuesPrism : ι₀ ≫ valuesPrism X f = fst _ _ ≫ shapeDiagram (valueDiagram G) X :=
  StrictCocone.ι₀_prismCylinder (p := shapeDiagram (valueDiagram G) X) _

theorem ι₁_valuesPrism : ι₁ ≫ valuesPrism X f =
    snd _ _ ≫ SSet.stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (vertexOf T) :=
  (StrictCocone.ι₁_prismCylinder (p := shapeDiagram (valueDiagram G) X) _).trans
    (congrArg (snd _ _ ≫ ·) (comp_const _ _).symm)

/-- The simplices of cocones are natural in the simplex. -/
theorem whiskerLeft_valuesPrism (θ : m' ⟶ m) :
    (SSet.uliftFunctor.{u + 1, u}.obj X.left ◁ SSet.stdSimplex.map θ) ▷ Δ[1] ≫ valuesPrism X f =
      valuesPrism X (((ihom (shapeValues G X)).obj T.obj).map θ.op f) := by
  change _ ≫ StrictCocone.lowerPrism X.left m ▷ Δ[1] ≫
    (prismLabelling X f).toStrictCocone.cylinder = _
  rw [← comp_whiskerRight_assoc, StrictCocone.lowerPrism_natural, comp_whiskerRight_assoc,
    StrictCocone.cylinder_comap, PointsLabelling.comap_toStrictCocone]
  exact congrArg (_ ≫ ·) (cylinder_congr _ _ (fun _ => rfl) fun _ => rfl)

variable {X X'} in
/-- The simplices of cocones are natural in the shape. -/
theorem whiskerRight_valuesPrism (g : X' ⟶ X) :
    (SSet.uliftFunctor.{u + 1, u}.map g.left ▷ SSet.stdSimplex.obj m) ▷ Δ[1] ≫ valuesPrism X f =
      valuesPrism X' (((MonoidalClosed.pre ((shapeValuesFunctor G).map g)).app T.obj).app _ f) := by
  change _ ≫ StrictCocone.lowerPrism X.left m ▷ Δ[1] ≫
    (prismLabelling X f).toStrictCocone.cylinder = _
  refine Eq.trans (show _ = StrictCocone.lowerPrism X'.left m ▷ Δ[1] ≫
    SSet.uliftFunctor.{u + 1, u}.map (g.left ▷ SSet.stdSimplex.obj m) ▷ Δ[1] ≫
      (prismLabelling X f).toStrictCocone.cylinder from rfl) ?_
  rw [StrictCocone.cylinder_comap, PointsLabelling.comap_toStrictCocone]
  have hg : ∀ {d : SimplexCategoryᵒᵖ} (x : X'.left.obj d),
      X'.hom.app d x = X.hom.app d (g.left.app d x) := fun {d} x =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w g) d) x).symm
  refine congrArg (_ ≫ ·) (cylinder_congr _ _
    (fun z => congrArg (fun s : ComposableArrows A _ => s ⋙ G) (hg z.1).symm) fun {d} z => ?_)
  have key : ∀ (s : ComposableArrows A d.unop.len) (hs : s = X.hom.app d (g.left.app d z.1))
      (w : (sHom (G.obj (s.obj 0)) T).obj d),
      (∀ (e : SimplexCategoryᵒᵖ) (φ : d ⟶ e) (a : (G.obj (s.obj 0)).obj.obj e),
        Functor.HomObj.app w e φ a = Functor.HomObj.app f e ((SSet.stdSimplex.objEquiv z.2).op ≫ φ)
          ⟨(X.left.map φ (g.left.app d z.1), ⟨φ.unop.toOrderHom.monotone.functor ⋙ s,
            (G.map (s.map (homOfLE (Fin.zero_le (φ.unop.toOrderHom 0))))).hom.app e a⟩),
            hs ▸ (NatTrans.naturality_apply X.hom φ _).symm⟩) →
      (⟨_, (prismLabelling X f).point ((g.left ▷ SSet.stdSimplex.obj m).app d z)⟩ :
        Σ Q : Kan.{u}, (sHom Q T).obj d) = ⟨_, w⟩ := by
    rintro _ rfl w hw
    exact congrArg (Sigma.mk _) (Functor.functorHom_ext fun e φ =>
      ConcreteCategory.hom_ext _ _ fun a => (hw e φ a).symm)
  refine key _ (hg z.1) _ fun e φ a => (pre_app_app _ f _ _).trans (congrArg _ ?_)
  refine shapeValues_ext ?_ rfl
  exact NatTrans.naturality_apply g.left φ z.1

variable (G T) in
/-- The map from maps out of the values to cocones, on a shape. -/
def valuesToCoconesApp :
    SSet.uliftFunctor.{u + 1, u}.obj ((ihom (shapeValues G X)).obj T.obj) ⟶
      sliceOver (SSet.const (vertexOf T) : (Δ[0] : SSet.{u + 1}) ⟶ infinityCategoryOfSpaces.{u})
        (shapeDiagram (valueDiagram G) X) where
  app m := ↾fun f => SSet.yonedaEquiv (sliceOver.hom (valuesPrism X (m := m.unop) f.down)
    (SSet.stdSimplex.isTerminalObj₀.from _) (ι₀_valuesPrism _ _) (ι₁_valuesPrism _ _))
  naturality m m' φ := ConcreteCategory.hom_ext _ _ fun f => by
    refine Eq.trans ?_ (SSet.yonedaEquiv_naturality φ.unop (sliceOver.hom
      (valuesPrism X (m := m.unop) f.down) _ (ι₀_valuesPrism _ _) (ι₁_valuesPrism _ _))).symm
    refine congrArg SSet.yonedaEquiv ((sliceOver.comp_hom _ _ _ _ _).trans ?_).symm
    exact sliceOver_hom_congr (whiskerLeft_valuesPrism X f.down φ.unop)

variable (G T) in
/-- The natural map from maps out of the values to cocones with vertex `T`. -/
def valuesToCocones :
    mapsFunctor G T ⋙ SSet.uliftFunctor.{u + 1, u} ⟶ sliceFamily (valueDiagram G) (vertexOf T) where
  app X := valuesToCoconesApp G X.unop T
  naturality X X' g := SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun f => by
    refine (congrArg SSet.yonedaEquiv ((sliceOver.hom_restrict
      (q := shapeDiagram (valueDiagram G) X.unop) _
      (shapeDiagram_comp (valueDiagram G) g.unop) _ _ _ _).trans
      (sliceOver_hom_congr (whiskerRight_valuesPrism f.down g.unop)))).symm.trans
        (SSet.yonedaEquiv_comp _ _)

variable {X} {S : Kan.{u}} (κ : shapeValues G X ⟶ S.obj)

/-- The labelling of a shape by a map out of its values. -/
def labellingOfMap : PointsLabelling G S X.left where
  chain {d} x := X.hom.app d x
  chain_map θ x := NatTrans.naturality_apply X.hom θ x
  point {d} x :=
    { app := fun e φ => ↾fun g => κ.app e (valueAt X x φ g)
      naturality := fun {e e'} ψ φ => by
        refine ConcreteCategory.hom_ext _ _ fun g => ?_
        refine Eq.trans ?_ (NatTrans.naturality_apply κ ψ (valueAt X x φ g))
        exact congrArg (κ.app e') (map_valueAt X x φ ψ g).symm }
  map_point {d d'} θ x h := by
    refine Functor.functorHom_ext fun e φ => ConcreteCategory.hom_ext _ _ fun g => ?_
    exact congrArg (κ.app e) (valueAt_map X x θ φ h g).symm

/-- The simplices of maps out of the target of a map out of the values, as cocones. -/
theorem valuesPrism_pre (f : (sHom S T).obj (op m)) :
    valuesPrism X (((MonoidalClosed.pre κ).app T.obj).app _ f) =
      StrictCocone.prismCylinder (p := shapeDiagram (valueDiagram G) X)
        (StrictCocone.postcompPrism (p := shapeDiagram (valueDiagram G) X)
          (labellingOfMap κ).toStrictCocone f) := by
  refine congrArg StrictCocone.prismCylinder (StrictCocone.ext_app fun e σ j d s => ?_)
  refine Eq.trans ?_ (sComp_assoc _ _ _).symm
  refine congrArg (sComp _) ?_
  refine Functor.functorHom_ext fun e φ => ConcreteCategory.hom_ext _ _ fun g => ?_
  exact pre_app_app κ f _ _

/-- The maps out of the target of a map out of the values give the cocones of its labelling. -/
theorem pre_valuesToCocones :
    SSet.uliftFunctor.{u + 1, u}.map ((MonoidalClosed.pre κ).app T.obj) ≫ valuesToCoconesApp G X T =
      postcompFibre (p := shapeDiagram (valueDiagram G) X) (labellingOfMap κ).toStrictCocone T := by
  refine Limits.pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine Eq.trans ?_ (Limits.pullback.lift_fst _ _ _).symm
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun f => ?_)
  refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
  refine Eq.trans (congrArg SSet.yonedaEquiv (Limits.pullback.lift_fst _ _ _)) ?_
  refine altSlice.obj_ext ?_ (comp_const _ _)
  have hid : (SSet.yonedaEquiv (n := n.unop)).symm
      (SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.{u + 1}.obj n.unop))) = 𝟙 _ :=
    Equiv.symm_apply_apply _ _
  refine Eq.trans ?_ (valuesPrism_pre κ (m := n.unop) f.down)
  refine Eq.trans ?_ (Category.id_comp _)
  refine congrArg (· ≫ _) ?_
  refine Eq.trans (congrArg (fun g => MonoidalCategoryStruct.whiskerRight
    (MonoidalCategoryStruct.whiskerLeft _ g) _) hid) ?_
  rw [MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight]

end SatakeTheory.AnimatedEquivalence

end
