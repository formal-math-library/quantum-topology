import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.ChoiceShape
import Canon.Other.Proofs.HigherCategory.FactorizationHomology.BordismPieces
import Canon.Other.Proofs.Lemmas.HigherCategory.EquivalenceEdge

/-!
# Choices of composite algebras over framed bordisms

Given values on the pieces of framed bordisms over boxes, natural in the bordism, a choice over a
family of bordisms is a family of composite algebras together with a section over boxes and the
bottom which is the given values on the boxes, the family pushed along maps of finite pointed sets
at the bottom, and sends the arrow from a box to the bottom to an equivalence. Choices restrict
strictly, so they form a Gamma-space with maps to framed bordisms and to composite algebras.

## Main definitions

* `Canon.Bordism.PieceValues`
* `Canon.Bordism.PreChoice`
* `Canon.Bordism.choices`, `Canon.Bordism.choices.forget`, `Canon.Bordism.choices.toMorita`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

noncomputable section

namespace Canon.Bordism

variable (n : ℕ) (S : SymmetricMonoidalQuasicategory.{u})

/-- Values on the pieces of framed bordisms over boxes, united along maps of finite pointed sets,
natural in the bordism. -/
structure PieceValues where
  /-- The values over one family of bordisms. -/
  value : ∀ {m : SegalGamma} {k : MultiSimplex n} {a : SimplexCategory}
    (b : StructuredFamily (framingStructure n) m.card (fun i ↦ (k i).len) a),
    NerveSection (nerveMap (boxesIndex m k b.family.intervals)) S.diagram
  /-- The values over a reindexed family are the values at the transported boxes. -/
  value_reindex : ∀ {m m' : SegalGamma} {k k' : MultiSimplex n} {a a' : SimplexCategory}
    (b : StructuredFamily (framingStructure n) m.card (fun i ↦ (k i).len) a) (φ : m ⟶ m')
    (g : k' ⟶ k) (δ : a' ⟶ a)
    (b' : StructuredFamily (framingStructure n) m'.card (fun i ↦ (k' i).len) a')
    (hb : b' = b.reindex φ.toFun (fun i ↦ (g i).toOrderHom) δ) {d : SimplexCategoryᵒᵖ}
    (σ : (nerve (FamilyBoxes k' b'.family.intervals × Under m')).obj d),
    HEq ((value b').app σ) ((value b).app ((nerveMap (boxesMap φ g δ
      (congrArg (fun b ↦ b.family.intervals) hb))).app d σ))

variable {n S} {m m' m'' : SegalGamma} {k k' k'' : MultiSimplex n} {a a' a'' : SimplexCategory}

/-- A section over boxes and bottom relating the values on the pieces of a family of bordisms
to a family of algebras by equivalences. -/
@[ext]
structure PreChoice (V : PieceValues n S)
    (b : StructuredFamily (framingStructure n) m.card (fun i ↦ (k i).len) a) where
  /-- The family of algebras. -/
  toFamily : NerveSection (moritaProjection ((MultiSimplex.snocZero n).obj k) a)
    ((S.gridDiagram n).obj m)
  /-- The section over boxes and bottom. -/
  toSection : NerveSection (nerveMap (choiceIndex m k b.family.intervals)) S.diagram
  app_boxes : ∀ {d : SimplexCategoryᵒᵖ}
    (σ : (nerve (FamilyBoxes k b.family.intervals × Under m)).obj d),
    HEq (toSection.app ((nerveMap (boxesIncl m k b.family.intervals)).app d σ))
      ((V.value b).app σ)
  app_bottom : ∀ {d : SimplexCategoryᵒᵖ} (σ : (nerve (Bottom k a × Under m)).obj d),
    HEq (toSection.app ((nerveMap (bottomIncl m k b.family.intervals)).app d σ))
      ((bottomSection toFamily).app σ)
  isEquivalenceEdge_unit : ∀ (c : FamilyBoxes k b.family.intervals) (h : Under m),
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (toSection.app (m := op ⦋1⦌) (unitEdge c h)))

namespace PreChoice

variable {V : PieceValues n S}
  {b : StructuredFamily (framingStructure n) m.card (fun i ↦ (k i).len) a}

/-- The shapes of a reindexed family map to those of the family. -/
abbrev mapOfEq (φ : m ⟶ m') (g : k' ⟶ k) (δ : a' ⟶ a)
    {b' : StructuredFamily (framingStructure n) m'.card (fun i ↦ (k' i).len) a'}
    (hb : b' = b.reindex φ.toFun (fun i ↦ (g i).toOrderHom) δ) :
    ChoiceShape m' k' b'.family.intervals ⥤ ChoiceShape m k b.family.intervals :=
  shapeMap φ g δ (congrArg (fun b ↦ b.family.intervals) hb)

/-- A choice over a family restricts to the families reindexed from it. -/
def reindex (P : PreChoice V b) (φ : m ⟶ m') (g : k' ⟶ k) (δ : a' ⟶ a)
    (b' : StructuredFamily (framingStructure n) m'.card (fun i ↦ (k' i).len) a')
    (hb : b' = b.reindex φ.toFun (fun i ↦ (g i).toOrderHom) δ) : PreChoice V b' where
  toFamily := P.toFamily.transport ((S.gridDiagram n).map φ) ((MultiSimplex.snocZero n).map g) δ
  toSection := P.toSection.restrictAlong (mapOfEq φ g δ hb) (shapeMap_choiceIndex φ g δ _)
  app_boxes {d} σ :=
    ((P.toSection.restrictAlong_app (mapOfEq φ g δ hb) _ _).trans
      (P.app_boxes ((nerveMap (boxesMap φ g δ _)).app d σ))).trans
      (V.value_reindex b φ g δ b' hb σ).symm
  app_bottom {d} σ :=
    ((P.toSection.restrictAlong_app (mapOfEq φ g δ hb) _ _).trans
      (P.app_bottom ((nerveMap (bottomMap φ g δ)).app d σ))).trans
      (bottomSection_transport P.toFamily φ g δ σ).symm
  isEquivalenceEdge_unit c h := by
    have key : ∀ {x y : (nerve (ChoiceShape m k b.family.intervals)).obj (op ⦋1⦌)}, x = y →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (P.toSection.app (m := op ⦋1⦌) y)) →
        ∀ (Z : SegalGamma) (z : (S.diagram.obj Z) _⦋1⦌),
          Z = (NerveSection.chain (nerveMap (choiceIndex m k b.family.intervals)) x).right →
          HEq z (P.toSection.app x) → SSet.IsEquivalenceEdge_o (SSet.Edge.mk' z) := by
      rintro x _ rfl hy Z z rfl hz
      cases hz
      exact hy
    refine key ?_ (P.isEquivalenceEdge_unit ((FamilyBoxes.transport g δ
      (congrArg (fun b ↦ b.family.intervals) hb)).obj c) ((Under.map φ).obj h)) _ _ rfl
      (P.toSection.restrictAlong_app (mapOfEq φ g δ hb) _ _)
    exact unitEdge_shapeMap φ g δ _ c h

theorem ext_of_app {P Q : PreChoice V b} (hx : P.toFamily = Q.toFamily)
    (hE : ∀ {d : SimplexCategoryᵒᵖ} (σ : (nerve (ChoiceShape m k b.family.intervals)).obj d),
      HEq (P.toSection.app σ) (Q.toSection.app σ)) : P = Q :=
  PreChoice.ext hx (NerveSection.ext (funext fun _ ↦ funext fun σ ↦ eq_of_heq (hE σ)))

theorem reindex_id (P : PreChoice V b)
    (hb : b = b.reindex (𝟙 m : m ⟶ m).toFun (fun i ↦ ((𝟙 k : k ⟶ k) i).toOrderHom) (𝟙 a)) :
    P.reindex (𝟙 m) (𝟙 k) (𝟙 a) b hb = P := by
  refine ext_of_app ?_ fun {d} σ ↦ ?_
  · show P.toFamily.transport ((S.gridDiagram n).map (𝟙 m))
      ((MultiSimplex.snocZero n).map (𝟙 k)) (𝟙 a) = _
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, NerveSection.transport_id]
  · refine (P.toSection.restrictAlong_app (mapOfEq (𝟙 m) (𝟙 k) (𝟙 a) hb) _ σ).trans ?_
    exact NerveSection.app_heq P.toSection
      (congrArg (fun F ↦ (nerveMap F).app d σ) (shapeMap_id _))

theorem reindex_reindex (P : PreChoice V b) (φ : m ⟶ m') (g : k' ⟶ k) (δ : a' ⟶ a)
    (b' : StructuredFamily (framingStructure n) m'.card (fun i ↦ (k' i).len) a')
    (hb : b' = b.reindex φ.toFun (fun i ↦ (g i).toOrderHom) δ) (φ' : m' ⟶ m'') (g' : k'' ⟶ k')
    (δ' : a'' ⟶ a') (b'' : StructuredFamily (framingStructure n) m''.card
      (fun i ↦ (k'' i).len) a'')
    (hb' : b'' = b'.reindex φ'.toFun (fun i ↦ (g' i).toOrderHom) δ')
    (hb'' : b'' = b.reindex (φ ≫ φ').toFun (fun i ↦ ((g' ≫ g) i).toOrderHom) (δ' ≫ δ)) :
    (P.reindex φ g δ b' hb).reindex φ' g' δ' b'' hb' =
      P.reindex (φ ≫ φ') (g' ≫ g) (δ' ≫ δ) b'' hb'' := by
  refine ext_of_app ?_ fun {d} σ ↦ ?_
  · show (P.toFamily.transport _ _ δ).transport _ _ δ' = P.toFamily.transport _ _ (δ' ≫ δ)
    rw [NerveSection.transport_transport, ← CategoryTheory.Functor.map_comp,
      ← CategoryTheory.Functor.map_comp]
  · refine ((NerveSection.restrictAlong_app _ (mapOfEq φ' g' δ' hb') _ σ).trans
      (P.toSection.restrictAlong_app (mapOfEq φ g δ hb) _ _)).trans ?_
    refine HEq.trans ?_ (P.toSection.restrictAlong_app (mapOfEq _ _ _ hb'') _ σ).symm
    exact NerveSection.app_heq P.toSection
      (congrArg (fun F ↦ (nerveMap F).app d σ) (shapeMap_shapeMap φ g δ _ φ' g' δ' _ _))

/-- A choice whose family of algebras is composite at every restriction restricts to such. -/
theorem isMoritaFamily_reindex {P : PreChoice V b}
    (h : IsMoritaFamily (S.gridDiagram n) P.toFamily) (φ : m ⟶ m') (g : k' ⟶ k) (δ : a' ⟶ a)
    (b' : StructuredFamily (framingStructure n) m'.card (fun i ↦ (k' i).len) a')
    (hb : b' = b.reindex φ.toFun (fun i ↦ (g i).toOrderHom) δ) :
    IsMoritaFamily (S.gridDiagram n) (P.reindex φ g δ b' hb).toFamily :=
  h.transport φ _ δ

end PreChoice

variable (V : PieceValues n S)

/-- The simplices of the space of choices: a family of framed bordisms and a choice whose family
of algebras is composite at every restriction. -/
abbrev Choice (m : SegalGamma) (k : MultiSimplex n) (a : SimplexCategory) : Type u :=
  Σ b : StructuredFamily (framingStructure n) m.card (fun i ↦ (k i).len) a,
    {P : PreChoice V b // IsMoritaFamily (S.gridDiagram n) P.toFamily}

variable {V}

/-- Restriction of choices. -/
def Choice.reindex (c : Choice V m k a) (φ : m ⟶ m') (g : k' ⟶ k) (δ : a' ⟶ a) :
    Choice V m' k' a' :=
  ⟨_, c.2.1.reindex φ g δ _ rfl, PreChoice.isMoritaFamily_reindex c.2.2 φ g δ _ rfl⟩

theorem Choice.mk_eq {b : StructuredFamily (framingStructure n) m.card (fun i ↦ (k i).len) a}
    (P : PreChoice V b) (φ : m ⟶ m') (g : k' ⟶ k) (δ : a' ⟶ a)
    {b₁ b₂ : StructuredFamily (framingStructure n) m'.card (fun i ↦ (k' i).len) a'} (e : b₁ = b₂)
    (h₁ : b₁ = b.reindex φ.toFun (fun i ↦ (g i).toOrderHom) δ)
    (h₂ : b₂ = b.reindex φ.toFun (fun i ↦ (g i).toOrderHom) δ)
    (p₁ : IsMoritaFamily (S.gridDiagram n) (P.reindex φ g δ b₁ h₁).toFamily)
    (p₂ : IsMoritaFamily (S.gridDiagram n) (P.reindex φ g δ b₂ h₂).toFamily) :
    (⟨b₁, _, p₁⟩ : Choice V m' k' a') = ⟨b₂, _, p₂⟩ := by
  subst e
  rfl

theorem Choice.reindex_id (c : Choice V m k a) : c.reindex (𝟙 m) (𝟙 k) (𝟙 a) = c := by
  have e : c.1 = c.1.reindex (𝟙 m : m ⟶ m).toFun (fun i ↦ ((𝟙 k : k ⟶ k) i).toOrderHom) (𝟙 a) :=
    (StructuredFamily.reindex_id c.1).symm
  refine (Choice.mk_eq c.2.1 (𝟙 m) (𝟙 k) (𝟙 a) e.symm rfl e _
    (PreChoice.isMoritaFamily_reindex c.2.2 _ _ _ _ e)).trans ?_
  exact congrArg (Sigma.mk c.1) (Subtype.ext (c.2.1.reindex_id e))

theorem Choice.reindex_reindex (c : Choice V m k a) (φ : m ⟶ m') (g : k' ⟶ k) (δ : a' ⟶ a)
    (φ' : m' ⟶ m'') (g' : k'' ⟶ k') (δ' : a'' ⟶ a') :
    (c.reindex φ g δ).reindex φ' g' δ' = c.reindex (φ ≫ φ') (g' ≫ g) (δ' ≫ δ) := by
  have e := StructuredFamily.reindex_reindex c.1 φ.toFun (fun i ↦ (g i).toOrderHom) δ φ'.toFun
    (fun i ↦ (g' i).toOrderHom) δ'
  refine Eq.trans (b := (⟨_, c.2.1.reindex (φ ≫ φ') (g' ≫ g) (δ' ≫ δ) _ e,
      PreChoice.isMoritaFamily_reindex c.2.2 _ _ _ _ e⟩ : Choice V m'' k'' a''))
    (congrArg (Sigma.mk _) (Subtype.ext
      (c.2.1.reindex_reindex φ g δ _ rfl φ' g' δ' _ rfl e))) ?_
  exact Choice.mk_eq c.2.1 (φ ≫ φ') (g' ≫ g) (δ' ≫ δ) e e rfl
    (PreChoice.isMoritaFamily_reindex c.2.2 _ _ _ _ e) _

variable (V)

/-- The Gamma-space of choices. -/
def choices : GammaSpace.{u} n where
  obj A :=
    { obj := fun L ↦ Choice V A.1 A.2.unop L.unop
      map := fun f ↦ ↾fun c ↦ c.reindex (𝟙 _) (𝟙 _) f.unop
      map_id := fun _ ↦ ConcreteCategory.hom_ext _ _ fun c ↦ c.reindex_id
      map_comp := fun f f' ↦ ConcreteCategory.hom_ext _ _ fun c ↦
        ((c.reindex_reindex (𝟙 _) (𝟙 _) f.unop (𝟙 _) (𝟙 _) f'.unop).trans
          (by rw [Category.comp_id, Category.comp_id]; rfl)).symm }
  map u :=
    { app := fun _ ↦ ↾fun c ↦ c.reindex u.1 u.2.unop (𝟙 _)
      naturality := fun _ _ f ↦ ConcreteCategory.hom_ext _ _ fun c ↦ by
        refine (c.reindex_reindex (𝟙 _) (𝟙 _) f.unop u.1 u.2.unop (𝟙 _)).trans
          (Eq.trans ?_ (c.reindex_reindex u.1 u.2.unop (𝟙 _) (𝟙 _) (𝟙 _) f.unop).symm)
        simp }
  map_id _ := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun c ↦ c.reindex_id)
  map_comp u v := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun c ↦
    ((c.reindex_reindex u.1 u.2.unop (𝟙 _) v.1 v.2.unop (𝟙 _)).trans
      (by rw [Category.comp_id]; rfl)).symm)

namespace choices

/-- The family of bordisms under a choice. -/
def forget : choices V ⟶ PBordFr n ⋙ SSet.uliftFunctor.{u, 0} where
  app _ := { app := fun _ ↦ ↾fun c ↦ ULift.up c.1 }

/-- The family of composite algebras of a choice. -/
def toMorita : choices V ⟶ (S.moritaGamma n).truncate where
  app _ :=
    { app := fun _ ↦ ↾fun c ↦ ⟨c.2.1.toFamily, c.2.2⟩
      naturality := fun _ _ f ↦ ConcreteCategory.hom_ext _ _ fun c ↦ Subtype.ext (by
        show c.2.1.toFamily.transport _ ((MultiSimplex.snocZero n).map (𝟙 _)) f.unop = _
        rw [CategoryTheory.Functor.map_id (MultiSimplex.snocZero n)]
        rfl) }

end choices

end Canon.Bordism
