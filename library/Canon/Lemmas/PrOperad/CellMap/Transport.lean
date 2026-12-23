/-
Data on a simplicial set transported along equivalences of the families at the vertices.
-/
import Canon.Lemmas.PrOperad.CellMap.Equivalence
import Canon.Lemmas.PrOperad.CellMap.ReplaceEquivalent

/-!
# Transport of data along equivalences

The families at the vertices of data on a simplicial set may be replaced by equivalent ones and
the morphisms at the edges by morphisms that correspond to the old ones: the isomorphisms at the
triangles are then determined, and the two maps are naturally equivalent over pointed finite sets.

* `CellMap.Transport D`: the equivalences of the vertices and the new morphisms of the edges.
* `CellMap.Transport.toCellMap`: the new data, and `CellMap.isSquareCell_squareCell`: the equation
  that determines their isomorphisms.
* `CellMap.Transport.IsOver.areNaturallyEquivalentOver`: the natural equivalence.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge.CellMap

open PrTensor PrTensor.PrOp.Fam

variable {k : Type w} [CommRing k]

/-- New families at the vertices with equivalences from the old ones, and new morphisms at the
edges that correspond to the old ones. -/
structure Transport {K : SSet.{w + 2}} (D : CellMap k K) where
  /-- The new family at a vertex. -/
  fam : K _⦋0⦌ → PrOp.Fam.{w} k
  /-- The equivalence of a vertex. -/
  lift : ∀ a, D.obj a ⟶ fam a
  isEquiv : ∀ a, IsEquiv (lift a)
  /-- The new morphism at an edge. -/
  map : ∀ {a b : K _⦋0⦌}, SSet.Edge a b → (fam a ⟶ fam b)
  /-- The new morphism corresponds to the old one. -/
  iso : ∀ {a b : K _⦋0⦌} (e : SSet.Edge a b), lift a ≫ map e ⟶ D.map e ≫ lift b
  map_id : ∀ a, map (SSet.Edge.id a) = 𝟙 (fam a)
  iso_id : ∀ a, ∃ h, iso (SSet.Edge.id a) = eqToHom h

/-- The equation of the isomorphism of a triangle with those of its sides. -/
def IsSquareCell {X Y Z X' Y' Z' : PrOp.Fam.{w} k} {L : X ⟶ X'} {L' : Y ⟶ Y'} {L'' : Z ⟶ Z'}
    {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'} {h' : X' ⟶ Z'}
    (φ : L ≫ f' ⟶ f ≫ L') (ψ : L' ≫ g' ⟶ g ≫ L'') (η : L ≫ h' ⟶ h ≫ L'') (a : h ⟶ f ≫ g)
    (a' : h' ⟶ f' ≫ g') : Prop :=
  ∀ x : X.total, cellApp η x ≫ (Hom.functor L'').map (cellApp a x) =
    cellApp a' ((Hom.functor L).obj x) ≫ (Hom.functor g').map (cellApp φ x) ≫
      cellApp ψ ((Hom.functor f).obj x)

theorem cancel_aux {C : Type*} [Category C] {A B P Q R : C} (η : A ⟶ B) (a : B ⟶ P) {ψ : Q ⟶ P}
    {ψi : P ⟶ Q} (hψ : ψi ≫ ψ = 𝟙 P) {φ : R ⟶ Q} {φi : Q ⟶ R} (hφ : φi ≫ φ = 𝟙 Q) :
    (η ≫ a ≫ ψi ≫ φi) ≫ φ ≫ ψ = η ≫ a := by
  simp only [Category.assoc]
  rw [reassoc_of% hφ, hψ, Category.comp_id]

theorem unique_aux {B C : Type*} [Category B] [Category C] {G : B ⥤ C} {P Q : B} {A R : C}
    {a a' : A ⟶ G.obj P} {φ : P ⟶ Q} {φi : Q ⟶ P} (hφ : φ ≫ φi = 𝟙 P) {ψ : G.obj Q ⟶ R}
    {ψi : R ⟶ G.obj Q} (hψ : ψ ≫ ψi = 𝟙 _) (h : a ≫ G.map φ ≫ ψ = a' ≫ G.map φ ≫ ψ) :
    a = a' := by
  have e := congrArg (· ≫ ψi ≫ G.map φi) h
  simpa only [Category.assoc, reassoc_of% hψ, ← Functor.map_comp, hφ,
    CategoryTheory.Functor.map_id, Category.comp_id] using e

section SquareCell

variable {X Y Z X' Y' Z' : PrOp.Fam.{w} k} {L : X ⟶ X'} {L' : Y ⟶ Y'} {L'' : Z ⟶ Z'}
    {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'} {h' : X' ⟶ Z'}
    (φ : L ≫ f' ⟶ f ≫ L') (ψ : L' ≫ g' ⟶ g ≫ L'') (η : L ≫ h' ⟶ h ≫ L'') (a : h ⟶ f ≫ g)

/-- The isomorphism of a triangle with new sides. -/
def squareCell (hL : IsEquiv L) : h' ⟶ f' ≫ g' :=
  hL.desc (η ≫ whiskerRight a L'' ≫ Groupoid.inv (whiskerLeft f ψ) ≫
    Groupoid.inv (whiskerRight φ g'))

theorem isSquareCell_squareCell (hL : IsEquiv L) :
    IsSquareCell φ ψ η a (squareCell φ ψ η a hL) := fun x => by
  have h₀ : cellApp (squareCell φ ψ η a hL) ((Hom.functor L).obj x) = cellApp η x ≫
      cellApp (PrOp.Fam.whiskerRight a L'') x ≫
        cellApp (Groupoid.inv (PrOp.Fam.whiskerLeft f ψ)) x ≫
          cellApp (Groupoid.inv (PrOp.Fam.whiskerRight φ g')) x :=
    hL.cellApp_desc _ x
  have h₁ : cellApp (Groupoid.inv (PrOp.Fam.whiskerRight φ g')) x ≫
      (Hom.functor g').map (cellApp φ x) = 𝟙 _ :=
    (congrArg (_ ≫ ·) (cellApp_whiskerRight φ g' x)).symm.trans (inv_hom_comp_cellApp _ x)
  have h₂ : cellApp (Groupoid.inv (PrOp.Fam.whiskerLeft f ψ)) x ≫
      cellApp ψ ((Hom.functor f).obj x) = 𝟙 _ :=
    (congrArg (_ ≫ ·) (cellApp_whiskerLeft f ψ x)).symm.trans (inv_hom_comp_cellApp _ x)
  exact (cancel_aux (cellApp η x) ((Hom.functor L'').map (cellApp a x)) h₂ h₁).symm.trans
    (congrArg (· ≫ (Hom.functor g').map (cellApp φ x) ≫ cellApp ψ ((Hom.functor f).obj x))
      ((congrArg (fun m => cellApp η x ≫ m ≫ _) (cellApp_whiskerRight a L'' x)).symm.trans h₀.symm))

variable {φ ψ η a} in
theorem IsSquareCell.unique (hL : IsEquiv L) {a' a'' : h' ⟶ f' ≫ g'}
    (h₁ : IsSquareCell φ ψ η a a') (h₂ : IsSquareCell φ ψ η a a'') : a' = a'' :=
  hL.cell_ext fun x => unique_aux (G := Hom.functor g') (hom_inv_comp_cellApp φ x)
    (hom_inv_comp_cellApp ψ ((Hom.functor f).obj x)) ((h₁ x).symm.trans (h₂ x))

end SquareCell

theorem isIso_cellApp {X Y : PrOp.Fam.{w} k} {f g : X ⟶ Y} (a : f ⟶ g) (x : X.total) :
    IsIso (cellApp a x) :=
  Iso.isIso_hom (a.1.app x)

theorem square_cocycle_aux {A₁ A₂ A₃ B₂ B₃ : Type*} [Category A₁] [Category A₂] [Category A₃]
    [Category B₂] [Category B₃] {G₁₂ : A₁ ⥤ A₂} {G₂₃ : A₂ ⥤ A₃} {G₁₃ : A₁ ⥤ A₃} {L₂ : B₂ ⥤ A₂}
    {L₃ : B₃ ⥤ A₃} {D₂₃ : B₂ ⥤ B₃} (b' : G₁₃ ⟶ G₁₂ ⋙ G₂₃) (i₂₃ : L₂ ⋙ G₂₃ ⟶ D₂₃ ⋙ L₃)
    {A : A₃} {q : A₂} {r s : A₁} {t t' : B₂} {u u' : B₃} {c' : A ⟶ G₂₃.obj q}
    {a' : q ⟶ G₁₂.obj r} {d' : A ⟶ G₁₃.obj r} {i₀₁ : r ⟶ s} {i₁₂ : G₁₂.obj s ⟶ L₂.obj t}
    {i₀₂ : q ⟶ L₂.obj t'} {a : t' ⟶ t} {i₀₃ : A ⟶ L₃.obj u} {c : u ⟶ D₂₃.obj t'}
    {d : u ⟶ u'} {i₁₃ : G₁₃.obj s ⟶ L₃.obj u'} {b : u' ⟶ D₂₃.obj t} (h₀₁ : IsIso i₀₁)
    (h₁₂ : IsIso i₁₂) (h₂₃ : IsIso (i₂₃.app t)) (ha : i₀₂ ≫ L₂.map a = a' ≫ G₁₂.map i₀₁ ≫ i₁₂)
    (hb : i₁₃ ≫ L₃.map b = b'.app s ≫ G₂₃.map i₁₂ ≫ i₂₃.app t)
    (hc : i₀₃ ≫ L₃.map c = c' ≫ G₂₃.map i₀₂ ≫ i₂₃.app t')
    (hd : i₀₃ ≫ L₃.map d = d' ≫ G₁₃.map i₀₁ ≫ i₁₃) (h : c ≫ D₂₃.map a = d ≫ b) :
    c' ≫ G₂₃.map a' = d' ≫ b'.app r := by
  refine (cancel_mono (G₂₃.map (G₁₂.map i₀₁ ≫ i₁₂) ≫ i₂₃.app t)).1 ?_
  calc (c' ≫ G₂₃.map a') ≫ G₂₃.map (G₁₂.map i₀₁ ≫ i₁₂) ≫ i₂₃.app t
    _ = c' ≫ G₂₃.map (i₀₂ ≫ L₂.map a) ≫ i₂₃.app t := by
      rw [ha, Functor.map_comp _ a', Category.assoc, Category.assoc]
    _ = (c' ≫ G₂₃.map i₀₂ ≫ i₂₃.app t') ≫ L₃.map (D₂₃.map a) := by
      have := i₂₃.naturality a
      simp only [Functor.comp_map] at this
      simp only [Functor.map_comp, Category.assoc, this]
    _ = (d' ≫ G₁₃.map i₀₁ ≫ i₁₃) ≫ L₃.map b := by
      rw [← hc, ← hd, Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, h]
    _ = (d' ≫ b'.app r) ≫ G₂₃.map (G₁₂.map i₀₁ ≫ i₁₂) ≫ i₂₃.app t := by
      have := b'.naturality i₀₁
      simp only [Functor.comp_map] at this
      simp only [Functor.map_comp, Category.assoc, hb, reassoc_of% this]

/-- The equation of four vertices for the isomorphisms with new sides. -/
theorem IsSquareCell.cocycle {X₀ X₁ X₂ X₃ X₀' X₁' X₂' X₃' : PrOp.Fam.{w} k} {L₀ : X₀ ⟶ X₀'}
    {L₁ : X₁ ⟶ X₁'} {L₂ : X₂ ⟶ X₂'} {L₃ : X₃ ⟶ X₃'} (hL : IsEquiv L₀) {f₀₁ : X₀ ⟶ X₁}
    {f₁₂ : X₁ ⟶ X₂} {f₂₃ : X₂ ⟶ X₃} {f₀₂ : X₀ ⟶ X₂} {f₁₃ : X₁ ⟶ X₃} {f₀₃ : X₀ ⟶ X₃}
    {g₀₁ : X₀' ⟶ X₁'} {g₁₂ : X₁' ⟶ X₂'} {g₂₃ : X₂' ⟶ X₃'} {g₀₂ : X₀' ⟶ X₂'} {g₁₃ : X₁' ⟶ X₃'}
    {g₀₃ : X₀' ⟶ X₃'} {i₀₁ : L₀ ≫ g₀₁ ⟶ f₀₁ ≫ L₁} {i₁₂ : L₁ ≫ g₁₂ ⟶ f₁₂ ≫ L₂}
    {i₂₃ : L₂ ≫ g₂₃ ⟶ f₂₃ ≫ L₃} {i₀₂ : L₀ ≫ g₀₂ ⟶ f₀₂ ≫ L₂} {i₁₃ : L₁ ≫ g₁₃ ⟶ f₁₃ ≫ L₃}
    {i₀₃ : L₀ ≫ g₀₃ ⟶ f₀₃ ≫ L₃} {a : f₀₂ ⟶ f₀₁ ≫ f₁₂} {b : f₁₃ ⟶ f₁₂ ≫ f₂₃}
    {c : f₀₃ ⟶ f₀₂ ≫ f₂₃} {d : f₀₃ ⟶ f₀₁ ≫ f₁₃} {a' : g₀₂ ⟶ g₀₁ ≫ g₁₂} {b' : g₁₃ ⟶ g₁₂ ≫ g₂₃}
    {c' : g₀₃ ⟶ g₀₂ ≫ g₂₃} {d' : g₀₃ ⟶ g₀₁ ≫ g₁₃} (ha : IsSquareCell i₀₁ i₁₂ i₀₂ a a')
    (hb : IsSquareCell i₁₂ i₂₃ i₁₃ b b') (hc : IsSquareCell i₀₂ i₂₃ i₀₃ c c')
    (hd : IsSquareCell i₀₁ i₁₃ i₀₃ d d')
    (h : ∀ x, cellApp c x ≫ (Hom.functor f₂₃).map (cellApp a x) =
      cellApp d x ≫ cellApp b ((Hom.functor f₀₁).obj x)) (y : X₀'.total) :
    cellApp c' y ≫ (Hom.functor g₂₃).map (cellApp a' y) =
      cellApp d' y ≫ cellApp b' ((Hom.functor g₀₁).obj y) := by
  have key : c' ≫ PrOp.Fam.whiskerRight a' g₂₃ = d' ≫ PrOp.Fam.whiskerLeft g₀₁ b' :=
    hL.cell_ext fun x => by
      refine Eq.trans (congrArg (cellApp c' _ ≫ ·) (cellApp_whiskerRight a' g₂₃ _))
        (Eq.trans ?_ (congrArg (cellApp d' _ ≫ ·) (cellApp_whiskerLeft g₀₁ b' _).symm))
      exact square_cocycle_aux b'.1.hom i₂₃.1.hom (isIso_cellApp i₀₁ x)
        (isIso_cellApp i₁₂ ((Hom.functor f₀₁).obj x)) (isIso_cellApp i₂₃ _) (ha x)
        (hb ((Hom.functor f₀₁).obj x)) (hc x) (hd x) (h x)
  exact (congrArg (cellApp c' y ≫ ·) (cellApp_whiskerRight a' g₂₃ y)).symm.trans
    ((congrArg (cellApp · y) key).trans
      (congrArg (cellApp d' y ≫ ·) (cellApp_whiskerLeft g₀₁ b' y)))

theorem square_unit_left {X Y X' Y' : PrOp.Fam.{w} k} {L : X ⟶ X'} {L' : Y ⟶ Y'} {i : X ⟶ X}
    (hi : i = 𝟙 X) {i' : X' ⟶ X'} (hi' : i' = 𝟙 X') {f : X ⟶ Y} {f' : X' ⟶ Y'}
    {φ : L ≫ i' ⟶ i ≫ L} (hφ : ∃ h, φ = eqToHom h) (ψ : L ≫ f' ⟶ f ≫ L') {a : f ⟶ i ≫ f}
    {e : f = i ≫ f} (ha : a = eqToHom e) (e' : f' = i' ≫ f') :
    IsSquareCell φ ψ ψ a (eqToHom e') := by
  subst hi hi' ha
  obtain ⟨_, rfl⟩ := hφ
  intro x
  exact ((congrArg (cellApp ψ x ≫ ·) ((Hom.functor L').map_id _)).trans
    (Category.comp_id _)).trans ((congrArg (𝟙 _ ≫ · ≫ cellApp ψ x)
      ((Hom.functor f').map_id _)).trans (by
        rw [Category.id_comp]
        exact Category.id_comp _)).symm

theorem square_unit_right {X Y X' Y' : PrOp.Fam.{w} k} {L : X ⟶ X'} {L' : Y ⟶ Y'} {i : Y ⟶ Y}
    (hi : i = 𝟙 Y) {i' : Y' ⟶ Y'} (hi' : i' = 𝟙 Y') {f : X ⟶ Y} {f' : X' ⟶ Y'}
    {φ : L' ≫ i' ⟶ i ≫ L'} (hφ : ∃ h, φ = eqToHom h) (ψ : L ≫ f' ⟶ f ≫ L') {a : f ⟶ f ≫ i}
    {e : f = f ≫ i} (ha : a = eqToHom e) (e' : f' = f' ≫ i') :
    IsSquareCell ψ φ ψ a (eqToHom e') := by
  subst hi hi' ha
  obtain ⟨_, rfl⟩ := hφ
  intro x
  exact ((congrArg (cellApp ψ x ≫ ·) ((Hom.functor L').map_id _)).trans
    (Category.comp_id _)).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

namespace Transport

variable {K : SSet.{w + 2}} {D : CellMap k K} (T : D.Transport)

/-- The new data. -/
def toCellMap : CellMap k K where
  obj := T.fam
  map e := T.map e
  cell {_ _ _ e₀₁ e₁₂ e₀₂} t :=
    squareCell (T.iso e₀₁) (T.iso e₁₂) (T.iso e₀₂) (D.cell t) (T.isEquiv _)
  map_id := T.map_id
  cell_idComp e := (isSquareCell_squareCell _ _ _ _ _).unique (T.isEquiv _)
    (square_unit_left (D.map_id _) (T.map_id _) (T.iso_id _) _ (D.cell_idComp e) _)
  cell_compId e := (isSquareCell_squareCell _ _ _ _ _).unique (T.isEquiv _)
    (square_unit_right (D.map_id _) (T.map_id _) (T.iso_id _) _ (D.cell_compId e) _)
  cocycle {_ _ _ _ _ _ _ _ _ _} h₃ h₀ h₁ h₂ τ t₀ t₁ t₂ t₃ x :=
    IsSquareCell.cocycle (T.isEquiv _) (isSquareCell_squareCell _ _ _ _ _)
      (isSquareCell_squareCell _ _ _ _ _) (isSquareCell_squareCell _ _ _ _ _)
      (isSquareCell_squareCell _ _ _ _ _) (D.cocycle h₃ h₀ h₁ h₂ τ t₀ t₁ t₂ t₃) x

/-- The equivalences and the isomorphisms of the edges, between the old and the new data. -/
def transf : Transf ![D, T.toCellMap] where
  app a := T.lift a
  nat e := T.iso e
  comp _ x := isSquareCell_squareCell _ _ _ _ (T.isEquiv _) x

end Transport

/-- Data with the same index maps have the same map to pointed finite sets. -/
theorem toHom_comp_proj_congr {K : SSet.{w + 2}} {D D' : CellMap k K}
    (h₀ : ∀ a, (PrOp.Fam.indexFunctor k).obj (D.obj a) = (PrOp.Fam.indexFunctor k).obj (D'.obj a))
    (h₁ : ∀ {a b : K _⦋0⦌} (e : SSet.Edge a b), (PrOp.Fam.indexFunctor k).map (D.map e) =
      eqToHom (h₀ a) ≫ (PrOp.Fam.indexFunctor k).map (D'.map e) ≫ eqToHom (h₀ b).symm) :
    D.toHom ≫ PrOp.proj k = D'.toHom ≫ PrOp.proj k := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun σ => ?_)
  refine CategoryTheory.Functor.ext (fun i => h₀ _) fun i i' f => ?_
  refine Eq.trans (congrArg (PrOp.Fam.indexFunctor k).map (CellMap.underlying_toFunctor_map
    (D.simplexData (n := d.unop.len) σ) (i := ULift.up i) (j := ULift.up i')
    (show i ≤ i' from leOfHom f))) ((h₁ _).trans ?_)
  exact congrArg (fun q => eqToHom (h₀ _) ≫ (PrOp.Fam.indexFunctor k).map q ≫ eqToHom (h₀ _).symm)
    (CellMap.underlying_toFunctor_map (D'.simplexData (n := d.unop.len) σ) (i := ULift.up i)
      (j := ULift.up i') (show i ≤ i' from leOfHom f)).symm

/-- Isomorphic morphisms of families have the same index map. -/
theorem indexFunctor_map_congr {X Y : PrOp.Fam.{w} k} {f g : X ⟶ Y} (a : f ⟶ g) :
    (PrOp.Fam.indexFunctor k).map f = (PrOp.Fam.indexFunctor k).map g :=
  funext fun i => congrFun a.2 (some i)

namespace Transport

variable {K : SSet.{w + 2}} {D : CellMap k K} (T : D.Transport)

/-- The equivalences of the vertices are over the identities of the indices. -/
def IsOver : Prop :=
  ∀ a, ∃ h : (PrOp.Fam.indexFunctor k).obj (D.obj a) = (PrOp.Fam.indexFunctor k).obj (T.fam a),
    (PrOp.Fam.indexFunctor k).map (T.lift a) = eqToHom h

variable {T} (hT : T.IsOver)

include hT

theorem IsOver.index_map {a b : K _⦋0⦌} (e : SSet.Edge a b) :
    (PrOp.Fam.indexFunctor k).map (T.map e) = eqToHom (hT a).choose.symm ≫
      (PrOp.Fam.indexFunctor k).map (D.map e) ≫ eqToHom (hT b).choose := by
  have h := indexFunctor_map_congr (T.iso e)
  rw [Functor.map_comp, Functor.map_comp, (hT a).choose_spec, (hT b).choose_spec] at h
  rw [← h, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

theorem IsOver.toHom_transf_proj :
    T.transf.toCellMap.toHom ≫ PrOp.proj k = fst K Δ[1] ≫ D.toHom ≫ PrOp.proj k := by
  have h₀ : ∀ v, (PrOp.Fam.indexFunctor k).obj (T.transf.toCellMap.obj v) =
      (PrOp.Fam.indexFunctor k).obj ((D.comap (fst K Δ[1])).obj v) := fun v => by
    obtain ⟨a, ε, rfl⟩ := exists_endAt_eq v
    rcases fin_two_cases ε with rfl | rfl
    · rfl
    · exact (hT a).choose.symm
  refine (toHom_comp_proj_congr (D' := D.comap (fst K Δ[1])) h₀ fun {v v'} e => ?_).trans
    ((congrArg (· ≫ PrOp.proj k) (toHom_comap D (fst K Δ[1]))).trans (Category.assoc _ _ _))
  obtain ⟨a, ε, rfl⟩ := exists_endAt_eq v
  obtain ⟨b, ε', rfl⟩ := exists_endAt_eq v'
  have he := pos_le_pos e
  rcases fin_two_cases ε with rfl | rfl <;> rcases fin_two_cases ε' with rfl | rfl
  · exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  · exact (indexFunctor_map_congr (T.iso (e.map (fst K Δ[1])))).trans
      (((PrOp.Fam.indexFunctor k).map_comp (D.map (e.map (fst K Δ[1]))) (T.lift b)).trans
        ((congrArg ((PrOp.Fam.indexFunctor k).map (D.map (e.map (fst K Δ[1]))) ≫ ·)
          (hT b).choose_spec).trans (Category.id_comp _).symm))
  · exact absurd (show (1 : Fin 2) ≤ 0 from he) (by decide)
  · exact hT.index_map _

/-- The maps of the old and the new data are naturally equivalent over pointed finite sets. -/
theorem IsOver.areNaturallyEquivalentOver :
    AreNaturallyEquivalentOver (PrOp.proj.{w} k) D.toHom T.toCellMap.toHom := by
  have := PrOp.innerFibration_proj.{w} (k := k)
  refine areNaturallyEquivalentOver_of_transformation T.transf.toCellMap.toHom ?_ ?_
    hT.toHom_transf_proj fun v => ?_
  · exact (toHom_comap _ (endAt K 0)).symm.trans
      (congrArg CellMap.toHom (T.transf.comap_endAt_toCellMap 0))
  · exact (toHom_comap _ (endAt K 1)).symm.trans
      (congrArg CellMap.toHom (T.transf.comap_endAt_toCellMap 1))
  · refine isInvertibleEdge_of_edge_eq ?_ (T.isEquiv v).isInvertibleEdge
    refine Eq.trans ?_ ((T.transf.toCellMap.toHom_app_edge
      (cylEdge (show (0 : Fin 2) ≤ 1 by decide) (SSet.Edge.id v))).symm.trans ?_)
    · exact congrArg PrOp.edge ((Category.comp_id _).symm.trans
        (congrArg (T.lift v ≫ ·) (T.map_id v).symm))
    · refine congrArg (T.transf.toCellMap.toHom.app (op ⦋1⦌)) (Prod.ext ?_ ?_)
      · exact congrArg (fun q : ⦋1⦌ ⟶ ⦋0⦌ => K.map q.op v)
          (SimplexCategory.isTerminalZero.hom_ext _ _)
      · exact SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl

end Transport

end FactorizationHomology.Bridge.CellMap

end
