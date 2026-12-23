import Canon.PrTensor.Presentation.PrOp2
import Canon.Lemmas.ComparisonTheorems.TCPresentation.FamilyExtension
import Mathlib.CategoryTheory.Bicategory.Functor.StrictlyUnitary

/-!
# Charts of finite families of presentable categories

A chart of a finite family of presentable categories is a category with an equivalence to the
product of the family.  A functor between two charts is a 1-cell if it is read as a 1-cell of
`PrOp2 k` between the families.  So the charts form a bicategory, in which 1-cells are composed as
functors are, and a choice of the 1-cells between the families is a pseudofunctor to `PrOp2 k`.  The
choice can be made so that identities go to identities.

## Main definitions

* `PrTensor.PrOp2.Chart k`: the bicategory of charts.
* `PrTensor.PrOp2.Chart.realize k`: the normal pseudofunctor to `PrOp2 k`.
* `PrTensor.PrOp2.Chart.realization`: the chosen 1-cells between the families.
-/

universe w

noncomputable section

open CategoryTheory Bicategory

namespace PrTensor.PrOp2

open InfinityCat (FinPtd)

/-- A *chart* of a finite family of presentable categories: a category with an equivalence to the
product of the family. -/
structure Chart (k : Type w) [CommRing k] where
  /-- The category. -/
  carrier : Type (w + 1)
  [category : Category.{w} carrier]
  /-- The family. -/
  family : PrOp2.{w} k
  /-- The equivalence. -/
  spine : carrier ⥤ family.total
  [isEquivalence : spine.IsEquivalence]

namespace Chart

variable {k : Type w} [CommRing k] {X Y Z V : Chart k}

instance (X : Chart k) : Category.{w} X.carrier :=
  X.category

instance (X : Chart k) : X.spine.IsEquivalence :=
  X.isEquivalence

/-! ### 1-cells that are read as functors -/

/-- A 1-cell between the families of two charts is read as a functor between the charts. -/
abbrev Reading (A : X.carrier ⥤ Y.carrier) (f : X.family ⟶ Y.family) :=
  X.spine ⋙ f.functor ≅ A ⋙ Y.spine

namespace Reading

variable {A B C : X.carrier ⥤ Y.carrier} {f g h : X.family ⟶ Y.family}

variable (X) in
/-- The identity is read as the identity. -/
def id : Reading (X := X) (𝟭 X.carrier) (𝟙 X.family) :=
  Iso.refl X.spine

/-- A composite is read as the composite. -/
def comp {A : X.carrier ⥤ Y.carrier} {f : X.family ⟶ Y.family} (ε : Reading A f)
    {B : Y.carrier ⥤ Z.carrier} {g : Y.family ⟶ Z.family} (δ : Reading B g) :
    Reading (A ⋙ B) (f ≫ g) :=
  NatIso.ofComponents (fun x => g.functor.mapIso (ε.app x) ≪≫ δ.app (A.obj x)) fun {x y} u => by
    have h₁ := congrArg g.functor.map (ε.hom.naturality u)
    have h₂ := δ.hom.naturality (A.map u)
    rw [g.functor.map_comp, g.functor.map_comp] at h₁
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)))

/-- The components of the reading of a composite. -/
theorem comp_hom_app {A : X.carrier ⥤ Y.carrier} {f : X.family ⟶ Y.family} (ε : Reading A f)
    {B : Y.carrier ⥤ Z.carrier} {g : Y.family ⟶ Z.family} (δ : Reading B g) (x : X.carrier) :
    (ε.comp δ).hom.app x = g.functor.map (ε.hom.app x) ≫ δ.hom.app (A.obj x) :=
  rfl

/-- The 2-cell that is read as a given transformation. -/
def cell (ε : Reading A f) (δ : Reading B g) (c : A ⟶ B) (hi : f.index = g.index) : f ⟶ g :=
  ⟨((Functor.whiskeringLeft _ _ _).obj X.spine).preimage
    (ε.hom ≫ Functor.whiskerRight c Y.spine ≫ δ.inv), hi⟩

/-- The components of the 2-cell that is read as a transformation. -/
theorem cell_app (ε : Reading A f) (δ : Reading B g) (c : A ⟶ B) (hi : f.index = g.index)
    (x : X.carrier) : (cell ε δ c hi).natTrans.app (X.spine.obj x) ≫ δ.hom.app x =
      ε.hom.app x ≫ Y.spine.map (c.app x) := by
  have h := congrArg (fun η => NatTrans.app η x) (((Functor.whiskeringLeft _ _ _).obj
    X.spine).map_preimage (ε.hom ≫ Functor.whiskerRight c Y.spine ≫ δ.inv))
  refine (congrArg (· ≫ _) h).trans ?_
  simp

/-- A 2-cell is the one that is read as a given transformation if its components are. -/
theorem eq_cell {ε : Reading A f} {δ : Reading B g} {c : A ⟶ B} {η : f ⟶ g}
    (h : ∀ x, η.natTrans.app (X.spine.obj x) ≫ δ.hom.app x =
      ε.hom.app x ≫ Y.spine.map (c.app x)) : η = cell ε δ c η.2 :=
  hom₂_ext (((Functor.whiskeringLeft _ _ _).obj X.spine).map_injective
    (NatTrans.ext (funext fun x => (cancel_mono (δ.hom.app x)).1
      ((h x).trans (cell_app ε δ c η.2 x).symm))))

/-- 2-cells that are read as equal transformations are equal. -/
theorem cell_congr {ε : Reading A f} {δ : Reading B g} {c c' : A ⟶ B} (h : c = c')
    {hi hi' : f.index = g.index} : cell ε δ c hi = cell ε δ c' hi' :=
  h ▸ rfl

/-- The 2-cell that is read as an identity. -/
theorem cell_id (ε : Reading A f) (hi : f.index = f.index) : cell ε ε (𝟙 A) hi = 𝟙 f :=
  (eq_cell fun x => by
    rw [NatTrans.id_app, Y.spine.map_id]
    exact (Category.id_comp _).trans (Category.comp_id _).symm).symm

/-- The 2-cell that is read as a composite. -/
theorem cell_comp (ε : Reading A f) (δ : Reading B g) (γ : Reading C h) (c : A ⟶ B) (d : B ⟶ C)
    (hi : f.index = g.index) (hi' : g.index = h.index) :
    cell ε δ c hi ≫ cell δ γ d hi' = cell ε γ (c ≫ d) (hi.trans hi') :=
  eq_cell fun x => by
    rw [NatTrans.comp_app, Y.spine.map_comp, ← Category.assoc, ← cell_app ε δ c hi, Category.assoc,
      ← cell_app δ γ d hi']
    exact Category.assoc _ _ _

/-- The invertible 2-cell that is read as a given isomorphism. -/
@[simps]
def cellIso (ε : Reading A f) (δ : Reading B g) (c : A ≅ B) (hi : f.index = g.index) : f ≅ g where
  hom := cell ε δ c.hom hi
  inv := cell δ ε c.inv hi.symm
  hom_inv_id := by rw [cell_comp, c.hom_inv_id, cell_id]
  inv_hom_id := by rw [cell_comp, c.inv_hom_id, cell_id]

/-- Composition with a 1-cell on the left. -/
theorem whiskerLeft_cell {A : X.carrier ⥤ Y.carrier} {f : X.family ⟶ Y.family} (ε : Reading A f)
    {B C : Y.carrier ⥤ Z.carrier} {g h : Y.family ⟶ Z.family} (δ : Reading B g) (γ : Reading C h)
    (c : B ⟶ C) (hi : g.index = h.index) : f ◁ cell δ γ c hi =
      cell (ε.comp δ) (ε.comp γ) (Functor.whiskerLeft A c) (congrArg (f.index ≫ ·) hi) :=
  eq_cell fun x => by
    have h₁ := (cell δ γ c hi).natTrans.naturality (ε.hom.app x)
    have h₂ := cell_app δ γ c hi (A.obj x)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁.symm).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)

/-- Composition with a 1-cell on the right. -/
theorem cell_whiskerRight (ε : Reading A f) (δ : Reading B g) (c : A ⟶ B) (hi : f.index = g.index)
    {C : Y.carrier ⥤ Z.carrier} {h : Y.family ⟶ Z.family} (γ : Reading C h) : cell ε δ c hi ▷ h =
      cell (ε.comp γ) (δ.comp γ) (Functor.whiskerRight c C) (congrArg (· ≫ h.index) hi) :=
  eq_cell fun x => by
    have h₁ := congrArg h.functor.map (cell_app ε δ c hi x)
    have h₂ := γ.hom.naturality (c.app x)
    rw [h.functor.map_comp, h.functor.map_comp] at h₁
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)))

/-- The left unitor is read as the left unitor. -/
theorem leftUnitor_hom_eq_cell (ε : Reading A f) (hi : (𝟙 X.family ≫ f).index = f.index) :
    (λ_ f).hom = cell ((Reading.id X).comp ε) ε (Functor.leftUnitor A).hom hi :=
  eq_cell fun x => by
    refine (Category.id_comp _).trans
      (Eq.trans ?_ ((congrArg (_ ≫ ·) (Y.spine.map_id _)).trans (Category.comp_id _)).symm)
    exact ((congrArg (· ≫ _) (f.functor.map_id _)).trans (Category.id_comp _)).symm

/-- The right unitor is read as the right unitor. -/
theorem rightUnitor_hom_eq_cell (ε : Reading A f) (hi : (f ≫ 𝟙 Y.family).index = f.index) :
    (ρ_ f).hom = cell (ε.comp (Reading.id Y)) ε (Functor.rightUnitor A).hom hi :=
  eq_cell fun x => (Category.id_comp _).trans ((Category.comp_id _).symm.trans
    (congrArg (fun t => (ε.hom.app x ≫ 𝟙 _) ≫ t) (Y.spine.map_id _) |>.trans
      (Category.comp_id _)).symm)

/-- The associator is read as the associator. -/
theorem associator_hom_eq_cell (ε : Reading A f) {B : Y.carrier ⥤ Z.carrier}
    {g : Y.family ⟶ Z.family} (δ : Reading B g) {C : Z.carrier ⥤ V.carrier}
    {h : Z.family ⟶ V.family} (γ : Reading C h)
    (hi : ((f ≫ g) ≫ h).index = (f ≫ g ≫ h).index) :
    (α_ f g h).hom =
      cell ((ε.comp δ).comp γ) (ε.comp (δ.comp γ)) (Functor.associator A B C).hom hi :=
  eq_cell fun x => by
    refine (Category.id_comp _).trans
      (Eq.trans ?_ ((congrArg (_ ≫ ·) (V.spine.map_id _)).trans (Category.comp_id _)).symm)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (h.functor.map_comp _ _).symm)

end Reading

/-! ### The bicategory of charts -/

/-- The condition on a map between the indices and a functor between two charts to be a 1-cell: the
functor is read as a 1-cell between the families with this map of indices. -/
def IsHom (X Y : Chart k) (p : (FinPtd.of.{w + 2} X.family.size ⟶ FinPtd.of Y.family.size) ×
    (X.carrier ⥤ Y.carrier)) : Prop :=
  ∃ f : X.family ⟶ Y.family, f.index = p.1 ∧ Nonempty (Reading p.2 f)

/-- A 1-cell between two charts. -/
def Hom (X Y : Chart k) : Type (w + 1) :=
  {p : (FinPtd.of.{w + 2} X.family.size ⟶ FinPtd.of Y.family.size) × (X.carrier ⥤ Y.carrier) //
    IsHom X Y p}

/-- The map between the indices of a 1-cell. -/
def Hom.index (F : Hom X Y) : FinPtd.of.{w + 2} X.family.size ⟶ FinPtd.of Y.family.size :=
  F.1.1

/-- The functor of a 1-cell. -/
def Hom.functor (F : Hom X Y) : X.carrier ⥤ Y.carrier :=
  F.1.2

/-- Identities and composition of 1-cells: the index maps and the functors are composed. -/
instance : CategoryStruct.{w + 1} (Chart k) where
  Hom := Hom
  id X := ⟨(𝟙 _, 𝟭 X.carrier), 𝟙 X.family, rfl, ⟨Reading.id X⟩⟩
  comp F G := ⟨(F.index ≫ G.index, F.functor ⋙ G.functor), by
    obtain ⟨f, hf, ⟨ε⟩⟩ := F.2
    obtain ⟨g, hg, ⟨δ⟩⟩ := G.2
    exact ⟨f ≫ g, congrArg₂ (· ≫ ·) hf hg, ⟨ε.comp δ⟩⟩⟩

@[ext]
theorem hom_ext {F G : X ⟶ Y} (h : F.index = G.index) (h' : F.functor = G.functor) : F = G :=
  Subtype.ext (Prod.ext h h')

/-- The 2-cells from `F` to `G`: the natural transformations between the functors, if `F` and `G`
have the same index map, and none otherwise. -/
def Hom₂ (F G : X ⟶ Y) : Type (w + 1) :=
  {_η : F.functor ⟶ G.functor // F.index = G.index}

/-- The natural transformation that a 2-cell is. -/
def Hom₂.natTrans {F G : X ⟶ Y} (η : Hom₂ F G) : F.functor ⟶ G.functor :=
  η.1

/-- The 1-cells from `X` to `Y` and the 2-cells between them form a category. -/
instance homCategory (X Y : Chart k) : Category.{w + 1} (X ⟶ Y) where
  Hom := Hom₂
  id _ := ⟨𝟙 _, rfl⟩
  comp η θ := ⟨η.natTrans ≫ θ.natTrans, η.2.trans θ.2⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

@[ext]
theorem hom₂_ext {F G : X ⟶ Y} {η θ : F ⟶ G} (h : η.natTrans = θ.natTrans) : η = θ :=
  Subtype.ext h

/-- The invertible 2-cell that a natural isomorphism between the functors of two 1-cells with the
same index map is. -/
def isoMk {F G : X ⟶ Y} (e : F.functor ≅ G.functor) (h : F.index = G.index) : F ≅ G where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, h.symm⟩
  hom_inv_id := hom₂_ext e.hom_inv_id
  inv_hom_id := hom₂_ext e.inv_hom_id

/-- The bicategory of charts of finite families of presentable categories.  Its 1-cells are composed
as functors are. -/
instance bicategory : Bicategory.{w + 1, w + 1} (Chart k) where
  homCategory := homCategory
  whiskerLeft F _ _ η := ⟨Functor.whiskerLeft F.functor η.natTrans, congrArg (F.index ≫ ·) η.2⟩
  whiskerRight η H := ⟨Functor.whiskerRight η.natTrans H.functor, congrArg (· ≫ H.index) η.2⟩
  associator F G H :=
    isoMk (Functor.associator F.functor G.functor H.functor) (Category.assoc _ _ _)
  leftUnitor F := isoMk (Functor.leftUnitor F.functor) (Category.id_comp _)
  rightUnitor F := isoMk (Functor.rightUnitor F.functor) (Category.comp_id _)
  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp _ _ _ _ _ _ := rfl
  id_whiskerLeft η := hom₂_ext (NatTrans.ext (funext fun x =>
    show _ = 𝟙 _ ≫ η.natTrans.app x ≫ 𝟙 _ by simp; rfl))
  comp_whiskerLeft F G _ _ η := hom₂_ext (NatTrans.ext (funext fun x =>
    show _ = 𝟙 _ ≫ η.natTrans.app (G.functor.obj (F.functor.obj x)) ≫ 𝟙 _ by simp; rfl))
  id_whiskerRight _ G := hom₂_ext (NatTrans.ext (funext fun x => G.functor.map_id _))
  comp_whiskerRight _ _ G := hom₂_ext (NatTrans.ext (funext fun x => G.functor.map_comp _ _))
  whiskerRight_id η := hom₂_ext (NatTrans.ext (funext fun x =>
    show _ = 𝟙 _ ≫ η.natTrans.app x ≫ 𝟙 _ by simp; rfl))
  whiskerRight_comp η G H := hom₂_ext (NatTrans.ext (funext fun x =>
    show _ = 𝟙 _ ≫ H.functor.map (G.functor.map (η.natTrans.app x)) ≫ 𝟙 _ by simp; rfl))
  whisker_assoc F _ _ η H := hom₂_ext (NatTrans.ext (funext fun x =>
    show _ = 𝟙 _ ≫ H.functor.map (η.natTrans.app (F.functor.obj x)) ≫ 𝟙 _ by simp; rfl))
  whisker_exchange η θ := hom₂_ext (NatTrans.ext (funext fun x => (θ.natTrans.naturality _).symm))
  pentagon _ _ _ I := hom₂_ext (NatTrans.ext (funext fun x =>
    show I.functor.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ by simp))
  triangle _ G := hom₂_ext (NatTrans.ext (funext fun x =>
    show 𝟙 _ ≫ 𝟙 _ = G.functor.map (𝟙 _) by simp))

variable (X) in
/-- The index map of an identity. -/
theorem id_index : (𝟙 X : X ⟶ X).index = 𝟙 _ :=
  rfl

variable (X) in
/-- The functor of an identity. -/
theorem id_functor : (𝟙 X : X ⟶ X).functor = 𝟭 X.carrier :=
  rfl

/-- The index map of a composite. -/
theorem comp_index (F : X ⟶ Y) (G : Y ⟶ Z) : (F ≫ G).index = F.index ≫ G.index :=
  rfl

/-- The functor of a composite. -/
theorem comp_functor (F : X ⟶ Y) (G : Y ⟶ Z) : (F ≫ G).functor = F.functor ⋙ G.functor :=
  rfl

/-- 2-cells between equal 1-cells are equal if their transformations are. -/
theorem hom₂_heq {F F' G G' : X ⟶ Y} (hF : F = F') (hG : G = G') {η : F ⟶ G} {θ : F' ⟶ G'}
    (h : η.natTrans ≍ θ.natTrans) : η ≍ θ := by
  subst hF hG
  exact heq_of_eq (hom₂_ext (eq_of_heq h))

/-- A 2-cell between equal 1-cells that is an identity. -/
theorem eq_eqToHom {F G : X ⟶ Y} (e : F = G) {η : F ⟶ G} (h : η.natTrans ≍ 𝟙 F.functor) :
    η = eqToHom e := by
  subst e
  exact hom₂_ext (eq_of_heq h)

/-- The bicategory of charts is strict. -/
instance : Bicategory.Strict (Chart k) where
  id_comp F := hom_ext (Category.id_comp F.index) rfl
  comp_id F := hom_ext (Category.comp_id F.index) rfl
  assoc F G H := hom_ext (Category.assoc F.index G.index H.index) rfl
  leftUnitor_eqToIso {X _} F := Iso.ext (eq_eqToHom (F := 𝟙 X ≫ F) (G := F)
    (hom_ext (Category.id_comp F.index) rfl) HEq.rfl)
  rightUnitor_eqToIso {_ Y} F := Iso.ext (eq_eqToHom (F := F ≫ 𝟙 Y) (G := F)
    (hom_ext (Category.comp_id F.index) rfl) HEq.rfl)
  associator_eqToIso F G H := Iso.ext (eq_eqToHom (F := (F ≫ G) ≫ H) (G := F ≫ G ≫ H)
    (hom_ext (Category.assoc F.index G.index H.index) rfl) HEq.rfl)

/-! ### The choice of 1-cells -/

/-- A 1-cell between the families that is read as a given 1-cell between the charts. -/
structure Realization (F : X ⟶ Y) where
  /-- The 1-cell. -/
  hom : X.family ⟶ Y.family
  index_eq : hom.index = F.index
  /-- Its reading. -/
  reading : Reading F.functor hom

variable (k) in
/-- There is a choice of the 1-cells between the families that sends identities to identities. -/
theorem exists_realization : ∃ w : ∀ x : Σ X Y : Chart k, (X ⟶ Y), Realization x.2.2,
    ∀ X, w ⟨X, X, 𝟙 X⟩ = ⟨𝟙 X.family, rfl, Reading.id X⟩ :=
  ComparisonTheorems.TCPresentation.exists_extend_of_injective
    (X := Σ X Y : Chart k, (X ⟶ Y)) (W := fun x => Realization x.2.2) (fun x => by
      obtain ⟨f, hf, ⟨ε⟩⟩ := x.2.2.2
      exact ⟨⟨f, hf, ε⟩⟩) (ι := fun X => ⟨X, X, 𝟙 X⟩) (fun X Y h => congrArg Sigma.fst h)
    fun X => ⟨𝟙 X.family, rfl, Reading.id X⟩

/-- The chosen 1-cell between the families. -/
def realization (F : X ⟶ Y) : Realization F :=
  (exists_realization k).choose ⟨X, Y, F⟩

/-- The chosen 1-cell of an identity is the identity. -/
theorem realization_id (X : Chart k) :
    realization (𝟙 X) = ⟨𝟙 X.family, rfl, Reading.id X⟩ :=
  (exists_realization k).choose_spec X

/-- The 2-cell between the chosen 1-cells that is read as a given 2-cell. -/
def realize₂ {F G : X ⟶ Y} (η : F ⟶ G) : (realization F).hom ⟶ (realization G).hom :=
  (realization F).reading.cell (realization G).reading η.natTrans
    ((realization F).index_eq.trans (η.2.trans (realization G).index_eq.symm))

/-- The chosen 1-cell of a composite is isomorphic to the composite. -/
def realizeComp (F : X ⟶ Y) (G : Y ⟶ Z) :
    (realization (F ≫ G)).hom ≅ (realization F).hom ≫ (realization G).hom :=
  (realization (F ≫ G)).reading.cellIso ((realization F).reading.comp (realization G).reading)
    (Iso.refl _) ((realization (F ≫ G)).index_eq.trans
      (congrArg₂ (· ≫ ·) (realization F).index_eq (realization G).index_eq).symm)

theorem realize₂_whiskerLeft (F : X ⟶ Y) {G H : Y ⟶ Z} (η : G ⟶ H) : realize₂ (F ◁ η) =
    (realizeComp F G).hom ≫ (realization F).hom ◁ realize₂ η ≫ (realizeComp F H).inv := by
  refine Eq.symm ((congrArg (fun t => _ ≫ t ≫ _)
    (Reading.whiskerLeft_cell (realization F).reading _ _ _ _)).trans ?_)
  refine (congrArg (_ ≫ ·) (Reading.cell_comp _ _ _ _ _ _ _)).trans
    ((Reading.cell_comp _ _ _ _ _ _ _).trans (Reading.cell_congr ?_))
  exact (Category.id_comp _).trans (Category.comp_id _)

theorem realize₂_whiskerRight {F G : X ⟶ Y} (η : F ⟶ G) (H : Y ⟶ Z) : realize₂ (η ▷ H) =
    (realizeComp F H).hom ≫ realize₂ η ▷ (realization H).hom ≫ (realizeComp G H).inv := by
  refine Eq.symm ((congrArg (fun t => _ ≫ t ≫ _)
    (Reading.cell_whiskerRight _ _ _ _ (realization H).reading)).trans ?_)
  refine (congrArg (_ ≫ ·) (Reading.cell_comp _ _ _ _ _ _ _)).trans
    ((Reading.cell_comp _ _ _ _ _ _ _).trans (Reading.cell_congr ?_))
  exact (Category.id_comp _).trans (Category.comp_id _)

theorem realize₂_associator (F : X ⟶ Y) (G : Y ⟶ Z) (H : Z ⟶ V) : realize₂ (α_ F G H).hom =
    (realizeComp (F ≫ G) H).hom ≫ (realizeComp F G).hom ▷ (realization H).hom ≫
      (α_ (realization F).hom (realization G).hom (realization H).hom).hom ≫
        (realization F).hom ◁ (realizeComp G H).inv ≫ (realizeComp F (G ≫ H)).inv := by
  refine Eq.symm ((congrArg (fun t => _ ≫ _ ≫ _ ≫ t ≫ _)
    (Reading.whiskerLeft_cell (realization F).reading _ _ _ _)).trans ?_)
  refine (congrArg (fun t => _ ≫ _ ≫ _ ≫ t) (Reading.cell_comp _ _ _ _ _ _ _)).trans ?_
  refine (congrArg (fun t => _ ≫ _ ≫ t ≫ _) (Reading.associator_hom_eq_cell (realization F).reading
    (realization G).reading (realization H).reading (Category.assoc _ _ _))).trans ?_
  refine (congrArg (fun t => _ ≫ _ ≫ t) (Reading.cell_comp _ _ _ _ _ _ _)).trans ?_
  refine (congrArg (fun t => _ ≫ t ≫ _)
    (Reading.cell_whiskerRight _ _ _ _ (realization H).reading)).trans ?_
  refine (congrArg (fun t => _ ≫ t) (Reading.cell_comp _ _ _ _ _ _ _)).trans ?_
  refine (Reading.cell_comp _ _ _ _ _ _ _).trans (Reading.cell_congr
    (NatTrans.ext (funext fun x => ?_)))
  change 𝟙 _ ≫ H.functor.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _
  simp

/-- The unitor on the left, for any 1-cell that is chosen for the identity. -/
theorem leftUnitor_aux {F : X ⟶ Y} (R : Realization (𝟙 X))
    (hR : R = ⟨𝟙 X.family, rfl, Reading.id X⟩) {f : X.family ⟶ Y.family}
    (ε : Reading F.functor f) {h : X.family ⟶ Y.family} (δ : Reading (𝟭 _ ⋙ F.functor) h)
    (hi : h.index = f.index) (hi' : h.index = (R.hom ≫ f).index)
    (e : R.hom ≫ f = 𝟙 X.family ≫ f) : δ.cell ε (Functor.leftUnitor F.functor).hom hi =
      δ.cell (R.reading.comp ε) (𝟙 _) hi' ≫ eqToHom e ≫ (λ_ f).hom := by
  subst hR
  refine Eq.symm ((congrArg (_ ≫ ·) ((Category.id_comp _).trans
    (Reading.leftUnitor_hom_eq_cell ε (Category.id_comp _)))).trans ?_)
  exact (Reading.cell_comp _ _ _ _ _ _ _).trans (Reading.cell_congr (Category.id_comp _))

/-- The unitor on the right, for any 1-cell that is chosen for the identity. -/
theorem rightUnitor_aux {F : X ⟶ Y} (R : Realization (𝟙 Y))
    (hR : R = ⟨𝟙 Y.family, rfl, Reading.id Y⟩) {f : X.family ⟶ Y.family}
    (ε : Reading F.functor f) {h : X.family ⟶ Y.family} (δ : Reading (F.functor ⋙ 𝟭 _) h)
    (hi : h.index = f.index) (hi' : h.index = (f ≫ R.hom).index)
    (e : f ≫ R.hom = f ≫ 𝟙 Y.family) : δ.cell ε (Functor.rightUnitor F.functor).hom hi =
      δ.cell (ε.comp R.reading) (𝟙 _) hi' ≫ eqToHom e ≫ (ρ_ f).hom := by
  subst hR
  refine Eq.symm ((congrArg (_ ≫ ·) ((Category.id_comp _).trans
    (Reading.rightUnitor_hom_eq_cell ε (Category.comp_id _)))).trans ?_)
  exact (Reading.cell_comp _ _ _ _ _ _ _).trans (Reading.cell_congr (Category.id_comp _))

variable (k) in
/-- The normal pseudofunctor from the charts to the families that chooses the 1-cells. -/
def realize : StrictlyUnitaryPseudofunctor (Chart k) (PrOp2.{w} k) :=
  StrictlyUnitaryPseudofunctor.mk'
    { obj := family
      map := fun F => (realization F).hom
      map_id := fun X => congrArg Realization.hom (realization_id X)
      map₂ := realize₂
      map₂_id := fun _ => Reading.cell_id _ _
      map₂_comp := fun _ _ => (Reading.cell_comp _ _ _ _ _ _ _).symm
      mapComp := realizeComp
      map₂_whisker_left := realize₂_whiskerLeft
      map₂_whisker_right := realize₂_whiskerRight
      map₂_left_unitor := fun _ => leftUnitor_aux _ (realization_id _) _ _ _ _ _
      map₂_right_unitor := fun _ => rightUnitor_aux _ (realization_id _) _ _ _ _ _
      map₂_associator := realize₂_associator }

end Chart

end PrTensor.PrOp2
