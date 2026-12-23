/-
Readings of data on a part of an operadic nerve in families equivalent to its values.
-/
import Canon.Lemmas.PrOperad.CellMap.Transport
import Canon.Lemmas.PrOperad.Reading.Laws

/-!
# Frames

The values of data on a part of an operadic nerve at objects, morphisms and paths compose up to
isomorphism.  Read in families equivalent to the values at the objects they compose strictly.

* `Frame D`: an object with a family equivalent to the value of the data; the morphisms of this
  category, `Frame.Reading`, are morphisms of objects with morphisms of families corresponding to
  their values.
* `Frame.cell r s γ`: the isomorphism of a path, with `cell_congr`, `cell_refl`, `cell_trans`,
  `cell_precomp` and `cell_postcomp`.
* `Frame.isSquareCell_cell`: the isomorphism of a path to a composite, compared with the value of
  the data at the triangle.
-/

open CategoryTheory Simplicial Opposite InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam CellMap

universe w

/-! ### Cancellation of squares -/

theorem comp_inv_aux {C : Type*} [Category C] {A B P Q : C} {a a' : A ⟶ B} {b b' : B ⟶ P}
    {c : Q ⟶ P} {ci : P ⟶ Q} (ha : a = a') (hb : b = b') (hc : ci ≫ c = 𝟙 P) :
    (a ≫ b ≫ ci) ≫ c = a' ≫ b' := by
  rw [ha, hb, Category.assoc, Category.assoc, hc, Category.comp_id]

theorem assoc_aux {A₂ A₃ B₂ B₃ : Type*} [Category A₂] [Category A₃] [Category B₂] [Category B₃]
    {T : A₂ ⥤ A₃} {L : B₂ ⥤ A₂} {K : B₃ ⥤ A₃} {R : B₂ ⥤ B₃} (τ : L ⋙ T ⟶ R ⋙ K) {Q Q' : A₂}
    {v v' : B₂} {u u' : B₃} {i₁ : T.obj Q ⟶ K.obj u} {c₁ : u ⟶ u'} {c₂ : u' ⟶ R.obj v}
    {c₃ : u ⟶ R.obj v'} {c₄ : v' ⟶ v} {i₂ : Q ⟶ L.obj v'} {a : Q ⟶ Q'} {b : Q' ⟶ L.obj v}
    {i₄ : T.obj Q' ⟶ K.obj u'} (hc₂ : IsIso c₂) (h : c₃ ≫ R.map c₄ = c₁ ≫ c₂)
    (h₂ : i₂ ≫ L.map c₄ = a ≫ b) (h₁ : i₁ ≫ K.map c₃ = T.map i₂ ≫ τ.app v')
    (h₄ : i₄ ≫ K.map c₂ = T.map b ≫ τ.app v) : i₁ ≫ K.map c₁ = T.map a ≫ i₄ := by
  have hτ := τ.naturality c₄
  simp only [Functor.comp_map] at hτ
  refine (cancel_mono (K.map c₂)).1 ?_
  rw [Category.assoc, ← Functor.map_comp, ← h, Functor.map_comp, ← Category.assoc, h₁,
    Category.assoc, ← hτ, ← Category.assoc, ← Functor.map_comp, h₂, Category.assoc, h₄,
    Functor.map_comp, Category.assoc]

theorem trans_aux {A B : Type*} [Category A] [Category B] {F : B ⥤ A} {P Q R : A} {u v x : B}
    {c : P ⟶ Q} {d : Q ⟶ R} {i : P ⟶ F.obj u} {j : Q ⟶ F.obj v} {l : R ⟶ F.obj x} {g : u ⟶ v}
    {h : v ⟶ x} (hc : c ≫ j = i ≫ F.map g) (hd : d ≫ l = j ≫ F.map h) :
    (c ≫ d) ≫ l = i ≫ F.map (g ≫ h) := by
  rw [Category.assoc, hd, ← Category.assoc, hc, Category.assoc, Functor.map_comp]

theorem precomp_aux {A A' B : Type*} [Category A] [Category A'] [Category B] {R S : A ⥤ A'}
    {M : B ⥤ A'} (c : R ⟶ S) {p q : A} {a : p ⟶ q} {u u' v v' : B} {i : S.obj p ⟶ M.obj u}
    {k : u ⟶ v} {j : S.obj q ⟶ M.obj v} {i' : R.obj p ⟶ M.obj u'} {k' : u' ⟶ v'}
    {j' : R.obj q ⟶ M.obj v'} {g : v' ⟶ v} {g' : u' ⟶ u} (hk : IsIso k)
    (h₁ : i ≫ M.map k = S.map a ≫ j) (h₂ : i' ≫ M.map k' = R.map a ≫ j')
    (h₃ : c.app q ≫ j = j' ≫ M.map g) (h₄ : g' ≫ k = k' ≫ g) :
    c.app p ≫ i = i' ≫ M.map g' := by
  refine (cancel_mono (M.map k)).1 ?_
  rw [Category.assoc, h₁, Category.assoc, ← Functor.map_comp, h₄, Functor.map_comp,
    ← Category.assoc i', h₂, Category.assoc, ← h₃, ← Category.assoc, ← c.naturality,
    Category.assoc]

theorem postcomp_aux {A A' B B' : Type*} [Category A] [Category A'] [Category B] [Category B']
    {T : A ⥤ A'} {M : B ⥤ A} {R : B ⥤ B'} {N : B' ⥤ A'} (τ : M ⋙ T ⟶ R ⋙ N) {P Q : A} {v v' : B}
    {u u' : B'} {c : P ⟶ Q} {a : Q ⟶ M.obj v} {a' : P ⟶ M.obj v'} {i : T.obj Q ⟶ N.obj u}
    {k : u ⟶ R.obj v} {i' : T.obj P ⟶ N.obj u'} {k' : u' ⟶ R.obj v'} {g : v' ⟶ v} {g' : u' ⟶ u}
    (hk : IsIso k) (h₁ : i ≫ N.map k = T.map a ≫ τ.app v)
    (h₂ : i' ≫ N.map k' = T.map a' ≫ τ.app v') (h₃ : c ≫ a = a' ≫ M.map g)
    (h₄ : g' ≫ k = k' ≫ R.map g) : T.map c ≫ i = i' ≫ N.map g' := by
  have hτ := τ.naturality g
  simp only [Functor.comp_map] at hτ
  refine (cancel_mono (N.map k)).1 ?_
  rw [Category.assoc, h₁, Category.assoc, ← Functor.map_comp, h₄, Functor.map_comp,
    ← Category.assoc i', h₂, Category.assoc, ← hτ, ← Category.assoc, ← Functor.map_comp, h₃,
    Functor.map_comp, Category.assoc]

theorem square_aux {A B : Type*} [Category A] [Category B] {M : B ⥤ A} {P Q R : A} {u v x : B}
    {c : P ⟶ Q} {i : Q ⟶ M.obj v} {k : v ⟶ x} {a : Q ⟶ R} {b : R ⟶ M.obj x} {j : P ⟶ M.obj u}
    {g : u ⟶ v} {g' : u ⟶ x} (h₁ : i ≫ M.map k = a ≫ b) (h₂ : c ≫ i = j ≫ M.map g)
    (h₃ : g' = g ≫ k) : j ≫ M.map g' = c ≫ a ≫ b := by
  rw [← h₁, ← Category.assoc, h₂, h₃, Functor.map_comp, Category.assoc]

variable {C : Type (w + 2)} [Category.{w + 1} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type (w + 1)} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {C' : Type (w + 2)} [Category.{w + 1} C'] [∀ X Y : C', TopologicalSpace (X ⟶ Y)]
  {P : NervePart U hC C'} {k : Type w} [CommRing k]

/-- A family of categories equivalent to the value of data at an object. -/
structure Frame (D : CellMap k (P.sub : SSet.{w + 2})) where
  /-- The object. -/
  pt : {X : C' // P.mem X}
  /-- The family. -/
  fam : PrOp.Fam.{w} k
  /-- The equivalence. -/
  lift : readObj D pt ⟶ fam
  isEquiv : IsEquiv lift

namespace Frame

variable {D : CellMap k (P.sub : SSet.{w + 2})}

/-- A morphism of families that corresponds to the value of data at a morphism of objects. -/
structure Reading (F G : Frame D) where
  /-- The morphism of objects. -/
  hom : F.pt.1 ⟶ G.pt.1
  /-- The morphism of families. -/
  read : F.fam ⟶ G.fam
  /-- The correspondence. -/
  iso : F.lift ≫ read ⟶ readHom D hom ≫ G.lift

variable {E F G H : Frame D}

/-- The correspondence for a composite. -/
def compIso (r : Reading F G) (s : Reading G H) (h : F.pt.1 ⟶ H.pt.1) (w : r.hom ≫ s.hom = h) :
    F.lift ≫ r.read ≫ s.read ⟶ readHom D h ≫ H.lift :=
  whiskerRight r.iso s.read ≫ whiskerLeft (readHom D r.hom) s.iso ≫
    Groupoid.inv (whiskerRight (readComp D r.hom s.hom h w) H.lift)

theorem cellApp_compIso (r : Reading F G) (s : Reading G H) (h : F.pt.1 ⟶ H.pt.1)
    (w : r.hom ≫ s.hom = h) (x : (readObj D F.pt).total) :
    cellApp (compIso r s h w) x ≫
        (Hom.functor H.lift).map (cellApp (readComp D r.hom s.hom h w) x) =
      (Hom.functor s.read).map (cellApp r.iso x) ≫
        cellApp s.iso ((Hom.functor (readHom D r.hom)).obj x) := by
  have h₁ : cellApp (Groupoid.inv (whiskerRight (readComp D r.hom s.hom h w) H.lift)) x ≫
      (Hom.functor H.lift).map (cellApp (readComp D r.hom s.hom h w) x) = 𝟙 _ :=
    (congrArg (_ ≫ ·) (cellApp_whiskerRight _ H.lift x)).symm.trans (inv_hom_comp_cellApp _ x)
  exact comp_inv_aux (cellApp_whiskerRight r.iso s.read x)
    (cellApp_whiskerLeft (readHom D r.hom) s.iso x) h₁

theorem compIso_unique {r : Reading F G} {s : Reading G H} {h : F.pt.1 ⟶ H.pt.1}
    {w : r.hom ≫ s.hom = h} {i : F.lift ≫ r.read ≫ s.read ⟶ readHom D h ≫ H.lift}
    (hi : ∀ x, cellApp i x ≫
        (Hom.functor H.lift).map (cellApp (readComp D r.hom s.hom h w) x) =
      (Hom.functor s.read).map (cellApp r.iso x) ≫
        cellApp s.iso ((Hom.functor (readHom D r.hom)).obj x)) : i = compIso r s h w :=
  PrOp.Fam.cell_ext fun x => by
    have := isIso_cellApp (readComp D r.hom s.hom h w) x
    exact (cancel_mono ((Hom.functor H.lift).map (cellApp (readComp D r.hom s.hom h w) x))).1
      ((hi x).trans (cellApp_compIso r s h w x).symm)

theorem lift_comp_id (F : Frame D) : F.lift ≫ 𝟙 F.fam = readHom D (𝟙 F.pt.1) ≫ F.lift := by
  rw [readHom_id, Category.id_comp, Category.comp_id]

/-- The identity. -/
def Reading.id (F : Frame D) : Reading F F where
  hom := 𝟙 _
  read := 𝟙 _
  iso := eqToHom F.lift_comp_id

/-- The composite. -/
def Reading.comp (r : Reading F G) (s : Reading G H) : Reading F H where
  hom := r.hom ≫ s.hom
  read := r.read ≫ s.read
  iso := compIso r s _ rfl

theorem Reading.mk_compIso (r : Reading F G) (s : Reading G H) {h : F.pt.1 ⟶ H.pt.1}
    (w : r.hom ≫ s.hom = h) :
    (⟨h, r.read ≫ s.read, compIso r s h w⟩ : Reading F H) = r.comp s := by
  subst w
  rfl

instance : Category (Frame D) where
  Hom := Reading
  id := Reading.id
  comp r s := r.comp s
  id_comp {F G} r := by
    refine (Reading.mk_compIso (Reading.id F) r (Category.id_comp r.hom)).symm.trans
      (congrArg (Reading.mk r.hom r.read) (compIso_unique fun x => ?_).symm)
    have h := square_unit_left (L := F.lift) (readHom_id D) (i' := 𝟙 F.fam) rfl
      (φ := (Reading.id F).iso) ⟨F.lift_comp_id, rfl⟩ r.iso (readComp_id_left D r.hom) rfl x
    exact h.trans (Category.id_comp _)
  comp_id {F G} r := by
    refine (Reading.mk_compIso r (Reading.id G) (Category.comp_id r.hom)).symm.trans
      (congrArg (Reading.mk r.hom r.read) (compIso_unique fun x => ?_).symm)
    have h := square_unit_right (L' := G.lift) (readHom_id D) (i' := 𝟙 G.fam) rfl
      (φ := (Reading.id G).iso) ⟨G.lift_comp_id, rfl⟩ r.iso (readComp_id_right D r.hom) rfl x
    exact h.trans (Category.id_comp _)
  assoc {F G H I} r s t := by
    refine Eq.trans ?_ (Reading.mk_compIso r (s.comp t) (Category.assoc r.hom s.hom t.hom).symm)
    refine congrArg (Reading.mk ((r.hom ≫ s.hom) ≫ t.hom) (r.read ≫ s.read ≫ t.read))
      (compIso_unique (r := r) (s := s.comp t) fun x => ?_)
    exact assoc_aux t.iso.1.hom (isIso_cellApp _ _)
      (readComp_assoc D r.hom s.hom t.hom _ _ _ rfl rfl rfl (Category.assoc _ _ _).symm x)
      (cellApp_compIso r s _ rfl x) (cellApp_compIso (r.comp s) t _ rfl x)
      (cellApp_compIso s t _ rfl _)

/-! ### The isomorphisms of paths -/

variable (r s : F ⟶ G)

/-- The isomorphism of morphisms of families that corresponds to a path. -/
def cell (γ : Path r.hom s.hom) : r.read ⟶ s.read :=
  F.isEquiv.desc (r.iso ≫ whiskerRight (readPath D γ) G.lift ≫ Groupoid.inv s.iso)

theorem cellApp_cell (γ : Path r.hom s.hom) (x : (readObj D F.pt).total) :
    cellApp (cell r s γ) ((Hom.functor F.lift).obj x) ≫ cellApp s.iso x =
      cellApp r.iso x ≫ (Hom.functor G.lift).map (cellApp (readPath D γ) x) := by
  have h₀ : cellApp (cell r s γ) ((Hom.functor F.lift).obj x) = cellApp r.iso x ≫
      cellApp (whiskerRight (readPath D γ) G.lift) x ≫ cellApp (Groupoid.inv s.iso) x :=
    F.isEquiv.cellApp_desc _ x
  exact (congrArg (· ≫ cellApp s.iso x) h₀).trans (comp_inv_aux rfl
    (cellApp_whiskerRight (readPath D γ) G.lift x) (inv_hom_comp_cellApp s.iso x))

variable {r s}

theorem eq_cell {γ : Path r.hom s.hom} {c : r.read ⟶ s.read}
    (hc : ∀ x, cellApp c ((Hom.functor F.lift).obj x) ≫ cellApp s.iso x =
      cellApp r.iso x ≫ (Hom.functor G.lift).map (cellApp (readPath D γ) x)) : c = cell r s γ :=
  F.isEquiv.cell_ext fun x => by
    have := isIso_cellApp s.iso x
    exact (cancel_mono (cellApp s.iso x)).1 ((hc x).trans (cellApp_cell r s γ x).symm)

theorem cell_congr {γ γ' : Path r.hom s.hom} (h : γ.Homotopic γ') : cell r s γ = cell r s γ' :=
  eq_cell fun x => (cellApp_cell r s γ x).trans (by rw [readPath_congr D h])

variable (r) in
theorem cell_refl : cell r r (Path.refl r.hom) = 𝟙 r.read :=
  (eq_cell fun x => (Category.id_comp _).trans ((Category.comp_id _).symm.trans
    (congrArg (cellApp r.iso x ≫ ·) (by
      rw [readPath_refl]
      exact ((Hom.functor G.lift).map_id _).symm)))).symm

theorem cell_trans {t : F ⟶ G} (γ : Path r.hom s.hom) (δ : Path s.hom t.hom) :
    cell r t (γ.trans δ) = cell r s γ ≫ cell s t δ :=
  (eq_cell fun x => (trans_aux (F := Hom.functor G.lift) (cellApp_cell r s γ x)
    (cellApp_cell s t δ x)).trans
    (congrArg (fun c => cellApp r.iso x ≫ (Hom.functor G.lift).map (cellApp c x))
      (readPath_trans D γ δ).symm)).symm

theorem cell_precomp (t : E ⟶ F) (γ : Path r.hom s.hom) :
    cell (t ≫ r) (t ≫ s) (pathPrecomp P.continuous_comp t.hom γ rfl rfl) =
      whiskerLeft t.read (cell r s γ) :=
  (eq_cell fun x => (congrArg (· ≫ cellApp (t ≫ s).iso x)
      (cellApp_whiskerLeft t.read (cell r s γ) ((Hom.functor E.lift).obj x))).trans
    (precomp_aux (M := Hom.functor G.lift) (cell r s γ).1.hom (isIso_cellApp _ _)
      (cellApp_compIso t s _ rfl x) (cellApp_compIso t r _ rfl x) (cellApp_cell r s γ _)
      ((congrArg (cellApp · x) (readComp_natural_right D t.hom γ rfl rfl)).trans
        (congrArg (_ ≫ ·) (cellApp_whiskerLeft _ _ x))))).symm

theorem cell_postcomp (t : G ⟶ H) (γ : Path r.hom s.hom) :
    cell (r ≫ t) (s ≫ t) (pathPostcomp P.continuous_comp γ t.hom rfl rfl) =
      whiskerRight (cell r s γ) t.read :=
  (eq_cell fun x => (congrArg (· ≫ cellApp (s ≫ t).iso x)
      (cellApp_whiskerRight (cell r s γ) t.read ((Hom.functor F.lift).obj x))).trans
    (postcomp_aux (N := Hom.functor H.lift) t.iso.1.hom (isIso_cellApp _ _)
      (cellApp_compIso s t _ rfl x) (cellApp_compIso r t _ rfl x) (cellApp_cell r s γ _)
      ((congrArg (cellApp · x) (readComp_natural_left D γ t.hom rfl rfl)).trans
        (congrArg (_ ≫ ·) (cellApp_whiskerRight _ _ x))))).symm

/-- The isomorphism of a path to a composite corresponds to that of the triangle. -/
theorem isSquareCell_cell (r : F ⟶ G) (s : G ⟶ H) (t : F ⟶ H) (γ : Path t.hom (r.hom ≫ s.hom)) :
    IsSquareCell r.iso s.iso t.iso (readCell D r.hom s.hom γ) (cell t (r ≫ s) γ) := fun x =>
  square_aux (M := Hom.functor H.lift) (cellApp_compIso r s _ rfl x) (cellApp_cell t (r ≫ s) γ x)
    (congrArg (cellApp · x) (readCell_eq D rfl γ γ (Path.Homotopic.refl _)))

end Frame

end FactorizationHomology.Bridge

end
