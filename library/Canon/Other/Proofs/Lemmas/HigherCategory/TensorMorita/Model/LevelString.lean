import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.LevelHom

/-!
# Strings of morphisms of level diagrams

A string over a preorder of points is a pseudofunctor out of it into level diagrams, their
morphisms and icons. A morphism of strings with the same vertices is a compatible family of icons,
and strings with different vertices have no morphisms between them. Strings are restricted
strictly along maps of subsets and along monotone maps in both variables.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2; Lack,
*Icons*.
-/

noncomputable section

open CategoryTheory

namespace Canon

variable {k : Type} [Field k] {m m' : ℕ} {P Q : Type} [Preorder P] [Preorder Q]
  {R R' : Type} [Preorder R] [Preorder R']

namespace LevelHom

/-- The component of an icon at a cell. -/
abbrev Icon.cellApp {L L' : LevelData k m P} {F G : LevelHom L L'} (η : F ⟶ G) (S : Fin m → Bool)
    {i j : P} (h : i ≤ j) (X : (L.collage S).Cell i j h) :
    ((F.hom S).app i j h).obj X ⟶ ((G.hom S).app i j h).obj X :=
  ((η.app S).app i j h).app X

theorem hom_ext_cell {L L' : LevelData k m P} {F G : LevelHom L L'} {η θ : F ⟶ G}
    (w : ∀ (S : Fin m → Bool) {i j : P} (h : i ≤ j) (X : (L.collage S).Cell i j h),
      Icon.cellApp η S h X = Icon.cellApp θ S h X) : η = θ := by
  ext S : 1
  ext i j h X
  exact w S h X

/-- Composition of morphisms is associative, by an icon with identity components. -/
def assocIso {L₁ L₂ L₃ L₄ : LevelData k m P} (F : LevelHom L₁ L₂) (G : LevelHom L₂ L₃)
    (H : LevelHom L₃ L₄) : (F.comp G).comp H ≅ F.comp (G.comp H) where
  hom :=
    { app := fun S ↦
        { app := fun i j h ↦ (Functor.associator _ _ _).hom
          μ_comm := by simp [LevelHom.comp, CollageHom.comp, Collage.mulLeft, Collage.mulRight]
          ε_comm := by simp [LevelHom.comp, CollageHom.comp] }
      ν_comm := by
        intro T U W s i j h X Y
        simp [LevelHom.comp, CollageHom.comp]
      oneIso_comm := by
        intro S hS i j h
        simp [LevelHom.comp, CollageHom.comp] }
  inv :=
    { app := fun S ↦
        { app := fun i j h ↦ (Functor.associator _ _ _).inv
          μ_comm := by simp [LevelHom.comp, CollageHom.comp, Collage.mulLeft, Collage.mulRight]
          ε_comm := by simp [LevelHom.comp, CollageHom.comp] }
      ν_comm := by
        intro T U W s i j h X Y
        simp [LevelHom.comp, CollageHom.comp]
      oneIso_comm := by
        intro S hS i j h
        simp [LevelHom.comp, CollageHom.comp] }
  hom_inv_id := hom_ext_cell fun _ _ _ _ _ ↦ Category.comp_id _
  inv_hom_id := hom_ext_cell fun _ _ _ _ _ ↦ Category.comp_id _

end LevelHom

/-- A string over `R` with given vertices: a pseudofunctor out of `R`. -/
structure LevelString (V : R → LevelData k m P) where
  /-- The edges. -/
  map : ∀ {β γ : R}, β ≤ γ → LevelHom (V β) (V γ)
  /-- The comparison with identities. -/
  idIso : ∀ β, LevelHom.id (V β) ≅ map (le_refl β)
  /-- The comparison with composites. -/
  compIso : ∀ {β γ δ : R} (h : β ≤ γ) (h' : γ ≤ δ),
    (map h).comp (map h') ≅ map (h.trans h')
  /-- Composites are associative. -/
  assoc : ∀ {β γ δ ε : R} (h : β ≤ γ) (h' : γ ≤ δ) (h'' : δ ≤ ε) (S : Fin m → Bool) {i j : P}
    (e : i ≤ j) (X : ((V β).collage S).Cell i j e),
    (((map h'').hom S).app i j e).map (LevelHom.Icon.cellApp (compIso h h').hom S e X) ≫
        LevelHom.Icon.cellApp (compIso (h.trans h') h'').hom S e X =
      LevelHom.Icon.cellApp (compIso h' h'').hom S e ((((map h).hom S).app i j e).obj X) ≫
        LevelHom.Icon.cellApp (compIso h (h'.trans h'')).hom S e X
  /-- Identities are units on the left. -/
  id_comp : ∀ {β γ : R} (h : β ≤ γ) (S : Fin m → Bool) {i j : P} (e : i ≤ j)
    (X : ((V β).collage S).Cell i j e),
    (((map h).hom S).app i j e).map (LevelHom.Icon.cellApp (idIso β).hom S e X) ≫
        LevelHom.Icon.cellApp (compIso (le_refl β) h).hom S e X =
      𝟙 ((((map h).hom S).app i j e).obj X)
  /-- Identities are units on the right. -/
  comp_id : ∀ {β γ : R} (h : β ≤ γ) (S : Fin m → Bool) {i j : P} (e : i ≤ j)
    (X : ((V β).collage S).Cell i j e),
    LevelHom.Icon.cellApp (idIso γ).hom S e ((((map h).hom S).app i j e).obj X) ≫
        LevelHom.Icon.cellApp (compIso h (le_refl γ)).hom S e X =
      𝟙 ((((map h).hom S).app i j e).obj X)

namespace LevelString

variable {V : R → LevelData k m P}

/-- A morphism of strings with the same vertices. -/
@[ext]
structure Icon (x y : LevelString V) where
  /-- The icon at an edge. -/
  app : ∀ {β γ : R} (h : β ≤ γ), x.map h ⟶ y.map h
  /-- It commutes with the comparisons of identities. -/
  idIso_comm : ∀ β, (x.idIso β).hom ≫ app (le_refl β) = (y.idIso β).hom
  /-- It commutes with the comparisons of composites. -/
  compIso_comm : ∀ {β γ δ : R} (h : β ≤ γ) (h' : γ ≤ δ),
    (x.compIso h h').hom ≫ app (h.trans h') =
      LevelHom.hcomp (app h) (app h') ≫ (y.compIso h h').hom

instance category : Category (LevelString V) where
  Hom := Icon
  id x :=
    { app := fun h ↦ 𝟙 (x.map h)
      idIso_comm := fun β ↦ Category.comp_id _
      compIso_comm := fun h h' ↦ LevelHom.hom_ext_cell fun S i j e X ↦ by
        change _ ≫ 𝟙 _ = (𝟙 _ ≫ ((x.map h').hom S |>.app i j e).map (𝟙 _)) ≫ _
        erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id, Category.id_comp] }
  comp {x y z} η θ :=
    { app := fun h ↦ η.app h ≫ θ.app h
      idIso_comm := fun β ↦ by rw [reassoc_of% (η.idIso_comm β), θ.idIso_comm]
      compIso_comm := fun {β γ δ} h h' ↦ by
        rw [reassoc_of% (η.compIso_comm h h'), θ.compIso_comm h h', ← Category.assoc]
        congr 1
        refine LevelHom.hom_ext_cell fun S i j e X ↦ ?_
        change (_ ≫ ((y.map h').hom S |>.app i j e).map _) ≫ _ ≫
            ((z.map h').hom S |>.app i j e).map _ =
          (_ ≫ _) ≫ ((z.map h').hom S |>.app i j e).map (_ ≫ _)
        have n := ((θ.app h').app S |>.app i j e).naturality (LevelHom.Icon.cellApp (η.app h) S e X)
        erw [Functor.map_comp, Category.assoc, reassoc_of% n, Category.assoc] }
  id_comp η := Icon.ext (funext fun _ ↦ funext fun _ ↦ funext fun h ↦ Category.id_comp (η.app h))
  comp_id η := Icon.ext (funext fun _ ↦ funext fun _ ↦ funext fun h ↦ Category.comp_id (η.app h))
  assoc η θ ζ := Icon.ext (funext fun _ ↦ funext fun _ ↦ funext fun h ↦
    Category.assoc (η.app h) (θ.app h) (ζ.app h))

theorem hom_ext {x y : LevelString V} {η θ : x ⟶ y}
    (w : ∀ {β γ : R} (h : β ≤ γ), η.app h = θ.app h) : η = θ :=
  Icon.ext (funext fun _ ↦ funext fun _ ↦ funext fun h ↦ w h)

/-- Restriction along a map of subsets and monotone maps in both variables. -/
def pullback (x : LevelString V) (φ : ColourMap m' m) (f : Q →o P) (g : R' →o R) :
    LevelString fun β ↦ (V (g β)).pullback φ f where
  map h := (x.map (g.monotone h)).pullback φ f
  idIso β := (LevelHom.pullbackFunctor φ f).mapIso (x.idIso (g β))
  compIso h h' :=
    (LevelHom.pullbackFunctor φ f).mapIso (x.compIso (g.monotone h) (g.monotone h'))
  assoc h h' h'' S _ _ e :=
    x.assoc (g.monotone h) (g.monotone h') (g.monotone h'') (φ.toFun S) (f.monotone e)
  id_comp h S _ _ e := x.id_comp (g.monotone h) (φ.toFun S) (f.monotone e)
  comp_id h S _ _ e := x.comp_id (g.monotone h) (φ.toFun S) (f.monotone e)

/-- Restriction of morphisms of strings. -/
def pullbackFunctor (φ : ColourMap m' m) (f : Q →o P) (g : R' →o R) :
    LevelString V ⥤ LevelString fun β ↦ (V (g β)).pullback φ f where
  obj x := x.pullback φ f g
  map η :=
    { app := fun h ↦ (LevelHom.pullbackFunctor φ f).map (η.app (g.monotone h))
      idIso_comm := fun β ↦
        congrArg (LevelHom.pullbackFunctor φ f).map (η.idIso_comm (g β))
      compIso_comm := fun h h' ↦
        congrArg (LevelHom.pullbackFunctor φ f).map
          (η.compIso_comm (g.monotone h) (g.monotone h')) }

theorem pullback_id (x : LevelString V) :
    x.pullback (ColourMap.id m) (OrderHom.id : P →o P) (OrderHom.id : R →o R) = x := rfl

/-- Icons between equal strings with equal components are equal. -/
theorem heq_of_app {V' : R → LevelData k m P} (eV : V = V') {x y : LevelString V}
    {x' y' : LevelString V'} (hx : HEq x x') (hy : HEq y y') {η : x ⟶ y} {θ : x' ⟶ y'}
    (w : ∀ {β γ : R} (h : β ≤ γ), HEq (η.app h) (θ.app h)) : HEq η θ := by
  subst eV
  cases eq_of_heq hx
  cases eq_of_heq hy
  exact heq_of_eq (hom_ext fun h ↦ eq_of_heq (w h))

theorem pullbackFunctor_id :
    pullbackFunctor (V := V) (ColourMap.id m) (OrderHom.id : P →o P) (OrderHom.id : R →o R) =
      𝟭 _ :=
  CategoryTheory.Functor.hext (fun x ↦ pullback_id x) fun x y _ ↦
    heq_of_app rfl (heq_of_eq (pullback_id x)) (heq_of_eq (pullback_id y)) fun _ ↦ HEq.rfl

theorem pullback_pullback {m'' : ℕ} {Q' R'' : Type} [Preorder Q'] [Preorder R'']
    (x : LevelString V) (φ : ColourMap m' m) (f : Q →o P) (g : R' →o R) (ψ : ColourMap m'' m')
    (f' : Q' →o Q) (g' : R'' →o R') :
    x.pullback (ψ.comp φ) (f.comp f') (g.comp g') = (x.pullback φ f g).pullback ψ f' g' := rfl

theorem pullbackFunctor_comp {m'' : ℕ} {Q' R'' : Type} [Preorder Q'] [Preorder R'']
    (φ : ColourMap m' m) (f : Q →o P) (g : R' →o R) (ψ : ColourMap m'' m') (f' : Q' →o Q)
    (g' : R'' →o R') :
    pullbackFunctor (V := V) (ψ.comp φ) (f.comp f') (g.comp g') =
      pullbackFunctor φ f g ⋙ pullbackFunctor ψ f' g' :=
  CategoryTheory.Functor.hext (fun x ↦ pullback_pullback x φ f g ψ f' g') fun x y _ ↦
    heq_of_app rfl (heq_of_eq (pullback_pullback x φ f g ψ f' g'))
      (heq_of_eq (pullback_pullback y φ f g ψ f' g')) fun _ ↦ HEq.rfl

end LevelString

end Canon

end
