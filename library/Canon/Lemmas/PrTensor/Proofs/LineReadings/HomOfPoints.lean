import Canon.Lemmas.PrTensor.Proofs.LineReadings.PointTrans
import Canon.Lemmas.PrTensor.Proofs.LineReadings.ShortChains

/-!
# Morphisms of collages from maps of points

A map of points between two collages that is given on cells by cocontinuous linear functors, which
are equivalences over the points, comes from a morphism of collages.

## Main definitions and results

* `PrTensor.PointTrans.OnCells`: functors on cells that give a map of points.
* `PrTensor.PointTrans.OnCells.toHom`: the morphism of collages.
* `PrTensor.PointTrans.OnCells.toHomIso`: its map of points is the given one.
* `PrTensor.PointTrans.exists_iso_ofHom`: the maps of points that come from
  morphisms of collages.
-/

universe w

open CategoryTheory BraidedDualizability.TensModel ComparisonTheorems.TCPresentation

noncomputable section

namespace PrTensor

variable {k : Type w} [Field k] {P : Type} [Preorder P] {B B' : Collage k P}

/-- The point with cells that are isomorphic to those of a given one. -/
def transportPoint (e : CollagePoint B) (c : ∀ (i j : P) (h : i ≤ j), B.Cell i j h)
    (u : ∀ (i j : P) (h : i ≤ j), e.cell i j h ≅ c i j h) : CollagePoint B where
  cell := c
  compIso h h' := (B.mulIso h h' (u _ _ h) (u _ _ h')).symm ≪≫ e.compIso h h' ≪≫ u _ _ _
  unitIso i := e.unitIso i ≪≫ u i i le_rfl
  compIso_assoc {i j l p} h h' h'' := by
    have e₁ := B.assoc_naturality h h' h'' (u _ _ h).inv (u _ _ h').inv (u _ _ h'').inv
    have e₂ := e.compIso_assoc h h' h''
    simp only [Iso.trans_hom, Iso.symm_hom, Collage.mulIso, ← Collage.mulHom_id_right,
      ← Collage.mulHom_id_left] at e₂ ⊢
    have a₁ : B.mulHom (h.trans h') h'' (B.mulHom h h' (u _ _ h).inv (u _ _ h').inv ≫
          (e.compIso h h').hom ≫ (u _ _ (h.trans h')).hom) (𝟙 (c l p h'')) ≫
        B.mulHom (h.trans h') h'' (u _ _ (h.trans h')).inv (u _ _ h'').inv =
      B.mulHom (h.trans h') h'' (B.mulHom h h' (u _ _ h).inv (u _ _ h').inv) (u _ _ h'').inv ≫
        B.mulHom (h.trans h') h'' (e.compIso h h').hom (𝟙 _) := by
      rw [Collage.mulHom_comp, Collage.mulHom_comp]
      simp
    have a₂ : B.mulHom h (h'.trans h'') (𝟙 (c i j h)) (B.mulHom h' h'' (u _ _ h').inv
          (u _ _ h'').inv ≫ (e.compIso h' h'').hom ≫ (u _ _ (h'.trans h'')).hom) ≫
        B.mulHom h (h'.trans h'') (u _ _ h).inv (u _ _ (h'.trans h'')).inv =
      B.mulHom h (h'.trans h'') (u _ _ h).inv (B.mulHom h' h'' (u _ _ h').inv (u _ _ h'').inv) ≫
        B.mulHom h (h'.trans h'') (𝟙 _) (e.compIso h' h'').hom := by
      rw [Collage.mulHom_comp, Collage.mulHom_comp]
      simp
    rw [reassoc_of% a₁, reassoc_of% a₂, reassoc_of% e₂, reassoc_of% e₁]
  compIso_lu {i j} h := by
    have e₂ := e.compIso_lu h
    simp only [Iso.trans_hom, Iso.symm_hom, Collage.mulIso, ← Collage.mulHom_id_right] at e₂ ⊢
    have a₁ : B.mulHom le_rfl h ((e.unitIso i).hom ≫ (u i i le_rfl).hom) (𝟙 (c i j h)) ≫
        B.mulHom le_rfl h (u i i le_rfl).inv (u _ _ h).inv =
      B.mulHom le_rfl h (𝟙 _) (u _ _ h).inv ≫ B.mulHom le_rfl h (e.unitIso i).hom (𝟙 _) := by
      rw [Collage.mulHom_comp, Collage.mulHom_comp]
      simp
    rw [reassoc_of% a₁, reassoc_of% e₂, Collage.mulHom_id_left, reassoc_of% B.lu_naturality]
    simp
  compIso_ru {i j} h := by
    have e₂ := e.compIso_ru h
    simp only [Iso.trans_hom, Iso.symm_hom, Collage.mulIso, ← Collage.mulHom_id_left] at e₂ ⊢
    have a₁ : B.mulHom h le_rfl (𝟙 (c i j h)) ((e.unitIso j).hom ≫ (u j j le_rfl).hom) ≫
        B.mulHom h le_rfl (u _ _ h).inv (u j j le_rfl).inv =
      B.mulHom h le_rfl (u _ _ h).inv (𝟙 _) ≫ B.mulHom h le_rfl (𝟙 _) (e.unitIso j).hom := by
      rw [Collage.mulHom_comp, Collage.mulHom_comp]
      simp
    rw [reassoc_of% a₁, reassoc_of% e₂, Collage.mulHom_id_right, reassoc_of% B.ru_naturality]
    simp

/-- A point is isomorphic to each point to which it is transported. -/
def transportIso (e : CollagePoint B) (c : ∀ (i j : P) (h : i ≤ j), B.Cell i j h)
    (u : ∀ (i j : P) (h : i ≤ j), e.cell i j h ≅ c i j h) : e ≅ transportPoint e c u :=
  CollagePoint.isoMk u (fun h h' => ((B.mulIso h h' (u _ _ h) (u _ _ h')).hom_inv_id_assoc _).symm)
    fun _ => rfl

/-- Functors between the cells of two collages *give* a map of points when, over each chain of two
elements, it carries a point with cell `X` to a point with cell isomorphic to the image of `X`. -/
structure PointTrans.OnCells (Φ : PointTrans B B') where
  /-- The functor on the cells at a pair of indices. -/
  app (i j : P) (h : i ≤ j) : B.Cell i j h ⥤ B'.Cell i j h
  /-- It gives the map of points over chains of two elements. -/
  iso (y : Fin 2 →o P) : Φ.functor y ⋙ CollagePoint.cellFunctor (B'.restrict y) 0 1 zero_le_one ≅
    CollagePoint.cellFunctor (B.restrict y) 0 1 zero_le_one ⋙
      app (y 0) (y 1) (y.monotone zero_le_one)

namespace PointTrans.OnCells

variable {Φ : PointTrans B B'} (F : Φ.OnCells) {r : ℕ} (x : Fin (r + 1) →o P)

/-- The cells of the image of a point. -/
def cellComparison (s : Fin 2 →o Fin (r + 1)) (e : CollagePoint (B.restrict x)) :
    ((Φ.functor x).obj e).cell (s 0) (s 1) (s.monotone zero_le_one) ≅
      (F.app (x (s 0)) (x (s 1)) (x.monotone (s.monotone zero_le_one))).obj
        (e.cell (s 0) (s 1) (s.monotone zero_le_one)) :=
  (CollagePoint.cellFunctor (B'.restrict (x.comp s)) 0 1 zero_le_one).mapIso
    ((Φ.restrictIso x s).app e) ≪≫ (F.iso (x.comp s)).app ((restrictChain B x s).obj e)

/-- The comparison of cells is natural in the point. -/
theorem cellComparison_naturality (s : Fin 2 →o Fin (r + 1)) {e e' : CollagePoint (B.restrict x)}
    (u : e ⟶ e') : ((Φ.functor x).map u).app (s 0) (s 1) (s.monotone zero_le_one) ≫
        (F.cellComparison x s e').hom =
      (F.cellComparison x s e).hom ≫
        (F.app (x (s 0)) (x (s 1)) (x.monotone (s.monotone zero_le_one))).map
          (u.app (s 0) (s 1) (s.monotone zero_le_one)) := by
  have e₁ := congrArg (fun v => CollagePoint.Hom.app v 0 1 zero_le_one)
    ((Φ.restrictIso x s).hom.naturality u)
  have e₂ := (F.iso (x.comp s)).hom.naturality ((restrictChain B x s).map u)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e₁).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e₂).trans (Category.assoc _ _ _).symm)))

/-- The comparison of cells is compatible with restriction. -/
theorem cellComparison_comp {q : ℕ} (t : Fin (q + 1) →o Fin (r + 1)) (s : Fin 2 →o Fin (q + 1))
    (e : CollagePoint (B.restrict x)) :
    (F.cellComparison x (t.comp s) e).hom =
      ((Φ.restrictIso x t).hom.app e).app (s 0) (s 1) (s.monotone zero_le_one) ≫
        (F.cellComparison (x.comp t) s ((restrictChain B x t).obj e)).hom := by
  have e₁ := congrArg (fun v => CollagePoint.Hom.app v 0 1 zero_le_one) (Φ.restrictIso_comp x t s e)
  exact (congrArg (· ≫ _) e₁).trans (Category.assoc _ _ _)

/-- The image of a point, with cells that are images of cells. -/
def imagePoint (e : CollagePoint (B.restrict x)) : CollagePoint (B'.restrict x) :=
  transportPoint ((Φ.functor x).obj e)
    (fun a b h => (F.app (x a) (x b) (x.monotone h)).obj (e.cell a b h))
    fun _ _ h => F.cellComparison x (chainPair h) e

/-- The comparison of cells depends on their indices only. -/
theorem cellComparison_pair (s : Fin 2 →o Fin (r + 1)) (e : CollagePoint (B.restrict x)) :
    F.cellComparison x (chainPair (s.monotone zero_le_one)) e = F.cellComparison x s e := by
  obtain ⟨a, b, h, rfl⟩ := exists_eq_chainPair s
  rfl

/-- The image of a morphism of points. -/
def imageHom {e e' : CollagePoint (B.restrict x)} (u : e ⟶ e') :
    F.imagePoint x e ⟶ F.imagePoint x e' :=
  let w : F.imagePoint x e ⟶ F.imagePoint x e' :=
    (transportIso _ _ _).inv ≫ (Φ.functor x).map u ≫ (transportIso _ _ _).hom
  have hw (a b : Fin (r + 1)) (h : a ≤ b) :
      w.app a b h = (F.app (x a) (x b) (x.monotone h)).map (u.app a b h) :=
    (Iso.inv_comp_eq _).2 (F.cellComparison_naturality x (chainPair h) u)
  { app a b h := (F.app (x a) (x b) (x.monotone h)).map (u.app a b h)
    comp_comm h h' := by
      rw [← hw, ← hw, ← hw]
      exact w.comp_comm h h'
    unit_comm a := by
      rw [← hw]
      exact w.unit_comm a }

/-- The image of a point commutes with restriction. -/
def imageRestrict {q : ℕ} (t : Fin (q + 1) →o Fin (r + 1)) (e : CollagePoint (B.restrict x)) :
    (restrictChain B' x t).obj (F.imagePoint x e) ⟶
      F.imagePoint (x.comp t) ((restrictChain B x t).obj e) :=
  (restrictChain B' x t).map (transportIso _ _ _).inv ≫ (Φ.restrictIso x t).hom.app e ≫
    (transportIso _ _ _).hom

/-- The comparison of the image of a point with restriction is the identity on every cell. -/
theorem imageRestrict_app {q : ℕ} (t : Fin (q + 1) →o Fin (r + 1)) (e : CollagePoint (B.restrict x))
    (a b : Fin (q + 1)) (h : a ≤ b) : (F.imageRestrict x t e).app a b h = 𝟙 _ :=
  (Iso.inv_comp_eq _).2 ((F.cellComparison_comp x t (chainPair h) e).symm.trans
    ((congrArg Iso.hom (F.cellComparison_pair x (t.comp (chainPair h)) e)).symm.trans
      (Category.comp_id _).symm))

/-- The image of the restriction of a point has the composites of its image. -/
theorem imagePoint_compIso {q : ℕ} (t : Fin (q + 1) →o Fin (r + 1))
    (e : CollagePoint (B.restrict x)) {a b c : Fin (q + 1)} (h : a ≤ b) (h' : b ≤ c) :
    ((F.imagePoint x e).compIso (t.monotone h) (t.monotone h')).hom =
      ((F.imagePoint (x.comp t) ((restrictChain B x t).obj e)).compIso h h').hom := by
  have e₁ := (F.imageRestrict x t e).comp_comm h h'
  rw [imageRestrict_app, imageRestrict_app, imageRestrict_app] at e₁
  exact (Category.comp_id _).symm.trans (e₁.trans ((congrArg (· ≫ _)
    (Collage.mulHom_id _ _ _ _ _)).trans (Category.id_comp _)))

/-- The image of the restriction of a point has the units of its image. -/
theorem imagePoint_unitIso {q : ℕ} (t : Fin (q + 1) →o Fin (r + 1))
    (e : CollagePoint (B.restrict x)) (a : Fin (q + 1)) :
    ((F.imagePoint x e).unitIso (t a)).hom =
      ((F.imagePoint (x.comp t) ((restrictChain B x t).obj e)).unitIso a).hom := by
  have e₁ := (F.imageRestrict x t e).unit_comm a
  rw [imageRestrict_app] at e₁
  exact (Category.comp_id _).symm.trans e₁

/-- There is a comparison for composites of cells that is the one of the images of points. -/
theorem exists_mu {i j l : P} (h : i ≤ j) (h' : j ≤ l) (X : B.Cell i j h) (Y : B.Cell j l h') :
    ∃ m : B'.mul h h' ((F.app i j h).obj X) ((F.app j l h').obj Y) ≅
        (F.app i l (h.trans h')).obj (B.mul h h' X Y),
      ∀ (e : CollagePoint (B.restrict (chainTriple h h'))) (α : e.cell 0 1 zero_le_one_three ⟶ X)
        (β : e.cell 1 2 one_le_two_three ⟶ Y),
        B'.mulHom h h' ((F.app i j h).map α) ((F.app j l h').map β) ≫ m.hom =
          ((F.imagePoint _ e).compIso zero_le_one_three one_le_two_three).hom ≫
            (F.app i l (h.trans h')).map ((e.compIso zero_le_one_three one_le_two_three).inv ≫
              B.mulHom h h' α β) := by
  obtain ⟨e₀, rfl, rfl⟩ := exists_point_cell_eq₂ h h' X Y
  refine ⟨(F.imagePoint _ e₀).compIso zero_le_one_three one_le_two_three ≪≫
    (F.app i l (h.trans h')).mapIso (e₀.compIso zero_le_one_three one_le_two_three).symm,
      fun e α β => ?_⟩
  obtain ⟨u, rfl, rfl⟩ := exists_app_eq₂ e e₀ α β
  have e₁ := (F.imageHom _ u).comp_comm zero_le_one_three one_le_two_three
  have e₂ : u.app 0 2 (zero_le_one_three.trans one_le_two_three) ≫
      (e₀.compIso zero_le_one_three one_le_two_three).inv =
        (e.compIso zero_le_one_three one_le_two_three).inv ≫ B.mulHom h h'
          (u.app 0 1 zero_le_one_three) (u.app 1 2 one_le_two_three) :=
    (Iso.comp_inv_eq _).2 (((Iso.eq_inv_comp _).2
      (u.comp_comm zero_le_one_three one_le_two_three)).trans (Category.assoc _ _ _).symm)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e₁).symm.trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)))
  exact ((F.app i l (h.trans h')).map_comp _ _).symm.trans
    (congrArg (F.app i l (h.trans h')).map e₂)

/-- The comparison for composites of cells. -/
def mu {i j l : P} (h : i ≤ j) (h' : j ≤ l) (X : B.Cell i j h) (Y : B.Cell j l h') :
    B'.mul h h' ((F.app i j h).obj X) ((F.app j l h').obj Y) ≅
      (F.app i l (h.trans h')).obj (B.mul h h' X Y) :=
  (F.exists_mu h h' X Y).choose

/-- The comparison for the composite of two cells is the one that every point with morphisms to the
two cells gives. -/
theorem mu_spec {i j l : P} (h : i ≤ j) (h' : j ≤ l) (X : B.Cell i j h) (Y : B.Cell j l h')
    (e : CollagePoint (B.restrict (chainTriple h h'))) (α : e.cell 0 1 zero_le_one_three ⟶ X)
    (β : e.cell 1 2 one_le_two_three ⟶ Y) :
    B'.mulHom h h' ((F.app i j h).map α) ((F.app j l h').map β) ≫ (F.mu h h' X Y).hom =
      ((F.imagePoint _ e).compIso zero_le_one_three one_le_two_three).hom ≫
        (F.app i l (h.trans h')).map ((e.compIso zero_le_one_three one_le_two_three).inv ≫
          B.mulHom h h' α β) :=
  (F.exists_mu h h' X Y).choose_spec e α β

/-- On the cells of a point the comparison for composites is that of the image of the point. -/
theorem mu_cell {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    (e : CollagePoint (B.restrict (chainTriple h h'))) :
    (F.mu h h' (e.cell 0 1 zero_le_one_three) (e.cell 1 2 one_le_two_three)).hom =
      ((F.imagePoint _ e).compIso zero_le_one_three one_le_two_three).hom ≫
        (F.app i l (h.trans h')).map (e.compIso zero_le_one_three one_le_two_three).inv := by
  have e₁ (X : B.Cell i j h) (Y : B.Cell j l h') :
      B'.mulHom h h' ((F.app i j h).map (𝟙 X)) ((F.app j l h').map (𝟙 Y)) = 𝟙 _ := by simp
  have e₂ := B.mulHom_id h h' (e.cell 0 1 zero_le_one_three) (e.cell 1 2 one_le_two_three)
  exact (Category.id_comp _).symm.trans ((congrArg (· ≫ _) (e₁ _ _)).symm.trans
    ((F.mu_spec h h' _ _ e (𝟙 _) (𝟙 _)).trans
      (congrArg (fun t => _ ≫ (F.app i l (h.trans h')).map t)
        ((congrArg (_ ≫ ·) e₂).trans (Category.comp_id _)))))

/-- The comparison for composites is the one of the image of a point. -/
theorem mu_comp (e : CollagePoint (B.restrict x)) {a b c : Fin (r + 1)} (h : a ≤ b) (h' : b ≤ c) :
    (F.mu (x.monotone h) (x.monotone h') (e.cell a b h) (e.cell b c h')).hom ≫
        (F.app (x a) (x c) (x.monotone (h.trans h'))).map (e.compIso h h').hom =
      ((F.imagePoint x e).compIso h h').hom := by
  have key : ∀ (y : Fin 3 →o P) (e : CollagePoint (B.restrict y)),
      (F.mu (y.monotone zero_le_one_three) (y.monotone one_le_two_three)
          (e.cell 0 1 zero_le_one_three) (e.cell 1 2 one_le_two_three)).hom ≫
        (F.app (y 0) (y 2) (y.monotone (zero_le_one_three.trans one_le_two_three))).map
          (e.compIso zero_le_one_three one_le_two_three).hom =
        ((F.imagePoint y e).compIso zero_le_one_three one_le_two_three).hom := by
    intro y e
    obtain ⟨i, j, l, h, h', rfl⟩ := exists_eq_chainTriple y
    refine (congrArg (· ≫ _) (F.mu_cell h h' e)).trans ((Category.assoc _ _ _).trans ?_)
    refine (congrArg (_ ≫ ·) ((Functor.map_comp _ _ _).symm.trans
      ((congrArg (F.app i l (h.trans h')).map (Iso.inv_hom_id _)).trans
        (CategoryTheory.Functor.map_id _ _)))).trans (Category.comp_id _)
  exact (key (x.comp (chainTriple h h')) ((restrictChain B x (chainTriple h h')).obj e)).trans
    (F.imagePoint_compIso x (chainTriple h h') e zero_le_one_three one_le_two_three).symm

/-- The comparison for composites is natural. -/
theorem mu_naturality {i j l : P} (h : i ≤ j) (h' : j ≤ l) {X X' : B.Cell i j h} (f : X ⟶ X')
    {Y Y' : B.Cell j l h'} (g : Y ⟶ Y') :
    B'.mulHom h h' ((F.app i j h).map f) ((F.app j l h').map g) ≫ (F.mu h h' X' Y').hom =
      (F.mu h h' X Y).hom ≫ (F.app i l (h.trans h')).map (B.mulHom h h' f g) := by
  obtain ⟨e, rfl, rfl⟩ := exists_point_cell_eq₂ h h' X Y
  rw [mu_cell]
  exact (F.mu_spec h h' _ _ e f g).trans ((congrArg (_ ≫ ·) (Functor.map_comp _ _ _)).trans
    (Category.assoc _ _ _).symm)

/-- There is a comparison for units that is the one of the images of points. -/
theorem exists_eps (i : P) : ∃ m : B'.unit i ≅ (F.app i i le_rfl).obj (B.unit i),
    ∀ e : CollagePoint (B.restrict (OrderHom.const (Fin 1) i)),
      m.hom ≫ (F.app i i le_rfl).map (e.unitIso 0).hom = ((F.imagePoint _ e).unitIso 0).hom := by
  obtain ⟨e₀⟩ := exists_point B i
  refine ⟨(F.imagePoint _ e₀).unitIso 0 ≪≫ (F.app i i le_rfl).mapIso (e₀.unitIso 0).symm,
    fun e => ?_⟩
  obtain ⟨u⟩ := exists_hom e₀ e
  have e₁ := (F.imageHom _ u).unit_comm 0
  have e₂ := (Iso.inv_comp_eq _).2 (u.unit_comm 0).symm
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (((F.app i i le_rfl).map_comp _ _).symm.trans (congrArg (F.app i i le_rfl).map e₂))).trans e₁)

/-- The comparison for units. -/
def eps (i : P) : B'.unit i ≅ (F.app i i le_rfl).obj (B.unit i) :=
  (F.exists_eps i).choose

/-- The comparison for units is the one of the image of a point. -/
theorem eps_comp (e : CollagePoint (B.restrict x)) (a : Fin (r + 1)) :
    (F.eps (x a)).hom ≫ (F.app (x a) (x a) le_rfl).map (e.unitIso a).hom =
      ((F.imagePoint x e).unitIso a).hom :=
  ((F.exists_eps (x a)).choose_spec
    ((restrictChain B x (OrderHom.const (Fin 1) a)).obj e)).trans
      (F.imagePoint_unitIso x (OrderHom.const (Fin 1) a) e 0).symm

/-- The comparison for composites is natural in the first cell. -/
theorem mu_naturality_left {i j l : P} (h : i ≤ j) (h' : j ≤ l) {X X' : B.Cell i j h} (f : X ⟶ X')
    (Y : B.Cell j l h') :
    B'.mulRight h h' ((F.app i j h).map f) ((F.app j l h').obj Y) ≫ (F.mu h h' X' Y).hom =
      (F.mu h h' X Y).hom ≫ (F.app i l (h.trans h')).map (B.mulRight h h' f Y) := by
  rw [← Collage.mulHom_id_right, ← Collage.mulHom_id_right, ← CategoryTheory.Functor.map_id,
    mu_naturality]

/-- The comparison for composites is natural in the second cell. -/
theorem mu_naturality_right {i j l : P} (h : i ≤ j) (h' : j ≤ l) (X : B.Cell i j h)
    {Y Y' : B.Cell j l h'} (g : Y ⟶ Y') :
    B'.mulLeft h h' ((F.app i j h).obj X) ((F.app j l h').map g) ≫ (F.mu h h' X Y').hom =
      (F.mu h h' X Y).hom ≫ (F.app i l (h.trans h')).map (B.mulLeft h h' X g) := by
  rw [← Collage.mulHom_id_left, ← Collage.mulHom_id_left, ← CategoryTheory.Functor.map_id,
    mu_naturality]

/-- The comparison for composites is associative if it is so after identifying composites. -/
theorem mu_assoc_of_iso {i j l p : P} (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p) {X : B.Cell i j h}
    {Y : B.Cell j l h'} {Z : B.Cell l p h''} {V : B.Cell i l (h.trans h')}
    {W : B.Cell j p (h'.trans h'')} {U : B.Cell i p ((h.trans h').trans h'')}
    (c₁ : B.mul h h' X Y ≅ V) (c₂ : B.mul h' h'' Y Z ≅ W) (c₃ : B.mul (h.trans h') h'' V Z ≅ U)
    (c₄ : B.mul h (h'.trans h'') X W ≅ U)
    (hc : B.mulRight (h.trans h') h'' c₁.hom Z ≫ c₃.hom =
      (B.assoc h h' h'' X Y Z).hom ≫ B.mulLeft h (h'.trans h'') X c₂.hom ≫ c₄.hom)
    (hm : B'.mulRight (h.trans h') h'' ((F.mu h h' X Y).hom ≫ (F.app _ _ _).map c₁.hom)
          ((F.app _ _ _).obj Z) ≫ (F.mu (h.trans h') h'' V Z).hom ≫ (F.app _ _ _).map c₃.hom =
      (B'.assoc h h' h'' _ _ _).hom ≫ B'.mulLeft h (h'.trans h'') ((F.app _ _ _).obj X)
        ((F.mu h' h'' Y Z).hom ≫ (F.app _ _ _).map c₂.hom) ≫
          (F.mu h (h'.trans h'') X W).hom ≫ (F.app _ _ _).map c₄.hom) :
    B'.mulRight (h.trans h') h'' (F.mu h h' X Y).hom ((F.app l p h'').obj Z) ≫
        (F.mu (h.trans h') h'' (B.mul h h' X Y) Z).hom ≫
          (F.app i p ((h.trans h').trans h'')).map (B.assoc h h' h'' X Y Z).hom =
      (B'.assoc h h' h'' ((F.app i j h).obj X) ((F.app j l h').obj Y) ((F.app l p h'').obj Z)).hom ≫
        B'.mulLeft h (h'.trans h'') ((F.app i j h).obj X) (F.mu h' h'' Y Z).hom ≫
          (F.mu h (h'.trans h'') X (B.mul h' h'' Y Z)).hom := by
  have e₁ := F.mu_naturality_left (h.trans h') h'' c₁.hom Z
  have e₂ := F.mu_naturality_right h (h'.trans h'') X c₂.hom
  rw [Collage.mulRight_comp, Collage.mulLeft_comp, Category.assoc, Category.assoc, reassoc_of% e₁,
    reassoc_of% e₂, ← Functor.map_comp, hc, ← Functor.map_comp, Functor.map_comp] at hm
  rw [← cancel_mono ((F.app i p ((h.trans h').trans h'')).map
    (B.mulLeft h (h'.trans h'') X c₂.hom ≫ c₄.hom))]
  simpa only [Category.assoc] using hm

/-- The comparison for composites is unital on the left if it is so after identifying the unit. -/
theorem mu_lu_of_iso {i j : P} (h : i ≤ j) {X : B.Cell i j h} {U : B.Cell i i le_rfl}
    (c : B.unit i ≅ U) (m : B.mul le_rfl h U X ≅ X)
    (hc : B.mulRight le_rfl h c.hom X ≫ m.hom = (B.lu h X).hom)
    (hm : B'.mulRight le_rfl h ((F.eps i).hom ≫ (F.app i i le_rfl).map c.hom)
        ((F.app i j h).obj X) ≫ (F.mu le_rfl h U X).hom ≫ (F.app i j h).map m.hom =
      (B'.lu h ((F.app i j h).obj X)).hom) :
    B'.mulRight le_rfl h (F.eps i).hom ((F.app i j h).obj X) ≫
        (F.mu le_rfl h (B.unit i) X).hom ≫ (F.app i j h).map (B.lu h X).hom =
      (B'.lu h ((F.app i j h).obj X)).hom := by
  have e₁ := F.mu_naturality_left le_rfl h c.hom X
  rw [← hc, ← hm, Functor.map_comp, Collage.mulRight_comp, Category.assoc, reassoc_of% e₁]

/-- The comparison for composites is unital on the right if it is so after identifying the
unit. -/
theorem mu_ru_of_iso {i j : P} (h : i ≤ j) {X : B.Cell i j h} {U : B.Cell j j le_rfl}
    (c : B.unit j ≅ U) (m : B.mul h le_rfl X U ≅ X)
    (hc : B.mulLeft h le_rfl X c.hom ≫ m.hom = (B.ru h X).hom)
    (hm : B'.mulLeft h le_rfl ((F.app i j h).obj X) ((F.eps j).hom ≫ (F.app j j le_rfl).map c.hom) ≫
      (F.mu h le_rfl X U).hom ≫ (F.app i j h).map m.hom = (B'.ru h ((F.app i j h).obj X)).hom) :
    B'.mulLeft h le_rfl ((F.app i j h).obj X) (F.eps j).hom ≫
        (F.mu h le_rfl X (B.unit j)).hom ≫ (F.app i j h).map (B.ru h X).hom =
      (B'.ru h ((F.app i j h).obj X)).hom := by
  have e₁ := F.mu_naturality_right h le_rfl X c.hom
  rw [← hc, ← hm, Functor.map_comp, Collage.mulLeft_comp, Category.assoc, reassoc_of% e₁]

/-- The morphism of collages of a map of points. -/
def toHom (hF : ∀ i j h, Canon.IsCocontinuousLinear k (F.app i j h))
    (hF' : ∀ i, (F.app i i le_rfl).IsEquivalence) : CollageHom B B' where
  app := F.app
  cocontinuous := hF
  isEquivalence := hF'
  μ := F.mu
  ε := F.eps
  μ_naturality_left := F.mu_naturality_left
  μ_naturality_right := F.mu_naturality_right
  μ_assoc h h' h'' X Y Z := by
    obtain ⟨e, rfl, rfl, rfl⟩ := exists_point_cell_eq₃ h h' h'' X Y Z
    refine F.mu_assoc_of_iso h h' h'' (e.compIso zero_le_one_four one_le_two_four)
      (e.compIso one_le_two_four two_le_three_four)
      (e.compIso (zero_le_one_four.trans one_le_two_four) two_le_three_four)
      (e.compIso zero_le_one_four (one_le_two_four.trans two_le_three_four))
      (e.compIso_assoc zero_le_one_four one_le_two_four two_le_three_four) ?_
    have e₁ := (F.imagePoint _ e).compIso_assoc zero_le_one_four one_le_two_four
      two_le_three_four
    rw [← mu_comp, ← mu_comp, ← mu_comp, ← mu_comp] at e₁
    exact e₁
  μ_lu h X := by
    obtain ⟨e, rfl⟩ := exists_point_cell_eq (chainPair h) X
    refine F.mu_lu_of_iso h (e.unitIso 0) (e.compIso le_rfl zero_le_one)
      (e.compIso_lu zero_le_one) ?_
    have e₁ := (F.imagePoint _ e).compIso_lu zero_le_one
    rw [← mu_comp, ← eps_comp] at e₁
    exact e₁
  μ_ru h X := by
    obtain ⟨e, rfl⟩ := exists_point_cell_eq (chainPair h) X
    refine F.mu_ru_of_iso h (e.unitIso 1) (e.compIso zero_le_one le_rfl)
      (e.compIso_ru zero_le_one) ?_
    have e₁ := (F.imagePoint _ e).compIso_ru zero_le_one
    rw [← mu_comp, ← eps_comp] at e₁
    exact e₁

variable (hF : ∀ i j h, Canon.IsCocontinuousLinear k (F.app i j h))
  (hF' : ∀ i, (F.app i i le_rfl).IsEquivalence)

/-- The comparison of the images of a point under a map of points and its morphism of collages. -/
def toHomPointIso (e : CollagePoint (B.restrict x)) :
    (Φ.functor x).obj e ≅ CollagePoint.pushObj ((F.toHom hF hF').restrict x) e :=
  transportIso _ _ (fun _ _ h => F.cellComparison x (chainPair h) e) ≪≫
    CollagePoint.isoMk (fun _ _ _ => Iso.refl _)
      (fun h h' => (Category.comp_id _).trans ((F.mu_comp x e h h').symm.trans
        ((congrArg (· ≫ _) (Collage.mulHom_id _ _ _ _ _)).trans (Category.id_comp _)).symm))
      (fun a => (Category.comp_id _).trans (F.eps_comp x e a).symm)

/-- The comparison of the images of a point is on each cell the comparison of cells. -/
theorem toHomPointIso_app (e : CollagePoint (B.restrict x)) (a b : Fin (r + 1)) (h : a ≤ b) :
    (F.toHomPointIso x hF hF' e).hom.app a b h = (F.cellComparison x (chainPair h) e).hom :=
  Category.comp_id _

/-- A map of points is that of its morphism of collages. -/
def toHomIso : Φ ≅ (PointTrans.ofHom B B').obj (F.toHom hF hF') :=
  PointTrans.isoMk
    (fun x => NatIso.ofComponents (F.toHomPointIso x hF hF') fun {e e'} u =>
      CollagePoint.hom_ext fun a b h =>
        (congrArg (_ ≫ ·) (F.toHomPointIso_app x hF hF' e' a b h)).trans
          ((F.cellComparison_naturality x (chainPair h) u).trans
            (congrArg (· ≫ _) (F.toHomPointIso_app x hF hF' e a b h)).symm))
    fun x t e => CollagePoint.hom_ext fun a b h =>
      (Category.comp_id _).trans ((F.toHomPointIso_app x hF hF' e _ _ (t.monotone h)).trans
        ((congrArg Iso.hom (F.cellComparison_pair x (t.comp (chainPair h)) e)).trans
          ((F.cellComparison_comp x t (chainPair h) e).trans
            (congrArg (_ ≫ ·) (F.toHomPointIso_app (x.comp t) hF hF'
              ((restrictChain B x t).obj e) a b h)).symm)))

end PointTrans.OnCells

/-- A map of points comes from a morphism of collages when it is given by cocontinuous linear
functors over the chains of two elements and is an equivalence over each element. -/
theorem PointTrans.exists_iso_ofHom (Φ : PointTrans B B')
    (hΦ : ∀ (i j : P) (h : i ≤ j), ∃ F : B.Cell i j h ⥤ B'.Cell i j h,
      Canon.IsCocontinuousLinear k F ∧ Nonempty (Φ.functor (chainPair h) ⋙
          CollagePoint.cellFunctor (B'.restrict (chainPair h)) 0 1 zero_le_one ≅
        CollagePoint.cellFunctor (B.restrict (chainPair h)) 0 1 zero_le_one ⋙ F))
    (hΦ' : ∀ i, (Φ.functor (chainPair (le_refl i))).IsEquivalence) :
    ∃ G : CollageHom B B', Nonempty (Φ ≅ (PointTrans.ofHom B B').obj G) := by
  choose F hF κ using hΦ
  let F' : Φ.OnCells :=
    { app := F
      iso y := Classical.choice (by
        obtain ⟨i, j, h, rfl⟩ := exists_eq_chainPair y
        exact κ i j h) }
  refine ⟨F'.toHom hF fun i => ?_, ⟨F'.toHomIso hF _⟩⟩
  have := hΦ' i
  have := isEquivalence_cellFunctor B (chainPair (le_refl i))
  have := isEquivalence_cellFunctor B' (chainPair (le_refl i))
  have h := Functor.isEquivalence_of_iso (κ i i (le_refl i)).some
  exact @Functor.isEquivalence_of_comp_left _ _ _ _ _ _
    (CollagePoint.cellFunctor (B.restrict (chainPair (le_refl i))) 0 1 zero_le_one)
    (F i i le_rfl) _ h

end PrTensor
