import Canon.Other.Proofs.HigherCategory.Quasicategory.OverVertex
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Partial sections over a simplicial set over a nerve

For a simplicial set `X` over the nerve of `I` and an object `c`, a simplex over `c` is a simplex
of `X` with the arrows of a cone from its chain in `I` to `c`. A section of a diagram `F` on part
of `X` gives values at these in `F c`, naturally in the simplex and in `c`.

## Main definitions

* `Canon.RelativeExtension.over`
* `Canon.RelativeExtension.PartialSection`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

universe u

namespace Canon.RelativeExtension

variable {I : Type} [SmallCategory I] {X : SSet.{u}}
  (p : X ⟶ SSet.uliftFunctor.{u, 0}.obj (nerve I))

/-- The chain in `I` under a simplex. -/
abbrev baseChain {m : SimplexCategoryᵒᵖ} (σ : X.obj m) : ComposableArrows I m.unop.len :=
  (p.app m σ).down

theorem baseChain_map {m m' : SimplexCategoryᵒᵖ} (g : m ⟶ m') (σ : X.obj m) :
    baseChain p (X.map g σ) =
      (baseChain p σ).whiskerLeft g.unop.toOrderHom.monotone.functor :=
  congrArg ULift.down (NatTrans.naturality_apply p g σ)

/-- The simplices over an object. -/
def over (c : I) : (X ⊗ SSet.uliftFunctor.{u, 0}.obj (nerve (Over c))).Subcomplex where
  obj _ := {x | (nerveMap (Over.forget c)).app _ x.2.down = baseChain p x.1}
  map {m m'} g x hx := by
    show (nerveMap (Over.forget c)).app m' ((nerve (Over c)).map g x.2.down) =
      baseChain p (X.map g x.1)
    rw [baseChain_map]
    exact congrArg (fun t : ComposableArrows I m.unop.len ↦
      t.whiskerLeft g.unop.toOrderHom.monotone.functor) hx

variable {p}

/-- The simplex of `X` under one over an object. -/
abbrev under {c : I} {m : SimplexCategoryᵒᵖ} (x : (over p c : SSet.{u}).obj m) : X.obj m :=
  x.1.1

/-- The chain over the object. -/
abbrev cone {c : I} {m : SimplexCategoryᵒᵖ} (x : (over p c : SSet.{u}).obj m) :
    ComposableArrows (Over c) m.unop.len :=
  x.1.2.down

variable (p) in
/-- Simplices over an object pushed along an arrow. -/
def overMap {c c' : I} (h : c ⟶ c') : (over p c : SSet.{u}) ⟶ over p c' where
  app m := ↾fun x ↦ ⟨(under x, ⟨(nerveMap (Over.map h)).app m (cone x)⟩), x.2⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

theorem forget_cone {c : I} {m : SimplexCategoryᵒᵖ} (x : (over p c : SSet.{u}).obj m) :
    cone x ⋙ Over.forget c = baseChain p (under x) :=
  x.2

/-- The arrow to the object from the last vertex. -/
def lastHom {c : I} {m : SimplexCategoryᵒᵖ} (x : (over p c : SSet.{u}).obj m) :
    (baseChain p (under x)).obj (Fin.last m.unop.len) ⟶ c :=
  eqToHom (Functor.congr_obj (forget_cone x).symm _) ≫ (cone x).right.hom

/-- The chain over an object given by a chain and an arrow from its last object. -/
def chainOver {c : I} {m : ℕ} (b : ComposableArrows I m) (φ : b.obj (Fin.last m) ⟶ c) :
    ComposableArrows (Over c) m where
  obj i := Over.mk (b.map (homOfLE (Fin.le_last i)) ≫ φ)
  map {i j} f := Over.homMk (b.map f) (by
    show b.map f ≫ b.map _ ≫ φ = b.map _ ≫ φ
    rw [← Category.assoc, ← b.map_comp]
    rfl)
  map_id i := Over.OverMorphism.ext (b.map_id i)
  map_comp f g := Over.OverMorphism.ext (b.map_comp f g)

theorem overHom_heq {c : I} {a b a' b' : Over c} (ha : a = a') (hb : b = b') (f : a ⟶ b)
    (g : a' ⟶ b') (h : HEq f.left g.left) : HEq f g := by
  subst ha hb
  exact heq_of_eq (Over.OverMorphism.ext (eq_of_heq h))

theorem eq_chainOver {c : I} {m : ℕ} (e : ComposableArrows (Over c) m) :
    e = chainOver (e ⋙ Over.forget c) e.right.hom := by
  have hobj : ∀ i, e.obj i = Over.mk ((e ⋙ Over.forget c).map (homOfLE (Fin.le_last i)) ≫
      e.right.hom) := fun i ↦ congrArg Over.mk (Over.w (e.map (homOfLE (Fin.le_last i)))).symm
  exact CategoryTheory.Functor.hext hobj fun i j f ↦ overHom_heq (hobj i) (hobj j) _ _ HEq.rfl

variable (p) in
/-- The simplex over `c` given by a simplex and an arrow from its last vertex. -/
def mk {c : I} {m : SimplexCategoryᵒᵖ} (σ : X.obj m)
    (φ : (baseChain p σ).obj (Fin.last m.unop.len) ⟶ c) : (over p c : SSet.{u}).obj m :=
  ⟨(σ, ⟨chainOver (baseChain p σ) φ⟩), rfl⟩

theorem lastHom_mk {c : I} {m : SimplexCategoryᵒᵖ} (σ : X.obj m)
    (φ : (baseChain p σ).obj (Fin.last m.unop.len) ⟶ c) : lastHom (mk p σ φ) = φ := by
  show 𝟙 _ ≫ (baseChain p σ).map (homOfLE (Fin.le_last _)) ≫ φ = φ
  rw [Category.id_comp, show homOfLE (Fin.le_last (Fin.last m.unop.len)) = 𝟙 _ from rfl,
    CategoryTheory.Functor.map_id, Category.id_comp]

/-- A simplex over an object is given by its simplex and its last arrow. -/
theorem eq_mk {c : I} {m : SimplexCategoryᵒᵖ} (x : (over p c : SSet.{u}).obj m) :
    x = mk p (under x) (lastHom x) := by
  obtain ⟨⟨σ, ⟨e⟩⟩, hx⟩ := x
  refine Subtype.ext (Prod.ext rfl (ULift.ext _ _ ?_))
  have hx' : (e : ComposableArrows (Over c) m.unop.len) ⋙ Over.forget c = baseChain p σ := hx
  show (e : ComposableArrows (Over c) m.unop.len) =
    chainOver (baseChain p σ) (eqToHom (Functor.congr_obj hx'.symm _) ≫ e.right.hom)
  revert hx'
  generalize baseChain p σ = b
  rintro rfl
  exact (eq_chainOver (e : ComposableArrows (Over c) m.unop.len)).trans
    (congrArg (chainOver _) (Category.id_comp _).symm)

theorem overMap_mk {c c' : I} (h : c ⟶ c') {m : SimplexCategoryᵒᵖ} (σ : X.obj m)
    (φ : (baseChain p σ).obj (Fin.last m.unop.len) ⟶ c) :
    (overMap p h).app m (mk p σ φ) = mk p σ (φ ≫ h) := by
  refine Subtype.ext (Prod.ext rfl (ULift.ext _ _ ?_))
  have hobj : ∀ i, Over.mk (((baseChain p σ).map (homOfLE (Fin.le_last i)) ≫ φ) ≫ h) =
      Over.mk ((baseChain p σ).map (homOfLE (Fin.le_last i)) ≫ φ ≫ h) :=
    fun i ↦ congrArg Over.mk (Category.assoc _ φ h)
  exact CategoryTheory.Functor.hext hobj fun i j f ↦ overHom_heq (hobj i) (hobj j) _ _ HEq.rfl

variable (p) in
/-- The arrow between the last vertices of a simplex and one of its images. -/
def restrictHom {m m' : SimplexCategoryᵒᵖ} (g : m ⟶ m') (σ : X.obj m) :
    (baseChain p (X.map g σ)).obj (Fin.last m'.unop.len) ⟶
      (baseChain p σ).obj (Fin.last m.unop.len) :=
  eqToHom (Functor.congr_obj (baseChain_map p g σ) _) ≫
    (baseChain p σ).map (homOfLE (Fin.le_last _))

theorem map_mk {c : I} {m m' : SimplexCategoryᵒᵖ} (g : m ⟶ m') (σ : X.obj m)
    (φ : (baseChain p σ).obj (Fin.last m.unop.len) ⟶ c) :
    (over p c : SSet.{u}).map g (mk p σ φ) = mk p (X.map g σ) (restrictHom p g σ ≫ φ) := by
  refine (eq_mk _).trans (congrArg (mk p (X.map g σ)) ?_)
  show eqToHom _ ≫ (baseChain p σ).map (homOfLE (Fin.le_last _)) ≫ φ = _
  exact (Category.assoc _ _ _).symm

theorem lastHom_map {c : I} {m m' : SimplexCategoryᵒᵖ} (g : m ⟶ m')
    (x : (over p c : SSet.{u}).obj m) :
    lastHom ((over p c : SSet.{u}).map g x) = restrictHom p g (under x) ≫ lastHom x := by
  obtain ⟨σ, φ, rfl⟩ : ∃ σ φ, x = mk p σ φ := ⟨_, _, eq_mk x⟩
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (restrictHom p g σ ≫ ·) (lastHom_mk σ φ).symm)

variable (p) in
/-- Values of a diagram at the simplices over objects whose simplex has a property, natural in
the simplex and in the object. -/
structure PartialSection (F : I ⥤ SSet.{u}) (S : ∀ {m : SimplexCategoryᵒᵖ}, X.obj m → Prop) where
  /-- The value. -/
  val (c : I) {m : SimplexCategoryᵒᵖ} (x : (over p c : SSet.{u}).obj m) (h : S (under x)) :
    (F.obj c).obj m
  val_map {c : I} {m m' : SimplexCategoryᵒᵖ} (g : m ⟶ m') (x : (over p c : SSet.{u}).obj m)
    (h : S (under x)) (h' : S (X.map g (under x))) :
      val c ((over p c : SSet.{u}).map g x) h' = (F.obj c).map g (val c x h)
  val_push {c c' : I} (a : c ⟶ c') {m : SimplexCategoryᵒᵖ} (x : (over p c : SSet.{u}).obj m)
    (h : S (under x)) : val c' ((overMap p a).app m x) h = (F.map a).app m (val c x h)

variable {F : I ⥤ SSet.{u}} {S : ∀ {m : SimplexCategoryᵒᵖ}, X.obj m → Prop}

theorem PartialSection.val_congr (Φ : PartialSection p F S) {c : I} {m : SimplexCategoryᵒᵖ}
    {x y : (over p c : SSet.{u}).obj m} (e : x = y) (h : S (under x)) (h' : S (under y)) :
    Φ.val c x h = Φ.val c y h' := by
  subst e
  rfl

end Canon.RelativeExtension
