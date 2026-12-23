import Canon.Other.Proofs.Lemmas.Category.RightExactLinear
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.ColourInduction
import Mathlib.CategoryTheory.Pi.Basic

/-!
# Tuples of cells at the points of a colour

For a family of collages on the same points, a cell of a colour is a tuple of cells, one at each of
its points. Tuples compose pointwise, restrict strictly to smaller colours and, along a splitting,
are pairs of tuples. A functor of tuples is multilinear if it is right exact linear along every
functor which is the identity at one point and constant at the others.

## Main definitions

* `Canon.TupleCell`: the category of tuples of cells;
* `Canon.TupleCell.split`: the equivalence of tuples with pairs of tuples along a splitting;
* `Canon.TupleCell.IsMultilinear`: multilinearity of a functor of tuples.

Original citation: Segal, Categories and cohomology theories.
See more: Deligne, Catégories tannakiennes, Section 5; Casselman, Compact groups as algebraic
groups; Kong, Zheng, Semisimple and separable algebras in multi-fusion categories, arXiv:1706.06904,
Remark 2.9 (after Segal, 1974).
-/

noncomputable section

open CategoryTheory Limits

namespace Canon

universe w

variable {k : Type w} [Field k] {m : ℕ} {P : Type} [Preorder P] (B : Fin m → Collage k P)

/-- The tuples of cells at the points of a colour. -/
abbrev TupleCell (S : Fin m → Bool) (i j : P) (h : i ≤ j) : Type w :=
  ∀ s : { s : Fin m // S s = true }, (B s.1).Cell i j h

namespace TupleCell

variable {B} {S T U W : Fin m → Bool}

/-- Pointwise composition of tuples. -/
def mul {i j l : P} (h : i ≤ j) (h' : j ≤ l) (x : TupleCell B S i j h) (y : TupleCell B S j l h') :
    TupleCell B S i l (h.trans h') :=
  fun s ↦ (B s.1).mul h h' (x s) (y s)

/-- Pointwise composition of morphisms of tuples. -/
def mulHom {i j l : P} (h : i ≤ j) (h' : j ≤ l) {x x' : TupleCell B S i j h} (f : x ⟶ x')
    {y y' : TupleCell B S j l h'} (g : y ⟶ y') : mul h h' x y ⟶ mul h h' x' y' :=
  fun s ↦ (B s.1).mulHom h h' (f s) (g s)

variable (B S) in
/-- The tuple of units. -/
def unit (i : P) : TupleCell B S i i le_rfl :=
  fun s ↦ (B s.1).unit i

/-- Pointwise associators. -/
def assoc {i j l p : P} (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p) (x : TupleCell B S i j h)
    (y : TupleCell B S j l h') (z : TupleCell B S l p h'') :
    mul (h.trans h') h'' (mul h h' x y) z ≅ mul h (h'.trans h'') x (mul h' h'' y z) :=
  Pi.isoMk fun s ↦ (B s.1).assoc h h' h'' (x s) (y s) (z s)

/-- Pointwise left unitors. -/
def lu {i j : P} (h : i ≤ j) (x : TupleCell B S i j h) : mul le_rfl h (unit B S i) x ≅ x :=
  Pi.isoMk fun s ↦ (B s.1).lu h (x s)

/-- Pointwise right unitors. -/
def ru {i j : P} (h : i ≤ j) (x : TupleCell B S i j h) : mul h le_rfl x (unit B S j) ≅ x :=
  Pi.isoMk fun s ↦ (B s.1).ru h (x s)

/-- The restriction of tuples to a smaller colour. -/
@[simps]
def restrict (hT : ∀ s, T s = true → S s = true) (i j : P) (h : i ≤ j) :
    TupleCell B S i j h ⥤ TupleCell B T i j h where
  obj x s := x ⟨s.1, hT s.1 s.2⟩
  map f s := f ⟨s.1, hT s.1 s.2⟩

/-- The restriction of tuples to the first part of a splitting. -/
abbrev left (d : IsColourSum T U W) (i j : P) (h : i ≤ j) :
    TupleCell B W i j h ⥤ TupleCell B T i j h :=
  restrict (fun _ ↦ d.apply_left) i j h

/-- The restriction of tuples to the second part of a splitting. -/
abbrev right (d : IsColourSum T U W) (i j : P) (h : i ≤ j) :
    TupleCell B W i j h ⥤ TupleCell B U i j h :=
  restrict (fun _ ↦ d.apply_right) i j h

variable (B) in
/-- A tuple on a splitting is a pair of tuples on its parts. -/
def split (d : IsColourSum T U W) (i j : P) (h : i ≤ j) :
    TupleCell B W i j h ⥤ TupleCell B T i j h × TupleCell B U i j h :=
  (restrict (fun _ ↦ d.apply_left) i j h).prod' (restrict (fun _ ↦ d.apply_right) i j h)

instance (d : IsColourSum T U W) (i j : P) (h : i ≤ j) : (split B d i j h).Faithful where
  map_injective {x y f g} e := funext fun s ↦ by
    rcases d.apply_or s.2 with hs | hs
    · exact congrFun (congrArg Prod.fst e) ⟨s.1, hs⟩
    · exact congrFun (congrArg Prod.snd e) ⟨s.1, hs⟩

instance (d : IsColourSum T U W) (i j : P) (h : i ≤ j) : (split B d i j h).Full where
  map_surjective {x y} f :=
    ⟨fun s ↦ if hs : T s.1 = true then f.1 ⟨s.1, hs⟩
      else f.2 ⟨s.1, (d.apply_or s.2).resolve_left hs⟩,
      Prod.ext (funext fun s ↦ dif_pos s.2) (funext fun s ↦ dif_neg (fun hs ↦ by
        have := d.apply_disjoint hs
        rw [s.2] at this
        cases this))⟩

instance (d : IsColourSum T U W) (i j : P) (h : i ≤ j) : (split B d i j h).EssSurj where
  mem_essImage y :=
    ⟨fun s ↦ if hs : T s.1 = true then y.1 ⟨s.1, hs⟩
      else y.2 ⟨s.1, (d.apply_or s.2).resolve_left hs⟩,
      ⟨Iso.prod (Pi.isoMk fun s ↦ eqToIso (dif_pos s.2))
        (Pi.isoMk fun s ↦ eqToIso (dif_neg (fun hs ↦ by
          have := d.apply_disjoint hs
          rw [s.2] at this
          cases this)))⟩⟩

instance (d : IsColourSum T U W) (i j : P) (h : i ≤ j) : (split B d i j h).IsEquivalence where

/-- A functor of tuples is right exact linear in each of its arguments. -/
def IsMultilinear {i j : P} {h : i ≤ j} {A : Type w} [Category.{w} A] [Abelian A] [Linear k A]
    (F : TupleCell B S i j h ⥤ A) : Prop :=
  ∀ (s : { s : Fin m // S s = true }) (ι : (B s.1).Cell i j h ⥤ TupleCell B S i j h),
    Nonempty (ι ⋙ Pi.eval _ s ≅ 𝟭 _) →
    (∀ t, t ≠ s → ∃ c, Nonempty (ι ⋙ Pi.eval _ t ≅ (Functor.const _).obj c)) →
      IsRightExactLinear k (ι ⋙ F)

namespace IsMultilinear

variable {i j : P} {h : i ≤ j} {A : Type w} [Category.{w} A] [Abelian A] [Linear k A]
  {F : TupleCell B S i j h ⥤ A}

/-- A multilinear functor followed by a right exact linear one is multilinear. -/
theorem comp (hF : IsMultilinear F) {A' : Type w} [Category.{w} A'] [Abelian A'] [Linear k A']
    {G : A ⥤ A'} (hG : IsRightExactLinear k G) : IsMultilinear (F ⋙ G) := fun s ι h₁ h₂ ↦
  ((hF s ι h₁ h₂).comp hG).of_iso (Functor.associator _ _ _)

theorem of_iso (hF : IsMultilinear F) {F' : TupleCell B S i j h ⥤ A} (e : F ≅ F') :
    IsMultilinear F' := fun s ι h₁ h₂ ↦ (hF s ι h₁ h₂).of_iso (Functor.isoWhiskerLeft ι e)

variable {F' : TupleCell B W i j h ⥤ A}

/-- A functor constant at every point of a colour is constant. -/
theorem nonempty_iso_const {C : Type w} [Category.{w} C] (H : C ⥤ TupleCell B S i j h)
    (hH : ∀ t, ∃ c, Nonempty (H ⋙ Pi.eval _ t ≅ (Functor.const _).obj c)) :
    ∃ c, Nonempty (H ≅ (Functor.const _).obj c) := by
  choose c e using hH
  exact ⟨c, ⟨NatIso.ofComponents (fun X ↦ Pi.isoMk fun t ↦ (e t).some.app X)
    fun f ↦ funext fun t ↦ (e t).some.hom.naturality f⟩⟩

/-- Along a splitting a multilinear functor is one in the second part, the first being fixed. -/
theorem curry_obj (hF : IsMultilinear F') (d : IsColourSum T U W) (x : TupleCell B T i j h) :
    IsMultilinear ((Functor.curry.obj ((split B d i j h).inv ⋙ F')).obj x) := fun s ι h₁ h₂ ↦ by
  let R := split B d i j h
  let H : (B s.1).Cell i j h ⥤ TupleCell B W i j h :=
    ((Functor.const _).obj x).prod' ι ⋙ R.inv
  let e : H ⋙ R ≅ ((Functor.const _).obj x).prod' ι :=
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ R.asEquivalence.counitIso ≪≫ Functor.rightUnitor _
  refine (hF ⟨s.1, d.apply_right s.2⟩ H ?_ fun t ht ↦ ?_).of_iso
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ by simp)
  · obtain ⟨a⟩ := h₁
    exact ⟨Functor.isoWhiskerRight e (CategoryTheory.Prod.snd _ _ ⋙ Pi.eval _ s) ≪≫ a⟩
  · by_cases hT : T t.1 = true
    · exact ⟨x ⟨t.1, hT⟩, ⟨Functor.isoWhiskerRight e
        (CategoryTheory.Prod.fst _ _ ⋙ Pi.eval _ (⟨t.1, hT⟩ : { s // T s = true }))⟩⟩
    · have hU : U t.1 = true := (d.apply_or t.2).resolve_left hT
      obtain ⟨c, ⟨a⟩⟩ := h₂ ⟨t.1, hU⟩ fun e ↦ ht (Subtype.ext (congrArg Subtype.val e :))
      exact ⟨c, ⟨Functor.isoWhiskerRight e
        (CategoryTheory.Prod.snd _ _ ⋙ Pi.eval _ (⟨t.1, hU⟩ : { s // U s = true })) ≪≫ a⟩⟩

/-- Along a splitting a multilinear functor is one in the first part, the second being fixed. -/
theorem curry_flip_obj (hF : IsMultilinear F') (d : IsColourSum T U W)
    (y : TupleCell B U i j h) :
    IsMultilinear ((Functor.curry.obj ((split B d i j h).inv ⋙ F')).flip.obj y) :=
  fun s ι h₁ h₂ ↦ by
  let R := split B d i j h
  let H : (B s.1).Cell i j h ⥤ TupleCell B W i j h :=
    ι.prod' ((Functor.const _).obj y) ⋙ R.inv
  let e : H ⋙ R ≅ ι.prod' ((Functor.const _).obj y) :=
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ R.asEquivalence.counitIso ≪≫ Functor.rightUnitor _
  refine (hF ⟨s.1, d.apply_left s.2⟩ H ?_ fun t ht ↦ ?_).of_iso
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ by simp)
  · obtain ⟨a⟩ := h₁
    exact ⟨Functor.isoWhiskerRight e (CategoryTheory.Prod.fst _ _ ⋙ Pi.eval _ s) ≪≫ a⟩
  · by_cases hT : T t.1 = true
    · obtain ⟨c, ⟨a⟩⟩ := h₂ ⟨t.1, hT⟩ fun e ↦ ht (Subtype.ext (congrArg Subtype.val e :))
      exact ⟨c, ⟨Functor.isoWhiskerRight e
        (CategoryTheory.Prod.fst _ _ ⋙ Pi.eval _ (⟨t.1, hT⟩ : { s // T s = true })) ≪≫ a⟩⟩
    · have hU : U t.1 = true := (d.apply_or t.2).resolve_left hT
      exact ⟨y ⟨t.1, hU⟩, ⟨Functor.isoWhiskerRight e
        (CategoryTheory.Prod.snd _ _ ⋙ Pi.eval _ (⟨t.1, hU⟩ : { s // U s = true }))⟩⟩

/-- A product of multilinear functors on the parts of a splitting is multilinear. -/
theorem prod {A₁ A₂ : Type w} [Category.{w} A₁] [Abelian A₁] [Linear k A₁] [Category.{w} A₂]
    [Abelian A₂] [Linear k A₂] {F₁ : TupleCell B T i j h ⥤ A₁} {F₂ : TupleCell B U i j h ⥤ A₂}
    (h₁ : IsMultilinear F₁) (h₂ : IsMultilinear F₂) {Φ : A₁ ⥤ A₂ ⥤ A}
    (hl : ∀ X, IsRightExactLinear k (Φ.obj X)) (hr : ∀ Y, IsRightExactLinear k (Φ.flip.obj Y))
    (d : IsColourSum T U W) :
    IsMultilinear (split B d i j h ⋙ F₁.prod F₂ ⋙ Functor.uncurry.obj Φ) := fun s ι ha hb ↦ by
  obtain ⟨a⟩ := ha
  let ιT := ι ⋙ restrict (fun _ ↦ d.apply_left) i j h
  let ιU := ι ⋙ restrict (fun _ ↦ d.apply_right) i j h
  rcases d.apply_or s.2 with hs | hs
  · obtain ⟨c, ⟨e⟩⟩ := nonempty_iso_const ιU fun t ↦ hb ⟨t.1, d.apply_right t.2⟩ fun e ↦ by
      have := d.apply_disjoint hs
      rw [← (congrArg Subtype.val e :), t.2] at this
      cases this
    have r := h₁ ⟨s.1, hs⟩ ιT ⟨a⟩ fun t ht ↦ hb ⟨t.1, d.apply_left t.2⟩ fun e ↦
      ht (Subtype.ext (congrArg Subtype.val e :))
    refine (r.comp (hr (F₂.obj c))).of_iso (NatIso.ofComponents
      (fun X ↦ (Φ.obj (F₁.obj (ιT.obj X))).mapIso (F₂.mapIso (e.app X).symm)) fun {X Y} f ↦ ?_)
    have n : e.inv.app X ≫ ιU.map f = e.inv.app Y := by
      rw [← e.inv.naturality f]
      exact Category.id_comp _
    change (Φ.map (F₁.map (ιT.map f))).app _ ≫ (Φ.obj _).map (F₂.map (e.inv.app Y)) =
      (Φ.obj _).map (F₂.map (e.inv.app X)) ≫
        (Φ.map (F₁.map (ιT.map f))).app _ ≫ (Φ.obj _).map (F₂.map (ιU.map f))
    rw [← n, F₂.map_comp, Functor.map_comp, NatTrans.naturality_assoc]
    rfl
  · obtain ⟨c, ⟨e⟩⟩ := nonempty_iso_const ιT fun t ↦ hb ⟨t.1, d.apply_left t.2⟩ fun e ↦ by
      have := d.apply_disjoint t.2
      rw [(congrArg Subtype.val e :), hs] at this
      cases this
    have r := h₂ ⟨s.1, hs⟩ ιU ⟨a⟩ fun t ht ↦ hb ⟨t.1, d.apply_right t.2⟩ fun e ↦
      ht (Subtype.ext (congrArg Subtype.val e :))
    refine (r.comp (hl (F₁.obj c))).of_iso (NatIso.ofComponents
      (fun X ↦ (Φ.mapIso (F₁.mapIso (e.app X).symm)).app _) fun {X Y} f ↦ ?_)
    have n : e.inv.app X ≫ ιT.map f = e.inv.app Y := by
      rw [← e.inv.naturality f]
      exact Category.id_comp _
    change (Φ.obj _).map (F₂.map (ιU.map f)) ≫ (Φ.map (F₁.map (e.inv.app Y))).app _ =
      (Φ.map (F₁.map (e.inv.app X))).app _ ≫
        (Φ.map (F₁.map (ιT.map f))).app _ ≫ (Φ.obj _).map (F₂.map (ιU.map f))
    rw [← n, F₁.map_comp, Functor.map_comp, NatTrans.naturality, NatTrans.comp_app,
      Category.assoc]

end IsMultilinear

/-- The values of a functor of tuples are a base for multilinear functors: these extend along it. -/
def IsMultilinearBase {i j : P} {h : i ≤ j} {K : Type w} [Category.{w} K] [Abelian K] [Linear k K]
    (b : TupleCell B S i j h ⥤ K) : Prop :=
  ∀ (A : Type w) [Category.{w} A] [Abelian A] [Linear k A] (F : TupleCell B S i j h ⥤ A),
    IsMultilinear F → ∃ G : K ⥤ A, IsRightExactLinear k G ∧ Nonempty (b ⋙ G ≅ F)

end TupleCell

end Canon

end
