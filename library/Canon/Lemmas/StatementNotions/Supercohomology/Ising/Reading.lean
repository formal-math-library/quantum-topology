import Canon.HigherFusion.FusionTwo.Classification.Centre
import Canon.Lemmas.StatementNotions.Supercohomology.Ising.StepGray

/-!
# Reading 2-morphisms of steps as morphisms of words

The 2-morphisms between two steps are the morphisms between their words.  In a linear Gray category
of steps equal words may belong to steps between different objects, and a 2-morphism *reads* a
morphism of words if it is that morphism, up to equality of the words.

## Main definitions

* `FurtherProofs.EmergentFermions.StepDelooping.Reads`: this relation.
-/

universe w u

open CategoryTheory MonoidalCategory DouglasReutter HigherFusion TensorCat

namespace FurtherProofs.EmergentFermions.StepDelooping

variable {C : Type u} [Category.{u} C] [MonoidalCategory C] [RightRigidCategory C] {K : Type u}
  [Monoid K] {R : StepRelation (SignedWord C) K} {x y z x' y' : StepDelooping R}

/-- A 2-morphism of steps is a given morphism of words, up to equality of the words. -/
structure Reads {f g : x ⟶ y} (η : f ⟶ g) {V W : SignedWord C} (φ : V ⟶ W) : Prop where
  left : word f = V
  right : word g = W
  heq : HEq (show word f ⟶ word g from η) φ

namespace Reads

theorem of_word {f g : x ⟶ y} (η : f ⟶ g) : Reads η (show word f ⟶ word g from η) :=
  ⟨rfl, rfl, HEq.rfl⟩

variable {f g h : x ⟶ y} {η : f ⟶ g} {θ : g ⟶ h} {U V W : SignedWord C} {φ : U ⟶ V} {ψ : V ⟶ W}

theorem eq {η' : f ⟶ g} (h : Reads η φ) (h' : Reads η' φ) : η = η' :=
  eq_of_heq (h.heq.trans h'.heq.symm)

theorem comp (h₁ : Reads η φ) (h₂ : Reads θ ψ) : Reads (η ≫ θ) (φ ≫ ψ) := by
  obtain ⟨rfl, rfl, h₁⟩ := h₁
  obtain ⟨-, rfl, h₂⟩ := h₂
  obtain rfl := eq_of_heq h₁
  obtain rfl := eq_of_heq h₂
  exact of_word _

theorem eqToHom_comp {f' : x ⟶ y} (e : f' = f) (h : Reads η φ) : Reads (eqToHom e ≫ η) φ := by
  subst e
  rwa [eqToHom_refl, Category.id_comp]

theorem comp_eqToHom {g' : x ⟶ y} (e : g = g') (h : Reads η φ) : Reads (η ≫ eqToHom e) φ := by
  subst e
  rwa [eqToHom_refl, Category.comp_id]

theorem whiskerRight (h : Reads η φ) {p : y ⟶ z} {P : SignedWord C} (hp : word p = P) :
    Reads (Bicategory.whiskerRight η p) (φ ▷ P) := by
  obtain ⟨rfl, rfl, h⟩ := h
  obtain rfl := eq_of_heq h
  subst hp
  exact of_word _

theorem whiskerLeft (h : Reads η φ) {p : z ⟶ x} {P : SignedWord C} (hp : word p = P) :
    Reads (Bicategory.whiskerLeft p η) (P ◁ φ) := by
  obtain ⟨rfl, rfl, h⟩ := h
  obtain rfl := eq_of_heq h
  subst hp
  exact of_word _

/-- An isomorphism of words as one of steps with these words. -/
def ofIso {f g : x ⟶ y} (hf : word f = V) (hg : word g = W) (e : V ≅ W) : f ≅ g :=
  homIso (eqToIso hf ≪≫ e ≪≫ eqToIso hg.symm)

theorem hom_ofIso {f g : x ⟶ y} (hf : word f = V) (hg : word g = W) (e : V ≅ W) :
    Reads (ofIso hf hg e).hom e.hom := by
  subst hf hg
  refine ⟨rfl, rfl, heq_of_eq ?_⟩
  exact (Category.id_comp _).trans (Category.comp_id _)

end Reads

section Gray

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [IsFusion k C]

theorem castEnd_word {a b : twoCat k R} (h : a = b) (p : a ⟶ a) :
    word ((LinearTwoCat.castEnd h).obj p : b ⟶ b) = word p := by
  subst h; rfl

theorem Reads.castEnd {a b : twoCat k R} (h : a = b) {p q : a ⟶ a} {η : p ⟶ q}
    {V W : SignedWord C} {φ : V ⟶ W} (hη : Reads η φ) :
    Reads ((LinearTwoCat.castEnd h).map η) φ := by
  subst h; exact hη

theorem Reads.castSquare {a b a' b' : twoCat k R} (ha : a = a') (hb : b = b') {p : a ⟶ a}
    {q : a ⟶ b} {r : b ⟶ b} {e : p ≫ q ≅ q ≫ r} {f : a' ⟶ b'} (hf : HEq q f)
    {V W : SignedWord C} {φ : V ⟶ W} (h : Reads e.hom φ) :
    Reads (LinearTwoCat.castSquare ha hb e hf).hom φ := by
  subst ha; subst hb; obtain rfl := eq_of_heq hf; exact h

variable [BraidedCategory C] {ι : Type} {i j l : ι}

theorem Reads.left_map (a : (gray k R ι).hom i j) {x y : (gray k R ι).hom j l} {p q : x ⟶ y}
    {η : p ⟶ q} {V W : SignedWord C} {φ : V ⟶ W} (h : Reads η φ) :
    Reads ((((gray k R ι).left a).map x y).map η) φ :=
  ⟨h.left, h.right, h.heq⟩

theorem Reads.right_map (a : (gray k R ι).hom j l) {x y : (gray k R ι).hom i j} {p q : x ⟶ y}
    {η : p ⟶ q} {V W : SignedWord C} {φ : V ⟶ W} (h : Reads η φ) :
    Reads ((((gray k R ι).right a).map x y).map η) φ :=
  ⟨h.left, h.right, h.heq⟩

theorem actRight_word (x : (gray k R ι).hom i j) (z : (gray k R ι).EndUnit i) :
    word (((gray k R ι).actRight x).obj z : x ⟶ x) = word z :=
  castEnd_word _ _

theorem actLeft_word (x : (gray k R ι).hom i j) (z : (gray k R ι).EndUnit j) :
    word (((gray k R ι).actLeft x).obj z : x ⟶ x) = word z :=
  castEnd_word _ _

theorem reads_actRight (x : (gray k R ι).hom i j) {z z' : (gray k R ι).EndUnit i} (η : z ⟶ z') :
    Reads (((gray k R ι).actRight x).map η) (show word z ⟶ word z' from η) :=
  Reads.castEnd _ ⟨rfl, rfl, HEq.rfl⟩

theorem reads_actLeft (x : (gray k R ι).hom i j) {z z' : (gray k R ι).EndUnit j} (η : z ⟶ z') :
    Reads (((gray k R ι).actLeft x).map η) (show word z ⟶ word z' from η) :=
  Reads.castEnd _ ⟨rfl, rfl, HEq.rfl⟩

theorem reads_swapRight {x y : (gray k R ι).hom i j} (z : (gray k R ι).EndUnit i) (f : x ⟶ y) :
    Reads ((gray k R ι).swapRight z f).hom (β_ (word f) (word z)).inv :=
  Reads.castSquare _ _ _ ⟨rfl, rfl, HEq.rfl⟩

theorem reads_swapLeft {x y : (gray k R ι).hom i j} (z : (gray k R ι).EndUnit j) (f : x ⟶ y) :
    Reads ((gray k R ι).swapLeft z f).hom (β_ (word z) (word f)).hom :=
  Reads.castSquare _ _ _ ⟨rfl, rfl, HEq.rfl⟩

end Gray

end FurtherProofs.EmergentFermions.StepDelooping
