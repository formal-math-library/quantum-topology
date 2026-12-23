import Mathlib.CategoryTheory.Preadditive.OfBiproducts

namespace Given_63bb22f5

namespace GivenExample

end GivenExample

namespace FinRelModel

open CategoryTheory CategoryTheory.Limits

section Relations

variable {α β : Type}

/-- Reflexive-transitive closure is monotone. -/
theorem rtc_mono {r p : α → α → Prop} (h : ∀ a b, r a b → p a b) {x y : α}
    (hxy : Relation.ReflTransGen r x y) : Relation.ReflTransGen p x y := by
  induction hxy with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (h _ _ hbc)

/-- `(r ∪ s)* = r* ; (s ; r*)*`, with `;` the composition of relations in diagrammatic order. -/
theorem rtc_union (r s : α → α → Prop) (x z : α) :
    Relation.ReflTransGen (fun a b => r a b ∨ s a b) x z ↔
      ∃ y, Relation.ReflTransGen r x y ∧
        Relation.ReflTransGen (fun u w => ∃ v, s u v ∧ Relation.ReflTransGen r v w) y z := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨x, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
    | tail _ h2 ih =>
      obtain ⟨y, hxy, hyb⟩ := ih
      rcases h2 with h2 | h2
      ·
        cases hyb with
        | refl => exact ⟨_, hxy.tail h2, Relation.ReflTransGen.refl⟩
        | tail hyu hub =>
          obtain ⟨v, huv, hvb⟩ := hub
          exact ⟨y, hxy, hyu.tail ⟨v, huv, hvb.tail h2⟩⟩
      ·
        exact ⟨y, hxy, hyb.tail ⟨_, h2, Relation.ReflTransGen.refl⟩⟩
  · rintro ⟨y, hxy, hyz⟩
    have h1 : Relation.ReflTransGen (fun a b => r a b ∨ s a b) x y :=
      rtc_mono (fun _ _ h => Or.inl h) hxy
    refine h1.trans ?_
    induction hyz with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      obtain ⟨v, huv, hvw⟩ := hstep
      exact (ih.tail (Or.inr huv)).trans (rtc_mono (fun _ _ h => Or.inl h) hvw)

/-- `r ; (s ; r)* = (r ; s)* ; r`. -/
theorem rtc_dinat (r : β → α → Prop) (s : α → β → Prop) (x : β) (z : α) :
    (∃ y, r x y ∧ Relation.ReflTransGen (fun a a' => ∃ b, s a b ∧ r b a') y z) ↔
      ∃ w, Relation.ReflTransGen (fun b b' => ∃ a, r b a ∧ s a b') x w ∧ r w z := by
  constructor
  · rintro ⟨y, hxy, hyz⟩
    induction hyz with
    | refl => exact ⟨x, Relation.ReflTransGen.refl, hxy⟩
    | tail _ hbc ih =>
      obtain ⟨w, hxw, hwb⟩ := ih
      obtain ⟨b', hs, hr⟩ := hbc
      exact ⟨b', hxw.tail ⟨_, hwb, hs⟩, hr⟩
  · rintro ⟨w, hxw, hwz⟩
    induction hxw using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨z, hwz, Relation.ReflTransGen.refl⟩
    | head h' _ ih =>
      obtain ⟨a, hxa, hac⟩ := h'
      obtain ⟨y, hcy, hyz⟩ := ih
      exact ⟨a, hxa, Relation.ReflTransGen.head ⟨_, hac, hcy⟩ hyz⟩

end Relations

/-- Codes for finite types: the empty type, the one-point type, and disjoint unions. -/
inductive Code : Type
  | empty : Code
  | unit : Code
  | sum : Code → Code → Code

/-- The finite type a code stands for. -/
def Code.El : Code → Type
  | .empty => Empty
  | .unit => Unit
  | .sum a b => a.El ⊕ b.El

/-- The left injection into the type of a sum code. -/
def Code.inl {a b : Code} (x : a.El) : (Code.sum a b).El := Sum.inl x

/-- The right injection into the type of a sum code. -/
def Code.inr {a b : Code} (y : b.El) : (Code.sum a b).El := Sum.inr y

theorem Code.inl_inj {a b : Code} {x x' : a.El}
    (h : (Code.inl x : (Code.sum a b).El) = Code.inl x') : x = x' :=
  Sum.inl.inj h

theorem Code.inr_inj {a b : Code} {y y' : b.El}
    (h : (Code.inr y : (Code.sum a b).El) = Code.inr y') : y = y' :=
  Sum.inr.inj h

theorem Code.inl_ne_inr {a b : Code} {x : a.El} {y : b.El}
    (h : (Code.inl x : (Code.sum a b).El) = Code.inr y) : False := by
  cases h

theorem Code.sum_cases {a b : Code} (s : (Code.sum a b).El) :
    (∃ x : a.El, s = Code.inl x) ∨ (∃ y : b.El, s = Code.inr y) :=
  match s with
  | Sum.inl x => Or.inl ⟨x, rfl⟩
  | Sum.inr y => Or.inr ⟨y, rfl⟩

/-- A morphism `a ⟶ b` is a relation between the types coded by `a` and `b`. -/
structure RelHom (a b : Code) : Type where
  /-- The underlying relation. -/
  rel : a.El → b.El → Prop

theorem RelHom.ext {a b : Code} :
    ∀ {f g : RelHom a b}, (∀ x y, f.rel x y ↔ g.rel x y) → f = g
  | ⟨_⟩, ⟨_⟩, h => congrArg RelHom.mk (funext fun x => funext fun y => propext (h x y))

/-- Finite sets and relations: identities are the equality relations, composition is the
composition of relations. -/
instance category : Category.{0, 0} Code where
  Hom a b := RelHom a b
  id _ := ⟨fun x y => x = y⟩
  comp f g := ⟨fun x z => ∃ y, f.rel x y ∧ g.rel y z⟩
  id_comp _ := RelHom.ext fun _ _ => ⟨fun ⟨_, h1, h2⟩ => h1 ▸ h2, fun h => ⟨_, rfl, h⟩⟩
  comp_id _ := RelHom.ext fun _ _ => ⟨fun ⟨_, h1, h2⟩ => h2 ▸ h1, fun h => ⟨_, h, rfl⟩⟩
  assoc _ _ _ := RelHom.ext fun _ _ =>
    ⟨fun ⟨v, ⟨u, h1, h2⟩, h3⟩ => ⟨u, h1, v, h2, h3⟩, fun ⟨u, h1, v, h2, h3⟩ => ⟨v, ⟨u, h1, h2⟩, h3⟩⟩

theorem hom_ext {a b : Code} {f g : a ⟶ b} (h : ∀ x y, f.rel x y ↔ g.rel x y) : f = g :=
  RelHom.ext h

theorem id_rel (a : Code) (x y : a.El) : (𝟙 a : a ⟶ a).rel x y ↔ x = y := Iff.rfl

/-- The zero morphisms are the empty relations. -/
instance hasZeroMorphisms : HasZeroMorphisms.{0, 0} Code where
  zero a b := ⟨(⟨fun _ _ => False⟩ : RelHom a b)⟩
  comp_zero _ _ := RelHom.ext fun _ _ => ⟨fun ⟨_, _, h⟩ => h, fun h => h.elim⟩
  zero_comp _ _ _ _ := RelHom.ext fun _ _ => ⟨fun ⟨_, h, _⟩ => h, fun h => h.elim⟩

theorem zero_rel {a b : Code} (x : a.El) (y : b.El) : (0 : a ⟶ b).rel x y ↔ False := Iff.rfl

/-- The model is not degenerate: on the one-point set, the identity is not the zero morphism.
(This is not needed for `GivenExample.solution`.) -/
theorem id_unit_ne_zero : (𝟙 Code.unit : Code.unit ⟶ Code.unit) ≠ 0 := fun h =>
  (zero_rel (a := Code.unit) (b := Code.unit) () ()).mp (h ▸ (id_rel Code.unit () ()).mpr rfl)

/-- The union of two parallel relations. -/
def union {a b : Code} (f g : a ⟶ b) : a ⟶ b := RelHom.mk fun x y => f.rel x y ∨ g.rel x y

theorem union_comp {a b c : Code} (f g : a ⟶ b) (h : b ⟶ c) :
    union f g ≫ h = union (f ≫ h) (g ≫ h) :=
  hom_ext fun _ _ =>
    ⟨fun ⟨y, h1, h2⟩ => h1.elim (fun h1 => Or.inl ⟨y, h1, h2⟩) fun h1 => Or.inr ⟨y, h1, h2⟩,
      fun h => h.elim (fun ⟨y, h1, h2⟩ => ⟨y, Or.inl h1, h2⟩) fun ⟨y, h1, h2⟩ => ⟨y, Or.inr h1, h2⟩⟩

theorem comp_union {a b c : Code} (f : a ⟶ b) (g h : b ⟶ c) :
    f ≫ union g h = union (f ≫ g) (f ≫ h) :=
  hom_ext fun _ _ =>
    ⟨fun ⟨y, h1, h2⟩ => h2.elim (fun h2 => Or.inl ⟨y, h1, h2⟩) fun h2 => Or.inr ⟨y, h1, h2⟩,
      fun h => h.elim (fun ⟨y, h1, h2⟩ => ⟨y, h1, Or.inl h2⟩) fun ⟨y, h1, h2⟩ => ⟨y, h1, Or.inr h2⟩⟩

theorem union_zero {a b : Code} (f : a ⟶ b) : union f 0 = f :=
  hom_ext fun _ _ => ⟨fun h => h.elim id False.elim, Or.inl⟩

theorem zero_union {a b : Code} (f : a ⟶ b) : union 0 f = f :=
  hom_ext fun _ _ => ⟨fun h => h.elim False.elim id, Or.inr⟩

/-- The disjoint union as a binary bicone: the injections are the graphs of `Code.inl` and
`Code.inr`, the projections are their converses. -/
def bicone (a b : Code) : BinaryBicone a b where
  pt := Code.sum a b
  fst := RelHom.mk fun s x => s = Code.inl x
  snd := RelHom.mk fun s y => s = Code.inr y
  inl := RelHom.mk fun x s => s = Code.inl x
  inr := RelHom.mk fun y s => s = Code.inr y
  inl_fst := hom_ext fun _ _ =>
    ⟨fun ⟨_, h1, h2⟩ => Code.inl_inj (h1.symm.trans h2), fun h => ⟨_, rfl, congrArg Code.inl h⟩⟩
  inl_snd := hom_ext fun _ _ =>
    ⟨fun ⟨_, h1, h2⟩ => Code.inl_ne_inr (h1.symm.trans h2), fun h => h.elim⟩
  inr_fst := hom_ext fun _ _ =>
    ⟨fun ⟨_, h1, h2⟩ => Code.inl_ne_inr (h2.symm.trans h1), fun h => h.elim⟩
  inr_snd := hom_ext fun _ _ =>
    ⟨fun ⟨_, h1, h2⟩ => Code.inr_inj (h1.symm.trans h2), fun h => ⟨_, rfl, congrArg Code.inr h⟩⟩

/-- Every element of a disjoint union lies in one of the two summands. -/
theorem bicone_total (a b : Code) :
    union ((bicone a b).fst ≫ (bicone a b).inl) ((bicone a b).snd ≫ (bicone a b).inr) =
      𝟙 (bicone a b).pt :=
  hom_ext fun s _ =>
    ⟨fun h => h.elim (fun ⟨_, h1, h2⟩ => h1.trans h2.symm) fun ⟨_, h1, h2⟩ => h1.trans h2.symm,
      fun h => (Code.sum_cases s).elim (fun ⟨x, hx⟩ => Or.inl ⟨x, hx, h ▸ hx⟩)
        fun ⟨y, hy⟩ => Or.inr ⟨y, hy, h ▸ hy⟩⟩

theorem bicone_lift_fst {a b t : Code} (f : t ⟶ a) (g : t ⟶ b) :
    union (f ≫ (bicone a b).inl) (g ≫ (bicone a b).inr) ≫ (bicone a b).fst = f := by
  rw [union_comp, Category.assoc, Category.assoc, (bicone a b).inl_fst, (bicone a b).inr_fst,
    Category.comp_id, comp_zero, union_zero]

theorem bicone_lift_snd {a b t : Code} (f : t ⟶ a) (g : t ⟶ b) :
    union (f ≫ (bicone a b).inl) (g ≫ (bicone a b).inr) ≫ (bicone a b).snd = g := by
  rw [union_comp, Category.assoc, Category.assoc, (bicone a b).inl_snd, (bicone a b).inr_snd,
    Category.comp_id, comp_zero, zero_union]

theorem bicone_lift_uniq {a b t : Code} (f : t ⟶ a) (g : t ⟶ b) (m : t ⟶ (bicone a b).pt)
    (h1 : m ≫ (bicone a b).fst = f) (h2 : m ≫ (bicone a b).snd = g) :
    m = union (f ≫ (bicone a b).inl) (g ≫ (bicone a b).inr) := by
  rw [← h1, ← h2, Category.assoc, Category.assoc, ← comp_union, bicone_total, Category.comp_id]

theorem bicone_inl_desc {a b t : Code} (f : a ⟶ t) (g : b ⟶ t) :
    (bicone a b).inl ≫ union ((bicone a b).fst ≫ f) ((bicone a b).snd ≫ g) = f := by
  rw [comp_union, ← Category.assoc, ← Category.assoc, (bicone a b).inl_fst, (bicone a b).inl_snd,
    Category.id_comp, zero_comp, union_zero]

theorem bicone_inr_desc {a b t : Code} (f : a ⟶ t) (g : b ⟶ t) :
    (bicone a b).inr ≫ union ((bicone a b).fst ≫ f) ((bicone a b).snd ≫ g) = g := by
  rw [comp_union, ← Category.assoc, ← Category.assoc, (bicone a b).inr_fst, (bicone a b).inr_snd,
    Category.id_comp, zero_comp, zero_union]

theorem bicone_desc_uniq {a b t : Code} (f : a ⟶ t) (g : b ⟶ t) (m : (bicone a b).pt ⟶ t)
    (h1 : (bicone a b).inl ≫ m = f) (h2 : (bicone a b).inr ≫ m = g) :
    m = union ((bicone a b).fst ≫ f) ((bicone a b).snd ≫ g) := by
  rw [← h1, ← h2, ← Category.assoc, ← Category.assoc, ← union_comp, bicone_total,
    Category.id_comp]

/-- The disjoint union is a biproduct. -/
def isBilimit (a b : Code) : (bicone a b).IsBilimit where
  isLimit :=
    BinaryFan.IsLimit.mk _ (fun f g => union (f ≫ (bicone a b).inl) (g ≫ (bicone a b).inr))
      (fun f g => bicone_lift_fst f g) (fun f g => bicone_lift_snd f g)
      (fun f g m h1 h2 => bicone_lift_uniq f g m h1 h2)
  isColimit :=
    BinaryCofan.IsColimit.mk _ (fun f g => union ((bicone a b).fst ≫ f) ((bicone a b).snd ≫ g))
      (fun f g => bicone_inl_desc f g) (fun f g => bicone_inr_desc f g)
      (fun f g m h1 h2 => bicone_desc_uniq f g m h1 h2)

instance hasBinaryBiproducts : HasBinaryBiproducts.{0, 0} Code where
  has_binary_biproduct a b := HasBinaryBiproduct.mk ⟨bicone a b, isBilimit a b⟩

theorem biprod_total (a b : Code) :
    union ((biprod.fst : a ⊞ b ⟶ a) ≫ biprod.inl) ((biprod.snd : a ⊞ b ⟶ b) ≫ biprod.inr) =
      𝟙 (a ⊞ b) := by
  apply biprod.hom_ext
  · rw [union_comp, Category.assoc, Category.assoc, biprod.inl_fst, biprod.inr_fst,
      Category.comp_id, comp_zero, union_zero, Category.id_comp]
  · rw [union_comp, Category.assoc, Category.assoc, biprod.inl_snd, biprod.inr_snd,
      Category.comp_id, comp_zero, zero_union, Category.id_comp]

theorem leftAdd_eq_union {a b : Code} (f g : a ⟶ b) :
    SemiadditiveOfBinaryBiproducts.leftAdd a b f g = union f g := by
  have h : biprod.lift f g = union (f ≫ biprod.inl) (g ≫ biprod.inr) := by
    rw [← Category.comp_id (biprod.lift f g), ← biprod_total, comp_union, biprod.lift_fst_assoc,
      biprod.lift_snd_assoc]
  rw [SemiadditiveOfBinaryBiproducts.leftAdd, h, union_comp, Category.assoc, Category.assoc,
    biprod.inl_desc, biprod.inr_desc, Category.comp_id, Category.comp_id]

/-- The reflexive-transitive closure of a relation from a finite set to itself. -/
def kleeneStar {a : Code} (f : a ⟶ a) : a ⟶ a := RelHom.mk (Relation.ReflTransGen f.rel)

/-- `f* = 1 ∪ f* ; f`. -/
theorem kleeneStar_unfold {a : Code} (f : a ⟶ a) :
    kleeneStar f = SemiadditiveOfBinaryBiproducts.leftAdd a a (𝟙 a) (kleeneStar f ≫ f) := by
  rw [leftAdd_eq_union]
  refine hom_ext fun x z => ⟨fun h => ?_, fun h => ?_⟩
  · have h' : Relation.ReflTransGen f.rel x z := h
    cases h' with
    | refl => exact Or.inl rfl
    | tail h1 h2 => exact Or.inr ⟨_, h1, h2⟩
  · rcases h with h | ⟨y, h1, h2⟩
    · have h' : x = z := h
      subst h'
      exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.tail h1 h2

/-- `(f ∪ g)* = f* ; (g ; f*)*`. -/
theorem kleeneStar_add {a : Code} (f g : a ⟶ a) :
    kleeneStar (SemiadditiveOfBinaryBiproducts.leftAdd a a f g) =
      kleeneStar f ≫ kleeneStar (g ≫ kleeneStar f) := by
  rw [leftAdd_eq_union]
  exact hom_ext fun x z => rtc_union f.rel g.rel x z

/-- `f ; (g ; f)* = (f ; g)* ; f`. -/
theorem kleeneStar_dinat {a b : Code} (f : b ⟶ a) (g : a ⟶ b) :
    f ≫ kleeneStar (g ≫ f) = kleeneStar (f ≫ g) ≫ f :=
  hom_ext fun x z => rtc_dinat f.rel g.rel x z

/-- There is more than one object: the empty set and the one-point set are different codes. -/
theorem nontrivial : Nontrivial Code :=
  ⟨⟨Code.empty, Code.unit, fun h => Code.noConfusion h⟩⟩

end FinRelModel

end Given_63bb22f5
