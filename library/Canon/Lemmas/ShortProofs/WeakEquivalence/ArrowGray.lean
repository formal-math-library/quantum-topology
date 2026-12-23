/-
The linear Gray category of one linear 2-category between two objects.
-/
import Canon.HigherFusion.FusionTwo.Classification.WeakEquivalence

/-!
# A linear 2-category as a linear Gray category on two objects

For a linear 2-category `B` there is a linear Gray category on two objects whose 2-category of
morphisms from the first to the second is `B`, whose 2-categories of endomorphisms are those of
scalars on one object and which has no morphisms backwards.  A strict 2-functor gives a functor of
these Gray categories, and it is a weak equivalence when it is an equivalence on categories of
1-morphisms and its values generate.

* `ShortProofs.WeakEquivalence.arrowGray B`: the Gray category.
* `ShortProofs.WeakEquivalence.arrowMap F`: the functor of a 2-functor.
* `ShortProofs.WeakEquivalence.isWeakEquivalence_arrowMap`: the criterion.
-/

universe u

open CategoryTheory Bicategory HigherFusion

noncomputable section

namespace ShortProofs.WeakEquivalence

variable {k : Type} [Field k]

/-- The one object of the 2-category of scalars. -/
structure Star (k : Type) : Type u

/-- Its one 1-morphism. -/
structure Star.Arrow (a b : Star.{u} k) : Type u

/-- Its 2-morphisms: the scalars. -/
@[ext]
structure Star.Cell {a b : Star.{u} k} (f g : Star.Arrow a b) : Type u where
  /-- The scalar. -/
  val : ULift.{u} k

namespace Star

instance category (a b : Star.{u} k) : Category (Arrow a b) where
  Hom := Cell
  id _ := ⟨⟨1⟩⟩
  comp η θ := ⟨⟨(Cell.val η).down * (Cell.val θ).down⟩⟩
  id_comp _ := Cell.ext (ULift.ext _ _ (one_mul _))
  comp_id _ := Cell.ext (ULift.ext _ _ (mul_one _))
  assoc _ _ _ := Cell.ext (ULift.ext _ _ (mul_assoc _ _ _))

/-- The scalar of a 2-morphism. -/
abbrev scalar {a b : Star.{u} k} {f g : Arrow a b} (η : f ⟶ g) : k := (Cell.val η).down

theorem cell_ext {a b : Star.{u} k} {f g : Arrow a b} {η θ : f ⟶ g}
    (h : scalar η = scalar θ) : η = θ := Cell.ext (ULift.ext _ _ h)

instance bicategory : Bicategory.{u, u} (Star.{u} k) where
  Hom := Arrow
  id _ := ⟨⟩
  comp _ _ := ⟨⟩
  homCategory a b := category a b
  whiskerLeft _ _ _ η := (⟨Cell.val η⟩ : Cell _ _)
  whiskerRight η _ := (⟨Cell.val η⟩ : Cell _ _)
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp _ _ _ _ _ _ := rfl
  id_whiskerLeft η := cell_ext ((one_mul _).trans (mul_one _)).symm
  comp_whiskerLeft _ _ _ _ η := cell_ext ((one_mul _).trans (mul_one _)).symm
  id_whiskerRight _ _ := rfl
  comp_whiskerRight _ _ _ := rfl
  whiskerRight_id η := cell_ext ((one_mul _).trans (mul_one _)).symm
  whiskerRight_comp _ _ _ := cell_ext ((one_mul _).trans (mul_one _)).symm
  whisker_assoc _ _ _ _ _ := cell_ext ((one_mul _).trans (mul_one _)).symm
  whisker_exchange _ _ := cell_ext (mul_comm _ _)
  pentagon _ _ _ _ := cell_ext (by change (1 : k) * (1 * 1) = 1 * 1; simp)
  triangle _ _ := cell_ext (by change (1 : k) * 1 = 1; simp)

theorem eqToHom_val {a b : Star.{u} k} {f g : a ⟶ b} (h : f = g) :
    scalar (eqToHom h) = 1 := by
  subst h; rfl

instance strict : Bicategory.Strict (Star.{u} k) where
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  leftUnitor_eqToIso _ := Iso.ext (cell_ext (eqToHom_val rfl).symm)
  rightUnitor_eqToIso _ := Iso.ext (cell_ext (eqToHom_val rfl).symm)
  associator_eqToIso _ _ _ := Iso.ext (cell_ext (eqToHom_val rfl).symm)

/-- A 2-morphism is its scalar. -/
def cellEquiv {a b : Star.{u} k} (f g : a ⟶ b) : (f ⟶ g) ≃ k where
  toFun η := scalar η
  invFun c := (⟨⟨c⟩⟩ : Cell f g)
  left_inv _ := rfl
  right_inv _ := rfl

instance addCommGroup {a b : Star.{u} k} (f g : a ⟶ b) : AddCommGroup (f ⟶ g) :=
  (cellEquiv f g).addCommGroup

instance module {a b : Star.{u} k} (f g : a ⟶ b) : Module k (f ⟶ g) :=
  (cellEquiv f g).module k

instance preadditive (a b : Star.{u} k) : Preadditive (a ⟶ b) where
  homGroup f g := addCommGroup f g
  add_comp _ _ _ _ _ _ := cell_ext (add_mul _ _ _)
  comp_add _ _ _ _ _ _ := cell_ext (mul_add _ _ _)

instance linear (a b : Star.{u} k) : Linear k (a ⟶ b) where
  homModule f g := module f g
  smul_comp _ _ _ _ _ _ := cell_ext (mul_assoc _ _ _)
  comp_smul _ _ _ η r θ := cell_ext (mul_left_comm (scalar η) r (scalar θ))

instance locallyLinear : LocallyLinear k (Star.{u} k) where
  homFinite _ _ := ⟨fun f g => Module.Finite.equiv (M := k)
    { toFun := fun c => ((⟨⟨c⟩⟩ : Cell f g) : f ⟶ g)
      invFun := fun η => scalar η
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }⟩
  whiskerLeft_add _ _ _ _ _ := rfl
  whiskerLeft_smul _ _ _ _ _ := rfl
  add_whiskerRight _ _ _ := rfl
  smul_whiskerRight _ _ _ := rfl

variable (k) in
/-- The 2-category of scalars on one object. -/
abbrev twoCat : LinearTwoCat.{0, u} k where
  Obj := Star.{u} k

end Star

/-- No objects. -/
structure Never (k : Type) : Type u where
  /-- There is none. -/
  elim : PEmpty.{u + 1}

namespace Never

instance bicategory : Bicategory.{u, u} (Never.{u} k) where
  Hom a _ := a.elim.elim
  id a := a.elim.elim
  comp {a _ _} _ _ := a.elim.elim
  homCategory a _ := a.elim.elim
  whiskerLeft {a _ _} _ _ _ _ := a.elim.elim
  whiskerRight {a _ _ _ _} _ _ := a.elim.elim
  associator {a _ _ _} _ _ _ := a.elim.elim
  leftUnitor {a _} _ := a.elim.elim
  rightUnitor {a _} _ := a.elim.elim
  whiskerLeft_id {a _ _} _ _ := a.elim.elim
  whiskerLeft_comp {a _ _} _ _ _ _ _ _ := a.elim.elim
  id_whiskerLeft {a _ _ _} _ := a.elim.elim
  comp_whiskerLeft {a _ _ _} _ _ _ _ _ := a.elim.elim
  id_whiskerRight {a _ _} _ _ := a.elim.elim
  comp_whiskerRight {a _ _ _ _ _} _ _ _ := a.elim.elim
  whiskerRight_id {a _ _ _} _ := a.elim.elim
  whiskerRight_comp {a _ _ _ _ _} _ _ _ := a.elim.elim
  whisker_assoc {a _ _ _} _ _ _ _ _ := a.elim.elim
  whisker_exchange {a _ _ _ _ _ _} _ _ := a.elim.elim
  pentagon {a _ _ _ _} _ _ _ _ := a.elim.elim
  triangle {a _ _} _ _ := a.elim.elim

instance strict : Bicategory.Strict (Never.{u} k) where
  id_comp {a _} _ := a.elim.elim
  comp_id {a _} _ := a.elim.elim
  assoc {a _ _ _} _ _ _ := a.elim.elim
  leftUnitor_eqToIso {a _} _ := a.elim.elim
  rightUnitor_eqToIso {a _} _ := a.elim.elim
  associator_eqToIso {a _ _ _} _ _ _ := a.elim.elim

instance preadditive (a b : Never.{u} k) : Preadditive (a ⟶ b) := a.elim.elim

instance linear (a b : Never.{u} k) : Linear k (a ⟶ b) := a.elim.elim

instance locallyLinear : LocallyLinear k (Never.{u} k) where
  homFinite a := a.elim.elim
  whiskerLeft_add {a _ _} _ := a.elim.elim
  whiskerLeft_smul {a _ _} _ := a.elim.elim
  add_whiskerRight {a _ _ _ _} := a.elim.elim
  smul_whiskerRight {a _ _ _ _} := a.elim.elim

variable (k) in
/-- The 2-category without objects. -/
abbrev twoCat : LinearTwoCat.{0, u} k where
  Obj := Never.{u} k

end Never

variable {B C : LinearTwoCat.{0, u} k}

/-- The 2-functor from scalars to an object. -/
def atObj (b : B) : LinearTwoFun (Star.twoCat k) B (fun _ => b) where
  map _ _ :=
    { obj := fun _ => 𝟙 b
      map := fun η => Star.scalar η • 𝟙 (𝟙 b)
      map_id := fun _ => one_smul k _
      map_comp := fun η θ => by
        change (Star.scalar η * Star.scalar θ) • 𝟙 (𝟙 b) = _
        rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul] }
  linear _ _ := ⟨⟨add_smul _ _ _⟩, ⟨fun η r => mul_smul r (Star.scalar η) _⟩⟩
  map_id _ := rfl
  map_comp _ _ := (Strict.id_comp (𝟙 b)).symm
  map_whiskerLeft _ _ _ θ := by
    change Star.scalar θ • 𝟙 (𝟙 b) = _
    simp [LocallyLinear.whiskerLeft_smul]
  map_whiskerRight η _ := by
    change Star.scalar η • 𝟙 (𝟙 b) = _
    simp

/-- Identities read along equalities are equal up to transport. -/
theorem eqToHom_heq_eqToHom {D : Type*} [Category D] {a b a' b' : D} (h : a = b) (h' : a' = b')
    (e : a = a') : HEq (eqToHom h) (eqToHom h') := by
  subst h h' e; rfl

/-- Identity 1-morphisms slide past a 1-morphism. -/
theorem id_comp_comm {x y : B} (g : x ⟶ y) : 𝟙 x ≫ g = g ≫ 𝟙 y :=
  (Strict.id_comp g).trans (Strict.comp_id g).symm

/-- Scalars at an object slide past a 1-morphism. -/
theorem smul_id_whiskerRight {x y : B} (c : k) (g : x ⟶ y) (h : 𝟙 x ≫ g = g ≫ 𝟙 y) :
    (c • 𝟙 (𝟙 x)) ▷ g ≫ eqToHom h = eqToHom h ≫ g ◁ (c • 𝟙 (𝟙 y)) := by
  simp [LocallyLinear.whiskerLeft_smul, LocallyLinear.smul_whiskerRight]

/-- Scalars at an object slide past a 1-morphism. -/
theorem whiskerLeft_smul_id {x y : B} (c : k) (f : x ⟶ y) (h : f ≫ 𝟙 y = 𝟙 x ≫ f) :
    f ◁ (c • 𝟙 (𝟙 y)) ≫ eqToHom h = eqToHom h ≫ (c • 𝟙 (𝟙 x)) ▷ f := by
  simp [LocallyLinear.whiskerLeft_smul, LocallyLinear.smul_whiskerRight]

/-- A 2-morphism commutes with identity 1-morphisms. -/
theorem whiskerRight_id_comm {x y : B} {f f' : x ⟶ y} (η : f ⟶ f')
    (h : f ≫ 𝟙 y = 𝟙 x ≫ f) (h' : f' ≫ 𝟙 y = 𝟙 x ≫ f') :
    η ▷ 𝟙 y ≫ eqToHom h' = eqToHom h ≫ 𝟙 x ◁ η := by
  simp [Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso]

/-- A 2-morphism commutes with identity 1-morphisms. -/
theorem id_whiskerLeft_comm {x y : B} {g g' : x ⟶ y} (θ : g ⟶ g')
    (h : 𝟙 x ≫ g = g ≫ 𝟙 y) (h' : 𝟙 x ≫ g' = g' ≫ 𝟙 y) :
    𝟙 x ◁ θ ≫ eqToHom h' = eqToHom h ≫ θ ▷ 𝟙 y := by
  simp [Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso]

/-- Composites of identifications are identifications. -/
theorem eqToHom_coherence_left {x y z w v v' : B} {p : x ⟶ y} {p' : y ⟶ z} {q : z ⟶ w}
    {q₁ : y ⟶ v} {p₂ : v ⟶ w} {q₂ : x ⟶ v'} {p₁ : v' ⟶ v} {S T : x ⟶ w}
    (e : S = T) (e₀ : S = (p ≫ p') ≫ q) (e₁ : p' ≫ q = q₁ ≫ p₂) (e₂ : p ≫ q₁ = q₂ ≫ p₁)
    (e₃ : q₂ ≫ p₁ ≫ p₂ = T) :
    eqToHom e = eqToHom e₀ ≫ (α_ p p' q).hom ≫ p ◁ eqToHom e₁ ≫ (α_ p q₁ p₂).inv ≫
      eqToHom e₂ ▷ p₂ ≫ (α_ q₂ p₁ p₂).hom ≫ eqToHom e₃ := by
  simp [Strict.associator_eqToIso]

/-- Composites of identifications are identifications. -/
theorem eqToHom_coherence_right {x y z w v v' : B} {p : x ⟶ y} {q : y ⟶ z} {q' : z ⟶ w}
    {q₁ : x ⟶ v} {p₁ : v ⟶ z} {q₂ : v ⟶ v'} {p₂ : v' ⟶ w} {S T : x ⟶ w}
    (e : S = T) (e₀ : S = p ≫ q ≫ q') (e₁ : p ≫ q = q₁ ≫ p₁) (e₂ : p₁ ≫ q' = q₂ ≫ p₂)
    (e₃ : (q₁ ≫ q₂) ≫ p₂ = T) :
    eqToHom e = eqToHom e₀ ≫ (α_ p q q').inv ≫ eqToHom e₁ ▷ q' ≫ (α_ q₁ p₁ q').hom ≫
      q₁ ◁ eqToHom e₂ ≫ (α_ q₁ q₂ p₂).inv ≫ eqToHom e₃ := by
  simp [Strict.associator_eqToIso]

/-- The identity, scaled by one, is any identification up to transport. -/
theorem one_smul_id_heq {x y : B} {p q r : x ⟶ y} (hp : r = p) (h : p = q) :
    HEq ((1 : k) • 𝟙 r) (eqToHom h) := by
  subst h; subst hp; simp

/-- The 2-categories of morphisms. -/
def arrowHom (B : LinearTwoCat.{0, u} k) : Bool → Bool → LinearTwoCat.{0, u} k
  | false, true => B
  | true, false => Never.twoCat k
  | _, _ => Star.twoCat k

/-- The units. -/
def arrowUnit (B : LinearTwoCat.{0, u} k) : (i : Bool) → arrowHom B i i
  | false => (⟨⟩ : Star.{u} k)
  | true => (⟨⟩ : Star.{u} k)

/-- The tensor product of objects. -/
def arrowTensor (B : LinearTwoCat.{0, u} k) :
    {i j l : Bool} → arrowHom B i j → arrowHom B j l → arrowHom B i l
  | false, false, _, _, b => b
  | true, true, _, _, b => b
  | false, true, true, a, _ => a
  | false, true, false, _, b => b.elim.elim
  | true, false, _, a, _ => a.elim.elim

/-- Tensoring on the left. -/
def arrowLeft (B : LinearTwoCat.{0, u} k) :
    {i j l : Bool} → (a : arrowHom B i j) →
      LinearTwoFun (arrowHom B j l) (arrowHom B i l) (arrowTensor B a)
  | false, false, _, _ => LinearTwoFun.id _
  | true, true, _, _ => LinearTwoFun.id _
  | false, true, true, a => atObj a
  | false, true, false, _ =>
    { map := fun x => x.elim.elim
      linear := fun x => x.elim.elim
      map_id := fun x => x.elim.elim
      map_comp := fun {x _ _} => x.elim.elim
      map_whiskerLeft := fun {x _ _} => x.elim.elim
      map_whiskerRight := fun {x _ _} => x.elim.elim }
  | true, false, _, a => a.elim.elim

/-- Tensoring on the right. -/
def arrowRight (B : LinearTwoCat.{0, u} k) :
    {i j l : Bool} → (b : arrowHom B j l) →
      LinearTwoFun (arrowHom B i j) (arrowHom B i l) (fun a => arrowTensor B a b)
  | false, false, false, _ => LinearTwoFun.id _
  | false, false, true, b => atObj b
  | false, true, true, _ => LinearTwoFun.id _
  | true, true, true, _ => LinearTwoFun.id _
  | _, true, false, b => b.elim.elim
  | true, false, _, _ =>
    { map := fun x => x.elim.elim
      linear := fun x => x.elim.elim
      map_id := fun x => x.elim.elim
      map_comp := fun {x _ _} => x.elim.elim
      map_whiskerLeft := fun {x _ _} => x.elim.elim
      map_whiskerRight := fun {x _ _} => x.elim.elim }

/-- The interchange. -/
def arrowInterchange (B : LinearTwoCat.{0, u} k) :
    {i j l : Bool} → {a a' : arrowHom B i j} → {b b' : arrowHom B j l} → (f : a ⟶ a') →
      (g : b ⟶ b') →
      (((arrowRight B b).map a a').obj f ≫ ((arrowLeft B a').map b b').obj g ≅
        ((arrowLeft B a).map b b').obj g ≫ ((arrowRight B b').map a a').obj f)
  | false, false, false, _, _, _, _, _, _ => Iso.refl _
  | true, true, true, _, _, _, _, _, _ => Iso.refl _
  | false, false, true, _, _, _, _, _, g =>
    eqToIso (id_comp_comm g)
  | false, true, true, _, _, _, _, f, _ =>
    eqToIso (id_comp_comm f).symm
  | _, true, false, _, _, b, _, _, _ => b.elim.elim
  | true, false, _, a, _, _, _, _, _ => a.elim.elim

/-- The linear Gray category on two objects with `B` from the first to the second. -/
def arrowGray (B : LinearTwoCat.{0, u} k) : LinearGrayCat.{0, u} k Bool where
  hom := arrowHom B
  unit := arrowUnit B
  tensor := arrowTensor B
  tensor_assoc {i j l m} a b c := by
    cases i <;> cases j <;> cases l <;> cases m <;>
      first | exact a.elim.elim | exact b.elim.elim | exact c.elim.elim | rfl
  unit_tensor {i j} a := by cases i <;> cases j <;> first | exact a.elim.elim | rfl
  tensor_unit {i j} a := by cases i <;> cases j <;> first | exact a.elim.elim | rfl
  left := arrowLeft B
  right := arrowRight B
  left_unit {i j} x y := by cases i <;> cases j <;> first | exact x.elim.elim | rfl
  right_unit {i j} x y := by cases i <;> cases j <;> first | exact x.elim.elim | rfl
  left_tensor {i j l m} a b x y := by
    cases i <;> cases j <;> cases l <;> cases m <;>
      first | exact a.elim.elim | exact b.elim.elim | exact x.elim.elim | rfl
  right_tensor {i j l m} a b x y := by
    cases i <;> cases j <;> cases l <;> cases m <;>
      first | exact a.elim.elim | exact b.elim.elim | exact x.elim.elim | rfl
  left_right {i j l m} a b x y := by
    cases i <;> cases j <;> cases l <;> cases m <;>
      first | exact a.elim.elim | exact b.elim.elim | exact x.elim.elim | rfl
  interchange := arrowInterchange B
  interchange_natural_left {i j l} a a' b b' f f' η g := by
    cases i <;> cases j <;> cases l
    all_goals first | exact a.elim.elim | exact b.elim.elim | skip
    · exact Star.cell_ext (mul_comm _ _)
    · exact smul_id_whiskerRight (Star.scalar η) g (id_comp_comm g)
    · exact whiskerRight_id_comm η (id_comp_comm f).symm (id_comp_comm f').symm
    · exact Star.cell_ext (mul_comm _ _)
  interchange_natural_right {i j l} a a' b b' f g g' θ := by
    cases i <;> cases j <;> cases l
    all_goals first | exact a.elim.elim | exact b.elim.elim | skip
    · exact Star.cell_ext (mul_comm _ _)
    · exact id_whiskerLeft_comm θ (id_comp_comm g) (id_comp_comm g')
    · exact whiskerLeft_smul_id (Star.scalar θ) f (id_comp_comm f).symm
    · exact Star.cell_ext (mul_comm _ _)
  interchange_comp_left {i j l} a a' a'' b b' f f' g := by
    cases i <;> cases j <;> cases l
    all_goals first | exact a.elim.elim | exact b.elim.elim | skip
    · exact eqToHom_coherence_left (B := Star.twoCat k) rfl _ rfl rfl _
    · exact eqToHom_coherence_left (id_comp_comm g) _ (id_comp_comm g) (id_comp_comm g) _
    · exact eqToHom_coherence_left (id_comp_comm (f ≫ f')).symm _ (id_comp_comm f').symm
        (id_comp_comm f).symm _
    · exact eqToHom_coherence_left (B := Star.twoCat k) rfl _ rfl rfl _
  interchange_comp_right {i j l} a a' b b' b'' f g g' := by
    cases i <;> cases j <;> cases l
    all_goals first | exact a.elim.elim | exact b.elim.elim | skip
    · exact eqToHom_coherence_right (B := Star.twoCat k) rfl _ rfl rfl _
    · exact eqToHom_coherence_right (id_comp_comm (g ≫ g')) _ (id_comp_comm g) (id_comp_comm g') _
    · exact eqToHom_coherence_right (id_comp_comm f).symm _ (id_comp_comm f).symm
        (id_comp_comm f).symm _
    · exact eqToHom_coherence_right (B := Star.twoCat k) rfl _ rfl rfl _
  left_interchange {h i j l} c a a' b b' f g := by
    cases h <;> cases i <;> cases j <;> cases l
    all_goals first
      | exact c.elim.elim | exact a.elim.elim | exact b.elim.elim | rfl
      | exact one_smul_id_heq (Strict.id_comp (𝟙 c)).symm (id_comp_comm (𝟙 c)).symm
  right_interchange {i j l m} c a a' b b' f g := by
    cases i <;> cases j <;> cases l <;> cases m
    all_goals first
      | exact c.elim.elim | exact a.elim.elim | exact b.elim.elim | rfl
      | exact one_smul_id_heq (Strict.id_comp (𝟙 c)).symm (id_comp_comm (𝟙 c))
  middle_interchange {h i j l} c a a' b b' f g := by
    cases h <;> cases i <;> cases j <;> cases l
    all_goals first
      | exact c.elim.elim | exact a.elim.elim | exact b.elim.elim | rfl

/-- A scaled identity transported along an equality. -/
theorem smul_id_transport {x y : C} {p q : x ⟶ y} (c : k) (h : p = q) :
    c • 𝟙 p = eqToHom h ≫ (c • 𝟙 q) ≫ eqToHom h.symm := by
  subst h; simp

/-- A 2-functor carries identifications to identifications. -/
theorem map_eqToHom_heq {f : B → C} (F : LinearTwoFun B C f) {x y : B} {p p' : x ⟶ y}
    (h : p = p') {r r' : f x ⟶ f y} (h' : r = r') (e : (F.map x y).obj p = r) :
    HEq ((F.map x y).map (eqToHom h)) (eqToHom h') :=
  (heq_of_eq (eqToHom_map (F.map x y) h)).trans (eqToHom_heq_eqToHom _ _ e)

/-- A 2-functor carries the slide of identity 1-morphisms to the slide of identity 1-morphisms. -/
theorem map_id_comp_comm_heq {f : B → C} (F : LinearTwoFun B C f) {x y : B} (g : x ⟶ y) :
    HEq ((F.map x y).map (eqToHom (id_comp_comm g)))
      (eqToHom (id_comp_comm ((F.map x y).obj g))) :=
  map_eqToHom_heq F _ _ ((F.map_comp _ g).trans (congrArg (· ≫ _) (F.map_id x)))

/-- A 2-functor carries the slide of identity 1-morphisms to the slide of identity 1-morphisms. -/
theorem map_id_comp_comm_symm_heq {f : B → C} (F : LinearTwoFun B C f) {x y : B} (g : x ⟶ y) :
    HEq ((F.map x y).map (eqToHom (id_comp_comm g).symm))
      (eqToHom (id_comp_comm ((F.map x y).obj g)).symm) :=
  map_eqToHom_heq F _ _ ((F.map_comp g _).trans (congrArg (_ ≫ ·) (F.map_id y)))

/-- A 2-functor commutes with the scalars at objects. -/
theorem atObj_comp {f : B → C} (F : LinearTwoFun B C f) (b : B) (x y : Star.twoCat k) :
    (atObj b).map x y ⋙ F.map b b = (atObj (f b)).map x y := by
  have := (F.linear b b).2
  have := (F.linear b b).1
  refine CategoryTheory.Functor.ext (fun _ => F.map_id b) fun p q η => ?_
  change (F.map b b).map (Star.scalar η • 𝟙 (𝟙 b)) =
    eqToHom _ ≫ (Star.scalar η • 𝟙 (𝟙 (f b))) ≫ eqToHom _
  rw [Functor.map_smul, CategoryTheory.Functor.map_id]
  exact smul_id_transport (Star.scalar η) (F.map_id b)

/-- The maps of objects. -/
def arrowMapObj {f : B → C} (_ : LinearTwoFun B C f) :
    (i j : Bool) → arrowHom B i j → arrowHom C i j
  | false, true => f
  | true, false => id
  | false, false => id
  | true, true => id

/-- The 2-functors. -/
def arrowMapFn {f : B → C} (F : LinearTwoFun B C f) :
    (i j : Bool) → LinearTwoFun (arrowHom B i j) (arrowHom C i j) (arrowMapObj F i j)
  | false, true => F
  | true, false => LinearTwoFun.id _
  | false, false => LinearTwoFun.id _
  | true, true => LinearTwoFun.id _

/-- The functor of Gray categories of a 2-functor. -/
def arrowMap {f : B → C} (F : LinearTwoFun B C f) :
    LinearGrayCat.Functor (arrowGray B) (arrowGray C) where
  obj := arrowMapObj F
  fn := arrowMapFn F
  obj_unit i := by cases i <;> rfl
  obj_tensor {i j l} a b := by
    cases i <;> cases j <;> cases l <;> first | exact a.elim.elim | exact b.elim.elim | rfl
  fn_left {i j l} a x y := by
    cases i <;> cases j <;> cases l
    all_goals first
      | exact a.elim.elim | exact x.elim.elim | rfl
      | exact heq_of_eq (atObj_comp F a x y)
  fn_right {i j l} b x y := by
    cases i <;> cases j <;> cases l
    all_goals first
      | exact b.elim.elim | exact x.elim.elim | rfl
      | exact heq_of_eq (atObj_comp F b x y)
  fn_interchange {i j l a a' b b'} p q := by
    cases i <;> cases j <;> cases l
    all_goals first | exact a.elim.elim | exact b.elim.elim | rfl | skip
    · exact map_id_comp_comm_heq F q
    · exact map_id_comp_comm_symm_heq F p

/-- The functor of Gray categories is a weak equivalence exactly when the 2-functor is an
equivalence on categories of 1-morphisms and its values generate. -/
theorem isWeakEquivalence_arrowMap {f : B → C} (F : LinearTwoFun B C f) :
    (arrowMap F).IsWeakEquivalence ↔
      (∀ x y, (F.map x y).IsEquivalence) ∧ C.Generates f := by
  constructor
  · intro h
    exact ⟨h.isEquivalence false true, h.generates false true⟩
  · rintro ⟨h, h'⟩
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · cases i <;> cases j
      · exact fun x y => inferInstanceAs (𝟭 (x ⟶ y)).IsEquivalence
      · exact h
      · exact fun x => x.elim.elim
      · exact fun x y => inferInstanceAs (𝟭 (x ⟶ y)).IsEquivalence
    · cases i <;> cases j
      · exact (Star.twoCat k).generates_id
      · exact h'
      · exact fun x => x.elim.elim
      · exact (Star.twoCat k).generates_id

end ShortProofs.WeakEquivalence
