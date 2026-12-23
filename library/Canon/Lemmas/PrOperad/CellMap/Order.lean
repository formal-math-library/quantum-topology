/-
Diagrams of families indexed by linear orders, up to isomorphisms of morphisms of families.
-/
import Canon.Lemmas.PrOperad.Simplices
import Canon.Lemmas.InfinityCat.CoherentChains

/-!
# Diagrams of families indexed by linear orders

A simplex of `PrTensor.PrOp k` is determined by its vertices, its edges and the isomorphisms of
its triangles, which satisfy one equation for every four vertices.  This file gives the vocabulary:

* `PrTensor.PrOp.Fam.cellApp`: the component of an isomorphism of morphisms of families, with its
  rules for composites and whiskerings;
* `FactorizationHomology.Bridge.OrderData k J`: families, morphisms of families for the pairs
  `i ≤ j` and isomorphisms for the triples, with the units and the equation of four elements;
* `OrderData.Chain.value`, `OrderData.Chain.coh`: the composite along a chain of elements and its
  isomorphism with the morphism of the two ends; `coh_append` is their compatibility with
  concatenation.
-/

universe w v

open CategoryTheory

noncomputable section

namespace PrTensor.PrOp.Fam

variable {k : Type w} [CommRing k] {X Y Z : PrOp.Fam.{w} k}

/-- The component at an object of an isomorphism of morphisms of families. -/
def cellApp {f g : X ⟶ Y} (a : f ⟶ g) (x : X.total) :
    (Hom.functor f).obj x ⟶ (Hom.functor g).obj x :=
  a.1.hom.app x

theorem cell_ext {f g : X ⟶ Y} {a b : f ⟶ g} (h : ∀ x, cellApp a x = cellApp b x) : a = b :=
  hom₂_ext (NatTrans.ext (funext h))

@[simp]
theorem cellApp_id (f : X ⟶ Y) (x : X.total) : cellApp (𝟙 f) x = 𝟙 _ :=
  rfl

@[simp]
theorem cellApp_comp {f g h : X ⟶ Y} (a : f ⟶ g) (b : g ⟶ h) (x : X.total) :
    cellApp (a ≫ b) x = cellApp a x ≫ cellApp b x :=
  rfl

theorem cellApp_naturality {f g : X ⟶ Y} (a : f ⟶ g) {x x' : X.total} (u : x ⟶ x') :
    (Hom.functor f).map u ≫ cellApp a x' = cellApp a x ≫ (Hom.functor g).map u :=
  a.1.hom.naturality u

theorem cellApp_eqToHom {f g : X ⟶ Y} (h : f = g) (x : X.total) :
    cellApp (eqToHom h) x = eqToHom (congrArg (fun t => (Hom.functor t).obj x) h) := by
  subst h
  rfl

/-- Horizontal composition of isomorphisms of morphisms of families. -/
def hcomp {f f' : X ⟶ Y} {g g' : Y ⟶ Z} (a : f ⟶ f') (b : g ⟶ g') : f ≫ g ⟶ f' ≫ g' :=
  (compFunctor X Y Z).map (X := (f, g)) (Y := (f', g')) (a, b)

theorem cellApp_hcomp {f f' : X ⟶ Y} {g g' : Y ⟶ Z} (a : f ⟶ f') (b : g ⟶ g') (x : X.total) :
    cellApp (hcomp a b) x =
      cellApp b ((Hom.functor f).obj x) ≫ (Hom.functor g').map (cellApp a x) :=
  rfl

theorem cellApp_hcomp' {f f' : X ⟶ Y} {g g' : Y ⟶ Z} (a : f ⟶ f') (b : g ⟶ g') (x : X.total) :
    cellApp (hcomp a b) x =
      (Hom.functor g).map (cellApp a x) ≫ cellApp b ((Hom.functor f').obj x) := by
  rw [cellApp_hcomp, cellApp_naturality]

theorem hcomp_comp {f f' f'' : X ⟶ Y} {g g' g'' : Y ⟶ Z} (a : f ⟶ f') (a' : f' ⟶ f'')
    (b : g ⟶ g') (b' : g' ⟶ g'') : hcomp (a ≫ a') (b ≫ b') = hcomp a b ≫ hcomp a' b' :=
  (compFunctor X Y Z).map_comp (X := (f, g)) (Y := (f', g')) (Z := (f'', g'')) (a, b) (a', b')

theorem hcomp_id (f : X ⟶ Y) (g : Y ⟶ Z) : hcomp (𝟙 f) (𝟙 g) = 𝟙 (f ≫ g) :=
  (compFunctor X Y Z).map_id (f, g)

/-- An isomorphism of morphisms of families composed with the morphism `g`. -/
def whiskerRight {f f' : X ⟶ Y} (a : f ⟶ f') (g : Y ⟶ Z) : f ≫ g ⟶ f' ≫ g :=
  hcomp a (𝟙 g)

/-- The morphism `f` composed with an isomorphism of morphisms of families. -/
def whiskerLeft (f : X ⟶ Y) {g g' : Y ⟶ Z} (b : g ⟶ g') : f ≫ g ⟶ f ≫ g' :=
  hcomp (𝟙 f) b

@[simp]
theorem cellApp_whiskerRight {f f' : X ⟶ Y} (a : f ⟶ f') (g : Y ⟶ Z) (x : X.total) :
    cellApp (whiskerRight a g) x = (Hom.functor g).map (cellApp a x) :=
  (cellApp_hcomp a (𝟙 g) x).trans (Category.id_comp _)

@[simp]
theorem cellApp_whiskerLeft (f : X ⟶ Y) {g g' : Y ⟶ Z} (b : g ⟶ g') (x : X.total) :
    cellApp (whiskerLeft f b) x = cellApp b ((Hom.functor f).obj x) :=
  (cellApp_hcomp' (𝟙 f) b x).trans (by
    rw [cellApp_id, CategoryTheory.Functor.map_id]
    exact Category.id_comp _)

end PrTensor.PrOp.Fam

namespace FactorizationHomology.Bridge

variable {A B : Type*} [Category A] [Category B]

/-- The rearrangement of composites in the induction step of `Chain.coh_append`. -/
theorem comp_map_comp (F : A ⥤ B) {a₀ a₁ a₂ : A} {b₀ b₁ b₂ b₃ : B} (B₁ : b₀ ⟶ F.obj a₀)
    (B₂ : a₀ ⟶ a₁) {M₀ M₀' : a₁ ⟶ a₂} (T : F.obj a₂ ⟶ b₃) (A₁ : b₀ ⟶ b₁) (hM : M₀' = M₀)
    {A₂ : b₁ ⟶ F.obj a₁} {K : b₁ ⟶ b₂} {e : b₂ ⟶ b₃} (key : K ≫ e = A₂ ≫ F.map M₀ ≫ T)
    (hco : B₁ ≫ F.map B₂ = A₁ ≫ A₂) :
    (A₁ ≫ K) ≫ e = B₁ ≫ F.map (B₂ ≫ M₀') ≫ T := by
  subst hM
  rw [Category.assoc, key, Functor.map_comp, Category.assoc, ← Category.assoc A₁, ← hco,
    Category.assoc]

open PrTensor PrTensor.PrOp.Fam

/-- Composing an isomorphism with the identity of the source, up to the unit laws. -/
theorem eqToHom_comp_hcomp_eqToHom {k : Type w} [CommRing k] {X Y : PrOp.Fam.{w} k}
    {u : X ⟶ X} (hu : u = 𝟙 X) {f g : X ⟶ Y} (a : f ⟶ g) (h₀ : f = u ≫ f)
    (h₁ : g = 𝟙 X ≫ g) : a ≫ eqToHom h₁ = eqToHom h₀ ≫ hcomp (eqToHom hu) a := by
  subst hu
  refine cell_ext fun x => ?_
  change cellApp a x ≫ 𝟙 _ = 𝟙 _ ≫ (cellApp a x ≫ (Hom.functor g).map (𝟙 x))
  rw [CategoryTheory.Functor.map_id, Category.id_comp]

/-- A morphism of families with its ends. -/
structure Arr (k : Type w) [CommRing k] where
  /-- The source. -/
  src : PrOp.Fam.{w} k
  /-- The target. -/
  tgt : PrOp.Fam.{w} k
  /-- The morphism. -/
  hom : src ⟶ tgt

/-- Three morphisms of families around a triangle and an isomorphism from the long side to the
composite of the short ones. -/
structure Tri (k : Type w) [CommRing k] where
  /-- The first vertex. -/
  pt₀ : PrOp.Fam.{w} k
  /-- The second vertex. -/
  pt₁ : PrOp.Fam.{w} k
  /-- The third vertex. -/
  pt₂ : PrOp.Fam.{w} k
  /-- The first side. -/
  hom₀₁ : pt₀ ⟶ pt₁
  /-- The second side. -/
  hom₁₂ : pt₁ ⟶ pt₂
  /-- The long side. -/
  hom₀₂ : pt₀ ⟶ pt₂
  /-- The isomorphism from the long side to the composite. -/
  cell : hom₀₂ ⟶ hom₀₁ ≫ hom₁₂

/-- A diagram of families indexed by a linear order, up to coherent isomorphism: a morphism for
every pair `i ≤ j` and an isomorphism for every triple, with units and the equation of four
elements. -/
structure OrderData (k : Type w) [CommRing k] (J : Type v) [LinearOrder J] where
  /-- The families. -/
  obj : J → PrOp.Fam.{w} k
  /-- The morphism of a pair. -/
  map : ∀ {i j : J}, i ≤ j → (obj i ⟶ obj j)
  /-- The isomorphism of a triple. -/
  cell : ∀ {i j l : J} (h : i ≤ j) (h' : j ≤ l), map (h.trans h') ⟶ map h ≫ map h'
  map_refl : ∀ i, map (le_refl i) = 𝟙 (obj i)
  cell_refl_left : ∀ {i j : J} (h : i ≤ j),
    cell (le_refl i) h = eqToHom (by rw [map_refl, Category.id_comp])
  cell_refl_right : ∀ {i j : J} (h : i ≤ j),
    cell h (le_refl j) = eqToHom (by rw [map_refl, Category.comp_id])
  cocycle : ∀ {i j l m : J} (h₁ : i ≤ j) (h₂ : j ≤ l) (h₃ : l ≤ m) (x : (obj i).total),
    cellApp (cell (h₁.trans h₂) h₃) x ≫
        (Hom.functor (map h₃)).map (cellApp (cell h₁ h₂) x) =
      cellApp (cell h₁ (h₂.trans h₃)) x ≫ cellApp (cell h₂ h₃) ((Hom.functor (map h₁)).obj x)

namespace OrderData

variable {k : Type w} [CommRing k] {J : Type v} [LinearOrder J] (D : OrderData k J)

/-- The morphism of a pair, with its ends. -/
def arr {i j : J} (h : i ≤ j) : Arr k :=
  ⟨D.obj i, D.obj j, D.map h⟩

/-- The isomorphism of a triple, with the sides of the triangle. -/
def tri {i j l : J} (h : i ≤ j) (h' : j ≤ l) : Tri k :=
  ⟨D.obj i, D.obj j, D.obj l, D.map h, D.map h', D.map (h.trans h'), D.cell h h'⟩

/-- A diagram indexed by a linear order is determined by its families, morphisms and
isomorphisms. -/
theorem ext_of_tri {D D' : OrderData k J}
    (h : ∀ (i j l : J) (hij : i ≤ j) (hjl : j ≤ l), D.tri hij hjl = D'.tri hij hjl) : D = D' := by
  obtain ⟨obj, map, cell, _, _, _, _⟩ := D
  obtain ⟨obj', map', cell', _, _, _, _⟩ := D'
  obtain rfl : obj = obj' := funext fun i => congrArg Tri.pt₀ (h i i i le_rfl le_rfl)
  have hmap : @map = @map' := by
    funext i j hij
    have h1 := h i i j le_rfl hij
    simp only [tri, Tri.mk.injEq, heq_eq_eq, true_and] at h1
    exact h1.2.1
  subst hmap
  obtain rfl : @cell = @cell' := by
    funext i j l hij hjl
    have h1 := h i j l hij hjl
    simp only [tri, Tri.mk.injEq, heq_eq_eq, true_and] at h1
    exact h1
  rfl

/-- A chain of elements of `J` from `a` to `b`. -/
inductive Chain : J → J → Type v
  | nil (a : J) : Chain a a
  | cons {a b : J} (c : J) (h : a < c) (t : Chain c b) : Chain a b

namespace Chain

/-- The end of a chain is above its beginning. -/
theorem le {a b : J} : Chain a b → a ≤ b
  | nil _ => le_rfl
  | cons _ h t => h.le.trans t.le

/-- The elements of a chain. -/
def set {a b : J} : Chain a b → Set J
  | nil a => {a}
  | cons (a := a) _ _ t => insert a t.set

theorem left_mem {a b : J} : ∀ s : Chain a b, a ∈ s.set
  | nil _ => rfl
  | cons _ _ _ => Or.inl rfl

theorem right_mem {a b : J} : ∀ s : Chain a b, b ∈ s.set
  | nil _ => rfl
  | cons _ _ t => Or.inr t.right_mem

theorem left_le {a b : J} : ∀ (s : Chain a b), ∀ x ∈ s.set, a ≤ x
  | nil _, _, hx => le_of_eq (Eq.symm hx)
  | cons _ h t, x, hx => by
    rcases hx with rfl | hx
    · exact le_rfl
    · exact h.le.trans (t.left_le x hx)

theorem le_right {a b : J} : ∀ (s : Chain a b), ∀ x ∈ s.set, x ≤ b
  | nil _, _, hx => le_of_eq hx
  | cons c h t, x, hx => by
    rcases hx with rfl | hx
    · exact (cons c h t).le
    · exact t.le_right x hx

/-- A chain is determined by its elements. -/
theorem eq_of_set_eq {a b : J} (s t : Chain a b) (h : s.set = t.set) : s = t := by
  induction s with
  | nil a =>
    cases t with
    | nil => rfl
    | cons c hc t => exact absurd t.le (not_le.2 hc)
  | cons c hc s ih =>
    cases t with
    | nil => exact absurd s.le (not_le.2 hc)
    | cons c' hc' t =>
      rename_i a b
      have hns : a ∉ s.set := fun hm => absurd (s.left_le a hm) (not_le.2 hc)
      have hnt : a ∉ t.set := fun hm => absurd (t.left_le a hm) (not_le.2 hc')
      have hst : s.set = t.set := by
        change insert a s.set = insert a t.set at h
        rw [← Set.insert_sdiff_self_of_notMem hns, h, Set.insert_sdiff_self_of_notMem hnt]
      obtain rfl : c = c' :=
        le_antisymm (s.left_le c' (hst ▸ t.left_mem)) (t.left_le c (hst ▸ s.left_mem))
      rw [ih t hst]

/-- Every finite set of an interval that contains both ends is the set of a chain. -/
theorem exists_set_eq {a b : J} (hab : a ≤ b) (I : Set J) (hI : I.Finite) (ha : a ∈ I)
    (hb : b ∈ I) (hl : ∀ x ∈ I, a ≤ x) (hr : ∀ x ∈ I, x ≤ b) :
    ∃ s : Chain a b, s.set = I := by
  induction hn : I.ncard using Nat.strong_induction_on generalizing a I with
  | _ n ih =>
    rcases eq_or_ne a b with rfl | hne
    · exact ⟨nil a, Set.ext fun x => ⟨fun hx => (hx : x = a) ▸ ha,
        fun hx => le_antisymm (hr x hx) (hl x hx)⟩⟩
    · have hlt : a < b := lt_of_le_of_ne hab hne
      have hne' : (I \ {a}).Nonempty := ⟨b, hb, hne.symm⟩
      obtain ⟨c, ⟨hc, hca⟩, hmin⟩ :=
        (hI.sdiff (t := {a})).exists_minimalFor id (I \ {a}) hne'
      have hcl : ∀ x ∈ I \ {a}, c ≤ x := fun x hx => by
        rcases le_total c x with h | h
        · exact h
        · exact hmin hx h
      have hac : a < c := lt_of_le_of_ne (hl c hc) (Ne.symm hca)
      obtain ⟨s, hs⟩ := ih (I \ {a}).ncard
        (hn ▸ Set.ncard_sdiff_singleton_lt_of_mem ha hI) (hr c hc) (I \ {a}) hI.sdiff
        ⟨hc, hca⟩ ⟨hb, hne.symm⟩ hcl (fun x hx => hr x hx.1) rfl
      refine ⟨cons c hac s, ?_⟩
      change insert a s.set = I
      rw [hs, Set.insert_sdiff_singleton, Set.insert_eq_of_mem ha]

/-- Concatenation of chains. -/
def append {a b c : J} : Chain a b → Chain b c → Chain a c
  | nil _, t => t
  | cons d h s, t => cons d h (s.append t)

theorem set_append {a b c : J} : ∀ (s : Chain a b) (t : Chain b c),
    (s.append t).set = s.set ∪ t.set
  | nil _, t => (Set.union_eq_right.2 fun _ hx => (hx : _ = _) ▸ t.left_mem).symm
  | cons d h s, t => by
    change insert _ (s.append t).set = _
    rw [set_append s t]
    exact Set.insert_union.symm

/-- The composite of the morphisms along a chain. -/
def value (D : OrderData k J) {a b : J} : Chain a b → (D.obj a ⟶ D.obj b)
  | nil _ => 𝟙 _
  | cons _ h t => D.map h.le ≫ t.value D

/-- The isomorphism from the morphism of the two ends to the composite along a chain. -/
def coh (D : OrderData k J) {a b : J} : ∀ s : Chain a b, D.map s.le ⟶ s.value D
  | nil a => eqToHom (D.map_refl a)
  | cons _ h t => D.cell h.le t.le ≫ whiskerLeft (D.map h.le) (t.coh D)

theorem value_append {a b c : J} : ∀ (s : Chain a b) (t : Chain b c),
    (s.append t).value D = s.value D ≫ t.value D
  | nil _, _ => rfl
  | cons _ h s, t => congrArg (D.map h.le ≫ ·) (value_append s t)

/-- The isomorphism of a concatenation is that of the triple of ends followed by those of the two
parts. -/
theorem coh_append {a b c : J} (s : Chain a b) (t : Chain b c) :
    (s.append t).coh D ≫ eqToHom (value_append D s t) =
      D.cell s.le t.le ≫ hcomp (s.coh D) (t.coh D) := by
  induction s with
  | nil a =>
    rw [D.cell_refl_left t.le]
    exact eqToHom_comp_hcomp_eqToHom (D.map_refl a) (t.coh D) _ (Category.id_comp _).symm
  | cons d h s ih =>
    rename_i a b
    refine cell_ext fun x => ?_
    have key := congrArg (fun q => cellApp q ((Hom.functor (D.map h.le)).obj x)) (ih t)
    simp only [cellApp_comp, cellApp_eqToHom, cellApp_hcomp'] at key
    simp only [cellApp_comp, cellApp_hcomp', cellApp_eqToHom]
    have e₁ : cellApp ((cons d h (s.append t)).coh D) x =
        cellApp (D.cell h.le (s.append t).le) x ≫
          cellApp ((s.append t).coh D) ((Hom.functor (D.map h.le)).obj x) :=
      (cellApp_comp _ _ x).trans (congrArg _ (cellApp_whiskerLeft _ _ x))
    refine Eq.trans ?_ ((comp_map_comp _ _ _ _ _ (cellApp_whiskerLeft (D.map h.le) (s.coh D) x)
      key (D.cocycle h.le s.le t.le x)))
    exact congrArg (· ≫ _) e₁

end Chain

end OrderData

end FactorizationHomology.Bridge
