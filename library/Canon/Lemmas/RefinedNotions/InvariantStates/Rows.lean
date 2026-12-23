/-
Rows of colours and their braids.
-/
import Canon.DefectTQFT.RTDefect.Data.Invariance
import Canon.Lemmas.Braid.Geometric
import Canon.Lemmas.DefectTQFT.RTDefect.StrandTurns
import Canon.TensorCat.TensorWord

/-!
# Rows of colours

The product of a row of colours is also the product of a word that ends in the unit.  The braiding
of two neighbours in this word is the action of a generator of the braid group, after the colours
are sent to copies of one object, and the twist of a letter is a full turn of its strand.  Morphisms
to copies of one object detect every morphism from the unit to the row.

## Main results

* `RefinedNotions.InvariantStates.follows_braidAt`: the braiding of two neighbours follows its braid.
* `RefinedNotions.InvariantStates.eq_of_colourUpper`: morphisms to copies of one object detect states.
-/

open CategoryTheory MonoidalCategory TensorCat BraidRep Braid DefectTQFT.RTDefect

noncomputable section

universe w v u

namespace RefinedNotions.InvariantStates

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] {n : ℕ}

/-- The colours of the points of a sphere whose first point is transparent, so that the word read
from the last point to the first is the row `X`, followed by the unit. -/
def rowColour (X : Fin n → B) : Fin (n + 1) → B :=
  Fin.cons (𝟙_ B) fun j => X j.rev

/-- The word of these colours. -/
abbrev rowWord (X : Fin n → B) : List B :=
  List.ofFn fun k : Fin (n + 1) => rowColour X k.rev

theorem rowWord_eq (X : Fin n → B) : rowWord X = List.ofFn X ++ [𝟙_ B] := by
  rw [rowWord, List.ofFn_succ', List.concat_eq_append]
  congr 2
  · funext i
    rw [Fin.rev_castSucc, rowColour, Fin.cons_succ, Fin.rev_rev]
  · rw [Fin.rev_last, rowColour, Fin.cons_zero]

/-- The product of a row, with the unit added at the end. -/
def addUnit : ∀ {n : ℕ} (Y : Fin n → B), orderedTensor Y ≅ tensorWord (List.ofFn Y ++ [𝟙_ B])
  | 0, _ => (λ_ (𝟙_ B)).symm ≪≫ eqToIso (by rw [List.ofFn_zero]; rfl)
  | _ + 1, Y => whiskerLeftIso (Y 0) (addUnit fun i => Y i.succ) ≪≫
      eqToIso (by rw [List.ofFn_succ]; rfl)

/-- The row as the word of a sphere. -/
def rowIso (X : Fin n → B) : orderedTensor X ≅ tensorWord (rowWord X) :=
  addUnit _ ≪≫ eqToIso (congrArg tensorWord (rowWord_eq X).symm)

variable [BraidedCategory B]

/-- The morphism `W` between two rows **follows** the braid `β` whose strand `i` makes `t i` full
turns: the braid carries each strand to a like one, and coloured in copies of any object the
morphism is the braid of the turned strands. -/
def Follows (θ : 𝟭 B ≅ 𝟭 B) (β : BraidGroup n) (t : Fin n → ℤ) (X Y : Fin n → B)
    (W : orderedTensor X ⟶ orderedTensor Y) : Prop :=
  ∃ h : ∀ i, X i = Y (BraidGroup.toPerm n β i), ∀ (Z : B) (z : ∀ i, Y i ⟶ Z),
    W ≫ colourUpper z = colourUpper (fun i => (fullTurns θ (t i) (X i)).hom ≫ eqToHom (h i) ≫
      z (BraidGroup.toPerm n β i)) ≫ (rep Z n β).hom

theorem follows_id (θ : 𝟭 B ≅ 𝟭 B) (X : Fin n → B) : Follows θ 1 0 X X (𝟙 _) := by
  refine ⟨fun i => by rw [map_one]; rfl, fun Z z => ?_⟩
  have h (k) {p} (hp : p = k) (e : X k = X p) :
      (fullTurns θ ((0 : Fin n → ℤ) k) (X k)).hom ≫ eqToHom e ≫ z p = z k := by
    subst hp
    simp
  rw [funext fun k => h k (by rw [map_one]; rfl) _, map_one, Category.id_comp]
  exact (Category.comp_id _).symm

theorem Follows.comp {θ : 𝟭 B ≅ 𝟭 B} {β γ : BraidGroup n} {t t' : Fin n → ℤ} {X Y Z : Fin n → B}
    {W : orderedTensor X ⟶ orderedTensor Y} {W' : orderedTensor Y ⟶ orderedTensor Z}
    (h : Follows θ β t X Y W) (h' : Follows θ γ t' Y Z W') :
    Follows θ (γ * β) (fun i => t i + t' (BraidGroup.toPerm n β i)) X Z (W ≫ W') := by
  obtain ⟨e, h⟩ := h
  obtain ⟨e', h'⟩ := h'
  refine ⟨fun i => by rw [map_mul]; exact (e i).trans (e' _), fun T z => ?_⟩
  have key (k) {p} (hp : p = BraidGroup.toPerm n γ (BraidGroup.toPerm n β k)) (a : X k = Z p) :
      (fullTurns θ (t k + t' (BraidGroup.toPerm n β k)) (X k)).hom ≫ eqToHom a ≫ z p =
        (fullTurns θ (t k) (X k)).hom ≫ eqToHom (e k) ≫
          (fullTurns θ (t' (BraidGroup.toPerm n β k)) (Y (BraidGroup.toPerm n β k))).hom ≫
            eqToHom (e' _) ≫ z (BraidGroup.toPerm n γ (BraidGroup.toPerm n β k)) := by
    subst hp
    rw [fullTurns_add, Iso.trans_hom, Category.assoc,
      reassoc_of% (comp_fullTurns θ (eqToHom (e k))), eqToHom_trans_assoc]
  rw [funext fun k => key k (by rw [map_mul]; rfl) _, map_mul, Category.assoc, h',
    reassoc_of% (h T)]
  rfl

theorem Follows.inv {θ : 𝟭 B ≅ 𝟭 B} {β : BraidGroup n} {t : Fin n → ℤ} {X Y : Fin n → B}
    {W : orderedTensor X ⟶ orderedTensor Y} [IsIso W] (h : Follows θ β t X Y W) :
    Follows θ β⁻¹ (fun i => -t (BraidGroup.toPerm n β⁻¹ i)) Y X (CategoryTheory.inv W) := by
  obtain ⟨e, h⟩ := h
  have e' (i) : Y i = X (BraidGroup.toPerm n β⁻¹ i) := by
    rw [e, map_inv]
    exact congrArg Y ((BraidGroup.toPerm n β).apply_symm_apply i).symm
  refine ⟨e', fun T z => ?_⟩
  have key (k) {p} (hp : p = k) (a : Y (BraidGroup.toPerm n β k) = X p) :
      (fullTurns θ (t k) (X k)).hom ≫ eqToHom (e k) ≫
        (fullTurns θ (-t p) (Y (BraidGroup.toPerm n β k))).hom ≫ eqToHom a ≫ z p = z k := by
    subst hp
    rw [reassoc_of% (comp_fullTurns θ (eqToHom (e p))), eqToHom_trans_assoc, fullTurns_neg]
    simp
  have hr : (rep T n β).hom ≫ (rep T n β⁻¹).hom = 𝟙 _ := by
    rw [map_inv]
    exact (rep T n β).hom_inv_id
  rw [IsIso.inv_comp_eq, ← Category.assoc, h, Category.assoc, hr, Category.comp_id]
  exact congrArg colourUpper (funext fun k => (key k (by
    rw [map_inv]
    exact (BraidGroup.toPerm n β).symm_apply_apply k) _).symm)

omit [BraidedCategory B] in
theorem addUnit_hom_comp (Y : Fin (n + 1) → B) {W : B}
    (h : tensorWord (List.ofFn (fun i => Y i.succ) ++ [𝟙_ B]) = W)
    (h' : tensorWord (List.ofFn Y ++ [𝟙_ B]) = Y 0 ⊗ W) :
    (addUnit Y).hom ≫ eqToHom h' = Y 0 ◁ ((addUnit fun i => Y i.succ).hom ≫ eqToHom h) := by
  subst h
  rw [eqToHom_refl, Category.comp_id]
  exact (Category.assoc ..).trans
    ((congrArg _ (eqToHom_trans h'.symm h')).trans (Category.comp_id _))

omit [BraidedCategory B] in
theorem comp_addUnit_inv (Y : Fin (n + 1) → B) {W : B}
    (h : W = tensorWord (List.ofFn (fun i => Y i.succ) ++ [𝟙_ B]))
    (h' : Y 0 ⊗ W = tensorWord (List.ofFn Y ++ [𝟙_ B])) :
    eqToHom h' ≫ (addUnit Y).inv = Y 0 ◁ (eqToHom h ≫ (addUnit fun i => Y i.succ).inv) := by
  subst h
  rw [eqToHom_refl, Category.id_comp]
  exact (Category.assoc ..).symm.trans
    ((congrArg (· ≫ _) (eqToHom_trans h' h'.symm)).trans (Category.id_comp _))

/-- The braiding is natural in a longer word. -/
theorem braiding_comp {X Y Z R W T : B} (f : X ⟶ Z) (g : Y ⟶ Z) (c : R ⟶ T) (a : R ≅ W) :
    X ◁ Y ◁ a.hom ≫ ((α_ X Y W).inv ≫ (β_ X Y).hom ▷ W ≫ (α_ Y X W).hom) ≫
      Y ◁ X ◁ a.inv ≫ (g ⊗ₘ f ⊗ₘ c) = (f ⊗ₘ g ⊗ₘ c) ≫ (braidFirst Z T).hom := by
  rw [braidFirst_hom, Category.assoc, Category.assoc, associator_inv_naturality_right_assoc,
    whisker_exchange_assoc, associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
    ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, ← associator_naturality,
    whiskerRight_comp_tensorHom_assoc, ← BraidedCategory.braiding_naturality,
    ← tensorHom_comp_whiskerRight_assoc, associator_inv_naturality_assoc]

variable {Λ : Type w} (obj : Λ → B)

/-- A row in which the first two letters are exchanged. -/
theorem eq_cons_of_adjSwap_zero {m : ℕ} {x y : Λ} {r : Fin m → Λ} {s' : Fin (m + 1 + 1) → Λ}
    (h : ∀ k, s' (BraidGroup.adjSwap (m + 1 + 1) (0 : Fin (m + 1)) k) =
      Fin.cons (α := fun _ => Λ) x (Fin.cons y r) k) :
    s' = Fin.cons y (Fin.cons x r) := by
  funext k
  obtain ⟨k, rfl⟩ := (BraidGroup.adjSwap (m + 1 + 1) (0 : Fin (m + 1))).surjective k
  refine (h k).trans (Eq.symm ?_)
  induction k using Fin.cases with
  | zero =>
    exact congrArg (Fin.cons (α := fun _ => Λ) y (Fin.cons x r))
      (Fin.ext (adjSwap_val_left (n := m + 2) (0 : Fin (m + 1)) (k := 0) rfl) : _ = Fin.succ 0)
  | succ k =>
    induction k using Fin.cases with
    | zero =>
      exact congrArg (Fin.cons (α := fun _ => Λ) y (Fin.cons x r))
        (Fin.ext (adjSwap_val_right (n := m + 2) (0 : Fin (m + 1)) (k := Fin.succ 0) rfl) :
          _ = (0 : Fin (m + 1 + 1)))
    | succ k =>
      exact congrArg (Fin.cons (α := fun _ => Λ) y (Fin.cons x r)) (Fin.ext
        (adjSwap_val_other (n := m + 2) (0 : Fin (m + 1)) (k := k.succ.succ) (by simp) (by simp)))

theorem adjSwap_succ_succ {m : ℕ} (j : Fin m) (k : Fin (m + 1)) :
    BraidGroup.adjSwap (m + 1 + 1) (j.succ : Fin (m + 1)) k.succ =
      (BraidGroup.adjSwap (m + 1) j k).succ := by
  ext
  by_cases h₁ : (k : ℕ) = j
  · rw [adjSwap_val_left (n := m + 1 + 1) (j.succ : Fin (m + 1)) (by simp [h₁]), Fin.val_succ,
      Fin.val_succ, adjSwap_val_left (n := m + 1) j h₁]
  · by_cases h₂ : (k : ℕ) = j + 1
    · rw [adjSwap_val_right (n := m + 1 + 1) (j.succ : Fin (m + 1)) (by simp [h₂]), Fin.val_succ,
        Fin.val_succ, adjSwap_val_right (n := m + 1) j h₂]
    · rw [adjSwap_val_other (n := m + 1 + 1) (j.succ : Fin (m + 1)) (by simpa using h₁)
        (by simpa using h₂), Fin.val_succ, Fin.val_succ, adjSwap_val_other (n := m + 1) j h₁ h₂]

omit [BraidedCategory B] in
theorem whiskerLeft_square {X Z P Q R S T T' : B} (x : X ⟶ Z) {a : P ⟶ Q} {b : Q ⟶ R} {c : R ⟶ S}
    {d : S ⟶ T} {e : P ⟶ T'} {g : T' ⟶ T} (h : a ≫ b ≫ c ≫ d = e ≫ g) :
    X ◁ a ≫ X ◁ b ≫ X ◁ c ≫ (x ⊗ₘ d) = (x ⊗ₘ e) ≫ Z ◁ g := by
  rw [tensorHom_comp_whiskerLeft, ← h, whiskerLeft_comp_tensorHom, whiskerLeft_comp_tensorHom,
    whiskerLeft_comp_tensorHom]

/-- The braiding of two neighbours, after the morphisms to copies of one object. -/
theorem braidAt_colourUpper {Z : B} (z : ∀ X, obj X ⟶ Z) : ∀ (m : ℕ) (i : Fin m)
    (s s' : Fin (m + 1) → Λ) (A : List B) (X Y : B) (D : List B) (_ : A.length = i)
    (hs : (List.ofFn fun i => obj (s i)) ++ [𝟙_ B] = A ++ X :: Y :: D)
    (_ : ∀ k, s' (BraidGroup.adjSwap (m + 1) i k) = s k)
    (ht : A ++ Y :: X :: D = (List.ofFn fun i => obj (s' i)) ++ [𝟙_ B]),
    (addUnit fun i => obj (s i)).hom ≫ eqToHom (congrArg tensorWord hs) ≫ braidAt A X Y D ≫
      eqToHom (congrArg tensorWord ht) ≫ (addUnit fun i => obj (s' i)).inv ≫
        colourUpper (fun i => z (s' i)) = colourUpper (fun i => z (s i)) ≫ (gen Z m i).hom
  | 0, i, _, _, _, _, _, _, _, _, _, _ => i.elim0
  | m + 1, i, s, s', A, X, Y, D, hA, hs, h, ht => by
    induction i using Fin.cases with
    | zero =>
      obtain rfl : A = [] := List.length_eq_zero_iff.1 hA
      obtain ⟨x, y, r, rfl⟩ : ∃ x y r, s = Fin.cons x (Fin.cons y r) :=
        ⟨s 0, s 1, fun k => s k.succ.succ, by
          funext k
          induction k using Fin.cases with
          | zero => rfl
          | succ k => induction k using Fin.cases <;> rfl⟩
      obtain rfl := eq_cons_of_adjSwap_zero h
      have hs' := hs
      rw [List.ofFn_succ, List.ofFn_succ] at hs'
      obtain ⟨rfl, rfl, rfl⟩ : obj x = X ∧ obj y = Y ∧
          (List.ofFn fun i => obj (r i)) ++ [𝟙_ B] = D := by
        simpa using hs'
      have e : ∀ y, (List.ofFn fun i => obj (Fin.cons (α := fun _ => Λ) y r i)) ++ [𝟙_ B] =
          obj y :: ((List.ofFn fun i => obj (r i)) ++ [𝟙_ B]) := fun y => by
        rw [List.ofFn_succ]
        rfl
      have h₁ : (addUnit fun i => obj (Fin.cons (α := fun _ => Λ) x (Fin.cons y r) i)).hom ≫
          eqToHom (congrArg tensorWord hs) = obj x ◁ obj y ◁ (addUnit fun i => obj (r i)).hom :=
        (addUnit_hom_comp (fun i => obj (Fin.cons (α := fun _ => Λ) x (Fin.cons y r) i))
          (congrArg tensorWord (e y)) _).trans (congrArg (obj x ◁ ·)
            ((addUnit_hom_comp (fun i => obj (Fin.cons (α := fun _ => Λ) y r i)) rfl _).trans
              (congrArg (obj y ◁ ·) (Category.comp_id _))))
      have h₂ : eqToHom (congrArg tensorWord ht) ≫
          (addUnit fun i => obj (Fin.cons (α := fun _ => Λ) y (Fin.cons x r) i)).inv =
            obj y ◁ obj x ◁ (addUnit fun i => obj (r i)).inv :=
        (comp_addUnit_inv (fun i => obj (Fin.cons (α := fun _ => Λ) y (Fin.cons x r) i))
          (congrArg tensorWord (e x).symm) _).trans (congrArg (obj y ◁ ·)
            ((comp_addUnit_inv (fun i => obj (Fin.cons (α := fun _ => Λ) x r i)) rfl _).trans
              (congrArg (obj x ◁ ·) (Category.id_comp _))))
      have h₃ := braiding_comp (z x) (z y) (colourUpper fun i => z (r i))
        (addUnit fun i => obj (r i))
      rw [← Category.assoc, h₁]
      refine Eq.trans ?_ h₃
      congr 2
      rw [← Category.assoc, h₂]
      rfl
    | succ j =>
      obtain _ | ⟨U, A⟩ := A
      · exact absurd hA (by simp)
      obtain ⟨x, r, rfl⟩ : ∃ x r, s = Fin.cons x r :=
        ⟨s 0, fun k => s k.succ, (Fin.cons_self_tail s).symm⟩
      obtain ⟨x', r', rfl⟩ : ∃ x r, s' = Fin.cons x r :=
        ⟨s' 0, fun k => s' k.succ, (Fin.cons_self_tail s').symm⟩
      have h₀ : BraidGroup.adjSwap (m + 1 + 1) (j.succ : Fin (m + 1)) 0 = 0 :=
        Fin.ext (adjSwap_val_other (n := m + 2) (j.succ : Fin (m + 1)) (k := 0) (by simp) (by simp))
      obtain rfl : x' = x :=
        (congrArg (Fin.cons (α := fun _ => Λ) x' r') h₀).symm.trans (h 0)
      have hr : ∀ k, r' (BraidGroup.adjSwap (m + 1) j k) = r k := fun k =>
        (congrArg (Fin.cons (α := fun _ => Λ) x' r') (adjSwap_succ_succ j k)).symm.trans (h k.succ)
      have hs' := hs
      have ht' := ht
      rw [List.ofFn_succ] at hs' ht'
      obtain ⟨rfl, hs₁⟩ : obj x' = U ∧
          (List.ofFn fun i => obj (r i)) ++ [𝟙_ B] = A ++ X :: Y :: D := by
        simpa using hs'
      have ht₁ : A ++ Y :: X :: D = (List.ofFn fun i => obj (r' i)) ++ [𝟙_ B] := by
        simpa using ht'
      have ih := braidAt_colourUpper z m j r r' A X Y D (by simpa using hA) hs₁ hr ht₁
      have h₁ : (addUnit fun i => obj (Fin.cons (α := fun _ => Λ) x' r i)).hom ≫
          eqToHom (congrArg tensorWord hs) = obj x' ◁ ((addUnit fun i => obj (r i)).hom ≫
            eqToHom (congrArg tensorWord hs₁)) :=
        addUnit_hom_comp (fun i => obj (Fin.cons (α := fun _ => Λ) x' r i)) _ _
      have h₂ : eqToHom (congrArg tensorWord ht) ≫
          (addUnit fun i => obj (Fin.cons (α := fun _ => Λ) x' r' i)).inv =
            obj x' ◁ (eqToHom (congrArg tensorWord ht₁) ≫ (addUnit fun i => obj (r' i)).inv) :=
        comp_addUnit_inv (fun i => obj (Fin.cons (α := fun _ => Λ) x' r' i)) _ _
      refine Eq.trans ?_ (whiskerLeft_square (z x') (a := (addUnit fun i => obj (r i)).hom ≫
        eqToHom (congrArg tensorWord hs₁)) (c := eqToHom (congrArg tensorWord ht₁) ≫
          (addUnit fun i => obj (r' i)).inv) (e := colourUpper fun i => z (r i))
            (by simpa using ih))
      rw [← Category.assoc, h₁]
      congr 2
      rw [← Category.assoc, h₂]
      rfl

/-- The braiding of two neighbours of a row follows the generator of the braid group that exchanges
them. -/
theorem follows_braidAt (θ : 𝟭 B ≅ 𝟭 B) (X Y : Fin n → B) (i : Fin (n - 1)) (A : List B) (U V : B)
    (D : List B) (hA : A.length = i) (hs : rowWord X = A ++ U :: V :: D)
    (h : ∀ k, X k = Y (BraidGroup.adjSwap n i k)) (ht : A ++ V :: U :: D = rowWord Y) :
    Follows θ (BraidGroup.σ i) 0 X Y ((rowIso X).hom ≫ eqToHom (congrArg tensorWord hs) ≫
      braidAt A U V D ≫ eqToHom (congrArg tensorWord ht) ≫ (rowIso Y).inv) := by
  obtain rfl : X = fun k => Y (BraidGroup.adjSwap n i k) := funext h
  have hσ := BraidGroup.toPerm_σ (n := n) i
  refine ⟨fun k => by rw [hσ], fun Z z => ?_⟩
  obtain _ | m := n
  · exact i.elim0
  · have := braidAt_colourUpper Y z m i (BraidGroup.adjSwap (m + 1) i) id A U V D hA
      ((rowWord_eq _).symm.trans hs) (fun _ => rfl) (ht.trans (rowWord_eq Y))
    have h₂ : (rep Z (m + 1) (BraidGroup.σ i)).hom = (gen Z m i).hom :=
      congrArg Iso.hom (BraidGroup.lift_σ (n := m + 1) (gen Z m) (gen_comm Z m) (gen_braid Z m) i)
    have h₃ (k) {p} (hp : p = BraidGroup.adjSwap (m + 1) i k)
        (e : Y (BraidGroup.adjSwap (m + 1) i k) = Y p) :
        (fullTurns θ ((0 : Fin (m + 1) → ℤ) k) _).hom ≫ eqToHom e ≫ z p =
          z (BraidGroup.adjSwap (m + 1) i k) := by
      subst hp
      simp
    rw [h₂, funext fun k => h₃ k (by rw [hσ]) _]
    refine Eq.trans ?_ this
    simp [rowIso]

omit [BraidedCategory B] in
/-- An endomorphism of the first letter of a longer word. -/
theorem first_comp {X Z R W T : B} (t : X ⟶ X) (f : X ⟶ Z) (c : R ⟶ T) (a : R ≅ W) :
    X ◁ a.hom ≫ t ▷ W ≫ X ◁ a.inv ≫ (f ⊗ₘ c) = (t ≫ f) ⊗ₘ c := by
  rw [whisker_exchange_assoc, ← whiskerLeft_comp_assoc, Iso.hom_inv_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, whiskerRight_comp_tensorHom]

omit [BraidedCategory B] in
/-- The twist of one letter, after the morphisms to copies of one object. -/
theorem twistAt_colourUpper (θ : 𝟭 B ≅ 𝟭 B) {Z : B} : ∀ (n : ℕ) (l : Fin n) (X : Fin n → B)
    (z : ∀ i, X i ⟶ Z) (A : List B) (U : B) (D : List B) (_ : A.length = l)
    (hs : List.ofFn X ++ [𝟙_ B] = A ++ U :: D),
    (addUnit X).hom ≫ eqToHom (congrArg tensorWord hs) ≫ twistAt θ A U D ≫
      eqToHom (congrArg tensorWord hs.symm) ≫ (addUnit X).inv ≫ colourUpper z =
        colourUpper fun i => (fullTurns θ (if i = l then 1 else 0) (X i)).hom ≫ z i
  | 0, l, _, _, _, _, _, _, _ => l.elim0
  | n + 1, l, X, z, A, U, D, hA, hs => by
    have hs' := hs
    rw [List.ofFn_succ] at hs'
    induction l using Fin.cases with
    | zero =>
      obtain rfl : A = [] := List.length_eq_zero_iff.1 hA
      obtain ⟨rfl, rfl⟩ : X 0 = U ∧ (List.ofFn fun i => X i.succ) ++ [𝟙_ B] = D := by
        simpa using hs'
      have h₁ : (addUnit X).hom ≫ eqToHom (congrArg tensorWord hs) =
          X 0 ◁ (addUnit fun i => X i.succ).hom :=
        (addUnit_hom_comp X rfl _).trans (congrArg (X 0 ◁ ·) (Category.comp_id _))
      have h₂ : eqToHom (congrArg tensorWord hs.symm) ≫ (addUnit X).inv =
          X 0 ◁ (addUnit fun i => X i.succ).inv :=
        (comp_addUnit_inv X rfl _).trans (congrArg (X 0 ◁ ·) (Category.id_comp _))
      rw [← Category.assoc, h₁]
      refine Eq.trans ?_ ((first_comp (θ.hom.app (X 0)) (z 0) (colourUpper fun i => z i.succ)
        (addUnit fun i => X i.succ)).trans (congrArg₂ (· ⊗ₘ ·) ?_ (congrArg colourUpper ?_)))
      · congr 2
        rw [← Category.assoc, h₂]
        rfl
      · simp
      · simp
    | succ j =>
      obtain _ | ⟨V, A⟩ := A
      · exact absurd hA (by simp)
      obtain ⟨rfl, hs₁⟩ : X 0 = V ∧ (List.ofFn fun i => X i.succ) ++ [𝟙_ B] = A ++ U :: D := by
        simpa using hs'
      have ih := twistAt_colourUpper θ n j (fun i => X i.succ) (fun i => z i.succ) A U D
        (by simpa using hA) hs₁
      have h₁ : (addUnit X).hom ≫ eqToHom (congrArg tensorWord hs) =
          X 0 ◁ ((addUnit fun i => X i.succ).hom ≫ eqToHom (congrArg tensorWord hs₁)) :=
        addUnit_hom_comp X _ _
      have h₂ : eqToHom (congrArg tensorWord hs.symm) ≫ (addUnit X).inv =
          X 0 ◁ (eqToHom (congrArg tensorWord hs₁.symm) ≫ (addUnit fun i => X i.succ).inv) :=
        comp_addUnit_inv X _ _
      rw [← Category.assoc, h₁]
      refine Eq.trans (b := X 0 ◁ ((addUnit fun i => X i.succ).hom ≫ eqToHom (congrArg tensorWord
        hs₁)) ≫ X 0 ◁ twistAt θ A U D ≫ X 0 ◁ (eqToHom (congrArg tensorWord hs₁.symm) ≫
          (addUnit fun i => X i.succ).inv) ≫ (z 0 ⊗ₘ colourUpper fun i => z i.succ)) ?_ ?_
      · congr 2
        rw [← Category.assoc, h₂]
        rfl
      · rw [whiskerLeft_comp_tensorHom, whiskerLeft_comp_tensorHom, whiskerLeft_comp_tensorHom]
        exact congrArg₂ (· ⊗ₘ ·) (by simp [(Fin.succ_ne_zero j).symm])
          (Eq.trans (by simpa using ih) (congrArg colourUpper (funext fun i => by simp)))

/-- The twist of a letter of a row is a full turn of its strand. -/
theorem follows_twistAt (θ : 𝟭 B ≅ 𝟭 B) (X : Fin n → B) (l : Fin n) (A : List B) (U : B)
    (D : List B) (hA : A.length = l) (hs : rowWord X = A ++ U :: D) :
    Follows θ 1 (fun i => if i = l then 1 else 0) X X ((rowIso X).hom ≫
      eqToHom (congrArg tensorWord hs) ≫ twistAt θ A U D ≫
        eqToHom (congrArg tensorWord hs.symm) ≫ (rowIso X).inv) := by
  refine ⟨fun i => by rw [map_one]; rfl, fun Z z => ?_⟩
  have := twistAt_colourUpper θ n l X z A U D hA ((rowWord_eq X).symm.trans hs)
  have h₃ (k) {p} (hp : p = k) (e : X k = X p) : eqToHom e ≫ z p = z k := by
    subst hp
    simp
  rw [funext fun k => congrArg (_ ≫ ·) (h₃ k (by rw [map_one]; rfl) _), map_one]
  refine Eq.trans ?_ (this.trans (Category.comp_id _).symm)
  simp [rowIso]

omit [BraidedCategory B] in
/-- The product of split monomorphisms is split. -/
theorem exists_colourUpper_comp_eq_id {Z : B} : ∀ {m : ℕ} {Y : Fin m → B} (z : ∀ i, Y i ⟶ Z)
    (_ : ∀ i, ∃ p, z i ≫ p = 𝟙 (Y i)), ∃ p, colourUpper z ≫ p = 𝟙 (orderedTensor Y)
  | 0, _, _, _ => ⟨𝟙 _, Category.comp_id _⟩
  | m + 1, Y, z, hz => by
    obtain ⟨p, hp⟩ := hz 0
    obtain ⟨q, hq⟩ := exists_colourUpper_comp_eq_id (fun i => z i.succ) fun i => hz i.succ
    refine ⟨p ⊗ₘ q, ?_⟩
    change (z 0 ⊗ₘ colourUpper fun i => z i.succ) ≫ (p ⊗ₘ q) = 𝟙 (Y 0 ⊗ orderedTensor _)
    rw [tensorHom_comp_tensorHom, hp, hq, id_tensorHom_id]

omit [BraidedCategory B] in
/-- States of a row are equal if they are so after all morphisms to copies of one object. -/
theorem eq_of_colourUpper [Preadditive B] [Limits.HasFiniteBiproducts B]
    {s : Fin n → Λ} {u u' : 𝟙_ B ⟶ orderedTensor fun i => obj (s i)}
    (h : ∀ (Z : B) (z : ∀ X, obj X ⟶ Z), u ≫ colourUpper (fun i => z (s i)) =
      u' ≫ colourUpper (fun i => z (s i))) : u = u' := by
  classical
  let z (X : Λ) : obj X ⟶ ⨁ fun i => obj (s i) :=
    if hX : ∃ i, s i = X then eqToHom (by rw [hX.choose_spec]) ≫
      Limits.biproduct.ι (fun i => obj (s i)) hX.choose else 0
  obtain ⟨p, hp⟩ := exists_colourUpper_comp_eq_id (fun i => z (s i)) fun i => by
    have hi : ∃ j, s j = s i := ⟨i, rfl⟩
    exact ⟨Limits.biproduct.π (fun i => obj (s i)) hi.choose ≫ eqToHom (by rw [hi.choose_spec]),
      by simp [z]⟩
  rw [← Category.comp_id u, ← Category.comp_id u', ← hp, reassoc_of% h]

end RefinedNotions.InvariantStates
