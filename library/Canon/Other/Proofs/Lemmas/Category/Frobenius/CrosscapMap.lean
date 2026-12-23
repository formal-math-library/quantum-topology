import Canon.Other.Proofs.Lemmas.Category.Frobenius.CrosscapSeparation
import Canon.Other.Proofs.Lemmas.Category.Frobenius.NormalForm.Map

/-!
# Functors and normal states

A monoidal functor that carries an object with its Frobenius structure, involution and crosscap
to another, up to an isomorphism, carries the scalars of types of components to those scalars. So
if closed surfaces are separated at the image, the functor is injective on composites of
operations out of the unit. The braidings need not correspond.

## Main definitions

* `FrobeniusWord.CrosscapComparison`: the compatibility of an isomorphism `F.obj A ≅ B`.
* `FrobeniusWord.powMap`: the induced map of powers.

## Main results

* `FrobeniusWord.CrosscapComparison.map_scalarState`, `FrobeniusWord.IsCrosscapHom.map_injective`.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj
open CategoryTheory.Functor.OplaxMonoidal (δ)

namespace Canon.FrobeniusWord

universe v v' u u'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u'} [Category.{v'} D]
  [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] {A : C} {B : D}

/-- The image of a power, read as a power of `B`. -/
def powMap (i : F.obj A ≅ B) : ∀ n, F.obj (tensorPow A n) ⟶ tensorPow B n
  | 0 => Functor.OplaxMonoidal.η F
  | n + 1 => δ F A (tensorPow A n) ≫ (i.hom ⊗ₘ powMap i n)

/-- The isomorphism carries units, products, coproducts, counits, involutions and crosscaps to
one another. -/
structure CrosscapComparison [MonObj A] [ComonObj A] [MonObj B] [ComonObj B] (i : F.obj A ≅ B)
    (φ : A ⟶ A) (θ : 𝟙_ C ⟶ A) (φ' : B ⟶ B) (θ' : 𝟙_ D ⟶ B) : Prop where
  one : Functor.LaxMonoidal.ε F ≫ F.map η[A] ≫ i.hom = η[B]
  mul : F.map μ[A] ≫ i.hom = δ F A A ≫ (i.hom ⊗ₘ i.hom) ≫ μ[B]
  comul : F.map Δ[A] ≫ δ F A A ≫ (i.hom ⊗ₘ i.hom) = i.hom ≫ Δ[B]
  counit : F.map ε[A] ≫ Functor.OplaxMonoidal.η F = i.hom ≫ ε[B]
  involution : F.map φ ≫ i.hom = i.hom ≫ φ'
  crosscap : Functor.LaxMonoidal.ε F ≫ F.map θ ≫ i.hom = θ'

variable {F} {i : F.obj A ≅ B}

theorem isIso_powMap : ∀ n, IsIso (powMap F i n)
  | 0 => inferInstanceAs (IsIso (Functor.OplaxMonoidal.η F))
  | n + 1 =>
    have := isIso_powMap n
    inferInstanceAs (IsIso (δ F A (tensorPow A n) ≫ (i.hom ⊗ₘ powMap F i n)))

theorem powMap_lift {a b : ℕ} {f : tensorPow A a ⟶ tensorPow A b}
    {g : tensorPow B a ⟶ tensorPow B b} (h : F.map f ≫ powMap F i b = powMap F i a ≫ g) :
    F.map (lift A f) ≫ powMap F i (b + 1) = powMap F i (a + 1) ≫ lift B g := by
  have key {Q R : C} {Q' R' : D} (f : Q ⟶ R) (g : Q' ⟶ R') (p : F.obj Q ⟶ Q')
      (r : F.obj R ⟶ R') (h : F.map f ≫ r = p ≫ g) :
      F.map (A ◁ f) ≫ δ F A R ≫ (i.hom ⊗ₘ r) = (δ F A Q ≫ (i.hom ⊗ₘ p)) ≫ B ◁ g := by
    rw [← Functor.OplaxMonoidal.δ_natural_right_assoc]
    simp only [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id, h,
      Category.assoc]
  exact key f g _ _ h

theorem powMap_mapHead {t : A ⟶ A} {t' : B ⟶ B} (h : F.map t ≫ i.hom = i.hom ≫ t') (n : ℕ) :
    F.map (mapHead A t n) ≫ powMap F i (n + 1) = powMap F i (n + 1) ≫ mapHead B t' n := by
  have key {P : C} {P' : D} (p : F.obj P ⟶ P') :
      F.map (t ▷ P) ≫ δ F A P ≫ (i.hom ⊗ₘ p) = (δ F A P ≫ (i.hom ⊗ₘ p)) ≫ t' ▷ P' := by
    rw [← Functor.OplaxMonoidal.δ_natural_left_assoc]
    simp only [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id, h,
      Category.assoc]
  exact key _

theorem powMap_consState {x : 𝟙_ C ⟶ A} {x' : 𝟙_ D ⟶ B}
    (h : Functor.LaxMonoidal.ε F ≫ F.map x ≫ i.hom = x') (n : ℕ) :
    F.map (consState A x n) ≫ powMap F i (n + 1) = powMap F i n ≫ consState B x' n := by
  have key {P : C} {P' : D} (p : F.obj P ⟶ P') :
      F.map ((λ_ P).inv ≫ x ▷ P) ≫ δ F A P ≫ (i.hom ⊗ₘ p) =
        p ≫ (λ_ P').inv ≫ x' ▷ P' := by
    rw [Functor.map_comp, Category.assoc, ← Functor.OplaxMonoidal.δ_natural_left_assoc,
      leftUnitor_inv_naturality_assoc, whisker_exchange, ← h,
      Functor.OplaxMonoidal.left_unitality, tensorHom_def]
    simp
  exact key _

theorem powMap_pointwise : ∀ {n : ℕ} {u : Fin n → (A ⟶ A)} {u' : Fin n → (B ⟶ B)},
    (∀ j, F.map (u j) ≫ i.hom = i.hom ≫ u' j) →
      F.map (pointwise A u) ≫ powMap F i n = powMap F i n ≫ pointwise B u' := by
  intro n
  induction n with
  | zero => intro u u' _; simp [pointwise, powMap]
  | succ n ih =>
    intro u u' hu
    rw [pointwise_succ, pointwise_succ, Functor.map_comp, Category.assoc,
      powMap_lift (ih (u := u ∘ Fin.succ) (u' := u' ∘ Fin.succ) fun j ↦ hu j.succ),
      ← Category.assoc, powMap_mapHead (hu 0), Category.assoc]

variable [MonObj A] [ComonObj A] [MonObj B] [ComonObj B] {φ : A ⟶ A} {θ : 𝟙_ C ⟶ A}
  {φ' : B ⟶ B} {θ' : 𝟙_ D ⟶ B}

namespace CrosscapComparison

variable (h : CrosscapComparison F i φ θ φ' θ')
include h

theorem map_counitHead (n : ℕ) :
    F.map (counitHead A n) ≫ powMap F i n = powMap F i (n + 1) ≫ counitHead B n := by
  have key {P : C} {P' : D} (p : F.obj P ⟶ P') :
      F.map (ε[A] ▷ P ≫ (λ_ P).hom) ≫ p =
        (δ F A P ≫ (i.hom ⊗ₘ p)) ≫ ε[B] ▷ P' ≫ (λ_ P').hom := by
    rw [tensorHom_def, Category.assoc, Category.assoc, whisker_exchange_assoc,
      leftUnitor_naturality, ← comp_whiskerRight_assoc, ← h.counit, comp_whiskerRight_assoc,
      Functor.OplaxMonoidal.δ_natural_left_assoc,
      Functor.OplaxMonoidal.left_unitality_hom_assoc, Functor.map_comp, Category.assoc]
  exact key _

theorem map_comulHead (n : ℕ) : F.map (comulHead A n) ≫ powMap F i (n + 1 + 1) =
    powMap F i (n + 1) ≫ comulHead B n := by
  have key {P : C} {P' : D} (p : F.obj P ⟶ P') :
      F.map (Δ[A] ▷ P ≫ (α_ A A P).hom) ≫ δ F A (A ⊗ P) ≫
          (i.hom ⊗ₘ (δ F A P ≫ (i.hom ⊗ₘ p))) =
        (δ F A P ≫ (i.hom ⊗ₘ p)) ≫ Δ[B] ▷ P' ≫ (α_ B B P').hom := by
    have e : i.hom ⊗ₘ (δ F A P ≫ (i.hom ⊗ₘ p)) =
        F.obj A ◁ δ F A P ≫ (i.hom ⊗ₘ (i.hom ⊗ₘ p)) := by
      simp only [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
    rw [e, Functor.map_comp, Category.assoc, ← Functor.OplaxMonoidal.associativity_assoc,
      ← Functor.OplaxMonoidal.δ_natural_left_assoc, ← associator_naturality,
      ← comp_whiskerRight_assoc]
    simp only [Category.assoc, ← tensorHom_id]
    congr 1
    simp only [tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id, h.comul,
      Category.assoc]
  exact key _

theorem map_discard : ∀ n, F.map (discard A n) ≫ powMap F i 0 = powMap F i n ≫ discard B n
  | 0 => by simp [discard, powMap]
  | n + 1 => by
    rw [discard, discard, Functor.map_comp, Category.assoc, map_discard n, ← Category.assoc,
      h.map_counitHead, Category.assoc]

theorem map_mulBy {x : 𝟙_ C ⟶ A} {x' : 𝟙_ D ⟶ B}
    (hx : Functor.LaxMonoidal.ε F ≫ F.map x ≫ i.hom = x') :
    F.map (mulBy x) ≫ i.hom = i.hom ≫ mulBy x' := by
  rw [mulBy, mulBy, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, h.mul,
    ← Functor.OplaxMonoidal.δ_natural_left_assoc, leftUnitor_inv_naturality_assoc,
    whisker_exchange_assoc, ← hx, Functor.OplaxMonoidal.left_unitality, tensorHom_def]
  simp

theorem map_state : ∀ a : CrosscapLabel, Functor.LaxMonoidal.ε F ≫
    F.map (CrosscapLabel.state θ a) ≫ i.hom = CrosscapLabel.state θ' a := by
  have hH : F.map (handle A) ≫ i.hom = i.hom ≫ handle B := by
    rw [handle, handle, Functor.map_comp, Category.assoc, h.mul, reassoc_of% h.comul]
  rintro (g | j)
  · induction g with
    | zero => exact h.one
    | succ g ih =>
      show _ ≫ F.map (genusState A g ≫ handle A) ≫ _ = genusState B g ≫ handle B
      rw [Functor.map_comp, Category.assoc, hH]
      exact (congrArg (· ≫ handle B) ih) ▸ by simp [CrosscapLabel.state]
  · induction j with
    | zero => exact h.crosscap
    | succ j ih =>
      show _ ≫ F.map (CrosscapLabel.crosscaps θ j ≫ mulBy θ) ≫ _ =
        CrosscapLabel.crosscaps θ' j ≫ mulBy θ'
      rw [Functor.map_comp, Category.assoc, h.map_mulBy h.crosscap]
      exact (congrArg (· ≫ mulBy θ') ih) ▸ by simp [CrosscapLabel.state]

theorem map_stateProd : ∀ {n : ℕ} (m : Fin n → CrosscapLabel),
    F.map (stateProd A (CrosscapLabel.state θ ∘ m)) ≫ powMap F i n =
      powMap F i 0 ≫ stateProd B (CrosscapLabel.state θ' ∘ m) := by
  intro n
  induction n with
  | zero => intro m; simp [stateProd, powMap]
  | succ n ih =>
    intro m
    rw [stateProd_succ, stateProd_succ, Functor.map_comp, Category.assoc, Function.comp_apply,
      powMap_consState (h.map_state (m 0)), ← Category.assoc, Function.comp_assoc, ih,
      Category.assoc]
    rfl

/-- The functor carries the scalar of types of components to that scalar. -/
theorem map_scalarState {r : ℕ} (m : Fin r → CrosscapLabel) :
    F.map (scalarState θ m) ≫ powMap F i 0 = powMap F i 0 ≫ scalarState θ' m := by
  rw [scalarState, scalarState, Functor.map_comp, Category.assoc, h.map_discard,
    reassoc_of% (h.map_stateProd m)]

end CrosscapComparison

variable [SymmetricCategory C] [IsFrobeniusObj A] [IsCommMonObj A] [IsMonHom φ] [IsComonHom φ]

/-- Where closed surfaces are separated at the image, the functor is injective on composites of
the operations out of the unit. No law at the image is needed beyond those of a monoid and a
comonoid. -/
theorem IsCrosscapHom.map_injective (h : CrosscapComparison F i φ θ φ' θ')
    (hA : IsCrosscap φ θ) (hsep : IsSeparating θ') {n : ℕ}
    {x y : tensorPow A 0 ⟶ tensorPow A n} (hx : IsCrosscapHom φ θ x) (hy : IsCrosscapHom φ θ y)
    (heq : F.map x = F.map y) : x = y := by
  obtain ⟨r, f, m, e, rfl⟩ := hx.exists_normalState hA
  obtain ⟨r', f', m', e', rfl⟩ := hy.exists_normalState hA
  have := isIso_powMap (F := F) (i := i) 0
  obtain ⟨σ, d, hf, hm, he⟩ := exists_data_of_map_normalState_eq hA F (fun {s s'} m m' hs ↦ by
    exact hsep m m' ((cancel_epi (powMap F i 0)).1 ((h.map_scalarState m).symm.trans
      ((congrArg (· ≫ powMap F i 0) hs).trans (h.map_scalarState m'))))) heq
  exact normalState_eq_of_data hA σ d hf hm he

end Canon.FrobeniusWord
