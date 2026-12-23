import Canon.Other.Proofs.Lemmas.Category.Frobenius.CrosscapNormal
import Canon.Other.Proofs.Lemmas.Category.Frobenius.NormalForm.Product

/-!
# An involution with a crosscap determines its operations

Let every morphism between powers of a commutative Frobenius object with an involution and a
crosscap be a composite, with graded component states whose closed surfaces count components and
degree. Then any second unit, product, coproduct and counit with the unit laws, with an involution
keeping the unit and a crosscap whose square is a handle with one leg reflected, are the first
ones.

## Main definitions

* `FrobeniusWord.IsScalarDegree`: closed surfaces count components and degree.
* `FrobeniusWord.bend`: the first incoming factor bent to the outgoing ones.

## Main results

* `FrobeniusWord.IsScalarDegree.eq_of_laws`: uniqueness.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj

namespace Canon.FrobeniusWord

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C} [MonObj A] [ComonObj A]

/-- The first incoming factor bent to the outgoing ones by the copairing. -/
def bend {a b : ℕ} (y : tensorPow A (a + 1) ⟶ tensorPow A b) :
    tensorPow A a ⟶ tensorPow A (b + 1) :=
  consState A η[A] a ≫ comulHead A a ≫ lift A y

/-- Bending passes morphisms of the further factors. -/
@[reassoc]
theorem comp_bend {a a' b : ℕ} (f : tensorPow A a' ⟶ tensorPow A a)
    (y : tensorPow A (a + 1) ⟶ tensorPow A b) : f ≫ bend y = bend (lift A f ≫ y) := by
  rw [bend, bend, ← consState_lift_assoc, lift_comulHead_assoc, ← lift_comp]

/-- Bending passes what follows, beside the bent factor. -/
theorem bend_lift {a b c : ℕ} (y : tensorPow A (a + 1) ⟶ tensorPow A b)
    (g : tensorPow A b ⟶ tensorPow A c) : bend y ≫ lift A g = bend (y ≫ g) := by
  simp only [bend, lift_comp, Category.assoc]

/-- A bent morphism, its bent factor capped, is the morphism on the unit. -/
@[reassoc]
theorem bend_counitHead {a b : ℕ} (y : tensorPow A (a + 1) ⟶ tensorPow A b) :
    bend y ≫ counitHead A b = consState A η[A] a ≫ y := by
  simp only [bend, Category.assoc, lift_counitHead, comulHead_counitHead_assoc]

omit [ComonObj A] in
/-- A unit second, multiplied, is nothing. -/
theorem lift_consState_one_mulHead (n : ℕ) :
    lift A (consState A η[A] n) ≫ mulHead A n = 𝟙 _ := by
  have h (P : C) : A ◁ ((λ_ P).inv ≫ η[A] ▷ P) ≫ (α_ A A P).inv ≫ μ[A] ▷ P = 𝟙 _ := by
    calc _ = 𝟙 _ ⊗≫ ((ρ_ A).inv ≫ A ◁ η[A] ≫ μ[A]) ▷ P ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [MonObj.mul_one, Iso.inv_hom_id]; monoidal
  exact h _

/-- A morphism is determined by its bend. -/
theorem bend_injective [IsFrobeniusObj A] {a b : ℕ} :
    Function.Injective (bend (A := A) (a := a) (b := b)) := by
  intro y y' h
  have key (y : tensorPow A (a + 1) ⟶ tensorPow A b) :
      lift A (bend y) ≫ mulHead A b ≫ counitHead A b = y := by
    simp only [bend, lift_comp, Category.assoc]
    rw [lift_lift_mulHead_assoc, lift_counitHead, lift_comulHead_mulHead_assoc,
      reassoc_of% (lift_consState_one_mulHead (A := A) a), comulHead_counitHead_assoc]
  rw [← key y, h, key]

omit [MonObj A] [ComonObj A] in
/-- Endomorphisms of the object are determined on the power `1`. -/
theorem mapHead_zero_injective : Function.Injective (fun t : A ⟶ A ↦ mapHead A t 0) := by
  intro s t h
  have : (ρ_ A).inv ≫ s ▷ 𝟙_ C ≫ (ρ_ A).hom = (ρ_ A).inv ≫ t ▷ 𝟙_ C ≫ (ρ_ A).hom :=
    congrArg (fun z : A ⊗ 𝟙_ C ⟶ A ⊗ 𝟙_ C ↦ (ρ_ A).inv ≫ z ≫ (ρ_ A).hom) h
  simpa using this

omit [MonObj A] [ComonObj A] in
/-- Morphisms are determined beside the unit object. -/
theorem whiskerRight_unit_injective {X Y : C} :
    Function.Injective (fun f : X ⟶ Y ↦ f ▷ 𝟙_ C) := by
  intro f g h
  simpa using h

omit [MonObj A] [ComonObj A] in
/-- States of the object are determined in the power `1`. -/
theorem consState_zero_injective :
    Function.Injective (fun x : 𝟙_ C ⟶ A ↦ consState A x 0) := by
  intro x y h
  have : ((λ_ (𝟙_ C)).inv ≫ x ▷ 𝟙_ C) ≫ (ρ_ A).hom = ((λ_ (𝟙_ C)).inv ≫ y ▷ 𝟙_ C) ≫ (ρ_ A).hom :=
    congrArg (fun z : 𝟙_ C ⟶ A ⊗ 𝟙_ C ↦ z ≫ (ρ_ A).hom) h
  simpa [unitors_inv_equal] using this

/-- Closed surfaces have a number of components and a degree, which add up, with one component
for each capped component state. -/
structure IsScalarDegree (M : ℕ → (𝟙_ C ⟶ A) → Prop)
    (P : (tensorPow A 0 ⟶ tensorPow A 0) → ℕ → ℕ → Prop) : Prop where
  id : P (𝟙 _) 0 0
  comp : ∀ {x y : tensorPow A 0 ⟶ tensorPow A 0} {r r' k k' : ℕ},
    P x r k → P y r' k' → P (x ≫ y) (r + r') (k + k')
  single : ∀ {a : ℕ} {t : 𝟙_ C ⟶ A}, M a t → P (consState A t 0 ≫ counitHead A 0) 1 a
  unique : ∀ {x : tensorPow A 0 ⟶ tensorPow A 0} {r r' k k' : ℕ},
    P x r k → P x r' k' → r = r' ∧ k = k'
  eq_one : ∀ {t : 𝟙_ C ⟶ A}, M 0 t → t = η[A]

variable [SymmetricCategory C] [IsFrobeniusObj A] [IsCommMonObj A] {φ : A ⟶ A}
  {θ : 𝟙_ C ⟶ A} [IsMonHom φ] [IsComonHom φ] {M : ℕ → (𝟙_ C ⟶ A) → Prop}
  {P : (tensorPow A 0 ⟶ tensorPow A 0) → ℕ → ℕ → Prop}

omit [IsMonHom φ] [IsComonHom φ] in
/-- The unit copied to two factors, the second one reflected or not, is a bent endomorphism. -/
theorem stateProd_two (e : Fin 2 → Bool) (he : e 0 = false) :
    stateProd A (fun _ : Fin 1 ↦ η[A]) ≫ comulMap A (fun _ : Fin 2 ↦ 0) ≫
        pointwise A (twist φ ∘ e) = bend (mapHead A (twist φ (e 1)) 0) := by
  rw [bend, stateProd_succ, comulMap_succ, split_zero,
    show (fun _ : Fin 2 ↦ (0 : Fin 1)) ∘ Fin.succ = _root_.id
      from funext fun _ ↦ Subsingleton.elim _ _, comulMap_id, lift_id, Category.comp_id,
    pointwise_succ, pointwise_succ, Function.comp_apply, he,
    show twist φ false = 𝟙 A from rfl, mapHead_id, Category.id_comp]
  simp only [pointwise, lift_id, Category.comp_id, stateProd, Category.id_comp, Function.comp_apply]
  rfl

omit [SymmetricCategory C] [MonObj A] [IsFrobeniusObj A] [IsCommMonObj A] [IsMonHom φ]
  [IsComonHom φ] in
/-- The coproduct and the counit on its second leg cancel. -/
theorem comulHead_lift_counitHead (n : ℕ) :
    comulHead A n ≫ lift A (counitHead A n) = 𝟙 _ := by
  have h (Q : C) : (Δ[A] ▷ Q ≫ (α_ A A Q).hom) ≫ A ◁ (ε[A] ▷ Q ≫ (λ_ Q).hom) = 𝟙 _ := by
    calc _ = (Δ[A] ≫ A ◁ ε[A] ≫ (ρ_ A).hom) ▷ Q := by monoidal
      _ = _ := by simp
  exact h _

omit [IsMonHom φ] [IsComonHom φ] in
/-- Missing the first factor caps it. -/
theorem comulMap_succAbove_zero (n : ℕ) :
    comulMap A (0 : Fin (n + 1)).succAbove = counitHead A n := by
  rw [show (0 : Fin (n + 1)).succAbove = Fin.succ ∘ (_root_.id : Fin n → Fin n) from
    funext fun c ↦ Fin.succAbove_zero_apply c, comulMap_succ_comp, comulMap_id, Category.comp_id]

omit [IsMonHom φ] [IsComonHom φ] in
/-- Missing a later factor is in front of the first. -/
theorem comulMap_succAbove_succ {n : ℕ} (i : Fin (n + 1)) :
    comulMap A i.succ.succAbove = lift A (comulMap A i.succAbove) :=
  comulMap_cons _ _ (Fin.succ_succAbove_zero i) fun _ ↦ Fin.succ_succAbove_succ i _

namespace IsScalarDegree

variable (hP : IsScalarDegree M P)
include hP

omit [SymmetricCategory C] [IsFrobeniusObj A] [IsCommMonObj A] [IsMonHom φ] [IsComonHom φ] in
/-- Capped component states count their number and their degrees. -/
theorem stateProd_discard : ∀ {r : ℕ} (s : Fin r → (𝟙_ C ⟶ A)) (d : Fin r → ℕ),
    (∀ c, M (d c) (s c)) → P (stateProd A s ≫ discard A r) r (∑ c, d c) := by
  intro r
  induction r with
  | zero =>
    intro s d _
    show P (𝟙 _ ≫ 𝟙 _) 0 _
    rw [Category.comp_id]
    simpa using hP.id
  | succ r ih =>
    intro s d hs
    have h := hP.comp (ih (s ∘ Fin.succ) (d ∘ Fin.succ) fun c ↦ hs c.succ) (hP.single (hs 0))
    rw [Fin.sum_univ_succ, add_comm (d 0)]
    have e : stateProd A s ≫ discard A (r + 1) =
        (stateProd A (s ∘ Fin.succ) ≫ discard A r) ≫ consState A (s 0) 0 ≫ counitHead A 0 := by
      rw [stateProd_succ, discard, Category.assoc, Category.assoc]
      refine congrArg _ ?_
      rw [← lift_counitHead (discard A r), consState_lift_assoc]
    rw [e]
    exact h

omit [IsFrobeniusObj A] [IsCommMonObj A] [IsMonHom φ] in
/-- A state made of components, capped, counts them. -/
theorem of_discard {n r : ℕ} (f : Fin n → Fin r) (s : Fin r → (𝟙_ C ⟶ A)) (d : Fin r → ℕ)
    (e : Fin n → Bool) (hs : ∀ c, M (d c) (s c)) :
    P ((stateProd A s ≫ comulMap A f ≫ pointwise A (twist φ ∘ e)) ≫ discard A n) r
      (∑ c, d c) := by
  rw [Category.assoc, Category.assoc,
    pointwise_discard (twist φ ∘ e) fun c ↦ twist_counit (φ := φ) (e c), comulMap_discard]
  exact hP.stateProd_discard s d hs

variable (hM : IsStateGrading φ θ M)
  (hA : ∀ {a b : ℕ} (x : tensorPow A a ⟶ tensorPow A b), IsCrosscapHom φ θ x)
include hM hA

omit hP in
/-- A state of one factor: closed components beside one component. -/
theorem exists_eq_comp_consState (x : tensorPow A 0 ⟶ tensorPow A 1) :
    ∃ (r : ℕ) (s : Fin r → (𝟙_ C ⟶ A)) (d : Fin r → ℕ) (t : 𝟙_ C ⟶ A) (a : ℕ),
      (∀ c, M (d c) (s c)) ∧ M a t ∧
        x = (stateProd A s ≫ discard A r) ≫ consState A t 0 := by
  obtain ⟨r, f, s, d, e, -, hs, rfl⟩ := (hA x).isGradedNormal_zero hM
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by have := (f 0).pos; omega⟩
  refine ⟨r, (s ∘ Equiv.swap 0 (f 0)) ∘ Fin.succ, (d ∘ Equiv.swap 0 (f 0)) ∘ Fin.succ, s (f 0),
    d (f 0), fun c ↦ hs _, hs _, ?_⟩
  rw [stateProd_flip hM.involutive f s (fun c ↦ hM.fixed (hs c)) e fun _ ↦ e 0,
    stateProd_relabel f s _ (Equiv.swap 0 (f 0))]
  have he : (twist φ ∘ fun i ↦ xor (e 0) (e i)) = fun _ : Fin 1 ↦ 𝟙 A :=
    funext fun i ↦ by obtain rfl := Subsingleton.elim i 0; simp [twist]
  have hf : comulMap A ((Equiv.swap 0 (f 0)).symm ∘ f) = lift A (discard A r) :=
    comulMap_cons _ Fin.elim0 (by simp) fun c ↦ c.elim0
  rw [he, pointwise_one, Category.comp_id, hf, stateProd_succ, Category.assoc,
    consState_lift, ← Category.assoc]
  simp

/-- Continuing a state of one factor does not lower its degree. -/
theorem le_of_comp {t : 𝟙_ C ⟶ A} {a r k : ℕ} (ht : M a t)
    (y : tensorPow A 1 ⟶ tensorPow A 0) (h : P (consState A t 0 ≫ y) r k) : a ≤ k := by
  have hx : IsGradedNormal φ M a (consState A t 0) := by
    have hid : IsGradedNormal φ M 0 (𝟙 (tensorPow A 0)) :=
      (hA (𝟙 _)).isGradedNormal_zero hM
    have := hid.consState ht
    rwa [Category.id_comp, Nat.add_zero] at this
  obtain ⟨r', f, s, d, e, hD, hs, hx'⟩ := (hA y).isGradedNormal hM hx
  have h' := hP.of_discard (φ := φ) f s d e hs
  rw [← hx'] at h'
  obtain ⟨-, rfl⟩ := hP.unique h (by simpa [discard] using h')
  exact hD

/-- A state that some endomorphism sends to a single sphere when capped is the unit. -/
theorem eq_consState_one {x : tensorPow A 0 ⟶ tensorPow A 1}
    (y : tensorPow A 1 ⟶ tensorPow A 1) (h : P (x ≫ y ≫ counitHead A 0) 1 0) :
    x = consState A η[A] 0 := by
  obtain ⟨r, s, d, t, a, hs, ht, rfl⟩ := exists_eq_comp_consState hM hA x
  obtain ⟨r', f, s', d', e, -, hs', hy⟩ :=
    (hA (consState A t 0 ≫ y)).isGradedNormal_zero hM
  have h' := hP.of_discard (φ := φ) f s' d' e hs'
  rw [← hy, show discard A 1 = counitHead A 0 from Category.comp_id _, Category.assoc] at h'
  obtain ⟨e₁, e₂⟩ := hP.unique h (by
    rw [Category.assoc]
    exact hP.comp (hP.stateProd_discard s d hs) h')
  have : 0 < r' := (f 0).pos
  obtain rfl : r = 0 := by omega
  obtain rfl : a = 0 := by
    have := hP.le_of_comp hM hA ht (y ≫ counitHead A 0) h'
    omega
  rw [hP.eq_one ht, show stateProd A s ≫ discard A 0 = 𝟙 _ from Category.comp_id _,
    Category.id_comp]

/-- A state whose factors, capped, form a single sphere is the unit copied to the factors, some
of them reflected, the first not. -/
theorem exists_eq_of_sphere {n : ℕ} {ξ : tensorPow A 0 ⟶ tensorPow A (n + 1)}
    (h : P (ξ ≫ discard A (n + 1)) 1 0) :
    ∃ e : Fin (n + 1) → Bool, e 0 = false ∧
      ξ = stateProd A (fun _ : Fin 1 ↦ η[A]) ≫ comulMap A (fun _ ↦ 0) ≫
        pointwise A (twist φ ∘ e) := by
  obtain ⟨r, f, s, d, e, -, hs, rfl⟩ := (hA ξ).isGradedNormal_zero hM
  obtain ⟨rfl, hd⟩ := hP.unique (hP.of_discard f s d e hs) h
  obtain rfl : s = fun _ ↦ η[A] := funext fun c ↦ hP.eq_one (by
    have := hs c
    rwa [show d c = 0 from Nat.eq_zero_of_le_zero
      (hd ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c))] at this)
  obtain rfl : f = fun _ ↦ 0 := funext fun _ ↦ Subsingleton.elim _ _
  exact ⟨fun c ↦ xor (e 0) (e c), Bool.xor_self _,
    stateProd_flip hM.involutive _ _ (fun _ ↦ IsMonHom.one_hom φ) e fun _ ↦ e 0⟩

/-- A state of three factors which, with two of them capped, is the bent identity is the unit
copied to the three. -/
theorem eq_of_forget {ξ : tensorPow A 0 ⟶ tensorPow A 3} {i j : Fin 3} (hij : i ≠ j)
    (hi : ξ ≫ comulMap A i.succAbove = bend (𝟙 (tensorPow A 1)))
    (hj : ξ ≫ comulMap A j.succAbove = bend (𝟙 (tensorPow A 1))) :
    ξ = stateProd A (fun _ : Fin 1 ↦ η[A]) ≫ comulMap A (fun _ ↦ 0) := by
  have h1 : P (ξ ≫ discard A 3) 1 0 := by
    rw [← comulMap_discard (A := A) i.succAbove, ← Category.assoc, hi, discard,
      bend_counitHead_assoc, Category.id_comp, discard, discard, Category.comp_id]
    exact hP.single hM.one
  obtain ⟨e, he, rfl⟩ := hP.exists_eq_of_sphere hM hA h1
  have hforget : ∀ g : Fin 3, (stateProd A (fun _ : Fin 1 ↦ η[A]) ≫
      comulMap A (fun _ : Fin 3 ↦ 0) ≫ pointwise A (twist φ ∘ e)) ≫ comulMap A g.succAbove =
        stateProd A (fun _ : Fin 1 ↦ η[A]) ≫ comulMap A (fun _ : Fin 2 ↦ 0) ≫
          pointwise A (twist φ ∘ (e ∘ g.succAbove)) := fun g ↦ by
    rw [Category.assoc, Category.assoc, pointwise_comulMap g.succAbove (twist φ ∘ e)
      (fun c ↦ twist_counit (e c)) (fun c ↦ twist_comul (e c)), comulMap_comp_assoc]
    rfl
  -- reflections on two factors of the bent identity agree
  have two : ∀ e' : Fin 2 → Bool,
      stateProd A (fun _ : Fin 1 ↦ η[A]) ≫ comulMap A (fun _ : Fin 2 ↦ 0) ≫
          pointwise A (twist φ ∘ e') = bend (𝟙 (tensorPow A 1)) →
        twist φ (xor (e' 0) (e' 1)) = 𝟙 A := fun e' h ↦ by
    rw [stateProd_flip hM.involutive _ _ (fun _ ↦ IsMonHom.one_hom φ) e' fun _ ↦ e' 0,
      stateProd_two _ (Bool.xor_self _)] at h
    exact mapHead_zero_injective ((bend_injective h).trans (mapHead_id (A := A) 0).symm)
  rw [hforget] at hi hj
  have key : ∀ c, twist φ (e c) = 𝟙 A := by
    by_cases hφ : φ = 𝟙 A
    · intro c
      cases e c
      · rfl
      · exact hφ
    have hfalse : ∀ b, twist φ b = 𝟙 A → b = false
      | true, hb => absurd hb hφ
      | false, _ => rfl
    have ei := hfalse _ (two _ hi)
    have ej := hfalse _ (two _ hj)
    intro c
    fin_cases i <;> fin_cases j <;> fin_cases c <;> simp_all [Fin.succAbove, twist]
  rw [show twist φ ∘ e = fun _ ↦ 𝟙 A from funext key, pointwise_one, Category.comp_id]

/-- A second unit, product, coproduct and counit with the unit laws, an involution keeping the
unit and a crosscap whose square is a handle with a leg reflected are the first ones, if the
square of the crosscap is told apart from a handle. -/
theorem eq_of_laws (hθ : ∀ {t : 𝟙_ C ⟶ A}, M 1 t → t = θ)
    (hne : θ ≫ mulBy θ ≫ ε[A] ≠ η[A] ≫ handle A ≫ ε[A])
    {η' : 𝟙_ C ⟶ A} {μ' : A ⊗ A ⟶ A} {Δ' : A ⟶ A ⊗ A} {ε' : A ⟶ 𝟙_ C} {φ' : A ⟶ A}
    {θ' : 𝟙_ C ⟶ A} (h₁ : η' ▷ A ≫ μ' = (λ_ A).hom) (h₂ : A ◁ η' ≫ μ' = (ρ_ A).hom)
    (h₃ : Δ' ≫ ε' ▷ A = (λ_ A).inv) (h₄ : Δ' ≫ A ◁ ε' = (ρ_ A).inv) (h₅ : η' ≫ φ' = η')
    (h₆ : θ' ≫ (λ_ A).inv ≫ θ' ▷ A ≫ μ' = η' ≫ Δ' ≫ A ◁ φ' ≫ μ') :
    η' = η[A] ∧ μ' = μ[A] ∧ Δ' = Δ[A] ∧ ε' = ε[A] ∧ φ' = φ ∧ θ' = θ := by
  have sphere : P (consState A η[A] 0 ≫ counitHead A 0) 1 0 := hP.single hM.one
  -- the unit
  obtain rfl : η' = η[A] := by
    refine consState_zero_injective (hP.eq_consState_one hM hA
      (mapHead A ((ρ_ A).inv ≫ A ◁ η[A] ≫ μ') 0) ?_)
    have e : η' ≫ (ρ_ A).inv ≫ A ◁ η[A] ≫ μ' = η[A] := by
      rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, h₁, leftUnitor_naturality,
        unitors_equal, Iso.inv_hom_id_assoc]
    rw [← Category.assoc, consState_mapHead, e]
    exact sphere
  -- the counit
  obtain rfl : ε' = ε[A] := by
    let εp : tensorPow A 1 ⟶ tensorPow A 0 := ε' ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom
    set z := η[A] ≫ Δ' ≫ A ◁ ε[A] ≫ (ρ_ A).hom
    have hz : z ≫ ε' = η[A] ≫ ε[A] := by
      simp only [z, Category.assoc]
      rw [← rightUnitor_naturality, whisker_exchange_assoc, reassoc_of% h₃, ← unitors_equal,
        ← leftUnitor_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
    have hb : bend εp = consState A η[A] 0 := by
      refine hP.eq_consState_one hM hA (consState A z 1 ≫ mulHead A 0) ?_
      have e : bend εp ≫ (consState A z 1 ≫ mulHead A 0) ≫ counitHead A 0 =
          consState A z 0 ≫ εp := by
        rw [Category.assoc, ← consState_lift_assoc]
        simp only [bend, lift_comp, Category.assoc]
        rw [lift_lift_mulHead_assoc, lift_counitHead, lift_comulHead_mulHead_assoc,
          reassoc_of% (lift_consState_one_mulHead (A := A) 0), comulHead_counitHead_assoc]
      have e' : consState A z 0 ≫ εp = consState A η[A] 0 ≫ counitHead A 0 := by
        have k (f : A ⟶ 𝟙_ C) (x : 𝟙_ C ⟶ A) :
            ((λ_ (𝟙_ C)).inv ≫ x ▷ 𝟙_ C) ≫ f ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom = x ≫ f := by
          rw [Category.assoc, ← comp_whiskerRight_assoc, unitors_equal, rightUnitor_naturality,
            unitors_inv_equal, Iso.inv_hom_id_assoc]
        exact (k ε' z).trans (hz.trans (k ε[A] η[A]).symm)
      rw [e, e']
      exact sphere
    have hε : εp = counitHead A 0 := bend_injective (hb.trans (by
      rw [bend, comulHead_lift_counitHead, Category.comp_id]))
    have := congrArg (fun f : A ⊗ 𝟙_ C ⟶ 𝟙_ C ↦ (ρ_ A).inv ≫ f) hε
    simpa [εp, counitHead, tensorPow, unitors_equal] using this
  -- the product
  obtain rfl : μ' = μ[A] := by
    have canon : ∀ m : A ⊗ A ⟶ A, η[A] ▷ A ≫ m = (λ_ A).hom → A ◁ η[A] ≫ m = (ρ_ A).hom →
        bend (bend (a := 1) (b := 1) ((α_ A A (𝟙_ C)).inv ≫ m ▷ 𝟙_ C)) =
          stateProd A (fun _ : Fin 1 ↦ η[A]) ≫ comulMap A (fun _ ↦ 0) := by
      intro m l₁ l₂
      set mp : tensorPow A 2 ⟶ tensorPow A 1 := (α_ A A (𝟙_ C)).inv ≫ m ▷ 𝟙_ C
      have k₁ : consState A η[A] 1 ≫ mp = 𝟙 _ := by
        have h (Q : C) :
            ((λ_ (A ⊗ Q)).inv ≫ η[A] ▷ (A ⊗ Q)) ≫ (α_ A A Q).inv ≫ m ▷ Q = 𝟙 _ := by
          calc _ = 𝟙 _ ⊗≫ ((λ_ A).inv ≫ η[A] ▷ A ≫ m) ▷ Q ⊗≫ 𝟙 _ := by monoidal
            _ = _ := by rw [l₁, Iso.inv_hom_id]; monoidal
        exact h _
      have k₂ : lift A (consState A η[A] 0) ≫ mp = 𝟙 _ := by
        have h (Q : C) : A ◁ ((λ_ Q).inv ≫ η[A] ▷ Q) ≫ (α_ A A Q).inv ≫ m ▷ Q = 𝟙 _ := by
          calc _ = 𝟙 _ ⊗≫ ((ρ_ A).inv ≫ A ◁ η[A] ≫ m) ▷ Q ⊗≫ 𝟙 _ := by monoidal
            _ = _ := by rw [l₂, Iso.inv_hom_id]; monoidal
        exact h _
      refine hP.eq_of_forget hM hA (i := 0) (j := Fin.succ 0) (by decide) ?_ ?_
      · rw [comulMap_succAbove_zero, bend_counitHead, comp_bend, k₂]
      · rw [comulMap_succAbove_succ, comulMap_succAbove_zero, bend_lift, bend_counitHead, k₁]
    have h := bend_injective (bend_injective ((canon μ' h₁ h₂).trans
      (canon μ[A] (MonObj.one_mul A) (MonObj.mul_one A)).symm))
    exact whiskerRight_unit_injective ((cancel_epi (α_ A A (𝟙_ C)).inv).1 h)
  -- the coproduct
  obtain rfl : Δ' = Δ[A] := by
    have canon : ∀ m : A ⟶ A ⊗ A, m ≫ ε[A] ▷ A = (λ_ A).inv → m ≫ A ◁ ε[A] = (ρ_ A).inv →
        bend (a := 0) (b := 2) (m ▷ 𝟙_ C ≫ (α_ A A (𝟙_ C)).hom) =
          stateProd A (fun _ : Fin 1 ↦ η[A]) ≫ comulMap A (fun _ ↦ 0) := by
      intro m l₁ l₂
      set mp : tensorPow A 1 ⟶ tensorPow A 2 := m ▷ 𝟙_ C ≫ (α_ A A (𝟙_ C)).hom
      have k₁ : mp ≫ counitHead A 1 = 𝟙 _ := by
        have h (Q : C) :
            (m ▷ Q ≫ (α_ A A Q).hom) ≫ ε[A] ▷ (A ⊗ Q) ≫ (λ_ (A ⊗ Q)).hom = 𝟙 _ := by
          calc _ = (m ≫ ε[A] ▷ A ≫ (λ_ A).hom) ▷ Q := by monoidal
            _ = _ := by rw [reassoc_of% l₁, Iso.inv_hom_id, id_whiskerRight]
        exact h _
      have k₂ : mp ≫ lift A (counitHead A 0) = 𝟙 _ := by
        have h (Q : C) : (m ▷ Q ≫ (α_ A A Q).hom) ≫ A ◁ (ε[A] ▷ Q ≫ (λ_ Q).hom) = 𝟙 _ := by
          calc _ = (m ≫ A ◁ ε[A] ≫ (ρ_ A).hom) ▷ Q := by monoidal
            _ = _ := by rw [reassoc_of% l₂, Iso.inv_hom_id, id_whiskerRight]
        exact h _
      refine hP.eq_of_forget hM hA (i := Fin.succ 0) (j := Fin.succ (Fin.succ 0)) (by decide) ?_ ?_
      · rw [comulMap_succAbove_succ, comulMap_succAbove_zero, bend_lift, k₁]
      · rw [comulMap_succAbove_succ, comulMap_succAbove_succ, comulMap_succAbove_zero, bend_lift,
          k₂]
    have h := bend_injective ((canon Δ' h₃ h₄).trans
      (canon Δ[A] (ComonObj.counit_comul A) (ComonObj.comul_counit A)).symm)
    exact whiskerRight_unit_injective ((cancel_mono (α_ A A (𝟙_ C)).hom).1 h)
  -- the involution
  have hb : P (bend (mapHead A φ' 0) ≫ discard A 2) 1 0 := by
    rw [discard, bend_counitHead_assoc, discard, discard, Category.comp_id,
      ← Category.assoc, consState_mapHead, h₅]
    exact sphere
  obtain ⟨e, he, hx⟩ := hP.exists_eq_of_sphere hM hA hb
  rw [stateProd_two e he] at hx
  obtain rfl : φ' = twist φ (e 1) := mapHead_zero_injective (bend_injective hx)
  -- the crosscap
  obtain ⟨r, s, d, t, a, hs, ht, hdec⟩ :=
    exists_eq_comp_consState hM hA (consState A θ' 0)
  set σ := stateProd A s ≫ discard A r
  obtain ⟨H, hH, hH'⟩ := hM.handle false (e 1)
  have h₆' : θ' ≫ mulBy θ' = H := by
    refine h₆.trans ?_
    rw [show twist φ false = 𝟙 A from rfl, id_tensorHom, Category.comp_id] at hH'
    rw [hH', one_mulBy]
  have htwo : consState A θ' 0 ≫ consState A θ' 1 = σ ≫ σ ≫ consState A t 0 ≫ consState A t 1 := by
    have e : consState A t 0 ≫ consState A θ' 1 = σ ≫ consState A t 0 ≫ consState A t 1 := by
      rw [← consState_lift θ' (consState A t 0), hdec, Category.assoc, consState_lift]
    rw [← e, hdec, Category.assoc]
  have hLHS : P (consState A (θ' ≫ mulBy θ') 0 ≫ counitHead A 0) (r + (r + 1))
      ((∑ c, d c) + ((∑ c, d c) + (a + a))) := by
    rw [← consState_consState_mulHead, ← Category.assoc (consState A θ' 0), htwo]
    simp only [Category.assoc]
    rw [consState_consState_mulHead_assoc]
    exact hP.comp (hP.stateProd_discard s d hs)
      (hP.comp (hP.stateProd_discard s d hs) (hP.single (hM.mul ht ht)))
  rw [h₆'] at hLHS
  obtain ⟨e₁, e₂⟩ := hP.unique hLHS (hP.single hH)
  obtain rfl : r = 0 := by omega
  obtain rfl : a = 1 := by simp at e₂; omega
  have hθ' : θ' = θ := consState_zero_injective (by
    rw [hθ ht] at hdec
    refine hdec.trans ?_
    rw [show σ = 𝟙 _ from Category.comp_id _, Category.id_comp])
  refine ⟨rfl, rfl, rfl, rfl, ?_, hθ'⟩
  cases hb' : e 1
  · refine absurd ?_ hne
    rw [← hθ', ← Category.assoc θ', ← Category.assoc η[A]]
    refine congrArg (· ≫ ε[A]) (h₆.trans ?_)
    rw [hb', show twist φ false = 𝟙 A from rfl, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    rfl
  · rfl

end IsScalarDegree

end Canon.FrobeniusWord
