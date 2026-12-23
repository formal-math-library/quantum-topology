import Canon.Other.Proofs.Lemmas.Category.Frobenius.CrosscapState
import Canon.Other.Proofs.Lemmas.Category.Frobenius.NormalForm.Word

/-!
# The normal form of operations with an involution and crosscaps

Every composite of Frobenius operations, exchanges, involutions and crosscaps from the power `0`
is a normal state: one state for each component, copied to the factors on that component, some of
the factors reflected. Renumbering the components, reflecting every factor of a component, and
reflecting a factor of a non-orientable component do not change a normal state.

## Main definitions

* `FrobeniusWord.normalState`, `FrobeniusWord.IsCrosscapHom`.
* `FrobeniusWord.IsStateGrading`, `FrobeniusWord.IsGradedNormal`: components in any graded states.

## Main results

* `FrobeniusWord.normalState_relabel`, `normalState_flip`, `normalState_congr_bits`.
* `FrobeniusWord.IsCrosscapHom.exists_normalState`.
* `FrobeniusWord.IsCrosscapHom.isGradedNormal`: composites do not lower the degree; no relation
  between crosscaps and handles is needed for this.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj

namespace Canon.FrobeniusWord

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Def

variable [SymmetricCategory C] {A : C} [MonObj A] [ComonObj A]

/-- The involution or the identity. -/
def twist (φ : A ⟶ A) : Bool → (A ⟶ A)
  | true => φ
  | false => 𝟙 A

/-- The state of components `m`, the factor `i` on the component `f i` and reflected if `e i`. -/
def normalState (φ : A ⟶ A) (θ : 𝟙_ C ⟶ A) {n r : ℕ} (f : Fin n → Fin r)
    (m : Fin r → CrosscapLabel) (e : Fin n → Bool) : tensorPow A 0 ⟶ tensorPow A n :=
  stateProd A (CrosscapLabel.state θ ∘ m) ≫ comulMap A f ≫ pointwise A (twist φ ∘ e)

/-- The composites of Frobenius words, involutions and crosscaps. -/
inductive IsCrosscapHom (φ : A ⟶ A) (θ : 𝟙_ C ⟶ A) :
    ∀ {a b : ℕ}, (tensorPow A a ⟶ tensorPow A b) → Prop
  /-- The value of a word. -/
  | word {a b : ℕ} (w : FrobeniusWord a b) : IsCrosscapHom φ θ (w.eval A)
  /-- The involution on the first factor. -/
  | involution (n : ℕ) : IsCrosscapHom φ θ (mapHead A φ n)
  /-- A new first factor that is a crosscap. -/
  | crosscap (n : ℕ) : IsCrosscapHom φ θ (consState A θ n)
  /-- One after another. -/
  | comp {a b c : ℕ} {x : tensorPow A a ⟶ tensorPow A b} {y : tensorPow A b ⟶ tensorPow A c} :
      IsCrosscapHom φ θ x → IsCrosscapHom φ θ y → IsCrosscapHom φ θ (x ≫ y)

/-- States with degrees that are fixed by the involution, contain the unit and the crosscap,
are closed under products, and contain the states of handles with any legs reflected. -/
structure IsStateGrading (φ : A ⟶ A) (θ : 𝟙_ C ⟶ A) (M : ℕ → (𝟙_ C ⟶ A) → Prop) : Prop where
  involutive : φ ≫ φ = 𝟙 A
  one : M 0 η[A]
  crosscap : M 1 θ
  mul : ∀ {a b : ℕ} {x y : 𝟙_ C ⟶ A}, M a x → M b y → M (a + b) (x ≫ mulBy y)
  fixed : ∀ {a : ℕ} {x : 𝟙_ C ⟶ A}, M a x → x ≫ φ = x
  handle : ∀ a b : Bool, ∃ H, M 2 H ∧ Δ ≫ (twist φ a ⊗ₘ twist φ b) ≫ μ = mulBy H ≫ twist φ a

/-- States made of components in graded states, of degrees adding up to at least `D`: one state
for each component, copied to the factors on it, some of the factors reflected. -/
def IsGradedNormal (φ : A ⟶ A) (M : ℕ → (𝟙_ C ⟶ A) → Prop) (D : ℕ) {n : ℕ}
    (x : tensorPow A 0 ⟶ tensorPow A n) : Prop :=
  ∃ (r : ℕ) (f : Fin n → Fin r) (s : Fin r → (𝟙_ C ⟶ A)) (d : Fin r → ℕ) (e : Fin n → Bool),
    D ≤ ∑ c, d c ∧ (∀ c, M (d c) (s c)) ∧
      x = stateProd A s ≫ comulMap A f ≫ pointwise A (twist φ ∘ e)

omit [MonObj A] in
/-- A lower bound of the degree can be lowered. -/
theorem IsGradedNormal.mono {φ : A ⟶ A} {M : ℕ → (𝟙_ C ⟶ A) → Prop} {D D' n : ℕ}
    {x : tensorPow A 0 ⟶ tensorPow A n} (hx : IsGradedNormal φ M D x) (h : D' ≤ D) :
    IsGradedNormal φ M D' x := by
  obtain ⟨r, f, s, d, e, hD, hs, rfl⟩ := hx
  exact ⟨r, f, s, d, e, h.trans hD, hs, rfl⟩

/-- The normal states. -/
def IsNormal (φ : A ⟶ A) (θ : 𝟙_ C ⟶ A) {n : ℕ} (x : tensorPow A 0 ⟶ tensorPow A n) : Prop :=
  ∃ (r : ℕ) (f : Fin n → Fin r) (m : Fin r → CrosscapLabel) (e : Fin n → Bool),
    x = normalState φ θ f m e

end Def

variable [SymmetricCategory C] {A : C} [MonObj A] [ComonObj A] {φ : A ⟶ A} {θ : 𝟙_ C ⟶ A}

omit [SymmetricCategory C] [MonObj A] in
theorem twist_counit [IsComonHom φ] : ∀ b, twist φ b ≫ ε = ε
  | true => IsComonHom.hom_counit φ
  | false => Category.id_comp _

omit [SymmetricCategory C] [MonObj A] in
theorem twist_comul [IsComonHom φ] : ∀ b, twist φ b ≫ Δ = Δ ≫ (twist φ b ⊗ₘ twist φ b)
  | true => IsComonHom.hom_comul φ
  | false => by simp [twist]

omit [SymmetricCategory C] [ComonObj A] in
theorem mul_twist [IsMonHom φ] : ∀ b, (twist φ b ⊗ₘ twist φ b) ≫ μ = μ ≫ twist φ b
  | true => (IsMonHom.mul_hom φ).symm
  | false => by simp [twist]

omit [MonoidalCategory C] [SymmetricCategory C] [MonObj A] [ComonObj A] in
theorem twist_twist (hi : φ ≫ φ = 𝟙 A) : ∀ a b, twist φ a ≫ twist φ b = twist φ (xor a b)
  | true, true => hi
  | true, false => Category.comp_id _
  | false, _ => by simp [twist]

variable [IsFrobeniusObj A] [IsCommMonObj A]

/-- The components may be renumbered, whatever their states. -/
theorem stateProd_relabel {n r : ℕ} (f : Fin n → Fin r) (s : Fin r → (𝟙_ C ⟶ A))
    (e : Fin n → Bool) (σ : Equiv.Perm (Fin r)) :
    stateProd A s ≫ comulMap A f ≫ pointwise A (twist φ ∘ e) =
      stateProd A (s ∘ σ) ≫ comulMap A (σ.symm ∘ f) ≫ pointwise A (twist φ ∘ e) := by
  rw [← stateProd_comulMap, Category.assoc,
    comulMap_comp_assoc, ← Function.comp_assoc, Equiv.self_comp_symm, Function.id_comp]

/-- The components may be renumbered. -/
theorem normalState_relabel {n r : ℕ} (f : Fin n → Fin r) (m : Fin r → CrosscapLabel)
    (e : Fin n → Bool) (σ : Equiv.Perm (Fin r)) :
    normalState φ θ f m e = normalState φ θ (σ.symm ∘ f) (m ∘ σ) e := by
  exact stateProd_relabel f _ e σ

variable [IsMonHom φ] [IsComonHom φ]

omit [MonObj A] [IsCommMonObj A] [IsFrobeniusObj A] [IsMonHom φ] in
/-- All factors of components in fixed states may be reflected. -/
theorem stateProd_flip (hi : φ ≫ φ = 𝟙 A) {n r : ℕ} (f : Fin n → Fin r)
    (s : Fin r → (𝟙_ C ⟶ A)) (hs : ∀ c, s c ≫ φ = s c) (e : Fin n → Bool) (d : Fin r → Bool) :
    stateProd A s ≫ comulMap A f ≫ pointwise A (twist φ ∘ e) =
      stateProd A s ≫ comulMap A f ≫ pointwise A (twist φ ∘ fun i ↦ xor (d (f i)) (e i)) := by
  have hd : stateProd A s ≫ pointwise A (twist φ ∘ d) = stateProd A s := by
    rw [stateProd_pointwise]
    congr 1
    funext c
    show s c ≫ twist φ (d c) = s c
    cases d c
    · exact Category.comp_id _
    · exact hs c
  conv_lhs => rw [← hd, Category.assoc,
    pointwise_comulMap_assoc f (twist φ ∘ d) (fun c ↦ twist_counit (d c))
      (fun c ↦ twist_comul (d c)),
    pointwise_comp]
  exact congrArg _ (congrArg _ (congrArg _ (funext fun i ↦ twist_twist hi _ _)))

omit [IsCommMonObj A] [IsFrobeniusObj A] in
/-- All factors of some components may be reflected. -/
theorem normalState_flip (h : IsCrosscap φ θ) {n r : ℕ} (f : Fin n → Fin r)
    (m : Fin r → CrosscapLabel) (e : Fin n → Bool) (d : Fin r → Bool) :
    normalState φ θ f m e = normalState φ θ f m (fun i ↦ xor (d (f i)) (e i)) :=
  stateProd_flip h.involutive f _ (fun _ ↦ CrosscapLabel.state_fixed h _) e d

omit [IsComonHom φ] in
/-- The reflections matter only on orientable components. -/
theorem normalState_congr_bits (h : IsCrosscap φ θ) {n r : ℕ} (f : Fin n → Fin r)
    (m : Fin r → CrosscapLabel) (e e' : Fin n → Bool)
    (he : ∀ i, ¬(m (f i)).IsNonorientable → e i = e' i) :
    normalState φ θ f m e = normalState φ θ f m e' := by
  have single : ∀ (e : Fin n → Bool) (i : Fin n) (b : Bool), (m (f i)).IsNonorientable →
      normalState φ θ f m e = normalState φ θ f m (Function.update e i b) := fun e i b hi ↦ by
    set T := mulBy (CrosscapLabel.state θ (m (f i))) with hT
    have hm : stateProd A (CrosscapLabel.state θ ∘ m) =
        stateProd A (Function.update (CrosscapLabel.state θ ∘ m) (f i) η[A]) ≫
          pointwise A (Function.update (fun _ ↦ 𝟙 A) (f i) T) := by
      rw [stateProd_pointwise]
      congr 1
      funext c
      rcases eq_or_ne c (f i) with rfl | hc
      · rw [Function.update_self, Function.update_self, hT, one_mulBy]; rfl
      · rw [Function.update_of_ne hc, Function.update_of_ne hc, Category.comp_id]
    have hb : ∀ b, T ≫ twist φ b = T := fun b ↦ by
      cases b
      · exact Category.comp_id _
      · exact CrosscapLabel.mulBy_state_absorb h hi
    simp only [normalState, hm, Category.assoc]
    rw [← Category.assoc (pointwise A _) (comulMap A f), ← Category.assoc (pointwise A _)
      (comulMap A f), mulBy_comulMap, Category.assoc, Category.assoc, pointwise_comp,
      pointwise_comp]
    congr 4
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp only [Function.comp_apply, Function.update_self]
      exact (hb _).trans (hb b).symm
    · simp [Function.update_of_ne hj]
  suffices ∀ s : Finset (Fin n), normalState φ θ f m e =
      normalState φ θ f m (fun i ↦ if i ∈ s then e' i else e i) by
    exact (this Finset.univ).trans
      (congrArg _ (funext fun i ↦ if_pos (Finset.mem_univ i)))
  intro s
  induction s using Finset.induction with
  | empty => exact congrArg _ (funext fun i ↦ (if_neg (Finset.notMem_empty i)).symm)
  | insert a s ha ih =>
    rw [ih]
    by_cases hn : (m (f a)).IsNonorientable
    · rw [single _ a (e' a) hn]
      congr 1
      funext i
      rcases eq_or_ne i a with rfl | hi
      · simp
      · simp [hi]
    · congr 1
      funext i
      rcases eq_or_ne i a with rfl | hi
      · simp [ha, he i hn]
      · simp [hi]

omit [IsComonHom φ] in
/-- Two reflected legs of a coproduct multiply to a handle, orientable if both are reflected or
neither, and the reflection of the first. -/
theorem exists_comul_twist_mul (h : IsCrosscap φ θ) (a b : Bool) :
    ∃ H : CrosscapLabel, H = (if a = b then .orientable 1 else .nonorientable 1) ∧
      Δ ≫ (twist φ a ⊗ₘ twist φ b) ≫ μ = mulBy (CrosscapLabel.state θ H) ≫ twist φ a := by
  refine ⟨_, rfl, ?_⟩
  cases a <;> cases b
  · simp [twist, ← CrosscapLabel.handle_state, handle]
  · simp only [twist, id_tensorHom, Bool.false_eq_true, ↓reduceIte, Category.comp_id]
    exact CrosscapLabel.twisted_state h
  · simp only [Bool.true_eq_false, ↓reduceIte, ← CrosscapLabel.twisted_state h, twist,
      Category.assoc, IsMonHom.mul_hom, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
      Category.id_comp, h.involutive]
  · rw [if_pos rfl, mul_twist true, ← CrosscapLabel.handle_state, handle, Category.assoc]

variable {M : ℕ → (𝟙_ C ⟶ A) → Prop}

omit [IsMonHom φ] in
/-- A coproduct of a state made of components is one, with the same degree. -/
theorem IsGradedNormal.comulHead {n D : ℕ} {x : tensorPow A 0 ⟶ tensorPow A (n + 1)}
    (hx : IsGradedNormal φ M D x) : IsGradedNormal φ M D (x ≫ comulHead A n) := by
  obtain ⟨r, f, s, d, e, hD, hs, rfl⟩ := hx
  refine ⟨r, Fin.cons (f 0) f, s, d, Fin.cons (e 0) e, hD, hs, ?_⟩
  rw [Category.assoc, Category.assoc]
  congr 1
  rw [← split_zero, pointwise_split _ _ (twist_comul (φ := φ) (e 0)),
    show Function.update (twist φ ∘ e) 0 (twist φ (e 0)) = twist φ ∘ e from
      Function.update_eq_self _ _,
    comulMap_split_assoc, comulMap_succ (Fin.cons (f 0) f),
    pointwise_succ (twist φ ∘ Fin.cons (e 0) e),
    Category.assoc]
  rfl

omit [MonObj A] [IsMonHom φ] [IsFrobeniusObj A] [IsCommMonObj A] in
/-- A counit of a state made of components is one, with the same degree. -/
theorem IsGradedNormal.counitHead {n D : ℕ} {x : tensorPow A 0 ⟶ tensorPow A (n + 1)}
    (hx : IsGradedNormal φ M D x) : IsGradedNormal φ M D (x ≫ counitHead A n) := by
  obtain ⟨r, f, s, d, e, hD, hs, rfl⟩ := hx
  refine ⟨r, f ∘ Fin.succ, s, d, e ∘ Fin.succ, hD, hs, ?_⟩
  rw [Category.assoc, Category.assoc, pointwise_succ, Category.assoc,
    lift_counitHead, mapHead_counitHead_assoc (t := (twist φ ∘ e) 0) (twist_counit (φ := φ) (e 0)),
    comulMap_succ, Category.assoc, lift_counitHead_assoc, split_counitHead_assoc]
  rfl

omit [IsMonHom φ] [IsComonHom φ] in
/-- A further component adds its degree. -/
theorem IsGradedNormal.consState {n D a : ℕ} {x : tensorPow A 0 ⟶ tensorPow A n}
    (hx : IsGradedNormal φ M D x) {t : 𝟙_ C ⟶ A} (ht : M a t) :
    IsGradedNormal φ M (a + D) (x ≫ consState A t n) := by
  obtain ⟨r, f, s, d, e, hD, hs, rfl⟩ := hx
  refine ⟨r + 1, Fin.cons 0 (Fin.succ ∘ f), Fin.cons t s, Fin.cons a d, Fin.cons false e,
    by rw [Fin.sum_cons]; omega, Fin.cases ht hs, ?_⟩
  rw [comulMap_cons _ f rfl (fun _ ↦ rfl), stateProd_succ (Fin.cons t s),
    pointwise_succ (twist φ ∘ Fin.cons _ e)]
  simp only [Category.assoc]
  rw [show (twist φ ∘ Fin.cons false e) 0 = 𝟙 A from rfl, mapHead_id, Category.id_comp,
    ← lift_comp, consState_lift, Category.assoc]
  rfl

omit [IsMonHom φ] [IsComonHom φ] [IsFrobeniusObj A] [IsCommMonObj A] in
/-- A reflection of a state made of components is one, with the same degree. -/
theorem IsGradedNormal.mapHead (h : IsStateGrading φ θ M) {n D : ℕ}
    {x : tensorPow A 0 ⟶ tensorPow A (n + 1)}
    (hx : IsGradedNormal φ M D x) : IsGradedNormal φ M D (x ≫ mapHead A φ n) := by
  obtain ⟨r, f, s, d, e, hD, hs, rfl⟩ := hx
  refine ⟨r, f, s, d, Function.update e 0 (!e 0), hD, hs, ?_⟩
  rw [Category.assoc, Category.assoc, ← pointwise_update_zero, pointwise_comp]
  congr 3
  funext i
  rcases eq_or_ne i 0 with rfl | hi
  · simp only [Function.comp_apply, Function.update_self]
    cases e 0
    · exact Category.id_comp _
    · exact h.involutive
  · simp [Function.update_of_ne hi]

omit [IsMonHom φ] [IsComonHom φ] in
/-- An exchange of a state made of components is one, with the same degree. -/
theorem IsGradedNormal.swapAt {n D : ℕ} {x : tensorPow A 0 ⟶ tensorPow A (n + 1)}
    (hx : IsGradedNormal φ M D x) (k : Fin n) : IsGradedNormal φ M D (x ≫ swapAt A k) := by
  obtain ⟨r, f, s, d, e, hD, hs, rfl⟩ := hx
  refine ⟨r, f ∘ Equiv.swap k.castSucc k.succ, s, d, e ∘ Equiv.swap k.castSucc k.succ, hD, hs, ?_⟩
  rw [Category.assoc, Category.assoc, pointwise_swapAt, comulMap_swapAt_assoc]
  rfl

omit [IsMonHom φ] [IsComonHom φ] in
/-- A product within a component adds a handle, reflected or not. -/
theorem IsGradedNormal.mulHead_same (h : IsStateGrading φ θ M) {n r D : ℕ}
    (f : Fin (n + 1 + 1) → Fin r) (s : Fin r → (𝟙_ C ⟶ A)) (d : Fin r → ℕ)
    (e : Fin (n + 1 + 1) → Bool) (hD : D ≤ ∑ c, d c) (hs : ∀ c, M (d c) (s c))
    (hf : f 0 = f 1) :
    IsGradedNormal φ M D
      ((stateProd A s ≫ comulMap A f ≫ pointwise A (twist φ ∘ e)) ≫ mulHead A n) := by
  obtain ⟨H, hH, ht⟩ := h.handle (e 0) (e 1)
  refine ⟨r, f ∘ Fin.succ, Function.update s (f 1) (s (f 1) ≫ mulBy H),
    Function.update d (f 1) (d (f 1) + 2), Fin.cons (e 0) ((e ∘ Fin.succ) ∘ Fin.succ), ?_, ?_, ?_⟩
  · refine hD.trans (Finset.sum_le_sum fun c _ ↦ ?_)
    rcases eq_or_ne c (f 1) with rfl | hc
    · simp
    · simp [Function.update_of_ne hc]
  · intro c
    rcases eq_or_ne c (f 1) with rfl | hc
    · simp only [Function.update_self]
      exact h.mul (hs _) hH
    · simpa [Function.update_of_ne hc] using hs c
  rw [pointwise_succ (twist φ ∘ Fin.cons _ _),
    pointwise_succ (twist φ ∘ e), pointwise_succ ((twist φ ∘ e) ∘ Fin.succ), comulMap_succ f, hf]
  simp only [Category.assoc, lift_comp]
  rw [lift_lift_mulHead, show split A (f 1) ≫ lift A (comulMap A (f ∘ Fin.succ)) ≫ _ =
      comulMap A (f ∘ Fin.succ) ≫ split A (0 : Fin (n + 1)) ≫ _ from
        (comulMap_split_assoc (f ∘ Fin.succ) 0 _).symm,
    split_zero, comulHead_mapHead_mulHead_assoc (p := (twist φ ∘ e) 0)
      (q := ((twist φ ∘ e) ∘ Fin.succ) 0) ht, mapHead_comp_assoc,
    ← pointwise_update_zero (mulBy _)]
  simp only [← Category.assoc]
  rw [Category.assoc (stateProd A _), ← mulBy_comulMap, ← Category.assoc, stateProd_pointwise]
  refine congrArg (fun s ↦ ((s ≫ _) ≫ _) ≫ _) (congrArg (stateProd A) ?_)
  funext c
  rcases eq_or_ne c (f 1) with rfl | hc
  · simp only [Function.comp_apply, Fin.succ_zero_eq_one, Function.update_self]
  · simp [Function.update_of_ne hc]

omit [IsComonHom φ] in
/-- The product of the copies of the first two factors. -/
theorem split_lift_split_mulHead (r : ℕ) :
    split A (0 : Fin (r + 1 + 1)) ≫ lift A (split A (1 : Fin (r + 1 + 1))) ≫
        mulHead A (r + 1 + 1) =
      mulHead A r ≫ comulHead A r ≫ lift A (comulHead A r) := by
  rw [← swapHead_mulHead (A := A) (r + 1 + 1), split_lift_split_assoc (A := A) 1 0, split_zero,
    lift_comulHead_mulHead, show (1 : Fin (r + 1 + 1)) = Fin.succ 0 from rfl, split_succ,
    split_zero, Category.assoc, swapHead_mulHead_assoc, lift_comulHead_mulHead_assoc,
    ← comulHead_lift_comulHead]

omit [IsComonHom φ] in
/-- A product of two components adds their degrees. -/
theorem IsGradedNormal.mulHead_zero_one (h : IsStateGrading φ θ M) {n r D : ℕ}
    (f : Fin (n + 1 + 1) → Fin (r + 1 + 1)) (s : Fin (r + 1 + 1) → (𝟙_ C ⟶ A))
    (d : Fin (r + 1 + 1) → ℕ) (e : Fin (n + 1 + 1) → Bool) (hD : D ≤ ∑ c, d c)
    (hs : ∀ c, M (d c) (s c)) (h0 : f 0 = 0) (h1 : f 1 = 1) (he : e 1 = e 0) :
    IsGradedNormal φ M D
      ((stateProd A s ≫ comulMap A f ≫ pointwise A (twist φ ∘ e)) ≫ mulHead A n) := by
  let q : Fin (r + 1 + 1) → Fin (r + 1) := Fin.cons 0 _root_.id
  refine ⟨r + 1, Fin.cons 0 (q ∘ (f ∘ Fin.succ) ∘ Fin.succ),
    Fin.cons (s 1 ≫ mulBy (s 0)) ((s ∘ Fin.succ) ∘ Fin.succ),
    Fin.cons (d 1 + d 0) ((d ∘ Fin.succ) ∘ Fin.succ),
    Fin.cons (e 0) ((e ∘ Fin.succ) ∘ Fin.succ), ?_,
    Fin.cases (h.mul (hs 1) (hs 0)) fun c ↦ hs c.succ.succ, ?_⟩
  · rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one] at hD
    rw [Fin.sum_cons]
    simp only [Function.comp_apply]
    omega
  have hq : FrobeniusWord.comulHead A r = comulMap A q := by
    rw [comulMap_succ q, show q ∘ Fin.succ = _root_.id from rfl, comulMap_id, lift_id,
      Category.comp_id]
    exact (split_zero A r).symm
  rw [pointwise_succ (twist φ ∘ Fin.cons _ _),
    pointwise_succ (twist φ ∘ e), pointwise_succ ((twist φ ∘ e) ∘ Fin.succ), comulMap_succ f,
    comulMap_succ (f ∘ Fin.succ), comulMap_succ (Fin.cons 0 _)]
  simp only [Category.assoc, lift_comp, Function.comp_apply, Fin.succ_zero_eq_one, h0, h1, he]
  rw [lift_lift_mulHead, mapHead_lift_mapHead_mulHead_assoc (mul_twist _),
    lift_lift_mulHead_assoc, reassoc_of% (split_lift_split_mulHead (A := A) r), ← lift_comp_assoc,
    hq, comulMap_comp]
  rw [show Fin.cons (α := fun _ ↦ Fin (r + 1)) 0 (q ∘ (f ∘ Fin.succ) ∘ Fin.succ) 0 = 0 from rfl,
    split_zero, ← hq, show (Fin.cons (α := fun _ ↦ Fin (r + 1)) 0
      (q ∘ (f ∘ Fin.succ) ∘ Fin.succ)) ∘ Fin.succ = q ∘ (f ∘ Fin.succ) ∘ Fin.succ from rfl]
  rw [stateProd_succ s, stateProd_succ (s ∘ Fin.succ), Category.assoc,
    Category.assoc, consState_consState_mulHead_assoc, Function.comp_apply,
    Fin.succ_zero_eq_one, stateProd_succ (Fin.cons _ _), Category.assoc]
  rfl

/-- A product of a state made of components is one, of at least its degree. -/
theorem IsGradedNormal.mulHead (h : IsStateGrading φ θ M) {n D : ℕ}
    {x : tensorPow A 0 ⟶ tensorPow A (n + 1 + 1)} (hx : IsGradedNormal φ M D x) :
    IsGradedNormal φ M D (x ≫ mulHead A n) := by
  obtain ⟨r, f, s, d, e, hD, hs, rfl⟩ := hx
  by_cases hf : f 0 = f 1
  · exact IsGradedNormal.mulHead_same h f s d e hD hs hf
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 + 1 := by
    refine ⟨r - 2, ?_⟩
    have := Fin.val_ne_of_ne hf
    omega
  let σ : Equiv.Perm (Fin (r + 1 + 1)) :=
    Equiv.swap 0 (f 0) * Equiv.swap 1 (Equiv.swap 0 (f 0) (f 1))
  have hx : Equiv.swap 0 (f 0) (f 1) ≠ 0 := fun e ↦ hf
    ((Equiv.swap 0 (f 0)).injective ((Equiv.swap_apply_right _ _).trans e.symm))
  have hσ0 : σ 0 = f 0 := by
    simp only [σ, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (by simp) hx.symm, Equiv.swap_apply_left]
  have hσ1 : σ 1 = f 1 := by simp [σ]
  rw [stateProd_flip h.involutive f s (fun c ↦ h.fixed (hs c)) e
      (fun c ↦ if c = f 1 then xor (e 0) (e 1) else false),
    stateProd_relabel f s _ σ]
  refine IsGradedNormal.mulHead_zero_one h _ _ (d ∘ σ) _ (hD.trans_eq (Equiv.sum_comp σ d).symm)
    (fun c ↦ hs (σ c)) ?_ ?_ ?_
  · simp [← hσ0]
  · simp [← hσ1]
  · simp only [hf, ↓reduceIte]
    cases e 0 <;> cases e 1 <;> rfl

/-- Composites keep states made of components and do not lower the degree. -/
theorem IsCrosscapHom.isGradedNormal (h : IsStateGrading φ θ M) {a b D : ℕ}
    {x : tensorPow A a ⟶ tensorPow A b} (hx : IsCrosscapHom φ θ x)
    {s : tensorPow A 0 ⟶ tensorPow A a} (hs : IsGradedNormal φ M D s) :
    IsGradedNormal φ M D (s ≫ x) := by
  induction hx with
  | word w =>
    induction w with
    | id n => rw [eval, Category.comp_id]; exact hs
    | unit n => exact (hs.consState h.one).mono (Nat.le_add_left _ _)
    | counit n => exact hs.counitHead
    | mul n => exact hs.mulHead h
    | comul n => exact hs.comulHead
    | swap k => exact hs.swapAt k
    | comp v w hv hw => rw [eval, ← Category.assoc]; exact hw (hv hs)
  | involution n => exact hs.mapHead h
  | crosscap n => exact (hs.consState h.crosscap).mono (Nat.le_add_left _ _)
  | comp _ _ hv hw => rw [← Category.assoc]; exact hw (hv hs)

/-- A composite from the power `0` is made of components. -/
theorem IsCrosscapHom.isGradedNormal_zero (h : IsStateGrading φ θ M) {n : ℕ}
    {x : tensorPow A 0 ⟶ tensorPow A n} (hx : IsCrosscapHom φ θ x) : IsGradedNormal φ M 0 x := by
  rw [← Category.id_comp x]
  refine hx.isGradedNormal h ⟨0, _root_.id, Fin.elim0, Fin.elim0, Fin.elim0, Nat.zero_le _,
    fun c ↦ c.elim0, ?_⟩
  rw [comulMap_id]
  exact ((Category.id_comp _).trans (Category.id_comp _)).symm

/-- The states of the types, of any degree, form a grading. -/
theorem isStateGrading_labels (h : IsCrosscap φ θ) :
    IsStateGrading φ θ fun _ t ↦ ∃ a : CrosscapLabel, t = CrosscapLabel.state θ a where
  involutive := h.involutive
  one := ⟨.orientable 0, rfl⟩
  crosscap := ⟨.nonorientable 0, rfl⟩
  mul := by
    rintro _ _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨b * a, (CrosscapLabel.state_mul h b a).symm⟩
  fixed := by
    rintro _ _ ⟨a, rfl⟩
    exact CrosscapLabel.state_fixed h a
  handle a b := by
    obtain ⟨H, -, ht⟩ := exists_comul_twist_mul h a b
    exact ⟨_, ⟨H, rfl⟩, ht⟩

/-- Every composite from the power `0` is a normal state. -/
theorem IsCrosscapHom.exists_normalState (h : IsCrosscap φ θ) {n : ℕ}
    {x : tensorPow A 0 ⟶ tensorPow A n} (hx : IsCrosscapHom φ θ x) : IsNormal φ θ x := by
  obtain ⟨r, f, s, d, e, -, hs, rfl⟩ := hx.isGradedNormal_zero (isStateGrading_labels h)
  choose m hm using hs
  obtain rfl : s = CrosscapLabel.state θ ∘ m := funext hm
  exact ⟨r, f, m, e, rfl⟩

end Canon.FrobeniusWord
