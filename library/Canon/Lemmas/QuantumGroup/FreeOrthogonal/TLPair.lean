import Canon.Lemmas.QuantumGroup.FreeOrthogonal.CupCap
import Mathlib.LinearAlgebra.Span.Defs

/-!
# The Temperley–Lieb operators of a pair of cup data

`TLPair D D' x y` says that `x` and `y` come from the same linear combination of Temperley–Lieb
expressions, evaluated at the two cup data.  We prove the normal form of insertions after
contractions, and that equal parameters make the relation the graph of a bijection between the
Temperley–Lieb operators of `D` and those of `D'`.
-/

namespace FreeOrth

open Matrix CupData

variable {n n' k l m j : ℕ}

/-- Pairs of operators given by one Temperley–Lieb expression evaluated at two cup data. -/
inductive TLPair (D : CupData n) (D' : CupData n') :
    {k l : ℕ} → TMat n k l → TMat n' k l → Prop
  | one (k : ℕ) : TLPair D D' (1 : TMat n k k) (1 : TMat n' k k)
  | cup : TLPair D D' D.cupVec D'.cupVec
  | adjoint {k l : ℕ} {x : TMat n k l} {y : TMat n' k l} :
      TLPair D D' x y → TLPair D D' xᴴ yᴴ
  | comp {k l m : ℕ} {x : TMat n k l} {y : TMat n' k l} {x' : TMat n l m} {y' : TMat n' l m} :
      TLPair D D' x' y' → TLPair D D' x y → TLPair D D' (x' * x) (y' * y)
  | tensor {k l k' l' : ℕ} {x : TMat n k l} {y : TMat n' k l} {x' : TMat n k' l'}
      {y' : TMat n' k' l'} :
      TLPair D D' x y → TLPair D D' x' y' → TLPair D D' (tens x x') (tens y y')
  | cast {k l k' l' : ℕ} (h : k = k') (h' : l = l') {x : TMat n k l} {y : TMat n' k l} :
      TLPair D D' x y → TLPair D D' (castM h h' x) (castM h h' y)
  | zero (k l : ℕ) : TLPair D D' (0 : TMat n k l) (0 : TMat n' k l)
  | add {k l : ℕ} {x x' : TMat n k l} {y y' : TMat n' k l} :
      TLPair D D' x y → TLPair D D' x' y' → TLPair D D' (x + x') (y + y')
  | smul {k l : ℕ} (z : ℂ) {x : TMat n k l} {y : TMat n' k l} :
      TLPair D D' x y → TLPair D D' (z • x) (z • y)

/-- The Temperley–Lieb operators of one cup datum, from `k` to `l` factors. -/
def TL (D : CupData n) (k l : ℕ) : Submodule ℂ (TMat n k l) where
  carrier := {x | TLPair D D x x}
  add_mem' h h' := h.add h'
  zero_mem' := TLPair.zero k l
  smul_mem' z _ h := h.smul z

/-- A common chain of insertions at two cup data, starting with the identity on `j` factors. -/
inductive UpChain (D : CupData n) (D' : CupData n') (j : ℕ) :
    {k : ℕ} → TMat n j k → TMat n' j k → Prop
  | refl : UpChain D D' j (1 : TMat n j j) (1 : TMat n' j j)
  | step {k : ℕ} (i : Fin (k + 1)) {u : TMat n j k} {u' : TMat n' j k} :
      UpChain D D' j u u' → UpChain D D' j (D.cupAt i * u) (D'.cupAt i * u')

/-- One chain of insertions after one chain of contractions, up to a scalar. -/
def NFGen (D : CupData n) (D' : CupData n') (x : TMat n k l) (y : TMat n' k l) : Prop :=
  ∃ (j : ℕ) (z : ℂ) (u : TMat n j l) (u' : TMat n' j l) (v : TMat n j k) (v' : TMat n' j k),
    UpChain D D' j u u' ∧ UpChain D D' j v v' ∧ x = z • (u * vᴴ) ∧ y = z • (u' * v'ᴴ)

/-- The span of the pairs in normal form. -/
def NF (D : CupData n) (D' : CupData n') (k l : ℕ) :
    Submodule ℂ (TMat n k l × TMat n' k l) :=
  Submodule.span ℂ {p | NFGen D D' p.1 p.2}

variable {D : CupData n} {D' : CupData n'}

namespace TLPair

/-- Both members of a pair are Temperley–Lieb operators. -/
theorem left_mem {x : TMat n k l} {y : TMat n' k l} (h : TLPair D D' x y) :
    x ∈ TL D k l := by
  change TLPair D D x x
  induction h with
  | one k => exact .one k
  | cup => exact .cup
  | adjoint _ ih => exact ih.adjoint
  | comp _ _ ih ih' => exact ih.comp ih'
  | tensor _ _ ih ih' => exact ih.tensor ih'
  | cast h h' _ ih => exact ih.cast h h'
  | zero k l => exact .zero k l
  | add _ _ ih ih' => exact ih.add ih'
  | smul z _ ih => exact ih.smul z

/-- The relation is symmetric in the two cup data. -/
theorem symm {x : TMat n k l} {y : TMat n' k l} (h : TLPair D D' x y) : TLPair D' D y x := by
  induction h with
  | one k => exact .one k
  | cup => exact .cup
  | adjoint _ ih => exact ih.adjoint
  | comp _ _ ih ih' => exact ih.comp ih'
  | tensor _ _ ih ih' => exact ih.tensor ih'
  | cast h h' _ ih => exact ih.cast h h'
  | zero k l => exact .zero k l
  | add _ _ ih ih' => exact ih.add ih'
  | smul z _ ih => exact ih.smul z

/-- The second member of a pair is a Temperley–Lieb operator of the second datum. -/
theorem right_mem {x : TMat n k l} {y : TMat n' k l} (h : TLPair D D' x y) :
    y ∈ TL D' k l :=
  h.symm.left_mem

/-- Every Temperley–Lieb operator has a partner at any other cup datum. -/
theorem exists_right (D' : CupData n') {x : TMat n k l} (hx : x ∈ TL D k l) :
    ∃ y, TLPair D D' x y := by
  change TLPair D D x x at hx
  suffices H : ∀ {k l : ℕ} {x x' : TMat n k l}, TLPair D D x x' → ∃ y, TLPair D D' x y from H hx
  intro k l x x' h
  induction h with
  | one k => exact ⟨_, .one k⟩
  | cup => exact ⟨_, .cup⟩
  | adjoint _ ih => obtain ⟨y, hy⟩ := ih; exact ⟨_, hy.adjoint⟩
  | comp _ _ ih ih' =>
    obtain ⟨y, hy⟩ := ih; obtain ⟨y', hy'⟩ := ih'; exact ⟨_, hy.comp hy'⟩
  | tensor _ _ ih ih' =>
    obtain ⟨y, hy⟩ := ih; obtain ⟨y', hy'⟩ := ih'; exact ⟨_, hy.tensor hy'⟩
  | cast h h' _ ih => obtain ⟨y, hy⟩ := ih; exact ⟨_, hy.cast h h'⟩
  | zero k l => exact ⟨_, .zero k l⟩
  | add _ _ ih ih' =>
    obtain ⟨y, hy⟩ := ih; obtain ⟨y', hy'⟩ := ih'; exact ⟨_, hy.add hy'⟩
  | smul z _ ih => obtain ⟨y, hy⟩ := ih; exact ⟨_, hy.smul z⟩

/-- An insertion is a pair. -/
theorem cupAt (i : Fin (k + 1)) : TLPair D D' (D.cupAt i) (D'.cupAt i) := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨m, rfl⟩ : ∃ m, k = i + m := ⟨k - i, by omega⟩
  have key : ∀ {n : ℕ} (E : CupData n),
      tens (tens (1 : TMat n i i) (E.cupAt (0 : Fin 1))) (1 : TMat n m m) =
        castM rfl (Nat.add_right_comm i m 2) (E.cupAt (⟨i, hi⟩ : Fin (i + m + 1))) := by
    intro n E
    have h := E.one_tens_cupAt (m := i) (0 : Fin 1)
    rw [castM_rfl] at h
    rw [h]
    have h' := E.cupAt_tens_one (m := m) (⟨i, by omega⟩ : Fin (i + 1))
    simpa using h'
  have hp : TLPair D D' (tens (tens (1 : TMat n i i) (D.cupAt (0 : Fin 1))) (1 : TMat n m m))
      (tens (tens (1 : TMat n' i i) (D'.cupAt (0 : Fin 1))) (1 : TMat n' m m)) := by
    rw [D.cupAt_zero, D'.cupAt_zero]
    exact ((TLPair.one i).tensor .cup).tensor (.one m)
  rw [key D, key D'] at hp
  simpa using hp.cast rfl (Nat.add_right_comm i m 2).symm

end TLPair

/-- An insertion is a Temperley–Lieb operator. -/
theorem cupAt_mem_TL (D : CupData n) (i : Fin (k + 1)) : D.cupAt i ∈ TL D k (k + 2) :=
  TLPair.cupAt i

namespace UpChain

/-- A chain only adds factors, two at a time. -/
theorem le {u : TMat n j k} {u' : TMat n' j k} (h : UpChain D D' j u u') : j ≤ k := by
  induction h with
  | refl => exact le_rfl
  | step _ _ ih => omega

/-- Chains compose. -/
theorem comp {u : TMat n j k} {u' : TMat n' j k} {w : TMat n k l} {w' : TMat n' k l}
    (h : UpChain D D' k w w') (h' : UpChain D D' j u u') :
    UpChain D D' j (w * u) (w' * u') := by
  induction h with
  | refl => simpa using h'
  | step i _ ih => rw [Matrix.mul_assoc, Matrix.mul_assoc]; exact ih.step i

/-- Transport of a chain. -/
theorem cast {j' k' : ℕ} (hj : j = j') (hk : k = k') {u : TMat n j k} {u' : TMat n' j k}
    (h : UpChain D D' j u u') : UpChain D D' j' (castM hj hk u) (castM hj hk u') := by
  subst hj hk; exact h

/-- A single insertion is a chain. -/
theorem single (i : Fin (k + 1)) : UpChain D D' k (D.cupAt i) (D'.cupAt i) := by
  have h := (UpChain.refl (D := D) (D' := D') (j := k)).step i
  rwa [Matrix.mul_one, Matrix.mul_one] at h

/-- A chain tensored with an identity on the right. -/
theorem tens_one {u : TMat n j k} {u' : TMat n' j k} (h : UpChain D D' j u u') (m : ℕ) :
    UpChain D D' (j + m) (tens u (1 : TMat n m m)) (tens u' (1 : TMat n' m m)) := by
  induction h with
  | refl => simpa using UpChain.refl
  | step i _ ih =>
    rename_i q w w' hw
    have e : ∀ {n : ℕ} (E : CupData n) (w : TMat n j q),
        tens (E.cupAt i * w) (1 : TMat n m m) =
          castM rfl (Nat.add_right_comm q m 2)
            (E.cupAt (⟨i, by omega⟩ : Fin (q + m + 1)) * tens w (1 : TMat n m m)) := by
      intro n E w
      rw [castM_mul rfl rfl, castM_rfl _ _ (tens w (1 : TMat n m m)), ← E.cupAt_tens_one i,
        tens_mul, Matrix.one_mul]
    rw [e D w, e D' w']
    exact (ih.step _).cast rfl _

/-- A chain tensored with an identity on the left. -/
theorem one_tens {u : TMat n j k} {u' : TMat n' j k} (h : UpChain D D' j u u') (m : ℕ) :
    UpChain D D' (m + j) (tens (1 : TMat n m m) u) (tens (1 : TMat n' m m) u') := by
  induction h with
  | refl => simpa using UpChain.refl
  | step i _ ih =>
    rename_i q w w' hw
    have e : ∀ {n : ℕ} (E : CupData n) (w : TMat n j q),
        tens (1 : TMat n m m) (E.cupAt i * w) =
          castM rfl (Nat.add_assoc m q 2)
            (E.cupAt (⟨m + i, by omega⟩ : Fin (m + q + 1)) * tens (1 : TMat n m m) w) := by
      intro n E w
      rw [castM_mul rfl rfl, castM_rfl _ _ (tens (1 : TMat n m m) w), ← E.one_tens_cupAt i,
        tens_mul, Matrix.one_mul]
    rw [e D w, e D' w']
    exact (ih.step _).cast rfl _

/-- Chains tensor. -/
theorem tensor {j' k' : ℕ} {u : TMat n j k} {u' : TMat n' j k} {w : TMat n j' k'}
    {w' : TMat n' j' k'} (h : UpChain D D' j u u') (h' : UpChain D D' j' w w') :
    UpChain D D' (j + j') (tens u w) (tens u' w') := by
  have := (h.tens_one k').comp (h'.one_tens j)
  rwa [tens_mul, tens_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul]
    at this

end UpChain

namespace NFGen

/-- An insertion after a normal form. -/
theorem cupAt_mul {x : TMat n k l} {y : TMat n' k l} (h : NFGen D D' x y) (i : Fin (l + 1)) :
    NFGen D D' (D.cupAt i * x) (D'.cupAt i * y) := by
  obtain ⟨j, z, u, u', v, v', hu, hv, rfl, rfl⟩ := h
  exact ⟨j, z, _, _, v, v', hu.step i, hv,
    by rw [Matrix.mul_smul, Matrix.mul_assoc], by rw [Matrix.mul_smul, Matrix.mul_assoc]⟩

/-- A chain is a normal form. -/
theorem of_chain {u : TMat n k l} {u' : TMat n' k l} (h : UpChain D D' k u u') :
    NFGen D D' u u' :=
  ⟨k, 1, u, u', 1, 1, h, .refl, by simp, by simp⟩

/-- A contraction after a chain of insertions is a normal form, with the same scalar at both
cup data when their parameters agree. -/
theorem capAt_chain (hβ : D.beta = D'.beta) {u : TMat n j k} {u' : TMat n' j k}
    (h : UpChain D D' j u u') (p : ℕ) (hk : k = p + 2) (i : Fin (p + 1)) :
    NFGen D D' ((D.cupAt i)ᴴ * castM rfl hk u) ((D'.cupAt i)ᴴ * castM rfl hk u') := by
  induction h generalizing p with
  | refl =>
    subst hk
    exact ⟨p, 1, 1, 1, _, _, .refl, UpChain.single i, by simp, by simp⟩
  | step q hw ih =>
    rename_i r w w'
    obtain rfl : r = p := by omega
    simp only [castM_rfl]
    by_cases h₀ : (i : ℕ) = q
    · obtain rfl := Fin.ext h₀
      rw [D.capAt_cupAt_self, D'.capAt_cupAt_self]
      exact of_chain hw |> fun h => by
        obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := h
        exact ⟨j, 1, w, w', 1, 1, hw, .refl, by simp, by simp⟩
    by_cases h₁ : (i : ℕ) = q + 1
    · rw [D.capAt_cupAt_left i q h₁, D'.capAt_cupAt_left i q h₁, ← hβ]
      exact ⟨j, D.beta, w, w', 1, 1, hw, .refl, by simp, by simp⟩
    by_cases h₂ : (q : ℕ) = i + 1
    · rw [D.capAt_cupAt_right i q h₂, D'.capAt_cupAt_right i q h₂, ← hβ]
      exact ⟨j, D.beta, w, w', 1, 1, hw, .refl, by simp, by simp⟩
    have hr : 2 ≤ r := by have := q.isLt; have := i.isLt; omega
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
    by_cases h₃ : (q : ℕ) + 2 ≤ i
    · have hi' := i.isLt
      rw [D.capAt_cupAt_far_right i q ⟨(i : ℕ) - 2, by omega⟩ ⟨q, by omega⟩ h₃ (by simp; omega)
          rfl,
        D'.capAt_cupAt_far_right i q ⟨(i : ℕ) - 2, by omega⟩ ⟨q, by omega⟩ h₃ (by simp; omega)
          rfl]
      exact (ih s rfl _).cupAt_mul _
    · have hq' := q.isLt
      rw [D.capAt_cupAt_far_left i q ⟨i, by omega⟩ ⟨(q : ℕ) - 2, by omega⟩ (by omega) rfl
          (by simp; omega),
        D'.capAt_cupAt_far_left i q ⟨i, by omega⟩ ⟨(q : ℕ) - 2, by omega⟩ (by omega) rfl
          (by simp; omega)]
      exact (ih s rfl _).cupAt_mul _

/-- A contraction after a normal form. -/
theorem capAt_mul (hβ : D.beta = D'.beta) {x : TMat n k (l + 2)} {y : TMat n' k (l + 2)}
    (h : NFGen D D' x y) (i : Fin (l + 1)) :
    NFGen D D' ((D.cupAt i)ᴴ * x) ((D'.cupAt i)ᴴ * y) := by
  obtain ⟨j, z, u, u', v, v', hu, hv, rfl, rfl⟩ := h
  obtain ⟨j₁, z₁, u₁, u₁', v₁, v₁', hu₁, hv₁, e, e'⟩ := capAt_chain hβ hu l rfl i
  rw [castM_rfl] at e e'
  refine ⟨j₁, z * z₁, u₁, u₁', v * v₁, v' * v₁', hu₁, hv.comp hv₁, ?_, ?_⟩
  · rw [Matrix.mul_smul, ← Matrix.mul_assoc, e, Matrix.smul_mul, smul_smul,
      conjTranspose_mul, Matrix.mul_assoc]
  · rw [Matrix.mul_smul, ← Matrix.mul_assoc, e', Matrix.smul_mul, smul_smul,
      conjTranspose_mul, Matrix.mul_assoc]

/-- A product of two normal forms is a normal form. -/
theorem mul (hβ : D.beta = D'.beta) {x : TMat n l m} {y : TMat n' l m} {x' : TMat n k l}
    {y' : TMat n' k l} (h : NFGen D D' x y) (h' : NFGen D D' x' y') :
    NFGen D D' (x * x') (y * y') := by
  obtain ⟨j, z, u, u', v, v', hu, hv, rfl, rfl⟩ := h
  have hcaps : ∀ {p : ℕ} {w : TMat n j p} {w' : TMat n' j p} {a : TMat n k p} {b : TMat n' k p},
      UpChain D D' j w w' → NFGen D D' a b → NFGen D D' (wᴴ * a) (w'ᴴ * b) := by
    intro p w w' a b hw
    induction hw with
    | refl => intro ha; simpa using ha
    | step q _ ih =>
      intro ha
      rw [conjTranspose_mul, conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      exact ih (ha.capAt_mul hβ q)
  obtain ⟨j₁, z₁, u₁, u₁', v₁, v₁', hu₁, hv₁, e, e'⟩ := hcaps hv h'
  refine ⟨j₁, z * z₁, u * u₁, u' * u₁', v₁, v₁', hu.comp hu₁, hv₁, ?_, ?_⟩
  · rw [Matrix.smul_mul, Matrix.mul_assoc, e, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  · rw [Matrix.smul_mul, Matrix.mul_assoc, e', Matrix.mul_smul, smul_smul, Matrix.mul_assoc]

end NFGen

namespace NF

/-- A generator of the span. -/
theorem of_gen {x : TMat n k l} {y : TMat n' k l} (h : NFGen D D' x y) :
    (x, y) ∈ NF D D' k l :=
  Submodule.subset_span h

/-- The span is closed under composition. -/
theorem mul (hβ : D.beta = D'.beta) {x : TMat n l m} {y : TMat n' l m} {x' : TMat n k l}
    {y' : TMat n' k l} (h : (x, y) ∈ NF D D' l m) (h' : (x', y') ∈ NF D D' k l) :
    (x * x', y * y') ∈ NF D D' k m := by
  suffices H : ∀ a ∈ NF D D' l m, ∀ b ∈ NF D D' k l, (a.1 * b.1, a.2 * b.2) ∈ NF D D' k m from
    H (x, y) h (x', y') h'
  intro a ha
  induction ha using Submodule.span_induction with
  | mem a ha =>
    intro b hb
    induction hb using Submodule.span_induction with
    | mem b hb => exact of_gen (ha.mul hβ hb)
    | zero => simp [← Prod.zero_eq_mk]
    | add b c _ _ hb hc => simpa [Matrix.mul_add] using add_mem hb hc
    | smul r b _ hb => simpa [Matrix.mul_smul] using Submodule.smul_mem _ r hb
  | zero => intro b _; simp [← Prod.zero_eq_mk]
  | add a c _ _ ha hc => intro b hb; simpa [Matrix.add_mul] using add_mem (ha b hb) (hc b hb)
  | smul r a _ ha => intro b hb; simpa [Matrix.smul_mul] using Submodule.smul_mem _ r (ha b hb)

/-- The span is closed under adjoints. -/
theorem adjoint {x : TMat n k l} {y : TMat n' k l} (h : (x, y) ∈ NF D D' k l) :
    (xᴴ, yᴴ) ∈ NF D D' l k := by
  suffices H : ∀ a ∈ NF D D' k l, (a.1ᴴ, a.2ᴴ) ∈ NF D D' l k from H (x, y) h
  intro a ha
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨j, z, u, u', v, v', hu, hv, e, e'⟩ := ha
    exact of_gen ⟨j, star z, v, v', u, u', hv, hu, by simp [e], by simp [e']⟩
  | zero => simp [← Prod.zero_eq_mk]
  | add a c _ _ ha hc => simpa using add_mem ha hc
  | smul r a _ ha => simpa using Submodule.smul_mem _ (star r) ha

/-- The span is closed under tensor products. -/
theorem tensor {k' l' : ℕ} {x : TMat n k l} {y : TMat n' k l} {x' : TMat n k' l'}
    {y' : TMat n' k' l'} (h : (x, y) ∈ NF D D' k l) (h' : (x', y') ∈ NF D D' k' l') :
    (tens x x', tens y y') ∈ NF D D' (k + k') (l + l') := by
  suffices H : ∀ a ∈ NF D D' k l, ∀ b ∈ NF D D' k' l',
      (tens a.1 b.1, tens a.2 b.2) ∈ NF D D' (k + k') (l + l') from H (x, y) h (x', y') h'
  intro a ha
  induction ha using Submodule.span_induction with
  | mem a ha =>
    intro b hb
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨j, z, u, u', v, v', hu, hv, e, e'⟩ := ha
      obtain ⟨j₁, z₁, w, w', s, s', hw, hs, f, f'⟩ := hb
      refine of_gen ⟨j + j₁, z * z₁, tens u w, tens u' w', tens v s, tens v' s',
        hu.tensor hw, hv.tensor hs, ?_, ?_⟩
      · simp only [e, f, tens_smul_left, tens_smul_right, tens_conjTranspose, tens_mul,
          smul_smul, mul_comm z]
      · simp only [e', f', tens_smul_left, tens_smul_right, tens_conjTranspose, tens_mul,
          smul_smul, mul_comm z]
    | zero => simp [← Prod.zero_eq_mk]
    | add b c _ _ hb hc => simpa [tens_add_right] using add_mem hb hc
    | smul r b _ hb => simpa [tens_smul_right] using Submodule.smul_mem _ r hb
  | zero => intro b _; simp [← Prod.zero_eq_mk]
  | add a c _ _ ha hc => intro b hb; simpa [tens_add_left] using add_mem (ha b hb) (hc b hb)
  | smul r a _ ha => intro b hb; simpa [tens_smul_left] using Submodule.smul_mem _ r (ha b hb)

end NF

/-- Every pair is in the span of the normal forms. -/
theorem TLPair.mem_NF (hβ : D.beta = D'.beta) {x : TMat n k l} {y : TMat n' k l}
    (h : TLPair D D' x y) : (x, y) ∈ NF D D' k l := by
  induction h with
  | one k => exact NF.of_gen (NFGen.of_chain .refl)
  | cup =>
    rw [← D.cupAt_zero, ← D'.cupAt_zero]
    exact NF.of_gen (NFGen.of_chain (UpChain.single _))
  | adjoint _ ih => exact NF.adjoint ih
  | comp _ _ ih ih' => exact NF.mul hβ ih ih'
  | tensor _ _ ih ih' => exact NF.tensor ih ih'
  | cast h h' _ ih => subst h h'; exact ih
  | zero k l => exact zero_mem _
  | add _ _ ih ih' => exact add_mem ih ih'
  | smul z _ ih => exact Submodule.smul_mem _ z ih

/-- A Temperley–Lieb expression without free ends has the same value at both cup data. -/
theorem TLPair.eq_scalar (hβ : D.beta = D'.beta) {x : TMat n 0 0} {y : TMat n' 0 0}
    (h : TLPair D D' x y) : ∃ z : ℂ, x = z • 1 ∧ y = z • 1 := by
  have h₀ : ∀ {u : TMat n 0 0} {u' : TMat n' 0 0}, UpChain D D' 0 u u' → u = 1 ∧ u' = 1 := by
    suffices H : ∀ {q : ℕ} {u : TMat n 0 q} {u' : TMat n' 0 q}, UpChain D D' 0 u u' →
        ∀ hq : q = 0, castM rfl hq u = 1 ∧ castM rfl hq u' = 1 from fun {u u'} hu => by
      simpa using H hu rfl
    intro q u u' hu
    cases hu with
    | refl => intro hq; simp
    | step i _ => intro hq; omega
  suffices H : ∀ a ∈ NF D D' 0 0, ∃ z : ℂ, a.1 = z • 1 ∧ a.2 = z • 1 from H (x, y) (h.mem_NF hβ)
  intro a ha
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨j, z, u, u', v, v', hu, hv, e, e'⟩ := ha
    obtain rfl : j = 0 := Nat.le_zero.mp hu.le
    obtain ⟨rfl, rfl⟩ := h₀ hu
    obtain ⟨rfl, rfl⟩ := h₀ hv
    exact ⟨z, by simp [e], by simp [e']⟩
  | zero => exact ⟨0, by simp, by simp⟩
  | add a c _ _ ha hc =>
    obtain ⟨z, e, e'⟩ := ha; obtain ⟨w, f, f'⟩ := hc
    exact ⟨z + w, by simp [e, f, add_smul], by simp [e', f', add_smul]⟩
  | smul r a _ ha =>
    obtain ⟨z, e, e'⟩ := ha
    exact ⟨r * z, by simp [e, smul_smul], by simp [e', smul_smul]⟩

end FreeOrth
