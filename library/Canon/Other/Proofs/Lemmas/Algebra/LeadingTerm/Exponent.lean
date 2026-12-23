import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Monoid.WithTop
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.LinearCombination

/-!
# Leading exponents on a noncommutative algebra

A leading exponent is an additive valuation of an algebra over a field with values in an ordered
commutative group whose leading parts are lines. Two non-zero elements commute in leading parts up
to a scalar, multiplicative in each argument. Elements told apart by these scalars against fixed
partners are independent over the centre, and the cubic relation `c²e - (q + q⁻¹) cec + ec² = a e`
with `c` of positive exponent makes the scalar `q` or `q⁻¹`.

## Main results

* `Canon.IsLeadingExponent.linearIndependent_center_powers`
* `Canon.IsLeadingExponent.linearIndependent_of_sub_notMem`
-/

noncomputable section

open Finset

namespace Canon

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ]
variable {k A : Type*} [Field k] [Ring A] [Algebra k A]

variable (k) in
/-- A valuation, additive on products, with one-dimensional leading parts. -/
structure IsLeadingExponent (ν : A → WithBot Γ) : Prop where
  eq_bot_iff : ∀ a, ν a = ⊥ ↔ a = 0
  add_le : ∀ a b, ν (a + b) ≤ max (ν a) (ν b)
  map_smul : ∀ c : k, c ≠ 0 → ∀ a, ν (c • a) = ν a
  map_mul : ∀ a b, ν (a * b) = ν a + ν b
  exists_smul_sub_lt : ∀ a b, a ≠ 0 → ν a = ν b → ∃ c : k, ν (b - c • a) < ν a

/-- Two elements commute in leading parts up to the scalar `u`. -/
def IsSkew (ν : A → WithBot Γ) (x d : A) (u : k) : Prop :=
  ν (x * d - u • (d * x)) < ν (d * x)

namespace IsLeadingExponent

variable {ν : A → WithBot Γ} (h : IsLeadingExponent k ν)

include h

/-- The exponent of zero is `⊥`. -/
lemma map_zero : ν 0 = ⊥ := (h.eq_bot_iff 0).2 rfl

/-- A non-zero element has an exponent. -/
lemma ne_bot {a : A} (ha : a ≠ 0) : ν a ≠ ⊥ := fun e => ha ((h.eq_bot_iff a).1 e)

/-- A scalar multiple has at most the exponent. -/
lemma smul_le (c : k) (a : A) : ν (c • a) ≤ ν a := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [h.map_zero]
  · rw [h.map_smul c hc]

/-- A sign does not change the exponent. -/
lemma map_neg (a : A) : ν (-a) = ν a := by
  rw [← neg_one_smul k a, h.map_smul _ (neg_ne_zero.2 one_ne_zero)]

/-- A difference has at most the larger exponent. -/
lemma sub_le (a b : A) : ν (a - b) ≤ max (ν a) (ν b) := by
  rw [sub_eq_add_neg, ← h.map_neg b]
  exact h.add_le _ _

/-- A product of non-zero elements is not zero. -/
lemma mul_ne_zero {a b : A} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := fun e => by
  have := h.map_mul a b
  rw [e, h.map_zero, eq_comm, WithBot.add_eq_bot] at this
  exact this.elim (h.ne_bot ha) (h.ne_bot hb)

/-- A finite sum of non-zero elements with distinct exponents is not zero. -/
theorem sum_ne_zero {ι : Type*} {s : Finset ι} {f : ι → A} (hs : s.Nonempty)
    (hf : ∀ i ∈ s, f i ≠ 0) (hinj : Set.InjOn (fun i => ν (f i)) s) : ∑ i ∈ s, f i ≠ 0 := by
  classical
  intro h0
  obtain ⟨i, hi, hmax⟩ := s.exists_max_image (fun i => ν (f i)) hs
  have hlt : ∀ t ⊆ s.erase i, ν (∑ j ∈ t, f j) < ν (f i) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      rw [sum_empty, h.map_zero]
      exact bot_lt_iff_ne_bot.2 (h.ne_bot (hf i hi))
    | insert j t hj ih =>
      intro ht
      rw [insert_subset_iff, mem_erase] at ht
      rw [sum_insert hj]
      exact (h.add_le _ _).trans_lt (max_lt (lt_of_le_of_ne (hmax j ht.1.2)
        fun e => ht.1.1 (hinj (mem_coe.2 ht.1.2) (mem_coe.2 hi) e)) (ih ht.2))
  have := hlt _ subset_rfl
  rw [← add_sum_erase _ _ hi, add_eq_zero_iff_neg_eq] at h0
  rw [← h0, h.map_neg] at this
  exact lt_irrefl _ this

/-- Two non-zero elements commute in leading parts up to a scalar. -/
theorem exists_isSkew {x d : A} (hx : x ≠ 0) (hd : d ≠ 0) : ∃ u : k, IsSkew ν x d u :=
  h.exists_smul_sub_lt (d * x) (x * d) (h.mul_ne_zero hd hx)
    (by rw [h.map_mul, h.map_mul, add_comm])

/-- The scalar of a pair is unique. -/
theorem isSkew_unique {x d : A} {u u' : k} (hu : IsSkew ν x d u) (hu' : IsSkew ν x d u') :
    u = u' := by
  by_contra hne
  refine lt_irrefl (ν (d * x)) ?_
  calc ν (d * x) = ν ((x * d - u' • (d * x)) - (x * d - u • (d * x))) := by
        rw [← h.map_smul (u - u') (sub_ne_zero.2 hne) (d * x), sub_smul]
        congr 1
        abel
    _ < ν (d * x) := (h.sub_le _ _).trans_lt (max_lt hu' hu)

/-- Elements that commute have scalar one. -/
theorem isSkew_one_of_commute {x d : A} (hx : x ≠ 0) (hd : d ≠ 0) (hc : x * d = d * x) :
    IsSkew ν x d (1 : k) := by
  rw [IsSkew, hc, one_smul, sub_self, h.map_zero]
  exact bot_lt_iff_ne_bot.2 (h.ne_bot (h.mul_ne_zero hd hx))

/-- Elements with exponents incongruent modulo a group containing the exponents of a commutative
ring of scalars are independent over it. -/
theorem linearIndependent_of_sub_notMem {C : Type*} [CommRing C] [Algebra C A] {H : AddSubgroup Γ}
    (hC : ∀ x : C, x ≠ 0 → ∃ g ∈ H, ν (algebraMap C A x) = (g : WithBot Γ)) {ι : Type*}
    (v : ι → A) (g : ι → Γ) (hv : ∀ i, ν (v i) = (g i : WithBot Γ))
    (hinj : ∀ i j, g i - g j ∈ H → i = j) : LinearIndependent C v := by
  classical
  rw [linearIndependent_iff']
  intro s a ha i hi
  by_contra hai
  have hval : ∀ j ∈ s.filter (a · ≠ 0),
      ∃ t ∈ H, ν (a j • v j) = ((t + g j : Γ) : WithBot Γ) := fun j hj => by
    obtain ⟨t, ht, e⟩ := hC _ (mem_filter.1 hj).2
    exact ⟨t, ht, by rw [Algebra.smul_def, h.map_mul, e, hv, WithBot.coe_add]⟩
  refine h.sum_ne_zero (s := s.filter (a · ≠ 0)) ⟨i, mem_filter.2 ⟨hi, hai⟩⟩ (fun j hj e => ?_)
    (fun x hx y hy hxy => ?_) (by
      rw [← ha]
      exact sum_filter_of_ne fun j _ hj e' => hj (by rw [e', zero_smul]))
  · obtain ⟨t, -, ht⟩ := hval j hj
    rw [e, h.map_zero] at ht
    exact WithBot.coe_ne_bot ht.symm
  · obtain ⟨t, ht, e⟩ := hval x hx
    obtain ⟨t', ht', e'⟩ := hval y hy
    refine hinj x y ?_
    have h1 : t + g x = t' + g y := WithBot.coe_inj.1 (e.symm.trans (hxy.trans e'))
    rw [show g x - g y = t' - t by rw [sub_eq_sub_iff_add_eq_add, add_comm, h1, add_comm]]
    exact sub_mem ht' ht

variable [IsOrderedAddMonoid Γ]

/-- The scalar is multiplicative. -/
theorem isSkew_mul {x y d : A} (hx : x ≠ 0) (hy : y ≠ 0) {u u' : k} (hu : IsSkew ν x d u)
    (hu' : IsSkew ν y d u') : IsSkew ν (x * y) d (u * u') := by
  have e : x * y * d - (u * u') • (d * (x * y)) =
      x * (y * d - u' • (d * y)) + u' • ((x * d - u • (d * x)) * y) := by
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, smul_smul, mul_assoc,
      mul_comm u' u]
    abel
  rw [IsSkew, e]
  refine (h.add_le _ _).trans_lt (max_lt ?_ ((h.smul_le _ _).trans_lt ?_))
  · rw [h.map_mul x, h.map_mul d, h.map_mul x y, add_left_comm (ν d)]
    refine WithBot.add_lt_add_left (h.ne_bot hx) ?_
    rw [← h.map_mul]
    exact hu'
  · rw [h.map_mul, ← mul_assoc d x y, h.map_mul (d * x)]
    exact WithBot.add_lt_add_right (h.ne_bot hy) hu

/-- The scalar of a product of a list. -/
theorem isSkew_list_prod [Nontrivial A] {d : A} (hd : d ≠ 0) (l : List (A × k))
    (hl : ∀ p ∈ l, p.1 ≠ 0 ∧ IsSkew ν p.1 d p.2) :
    (l.map Prod.fst).prod ≠ 0 ∧ IsSkew ν (l.map Prod.fst).prod d (l.map Prod.snd).prod := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil]
    exact ⟨one_ne_zero, h.isSkew_one_of_commute one_ne_zero hd (by rw [one_mul, mul_one])⟩
  | cons p l ih =>
    obtain ⟨h1, h2⟩ := hl p (List.mem_cons_self ..)
    obtain ⟨h3, h4⟩ := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons, List.prod_cons]
    exact ⟨h.mul_ne_zero h1 h3, h.isSkew_mul h1 h3 h2 h4⟩

/-- The scalar of a power. -/
theorem isSkew_pow [Nontrivial A] {x d : A} (hx : x ≠ 0) (hd : d ≠ 0) {u : k}
    (hu : IsSkew ν x d u) (n : ℕ) : x ^ n ≠ 0 ∧ IsSkew ν (x ^ n) d (u ^ n) := by
  simpa using h.isSkew_list_prod hd (List.replicate n (x, u))
    fun p hp => (List.mem_replicate.1 hp).2 ▸ ⟨hx, hu⟩

/-- Elements of one exponent have the same scalar. -/
theorem isSkew_congr {x y d : A} (hx : x ≠ 0) (hd : d ≠ 0) (hxy : ν x = ν y) {u : k}
    (hu : IsSkew ν x d u) : IsSkew ν y d u := by
  obtain ⟨c, hc⟩ := h.exists_smul_sub_lt x y hx hxy
  set r := y - c • x
  have hy : ν (d * y) = ν (d * x) := by rw [h.map_mul, h.map_mul, hxy]
  have e : y * d - u • (d * y) = c • (x * d - u • (d * x)) + (r * d - u • (d * r)) := by
    simp only [r, sub_mul, mul_sub, smul_sub, mul_smul_comm, smul_mul_assoc, smul_smul,
      mul_comm c u]
    abel
  rw [IsSkew, hy, e]
  refine (h.add_le _ _).trans_lt (max_lt ((h.smul_le _ _).trans_lt hu)
    ((h.sub_le _ _).trans_lt (max_lt ?_ ((h.smul_le _ _).trans_lt ?_))))
  · rw [h.map_mul, h.map_mul, add_comm]
    exact WithBot.add_lt_add_left (h.ne_bot hd) hc
  · rw [h.map_mul, h.map_mul]
    exact WithBot.add_lt_add_left (h.ne_bot hd) hc

/-- **The cubic relation.** An element of positive exponent in the cubic relation with parameter
`q` commutes in leading parts with its partner up to `q` or `q⁻¹`. -/
theorem eq_or_eq_inv_of_cubic {c e : A} {q : k} (hq : q ≠ 0) (he : e ≠ 0)
    (hc : ((0 : Γ) : WithBot Γ) < ν c) {a : k}
    (hrel : c * c * e - (q + q⁻¹) • (c * e * c) + e * c * c = a • e) {u : k}
    (hu : IsSkew ν c e u) : u = q ∨ u = q⁻¹ := by
  have hc0 : c ≠ 0 := fun e' => by simp [e', h.map_zero] at hc
  set Q := q + q⁻¹ with hQ
  set r := c * e - u • (e * c) with hr
  have key : (u * u - Q * u + 1) • (e * c * c) =
      a • e - (u - Q) • (r * c) - c * r := by
    rw [← hrel]
    simp only [hr, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, smul_smul,
      add_smul, sub_smul, one_smul, mul_assoc]
    abel
  have hP : u * u - Q * u + 1 = 0 := by
    by_contra hP
    refine lt_irrefl (ν (e * c * c)) ?_
    conv_lhs => rw [← h.map_smul _ hP (e * c * c), key]
    refine (h.sub_le _ _).trans_lt (max_lt ((h.sub_le _ _).trans_lt
      (max_lt ((h.smul_le _ _).trans_lt ?_) ((h.smul_le _ _).trans_lt ?_))) ?_)
    · rw [h.map_mul, h.map_mul]
      calc ν e = ν e + ((0 : Γ) : WithBot Γ) := by simp
        _ < ν e + ν c := WithBot.add_lt_add_left (h.ne_bot he) hc
        _ = ν e + ν c + ((0 : Γ) : WithBot Γ) := by simp
        _ < ν e + ν c + ν c :=
          WithBot.add_lt_add_left (fun e' => (WithBot.add_eq_bot.1 e').elim (h.ne_bot he)
            (h.ne_bot hc0)) hc
    · rw [h.map_mul r, h.map_mul (e * c)]
      exact WithBot.add_lt_add_right (h.ne_bot hc0) hu
    · rw [h.map_mul c r, h.map_mul (e * c), add_comm (ν c)]
      exact WithBot.add_lt_add_right (h.ne_bot hc0) hu
  have h2 : (u - q) * (u - q⁻¹) = 0 := by
    rw [← hP, hQ]
    linear_combination mul_inv_cancel₀ hq
  simpa [sub_eq_zero] using h2

/-- Elements told apart by their scalars against fixed partners are independent over the
centre. -/
theorem linearIndependent_center_of_isSkew {ι σ : Type*} (x : ι → A) (e : σ → A)
    (χ : ι → σ → k) (hx : ∀ i, x i ≠ 0) (he : ∀ j, e j ≠ 0)
    (hskew : ∀ i j, IsSkew ν (x i) (e j) (χ i j)) (hχ : Function.Injective χ) :
    LinearIndependent (Subring.center A) x := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  by_contra hgi
  have hne : ∀ j ∈ s.filter (g · ≠ 0), g j • x j ≠ 0 := fun j hj =>
    h.mul_ne_zero (fun e' => (mem_filter.1 hj).2 (Subtype.ext e')) (hx j)
  refine h.sum_ne_zero ⟨i, mem_filter.2 ⟨hi, hgi⟩⟩ hne
    (fun a ha b hb hab => hχ (funext fun j => ?_))
    (by
      rw [← hg]
      exact sum_filter_of_ne fun j _ hj e' => hj (by rw [e', zero_smul]))
  have hz : ∀ a ∈ s.filter (g · ≠ 0), IsSkew ν (g a • x a) (e j) (χ a j) := fun a ha => by
    have ha0 : (g a : A) ≠ 0 := fun e' => (mem_filter.1 ha).2 (Subtype.ext e')
    simpa [Subring.smul_def, smul_eq_mul] using h.isSkew_mul ha0 (hx a)
      (h.isSkew_one_of_commute ha0 (he j) ((Subring.mem_center_iff.1 (g a).2) (e j)).symm)
      (hskew a j)
  exact h.isSkew_unique (h.isSkew_congr (hne a ha) (he j) hab (hz a ha)) (hz b hb)

omit [IsOrderedAddMonoid Γ] in
/-- The scalar of the pair in the other order is the inverse. -/
theorem isSkew_symm {x d : A} {u : k} (hu : IsSkew ν x d u) :
    u ≠ 0 ∧ IsSkew ν d x u⁻¹ := by
  have hdx : ν (x * d) = ν (d * x) := by rw [h.map_mul, h.map_mul, add_comm]
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [IsSkew, zero_smul, sub_zero, hdx] at hu
    exact lt_irrefl _ hu
  refine ⟨hu0, ?_⟩
  rw [IsSkew, show d * x - u⁻¹ • (x * d) = (-u⁻¹) • (x * d - u • (d * x)) by
    rw [neg_smul, smul_sub, smul_smul, inv_mul_cancel₀ hu0, one_smul, neg_sub], hdx]
  exact (h.smul_le _ _).trans_lt hu

/-- **Independence of monomials over the centre.** Let pairwise commuting elements `c` of positive
exponent each be in the cubic relation with its own partner `e` and commute with the other
partners. Monomials in the `c` times monomials in the `e` are independent over the centre when
the exponents stay below the orders of the parameters. -/
theorem linearIndependent_center_powers [Nontrivial A] {K : ℕ} (c e : Fin K → A) (q a : Fin K → k)
    (n : Fin K → ℕ) (hc : ∀ i, ((0 : Γ) : WithBot Γ) < ν (c i)) (he : ∀ i, e i ≠ 0)
    (hq : ∀ i, q i ≠ 0) (hn : ∀ i, n i ≤ orderOf (q i))
    (hrel : ∀ i,
      c i * c i * e i - (q i + (q i)⁻¹) • (c i * e i * c i) + e i * c i * c i = a i • e i)
    (hcomm : ∀ i j, i ≠ j → c i * e j = e j * c i) (hcc : ∀ i j, c i * c j = c j * c i) :
    LinearIndependent (Subring.center A) fun αβ : (∀ i, Fin (n i)) × (∀ i, Fin (n i)) =>
      (List.ofFn fun i => c i ^ (αβ.1 i : ℕ)).prod *
        (List.ofFn fun i => e i ^ (αβ.2 i : ℕ)).prod := by
  have hc0 : ∀ i, c i ≠ 0 := fun i e' => by
    have := hc i
    simp [e', h.map_zero] at this
  choose u hu using fun i => h.exists_isSkew (hc0 i) (he i)
  choose v hv using fun i j => h.exists_isSkew (he i) (he j)
  let χ : Fin K → Fin K → k := fun i j => if i = j then u i else 1
  have hu' : ∀ i, u i ≠ 0 ∧ IsSkew ν (e i) (c i) (u i)⁻¹ := fun i =>
    h.isSkew_symm (hu i)
  have hχ : ∀ i j, IsSkew ν (c i) (e j) (χ i j) := fun i j => by
    by_cases hij : i = j
    · subst hij; simpa [χ] using hu i
    · simpa [χ, hij] using h.isSkew_one_of_commute (hc0 i) (he j) (hcomm i j hij)
  have hχ' : ∀ i j, IsSkew ν (e i) (c j) (χ i j)⁻¹ := fun i j => by
    by_cases hij : i = j
    · subst hij; simpa [χ] using (hu' i).2
    · simpa [χ, hij] using
        h.isSkew_one_of_commute (he i) (hc0 j) (hcomm j i (Ne.symm hij)).symm
  -- the scalar of a monomial against a fixed element
  have hmon : ∀ (x : Fin K → A) (d : A) (w : Fin K → k) (α : Fin K → ℕ), (∀ i, x i ≠ 0) → d ≠ 0 →
      (∀ i, IsSkew ν (x i) d (w i)) → (List.ofFn fun i => x i ^ α i).prod ≠ 0 ∧
        IsSkew ν (List.ofFn fun i => x i ^ α i).prod d (∏ i, w i ^ α i) :=
      fun x d w α hx hd hw => by
    have h1 := h.isSkew_list_prod hd (List.ofFn fun i => (x i ^ α i, w i ^ α i)) fun p hp => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
      exact h.isSkew_pow (hx i) hd (hw i) _
    simpa [List.map_ofFn, Function.comp_def, List.prod_ofFn] using h1
  have hne : ∀ (x : Fin K → A), (∀ i, x i ≠ 0) → ∀ α : Fin K → ℕ,
      (List.ofFn fun i => x i ^ α i).prod ≠ 0 := fun x hx α =>
    (hmon x 1 1 α hx one_ne_zero fun i =>
      h.isSkew_one_of_commute (hx i) one_ne_zero (by rw [one_mul, mul_one])).1
  refine h.linearIndependent_center_of_isSkew _ (Sum.elim c e)
    (fun αβ => Sum.elim (fun j => ((u j)⁻¹) ^ (αβ.2 j : ℕ))
      fun j => u j ^ (αβ.1 j : ℕ) * ∏ i, v i j ^ (αβ.2 i : ℕ))
    (fun αβ => h.mul_ne_zero (hne c hc0 _) (hne e he _)) (Sum.rec hc0 he) (fun αβ => ?_)
    fun αβ αβ' heq => ?_
  · rintro (j | j)
    · have h1 := (hmon c (c j) 1 (fun i => αβ.1 i) hc0 (hc0 j) fun i =>
        h.isSkew_one_of_commute (hc0 i) (hc0 j) (hcc i j)).2
      have h2 := (hmon e (c j) (fun i => (χ i j)⁻¹) (fun i => αβ.2 i) he (hc0 j)
        fun i => hχ' i j).2
      simpa [χ, ite_pow, prod_ite_eq', apply_ite Inv.inv] using
        h.isSkew_mul (hne c hc0 _) (hne e he _) h1 h2
    · have h1 := (hmon c (e j) (fun i => χ i j) (fun i => αβ.1 i) hc0 (he j) fun i => hχ i j).2
      have h2 := (hmon e (e j) (fun i => v i j) (fun i => αβ.2 i) he (he j) fun i => hv i j).2
      simpa [χ, ite_pow, prod_ite_eq'] using h.isSkew_mul (hne c hc0 _) (hne e he _) h1 h2
  have hi : ∀ i, n i ≤ orderOf (u i) ∧ n i ≤ orderOf (u i)⁻¹ := fun i => by
    have horder : orderOf (u i)⁻¹ = orderOf (u i) :=
      orderOf_eq_orderOf_iff.2 fun m => by rw [inv_pow, inv_eq_one]
    refine (fun hle => ⟨hle, horder ▸ hle⟩) ?_
    rcases h.eq_or_eq_inv_of_cubic (hq i) (he i) (hc i) (hrel i) (hu i) with e' | e' <;> rw [e']
    · exact hn i
    · exact (hn i).trans (le_of_eq (orderOf_eq_orderOf_iff.2 fun m => by rw [inv_pow, inv_eq_one]))
  have h2 : αβ.2 = αβ'.2 := funext fun i => Fin.ext
    (pow_injOn_Iio_orderOf ((αβ.2 i).isLt.trans_le (hi i).2) ((αβ'.2 i).isLt.trans_le (hi i).2)
      (congrFun heq (Sum.inl i)))
  have hv0 : ∀ i j, v i j ≠ 0 := fun i j => (h.isSkew_symm (hv i j)).1
  refine Prod.ext (funext fun i => Fin.ext
    (pow_injOn_Iio_orderOf ((αβ.1 i).isLt.trans_le (hi i).1) ((αβ'.1 i).isLt.trans_le (hi i).1)
      ?_)) h2
  have h3 := congrFun heq (Sum.inr i)
  simp only [Sum.elim_inr, h2] at h3
  exact mul_right_cancel₀ (prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (hv0 l i)) h3

end IsLeadingExponent

/-- When the cubic expression of `d` differs from `a • d` by something that commutes with `c`, the
commutator of `c` and `d` is in the exact cubic relation with `c`. -/
theorem cubic_commutator_of_commute {c d : A} {Q a : k}
    (h : Commute c (c * c * d - Q • (c * d * c) + d * c * c - a • d)) :
    c * c * (c * d - d * c) - Q • (c * (c * d - d * c) * c) + (c * d - d * c) * c * c =
      a • (c * d - d * c) := by
  have hW := h.eq
  rw [← sub_eq_zero] at hW ⊢
  refine Eq.trans ?_ hW
  simp only [mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub, mul_assoc]
  abel

end Canon
