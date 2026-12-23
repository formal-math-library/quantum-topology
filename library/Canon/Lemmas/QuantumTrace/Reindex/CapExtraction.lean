/-
The state matrix of two fans of corner arcs of two triangles, two arcs of which are joined
across a pair of sides, is injective.
-/
import Canon.Lemmas.QuantumTrace.Unique.FanValue

/-!
# The state matrix of two fans joined by one arc

Two fans of corner arcs are given, in two triangles: the arcs of the first fan leave the side
`l₁` of the first triangle, the arcs of the second fan the side `l₂` of the second one.  One arc
`i₁` of the first fan and one arc `i₂` of the second fan go to the sides `l₁ + 1` and `l₂ + 1`,
and they carry the same state `ε` there, which is summed over: this is what the State Sum
Property gives when these two sides are glued to each other and the two arcs are joined to one
arc.  The values of the pairs of fans, indexed by the states on the sides `l₁` and `l₂` and by
the other states, still form an injective matrix: a family of elements `X t₁ t₂` of a module
whose sums against the columns of this matrix vanish is zero
(`Skein.IsQuantumTrace.eq_zero_of_forall_sum_tmul_fanValue_tmul_fanValue`).

The value of a fan is `0`, or a unit multiple of the monomial whose exponents are the sums of
the states on the three sides (`Skein.IsQuantumTrace.fanValue_eq_zero`,
`Skein.IsQuantumTrace.exists_unit_fanValue`).  The state `ε` is the exponent of the joined arc
on the side `l₁ + 1`, so the two values of `ε` do not mix; for `ε = 1` the joined arc gives a
monomial for each of the four pairs of states of its two ends, and these are told apart by the
exponents on the sides `l₁` and `l₂`; for the other arcs the matrix is triangular.

## Main definitions

* `Skein.IsQuantumTrace.fanWeight l κ t s`: the sums of the states of a fan on the three sides.
* `Skein.IsQuantumTrace.fanRank κ i₀ t`: the height of the states `t` in the order for which
  the state matrix of a fan is triangular, the arc `i₀` being left out.

## Main results

* `Skein.ChekhovFock.eq_zero_of_sum_tmul_monomial_tmul_monomial_eq_zero`: extraction of a
  coefficient in the tensor product of a module with two Chekhov–Fock algebras.
* `Skein.IsQuantumTrace.eq_zero_of_forall_sum_tmul_fanValue_tmul_fanValue`: the state matrix of
  two fans joined by one arc is injective.
-/

open scoped TensorProduct

noncomputable section

namespace Skein

namespace ChekhovFock

variable {R : Type*} [CommRing R] {F₁ E₁ F₂ E₂ : Type*} [Fintype F₁] [Fintype F₂] (q : Rˣ)
  (side₁ : F₁ → Fin 3 → E₁) (side₂ : F₂ → Fin 3 → E₂)

/-- In the tensor product of a module with two Chekhov–Fock algebras, if a sum of tensors
`x i ⊗ (c i • monomial (k i) ⊗ c' i • monomial (k' i))` vanishes, the coefficients `c i₀` and
`c' i₀` are units, and for every other index with the exponents `k i₀` and `k' i₀` the element
`x i` or one of the two coefficients vanishes, then `x i₀ = 0`. -/
theorem eq_zero_of_sum_tmul_monomial_tmul_monomial_eq_zero {A : Type*} [AddCommGroup A]
    [Module R A] {ι : Type*} (s : Finset ι) (x : ι → A) (c c' : ι → R) (k : ι → E₁ → ℤ)
    (k' : ι → E₂ → ℤ)
    (h : ∑ i ∈ s, x i ⊗ₜ[R] ((c i • monomial (R := R) q side₁ (k i)) ⊗ₜ[R]
      (c' i • monomial (R := R) q side₂ (k' i))) = 0)
    {i₀ : ι} (hi₀ : i₀ ∈ s) (hc : IsUnit (c i₀)) (hc' : IsUnit (c' i₀))
    (hne : ∀ i ∈ s, i ≠ i₀ → k i = k i₀ → k' i = k' i₀ → x i = 0 ∨ c i = 0 ∨ c' i = 0) :
    x i₀ = 0 := by
  classical
  have h₁ : ∑ i ∈ s, (x i ⊗ₜ[R] (c i • monomial (R := R) q side₁ (k i))) ⊗ₜ[R]
      (c' i • monomial (R := R) q side₂ (k' i)) = 0 := by
    have h' := congrArg
      (TensorProduct.assoc R A (ChekhovFock R q side₁) (ChekhovFock R q side₂)).symm h
    rw [map_sum, map_zero] at h'
    simpa only [TensorProduct.assoc_symm_tmul] using h'
  have h₂ := sum_smul_eq_zero_of_sum_tmul_monomial_eq_zero q side₂ s
    (fun i => x i ⊗ₜ[R] (c i • monomial (R := R) q side₁ (k i))) c' k' h₁ (k' i₀)
  have h₃ : ∑ i ∈ s with k' i = k' i₀,
      (c' i • x i) ⊗ₜ[R] (c i • monomial (R := R) q side₁ (k i)) = 0 := by
    rw [← h₂]
    exact Finset.sum_congr rfl fun i _ => (TensorProduct.smul_tmul' _ _ _).symm
  have h₄ := sum_smul_eq_zero_of_sum_tmul_monomial_eq_zero q side₁ _ (fun i => c' i • x i) c k
    h₃ (k i₀)
  rw [Finset.sum_eq_single i₀] at h₄
  · exact hc'.smul_eq_zero.1 (hc.smul_eq_zero.1 h₄)
  · intro i hi hne'
    rw [Finset.mem_filter, Finset.mem_filter] at hi
    rcases hne i hi.1.1 hne' hi.2 hi.1.2 with h0 | h0 | h0
    · rw [h0, smul_zero, smul_zero]
    · rw [h0, zero_smul]
    · rw [h0, zero_smul, smul_zero]
  · intro hi
    exact (hi (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hi₀, rfl⟩, rfl⟩)).elim

end ChekhovFock

namespace IsQuantumTrace

/-! ### The exponents of a fan -/

section Weight

variable (l : Fin 3) {n : ℕ} (κ : Fin n → Bool)

/-- The sums of the states of a fan of corner arcs on the three sides of its triangle: the arc
`i` carries the state `t i` on the side `l`, and the state `s i` on the side `l + 1` if `κ i`
and on the side `l + 2` otherwise. -/
def fanWeight (t s : Fin n → ℤˣ) : Fin 3 → ℤ :=
  ∑ i : Fin n, if κ i then (Pi.single (l + 1) (s i : ℤ) + Pi.single l (t i : ℤ) : Fin 3 → ℤ)
    else Pi.single (l + 2 + 1) (t i : ℤ) + Pi.single (l + 2) (s i : ℤ)

/-- On the side `l` the states of a fan add up to the sum of the states `t`. -/
theorem fanWeight_self (t s : Fin n → ℤˣ) : fanWeight l κ t s l = ∑ i, (t i : ℤ) := by
  have h1 : l ≠ l + 1 := by revert l; decide
  have h2 : l = l + 2 + 1 := by revert l; decide
  have h3 : l ≠ l + 2 := by revert l; decide
  rw [fanWeight, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases κ i
  · simp only [Bool.false_eq_true, if_false, Pi.add_apply]
    rw [← h2, Pi.single_eq_same, Pi.single_eq_of_ne h3, add_zero]
  · simp only [if_true, Pi.add_apply]
    rw [Pi.single_eq_of_ne h1, Pi.single_eq_same, zero_add]

/-- On the side `l + 1` the states of a fan add up to the sum of the states `s` of the arcs
that go to this side. -/
theorem fanWeight_add_one (t s : Fin n → ℤˣ) :
    fanWeight l κ t s (l + 1) = ∑ i, if κ i then (s i : ℤ) else 0 := by
  have h1 : l + 1 ≠ l := by revert l; decide
  have h2 : l + 1 ≠ l + 2 + 1 := by revert l; decide
  have h3 : l + 1 ≠ l + 2 := by revert l; decide
  rw [fanWeight, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases κ i
  · simp only [Bool.false_eq_true, if_false, Pi.add_apply]
    rw [Pi.single_eq_of_ne h2, Pi.single_eq_of_ne h3, add_zero]
  · simp only [if_true, Pi.add_apply]
    rw [Pi.single_eq_same, Pi.single_eq_of_ne h1, add_zero]

/-- Two fans with the same sums of states on the three sides, whose states `s` agree except at
an arc `i₀` that goes to the side `l + 1`, have the same state `s` at this arc. -/
theorem eq_of_fanWeight_update_eq {i₀ : Fin n} (hκ : κ i₀ = true) {t t' s : Fin n → ℤˣ}
    {ε ε' : ℤˣ}
    (h : fanWeight l κ t' (Function.update s i₀ ε) = fanWeight l κ t (Function.update s i₀ ε')) :
    ε = ε' := by
  have h' := congrFun h (l + 1)
  rw [fanWeight_add_one, fanWeight_add_one, ← sub_eq_zero, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single i₀] at h'
  · rw [hκ, if_pos rfl, Function.update_self, Function.update_self, sub_eq_zero] at h'
    exact Units.ext h'
  · intro i _ hi
    rw [Function.update_of_ne hi, Function.update_of_ne hi, sub_self]
  · intro hi
    exact absurd (Finset.mem_univ i₀) hi

/-- Two fans with the same sums of states on the three sides, whose states `t` on the side `l`
agree except at one arc, have the same states `t`. -/
theorem eq_of_fanWeight_eq {i₀ : Fin n} {t t' s s' : Fin n → ℤˣ}
    (h : fanWeight l κ t' s' = fanWeight l κ t s) (ht : ∀ i, i ≠ i₀ → t' i = t i) : t' = t := by
  have h' := congrFun h l
  rw [fanWeight_self, fanWeight_self, ← sub_eq_zero, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single i₀] at h'
  · funext i
    by_cases hi : i = i₀
    · rw [hi]
      exact Units.ext (sub_eq_zero.1 h')
    · exact ht i hi
  · intro i _ hi
    rw [ht i hi, sub_self]
  · intro hi
    exact absurd (Finset.mem_univ i₀) hi

/-- The height of the states `t` on the side `l` of a fan, the arc `i₀` being left out: the
number of the other arcs whose state is `1` if the arc goes to the side `l + 1`, and `-1` if it
goes to the side `l + 2`. -/
def fanRank (i₀ : Fin n) (t : Fin n → ℤˣ) : ℕ :=
  ∑ i : Fin n, if i ≠ i₀ ∧ (if κ i then t i = 1 else t i = -1) then 1 else 0

/-- If, apart from the arc `i₀`, no arc of a fan with the states `t'` on the side `l` and the
states `t` at the other ends has the states `(-, +)`, then `t'` is not higher than `t`. -/
theorem fanRank_le {i₀ : Fin n} {t t' : Fin n → ℤˣ}
    (h : ∀ i, i ≠ i₀ → ¬(if κ i then t i = -1 ∧ t' i = 1 else t' i = -1 ∧ t i = 1)) :
    fanRank κ i₀ t' ≤ fanRank κ i₀ t := by
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : i = i₀
  · simp [hi]
  · have h' := h i hi
    rcases Int.units_eq_one_or (t i) with h1 | h1 <;>
      rcases Int.units_eq_one_or (t' i) with h2 | h2 <;>
      cases hb : κ i <;> simp_all

/-- In the situation of `Skein.IsQuantumTrace.fanRank_le`, if the states `t'` and `t` differ at
an arc other than `i₀`, then `t'` is lower than `t`. -/
theorem fanRank_lt {i₀ : Fin n} {t t' : Fin n → ℤˣ}
    (h : ∀ i, i ≠ i₀ → ¬(if κ i then t i = -1 ∧ t' i = 1 else t' i = -1 ∧ t i = 1))
    {j : Fin n} (hj : j ≠ i₀) (hne : t' j ≠ t j) : fanRank κ i₀ t' < fanRank κ i₀ t := by
  refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
  · by_cases hi : i = i₀
    · simp [hi]
    · have h' := h i hi
      rcases Int.units_eq_one_or (t i) with h1 | h1 <;>
        rcases Int.units_eq_one_or (t' i) with h2 | h2 <;>
        cases hb : κ i <;> simp_all
  · have h' := h j hj
    rcases Int.units_eq_one_or (t j) with h1 | h1 <;>
      rcases Int.units_eq_one_or (t' j) with h2 | h2 <;>
      cases hb : κ j <;> simp_all

end Weight

/-! ### The values of a fan -/

variable {R : Type*} [CommRing R]

section Value

variable {F E : Type*} [Fintype F] (w : Rˣ) (side : F → Fin 3 → E) (f : F) {l : Fin 3} {n : ℕ}
  {κ : Fin n → Bool} {ord : List (Fin n)} {t s : Fin n → ℤˣ}

/-- The value of a fan of corner arcs vanishes if one of its arcs has the states `(-, +)`. -/
theorem fanValue_eq_zero (hord : ord.Perm (List.finRange n)) {i : Fin n}
    (h : if κ i then s i = -1 ∧ t i = 1 else t i = -1 ∧ s i = 1) :
    fanValue (R := R) w side f l κ ord t s = 0 := by
  rw [fanValue]
  refine List.prod_eq_zero (List.mem_map.2 ⟨i, hord.mem_iff.2 (List.mem_finRange i), ?_⟩)
  cases hκ : κ i
  · simp only [hκ, Bool.false_eq_true, if_false] at h ⊢
    rw [cornerValue, if_pos h]
  · simp only [hκ, if_true] at h ⊢
    rw [cornerValue, if_pos h]

/-- The value of a fan of corner arcs none of which has the states `(-, +)` is a unit multiple
of the monomial whose exponents are the sums of the states on the three sides. -/
theorem exists_unit_fanValue [Subsingleton F] (hf : Function.Injective (side f))
    (hord : ord.Perm (List.finRange n))
    (h : ∀ i, ¬(if κ i then s i = -1 ∧ t i = 1 else t i = -1 ∧ s i = 1)) :
    ∃ c : Rˣ, fanValue (R := R) w side f l κ ord t s =
      (c : R) • ChekhovFock.monomial w side (faceWeight side f (fanWeight l κ t s)) := by
  set u : List TriangleGen :=
    ord.map fun i => if κ i then (l, s i, t i) else (l + 2, t i, s i) with hu
  have hval : fanValue (R := R) w side f l κ ord t s =
      (u.map fun g => cornerValue (R := R) w side f g.1 g.2.1 g.2.2).prod := by
    rw [fanValue, hu, List.map_map]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    rw [Function.comp_apply]
    cases κ i <;> rfl
  have hweight : TriangleAlgebra.wordWeight u = fanWeight l κ t s := by
    rw [TriangleAlgebra.wordWeight, hu, List.map_map, fanWeight, Fin.sum_univ_def]
    refine (List.Perm.sum_eq (hord.map _)).trans (congrArg List.sum ?_)
    refine List.map_congr_left fun i _ => ?_
    rw [Function.comp_apply]
    cases κ i <;> rfl
  obtain ⟨c, hc⟩ := exists_unit_prod_cornerValue (R := R) w side f hf (u := u) (by
    intro g hg
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hg
    have h' := h i
    cases hκ : κ i
    · simpa only [hκ, Bool.false_eq_true, if_false] using h'
    · simpa only [hκ, if_true] using h')
  exact ⟨c, by rw [hval, hc, hweight]⟩

/-- The value of a fan of corner arcs is a multiple of the monomial whose exponents are the
sums of the states on the three sides; the coefficient is `0` if one of the arcs has the states
`(-, +)`, and a unit otherwise. -/
theorem exists_fanValue_eq [Subsingleton F] (hf : Function.Injective (side f))
    (hord : ord.Perm (List.finRange n)) (l : Fin 3) (κ : Fin n → Bool) (t s : Fin n → ℤˣ) :
    ∃ c : R, fanValue (R := R) w side f l κ ord t s =
        c • ChekhovFock.monomial w side (faceWeight side f (fanWeight l κ t s)) ∧
      ((∃ i, if κ i then s i = -1 ∧ t i = 1 else t i = -1 ∧ s i = 1) → c = 0) ∧
      ((∀ i, ¬(if κ i then s i = -1 ∧ t i = 1 else t i = -1 ∧ s i = 1)) → IsUnit c) := by
  by_cases hbad : ∃ i, if κ i then s i = -1 ∧ t i = 1 else t i = -1 ∧ s i = 1
  · obtain ⟨i, hi⟩ := hbad
    exact ⟨0, by rw [fanValue_eq_zero w side f hord hi, zero_smul], fun _ => rfl,
      fun h => absurd hi (h i)⟩
  · obtain ⟨c, hc⟩ := exists_unit_fanValue (R := R) w side f hf hord (not_exists.1 hbad)
    exact ⟨c, hc, fun h => absurd h hbad, fun _ => c.isUnit⟩

end Value

/-! ### Two fans joined by one arc -/

/-- **The state matrix of two fans joined by one arc is injective.**  Let two fans of corner
arcs be given, of `n₁` arcs leaving the side `l₁` of a triangle and of `n₂` arcs leaving the
side `l₂` of another triangle, and let the arc `i₁` of the first fan go to the side `l₁ + 1` and
the arc `i₂` of the second fan to the side `l₂ + 1`.  If the elements `X t₁ t₂` of a module,
indexed by the states on the sides `l₁` and `l₂`, satisfy
`∑ ε, ∑ t₁, ∑ t₂, X t₁ t₂ ⊗ₜ (fanValue .. t₁ s₁ ⊗ₜ fanValue .. t₂ s₂) = 0` for all states `s₁`
and `s₂` at the other ends, the state of the other end of the arc `i₁` and that of the arc `i₂`
being both replaced by `ε`, then they all vanish. -/
theorem eq_zero_of_forall_sum_tmul_fanValue_tmul_fanValue {F₁ E₁ F₂ E₂ : Type*} [Fintype F₁]
    [Subsingleton F₁] [Fintype F₂] [Subsingleton F₂] (w : Rˣ)
    (side₁ : F₁ → Fin 3 → E₁) (f₁ : F₁) (hf₁ : Function.Injective (side₁ f₁)) (l₁ : Fin 3)
    (side₂ : F₂ → Fin 3 → E₂) (f₂ : F₂) (hf₂ : Function.Injective (side₂ f₂)) (l₂ : Fin 3)
    {n₁ n₂ : ℕ} (κ₁ : Fin n₁ → Bool) (κ₂ : Fin n₂ → Bool) {i₁ : Fin n₁} {i₂ : Fin n₂}
    (hκ₁ : κ₁ i₁ = true) (hκ₂ : κ₂ i₂ = true)
    {ord₁ : List (Fin n₁)} (hord₁ : ord₁.Perm (List.finRange n₁))
    {ord₂ : List (Fin n₂)} (hord₂ : ord₂.Perm (List.finRange n₂))
    {A : Type*} [AddCommGroup A] [Module R A] (X : (Fin n₁ → ℤˣ) → (Fin n₂ → ℤˣ) → A)
    (h : ∀ (s₁ : Fin n₁ → ℤˣ) (s₂ : Fin n₂ → ℤˣ),
      ∑ ε : ℤˣ, ∑ t₁ : Fin n₁ → ℤˣ, ∑ t₂ : Fin n₂ → ℤˣ, X t₁ t₂ ⊗ₜ[R]
        (fanValue (R := R) w side₁ f₁ l₁ κ₁ ord₁ t₁ (Function.update s₁ i₁ ε) ⊗ₜ[R]
          fanValue (R := R) w side₂ f₂ l₂ κ₂ ord₂ t₂ (Function.update s₂ i₂ ε)) = 0)
    (t₁ : Fin n₁ → ℤˣ) (t₂ : Fin n₂ → ℤˣ) : X t₁ t₂ = 0 := by
  suffices key : ∀ (N : ℕ) (t₁ : Fin n₁ → ℤˣ) (t₂ : Fin n₂ → ℤˣ),
      fanRank κ₁ i₁ t₁ + fanRank κ₂ i₂ t₂ = N → X t₁ t₂ = 0 from key _ t₁ t₂ rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro t₁ t₂ hN
    -- the values of the two fans, for the states `t₁`, `t₂` at the other ends
    choose c₁ hc₁ hc₁0 hc₁u using fun (ε : ℤˣ) (t' : Fin n₁ → ℤˣ) =>
      exists_fanValue_eq (R := R) w side₁ f₁ hf₁ hord₁ l₁ κ₁ t' (Function.update t₁ i₁ ε)
    choose c₂ hc₂ hc₂0 hc₂u using fun (ε : ℤˣ) (t' : Fin n₂ → ℤˣ) =>
      exists_fanValue_eq (R := R) w side₂ f₂ hf₂ hord₂ l₂ κ₂ t' (Function.update t₂ i₂ ε)
    have h₁ : ∑ p ∈ (Finset.univ : Finset (ℤˣ × (Fin n₁ → ℤˣ) × (Fin n₂ → ℤˣ))),
        X p.2.1 p.2.2 ⊗ₜ[R]
          ((c₁ p.1 p.2.1 • ChekhovFock.monomial (R := R) w side₁ (faceWeight side₁ f₁
              (fanWeight l₁ κ₁ p.2.1 (Function.update t₁ i₁ p.1)))) ⊗ₜ[R]
            (c₂ p.1 p.2.2 • ChekhovFock.monomial (R := R) w side₂ (faceWeight side₂ f₂
              (fanWeight l₂ κ₂ p.2.2 (Function.update t₂ i₂ p.1))))) = 0 := by
      rw [← h t₁ t₂, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ε _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t₁' _ => Finset.sum_congr rfl fun t₂' _ => ?_
      rw [hc₁, hc₂]
    -- no arc has the states `(-, +)` when the states at the two ends agree
    have hgood₁ : ∀ i, ¬(if κ₁ i then Function.update t₁ i₁ 1 i = -1 ∧ t₁ i = 1
        else t₁ i = -1 ∧ Function.update t₁ i₁ 1 i = 1) := by
      intro i
      by_cases hi : i = i₁
      · subst hi
        simp [hκ₁]
      · rw [Function.update_of_ne hi]
        rcases Int.units_eq_one_or (t₁ i) with h1 | h1 <;> cases hb : κ₁ i <;> simp [h1]
    have hgood₂ : ∀ i, ¬(if κ₂ i then Function.update t₂ i₂ 1 i = -1 ∧ t₂ i = 1
        else t₂ i = -1 ∧ Function.update t₂ i₂ 1 i = 1) := by
      intro i
      by_cases hi : i = i₂
      · subst hi
        simp [hκ₂]
      · rw [Function.update_of_ne hi]
        rcases Int.units_eq_one_or (t₂ i) with h1 | h1 <;> cases hb : κ₂ i <;> simp [h1]
    refine ChekhovFock.eq_zero_of_sum_tmul_monomial_tmul_monomial_eq_zero w side₁ side₂
      Finset.univ (fun p => X p.2.1 p.2.2) (fun p => c₁ p.1 p.2.1) (fun p => c₂ p.1 p.2.2) _ _
      h₁ (i₀ := (1, t₁, t₂)) (Finset.mem_univ _) (hc₁u 1 t₁ hgood₁) (hc₂u 1 t₂ hgood₂) ?_
    rintro ⟨ε, t₁', t₂'⟩ - hne hk hk'
    -- the exponents of the two fans agree with those of the diagonal entry
    have hw₁ : fanWeight l₁ κ₁ t₁' (Function.update t₁ i₁ ε) =
        fanWeight l₁ κ₁ t₁ (Function.update t₁ i₁ 1) := funext fun j => by
      have hj := congrFun hk (side₁ f₁ j)
      simpa only [faceWeight_apply_side side₁ f₁ hf₁] using hj
    have hw₂ : fanWeight l₂ κ₂ t₂' (Function.update t₂ i₂ ε) =
        fanWeight l₂ κ₂ t₂ (Function.update t₂ i₂ 1) := funext fun j => by
      have hj := congrFun hk' (side₂ f₂ j)
      simpa only [faceWeight_apply_side side₂ f₂ hf₂] using hj
    obtain rfl : ε = 1 := eq_of_fanWeight_update_eq l₁ κ₁ hκ₁ hw₁
    by_cases hb₁ : ∃ i, if κ₁ i then Function.update t₁ i₁ 1 i = -1 ∧ t₁' i = 1
        else t₁' i = -1 ∧ Function.update t₁ i₁ 1 i = 1
    · exact Or.inr (Or.inl (hc₁0 1 t₁' hb₁))
    by_cases hb₂ : ∃ i, if κ₂ i then Function.update t₂ i₂ 1 i = -1 ∧ t₂' i = 1
        else t₂' i = -1 ∧ Function.update t₂ i₂ 1 i = 1
    · exact Or.inr (Or.inr (hc₂0 1 t₂' hb₂))
    refine Or.inl ?_
    have hg₁ : ∀ i, i ≠ i₁ →
        ¬(if κ₁ i then t₁ i = -1 ∧ t₁' i = 1 else t₁' i = -1 ∧ t₁ i = 1) := fun i hi => by
      have h' := not_exists.1 hb₁ i
      rwa [Function.update_of_ne hi] at h'
    have hg₂ : ∀ i, i ≠ i₂ →
        ¬(if κ₂ i then t₂ i = -1 ∧ t₂' i = 1 else t₂' i = -1 ∧ t₂ i = 1) := fun i hi => by
      have h' := not_exists.1 hb₂ i
      rwa [Function.update_of_ne hi] at h'
    by_cases hd₁ : ∀ i, i ≠ i₁ → t₁' i = t₁ i
    · by_cases hd₂ : ∀ i, i ≠ i₂ → t₂' i = t₂ i
      · -- the diagonal entry itself
        have e₁ : t₁' = t₁ := eq_of_fanWeight_eq l₁ κ₁ hw₁ hd₁
        have e₂ : t₂' = t₂ := eq_of_fanWeight_eq l₂ κ₂ hw₂ hd₂
        exact absurd (by rw [e₁, e₂]) hne
      · push Not at hd₂
        obtain ⟨j, hj, hj'⟩ := hd₂
        exact ih _ (hN ▸ add_lt_add_of_le_of_lt (fanRank_le κ₁ hg₁)
          (fanRank_lt κ₂ hg₂ hj hj')) t₁' t₂' rfl
    · push Not at hd₁
      obtain ⟨j, hj, hj'⟩ := hd₁
      exact ih _ (hN ▸ add_lt_add_of_lt_of_le (fanRank_lt κ₁ hg₁ hj hj')
        (fanRank_le κ₂ hg₂)) t₁' t₂' rfl

end IsQuantumTrace

end Skein
