/-
The values of stacks of corner arcs in the Chekhov–Fock algebra of a triangle.
-/
import Canon.Lemmas.QuantumTrace.TriangleDegree
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Stacks of corner arcs and their state matrix

The product of the corner values of a list of corner arcs of one triangle is `0` if one of the
arcs has the states `(-, +)`, and otherwise a unit multiple of the Weyl ordered monomial whose
exponents are the sums of the states on the three sides.  For a stack of corner arcs, each
with one free state and one summed state, this makes the matrix of the products, indexed by the
free and by the summed states, triangular with unit multiples of monomials on the diagonal, and
the monomials of the diagonal entry are met nowhere else in its row or column.  Hence a family
of elements `X s` of any module with `∑ s, X s ⊗ₜ (product for the states s, t) = 0` for every
`t` vanishes: this is how the State Sum Property determines a quantum trace on a tangle from
its values on the tangle continued into a neighbouring triangle by corner arcs.

## Main results

* `Skein.ChekhovFock.sum_smul_eq_zero_of_sum_tmul_monomial_eq_zero`: in a tensor product with a
  Chekhov–Fock algebra, the coefficients of one monomial of a vanishing sum add up to zero.
* `Skein.IsQuantumTrace.prod_cornerValue_eq_zero`,
  `Skein.IsQuantumTrace.exists_unit_prod_cornerValue`: the product of the corner values of a
  list of corner arcs.
* `Skein.IsQuantumTrace.eq_zero_of_forall_sum_tmul_prod_cornerValue_of_mem`: the state matrix
  of a stack of corner arcs at several corners, each with the summed state at its first or at
  its second end, is injective.
-/

open scoped TensorProduct

noncomputable section

namespace Skein

namespace ChekhovFock

variable {R : Type*} [CommRing R] {F E : Type*} [Fintype F] (q : Rˣ) (side : F → Fin 3 → E)

open Classical in
/-- In the tensor product of a module with a Chekhov–Fock algebra, if a sum of tensors
`x i ⊗ (c i • monomial (k i))` vanishes, then for every exponent `v` the sum of the `c i • x i`
over the indices with `k i = v` vanishes. -/
theorem sum_smul_eq_zero_of_sum_tmul_monomial_eq_zero {A : Type*} [AddCommGroup A] [Module R A]
    {ι : Type*} (s : Finset ι) (x : ι → A) (c : ι → R) (k : ι → E → ℤ)
    (h : ∑ i ∈ s, x i ⊗ₜ[R] (c i • monomial (R := R) q side (k i)) = 0) (v : E → ℤ) :
    ∑ i ∈ s with k i = v, c i • x i = 0 := by
  set 𝒞 : Module.Basis (E → ℤ) R (ChekhovFock R q side) :=
    Module.Basis.mk (linearIndependent_monomial (R := R) q side)
      (span_monomial (R := R) q side).ge with h𝒞
  have h𝒞v : ∀ v, 𝒞 v = monomial (R := R) q side v := fun v => by
    rw [h𝒞, Module.Basis.mk_apply]
  set b : (E → ℤ) →₀ A := ∑ i ∈ s, Finsupp.single (k i) (c i • x i) with hb
  have hb0 : b = 0 := by
    refine TensorProduct.sum_tmul_basis_right_eq_zero 𝒞 b ?_
    rw [hb, ← h]
    have hadd : ∀ (b₁ b₂ : (E → ℤ) →₀ A),
        ((b₁ + b₂).sum fun i m => m ⊗ₜ[R] 𝒞 i) =
          (b₁.sum fun i m => m ⊗ₜ[R] 𝒞 i) + b₂.sum fun i m => m ⊗ₜ[R] 𝒞 i := fun b₁ b₂ =>
      Finsupp.sum_add_index' (fun i => by simp) fun i m₁ m₂ => by
        rw [TensorProduct.add_tmul]
    have hsum : ∀ t : Finset ι,
        ((∑ i ∈ t, Finsupp.single (k i) (c i • x i)).sum fun i m => m ⊗ₜ[R] 𝒞 i) =
          ∑ i ∈ t, x i ⊗ₜ[R] (c i • monomial (R := R) q side (k i)) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih, Finsupp.sum_single_index
          (by simp), h𝒞v, TensorProduct.smul_tmul]
    exact hsum s
  have hv := congrArg (fun g : (E → ℤ) →₀ A => g v) hb0
  simp only [hb, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_zero, Pi.zero_apply]
    at hv
  rw [Finset.sum_filter]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hv
  rw [Finsupp.single_apply]

/-- In the tensor product of a module with a Chekhov–Fock algebra, if a sum of tensors
`x i ⊗ (c i • monomial (k i))` vanishes, `c i₀` is a unit and `c i = 0` for the other indices
with the exponent `k i₀`, then `x i₀ = 0`. -/
theorem eq_zero_of_sum_tmul_monomial_eq_zero {A : Type*} [AddCommGroup A] [Module R A]
    {ι : Type*} (s : Finset ι) (x : ι → A) (c : ι → R) (k : ι → E → ℤ)
    (h : ∑ i ∈ s, x i ⊗ₜ[R] (c i • monomial (R := R) q side (k i)) = 0) {i₀ : ι} (hi₀ : i₀ ∈ s)
    (hc : IsUnit (c i₀)) (hne : ∀ i ∈ s, i ≠ i₀ → k i = k i₀ → c i = 0) : x i₀ = 0 := by
  classical
  have h₁ := sum_smul_eq_zero_of_sum_tmul_monomial_eq_zero q side s x c k h (k i₀)
  rw [Finset.sum_eq_single i₀] at h₁
  · exact hc.smul_eq_zero.1 h₁
  · intro i hi hne'
    rw [Finset.mem_filter] at hi
    rw [hne i hi.1 hne' hi.2, zero_smul]
  · intro hi
    exact absurd (Finset.mem_filter.2 ⟨hi₀, (rfl : k i₀ = k i₀)⟩) hi

end ChekhovFock

namespace IsQuantumTrace

variable {R : Type*} [CommRing R] {F E : Type*} [Fintype F] [Subsingleton F] (w : Rˣ)
  (side : F → Fin 3 → E) (f : F)

omit [Subsingleton F] in
/-- The product of the corner values of a list of corner arcs vanishes if one of the arcs has
the states `(-, +)`. -/
theorem prod_cornerValue_eq_zero {u : List TriangleGen}
    (h : ∃ g ∈ u, g.2.1 = -1 ∧ g.2.2 = 1) :
    (u.map fun g => cornerValue (R := R) w side f g.1 g.2.1 g.2.2).prod = 0 := by
  obtain ⟨g, hg, hg'⟩ := h
  refine List.prod_eq_zero (List.mem_map.2 ⟨g, hg, ?_⟩)
  rw [cornerValue, if_pos hg']

/-- The product of the corner values of a list of corner arcs none of which has the states
`(-, +)` is a unit multiple of the Weyl ordered monomial whose exponents are the sums of the
states on the three sides. -/
theorem exists_unit_prod_cornerValue (hf : Function.Injective (side f)) {u : List TriangleGen}
    (h : ∀ g ∈ u, ¬(g.2.1 = -1 ∧ g.2.2 = 1)) :
    ∃ c : Rˣ, (u.map fun g => cornerValue (R := R) w side f g.1 g.2.1 g.2.2).prod =
      (c : R) • ChekhovFock.monomial w side (faceWeight side f (TriangleAlgebra.wordWeight u)) := by
  induction u with
  | nil =>
    refine ⟨1, ?_⟩
    rw [List.map_nil, List.prod_nil, TriangleAlgebra.wordWeight_nil, monomial_faceWeight_zero,
      Units.val_one, one_smul]
  | cons g u ih =>
    obtain ⟨c, hc⟩ := ih fun g' hg' => h g' (List.mem_cons_of_mem _ hg')
    obtain ⟨k, ε, ε'⟩ := g
    have hg : ¬(ε = -1 ∧ ε' = 1) := h (k, ε, ε') List.mem_cons_self
    refine ⟨c * w ^ triangleForm (Pi.single (k + 1) (ε : ℤ) + Pi.single k (ε' : ℤ))
      (TriangleAlgebra.wordWeight u), ?_⟩
    rw [List.map_cons, List.prod_cons, hc, cornerValue, if_neg hg,
      TriangleAlgebra.wordWeight_cons, ← faceWeight_single side f (k + 1),
      ← faceWeight_single side f k, ← map_add, mul_smul_comm,
      monomial_faceWeight_mul side f w hf, smul_smul, Units.val_mul, unitPow]

variable {A : Type*} [AddCommGroup A] [Module R A] {n : ℕ}

section Mixed

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The state matrix of a stack of corner arcs at several corners is injective.**  Let a stack
of corner arcs of one triangle be indexed by `ι`: the arc `l` is at the corner `κ l`, and of its
two ends one, the first if `b l` and the second otherwise, carries the state `t l` that is
summed over; the other end carries the state `s l`.  If the elements `X t` of a module satisfy
`∑ t, X t ⊗ₜ (product of the corner values for the states t, s) = 0` for all `s`, then they all
vanish.  The arcs are multiplied along any list `ord` in which every arc occurs.

The matrix is triangular for the product order on the states in which the arcs with `b l` are
ordered by `-t l` and the others by `t l`, with unit multiples of monomials on the diagonal. -/
theorem eq_zero_of_forall_sum_tmul_prod_cornerValue_of_mem (hf : Function.Injective (side f))
    (κ : ι → Fin 3) (b : ι → Bool) {ord : List ι} (hord : ∀ l, l ∈ ord) (X : (ι → ℤˣ) → A)
    (h : ∀ s : ι → ℤˣ, ∑ t : ι → ℤˣ, X t ⊗ₜ[R] (ord.map fun l =>
      cornerValue (R := R) w side f (κ l) (if b l then t l else s l)
        (if b l then s l else t l)).prod = 0)
    (t : ι → ℤˣ) : X t = 0 := by
  -- the arcs at which a state is high in the order of the matrix
  set up : (ι → ℤˣ) → Finset ι := fun s =>
    Finset.univ.filter fun l => if b l then s l = -1 else s l = 1 with hup
  have hmap : ∀ t s : ι → ℤˣ, (ord.map fun l =>
      cornerValue (R := R) w side f (κ l) (if b l then t l else s l)
        (if b l then s l else t l)) =
      (ord.map fun l => ((κ l, if b l then t l else s l, if b l then s l else t l) :
        TriangleGen)).map fun g => cornerValue (R := R) w side f g.1 g.2.1 g.2.2 := by
    intro t s
    rw [List.map_map]
    rfl
  suffices key : ∀ (n : ℕ) (s : ι → ℤˣ), (up s).card = n → X s = 0 from key _ t rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hs
    have h₁ := h s
    rw [Finset.sum_eq_single s] at h₁
    · -- the diagonal entry is a unit multiple of a monomial
      have hdiag : (ord.map fun l =>
          cornerValue (R := R) w side f (κ l) (if b l then s l else s l)
            (if b l then s l else s l)) =
          (ord.map fun l => ((κ l, s l, s l) : TriangleGen)).map
            fun g => cornerValue (R := R) w side f g.1 g.2.1 g.2.2 := by
        rw [List.map_map]
        exact List.map_congr_left fun l _ => by simp only [ite_self, Function.comp_apply]
      obtain ⟨c, hc⟩ := exists_unit_prod_cornerValue (R := R) w side f hf
        (u := ord.map fun l => ((κ l, s l, s l) : TriangleGen)) (by
          intro g hg
          obtain ⟨l, -, rfl⟩ := List.mem_map.1 hg
          rintro ⟨h1, h2⟩
          exact absurd (h1.symm.trans h2) (by decide))
      rw [hdiag, hc] at h₁
      refine ChekhovFock.eq_zero_of_sum_tmul_monomial_eq_zero w side {()} (fun _ => X s)
        (fun _ => (c : R)) (fun _ => faceWeight side f (TriangleAlgebra.wordWeight
          (ord.map fun l => ((κ l, s l, s l) : TriangleGen)))) ?_
        (Finset.mem_singleton_self ()) c.isUnit fun i _ hi => absurd (Subsingleton.elim i ()) hi
      rw [Finset.sum_singleton]
      exact h₁
    · intro t _ hts
      by_cases hgood : ∀ l, ¬((if b l then t l else s l) = -1 ∧ (if b l then s l else t l) = 1)
      · -- `t` is strictly below `s`
        have hsub : up t ⊂ up s := by
          obtain ⟨l₀, hl₀⟩ : ∃ l₀, t l₀ ≠ s l₀ := by
            by_contra hcon
            push Not at hcon
            exact hts (funext hcon)
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨l₀, ?_, ?_⟩
            · have := hgood l₀
              rw [hup, Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              rcases Int.units_eq_one_or (t l₀) with h1 | h1 <;>
                rcases Int.units_eq_one_or (s l₀) with h2 | h2 <;>
                cases hb : b l₀ <;> simp_all
            · have := hgood l₀
              rw [hup, Finset.mem_filter]
              rcases Int.units_eq_one_or (t l₀) with h1 | h1 <;>
                rcases Int.units_eq_one_or (s l₀) with h2 | h2 <;>
                cases hb : b l₀ <;> simp_all
          · intro l hl
            have := hgood l
            rw [hup, Finset.mem_filter] at hl ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            rcases Int.units_eq_one_or (t l) with h1 | h1 <;>
              rcases Int.units_eq_one_or (s l) with h2 | h2 <;>
              cases hb : b l <;> simp_all
        rw [ih _ (hs ▸ Finset.card_lt_card hsub) t rfl, TensorProduct.zero_tmul]
      · rw [hmap, prod_cornerValue_eq_zero w side f, TensorProduct.tmul_zero]
        push Not at hgood
        obtain ⟨l, hl⟩ := hgood
        exact ⟨_, List.mem_map.2 ⟨l, hord l, rfl⟩, hl⟩
    · intro hs'
      exact absurd (Finset.mem_univ s) hs'

end Mixed

end IsQuantumTrace

end Skein
