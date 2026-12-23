/-
The transvections along a chain of curves in a symplectic module of rank twice the genus.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# Transvections along a chain

On `Fin g ⊕ Fin g → R` the first summand stands for the classes round the holes of a surface of
genus `g` and the second one for the classes across them.  The standard form pairs the `k`-th
class round with the `k`-th class across.  The classes of a chain of curves are a class round, a
difference of two consecutive classes across, and so on, preceded by the sum of the first two
classes round; a twist adds to a vector its pairing with the class of the curve, times that class.

## Main definitions

* `Surface.Chain.form`: the standard form.
* `Surface.Chain.vector`: the classes of the chain.
* `Surface.Chain.twist`: the twists.

## Main results

* `Surface.Chain.form_vector_succ`, `Surface.Chain.form_vector_eq_zero`: the Gram matrix.
* `Surface.Chain.span_vector`: the classes of the chain span.
* `Surface.Chain.eq_smul_form`: an alternating form kept by the twists is a multiple of the
  standard one.
-/

open Finset

namespace Surface.Chain

variable (R : Type*) [CommRing R] (g : ℕ)

/-- The class round the `k`-th hole, zero for `g ≤ k`. -/
def round (k : ℕ) : Fin g ⊕ Fin g → R := Sum.elim (fun l => if (l : ℕ) = k then 1 else 0) 0

/-- The class across the `k`-th hole, zero for `g ≤ k`. -/
def across (k : ℕ) : Fin g ⊕ Fin g → R := Sum.elim 0 fun l => if (l : ℕ) = k then 1 else 0

/-- The standard symplectic form: the `k`-th class round pairs to `1` with the `k`-th across. -/
def form : LinearMap.BilinForm R (Fin g ⊕ Fin g → R) :=
  LinearMap.mk₂ R (fun v w => ∑ k : Fin g, (v (.inl k) * w (.inr k) - v (.inr k) * w (.inl k)))
    (fun v v' w => by
      simp only [Pi.add_apply, ← sum_add_distrib]
      exact sum_congr rfl fun k _ => by ring)
    (fun c v w => by
      simp only [Pi.smul_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun k _ => by ring)
    (fun v w w' => by
      simp only [Pi.add_apply, ← sum_add_distrib]
      exact sum_congr rfl fun k _ => by ring)
    fun c v w => by
      simp only [Pi.smul_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun k _ => by ring

variable {R g}

/-- The value of the standard form. -/
theorem form_apply (v w : Fin g ⊕ Fin g → R) :
    form R g v w = ∑ k : Fin g, (v (.inl k) * w (.inr k) - v (.inr k) * w (.inl k)) := rfl

/-- The standard form is alternating. -/
theorem form_isAlt : (form R g).IsAlt := fun v => by
  rw [form_apply]
  exact sum_eq_zero fun k _ => by ring

/-- The pairing with a class round a hole reads the coordinate across. -/
theorem form_round_left {k : ℕ} (hk : k < g) (w : Fin g ⊕ Fin g → R) :
    form R g (round R g k) w = w (.inr ⟨k, hk⟩) := by
  rw [form_apply, sum_eq_single (⟨k, hk⟩ : Fin g)] <;> simp [round, Fin.ext_iff]
  intro b hb
  simp [hb]

/-- The pairing with a class across a hole reads the coordinate round, with a sign. -/
theorem form_across_left {k : ℕ} (hk : k < g) (w : Fin g ⊕ Fin g → R) :
    form R g (across R g k) w = -w (.inl ⟨k, hk⟩) := by
  rw [form_apply, sum_eq_single (⟨k, hk⟩ : Fin g)] <;> simp [across, Fin.ext_iff]
  intro b hb
  simp [hb]

/-- The classes across beyond the holes vanish. -/
theorem across_eq_zero {k : ℕ} (hk : g ≤ k) : across R g k = 0 := by
  funext j
  rcases j with j | j
  · rfl
  · simp [across, show (j : ℕ) ≠ k by omega]

/-- Round against round. -/
theorem form_round_round (k l : ℕ) : form R g (round R g k) (round R g l) = 0 := by
  simp [form_apply, round]

/-- Across against across. -/
theorem form_across_across (k l : ℕ) : form R g (across R g k) (across R g l) = 0 := by
  simp [form_apply, across]

/-- Round against across. -/
theorem form_round_across {k : ℕ} (hk : k < g) (l : ℕ) :
    form R g (round R g k) (across R g l) = if k = l then 1 else 0 := by
  rw [form_round_left hk]
  rfl

/-- Across against round. -/
theorem form_across_round (k : ℕ) {l : ℕ} (hl : l < g) :
    form R g (across R g k) (round R g l) = if l = k then -1 else 0 := by
  rw [← form_isAlt.neg_eq, form_round_across hl]
  split_ifs <;> simp

/-- The standard form is nondegenerate on the left. -/
theorem eq_zero_of_form_eq_zero {v : Fin g ⊕ Fin g → R} (h : ∀ w, form R g v w = 0) : v = 0 := by
  funext j
  rcases j with j | j
  · have := h (across R g j)
    rw [← form_isAlt.neg_eq, form_across_left j.2, neg_neg] at this
    exact this
  · have := h (round R g j)
    rw [← form_isAlt.neg_eq, form_round_left j.2] at this
    simpa using this

variable (R g) in
/-- The class of the `i`-th curve of the chain: `round k` for `i = 2 k + 1`, the difference
`across (k + 1) - across k` for `i = 2 k + 2`, and `round 0 + round 1` for `i = 0`. -/
def vector : ℕ → Fin g ⊕ Fin g → R
  | 0 => round R g 0 + round R g 1
  | i + 1 =>
    if i % 2 = 0 then round R g (i / 2) else across R g (i / 2 + 1) - across R g (i / 2)

/-- The odd classes. -/
theorem vector_odd (k : ℕ) : vector R g (2 * k + 1) = round R g k := by
  simp [vector, show 2 * k % 2 = 0 by omega, show 2 * k / 2 = k by omega]

/-- The even classes. -/
theorem vector_even (k : ℕ) :
    vector R g (2 * k + 2) = across R g (k + 1) - across R g k := by
  simp [vector, show (2 * k + 1) / 2 = k by omega]

/-- The boundary class is the sum of the first and the third class of the chain. -/
theorem vector_zero : vector R g 0 = vector R g 1 + vector R g 3 := by
  simp [vector]

variable (R g) in
/-- The twist along the `i`-th curve: `v ↦ v + form (vector i) v • vector i`. -/
noncomputable def twist (i : ℕ) : (Fin g ⊕ Fin g → R) ≃ₗ[R] (Fin g ⊕ Fin g → R) :=
  LinearEquiv.transvection (f := form R g (vector R g i)) (v := vector R g i) (form_isAlt _)

/-- The value of a twist. -/
theorem twist_apply (i : ℕ) (v : Fin g ⊕ Fin g → R) :
    twist R g i v = v + form R g (vector R g i) v • vector R g i :=
  LinearEquiv.transvection.apply _ _

/-- The twists are isometries. -/
theorem form_twist (i : ℕ) (v w : Fin g ⊕ Fin g → R) :
    form R g (twist R g i v) (twist R g i w) = form R g v w := by
  simp only [twist_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, form_isAlt (vector R g i)]
  rw [← form_isAlt.neg_eq v (vector R g i)]
  ring

/-- Consecutive classes of the chain pair to `-1`. -/
theorem form_vector_succ {i : ℕ} (h1 : 1 ≤ i) (hi : i < 2 * g) :
    form R g (vector R g i) (vector R g (i + 1)) = -1 := by
  obtain ⟨k, rfl | rfl⟩ : ∃ k, i = 2 * k + 1 ∨ i = 2 * k + 2 :=
    ⟨(i - 1) / 2, by omega⟩
  · rw [vector_odd, show 2 * k + 1 + 1 = 2 * k + 2 by ring, vector_even, map_sub,
      form_round_across (by omega), form_round_across (by omega)]
    simp
  · rw [vector_even, show 2 * k + 2 + 1 = 2 * (k + 1) + 1 by ring, vector_odd, map_sub,
      LinearMap.sub_apply, form_across_round _ (by omega), form_across_round _ (by omega)]
    simp

/-- Classes of the chain that are not consecutive are orthogonal. -/
theorem form_vector_eq_zero {i j : ℕ} (h1 : 1 ≤ i) (hi : i + 1 < j) (hj : j ≤ 2 * g) :
    form R g (vector R g i) (vector R g j) = 0 := by
  obtain ⟨k, rfl | rfl⟩ : ∃ k, i = 2 * k + 1 ∨ i = 2 * k + 2 :=
    ⟨(i - 1) / 2, by omega⟩ <;>
  obtain ⟨l, rfl | rfl⟩ : ∃ l, j = 2 * l + 1 ∨ j = 2 * l + 2 :=
    ⟨(j - 1) / 2, by omega⟩
  · rw [vector_odd, vector_odd, form_round_round]
  · rw [vector_odd, vector_even, map_sub, form_round_across (by omega),
      form_round_across (by omega), if_neg (by omega), if_neg (by omega), sub_zero]
  · rw [vector_even, vector_odd, map_sub, LinearMap.sub_apply, form_across_round _ (by omega),
      form_across_round _ (by omega), if_neg (by omega), if_neg (by omega), sub_zero]
  · simp [vector_even, form_across_across]

/-- The classes of the chain span. -/
theorem span_vector :
    Submodule.span R ((fun i => vector R g i) '' Set.Icc 1 (2 * g)) = ⊤ := by
  set S := Submodule.span R ((fun i => vector R g i) '' Set.Icc 1 (2 * g))
  have mem : ∀ i, 1 ≤ i → i ≤ 2 * g → vector R g i ∈ S := fun i h h' =>
    Submodule.subset_span ⟨i, ⟨h, h'⟩, rfl⟩
  have hround : ∀ k < g, round R g k ∈ S := fun k hk => by
    rw [← vector_odd]
    exact mem _ (by omega) (by omega)
  have hacross : ∀ d k, k + d = g → across R g k ∈ S := fun d => by
    induction d with
    | zero =>
      intro k hk
      rw [across_eq_zero (by omega)]
      exact S.zero_mem
    | succ d ih =>
      intro k hk
      rw [show across R g k = across R g (k + 1) - vector R g (2 * k + 2) by
        rw [vector_even]; abel]
      exact S.sub_mem (ih _ (by omega)) (mem _ (by omega) (by omega))
  refine eq_top_iff.2 fun v _ => ?_
  have hv : v = ∑ k : Fin g, (v (.inl k) • round R g k + v (.inr k) • across R g k) := by
    funext j
    rcases j with j | j <;> simp [round, across, Finset.sum_apply, Fin.val_inj]
  rw [hv]
  exact S.sum_mem fun k _ =>
    S.add_mem (S.smul_mem _ (hround _ k.2)) (S.smul_mem _ (hacross (g - k) _ (by omega)))

/-- **A form kept by the twists is a multiple of the standard one.**  An alternating form on the
standard module that every twist of the chain keeps is a multiple of the standard form. -/
theorem eq_smul_form (hg : 0 < g) (B : LinearMap.BilinForm R (Fin g ⊕ Fin g → R)) (hB : B.IsAlt)
    (h : ∀ i, 1 ≤ i → i ≤ 2 * g → ∀ v w, B (twist R g i v) (twist R g i w) = B v w) :
    B = B (round R g 0) (across R g 0) • form R g := by
  have key : ∀ i, 1 ≤ i → i ≤ 2 * g → ∀ v w,
      form R g (vector R g i) v * B (vector R g i) w =
        form R g (vector R g i) w * B (vector R g i) v := by
    intro i h1 h2 v w
    have := h i h1 h2 v w
    simp only [twist_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, hB (vector R g i)] at this
    rw [← hB.neg_eq (vector R g i) v] at this
    linear_combination this
  have dual : ∀ i, 1 ≤ i → i ≤ 2 * g → ∃ v, form R g (vector R g i) v = 1 := by
    intro i h1 h2
    rcases h2.lt_or_eq with h2 | rfl
    · exact ⟨-vector R g (i + 1), by rw [map_neg, form_vector_succ h1 h2, neg_neg]⟩
    · refine ⟨vector R g (2 * g - 1), ?_⟩
      have h := form_vector_succ (R := R) (g := g) (i := 2 * g - 1) (by omega) (by omega)
      rw [show 2 * g - 1 + 1 = 2 * g by omega] at h
      rw [← form_isAlt.neg_eq, h, neg_neg]
  set t := B (round R g 0) (across R g 0)
  have main : ∀ i, 1 ≤ i → i ≤ 2 * g → ∀ w,
      B (vector R g i) w = t * form R g (vector R g i) w := by
    intro i h1
    induction i, h1 using Nat.le_induction with
    | base =>
      intro h2 w
      have := key 1 le_rfl h2 (across R g 0) w
      rw [show vector R g 1 = round R g 0 from vector_odd 0] at this ⊢
      rw [form_round_across hg] at this
      simpa [mul_comm] using this
    | succ i h1 ih =>
      intro h2 w
      have e := key (i + 1) (by omega) h2 (vector R g i) w
      have f := form_vector_succ (R := R) h1 (by omega : i < 2 * g)
      rw [← form_isAlt.neg_eq (vector R g i), f, neg_neg, one_mul,
        ← hB.neg_eq (vector R g i), ih (by omega), f] at e
      linear_combination e
  refine LinearMap.ext fun v => ?_
  have hv : v ∈ Submodule.span R ((fun i => vector R g i) '' Set.Icc 1 (2 * g)) := by
    simp [span_vector]
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, ⟨h1, h2⟩, rfl⟩ := hx
    exact LinearMap.ext fun w => by simpa using main i h1 h2 w
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul a x _ hx => rw [map_smul, map_smul, hx]

end Surface.Chain
