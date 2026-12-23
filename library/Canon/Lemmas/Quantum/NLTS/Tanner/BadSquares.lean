import Canon.Lemmas.Quantum.NLTS.Tanner.Counting
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Exceptional squares of a set of lines

In the square complex of two labelled families `α : A → G`, `β : B → G`, a set of lines is given
by the row lines `R₀` at the first and `R₁` at the third corner and the column lines `C₀` at the
first and `C₁` at the second corner, each named by the pair of vertex and label at that corner. A
square is exceptional if it lies at one of the given vertices, has two opposite lines, has two
lines crossing at a light vertex, or has a side between two heavy vertices.

## Main results

* `QuantumTanner.card_badSquares_le`: the number of exceptional squares.
-/

open Finset

namespace QuantumTanner

variable {G A B : Type*} [Group G] [Fintype G] [DecidableEq G] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B]

/-- The degree of a first corner in a set of lines. -/
def degree₀₀ (R₀ : Finset (G × A)) (C₀ : Finset (G × B)) (g : G) : ℕ :=
  #({a | (g, a) ∈ R₀} : Finset A) + #({b | (g, b) ∈ C₀} : Finset B)

/-- The degree of a corner `α a * g` in a set of lines. -/
def degree₁₀ (α : A → G) (R₀ : Finset (G × A)) (C₁ : Finset (G × B)) (u : G) : ℕ :=
  #({a | ((α a)⁻¹ * u, a) ∈ R₀} : Finset A) + #({b | (u, b) ∈ C₁} : Finset B)

/-- The degree of a corner `g * β b` in a set of lines. -/
def degree₀₁ (β : B → G) (R₁ : Finset (G × A)) (C₀ : Finset (G × B)) (v : G) : ℕ :=
  #({a | (v, a) ∈ R₁} : Finset A) + #({b | (v * (β b)⁻¹, b) ∈ C₀} : Finset B)

/-- The degree of a corner `α a * g * β b` in a set of lines. -/
def degree₁₁ (α : A → G) (β : B → G) (R₁ : Finset (G × A)) (C₁ : Finset (G × B)) (w : G) : ℕ :=
  #({a | ((α a)⁻¹ * w, a) ∈ R₁} : Finset A) + #({b | (w * (β b)⁻¹, b) ∈ C₁} : Finset B)

/-- The vertices of degree at least `h`. -/
noncomputable def heavy (L : G → ℕ) (h : ℝ) : Finset G := {g | h ≤ (L g : ℝ)}

/-- The exceptional squares: at the given vertices, with two opposite lines, with a crossing at a
light vertex, or with a side between heavy vertices. -/
noncomputable def badSquares (α : A → G) (β : B → G) (R₀ : Finset (G × A)) (C₀ : Finset (G × B))
    (R₁ : Finset (G × A)) (C₁ : Finset (G × B)) (h : ℝ) (V₀ V₁ : Finset G) :
    Finset (G × A × B) :=
  let H₀₀ := heavy (degree₀₀ R₀ C₀) h
  let H₁₀ := heavy (degree₁₀ α R₀ C₁) h
  let H₀₁ := heavy (degree₀₁ β R₁ C₀) h
  let H₁₁ := heavy (degree₁₁ α β R₁ C₁) h
  ({q | q.1 ∈ V₀} : Finset (G × A × B)) ∪
    ({q | α q.2.1 * q.1 * β q.2.2 ∈ V₁} : Finset (G × A × B)) ∪
    ({q | (q.1, q.2.1) ∈ R₀ ∧ (q.1 * β q.2.2, q.2.1) ∈ R₁} : Finset (G × A × B)) ∪
    ({q | (q.1, q.2.2) ∈ C₀ ∧ (α q.2.1 * q.1, q.2.2) ∈ C₁} : Finset (G × A × B)) ∪
    ({q | (q.1, q.2.1) ∈ R₀ ∧ (q.1, q.2.2) ∈ C₀ ∧ q.1 ∉ H₀₀} : Finset (G × A × B)) ∪
    ({q | (q.1, q.2.1) ∈ R₀ ∧ (α q.2.1 * q.1, q.2.2) ∈ C₁ ∧ α q.2.1 * q.1 ∉ H₁₀} :
      Finset (G × A × B)) ∪
    ({q | (q.1, q.2.2) ∈ C₀ ∧ (q.1 * β q.2.2, q.2.1) ∈ R₁ ∧ q.1 * β q.2.2 ∉ H₀₁} :
      Finset (G × A × B)) ∪
    ({q | (q.1 * β q.2.2, q.2.1) ∈ R₁ ∧ (α q.2.1 * q.1, q.2.2) ∈ C₁ ∧
      α q.2.1 * q.1 * β q.2.2 ∉ H₁₁} : Finset (G × A × B)) ∪
    ({q | q.1 ∈ H₀₀ ∧ α q.2.1 * q.1 ∈ H₁₀} : Finset (G × A × B)) ∪
    ({q | q.1 ∈ H₀₀ ∧ q.1 * β q.2.2 ∈ H₀₁} : Finset (G × A × B)) ∪
    ({q | q.1 * β q.2.2 ∈ H₀₁ ∧ α q.2.1 * (q.1 * β q.2.2) ∈ H₁₁} : Finset (G × A × B)) ∪
    ({q | α q.2.1 * q.1 ∈ H₁₀ ∧ α q.2.1 * q.1 * β q.2.2 ∈ H₁₁} : Finset (G × A × B))

omit [Group G] [DecidableEq G] in
/-- The number of heavy vertices is at most the total degree over the threshold. -/
theorem mul_card_heavy_le (L : G → ℕ) (h : ℝ) :
    h * #(heavy L h) ≤ ((∑ g, L g : ℕ) : ℝ) := by
  rw [Nat.cast_sum, mul_comm, ← nsmul_eq_mul, ← sum_const]
  exact le_trans (sum_le_sum fun g hg => (mem_filter.1 hg).2)
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun g _ _ => Nat.cast_nonneg _)

omit [Group G] [DecidableEq G] in
/-- A light vertex has degree at most the threshold. -/
theorem le_of_notMem_heavy {L : G → ℕ} {h : ℝ} {g : G} (hg : g ∉ heavy L h) {n : ℕ}
    (hn : n ≤ L g) : (n : ℝ) ≤ h := by
  simp only [heavy, mem_filter, mem_univ, true_and, not_le] at hg
  exact (Nat.cast_le.2 hn).trans hg.le

omit [Group G] in
/-- The total degree of the first corners. -/
theorem sum_degree₀₀ (R₀ : Finset (G × A)) (C₀ : Finset (G × B)) :
    ∑ g, degree₀₀ R₀ C₀ g = R₀.card + C₀.card := by
  simp only [degree₀₀, sum_add_distrib]
  exact congrArg₂ (· + ·) (sum_card_fibre (fun _ => Equiv.refl G) R₀)
    (sum_card_fibre (fun _ => Equiv.refl G) C₀)

/-- The total degree of the corners `α a * g * β b`. -/
theorem sum_degree₁₁ (α : A → G) (β : B → G) (R₁ : Finset (G × A)) (C₁ : Finset (G × B)) :
    ∑ w, degree₁₁ α β R₁ C₁ w = R₁.card + C₁.card := by
  simp only [degree₁₁, sum_add_distrib]
  exact congrArg₂ (· + ·) (sum_card_fibre (fun a => Equiv.mulLeft (α a)⁻¹) R₁)
    (sum_card_fibre (fun b => Equiv.mulRight (β b)⁻¹) C₁)

/-- With `N` lines in all, at most `η`, the exceptional squares number at most `D²` times the
given vertices plus `(e + 2h + 4De/h) N`. -/
theorem card_badSquares_le {α : A → G} {β : B → G} {η e h D : ℝ}
    (hA : (Fintype.card A : ℝ) ≤ D) (hB : (Fintype.card B : ℝ) ≤ D)
    (hα : SmallSetMixing (fun a g => α a * g) η e)
    (hβ : SmallSetMixing (fun b g => g * β b) η e) (he : 0 ≤ e) (hh : 1 ≤ h)
    (R₀ : Finset (G × A)) (C₀ : Finset (G × B)) (R₁ : Finset (G × A)) (C₁ : Finset (G × B))
    (hN : (R₀.card + C₀.card + R₁.card + C₁.card : ℝ) ≤ η) (V₀ V₁ : Finset G) :
    (#(badSquares α β R₀ C₀ R₁ C₁ h V₀ V₁) : ℝ) ≤ D ^ 2 * (V₀.card + V₁.card) +
      (e + 2 * h + 4 * D * e / h) * (R₀.card + C₀.card + R₁.card + C₁.card) := by
  have hD : 0 ≤ D := (Nat.cast_nonneg _).trans hA
  have hh0 : 0 < h := by linarith
  have n₀ : (0 : ℝ) ≤ R₀.card := Nat.cast_nonneg _
  have n₁ : (0 : ℝ) ≤ C₀.card := Nat.cast_nonneg _
  have n₂ : (0 : ℝ) ≤ R₁.card := Nat.cast_nonneg _
  have n₃ : (0 : ℝ) ≤ C₁.card := Nat.cast_nonneg _
  obtain ⟨H₀₀, hH₀₀⟩ : ∃ H, heavy (degree₀₀ R₀ C₀) h = H := ⟨_, rfl⟩
  obtain ⟨H₁₀, hH₁₀⟩ : ∃ H, heavy (degree₁₀ α R₀ C₁) h = H := ⟨_, rfl⟩
  obtain ⟨H₀₁, hH₀₁⟩ : ∃ H, heavy (degree₀₁ β R₁ C₀) h = H := ⟨_, rfl⟩
  obtain ⟨H₁₁, hH₁₁⟩ : ∃ H, heavy (degree₁₁ α β R₁ C₁) h = H := ⟨_, rfl⟩
  have s₁₀ : ∑ u, degree₁₀ α R₀ C₁ u = R₀.card + C₁.card := by
    simp only [degree₁₀, sum_add_distrib]
    exact congrArg₂ (· + ·) (sum_card_fibre (fun a => Equiv.mulLeft (α a)⁻¹) R₀)
      (sum_card_fibre (fun _ => Equiv.refl G) C₁)
  have s₀₁ : ∑ v, degree₀₁ β R₁ C₀ v = R₁.card + C₀.card := by
    simp only [degree₀₁, sum_add_distrib]
    exact congrArg₂ (· + ·) (sum_card_fibre (fun _ => Equiv.refl G) R₁)
      (sum_card_fibre (fun b => Equiv.mulRight (β b)⁻¹) C₀)
  have b₀₀ := mul_card_heavy_le (degree₀₀ R₀ C₀) h
  have b₁₀ := mul_card_heavy_le (degree₁₀ α R₀ C₁) h
  have b₀₁ := mul_card_heavy_le (degree₀₁ β R₁ C₀) h
  have b₁₁ := mul_card_heavy_le (degree₁₁ α β R₁ C₁) h
  rw [sum_degree₀₀, Nat.cast_add, hH₀₀] at b₀₀
  rw [s₁₀, Nat.cast_add, hH₁₀] at b₁₀
  rw [s₀₁, Nat.cast_add, hH₀₁] at b₀₁
  rw [sum_degree₁₁, Nat.cast_add, hH₁₁] at b₁₁
  have small : ∀ H : Finset G, h * H.card ≤ R₀.card + C₀.card + R₁.card + C₁.card →
      (H.card : ℝ) ≤ η := fun H hH =>
    ((le_mul_of_one_le_left (Nat.cast_nonneg _) hh).trans hH).trans hN
  have e₀₀ : (H₀₀.card : ℝ) ≤ η := small _ (by linarith)
  have e₁₀ : (H₁₀.card : ℝ) ≤ η := small _ (by linarith)
  have e₀₁ : (H₀₁.card : ℝ) ≤ η := small _ (by linarith)
  have e₁₁ : (H₁₁.card : ℝ) ≤ η := small _ (by linarith)
  have cardAB : (Fintype.card (A × B) : ℝ) ≤ D ^ 2 := by
    rw [pow_two, Fintype.card_prod, Nat.cast_mul]
    exact mul_le_mul hA hB (Nat.cast_nonneg _) hD
  have hE₀ : (#({q | q.1 ∈ V₀} : Finset (G × A × B)) : ℝ) ≤ D ^ 2 * V₀.card :=
    card_le_mul_of_injective_fibres Prod.fst Prod.snd (fun _ => univ) (sq_nonneg D)
      (fun q hq => (mem_filter.1 hq).2) (fun _ _ => mem_univ _) (fun _ _ => cardAB)
      fun q _ q' _ h1 h2 => Prod.ext h1 h2
  have hE₁ : (#({q | α q.2.1 * q.1 * β q.2.2 ∈ V₁} : Finset (G × A × B)) : ℝ) ≤ D ^ 2 * V₁.card :=
    card_le_mul_of_injective_fibres (fun q => α q.2.1 * q.1 * β q.2.2) Prod.snd (fun _ => univ)
      (sq_nonneg D) (fun q hq => (mem_filter.1 hq).2) (fun _ _ => mem_univ _) (fun _ _ => cardAB)
      fun q _ q' _ h1 h2 => Prod.ext (by simpa [h2] using h1) h2
  have hPr : (#({q | (q.1, q.2.1) ∈ R₀ ∧ (q.1 * β q.2.2, q.2.1) ∈ R₁} : Finset (G × A × B)) : ℝ)
      ≤ e * (R₀.card + R₁.card) := hβ.card_parallel_le R₀ R₁ (by linarith) (by linarith)
  have hPc : (#({q | (q.1, q.2.2) ∈ C₀ ∧ (α q.2.1 * q.1, q.2.2) ∈ C₁} : Finset (G × A × B)) : ℝ)
      ≤ e * (C₀.card + C₁.card) := by
    refine le_trans (Nat.cast_le.2 (card_le_card_of_injOn (fun q => (q.1, q.2.2, q.2.1))
      (fun q hq => by simpa using hq) fun q _ q' _ h1 => ?_))
      (hα.card_parallel_le C₀ C₁ (by linarith) (by linarith))
    simp only [Prod.mk.injEq] at h1
    exact Prod.ext h1.1 (Prod.ext h1.2.2 h1.2.1)
  have hX₀₀ : (#({q | (q.1, q.2.1) ∈ R₀ ∧ (q.1, q.2.2) ∈ C₀ ∧ q.1 ∉ H₀₀} : Finset (G × A × B)) : ℝ)
      ≤ h * R₀.card :=
    card_le_mul_of_injective_fibres (fun q => (q.1, q.2.1)) (fun q => q.2.2)
      (fun x => {b | (x.1, b) ∈ C₀}) hh0.le (fun q hq => (mem_filter.1 hq).2.1)
      (fun q hq => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hq).2.2.1⟩)
      (fun q hq => le_of_notMem_heavy (L := degree₀₀ R₀ C₀) (g := q.1)
        (hH₀₀ ▸ (mem_filter.1 hq).2.2.2) le_add_self)
      fun q _ q' _ h1 h2 => by
        simp only [Prod.mk.injEq] at h1
        exact Prod.ext h1.1 (Prod.ext h1.2 h2)
  have hX₁₀ : (#({q | (q.1, q.2.1) ∈ R₀ ∧ (α q.2.1 * q.1, q.2.2) ∈ C₁ ∧ α q.2.1 * q.1 ∉ H₁₀} :
      Finset (G × A × B)) : ℝ) ≤ h * R₀.card :=
    card_le_mul_of_injective_fibres (fun q => (q.1, q.2.1)) (fun q => q.2.2)
      (fun x => {b | (α x.2 * x.1, b) ∈ C₁}) hh0.le (fun q hq => (mem_filter.1 hq).2.1)
      (fun q hq => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hq).2.2.1⟩)
      (fun q hq => le_of_notMem_heavy (L := degree₁₀ α R₀ C₁) (g := α q.2.1 * q.1)
        (hH₁₀ ▸ (mem_filter.1 hq).2.2.2) le_add_self)
      fun q _ q' _ h1 h2 => by
        simp only [Prod.mk.injEq] at h1
        exact Prod.ext h1.1 (Prod.ext h1.2 h2)
  have hX₀₁ : (#({q | (q.1, q.2.2) ∈ C₀ ∧ (q.1 * β q.2.2, q.2.1) ∈ R₁ ∧ q.1 * β q.2.2 ∉ H₀₁} :
      Finset (G × A × B)) : ℝ) ≤ h * C₀.card :=
    card_le_mul_of_injective_fibres (fun q => (q.1, q.2.2)) (fun q => q.2.1)
      (fun x => {a | (x.1 * β x.2, a) ∈ R₁}) hh0.le (fun q hq => (mem_filter.1 hq).2.1)
      (fun q hq => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hq).2.2.1⟩)
      (fun q hq => le_of_notMem_heavy (L := degree₀₁ β R₁ C₀) (g := q.1 * β q.2.2)
        (hH₀₁ ▸ (mem_filter.1 hq).2.2.2) le_self_add)
      fun q _ q' _ h1 h2 => by
        simp only [Prod.mk.injEq] at h1
        exact Prod.ext h1.1 (Prod.ext h2 h1.2)
  have hX₁₁ : (#({q | (q.1 * β q.2.2, q.2.1) ∈ R₁ ∧ (α q.2.1 * q.1, q.2.2) ∈ C₁ ∧
      α q.2.1 * q.1 * β q.2.2 ∉ H₁₁} : Finset (G × A × B)) : ℝ) ≤ h * R₁.card :=
    card_le_mul_of_injective_fibres (fun q => (q.1 * β q.2.2, q.2.1)) (fun q => q.2.2)
      (fun x => {b | (α x.2 * x.1 * (β b)⁻¹, b) ∈ C₁}) hh0.le
      (fun q hq => (mem_filter.1 hq).2.1)
      (fun q hq => mem_filter.2 ⟨mem_univ _, by
        simpa [mul_assoc] using (mem_filter.1 hq).2.2.1⟩)
      (fun q hq => le_of_notMem_heavy (L := degree₁₁ α β R₁ C₁) (g := α q.2.1 * q.1 * β q.2.2)
        (hH₁₁ ▸ (mem_filter.1 hq).2.2.2) (by
        simp only [degree₁₁, mul_assoc]
        exact le_add_self))
      fun q _ q' _ h1 h2 => by
        simp only [Prod.mk.injEq, h2, mul_left_inj] at h1
        exact Prod.ext h1.1 (Prod.ext h1.2 h2)
  have hK₁ : (#({q | q.1 ∈ H₀₀ ∧ α q.2.1 * q.1 ∈ H₁₀} : Finset (G × A × B)) : ℝ)
      ≤ D * (e * (H₀₀.card + H₁₀.card)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hα H₀₀ H₁₀ e₀₀ e₁₀) hD)
    refine card_le_mul_of_injective_fibres (fun q => (q.1, q.2.1)) (fun q => q.2.2)
      (fun _ => univ) hD
      (fun q hq => mem_filter.2 ⟨mem_product.2 ⟨(mem_filter.1 hq).2.1, mem_univ _⟩,
        (mem_filter.1 hq).2.2⟩) (fun _ _ => mem_univ _) (fun _ _ => hB)
      fun q _ q' _ h1 h2 => ?_
    simp only [Prod.mk.injEq] at h1
    exact Prod.ext h1.1 (Prod.ext h1.2 h2)
  have hK₂ : (#({q | q.1 ∈ H₀₀ ∧ q.1 * β q.2.2 ∈ H₀₁} : Finset (G × A × B)) : ℝ)
      ≤ D * (e * (H₀₀.card + H₀₁.card)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hβ H₀₀ H₀₁ e₀₀ e₀₁) hD)
    refine card_le_mul_of_injective_fibres (fun q => (q.1, q.2.2)) (fun q => q.2.1)
      (fun _ => univ) hD
      (fun q hq => mem_filter.2 ⟨mem_product.2 ⟨(mem_filter.1 hq).2.1, mem_univ _⟩,
        (mem_filter.1 hq).2.2⟩) (fun _ _ => mem_univ _) (fun _ _ => hA)
      fun q _ q' _ h1 h2 => ?_
    simp only [Prod.mk.injEq] at h1
    exact Prod.ext h1.1 (Prod.ext h2 h1.2)
  have hK₃ : (#({q | q.1 * β q.2.2 ∈ H₀₁ ∧ α q.2.1 * (q.1 * β q.2.2) ∈ H₁₁} :
      Finset (G × A × B)) : ℝ) ≤ D * (e * (H₀₁.card + H₁₁.card)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hα H₀₁ H₁₁ e₀₁ e₁₁) hD)
    refine card_le_mul_of_injective_fibres (fun q => (q.1 * β q.2.2, q.2.1)) (fun q => q.2.2)
      (fun _ => univ) hD
      (fun q hq => mem_filter.2 ⟨mem_product.2 ⟨(mem_filter.1 hq).2.1, mem_univ _⟩,
        (mem_filter.1 hq).2.2⟩) (fun _ _ => mem_univ _) (fun _ _ => hB)
      fun q _ q' _ h1 h2 => ?_
    simp only [Prod.mk.injEq, h2, mul_left_inj] at h1
    exact Prod.ext h1.1 (Prod.ext h1.2 h2)
  have hK₄ : (#({q | α q.2.1 * q.1 ∈ H₁₀ ∧ α q.2.1 * q.1 * β q.2.2 ∈ H₁₁} :
      Finset (G × A × B)) : ℝ) ≤ D * (e * (H₁₀.card + H₁₁.card)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hβ H₁₀ H₁₁ e₁₀ e₁₁) hD)
    refine card_le_mul_of_injective_fibres (fun q => (α q.2.1 * q.1, q.2.2)) (fun q => q.2.1)
      (fun _ => univ) hD
      (fun q hq => mem_filter.2 ⟨mem_product.2 ⟨(mem_filter.1 hq).2.1, mem_univ _⟩,
        (mem_filter.1 hq).2.2⟩) (fun _ _ => mem_univ _) (fun _ _ => hA)
      fun q _ q' _ h1 h2 => ?_
    simp only [Prod.mk.injEq, h2, mul_right_inj] at h1
    exact Prod.ext h1.1 (Prod.ext h2 h1.2)
  have hsub : ∀ (s t : Finset (G × A × B)) (x y : ℝ), (s.card : ℝ) ≤ x → (t.card : ℝ) ≤ y →
      (#(s ∪ t) : ℝ) ≤ x + y := fun s t x y hx hy =>
    le_trans (by exact_mod_cast card_union_le s t) (add_le_add hx hy)
  unfold badSquares
  simp only [hH₀₀, hH₁₀, hH₀₁, hH₁₁]
  refine (hsub _ _ _ _ (hsub _ _ _ _ (hsub _ _ _ _ (hsub _ _ _ _ (hsub _ _ _ _ (hsub _ _ _ _
    (hsub _ _ _ _ (hsub _ _ _ _ (hsub _ _ _ _ (hsub _ _ _ _ (hsub _ _ _ _ hE₀ hE₁) hPr) hPc)
      hX₀₀) hX₁₀) hX₀₁) hX₁₁) hK₁) hK₂) hK₃) hK₄).trans ?_
  have hHH : (H₀₀.card + H₁₀.card + H₀₁.card + H₁₁.card : ℝ) ≤
      2 * (R₀.card + C₀.card + R₁.card + C₁.card) / h := by
    rw [le_div_iff₀ hh0]
    linarith
  have hrest : D * e * (2 * (H₀₀.card + H₁₀.card + H₀₁.card + H₁₁.card)) ≤
      4 * D * e / h * (R₀.card + C₀.card + R₁.card + C₁.card) := by
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hHH (by norm_num)) (mul_nonneg hD he)) (le_of_eq ?_)
    field_simp
    ring
  linarith [mul_nonneg hh0.le n₁, mul_nonneg hh0.le n₂, mul_nonneg hh0.le n₃]

end QuantumTanner
