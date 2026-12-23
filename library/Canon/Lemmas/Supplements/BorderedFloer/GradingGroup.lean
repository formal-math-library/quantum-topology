/-
The non-commutative grading of the strands algebra.
-/
import Canon.BorderedFloer.StrandsAlgebra
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The grading group of strand diagrams

The group `G'(n)` is the central extension of the relative homology of the line modulo `n` points
by the half-integers, with the linking number as its cocycle.  A strand diagram has a degree in it:
its number of inversions less the multiplicity of its homology class at its initial points, and
this class.  Products multiply degrees, undoing an inversion divides by the central element, and
horizontal strands do not count.

## Main definitions

* `Supplements.BorderedGrading.GradingGroup n`: the group `G'(n)`.
* `Supplements.BorderedGrading.degree`: the degree of a strand diagram.

## Main results

* `Supplements.BorderedGrading.degree_comp`: the degree of a product.
* `Supplements.BorderedGrading.degree_smooth`: the degree after an inversion is undone.
* `Supplements.BorderedGrading.degree_eq_chordDegree`: horizontal strands do not count.
-/

open Finset BorderedFloer BorderedFloer.Strand

namespace Supplements.BorderedGrading

variable {n : ℕ}

/-- The multiplicity in `α` of the interval that ends at the point `p`; zero for the two half lines
outside the points. -/
def below (α : Fin (n - 1) → ℤ) (p : ℕ) : ℤ :=
  ∑ i : Fin (n - 1), if (i : ℕ) + 1 = p then α i else 0

/-- Twice the multiplicity of a point in `α`: the sum of those of the two intervals next to it. -/
def twiceMultiplicity (α : Fin (n - 1) → ℤ) (p : ℕ) : ℤ :=
  below α p + below α (p + 1)

/-- Twice the linking number of two relative classes: twice the multiplicity of the second one on
the boundary of the first one. -/
def twiceLinking (α β : Fin (n - 1) → ℤ) : ℤ :=
  ∑ p ∈ range n, (below α p - below α (p + 1)) * twiceMultiplicity β p

theorem below_add (α β : Fin (n - 1) → ℤ) (p : ℕ) : below (α + β) p = below α p + below β p := by
  simp only [below, ← sum_add_distrib, Pi.add_apply]
  exact sum_congr rfl fun i _ => by split_ifs <;> simp

theorem below_zero (α : Fin (n - 1) → ℤ) : below α 0 = 0 := by
  simp [below]

theorem below_self (α : Fin (n - 1) → ℤ) : below α n = 0 :=
  sum_eq_zero fun i _ => if_neg (by have := i.2; omega)

theorem twiceMultiplicity_add (α β : Fin (n - 1) → ℤ) (p : ℕ) :
    twiceMultiplicity (α + β) p = twiceMultiplicity α p + twiceMultiplicity β p := by
  simp only [twiceMultiplicity, below_add]
  ring

theorem twiceLinking_add_left (α α' β : Fin (n - 1) → ℤ) :
    twiceLinking (α + α') β = twiceLinking α β + twiceLinking α' β := by
  simp only [twiceLinking, below_add, ← sum_add_distrib]
  exact sum_congr rfl fun p _ => by ring

theorem twiceLinking_add_right (α β β' : Fin (n - 1) → ℤ) :
    twiceLinking α (β + β') = twiceLinking α β + twiceLinking α β' := by
  simp only [twiceLinking, twiceMultiplicity_add, ← sum_add_distrib]
  exact sum_congr rfl fun p _ => by ring

/-- The linking number as a sum of determinants. -/
theorem twiceLinking_eq (α β : Fin (n - 1) → ℤ) :
    twiceLinking α β = ∑ p ∈ range n,
      (below α p * below β (p + 1) - below α (p + 1) * below β p) := by
  have h : ∑ p ∈ range n, (below α p * below β p - below α (p + 1) * below β (p + 1)) = 0 := by
    rw [sum_range_sub' fun p => below α p * below β p]
    simp [below_zero, below_self]
  rw [← add_zero (∑ p ∈ range n, _), ← h, ← sum_add_distrib, twiceLinking]
  exact sum_congr rfl fun p _ => by rw [twiceMultiplicity]; ring

theorem twiceLinking_swap (α β : Fin (n - 1) → ℤ) : twiceLinking β α = -twiceLinking α β := by
  rw [twiceLinking_eq, twiceLinking_eq, ← sum_neg_distrib]
  exact sum_congr rfl fun p _ => by ring

/-- The group `G'(n)`: pairs of a half-integer, kept doubled, and a relative homology class of the
line modulo `n` points, given by its multiplicities on the intervals between neighbours. -/
@[ext]
structure GradingGroup (n : ℕ) where
  /-- Twice the Maslov component. -/
  maslov : ℤ
  /-- The homological component. -/
  homology : Fin (n - 1) → ℤ

namespace GradingGroup

instance : DecidableEq (GradingGroup n) := fun a b =>
  decidable_of_iff (a.maslov = b.maslov ∧ a.homology = b.homology) GradingGroup.ext_iff.symm

instance : Mul (GradingGroup n) :=
  ⟨fun a b => ⟨a.maslov + b.maslov + twiceLinking a.homology b.homology, a.homology + b.homology⟩⟩

instance : One (GradingGroup n) := ⟨⟨0, 0⟩⟩

instance : Inv (GradingGroup n) := ⟨fun a => ⟨-a.maslov, -a.homology⟩⟩

theorem mul_def (a b : GradingGroup n) : a * b =
    ⟨a.maslov + b.maslov + twiceLinking a.homology b.homology, a.homology + b.homology⟩ :=
  rfl

theorem one_def : (1 : GradingGroup n) = ⟨0, 0⟩ := rfl

theorem inv_def (a : GradingGroup n) : a⁻¹ = ⟨-a.maslov, -a.homology⟩ := rfl

theorem twiceLinking_zero_left (α : Fin (n - 1) → ℤ) : twiceLinking 0 α = 0 := by
  simpa using twiceLinking_add_left 0 0 α

instance : Group (GradingGroup n) :=
  Group.ofLeftAxioms
    (fun a b c => by
      simp only [mul_def, twiceLinking_add_left, twiceLinking_add_right, add_assoc]
      congr 1
      ring)
    (fun a => by simp [mul_def, one_def, twiceLinking_zero_left])
    fun a => by
      have h : twiceLinking (-a.homology) a.homology = 0 := by
        have h1 := twiceLinking_swap a.homology a.homology
        have h2 := twiceLinking_add_left a.homology (-a.homology) a.homology
        rw [add_neg_cancel, twiceLinking_zero_left] at h2
        linarith
      simp [mul_def, one_def, inv_def, h]

/-- The distinguished element, with Maslov component one. -/
def lambda : GradingGroup n := ⟨2, 0⟩

/-- The distinguished element is central. -/
theorem lambda_mul (a : GradingGroup n) : lambda * a = a * lambda := by
  have h := twiceLinking_swap a.homology 0
  rw [twiceLinking_zero_left] at h
  simp only [mul_def, lambda, twiceLinking_zero_left]
  rw [show twiceLinking a.homology 0 = 0 by linarith]
  simp [add_comm]

end GradingGroup

/-- The homology class of a strand diagram: the sum of the intervals of its strands. -/
def strandClass (f : Strand n) (i : Fin (n - 1)) : ℤ :=
  ∑ s, (f.1 s).elim 0 fun t => if (s : ℕ) ≤ i ∧ (i : ℕ) < t then 1 else 0

/-- The degree of a strand diagram in `G'(n)`: the number of inversions less the multiplicity of
the class at the initial points, and the class. -/
def degree (f : Strand n) : GradingGroup n :=
  ⟨2 * f.inv - ∑ s ∈ f.source, twiceMultiplicity (strandClass f) s, strandClass f⟩

/-- The strands that cross the interval below a height. -/
theorem below_strandClass (f : Strand n) (p : ℕ) : below (strandClass f) p =
    ∑ s, (f.1 s).elim 0 fun t => if (s : ℕ) < p ∧ p ≤ t then 1 else 0 := by
  by_cases hp : 0 < p ∧ p - 1 < n - 1
  · rw [below, sum_eq_single ⟨p - 1, hp.2⟩]
    · rw [if_pos (by simp; omega), strandClass]
      refine sum_congr rfl fun s _ => ?_
      rcases f.1 s with _ | t
      · rfl
      · exact if_congr (by simp only; omega) rfl rfl
    · exact fun i _ hi => if_neg fun h => hi (Fin.ext (by simp only; omega))
    · simp
  · rw [below, sum_eq_zero fun i _ => if_neg fun h => hp (by have := i.2; omega)]
    refine (sum_eq_zero fun s _ => ?_).symm
    rcases f.1 s with _ | t
    · rfl
    · exact if_neg fun h => hp (by have := t.2; omega)

/-- A sum over the final points is a sum over the strands. -/
theorem sum_target (f : Strand n) (w : Fin n → ℤ) :
    ∑ t ∈ f.target, w t = ∑ s, (f.1 s).elim 0 w := by
  have h : ∀ t, (if t ∈ f.target then w t else 0) = ∑ s, if f.1 s = some t then w t else 0 :=
    fun t => by
      by_cases ht : t ∈ f.target
      · obtain ⟨s, hs⟩ := mem_target.1 ht
        rw [if_pos ht, sum_eq_single s (fun s' _ hs' => if_neg fun e => hs' (f.inj e hs)) (by simp),
          if_pos hs]
      · rw [if_neg ht]
        exact (sum_eq_zero fun s _ => if_neg fun e => ht (mem_target.2 ⟨s, e⟩)).symm
  have h' := sum_ite_mem univ f.target w
  rw [univ_inter] at h'
  rw [← h', sum_congr rfl fun t _ => h t, sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rcases f.1 s with _ | t <;> simp

/-- A sum over the initial points is a sum over the strands. -/
theorem sum_source (f : Strand n) (w : Fin n → ℤ) :
    ∑ s ∈ f.source, w s = ∑ s, (f.1 s).elim 0 fun _ => w s := by
  rw [source, sum_filter]
  refine sum_congr rfl fun s _ => ?_
  rcases f.1 s with _ | t <;> simp

/-- The class counts the initial points and the final points below a height. -/
theorem below_strandClass_eq (f : Strand n) (p : ℕ) : below (strandClass f) p =
    (∑ s ∈ f.source, if (s : ℕ) < p then 1 else 0) -
      ∑ t ∈ f.target, if (t : ℕ) < p then 1 else 0 := by
  rw [below_strandClass, sum_source, sum_target, ← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  rcases h : f.1 s with _ | t
  · rfl
  · have := f.le h
    simp only [Option.elim]
    split_ifs <;> omega

/-- The class only depends on the two sets of ends. -/
theorem strandClass_congr {f g : Strand n} (hs : f.source = g.source) (ht : f.target = g.target)
    (p : ℕ) : below (strandClass f) p = below (strandClass g) p := by
  rw [below_strandClass_eq, below_strandClass_eq, hs, ht]

/-- A class is determined by its multiplicities. -/
theorem eq_of_below {α β : Fin (n - 1) → ℤ} (h : ∀ p, below α p = below β p) : α = β := by
  have key : ∀ (α : Fin (n - 1) → ℤ) (i : Fin (n - 1)), below α (i + 1) = α i := fun α i => by
    rw [below, sum_eq_single i (fun j _ hj => if_neg fun e => hj (Fin.ext (by omega))) (by simp),
      if_pos rfl]
  funext i
  rw [← key α, ← key β, h]

/-- The linking number with the class of a diagram. -/
theorem twiceLinking_strandClass (f : Strand n) (β : Fin (n - 1) → ℤ) :
    twiceLinking (strandClass f) β =
      ∑ t ∈ f.target, twiceMultiplicity β t - ∑ s ∈ f.source, twiceMultiplicity β s := by
  have key : ∀ (S : Finset (Fin n)) (w : ℕ → ℤ), ∑ p ∈ range n,
      (∑ s ∈ S, if (s : ℕ) = p then 1 else 0) * w p = ∑ s ∈ S, w s := fun S w => by
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_eq_single (s : ℕ) (fun p _ hp => by rw [if_neg hp.symm, zero_mul])
      fun h => absurd (mem_range.2 s.2) h, if_pos rfl, one_mul]
  rw [← key f.target, ← key f.source, ← sum_sub_distrib, twiceLinking]
  refine sum_congr rfl fun p _ => ?_
  rw [← sub_mul, below_strandClass_eq, below_strandClass_eq]
  have h : ∀ S : Finset (Fin n), (∑ s ∈ S, if (s : ℕ) < p + 1 then 1 else 0 : ℤ) =
      (∑ s ∈ S, if (s : ℕ) < p then 1 else 0) + ∑ s ∈ S, if (s : ℕ) = p then 1 else 0 :=
    fun S => by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun s _ => by split_ifs <;> omega
  rw [h, h]
  ring

/-- **Products multiply degrees.** -/
theorem degree_comp {f g : Strand n} (h : f.Composable g) :
    degree (f.comp g) = degree f * degree g := by
  obtain ⟨ht, hs⟩ := target_comp h.1
  have hc : strandClass (f.comp g) = strandClass f + strandClass g := eq_of_below fun p => by
    rw [below_add, below_strandClass_eq, below_strandClass_eq, below_strandClass_eq, ht, hs, h.1]
    ring
  rw [GradingGroup.mul_def]
  refine GradingGroup.ext ?_ hc
  simp only [degree, hc, hs, h.2, twiceLinking_strandClass, twiceMultiplicity_add, sum_add_distrib,
    h.1]
  push_cast
  ring

/-- **Undoing an inversion divides by the distinguished element.** -/
theorem degree_smooth {f g : Strand n} (hs : g.source = f.source) (ht : g.target = f.target)
    (hi : g.inv + 1 = f.inv) : degree g = GradingGroup.lambda⁻¹ * degree f := by
  have hc : strandClass g = strandClass f := eq_of_below (strandClass_congr hs ht)
  have h0 : ∀ α : Fin (n - 1) → ℤ, twiceLinking (-0) α = 0 := fun α => by
    rw [neg_zero, GradingGroup.twiceLinking_zero_left]
  refine GradingGroup.ext ?_ (by simp [GradingGroup.mul_def, GradingGroup.inv_def,
    GradingGroup.lambda, degree, hc])
  simp only [GradingGroup.mul_def, GradingGroup.inv_def, GradingGroup.lambda, h0, degree, hc, hs,
    ← hi]
  push_cast
  ring

/-- The contribution of two chords to twice the Maslov component: two for an inversion, less the
multiplicity of the start of the second one in the first one. -/
def chordPair (c d : Fin n × Fin n) : ℤ :=
  2 * (if c.1 < d.1 ∧ d.2 < c.2 then 1 else 0) - (if c.1 < d.1 ∧ d.1 ≤ c.2 then 1 else 0) -
    if c.1 ≤ d.1 ∧ d.1 < c.2 then 1 else 0

/-- The degree of a set of chords. -/
def chordDegree (ρ : Finset (Fin n × Fin n)) : GradingGroup n :=
  ⟨∑ d ∈ ρ, ∑ c ∈ ρ, chordPair c d,
    fun i => ∑ c ∈ ρ, if (c.1 : ℕ) ≤ i ∧ (i : ℕ) < c.2 then 1 else 0⟩

/-- A sum over the moving strands. -/
theorem sum_moving (f : Strand n) (w : Fin n × Fin n → ℤ) : ∑ c ∈ f.moving, w c =
    ∑ s, (f.1 s).elim 0 fun t => if s = t then 0 else w (s, t) := by
  rw [moving, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => ?_
  rcases h : f.1 s with _ | t
  · simp [h]
  · rw [sum_eq_single t (fun t' _ ht' => if_neg fun e => ht' (by simpa [h] using e.1.symm))
      (by simp)]
    by_cases e : s = t <;> simp [h, e]

/-- **Horizontal strands do not count**: the degree is that of the set of moving strands. -/
theorem degree_eq_chordDegree (f : Strand n) : degree f = chordDegree f.moving := by
  refine GradingGroup.ext ?_ (funext fun i => ?_)
  · have hinv : (f.inv : ℤ) = ∑ s', (f.1 s').elim 0 fun t' => ∑ s, (f.1 s).elim 0 fun t =>
        if s < s' ∧ t' < t then 1 else 0 := by
      rw [inv, card_eq_sum_ones, inversions, sum_filter, Fintype.sum_prod_type, sum_comm]
      push_cast
      refine sum_congr rfl fun s' _ => ?_
      rcases h' : f.1 s' with _ | t'
      · exact sum_eq_zero fun s _ => if_neg fun h => by simp [value, h'] at h
      · refine sum_congr rfl fun s _ => ?_
        rcases h : f.1 s with _ | t
        · simp [value, h, h']
        · simp [value, h, h']
    simp only [degree, chordDegree, hinv, sum_source, sum_moving, twiceMultiplicity,
      below_strandClass, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun s' _ => ?_
    rcases h' : f.1 s' with _ | t'
    · simp
    · have h2 := f.le h'
      have key : ∀ s, 2 * ((f.1 s).elim 0 fun t => if s < s' ∧ t' < t then 1 else 0) -
          (((f.1 s).elim 0 fun t => if (s : ℕ) < s' ∧ (s' : ℕ) ≤ t then 1 else 0) +
            (f.1 s).elim 0 fun t => if (s : ℕ) < s' + 1 ∧ (s' : ℕ) + 1 ≤ t then 1 else 0) =
          if s' = t' then 0 else
            (f.1 s).elim 0 fun t => if s = t then 0 else chordPair (s, t) (s', t') := fun s => by
        rcases h : f.1 s with _ | t
        · simp
        · have h1 := f.le h
          have h3 : s = s' ↔ t = t' := ⟨fun e => Option.some.inj (h.symm.trans (e ▸ h')),
            fun e => f.inj h (e ▸ h')⟩
          simp only [Option.elim, chordPair, Fin.lt_def, Fin.le_def, Fin.ext_iff] at h1 h2 h3 ⊢
          split_ifs <;> omega
      simp only [Option.elim_some, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, key]
      split_ifs <;> simp
  · simp only [degree, chordDegree, strandClass, sum_moving]
    refine sum_congr rfl fun s _ => ?_
    rcases f.1 s with _ | t
    · rfl
    · simp only [Option.elim]
      split_ifs <;> omega

end Supplements.BorderedGrading
