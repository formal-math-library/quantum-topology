import Canon.Other.Proofs.Lemmas.Category.Modular.WeaklyIntegralTables
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FinCases

/-!
# Twelve small fusion tables

The fusion numbers of twelve modular categories, in the numberings described at each definition,
and the relation of having a given table. Two numbers, the sum of all fusion numbers and the sum of
the products `N i i j * N j j j`, tell the twelve tables apart.

## Main definitions

* `Canon.HasFusionTable`: fusion numbers are those of a table after relabelling.
* `Canon.primeFusionTable`: the twelve tables.

## Main results

* `Canon.primeFusionTable_injective_of_hasFusionTable`: no fusion numbers have two of the tables.
-/

namespace Canon

variable {ι ι' : Type*}

/-- The fusion numbers `m` are those of the table `T` in some numbering of the labels. -/
def HasFusionTable (m : ι → ι → ι → ℕ) {n : ℕ} (T : Fin n → Fin n → Fin n → ℕ) : Prop :=
  ∃ e : Fin n ≃ ι, ∀ i j l, m (e i) (e j) (e l) = T i j l

/-- Having a table does not depend on the names of the labels. -/
theorem HasFusionTable.of_equiv {m : ι → ι → ι → ℕ} {m' : ι' → ι' → ι' → ℕ} (f : ι ≃ ι')
    (hf : ∀ a b c, m' (f a) (f b) (f c) = m a b c) {n : ℕ} {T : Fin n → Fin n → Fin n → ℕ}
    (h : HasFusionTable m T) : HasFusionTable m' T :=
  let ⟨e, he⟩ := h
  ⟨e.trans f, fun i j l => (hf _ _ _).trans (he i j l)⟩

/-- Two systems of fusion numbers with one table differ by a bijection of the labels. -/
theorem HasFusionTable.exists_equiv {m : ι → ι → ι → ℕ} {m' : ι' → ι' → ι' → ℕ} {n : ℕ}
    {T : Fin n → Fin n → Fin n → ℕ} (h : HasFusionTable m T) (h' : HasFusionTable m' T) :
    ∃ f : ι ≃ ι', ∀ a b c, m' (f a) (f b) (f c) = m a b c := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  refine ⟨e.symm.trans e', fun a b c => ?_⟩
  simp only [Equiv.trans_apply, he']
  rw [← he, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply]

/-- The fusion numbers of a cyclic group of order `n`. -/
def cyclicFusion (n : ℕ) (i j l : Fin n) : ℕ :=
  if (i.1 + j.1) % n = l.1 then 1 else 0

/-- The fusion numbers of the Klein four-group. -/
def kleinFusion (i j l : Fin 4) : ℕ :=
  if Nat.xor i.1 j.1 = l.1 then 1 else 0

/-- The fusion numbers of the integer spins `0, 1, …` of `SU(2)` at an odd level `k`, the category
`PSU(2)` at level `k`, in the order of the spins, for `n = (k + 1) / 2`. -/
def evenSpinFusion (k : ℕ) {n : ℕ} (a b c : Fin n) : ℕ :=
  if a.1 ≤ b.1 + c.1 ∧ b.1 ≤ a.1 + c.1 ∧ c.1 ≤ a.1 + b.1 ∧ a.1 + b.1 + c.1 ≤ k then 1 else 0

/-- The fusion numbers of `PSU(3)` at level four, in the numbering
`(0, 0), (1, 1), (3, 0), (0, 3), (2, 2)` of its highest weights. -/
def psuThreeFourFusion : Fin 5 → Fin 5 → Fin 5 → ℕ :=
  ![![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]],
    ![![0, 1, 0, 0, 0], ![1, 2, 1, 1, 1], ![0, 1, 1, 0, 1], ![0, 1, 0, 1, 1], ![0, 1, 1, 1, 1]],
    ![![0, 0, 1, 0, 0], ![0, 1, 1, 0, 1], ![0, 0, 0, 1, 1], ![1, 1, 0, 0, 0], ![0, 1, 0, 1, 0]],
    ![![0, 0, 0, 1, 0], ![0, 1, 0, 1, 1], ![1, 1, 0, 0, 0], ![0, 0, 1, 0, 1], ![0, 1, 1, 0, 0]],
    ![![0, 0, 0, 0, 1], ![0, 1, 1, 1, 1], ![0, 1, 0, 1, 0], ![0, 1, 1, 0, 0], ![1, 1, 0, 0, 1]]]

/-- The tables of the twelve prime modular categories of rank between two and five: `PSU(2)₃` and
the semion category, `SU(3)₁`, Ising and `PSU(2)₅`, `SU(4)₁`, `SO(8)₁` and `PSU(2)₇`, `SU(5)₁`,
`SU(2)₄`, `PSU(2)₉` and `PSU(3)₄`. -/
def primeFusionTable : Fin 12 → Σ n : ℕ, Fin n → Fin n → Fin n → ℕ :=
  ![⟨2, evenSpinFusion 3⟩, ⟨2, cyclicFusion 2⟩, ⟨3, cyclicFusion 3⟩, ⟨3, isingFusion⟩,
    ⟨3, evenSpinFusion 5⟩, ⟨4, cyclicFusion 4⟩, ⟨4, kleinFusion⟩, ⟨4, evenSpinFusion 7⟩,
    ⟨5, cyclicFusion 5⟩, ⟨5, suTwoLevelFourFusion⟩, ⟨5, evenSpinFusion 9⟩,
    ⟨5, psuThreeFourFusion⟩]

/-- The sum of all fusion numbers and the sum of the products `m i i j * m j j j`. -/
def fusionSums [Fintype ι] (m : ι → ι → ι → ℕ) : ℕ × ℕ :=
  (∑ i, ∑ j, ∑ l, m i j l, ∑ i, ∑ j, m i i j * m j j j)

/-- The two sums are unchanged by relabelling. -/
theorem fusionSums_eq_of_equiv [Fintype ι] [Fintype ι'] {m : ι → ι → ι → ℕ}
    {m' : ι' → ι' → ι' → ℕ} (f : ι ≃ ι') (hf : ∀ a b c, m' (f a) (f b) (f c) = m a b c) :
    fusionSums m' = fusionSums m := by
  simp only [fusionSums, ← hf]
  refine Prod.ext ((f.sum_comp fun a => ∑ j, ∑ l, m' a j l).symm.trans ?_)
    ((f.sum_comp fun a => ∑ j, m' a a j * m' j j j).symm.trans ?_)
  · exact Finset.sum_congr rfl fun a _ => (f.sum_comp fun b => ∑ l, m' (f a) b l).symm.trans
      (Finset.sum_congr rfl fun b _ => (f.sum_comp fun c => m' (f a) (f b) c).symm)
  · exact Finset.sum_congr rfl fun a _ =>
      (f.sum_comp fun b => m' (f a) (f a) b * m' b b b).symm

/-- No fusion numbers have two of the twelve tables. -/
theorem primeFusionTable_injective_of_hasFusionTable {m : ι → ι → ι → ℕ} {a b : Fin 12}
    (ha : HasFusionTable m (primeFusionTable a).2) (hb : HasFusionTable m (primeFusionTable b).2) :
    a = b := by
  have key : ∀ p q : Fin 12, fusionSums (primeFusionTable p).2 = fusionSums (primeFusionTable q).2 →
      p = q := by decide +kernel
  obtain ⟨e, he⟩ := ha
  obtain ⟨e', he'⟩ := hb
  refine key a b ?_
  refine (fusionSums_eq_of_equiv (e'.trans e.symm) fun i j l => ?_)
  simp only [Equiv.trans_apply, ← he', ← he, Equiv.apply_symm_apply]

end Canon
