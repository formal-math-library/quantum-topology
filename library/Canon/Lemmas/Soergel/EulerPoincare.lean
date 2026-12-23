import Canon.Lemmas.Soergel.KoszulChain
import Canon.Lemmas.Soergel.HochschildHomology
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.SuccPred

/-!
# The Euler–Poincaré principle for triply graded homology

The triply graded homology of a complex of graded bimodules is, for a fixed Hochschild degree and
a fixed polynomial degree, the cohomology of a complex of modules: the Hochschild homology of the
terms, with the maps induced by the differential.  Over a field, when these modules are
finite-dimensional and almost all of them vanish, the alternating sum of the dimensions of the
cohomology is the alternating sum of the dimensions of the terms.

## Main statements

* `Soergel.finite_hochschildHomology`, `Soergel.finite_tripleHomology`: both homologies are
  finite-dimensional in a degree in which the complex is.
* `Soergel.subsingleton_hochschildHomology_of_piece`,
  `Soergel.subsingleton_hochschildHomology_of_degree`, `Soergel.subsingleton_tripleHomology`:
  vanishing of the homology.
* `Soergel.finrank_tripleHomology_add`: the dimension of the triply graded homology in one degree
  and the ranks of the two adjacent maps add up to the dimension of the Hochschild homology.
* `Soergel.sum_negOnePow_finrank_tripleHomology`: the Euler–Poincaré principle.
-/

namespace Soergel

open Module

section Ring

variable {k : Type} [CommRing k] {n : ℕ}

/-- The Koszul chains of a degree in which the complex is a finite module form a finite
module. -/
theorem BimoduleComplex.finite_koszulChains (M : BimoduleComplex k n) (i p b : ℤ)
    [Module.Finite k (M.piece p b)] : Module.Finite k (M.koszulChains i p b) :=
  Module.Finite.equiv (M.koszulChainsEquiv i p b).symm

/-- The Koszul chains vanish in a degree in which the complex vanishes. -/
theorem BimoduleComplex.koszulChains_eq_bot_of_piece (M : BimoduleComplex k n) (i : ℤ) {p b : ℤ}
    (h : M.piece p b = ⊥) : M.koszulChains i p b = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun f hf => funext fun I => ?_
  rw [BimoduleComplex.mem_koszulChains] at hf
  by_cases hI : (I.card : ℤ) = i
  · have := (hf I).1 hI
    rw [h] at this
    exact (Submodule.mem_bot k).mp this
  · exact (hf I).2 hI

/-- The Koszul chains vanish in the Hochschild degrees that are negative or exceed the number of
variables. -/
theorem BimoduleComplex.koszulChains_eq_bot_of_degree (M : BimoduleComplex k n) {i : ℤ} (p b : ℤ)
    (h : i < 0 ∨ (n : ℤ) < i) : M.koszulChains i p b = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun f hf => funext fun I => ?_
  rw [BimoduleComplex.mem_koszulChains] at hf
  refine (hf I).2 fun hI => ?_
  have h1 : I.card ≤ n := by
    simpa using Finset.card_le_univ I
  omega

/-- The Hochschild homology vanishes in a degree in which the Koszul chains vanish. -/
theorem subsingleton_hochschildHomology_of_koszulChains (M : BimoduleComplex k n) {i p b : ℤ}
    (h : M.koszulChains i p b = ⊥) : Subsingleton (hochschildHomology M i p b) := by
  have h0 : ∀ x : ↥(M.hochschildCycles i p b), x = 0 := fun x => by
    have hx : (x : Finset (Fin n) → M.carrier) ∈ M.koszulChains i p b :=
      (Submodule.mem_inf.mp x.2).1
    rw [h] at hx
    exact Subtype.ext ((Submodule.mem_bot k).mp hx)
  have hZ : Subsingleton ↥(M.hochschildCycles i p b) := ⟨fun x y => by rw [h0 x, h0 y]⟩
  exact (hochschildHomology.mk_surjective M i p b).subsingleton

/-- The Hochschild homology vanishes in a degree in which the complex vanishes. -/
theorem subsingleton_hochschildHomology_of_piece (M : BimoduleComplex k n) (i : ℤ) {p b : ℤ}
    (h : M.piece p b = ⊥) : Subsingleton (hochschildHomology M i p b) :=
  subsingleton_hochschildHomology_of_koszulChains M (M.koszulChains_eq_bot_of_piece i h)

/-- The Hochschild homology vanishes in the Hochschild degrees that are negative or exceed the
number of variables. -/
theorem subsingleton_hochschildHomology_of_degree (M : BimoduleComplex k n) {i : ℤ} (p b : ℤ)
    (h : i < 0 ∨ (n : ℤ) < i) : Subsingleton (hochschildHomology M i p b) :=
  subsingleton_hochschildHomology_of_koszulChains M (M.koszulChains_eq_bot_of_degree p b h)

/-- The triply graded homology vanishes in a degree in which the Hochschild homology of the
terms vanishes. -/
theorem subsingleton_tripleHomology (M : BimoduleComplex k n) (i p b : ℤ)
    [Subsingleton (hochschildHomology M i p b)] : Subsingleton (tripleHomology M i p b) := by
  have hZ : Subsingleton ↥(LinearMap.ker (hochschildHomologyMap M i p b (b + 1) rfl)) :=
    ⟨fun x y => Subtype.ext (Subsingleton.elim _ _)⟩
  exact (Submodule.mkQ_surjective
    ((LinearMap.range (hochschildHomologyMap M i p (b - 1) b (sub_add_cancel b 1))).submoduleOf
      (LinearMap.ker (hochschildHomologyMap M i p b (b + 1) rfl)))).subsingleton

end Ring

variable {K : Type} [Field K] {n : ℕ}

/-- Over a field, the Hochschild homology is finite-dimensional in a degree in which the complex
is. -/
theorem finite_hochschildHomology (M : BimoduleComplex K n) (i p b : ℤ)
    (h : Module.Finite K (M.piece p b)) : Module.Finite K (hochschildHomology M i p b) := by
  have h1 : Module.Finite K (M.koszulChains i p b) := M.finite_koszulChains i p b
  have h2 : Module.Finite K ↥(M.hochschildCycles i p b) :=
    Submodule.finiteDimensional_of_le (inf_le_left : M.hochschildCycles i p b ≤ _)
  exact Module.Finite.of_surjective (hochschildHomology.mk M i p b)
    (hochschildHomology.mk_surjective M i p b)

/-- Over a field, the triply graded homology is finite-dimensional in a degree in which the
Hochschild homology of the terms is. -/
theorem finite_tripleHomology_of_hochschildHomology (M : BimoduleComplex K n) (i p b : ℤ)
    [Module.Finite K (hochschildHomology M i p b)] : Module.Finite K (tripleHomology M i p b) :=
  Module.Finite.of_surjective
    (Submodule.mkQ
      ((LinearMap.range (hochschildHomologyMap M i p (b - 1) b (sub_add_cancel b 1))).submoduleOf
        (LinearMap.ker (hochschildHomologyMap M i p b (b + 1) rfl))))
    (Submodule.mkQ_surjective _)

/-- Over a field, the triply graded homology is finite-dimensional in a degree in which the
complex is. -/
theorem finite_tripleHomology (M : BimoduleComplex K n) (i p b : ℤ)
    (h : Module.Finite K (M.piece p b)) : Module.Finite K (tripleHomology M i p b) :=
  have := finite_hochschildHomology M i p b h
  finite_tripleHomology_of_hochschildHomology M i p b

/-- The rank of the map that the differential of the complex induces on Hochschild homology,
from the homological degree `b` to the homological degree `b + 1`. -/
noncomputable def hochschildRank (M : BimoduleComplex K n) (i p b : ℤ) : ℕ :=
  finrank K (LinearMap.range (hochschildHomologyMap M i p b (b + 1) rfl))

/-- The rank of the map induced on Hochschild homology between two consecutive homological
degrees. -/
theorem finrank_range_hochschildHomologyMap (M : BimoduleComplex K n) (i p : ℤ) {b b' : ℤ}
    (h : b + 1 = b') :
    finrank K (LinearMap.range (hochschildHomologyMap M i p b b' h)) = hochschildRank M i p b := by
  subst h
  rfl

/-- The map induced on Hochschild homology has rank zero if its source vanishes. -/
theorem hochschildRank_eq_zero_of_left (M : BimoduleComplex K n) (i p b : ℤ)
    [Subsingleton (hochschildHomology M i p b)] : hochschildRank M i p b = 0 := by
  have : Subsingleton ↥(LinearMap.range (hochschildHomologyMap M i p b (b + 1) rfl)) :=
    ⟨fun x y => by
      obtain ⟨x, u, rfl⟩ := x
      obtain ⟨y, v, rfl⟩ := y
      rw [Subsingleton.elim u v]⟩
  exact finrank_zero_of_subsingleton

/-- The map induced on Hochschild homology has rank zero if its target vanishes. -/
theorem hochschildRank_eq_zero_of_right (M : BimoduleComplex K n) (i p b : ℤ)
    [Subsingleton (hochschildHomology M i p (b + 1))] : hochschildRank M i p b = 0 := by
  have : Subsingleton ↥(LinearMap.range (hochschildHomologyMap M i p b (b + 1) rfl)) :=
    ⟨fun x y => Subtype.ext (Subsingleton.elim _ _)⟩
  exact finrank_zero_of_subsingleton

/-- The dimension of the triply graded homology in one degree and the ranks of the maps into and
out of the Hochschild homology of that degree add up to the dimension of the Hochschild
homology. -/
theorem finrank_tripleHomology_add (M : BimoduleComplex K n) (i p b : ℤ)
    [Module.Finite K (hochschildHomology M i p b)] :
    finrank K (tripleHomology M i p b) + hochschildRank M i p (b - 1) + hochschildRank M i p b =
      finrank K (hochschildHomology M i p b) := by
  have hle : LinearMap.range (hochschildHomologyMap M i p (b - 1) b (sub_add_cancel b 1)) ≤
      LinearMap.ker (hochschildHomologyMap M i p b (b + 1) rfl) := by
    rintro _ ⟨z, rfl⟩
    exact LinearMap.mem_ker.mpr
      (BimoduleComplex.hochschildHomologyMap_hochschildHomologyMap M i p _ _ z)
  have h1 := Submodule.finrank_quotient_add_finrank
    ((LinearMap.range (hochschildHomologyMap M i p (b - 1) b (sub_add_cancel b 1))).submoduleOf
      (LinearMap.ker (hochschildHomologyMap M i p b (b + 1) rfl)))
  have h2 : finrank K ↥((LinearMap.range (hochschildHomologyMap M i p (b - 1) b
      (sub_add_cancel b 1))).submoduleOf
        (LinearMap.ker (hochschildHomologyMap M i p b (b + 1) rfl))) =
      hochschildRank M i p (b - 1) := by
    rw [(Submodule.submoduleOfEquivOfLe hle).finrank_eq]
    exact finrank_range_hochschildHomologyMap M i p _
  have h3 := LinearMap.finrank_range_add_finrank_ker (hochschildHomologyMap M i p b (b + 1) rfl)
  rw [h2] at h1
  change finrank K (tripleHomology M i p b) + _ = _ at h1
  unfold hochschildRank at *
  omega

/-- A telescoping sum over an interval of integers. -/
theorem sum_Icc_sub_pred (g : ℤ → ℤ) (a b : ℤ) (h : a ≤ b + 1) :
    ∑ x ∈ Finset.Icc a b, (g x - g (x - 1)) = g b - g (a - 1) := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, b = a - 1 + d := ⟨(b + 1 - a).toNat, by omega⟩
  clear h
  induction d with
  | zero => simp
  | succ d ih =>
    have h' : a ≤ a - 1 + (d : ℤ) + 1 := by omega
    have e : a - 1 + ((d + 1 : ℕ) : ℤ) = a - 1 + (d : ℤ) + 1 := by push_cast; ring
    rw [e, ← Finset.insert_Icc_right_eq_Icc_add_one h', Finset.sum_insert (by simp), ih]
    simp

/-- **The Euler–Poincaré principle for triply graded homology.**  Let `M` be a complex of graded
bimodules over a field whose terms of polynomial degree `p` are finite-dimensional and vanish
outside the homological degrees from `-c` to `c`.  Then, in every Hochschild degree, the
alternating sum over the homological degrees of the dimensions of the triply graded homology of
polynomial degree `p` is the alternating sum of the dimensions of the Hochschild homology of the
terms. -/
theorem sum_negOnePow_finrank_tripleHomology (M : BimoduleComplex K n) (i p c : ℤ)
    (hfin : ∀ b, Module.Finite K (M.piece p b))
    (hbot : ∀ b, (b < -c ∨ c < b) → M.piece p b = ⊥) :
    ∑ b ∈ Finset.Icc (-c) c, ((b.negOnePow : ℤ) * (finrank K (tripleHomology M i p b) : ℤ)) =
      ∑ b ∈ Finset.Icc (-c) c,
        ((b.negOnePow : ℤ) * (finrank K (hochschildHomology M i p b) : ℤ)) := by
  have hF : ∀ b, Module.Finite K (hochschildHomology M i p b) := fun b =>
    finite_hochschildHomology M i p b (hfin b)
  have hS : ∀ b, (b < -c ∨ c < b) → Subsingleton (hochschildHomology M i p b) := fun b hb =>
    subsingleton_hochschildHomology_of_piece M i (hbot b hb)
  rcases lt_or_ge c (-c - 1) with hc | hc
  · rw [Finset.Icc_eq_empty (by omega : ¬ (-c ≤ c))]
    simp
  have key : ∀ b : ℤ, ((b.negOnePow : ℤ) * (finrank K (hochschildHomology M i p b) : ℤ)) -
      ((b.negOnePow : ℤ) * (finrank K (tripleHomology M i p b) : ℤ)) =
      (b.negOnePow : ℤ) * (hochschildRank M i p b : ℤ) -
        ((b - 1).negOnePow : ℤ) * (hochschildRank M i p (b - 1) : ℤ) := by
    intro b
    have h := finrank_tripleHomology_add M i p b
    have hs : (((b - 1).negOnePow : ℤˣ) : ℤ) = -((b.negOnePow : ℤˣ) : ℤ) := by
      rw [Int.negOnePow_sub, Int.negOnePow_one]
      simp
    rw [hs, ← h]
    push_cast
    ring
  have h1 : hochschildRank M i p c = 0 := by
    have := hS (c + 1) (Or.inr (by omega))
    exact hochschildRank_eq_zero_of_right M i p c
  have h2 : hochschildRank M i p (-c - 1) = 0 := by
    have := hS (-c - 1) (Or.inl (by omega))
    exact hochschildRank_eq_zero_of_left M i p (-c - 1)
  have hsum : ∑ b ∈ Finset.Icc (-c) c,
      (((b.negOnePow : ℤ) * (finrank K (hochschildHomology M i p b) : ℤ)) -
        ((b.negOnePow : ℤ) * (finrank K (tripleHomology M i p b) : ℤ))) = 0 := by
    rw [Finset.sum_congr rfl fun b _ => key b,
      sum_Icc_sub_pred (fun b => (b.negOnePow : ℤ) * (hochschildRank M i p b : ℤ)) (-c) c
        (by omega), h1, h2]
    simp
  rw [Finset.sum_sub_distrib] at hsum
  exact (sub_eq_zero.mp hsum).symm

end Soergel
