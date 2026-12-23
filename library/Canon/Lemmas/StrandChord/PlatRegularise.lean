/-
The regularising factors of the braid part of a plat die under its closing map.
-/
import Canon.Lemmas.StrandChord.ChordSumBelow
import Canon.Lemmas.RingTheory.GradedCompletionExpMul

/-!
# Regularising factors under a plat closing map

The braid part of a plat with `2 * n` strands is closed by caps on the pairs of places
`2 * k`, `2 * k + 1` at the top and by cups on the same pairs of places at the bottom.  A closing
map `κ` of this kind obeys a cap rule (an upper factor cabled along the two strands of a cap may
lose these two strands), a cup rule, and kills the chord of a cap at the top and the chord of a
cup at the bottom.  The sum `C j` of the chords from the places below `j` to the place `j` is a
sum of chords cabled along the pairs below `j`, plus the chord of the pair of `j` when `j` is
odd; so every map with these four rules kills the products with an upper factor `C j`, and the
products with a lower factor `C j` carried to the strands by the permutation of the braid.
Degree by degree it then does not see the regularising factors `exp (∑ λ j • C j)` at the top
and at the bottom.

The rules enter as hypotheses on an arbitrary linear map, so that the results apply to every
closing map that has them.

* `StrandChord.ChordAlgebra.map_chordSum_mul_eq_zero`,
  `StrandChord.ChordAlgebra.map_mul_pull_chordSum_eq_zero`: the products with a factor `C j`
  are killed.
* `GradedCompletion.map_component_exp_mul`, `GradedCompletion.map_component_mul_exp`,
  `GradedCompletion.map_component_exp_mul_mul_exp`: a linear map that kills the products with
  a factor `y` does not see the factor `exp y`.
* `StrandChord.CompletedChordAlgebra.map_component_regularise`: the regularising factors are
  not seen.
-/

namespace StrandChord

namespace ChordAlgebra

open Diagram

variable (R : Type*) [CommRing R] {ι : Type*} [DecidableEq ι] [Fintype ι]
  {V : Type*} [AddCommGroup V] [Module R V]

/-- A linear map on the algebra of chord diagrams that takes the same value on an element cabled
along a map with `g a = g b` and on the same element with the strands `a` and `b` deleted kills
the sum of the chords from `a` and from `b` to a third strand. -/
theorem map_chord_add_chord_eq_zero (φ : ChordAlgebra R ι →ₗ[R] V) {a b c : ι} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c)
    (h : ∀ g : ι → Option (Fin 2), g a = g b → ∀ C : ChordAlgebra R (Fin 2),
      φ (pull R g C) = φ (pull R (fun x => if x = a ∨ x = b then none else g x) C)) :
    φ (of R ι (chord a c)) + φ (of R ι (chord b c)) = 0 := by
  classical
  set g : ι → Option (Fin 2) :=
    fun x => if x = a ∨ x = b then some 0 else if x = c then some 1 else none with hg
  have hgab : g a = g b := by simp [hg]
  have h1 := h g hgab (of R (Fin 2) (chord 0 1))
  have h0 : Finset.univ.filter (fun x => g x = some (0 : Fin 2)) = {a, b} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, hg]
    by_cases hx : x = a ∨ x = b
    · simp [hx]
    · rw [if_neg hx]
      refine iff_of_false ?_ hx
      split_ifs <;> simp
  have h1' : Finset.univ.filter (fun x => g x = some (1 : Fin 2)) = {c} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hg]
    by_cases hx : x = a ∨ x = b
    · rcases hx with rfl | rfl
      · simp [hac]
      · simp [hbc]
    · by_cases hxc : x = c
      · subst hxc
        simp [hac.symm, hbc.symm]
      · simp [hx, hxc]
  have h2 : Finset.univ.filter
      (fun x => (if x = a ∨ x = b then none else g x) = some (0 : Fin 2)) = ∅ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, hg]
    by_cases hx : x = a ∨ x = b
    · simp [hx]
    · rw [if_neg hx, if_neg hx]
      split_ifs <;> simp
  rw [pull_of_chord R g (by decide : (0 : Fin 2) ≠ 1),
    pull_of_chord R _ (by decide : (0 : Fin 2) ≠ 1), h0, h1', h2, Finset.sum_empty, map_zero,
    Finset.sum_pair hab, Finset.sum_singleton, Finset.sum_singleton, map_add] at h1
  exact h1

/-- A sum over the places below `j`, for `2 * n` places in the pairs `ev k`, `od k` of an even
place and the next one, vanishes when the two terms of every pair below `j` cancel and the term
of the partner of `j`, if it is below `j`, is zero. -/
theorem sum_filter_lt_eq_zero {n : ℕ} {M : Type*} [AddCommMonoid M] (ev od : Fin n → Fin (2 * n))
    (hev : ∀ k, (ev k : ℕ) = 2 * k) (hod : ∀ k, (od k : ℕ) = 2 * k + 1) (j : Fin (2 * n))
    (H : Fin (2 * n) → M) (hpair : ∀ k, od k < j → H (ev k) + H (od k) = 0)
    (hself : ∀ k, od k = j → H (ev k) = 0) :
    ∑ i ∈ Finset.univ.filter (· < j), H i = 0 := by
  have key : ∀ t : ℕ, 2 * t ≤ (j : ℕ) →
      ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * n) => (i : ℕ) < 2 * t), H i = 0 := by
    intro t
    induction t with
    | zero =>
      intro _
      simp
    | succ t ih =>
      intro ht
      have htn : t < n := by
        have := j.2
        omega
      have he : (ev ⟨t, htn⟩ : ℕ) = 2 * t := hev _
      have ho : (od ⟨t, htn⟩ : ℕ) = 2 * t + 1 := hod _
      have hset : Finset.univ.filter (fun i : Fin (2 * n) => (i : ℕ) < 2 * (t + 1)) =
          insert (ev ⟨t, htn⟩) (insert (od ⟨t, htn⟩)
            (Finset.univ.filter (fun i : Fin (2 * n) => (i : ℕ) < 2 * t))) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
          he, ho]
        omega
      have h1 : od ⟨t, htn⟩ ∉
          Finset.univ.filter (fun i : Fin (2 * n) => (i : ℕ) < 2 * t) := by
        simp [ho]
      have h2 : ev ⟨t, htn⟩ ∉ insert (od ⟨t, htn⟩)
          (Finset.univ.filter (fun i : Fin (2 * n) => (i : ℕ) < 2 * t)) := by
        simp [Fin.ext_iff, he, ho]
      rw [hset, Finset.sum_insert h2, Finset.sum_insert h1, ← add_assoc,
        hpair ⟨t, htn⟩ (by rw [Fin.lt_def, ho]; omega), zero_add, ih (by omega)]
  obtain ⟨t, ht | ht⟩ := Nat.even_or_odd' (j : ℕ)
  · have hset : Finset.univ.filter (· < j) =
        Finset.univ.filter (fun i : Fin (2 * n) => (i : ℕ) < 2 * t) := by
      ext i
      simp [Fin.lt_def, ht]
    rw [hset]
    exact key t (by omega)
  · have htn : t < n := by
      have := j.2
      omega
    have he : (ev ⟨t, htn⟩ : ℕ) = 2 * t := hev _
    have ho : (od ⟨t, htn⟩ : ℕ) = 2 * t + 1 := hod _
    have hset : Finset.univ.filter (· < j) = insert (ev ⟨t, htn⟩)
        (Finset.univ.filter (fun i : Fin (2 * n) => (i : ℕ) < 2 * t)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
        he, Fin.lt_def, ht]
      omega
    have h1 : ev ⟨t, htn⟩ ∉
        Finset.univ.filter (fun i : Fin (2 * n) => (i : ℕ) < 2 * t) := by
      simp [he]
    rw [hset, Finset.sum_insert h1, key t (by omega), add_zero]
    exact hself ⟨t, htn⟩ (Fin.ext (by rw [ho, ht]))

variable {R}

/-- A linear map `κ` on the algebra of chord diagrams on `2 * n` strands that obeys the cap
rule for the pairs of places `ev k`, `od k` (an upper factor cabled along these two strands may
be replaced by the factor with the two strands deleted) and kills the products with the chord
of a pair as the upper factor, kills the products whose upper factor is the sum of the chords
from the places below `j` to the place `j`. -/
theorem map_chordSum_mul_eq_zero {n : ℕ} (κ : ChordAlgebra R (Fin (2 * n)) →ₗ[R] V)
    (ev od : Fin n → Fin (2 * n)) (hev : ∀ k, (ev k : ℕ) = 2 * k)
    (hod : ∀ k, (od k : ℕ) = 2 * k + 1)
    (hcap : ∀ (k₀ : Fin n) (g : Fin (2 * n) → Option (Fin 2)), g (ev k₀) = g (od k₀) →
      ∀ (C : ChordAlgebra R (Fin 2)) (X : ChordAlgebra R (Fin (2 * n))),
        κ (pull R g C * X) =
          κ (pull R (fun a => if a = ev k₀ ∨ a = od k₀ then none else g a) C * X))
    (htop : ∀ (k₀ : Fin n) (X : ChordAlgebra R (Fin (2 * n))),
      κ (of R (Fin (2 * n)) (chord (ev k₀) (od k₀)) * X) = 0)
    (j : Fin (2 * n)) (X : ChordAlgebra R (Fin (2 * n))) : κ (chordSum R j * X) = 0 := by
  unfold chordSum
  rw [Finset.sum_mul, map_sum]
  refine sum_filter_lt_eq_zero ev od hev hod j
    (fun i => κ (of R (Fin (2 * n)) (chord i j) * X)) (fun k hk => ?_) (fun k hk => ?_)
  · have hne : ev k ≠ od k := fun h => by
      have := congrArg Fin.val h
      rw [hev, hod] at this
      omega
    have hej : ev k ≠ j := fun h => by
      rw [Fin.lt_def, hod, ← h, hev] at hk
      omega
    exact map_chord_add_chord_eq_zero R (κ ∘ₗ LinearMap.mulRight R X) hne hej (ne_of_lt hk)
      fun g hg C => hcap k g hg C X
  · rw [← hk]
    exact htop k X

/-- A linear map `κ` on the algebra of chord diagrams on `2 * n` strands that obeys the cup
rule for the strands `τ (ev k)`, `τ (od k)` (a lower factor cabled along these two strands may
be replaced by the factor with the two strands deleted) and kills the products with the chord
of such a pair as the lower factor, kills the products whose lower factor is the sum of the
chords from the places below `j` to the place `j`, carried to the strands by `τ`. -/
theorem map_mul_pull_chordSum_eq_zero {n : ℕ} (κ : ChordAlgebra R (Fin (2 * n)) →ₗ[R] V)
    (ev od : Fin n → Fin (2 * n)) (hev : ∀ k, (ev k : ℕ) = 2 * k)
    (hod : ∀ k, (od k : ℕ) = 2 * k + 1) (τ : Equiv.Perm (Fin (2 * n)))
    (hcup : ∀ (k₀ : Fin n) (g : Fin (2 * n) → Option (Fin 2)), g (τ (ev k₀)) = g (τ (od k₀)) →
      ∀ (X : ChordAlgebra R (Fin (2 * n))) (C : ChordAlgebra R (Fin 2)),
        κ (X * pull R g C) =
          κ (X * pull R (fun a => if a = τ (ev k₀) ∨ a = τ (od k₀) then none else g a) C))
    (hbot : ∀ (k₀ : Fin n) (X : ChordAlgebra R (Fin (2 * n))),
      κ (X * of R (Fin (2 * n)) (chord (τ (ev k₀)) (τ (od k₀)))) = 0)
    (j : Fin (2 * n)) (X : ChordAlgebra R (Fin (2 * n))) :
    κ (X * pull R (fun a => some (τ.symm a)) (chordSum R j)) = 0 := by
  rw [pull_symm_chordSum, Finset.mul_sum, map_sum]
  refine sum_filter_lt_eq_zero ev od hev hod j
    (fun i => κ (X * of R (Fin (2 * n)) (chord (τ i) (τ j)))) (fun k hk => ?_) (fun k hk => ?_)
  · have hne : ev k ≠ od k := fun h => by
      have := congrArg Fin.val h
      rw [hev, hod] at this
      omega
    have hej : ev k ≠ j := fun h => by
      rw [Fin.lt_def, hod, ← h, hev] at hk
      omega
    exact map_chord_add_chord_eq_zero R (κ ∘ₗ LinearMap.mulLeft R X)
      (fun h => hne (τ.injective h)) (fun h => hej (τ.injective h))
      (fun h => (ne_of_lt hk) (τ.injective h)) fun g hg C => hcup k g hg X C
  · rw [← hk]
    exact hbot k X

end ChordAlgebra

end StrandChord

namespace GradedCompletion

variable {R A V : Type*} [CommRing R] [Algebra ℚ R] [Ring A] [Algebra R A] [AddCommGroup V]
  [Module R V] {𝒜 : ℕ → Submodule R A} [SetLike.GradedMonoid 𝒜]

/-- A linear map that kills every term of every product with the upper factor `y`, an element
without a term of degree `0`, does not see the upper factor `exp y`. -/
theorem map_component_exp_mul (φ : A →ₗ[R] V) {y : GradedCompletion 𝒜}
    (hy0 : component 𝒜 0 y = 0) (hy : ∀ z d, φ (component 𝒜 d (y * z)) = 0)
    (x : GradedCompletion 𝒜) (d : ℕ) :
    φ (component 𝒜 d (exp y * x)) = φ (component 𝒜 d x) := by
  rw [component_exp_mul hy0, map_sum, Finset.sum_eq_single 0]
  · simp
  · intro m _ hm
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    rw [map_smul, pow_succ', mul_assoc, hy, smul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos d)) h

/-- A linear map that kills every term of every product with the lower factor `y`, an element
without a term of degree `0`, does not see the lower factor `exp y`. -/
theorem map_component_mul_exp (φ : A →ₗ[R] V) {y : GradedCompletion 𝒜}
    (hy0 : component 𝒜 0 y = 0) (hy : ∀ z d, φ (component 𝒜 d (z * y)) = 0)
    (x : GradedCompletion 𝒜) (d : ℕ) :
    φ (component 𝒜 d (x * exp y)) = φ (component 𝒜 d x) := by
  rw [component_mul_exp hy0, map_sum, Finset.sum_eq_single 0]
  · simp
  · intro m _ hm
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    rw [map_smul, pow_succ, ← mul_assoc, hy, smul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos d)) h

omit [Algebra ℚ R] in
/-- A linear map that kills the products of the term of degree `1` of `y` with every element,
for `y` homogeneous of degree `1`, kills every term of every product with the upper factor
`y`. -/
theorem map_component_mul_eq_zero_of_left (φ : A →ₗ[R] V) {y : GradedCompletion 𝒜}
    (hy : ∀ d, d ≠ 1 → component 𝒜 d y = 0) (h : ∀ a, φ (component 𝒜 1 y * a) = 0)
    (z : GradedCompletion 𝒜) (d : ℕ) : φ (component 𝒜 d (y * z)) = 0 := by
  rw [component_mul, map_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases hp : p.1 = 1
  · rw [hp, h]
  · rw [hy _ hp, zero_mul, map_zero]

omit [Algebra ℚ R] in
/-- A linear map that kills the products of every element with the term of degree `1` of `y`,
for `y` homogeneous of degree `1`, kills every term of every product with the lower factor
`y`. -/
theorem map_component_mul_eq_zero_of_right (φ : A →ₗ[R] V) {y : GradedCompletion 𝒜}
    (hy : ∀ d, d ≠ 1 → component 𝒜 d y = 0) (h : ∀ a, φ (a * component 𝒜 1 y) = 0)
    (z : GradedCompletion 𝒜) (d : ℕ) : φ (component 𝒜 d (z * y)) = 0 := by
  rw [component_mul, map_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases hp : p.2 = 1
  · rw [hp, h]
  · rw [hy _ hp, mul_zero, map_zero]

/-- A linear map that kills the products with the upper factor the term of degree `1` of `y`
and the products with the lower factor the term of degree `1` of `y'`, for `y` and `y'`
homogeneous of degree `1`, does not see the factors `exp y` above and `exp y'` below. -/
theorem map_component_exp_mul_mul_exp (φ : A →ₗ[R] V) {y y' : GradedCompletion 𝒜}
    (hy : ∀ d, d ≠ 1 → component 𝒜 d y = 0) (hy' : ∀ d, d ≠ 1 → component 𝒜 d y' = 0)
    (h : ∀ a, φ (component 𝒜 1 y * a) = 0) (h' : ∀ a, φ (a * component 𝒜 1 y') = 0)
    (x : GradedCompletion 𝒜) (d : ℕ) :
    φ (component 𝒜 d (exp y * x * exp y')) = φ (component 𝒜 d x) := by
  rw [map_component_mul_exp φ (hy' 0 zero_ne_one) (map_component_mul_eq_zero_of_right φ hy' h'),
    map_component_exp_mul φ (hy 0 zero_ne_one) (map_component_mul_eq_zero_of_left φ hy h)]

end GradedCompletion

namespace StrandChord

namespace CompletedChordAlgebra

open Diagram GradedCompletion

variable {R : Type*} [CommRing R] [Algebra ℚ R] {V : Type*} [AddCommGroup V] [Module R V]

/-- **The regularising factors die under a closing map.**  Let `κ` be a linear map on the
algebra of chord diagrams on the strands `0, …, N - 1` that kills every product whose upper
factor is one of the sums `C j` of the chords from the places below `j` to the place `j`, and
every product whose lower factor is such a sum carried to the strands by the permutation `τ`.
Then, degree by degree, `κ` does not see an upper factor `exp (∑ λ j • C j)` nor a lower factor
`exp (∑ μ j • C j)` carried to the strands by `τ`. -/
theorem map_component_regularise {N : ℕ} (κ : ChordAlgebra R (Fin N) →ₗ[R] V)
    (τ : Equiv.Perm (Fin N))
    (htop : ∀ (j : Fin N) (x : ChordAlgebra R (Fin N)), κ (ChordAlgebra.chordSum R j * x) = 0)
    (hbot : ∀ (j : Fin N) (x : ChordAlgebra R (Fin N)),
      κ (x * ChordAlgebra.pull R (fun a => some (τ.symm a)) (ChordAlgebra.chordSum R j)) = 0)
    (lam mu : Fin N → R) (X : CompletedChordAlgebra R (Fin N)) (d : ℕ) :
    κ (component (ChordAlgebra.degreePart R (Fin N)) d
        (exp (∑ j, lam j • chordSum R j) * X *
          permute R τ (exp (∑ j, mu j • chordSum R j)))) =
      κ (component (ChordAlgebra.degreePart R (Fin N)) d X) := by
  have hpe : permute R τ (exp (∑ j, mu j • chordSum R j)) =
      exp (permute R τ (∑ j, mu j • chordSum R j)) :=
    map_exp _ (ChordAlgebra.pull_mem_degreePart R _) _
  rw [hpe]
  refine map_component_exp_mul_mul_exp κ
    (fun e he => by rw [component_sum_smul_chordSum, if_neg he])
    (fun e he => by rw [component_permute_sum_smul_chordSum, if_neg he]) (fun a => ?_)
    (fun a => ?_) X d
  · rw [component_sum_smul_chordSum, if_pos rfl, Finset.sum_mul, map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [smul_mul_assoc, map_smul, htop, smul_zero]
  · rw [component_permute_sum_smul_chordSum, if_pos rfl, Finset.mul_sum, map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [mul_smul_comm, map_smul, hbot, smul_zero]

end CompletedChordAlgebra

end StrandChord
