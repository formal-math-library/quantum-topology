import Canon.Lemmas.VonNeumann.HyperfiniteUnique.Defs

/-!
# Amplification of matrix units

Part of the proof that two hyperfinite factors of type II₁ are isomorphic: the algebra of one
refinement step. If `e` is a system of matrix units with sum `1`, `v` is a partial isometry from
a projection `f` onto the diagonal unit `e o o`, and `h` is a system of matrix units with sum
`f`, then the operators `e a o * v * h c d * v⋆ * e o b` form a system of matrix units with
sum `1` that refines `e`.

## Main definitions

* `VonNeumannAlgebra.amplifyUnits e v h`: this family for dyadic levels `k` and `j`, indexed by
  the words of length `k + j`; `o` is the word of length `k` with all letters `false`.

## Main statements

* `VonNeumannAlgebra.IsMatrixUnitsOf.reindex`: matrix units may be reindexed along a bijection.
* `VonNeumannAlgebra.IsMatrixUnitsOf.prod`: the amplified family indexed by pairs.
* `VonNeumannAlgebra.IsMatrixUnitsOf.amplifyUnits`: the amplified family indexed by words.
* `VonNeumannAlgebra.IsMatrixUnitsOf.eq_sum_amplifyUnits`: each unit of `e` is the sum of the
  amplified units extending it.
* `VonNeumannAlgebra.mul_mul_mem_unitsSpan_amplifyUnits`: the span of the amplified family
  contains `e a o * v * y * v⋆ * e o b` for `y` in the span of `h`.
* `VonNeumannAlgebra.IsMatrixUnitsOf.eq_sum_corner`: an operator is the sum of its corners.
-/

namespace VonNeumannAlgebra

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section Product

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {e : ι → ι → H →L[ℂ] H} {h : κ → κ → H →L[ℂ] H} {p f v : H →L[ℂ] H}

/-- Matrix units are absorbed on the right by their sum. -/
private theorem IsMatrixUnitsOf.unit_mul_sum (hh : IsMatrixUnitsOf h f) (c d : κ) :
    h c d * f = h c d := by
  rw [← hh.sum_eq, Finset.mul_sum]
  simp [hh.mul]

/-- Matrix units are absorbed on the left by their sum. -/
private theorem IsMatrixUnitsOf.sum_mul_unit (hh : IsMatrixUnitsOf h f) (c d : κ) :
    f * h c d = h c d := by
  rw [← hh.sum_eq, Finset.sum_mul]
  simp [hh.mul]

/-- Matrix units may be reindexed along a bijection of the index set. -/
theorem IsMatrixUnitsOf.reindex (he : IsMatrixUnitsOf e p) (σ : κ ≃ ι) :
    IsMatrixUnitsOf (fun a b => e (σ a) (σ b)) p :=
  ⟨fun i j k l => by simp [he.mul], fun i j => he.star_eq _ _,
    by rw [σ.sum_comp fun i => e i i, he.sum_eq]⟩

/-- An operator is the sum of its corners along a system of matrix units with sum `1`, each
moved to the corner of the index `o`. -/
theorem IsMatrixUnitsOf.eq_sum_corner (he : IsMatrixUnitsOf e 1) (o : ι) (x : H →L[ℂ] H) :
    x = ∑ a, ∑ b, e a o * (e o a * x * e b o) * e o b := by
  have h1 : ∀ a b, e a o * (e o a * x * e b o) * e o b = e a a * x * e b b := fun a b => by
    have h2 : e a o * (e o a * x * e b o) * e o b = e a o * e o a * x * (e b o * e o b) := by
      simp only [mul_assoc]
    rw [h2, he.mul, if_pos rfl, he.mul, if_pos rfl]
  simp only [h1]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, he.sum_eq, one_mul, mul_one]

/-- **Amplification of matrix units.** Let `e` be matrix units with sum `1`, `o` an index,
`v` a partial isometry from a projection `f` to `e o o`, and `h` matrix units with sum `f`. Then
the operators `e a o * v * h c d * v⋆ * e o b`, indexed by pairs, are matrix units with
sum `1`. -/
theorem IsMatrixUnitsOf.prod (he : IsMatrixUnitsOf e 1) (hh : IsMatrixUnitsOf h f) (o : ι)
    (hv : star v * v = f) (hv' : v * star v = e o o) :
    IsMatrixUnitsOf (fun s t : ι × κ => e s.1 o * v * h s.2 t.2 * star v * e o t.1) 1 := by
  have hff : f * f = f := by
    rw [← hh.sum_eq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ => by rw [hh.sum_eq, hh.unit_mul_sum]
  have hvfv : v * f * star v = e o o := by
    rw [← hv, ← mul_assoc, hv', mul_assoc, hv', he.mul, if_pos rfl]
  refine ⟨?_, fun s t => ?_, ?_⟩
  · rintro ⟨a, c⟩ ⟨b, d⟩ ⟨a', c'⟩ ⟨b', d'⟩
    have h1 : e a o * v * h c d * star v * e o b * (e a' o * v * h c' d' * star v * e o b') =
        e a o * v * h c d * star v * (e o b * e a' o) * v * h c' d' * star v * e o b' := by
      simp only [mul_assoc]
    rw [h1, he.mul]
    by_cases hba : b = a'
    · subst hba
      have h2 : e a o * v * h c d * star v * e o o * v * h c' d' * star v * e o b' =
          e a o * v * (h c d * f * (f * h c' d')) * star v * e o b' := by
        rw [← hv', ← hv]
        simp only [mul_assoc]
      rw [if_pos rfl, h2, hh.unit_mul_sum, hh.sum_mul_unit, hh.mul]
      by_cases hdc : d = c'
      · simp [hdc]
      · simp [hdc]
    · simp [hba]
  · simp only [star_mul, star_star, he.star_eq, hh.star_eq, mul_assoc]
  · rw [Fintype.sum_prod_type]
    have h3 : ∀ a : ι, ∑ c : κ, e a o * v * h c c * star v * e o a = e a a := fun a => by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, hh.sum_eq, mul_assoc (e a o),
        mul_assoc (e a o), hvfv, he.mul, if_pos rfl, he.mul, if_pos rfl]
    simp only [h3, he.sum_eq]

end Product


section Words

variable {k j : ℕ} {e : (Fin k → Bool) → (Fin k → Bool) → H →L[ℂ] H}
  {h : (Fin j → Bool) → (Fin j → Bool) → H →L[ℂ] H} {f v : H →L[ℂ] H}

/-- The amplification of the family `e` of level `k` by the family `h` of level `j` through the
operator `v`: the family of level `k + j` with entries `e a o * v * h c d * v⋆ * e o b`, where
the words of length `k + j` are `a` followed by `c` and `b` followed by `d`, and `o` is the word
of length `k` all of whose letters are `false`. -/
noncomputable def amplifyUnits (e : (Fin k → Bool) → (Fin k → Bool) → H →L[ℂ] H) (v : H →L[ℂ] H)
    (h : (Fin j → Bool) → (Fin j → Bool) → H →L[ℂ] H) :
    (Fin (k + j) → Bool) → (Fin (k + j) → Bool) → H →L[ℂ] H :=
  fun s t => e (fun i => s (Fin.castAdd j i)) (fun _ => false) * v *
    h (fun i => s (Fin.natAdd k i)) (fun i => t (Fin.natAdd k i)) * star v *
    e (fun _ => false) (fun i => t (Fin.castAdd j i))

/-- The entries of the amplified family at concatenated words. -/
theorem amplifyUnits_append (e : (Fin k → Bool) → (Fin k → Bool) → H →L[ℂ] H) (v : H →L[ℂ] H)
    (h : (Fin j → Bool) → (Fin j → Bool) → H →L[ℂ] H) (a b : Fin k → Bool)
    (c d : Fin j → Bool) :
    amplifyUnits e v h (Fin.append a c) (Fin.append b d) =
      e a (fun _ => false) * v * h c d * star v * e (fun _ => false) b := by
  simp only [amplifyUnits, Fin.append_left, Fin.append_right]

/-- The amplified family is a system of matrix units with sum `1`. -/
theorem IsMatrixUnitsOf.amplifyUnits (he : IsMatrixUnitsOf e 1) (hh : IsMatrixUnitsOf h f)
    (hv : star v * v = f) (hv' : v * star v = e (fun _ => false) (fun _ => false)) :
    IsMatrixUnitsOf (amplifyUnits e v h) 1 :=
  (he.prod hh (fun _ => false) hv hv').reindex (Fin.appendEquiv k j).symm

/-- Each unit of `e` is the sum of the amplified units that extend it. -/
theorem IsMatrixUnitsOf.eq_sum_amplifyUnits (he : IsMatrixUnitsOf e 1)
    (hh : IsMatrixUnitsOf h f) (hv : star v * v = f)
    (hv' : v * star v = e (fun _ => false) (fun _ => false)) (a b : Fin k → Bool) :
    e a b = ∑ c : Fin j → Bool,
      VonNeumannAlgebra.amplifyUnits e v h (Fin.append a c) (Fin.append b c) := by
  have hvfv : v * f * star v = e (fun _ => false) (fun _ => false) := by
    rw [← hv, ← mul_assoc, hv', mul_assoc, hv', he.mul, if_pos rfl]
  simp only [amplifyUnits_append]
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, hh.sum_eq, mul_assoc (e a _),
    mul_assoc (e a _), hvfv, he.mul, if_pos rfl, he.mul, if_pos rfl]

/-- The amplified units lie in `M` when `e`, `v` and `h` do. -/
theorem amplifyUnits_mem {M : VonNeumannAlgebra H} (he : ∀ a b, e a b ∈ M) (hv : v ∈ M)
    (hh : ∀ c d, h c d ∈ M) (s t : Fin (k + j) → Bool) : amplifyUnits e v h s t ∈ M :=
  mul_mem (mul_mem (mul_mem (mul_mem (he _ _) hv) (hh _ _)) (star_mem hv)) (he _ _)

/-- The span of the amplified family contains `e a o * v * y * v⋆ * e o b` for every `y` in the
span of `h`. -/
theorem mul_mul_mem_unitsSpan_amplifyUnits (e : (Fin k → Bool) → (Fin k → Bool) → H →L[ℂ] H)
    (v : H →L[ℂ] H) {y : H →L[ℂ] H} (hy : y ∈ unitsSpan h) (a b : Fin k → Bool) :
    e a (fun _ => false) * v * y * star v * e (fun _ => false) b ∈
      unitsSpan (amplifyUnits e v h) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨cd, rfl⟩ := hy
    rw [← amplifyUnits_append]
    exact Submodule.subset_span ⟨(_, _), rfl⟩
  | zero => simp
  | add y z _ _ ihy ihz =>
    have h1 : e a (fun _ => false) * v * (y + z) * star v * e (fun _ => false) b =
        e a (fun _ => false) * v * y * star v * e (fun _ => false) b +
          e a (fun _ => false) * v * z * star v * e (fun _ => false) b := by
      simp only [mul_add, add_mul]
    rw [h1]
    exact add_mem ihy ihz
  | smul c y _ ihy =>
    have h1 : e a (fun _ => false) * v * (c • y) * star v * e (fun _ => false) b =
        c • (e a (fun _ => false) * v * y * star v * e (fun _ => false) b) := by
      simp only [mul_smul_comm, smul_mul_assoc]
    rw [h1]
    exact Submodule.smul_mem _ c ihy

end Words

end VonNeumannAlgebra
