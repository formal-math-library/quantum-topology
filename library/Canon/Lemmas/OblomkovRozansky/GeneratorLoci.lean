import Canon.Lemmas.OblomkovRozansky.GeneratorRegularity
import Canon.Lemmas.OblomkovRozansky.RestrictedCochains
import Canon.OblomkovRozansky.Generators

/-!
# The zero loci of the equations of the generators

The common zeros of the equations of the unit and of a crossing are stable under the group of the
configuration space, and the potential vanishes on them.

## Main results

* `OblomkovRozansky.unitLocus`, `OblomkovRozansky.crossingLocus`: the loci.
* `OblomkovRozansky.potential_eq_zero_of_mem_unitLocus`,
  `OblomkovRozansky.potential_eq_zero_of_mem_crossingLocus`.
-/

noncomputable section

open Matrix MatrixFactorization

namespace OblomkovRozansky

variable {n : ℕ}

/-- The entries of a matrix below the diagonal, by roots of a copy. -/
theorem forall_root_iff {P : Fin n → Fin n → Prop} {k : Fin 2} :
    (∀ a : Root n 2, a.copy = k → P a.col a.row) ↔ ∀ i j : Fin n, j < i → P i j :=
  ⟨fun h i j hji => h ⟨k, j, i, hji⟩ rfl, fun h a _ => h _ _ a.row_lt_col⟩

/-- The common zeros of the equations of the unit: `X̃` and `u` are upper triangular. -/
theorem forall_unitRow_eq_zero_iff {z : (configurationSpace n 2).Point} :
    (∀ a, unitRow a z = 0) ↔ (∀ k l : Fin n, l < k → framedX z k l = 0) ∧
      ∀ k l : Fin n, l < k → transition z k l = 0 := by
  rw [← forall_root_iff (k := 0) (P := fun k l => framedX z k l = 0),
    ← forall_root_iff (k := 1) (P := fun k l => transition z k l = 0)]
  refine ⟨fun h => ⟨fun a ha => ?_, fun a ha => ?_⟩, fun h a => ?_⟩
  · simpa [unitRow, ha] using h a
  · simpa [unitRow, ha] using h a
  · rcases Fin.exists_fin_two.1 ⟨a.copy, rfl⟩ with ha | ha
    · simpa [unitRow, ha] using h.1 a ha
    · simpa [unitRow, ha] using h.2 a ha

/-- The common zeros of the equations of a crossing: `X̃` is upper triangular, so is `u` but for
the entry of the crossing, and the equation of the crossing holds. -/
theorem forall_crossingRow_eq_zero_iff {i : Fin (n - 1)} {z : (configurationSpace n 2).Point} :
    (∀ a, crossingRow i a z = 0) ↔ (∀ k l : Fin n, l < k → framedX z k l = 0) ∧
      (∀ k l : Fin n, l < k → (k, l) ≠ (rightStrand i, leftStrand i) → transition z k l = 0) ∧
      transition z (leftStrand i) (leftStrand i) *
          (framedX z (leftStrand i) (leftStrand i) - framedX z (rightStrand i) (rightStrand i)) +
        transition z (rightStrand i) (leftStrand i) *
          framedX z (leftStrand i) (rightStrand i) = 0 := by
  refine ⟨fun h => ⟨fun k l hlk => ?_, fun k l hlk hne => ?_, ?_⟩, fun h a => ?_⟩
  · have := h ⟨0, l, k, hlk⟩
    rwa [crossingRow, if_neg (by simp [crossingRoot, Root.ext_iff]), unitRow, if_pos rfl] at this
  · have := h ⟨1, l, k, hlk⟩
    rwa [crossingRow, if_neg (fun e => hne (by
      obtain ⟨-, e₁, e₂⟩ := Root.ext_iff.1 e
      exact Prod.ext e₂ e₁)), unitRow, if_neg (by simp)] at this
  · simpa [crossingRow] using h (crossingRoot i)
  · by_cases ha : a = crossingRoot i
    · simpa [crossingRow, ha] using h.2.2
    rw [crossingRow, if_neg ha, unitRow]
    split_ifs with hc
    · exact h.1 _ _ a.row_lt_col
    · refine h.2.1 _ _ a.row_lt_col fun e => ha (Root.ext ?_ (congrArg Prod.snd e)
        (congrArg Prod.fst e))
      exact Fin.eq_one_of_ne_zero _ hc

/-- An element of the Borel group and its inverse are upper triangular. -/
theorem borel_apply_eq_zero (b : borelSubgroup n) :
    (∀ k l : Fin n, l < k → (b : GL (Fin n) ℂ).val k l = 0) ∧
      ∀ k l : Fin n, l < k → ((b : GL (Fin n) ℂ)⁻¹).val k l = 0 :=
  ⟨fun k l h => b.2 h, fun k l h => by
    rw [← Subgroup.coe_inv]
    exact (b⁻¹).2 h⟩

/-- Two elements of the Borel group multiply an upper triangular matrix to one. -/
theorem borel_mul_apply_eq_zero (b c : borelSubgroup n) {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : ∀ k l : Fin n, l < k → M k l = 0) {k l : Fin n} (h : l < k) :
    ((b : GL (Fin n) ℂ).val * M * ((c : GL (Fin n) ℂ)⁻¹).val) k l = 0 := by
  have hb : (b : GL (Fin n) ℂ).val.BlockTriangular id := b.2
  have hc : ((c : GL (Fin n) ℂ)⁻¹).val.BlockTriangular id := fun _ _ h =>
    (borel_apply_eq_zero c).2 _ _ h
  have hM' : M.BlockTriangular id := fun _ _ h => hM _ _ h
  exact ((hb.mul hM').mul hc) h

/-- The common zeros of the equations of the unit. -/
def unitLocus (n : ℕ) :
    SubMulAction (EquivGroup (GL (Fin n) ℂ) n 2) (configurationSpace n 2).Point where
  carrier := {z | ∀ a, unitRow a z = 0}
  smul_mem' s z hz := by
    obtain ⟨hX, hu⟩ := forall_unitRow_eq_zero_iff.1 hz
    refine forall_unitRow_eq_zero_iff.2 ⟨fun k l h => ?_, fun k l h => ?_⟩
    · rw [framedX_smul, Matrix.smul_apply, borel_mul_apply_eq_zero _ _ hX h, smul_zero]
    · rw [transition_smul]
      exact borel_mul_apply_eq_zero _ _ hu h

theorem mem_unitLocus {z : (configurationSpace n 2).Point} :
    z ∈ unitLocus n ↔ ∀ a, unitRow a z = 0 :=
  Iff.rfl

instance : Fact ((configurationSpace n 2).IsClosedLocus (unitLocus n)) :=
  ⟨fun _ h a => h _ (unitRow_mem a).1 fun _ hy => hy a⟩

/-- The common zeros of the equations of a crossing. -/
def crossingLocus (i : Fin (n - 1)) :
    SubMulAction (EquivGroup (GL (Fin n) ℂ) n 2) (configurationSpace n 2).Point where
  carrier := {z | ∀ a, crossingRow i a z = 0}
  smul_mem' s z hz := by
    obtain ⟨hX, hu, hf⟩ := forall_crossingRow_eq_zero_iff.1 hz
    obtain ⟨hb, hb'⟩ := borel_apply_eq_zero (s.2.1 0)
    obtain ⟨hu', hf'⟩ := crossing_conj (leftStrand_covBy_rightStrand i) hX hu hf hb hb'
      (Units.inv_mul _) (borel_apply_eq_zero (s.2.1 1)).2
    refine forall_crossingRow_eq_zero_iff.2 ⟨fun k l h => ?_, fun k l h hne => ?_, ?_⟩
    · rw [framedX_smul, Matrix.smul_apply, borel_mul_apply_eq_zero _ _ hX h, smul_zero]
    · rw [transition_smul]
      exact hu' k l h hne
    · rw [transition_smul, framedX_smul]
      simp only [Matrix.smul_apply, smul_eq_mul]
      linear_combination ((s.2.2.1⁻¹ ^ 2 : ℂˣ) : ℂ) * hf'

theorem mem_crossingLocus {i : Fin (n - 1)} {z : (configurationSpace n 2).Point} :
    z ∈ crossingLocus i ↔ ∀ a, crossingRow i a z = 0 :=
  Iff.rfl

instance (i : Fin (n - 1)) : Fact ((configurationSpace n 2).IsClosedLocus (crossingLocus i)) :=
  ⟨fun _ h a => h _ (crossingRow_mem i a).1 fun _ hy => hy a⟩

/-- A member of the ideal of some invariant functions vanishes at their common zeros. -/
theorem eq_zero_of_mem_span {ι : Type*} {row : ι → (configurationSpace n 2).leftInvariants}
    {a : (configurationSpace n 2).leftInvariants} (ha : a ∈ Ideal.span (Set.range row))
    {z : (configurationSpace n 2).Point} (hz : ∀ b, (row b).1 z = 0) : a.1 z = 0 := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    exact hz b
  | zero => rfl
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [hx]

/-- The potential vanishes on the locus of the unit. -/
theorem potential_eq_zero_of_mem_unitLocus {z : (configurationSpace n 2).Point}
    (hz : z ∈ unitLocus n) : potential n z = 0 :=
  eq_zero_of_mem_span (potential_mem_span_unitRow n) hz

/-- The potential vanishes on the locus of a crossing. -/
theorem potential_eq_zero_of_mem_crossingLocus {i : Fin (n - 1)}
    {z : (configurationSpace n 2).Point} (hz : z ∈ crossingLocus i) : potential n z = 0 :=
  eq_zero_of_mem_span (potential_mem_span_crossingRow i) hz

end OblomkovRozansky
