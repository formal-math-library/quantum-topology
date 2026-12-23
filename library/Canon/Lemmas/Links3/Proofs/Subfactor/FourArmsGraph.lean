/-
The graph of the 4442 subfactor in the proofs as the official spoke graph.
-/
import Canon.Lemmas.TopologicalTheories.Subfactor.SpokeModels.FourArms.Data
import Canon.Published3.PrincipalGraph.PerronFrobeniusWeight
import Canon.Published3.PrincipalGraph.Spoke

/-!
# The principal graph of the 4442 subfactor

The proofs on the 4442 subfactor store its principal graph as a table of neighbours and weights. The
table is the official spoke graph with three arms of length four and one of length two, and its
weights are the Perron–Frobenius weights.

## Main result

* `Published3.Links.FourArmsGraph.exists_numbering`
-/

open FarTopology.Subfactor FarTopology.Subfactor.GoldenCell

namespace Published3.Links.FourArmsGraph

/-- The number of a vertex of the spoke graph `4442` in the table of the proofs. -/
def number : Option (Σ i : Fin 4, Fin (![4, 4, 4, 2] i)) → Fin 15
  | none => 12
  | some ⟨i, k⟩ =>
    Fin.ofNat 15 (![fun k ↦ 3 - k, fun k ↦ 7 - k, fun k ↦ 11 - k, fun k ↦ 13 + k] i k.val)

/-- The eigenvalue of the table. -/
theorem root_upper : FourArms.upper.root (coding 3) = √(3 + √5) := by
  have hU : (value (golden 2 2 : GoldenCell 3)).re = 3 + √5 := by
    rw [value, GoldenRoot.value_zero, GoldenRoot.value, GoldenRoot.root_sq]
    simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_re]
    push_cast
    ring
  exact congrArg Real.sqrt hU

/-- **The table of the 4442 graph.**  Its `15` vertices are those of the official spoke graph, the
base vertex being number `0`, with the same edges, and its weights are the Perron–Frobenius weights
of the spoke graph, with the eigenvalue `√(3 + √5)`. -/
theorem exists_numbering : FourArms.upper.n = 15 ∧
    ∃ e : Option (Σ i : Fin 4, Fin (![4, 4, 4, 2] i)) ≃ Fin 15,
      e (pointedSpokeGraph ![4, 4, 4, 2] 0).base = 0 ∧
      (∀ v w, (pointedSpokeGraph ![4, 4, 4, 2] 0).adj v w =
        if (e w : ℕ) ∈ FourArms.upper.nb (e v) then 1 else 0) ∧
      FourArms.upper.root (coding 3) = √(3 + √5) ∧
      IsPerronFrobeniusWeight (pointedSpokeGraph ![4, 4, 4, 2] 0) √(3 + √5)
        fun v ↦ FourArms.upper.weight (coding 3) (e v) := by
  have hb : Function.Bijective number := by decide +kernel
  have hadj : ∀ v w, (pointedSpokeGraph ![4, 4, 4, 2] 0).adj v w =
      if (number w : ℕ) ∈ FourArms.upper.nb (number v) then 1 else 0 := by
    have h : ∀ v w, (pointedSpokeGraph ![4, 4, 4, 2] 0).adj v w =
        if (number w : ℕ) ∈ FourArms.upperNb.get (number v) then 1 else 0 := by
      decide +kernel
    exact h
  have hbase : number (pointedSpokeGraph ![4, 4, 4, 2] 0).base = 0 := by decide +kernel
  have h := FourArms.upper_check
  refine ⟨rfl, Equiv.ofBijective number hb, hbase, hadj, root_upper, ?_,
    fun v ↦ GraphTable.weight_pos h (number v), fun v ↦ ?_⟩
  · have h1 : FourArms.upper.weight (coding 3) 0 = 1 := congrArg Complex.re value_one
    simpa [hbase] using h1
  · have hs : (∑ b : Fin 15, if (b : ℕ) ∈ FourArms.upper.nb (number v) then
        FourArms.upper.weight (coding 3) b else 0) =
        FourArms.upper.root (coding 3) * FourArms.upper.weight (coding 3) (number v) :=
      (FourArms.upper.toGraph (coding 3) h true).sum_μ (number v)
    rw [← (Equiv.ofBijective number hb).sum_comp, root_upper] at hs
    refine Eq.trans (Finset.sum_congr rfl fun w _ ↦ ?_) hs
    rw [hadj]
    simp

end Published3.Links.FourArmsGraph
