/-
Spoke graphs: the graphs of the proofs are the official ones.
-/
import Canon.Lemmas.TopologicalTheories.Subfactor.SpokeModels.Klein.Data
import Canon.Lemmas.TopologicalTheories.Subfactor.SpokeModels.SpokeGraph
import Canon.Lemmas.Links3.PrincipalGraph.PointedSpokeGraph
import Canon.Published3.PrincipalGraph.PerronFrobeniusWeight

/-!
# Spoke graphs with arms of length three

The proofs on near groups use the graph with a centre and one arm of length three for each element
of a finite set, and, for the Klein group, a table of this graph with its weights.  Both are the
official spoke graph `S(3, …, 3)`.

## Main results

* `Published3.Links.SpokeGraph.spokeAdj_vertexEquiv`: the numbers of edges agree.
* `Published3.Links.SpokeGraph.isomorphic_spokeGraph`: the pointed graphs are isomorphic.
* `Published3.Links.SpokeGraph.exists_equiv_lower`: the table of the Klein group is `S(3, 3, 3, 3)`
  with its Perron–Frobenius weights.
-/

namespace Published3.Links.SpokeGraph

open FarTopology.Subfactor

variable {ι : Type} [DecidableEq ι] {n : ℕ}

/-- The vertices of the official graph, numbered by the arms and the distances from the centre, and
the vertices of the other graph, numbered by the elements and the distances from the ends. -/
def vertexEquiv (e : Fin (n + 1) ≃ ι) : Option (Σ _ : Fin (n + 1), Fin 3) ≃ Option (ι × Fin 3) :=
  Equiv.optionCongr ((Equiv.sigmaEquivProd _ _).trans (e.prodCongr Fin.revPerm))

/-- **The numbers of edges agree.** -/
theorem spokeAdj_vertexEquiv (e : Fin (n + 1) ≃ ι) (v w : Option (Σ _ : Fin (n + 1), Fin 3)) :
    spokeAdj (vertexEquiv e v) (vertexEquiv e w) =
      (pointedSpokeGraph (fun _ : Fin (n + 1) => 3) 0).adj v w := by
  rw [pointedSpokeGraph_adj]
  rcases v with _ | ⟨g, i⟩ <;> rcases w with _ | ⟨h, j⟩
  · simp [vertexEquiv, spokeAdj]
  · fin_cases j <;> simp [vertexEquiv, spokeAdj]
  · fin_cases i <;> simp [vertexEquiv, spokeAdj]
  · by_cases hgh : g = h
    · subst hgh
      fin_cases i <;> fin_cases j <;> simp [vertexEquiv, spokeAdj]
    · simp [vertexEquiv, spokeAdj, hgh]

/-- **Spoke graphs.** The graph with an arm of length three for each element of a set with `n + 1`
elements is the official spoke graph with `n + 1` arms of length three. -/
theorem isomorphic_spokeGraph [Fintype ι] [Zero ι] (h : Fintype.card ι = n + 1) :
    (pointedSpokeGraph (fun _ : Fin (n + 1) => 3) 0).Isomorphic
      (FarTopology.Subfactor.spokeGraph ι) := by
  let e₀ : Fin (n + 1) ≃ ι := (Fintype.equivFinOfCardEq h).symm
  let e : Fin (n + 1) ≃ ι := e₀.trans (Equiv.swap (e₀ 0) 0)
  have he : e 0 = 0 := Equiv.swap_apply_left _ _
  exact ⟨vertexEquiv e, congrArg (fun g => some (g, (0 : Fin 3))) he, spokeAdj_vertexEquiv e⟩

/-- The numbering of the vertices in the table of the Klein group. -/
def number (v : Option (Σ _ : Fin 4, Fin 3)) : Fin Klein.lower.n :=
  v.elim (12 : Fin 13) fun p => Fin.ofNat 13 (3 * p.1.1 + (2 - p.2.1))

/-- **The graph of the Klein group.** The table of the proofs is the official spoke graph with four
arms of length three, with its Perron–Frobenius weights, the eigenvalue being `√(3 + √5)`. -/
theorem exists_equiv_lower :
    ∃ e : Option (Σ _ : Fin 4, Fin 3) ≃ Fin Klein.lower.n,
      (∀ v w, (pointedSpokeGraph (fun _ : Fin 4 => 3) 0).adj v w =
        if (e w).1 ∈ Klein.lower.nb (e v).1 then 1 else 0) ∧
      IsPerronFrobeniusWeight (pointedSpokeGraph (fun _ : Fin 4 => 3) 0) √(3 + √5)
        fun v => Klein.lower.weight (GoldenCell.coding 1) (e v) := by
  have hb : Function.Bijective number := by decide +kernel
  have hadj : ∀ v w, (pointedSpokeGraph (fun _ : Fin 4 => 3) 0).adj v w =
      if (number w).1 ∈ Klein.lower.nb (number v).1 then 1 else 0 := by decide +kernel
  have hone : (GoldenCell.coding 1).val (GoldenCell.golden 1 0) = 1 := (GoldenCell.coding 1).map_one
  have hroot : Klein.lower.root (GoldenCell.coding 1) = √(3 + √5) := by
    refine congrArg Real.sqrt ?_
    show ((GoldenRoot.value ⟨2, 0, 2, 0⟩ : ℂ) + (GoldenRoot.value 0 : ℂ) * _).re = _
    rw [GoldenRoot.value_zero, Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_re,
      GoldenRoot.value, GoldenRoot.root_sq]
    push_cast
    ring
  refine ⟨Equiv.ofBijective number hb, hadj, ?_, fun v => ?_, fun v => ?_⟩
  · exact congrArg Complex.re hone
  · exact GraphTable.weight_pos Klein.lower_check _
  · rw [← hroot]
    refine Eq.trans ?_ ((Klein.lower.toGraph _ Klein.lower_check true).sum_μ (number v))
    refine Eq.trans ?_ ((Equiv.ofBijective number hb).sum_comp _)
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hadj, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul]
    rfl

end Published3.Links.SpokeGraph
