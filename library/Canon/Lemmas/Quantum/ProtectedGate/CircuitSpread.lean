import Canon.Lemmas.Quantum.OperatorSpreading

/-!
# The light cone of a circuit of bounded depth and range

A unitary that is the product, in reverse order, of `t` layers, each a product of gates on pairwise
disjoint sets of diameter at most `w`, spreads supports by at most `t * w`.
-/

namespace Quantum

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {dist : ι → ι → ℕ}

/-- A product of `t` layers of gates on pairwise disjoint sets of diameter at most `w`, the first
layer acting first, spreads supports by at most `t * w`. -/
theorem spreads_reverse_prod_layers (hself : ∀ a, dist a a = 0)
    (htri : ∀ a b c, dist a c ≤ dist a b + dist b c) {w t : ℕ}
    (layers : Fin t → unitary (QubitSpace ι →L[ℂ] QubitSpace ι))
    (h : ∀ s, ∃ (m : ℕ) (g : Fin m → unitary (QubitSpace ι →L[ℂ] QubitSpace ι))
      (A : Fin m → Finset ι), layers s = (List.ofFn g).prod ∧
        (Pairwise fun i j => Disjoint (A i) (A j)) ∧
        (∀ j, SupportedOn (A j) (g j : QubitSpace ι →L[ℂ] QubitSpace ι)) ∧
        ∀ j, ∀ a ∈ A j, ∀ b ∈ A j, dist a b ≤ w) :
    Spreads dist (t * w)
      (((List.ofFn layers).reverse.prod : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) :
        QubitSpace ι →L[ℂ] QubitSpace ι) := by
  have key := spreads_list_prod (ρ := w) hself htri (List.ofFn layers).reverse fun u hu => by
    obtain ⟨s, rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hu)
    obtain ⟨m, g, A, hs, hA, hg, hw⟩ := h s
    rw [hs]
    exact spreads_ofFn_prod hself g A hA hg hw
  simpa using key

end Quantum
