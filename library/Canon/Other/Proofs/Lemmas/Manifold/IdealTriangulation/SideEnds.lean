import Canon.Other.Proofs.Lemmas.Manifold.EdgeOrientation
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.EdgeCusps

/-!
# The ends of two sides on one edge

The chosen parameter of a side is the only one, and two sides on one edge run along it in opposite
directions, so their chosen ends are matched crosswise.
-/

noncomputable section

open Set

namespace Canon.IdealTriangulation

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- Any parameter of the edge along a side agrees with the chosen one. -/
lemma eqOn_sideParam (f : Fin T.numFaces) (k : Fin 3) {φ : ℝ → ℝ}
    (hφc : ContinuousOn φ (Icc 0 1)) (hφm : MapsTo φ (Ioo 0 1) (Ioo 0 1))
    (hφe : ∀ s ∈ Icc (0 : ℝ) 1, T.edge (T.side f k) (φ s) = T.face f (sidePath k s)) :
    EqOn (T.sideParam f k) φ (Icc 0 1) := by
  obtain ⟨hb, -⟩ := T.sideParam_bijOn_and_ends f k
  refine EqOn.of_subset_closure (s := Ioo 0 1) (fun s hs => ?_) (T.continuousOn_sideParam f k) hφc
    Ioo_subset_Icc_self (closure_Ioo (zero_ne_one' ℝ)).ge
  exact (T.edge _).injOn (hb.mapsTo hs) (hφm hs)
    ((T.edge_sideParam f k (Ioo_subset_Icc_self hs)).trans
    (hφe s (Ioo_subset_Icc_self hs)).symm)

/-- The two sides along an edge start at its two different ends. -/
lemma sideEnd_eq_of_side_eq {p q : Fin T.numFaces × Fin 3} (hne : p ≠ q)
    (h : T.side p.1 p.2 = T.side q.1 q.2) :
    T.sideEnd p.1 p.2 p.2 = T.sideEnd q.1 q.2 (q.2 + 1) := by
  obtain ⟨φ, hφc, hφm, hφe, hφs, hφd⟩ := T.exists_side_parameter_monotone p.1 p.2
  obtain ⟨χ, hχc, hχm, hχe, hχs, hχd⟩ := T.exists_side_parameter_monotone q.1 q.2
  have hl : q.2 + 1 ≠ q.2 := (show ∀ j : Fin 3, j + 1 ≠ j by decide) q.2
  rw [sideEnd, sideEnd, if_pos rfl, if_neg hl,
    T.eqOn_sideParam _ _ hφc hφm hφe (left_mem_Icc.2 zero_le_one),
    T.eqOn_sideParam _ _ hχc hχm hχe (right_mem_Icc.2 zero_le_one)]
  exact T.parameter_eq_of_side_eq hne h hφc hφm hφe hφs hφd hχc hχm hχe hχs hχd

end Canon.IdealTriangulation

end
