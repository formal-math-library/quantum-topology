/-
Seminormal blocks along the paths of alcove labels.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.SwapBlocks
import Canon.Lemmas.KazhdanWenzl.AlcoveTableaux

/-!
# Seminormal blocks on paths of alcove labels

The graph of the alcove labels has what a diagonal change of basis needs: one label with one
cell, one common predecessor under two predecessors of a label, and a cube under three.  So two
seminormal representations of the box spheres, with the same diagonal entries and products of the
other entries, differ by one nonzero scalar for each step of a path.

## Main results

* `FarTopology.ConformalBlocks.edge_inf`: the common predecessor is the intersection.
* `FarTopology.ConformalBlocks.exists_alcoveEdgeScalars`: the diagonal change of basis.
-/

namespace FarTopology.ConformalBlocks

open YoungDiagram KazhdanWenzl

variable {n l : ℕ} {m : ℕ}

/-- A common predecessor of two labels is their intersection. -/
theorem edge_inf {κ : Alc n l m} {μ μ' : Alc n l (m + 1)} (h : Alc.edge n l m κ μ)
    (h' : Alc.edge n l m κ μ') (hne : μ ≠ μ') : κ.1.1 = μ.1.1 ⊓ μ'.1.1 := by
  have hlt : μ.1.1 ⊓ μ'.1.1 < μ.1.1 := lt_of_le_of_ne inf_le_left fun e => hne <| Alc.ext <|
    eq_of_le_of_card_le (e ▸ inf_le_right) (by rw [μ.1.2.1, μ'.1.2.1])
  have h1 := card_lt_card_of_lt hlt
  rw [μ.1.2.1] at h1
  exact eq_of_le_of_card_le (le_inf h h') (by rw [κ.1.2.1]; omega)

/-- The labels with one cell agree. -/
theorem subsingleton_alc_one : Subsingleton (Alc n l 1) := by
  refine ⟨fun μ μ' => Alc.ext ?_⟩
  have key : ∀ μ : Alc n l 1, (0, 0) ∈ μ.1.1 := fun μ => by
    obtain ⟨x, hx⟩ := Finset.card_pos.1 (show 0 < μ.1.1.cells.card by
      rw [show μ.1.1.cells.card = 1 from μ.1.2.1]; exact one_pos)
    exact μ.1.1.up_left_mem (Nat.zero_le _) (Nat.zero_le _) ((mem_cells _).1 hx)
  refine eq_of_le_of_card_le (fun x hx => ?_) (by rw [μ.1.2.1, μ'.1.2.1])
  obtain ⟨y, hy⟩ := Finset.card_eq_one.1 (show μ.1.1.cells.card = 1 from μ.1.2.1)
  have h0 : (0, 0) ∈ μ.1.1.cells := (mem_cells _).2 (key μ)
  have hx' : x ∈ μ.1.1.cells := (mem_cells _).2 hx
  rw [hy, Finset.mem_singleton] at h0 hx'
  exact (hx'.trans h0.symm) ▸ key μ'

variable {k : Type*} [Field k]
  (g g' : ∀ m, Alc n l m → Alc n l (m + 1) → Alc n l (m + 1) → Alc n l (m + 1 + 1) → k)

/-- **Two seminormal representations on paths of alcove labels differ by a diagonal change of
basis.**  The entries `g m ρ μ μ' ν` belong to the paths through `μ` and `μ'` from `ρ` to `ν`. -/
theorem exists_alcoveEdgeScalars
    (hdiag : ∀ m ρ μ ν, Alc.edge n l m ρ μ → Alc.edge n l (m + 1) μ ν →
      g' m ρ μ μ ν = g m ρ μ μ ν)
    (hprod : ∀ m ρ μ μ' ν, Alc.edge n l m ρ μ → Alc.edge n l m ρ μ' →
      Alc.edge n l (m + 1) μ ν → Alc.edge n l (m + 1) μ' ν → μ ≠ μ' →
      g' m ρ μ μ' ν * g' m ρ μ' μ ν = g m ρ μ μ' ν * g m ρ μ' μ ν ∧
        g m ρ μ μ' ν * g m ρ μ' μ ν ≠ 0)
    (hcube : ∀ h ∈ ({g, g'} : Set (∀ m, Alc n l m → Alc n l (m + 1) → Alc n l (m + 1) →
        Alc n l (m + 1 + 1) → k)),
      ∀ m σ (x y z : Alc n l (m + 1)) (xy yz xz : Alc n l (m + 1 + 1)) ν,
      Alc.edge n l m σ x → Alc.edge n l m σ y → Alc.edge n l m σ z →
      Alc.edge n l _ x xy → Alc.edge n l _ y xy → Alc.edge n l _ y yz → Alc.edge n l _ z yz →
      Alc.edge n l _ x xz → Alc.edge n l _ z xz →
      Alc.edge n l _ xy ν → Alc.edge n l _ yz ν → Alc.edge n l _ xz ν → x ≠ y → y ≠ z → x ≠ z →
      xy ≠ yz → xy ≠ xz → yz ≠ xz →
      h m σ x y xy * h (m + 1) y xy yz ν * h m σ y z yz =
        h (m + 1) x xy xz ν * h m σ x z xz * h (m + 1) z xz yz ν) :
    ∃ c : ∀ m, Alc n l m → Alc n l (m + 1) → k, (∀ m μ ν, c m μ ν ≠ 0) ∧
      ∀ m ρ μ μ' ν, Alc.edge n l m ρ μ → Alc.edge n l m ρ μ' →
        Alc.edge n l (m + 1) μ ν → Alc.edge n l (m + 1) μ' ν →
        g' m ρ μ μ' ν * (c m ρ μ' * c (m + 1) μ' ν) =
          g m ρ μ μ' ν * (c m ρ μ * c (m + 1) μ ν) := by
  have := subsingleton_alc_one (n := n) (l := l)
  refine exists_edgeScalars (Alc.edge n l) g g' (fun m μ μ' ν h h' hne => ?_)
    (fun m A B C ν a b d hA hB hC hAB hAC hBC hbA hdA haB hdB haC hbC => ?_) hdiag hprod hcube
  · obtain ⟨κ, h1, h2⟩ := Alc.exists_edge_edge_of_ne h h' hne
    exact ⟨κ, ⟨h1, h2⟩, fun κ' hκ' =>
      Alc.ext ((edge_inf hκ'.1 hκ'.2 hne).trans (edge_inf h1 h2 hne).symm)⟩
  have ea := edge_inf haB haC hBC
  have eb := edge_inf hbA hbC hAC
  have ed := edge_inf hdA hdB hAB
  -- three predecessors do not have one intersection
  have hnot : ¬(a = d ∧ b = d) := fun ⟨e1, e2⟩ => by
    have hν : A.1.1 ⊔ B.1.1 = ν.1.1 := by
      refine eq_of_le_of_card_le (sup_le hA hB) ?_
      have h9 := card_sup_add_card_inf A.1.1 B.1.1
      rw [← ed, A.1.2.1, B.1.2.1, d.1.2.1] at h9
      rw [ν.1.2.1]
      omega
    have hle : C.1.1 ≤ d.1.1 := le_of_eq <|
      calc C.1.1 = C.1.1 ⊓ (A.1.1 ⊔ B.1.1) := (inf_eq_left.2 (hν ▸ hC)).symm
        _ = C.1.1 ⊓ A.1.1 ⊔ C.1.1 ⊓ B.1.1 := inf_sup_left _ _ _
        _ = d.1.1 := by rw [inf_comm, ← eb, inf_comm, ← ea, e1, e2, sup_idem]
    have := Finset.card_le_card (cells_subset_iff.2 hle)
    rw [show C.1.1.cells.card = _ from C.1.2.1, show d.1.1.cells.card = _ from d.1.2.1] at this
    omega
  have hbd : b ≠ d := fun e => hnot ⟨Alc.ext (eq_of_le_of_card_le
    (ea ▸ le_inf (show d.1.1 ≤ B.1.1 from hdB) (show d.1.1 ≤ C.1.1 from e ▸ hbC))
    (by rw [a.1.2.1, d.1.2.1])).symm, e⟩
  have had : a ≠ d := fun e => hnot ⟨e, Alc.ext (eq_of_le_of_card_le
    (eb ▸ le_inf (show d.1.1 ≤ A.1.1 from hdA) (show d.1.1 ≤ C.1.1 from e ▸ haC))
    (by rw [b.1.2.1, d.1.2.1])).symm⟩
  have hab : a ≠ b := fun e => had (Alc.ext (eq_of_le_of_card_le
    (ed ▸ le_inf (show a.1.1 ≤ A.1.1 from e ▸ hbA) (show a.1.1 ≤ B.1.1 from haB))
    (by rw [a.1.2.1, d.1.2.1])))
  obtain ⟨σ, hσb, hσd⟩ := Alc.exists_edge_edge_of_ne hbA hdA hbd
  refine ⟨hbd, had, hab, σ, ?_, hσb, hσd⟩
  show σ.1.1 ≤ a.1.1
  rw [ea]
  exact le_inf (le_trans hσd hdB) (le_trans hσb hbC)

end FarTopology.ConformalBlocks
