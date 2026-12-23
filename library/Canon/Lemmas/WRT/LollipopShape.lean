/-
The incidences of lollipop trees without univalent vertices.
-/
import Canon.WRT.LollipopTree

/-!
# Lollipop trees without univalent vertices

Without univalent vertices a lollipop tree is a single loop or has all its vertices trivalent and
genus at least two.

## Main results

* `WRT.IsLollipopShape.closed`: the incidences of such a tree.
* `WRT.IsLollipopTree.closed`: such a tree is closed.
-/

noncomputable section

namespace WRT

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE g : ℕ} {G : Skein.StripGraph F nV nE} {loop : Fin g → Fin nE}

/-- The incidences of a lollipop tree without univalent vertices. -/
def IsClosedLollipopShape (G : Skein.StripGraph F nV nE) (loop : Fin g → Fin nE) : Prop :=
  Function.Injective loop ∧ (∀ e, G.ends e false = G.ends e true ↔ e ∈ Set.range loop) ∧
    (g = 1 ∧ nV = 1 ∧ nE = 1 ∨ 2 ≤ g ∧ ∀ v, (G.halfEdges v).card = 3)

/-- A lollipop shape without univalent vertices is closed. -/
theorem IsLollipopShape.closed (h : IsLollipopShape G loop)
    (hc : ∀ v, (G.halfEdges v).card ≠ 1) : IsClosedLollipopShape G loop :=
  ⟨h.1, h.2.1, h.2.2.1.imp_right fun ⟨hg, h3⟩ =>
    ⟨hg.resolve_right fun ⟨v, hv⟩ => hc v hv, fun v => (h3 v).resolve_right (hc v)⟩⟩

/-- A closed shape is a lollipop shape. -/
theorem IsClosedLollipopShape.isLollipopShape (h : IsClosedLollipopShape G loop) :
    IsLollipopShape G loop := by
  refine ⟨h.1, h.2.1, h.2.2.imp_right fun ⟨hg, h3⟩ => ⟨.inl hg, fun v => .inl (h3 v)⟩, ?_⟩
  rintro ⟨v, hv⟩
  rcases h.2.2 with ⟨rfl, rfl, rfl⟩ | ⟨-, h3⟩
  · have hu : G.halfEdges v = Finset.univ := Finset.filter_true_of_mem fun _ _ =>
      Subsingleton.elim _ _
    rw [hu] at hv
    simp at hv
  · have := h3 v; omega

/-- A lollipop tree without univalent vertices: the disc with holes retracts onto a graph with
closed lollipop incidences. -/
def IsClosedLollipopTree (G : Skein.StripGraph F nV nE) (loop : Fin g → Fin nE) : Prop :=
  Nonempty (F ≃ₜ interior (Manifold3.discWithHoles g)) ∧
    Topology.IsDeformationRetract G.support ∧ IsClosedLollipopShape G loop

/-- A lollipop tree without univalent vertices is a closed one. -/
theorem IsLollipopTree.closed (h : IsLollipopTree G loop)
    (hc : ∀ v, (G.halfEdges v).card ≠ 1) : IsClosedLollipopTree G loop :=
  ⟨h.1, h.2.1, h.2.2.closed hc⟩

end WRT

end
