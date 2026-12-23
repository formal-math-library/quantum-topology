/-
Simply connected capped surfaces.
-/
import Canon.Lemmas.FloerApplications.Contact.BandedDisc.Type
import Canon.Lemmas.StatementNotions.OpenModuli.BoundaryCollars
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.Radius
import Canon.Lemmas.Surface.FirstHomology
import Canon.Lemmas.Surface.TypeEuler

/-!
# Simply connected capped surfaces

A simply connected compact surface with boundary has one boundary circle. So simply connected capped
surfaces are classified by the order of their charts along this circle.

## Main results

* `StatementNotions.OpenModuli.CappedSurface.exists_diffeomorph_of_simplyConnectedSpace`: the
  classification.
-/

open Set Filter Function Topology Manifold OpenClosedTFT
open scoped ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

/-- A simply connected compact surface with boundary has one boundary circle and the Euler
characteristic of a disc. -/
theorem card_boundary_of_simplyConnectedSpace {S : Type} [TopologicalSpace S] [CompactSpace S]
    [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    [SimplyConnectedSpace S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (hS : ((𝓡∂ 2).boundary S).Nonempty) :
    Nat.card (ConnectedComponents ((𝓡∂ 2).boundary S)) = 1 ∧
      AlgebraicTopology.eulerCharacteristic S = 1 := by
  obtain ⟨g, hg⟩ := FarFloer.Contact.exists_isOfType_of_orientation o
  have := finite_connectedComponents_boundary (S := S)
  have : Nonempty (ConnectedComponents ((𝓡∂ 2).boundary S)) := hS.to_subtype.map (↑)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.card_pos (α := ConnectedComponents ((𝓡∂ 2).boundary S))).ne'
  rw [hm] at hg ⊢
  obtain ⟨x, -⟩ := hS
  obtain ⟨e⟩ := hg.nonempty_addEquiv_abelianization x
  have h1 : Subsingleton (Abelianization (FundamentalGroup S x)) :=
    (QuotientGroup.mk_surjective (s := commutator (FundamentalGroup S x))).subsingleton
  have h2 : Subsingleton (Fin (2 * g + m) → ℤ) := e.symm.toEquiv.subsingleton
  have h3 : 2 * g + m = 0 := by
    by_contra h
    have : NeZero (2 * g + m) := ⟨h⟩
    exact absurd (congrFun (Subsingleton.elim (0 : Fin (2 * g + m) → ℤ) 1) 0) (by simp)
  obtain ⟨rfl, rfl⟩ : g = 0 ∧ m = 0 := by omega
  exact ⟨rfl, by rw [hg.eulerCharacteristic_eq_of_compact.2]; norm_num⟩

namespace CappedSurface

variable {ι : Type} [Finite ι] (M M' : CappedSurface ι)

/-- The boundary circles are the cycles of the successor and the windows. -/
theorem card_sameCycle_add_card_window :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid M.arcs.succ)) + Nat.card M.arcs.Window =
      Nat.card (ConnectedComponents ((𝓡∂ 2).boundary M.carrier)) := by
  obtain ⟨C⟩ := M.nonempty_collar
  obtain ⟨A, h₁, h₂, h₃, ⟨h₄⟩⟩ := M.exists_arcs_of_collar C
  obtain rfl := eq_arcs h₁ h₂
  rw [h₃, Nat.card_congr h₄, C.card_noArc_add]

/-- The boundary of a simply connected capped surface has no free circle, unless there is no half
plane chart. -/
theorem isEmpty_window [Nonempty ι] [SimplyConnectedSpace M.carrier]
    (hM : ((𝓡∂ 2).boundary M.carrier).Nonempty) : IsEmpty M.arcs.Window := by
  obtain ⟨C⟩ := M.nonempty_collar
  obtain ⟨A, h₁, h₂, -, ⟨h₄⟩⟩ := M.exists_arcs_of_collar C
  obtain rfl := eq_arcs h₁ h₂
  have := Finite.of_equiv _ h₄.symm
  have h1 := M.card_sameCycle_add_card_window
  rw [(card_boundary_of_simplyConnectedSpace M.orientation hM).1] at h1
  have : Nonempty (Quotient (Equiv.Perm.SameCycle.setoid M.arcs.succ)) :=
    .map Quotient.mk'' inferInstance
  have h2 := Nat.card_pos (α := Quotient (Equiv.Perm.SameCycle.setoid M.arcs.succ))
  exact Finite.card_eq_zero_iff.1 (by omega)

/-- **The classification of simply connected capped surfaces.** -/
theorem exists_diffeomorph_of_simplyConnectedSpace [SimplyConnectedSpace M.carrier]
    [SimplyConnectedSpace M'.carrier] (hM : ((𝓡∂ 2).boundary M.carrier).Nonempty)
    (hM' : ((𝓡∂ 2).boundary M'.carrier).Nonempty) (hs : M.arcs.succ = M'.arcs.succ) (R : ℝ) :
    ∃ Φ : M.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M'.carrier, M.orientation.Preserves M'.orientation Φ ∧
      ∀ i y, ‖y.1‖ ≤ R → Φ (M.cap i y) = M'.cap i y := by
  obtain ⟨h1, h2⟩ := card_boundary_of_simplyConnectedSpace M.orientation hM
  obtain ⟨h1', h2'⟩ := card_boundary_of_simplyConnectedSpace M'.orientation hM'
  refine M.exists_diffeomorph_of_norm_le M' hs ?_ (h2.trans h2'.symm) R
  have h3 := M.card_sameCycle_add_card_window
  have h4 := M'.card_sameCycle_add_card_window
  rw [hs] at h3
  omega

end CappedSurface

end StatementNotions.OpenModuli
