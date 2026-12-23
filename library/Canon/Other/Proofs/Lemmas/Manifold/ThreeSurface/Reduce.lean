import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Deletion
import Mathlib.Order.WellFounded

/-!
# Simplifying a labelled surface

Compressing and deleting as long as possible ends, as each step lowers the measure, in a
labelled surface with any property whose failure allows a step, without sphere components that
bound balls and without components parallel to the boundary. It is not empty when no label is fixed
by the whole group.
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace Canon

variable {M : Type*} [TopologicalSpace M] {x₀ : M} {V E : Type*}
  {actV : FundamentalGroup M x₀ → V → V} {actE : FundamentalGroup M x₀ → E → E}

/-- A labelling of the whole space has a label that all loops fix. -/
theorem Labelling.exists_forall_act_eq (L : Labelling actV univ) : ∃ v, ∀ g, actV g v = v := by
  refine ⟨L.toFun x₀ trivial (.refl x₀), fun g => ?_⟩
  induction hg : g⁻¹.toPath using Path.Homotopic.Quotient.ind with
  | _ η =>
    have h1 := L.map_loop x₀ trivial g⁻¹ (.refl x₀)
    rw [inv_inv, hg, Path.Homotopic.Quotient.trans_refl] at h1
    rw [← h1, ← L.map_path x₀ x₀ trivial trivial (.refl x₀) η fun _ => trivial,
      Path.Homotopic.Quotient.refl_trans]

variable [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {S : Set M}

/-- A labelled surface is not empty when no label of the complement is fixed by all loops. -/
theorem IsLabelledSurface.nonempty (hL : IsLabelledSurface actV actE S)
    (hfix : ∀ v, ∃ g, actV g v ≠ v) : S.Nonempty := by
  by_contra h
  obtain ⟨Lc⟩ := hL.complement
  obtain ⟨v, hv⟩ := (Lc.restrict (W' := univ) fun y _ hy => h ⟨y, hy⟩).exists_forall_act_eq
  obtain ⟨g, hg⟩ := hfix v
  exact hg (hv g)

/-- When every labelled surface without a property has a smaller one, any labelled surface leads to
one with the property and without component to delete, which misses the boundary if the first one
does. -/
theorem IsLabelledSurface.exists_reduced_of_step [T2Space M] [CompactSpace M] {P : Set M → Prop}
    (hstep : ∀ S : Set M, IsLabelledSurface actV actE S → ¬ P S →
      ∃ S', IsLabelledSurface actV actE S' ∧
        (S ∩ manifoldBoundary 3 M = ∅ → S' ∩ manifoldBoundary 3 M = ∅) ∧
        surfaceMeasure S' < surfaceMeasure S)
    (hL : IsLabelledSurface actV actE S) :
    ∃ S', IsLabelledSurface actV actE S' ∧
      (S ∩ manifoldBoundary 3 M = ∅ → S' ∩ manifoldBoundary 3 M = ∅) ∧
      P S' ∧
      ∀ x ∈ S',
        (Nonempty (connectedComponentIn S' x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
          ¬ BoundsBall (connectedComponentIn S' x)) ∧
        ¬ IsBoundaryParallel (connectedComponentIn S' x) := by
  induction hm : surfaceMeasure S using WellFoundedLT.induction generalizing S with
  | _ m ih =>
    by_cases hc : P S
    swap
    · obtain ⟨S₁, h₁, hb, hlt⟩ := hstep S hL hc
      obtain ⟨S', h', hb', h⟩ := ih _ (hm ▸ hlt) h₁ rfl
      exact ⟨S', h', fun e => hb' (hb e), h⟩
    by_cases hr : ∃ x ∈ S,
        Nonempty (connectedComponentIn S x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
          BoundsBall (connectedComponentIn S x) ∨
        IsBoundaryParallel (connectedComponentIn S x)
    · obtain ⟨x, hx, h⟩ := hr
      obtain ⟨S₁, h₁, hsub, hlt⟩ := hL.exists_lt_of_removable hx h
      obtain ⟨S', h', hb', h⟩ := ih _ (hm ▸ hlt) h₁ rfl
      exact ⟨S', h', fun e => hb' (subset_empty_iff.1 (e ▸ inter_subset_inter_left _ hsub)), h⟩
    push Not at hr
    exact ⟨S, hL, id, hc, fun x hx => ⟨fun h hb => (hr x hx).1 h hb, (hr x hx).2⟩⟩

end Canon
