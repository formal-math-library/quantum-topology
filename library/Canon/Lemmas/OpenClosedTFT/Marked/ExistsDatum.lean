/-
Every marked surface has a datum.
-/
import Canon.Lemmas.OpenClosedTFT.Marked.Datum
import Canon.Lemmas.OpenClosedTFT.Boundary.MarkedArcs
import Canon.Lemmas.OpenClosedTFT.Boundary.SurfaceEuler

/-!
# Existence of the datum of a marked surface

The components of a marked surface with finitely many circles and intervals are those of the
opened surface, a compact oriented surface with boundary.  The boundary circles in a component
are its marked circles, the cycles of the successor of its intervals and its windows, so its
Euler characteristic is `2 - 2 g - B` for the number `B` of these.

## Main results

* `OpenClosedTFT.MarkedSurface.exists_boundaryCount`: the boundary circles of a component.
* `OpenClosedTFT.MarkedSurface.finite_connectedComponents_free`: finitely many free components.
* `OpenClosedTFT.MarkedSurface.exists_hasDatum`: every marked surface has a datum.
-/

open Set Function Equiv.Perm
open scoped Manifold ContDiff

noncomputable section

namespace OpenClosedTFT.MarkedSurface

variable {γ α : Type} (M : MarkedSurface γ α)

/-- The component of a point of the boundary in the surface. -/
def edgeComponent : ConnectedComponents M.edge → ConnectedComponents M.carrier :=
  (continuous_subtype_val : Continuous (Subtype.val : M.edge → M.carrier)).connectedComponentsMap

/-- The component of a point of the free boundary in the surface. -/
def freeComponent : ConnectedComponents M.free → ConnectedComponents M.carrier :=
  (continuous_subtype_val : Continuous (Subtype.val : M.free → M.carrier)).connectedComponentsMap

/-- A component of a marked surface has Euler characteristic `2 - 2 g - b` for some `g`, where
`b` is the number of the boundary circles in it. -/
theorem exists_genus [Finite α] (p : ConnectedComponents M.carrier) :
    ∃ g : ℕ, AlgebraicTopology.eulerCharacteristic (M.component p) =
      2 - 2 * (g : ℤ) - Nat.card {k : ConnectedComponents M.edge // M.edgeComponent k = p} := by
  obtain ⟨o', -, -⟩ := M.exists_orientation_opened
  have hset : (𝓡∂ 2).boundary M.openings.Opened =
      M.openings.ofOpened ⁻¹' M.edge := Set.ext fun z => M.toOpened_mem_boundary_iff z
  obtain ⟨g, hg⟩ := exists_genus_component (S := M.openings.Opened) o' p
  rw [hset] at hg
  exact ⟨g, hg⟩

/-- **The boundary circles of a component.**  They are its marked circles, its windows and the
cycles of the successor of its intervals. -/
theorem exists_boundaryCount [Finite γ] [Finite α] :
    ∃ A : BoundaryArcs M.free α,
      (∀ a, (A.start a : M.carrier) = M.intervalEnd a 0) ∧
      (∀ a, (A.finish a : M.carrier) = M.intervalEnd a 1) ∧
      Finite A.Window ∧
      ∃ (circ : γ → ConnectedComponents M.carrier) (intv : α → ConnectedComponents M.carrier),
        (∀ c z, ConnectedComponents.mk (M.circleEnd c z) = circ c) ∧
        (∀ a s, ConnectedComponents.mk (M.intervalEnd a s) = intv a) ∧
        (∀ a, intv (A.succ a) = intv a) ∧
        ∀ p, Nat.card {k : ConnectedComponents M.edge // M.edgeComponent k = p} =
          (circ ⁻¹' {p}).ncard + Nat.card {w : A.Window // M.freeComponent w.1 = p} +
            SurfaceDatum.cycleCount A.succ (intv ⁻¹' {p}) := by
  obtain ⟨A, hs, hf, Φ, hc, hi, hw⟩ := M.exists_freeArcs
  let circ : γ → ConnectedComponents M.carrier := fun c => M.edgeComponent (Φ (.inl c))
  let intv : α → ConnectedComponents M.carrier := fun a =>
    M.edgeComponent (Φ (.inr (.inl ⟦a⟧)))
  have hfin : Finite (ConnectedComponents M.edge) := by
    have : LocallyConnectedSpace M.openings.Opened :=
      ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) _
    obtain ⟨o', -, -⟩ := M.exists_orientation_opened
    obtain ⟨N, c, hc, -, -, hb⟩ := BordismB.exists_collar_of_compact (F := M.openings.Opened) o'
    have : LocallyConnectedSpace N.carrier :=
      ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) N.carrier
    have hmem : ∀ q : N.carrier, M.openings.ofOpened (c (⟨0, le_rfl⟩, q)) ∈ M.edge := fun q =>
      (M.toOpened_mem_boundary_iff _).1 (hb ▸ ⟨(⟨0, le_rfl⟩, q), rfl, rfl⟩)
    have hcont : Continuous fun q : N.carrier =>
        (⟨M.openings.ofOpened (c (⟨0, le_rfl⟩, q)), hmem q⟩ : M.edge) :=
      Continuous.subtype_mk (hc.contMDiff.continuous.comp (Continuous.prodMk_right _) :
        Continuous fun q : N.carrier => c (⟨0, le_rfl⟩, q)) _
    refine Finite.of_surjective hcont.connectedComponentsMap fun k => ?_
    obtain ⟨⟨x, hx⟩, rfl⟩ := ConnectedComponents.surjective_coe k
    have h : M.openings.toOpened x ∈ (𝓡∂ 2).boundary M.openings.Opened :=
      (M.toOpened_mem_boundary_iff x).2 hx
    rw [hb] at h
    obtain ⟨⟨t, q⟩, ht, e⟩ := h
    refine ⟨ConnectedComponents.mk q, congrArg ConnectedComponents.mk (Subtype.ext ?_)⟩
    have : t = ⟨0, le_rfl⟩ := by
      apply Subtype.ext
      ext k
      fin_cases k
      exact ht
    subst this
    exact e
  have : Finite (Quotient (SameCycle.setoid A.succ) ⊕ A.Window) :=
    Finite.of_injective _ (Φ.injective.comp Sum.inr_injective)
  have hW : Finite A.Window := Finite.of_injective _ (Sum.inr_injective (α := Quotient
    (SameCycle.setoid A.succ)))
  refine ⟨A, hs, hf, hW, circ, intv, fun c z => congrArg M.edgeComponent (hc c z).symm,
    fun a s => congrArg M.edgeComponent (hi a s).symm, fun a => ?_, fun p => ?_⟩
  · exact congrArg (fun q => M.edgeComponent (Φ (.inr (.inl q))))
      (Quotient.sound (sameCycle_apply_left.2 (SameCycle.refl _ a)))
  · let f := fun x => M.edgeComponent (Φ x)
    rw [← Nat.card_congr (Φ.subtypeEquiv (p := fun x => f x = p) fun x => Iff.rfl),
      Nat.card_congr Equiv.subtypeSum, Nat.card_sum, Nat.card_congr Equiv.subtypeSum,
      Nat.card_sum, ← Nat.card_coe_set_eq, SurfaceDatum.cycleCount, ← Nat.card_coe_set_eq,
      add_comm (Nat.card {a : Quotient (SameCycle.setoid A.succ) // f (.inr (.inl a)) = p}),
      add_assoc]
    congr 1
    congr 1
    · refine Nat.card_congr (Equiv.subtypeEquivRight fun w => ?_)
      obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe w.1
      show M.edgeComponent (Φ (.inr (.inr w))) = p ↔ M.freeComponent w.1 = p
      rw [hw, ← hx]
      rfl
    · refine Nat.card_congr (Equiv.subtypeEquivRight fun q => ⟨fun h => ?_, ?_⟩)
      · induction q using Quotient.inductionOn with
        | h a => exact ⟨a, h, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact ha

/-- The free boundary of a marked surface has finitely many components. -/
theorem finite_connectedComponents_free [Finite γ] [Finite α] :
    Finite (ConnectedComponents M.free) := by
  obtain ⟨A, -, -, hW, -⟩ := M.exists_boundaryCount
  exact Finite.of_equiv _ A.componentsEquiv

/-- **Every marked surface has a datum.** -/
theorem exists_hasDatum [Finite γ] [Finite α] : ∃ d, M.HasDatum d := by
  obtain ⟨A, hs, hf, hW, circ, intv, hc, hi, hsucc, hcount⟩ := M.exists_boundaryCount
  choose g hg using M.exists_genus
  have : LocallyConnectedSpace M.openings.Opened :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) _
  have : Finite (ConnectedComponents M.carrier) :=
    inferInstanceAs (Finite (ConnectedComponents M.openings.Opened))
  refine ⟨{ Comp := ConnectedComponents M.carrier
            circ := circ
            intv := intv
            succ := A.succ
            intv_succ := hsucc
            windows := fun p => Nat.card {w : A.Window // M.freeComponent w.1 = p}
            genus := g }, Equiv.refl _, A, hs, hf, rfl, hc, hi, fun p => ⟨rfl, ?_⟩⟩
  refine (hg p).trans ?_
  rw [hcount]
  rfl

end OpenClosedTFT.MarkedSurface
