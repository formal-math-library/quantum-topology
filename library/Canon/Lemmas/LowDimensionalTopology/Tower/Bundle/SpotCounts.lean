/-
The number of marked lifts of the spots.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.BasePatch
import Mathlib.Data.Set.Card.Arithmetic

/-!
# The marked lifts are few

A point of a tree is known from the side of the tree, its spot and its owner: the component follows
from any cell of the spot, and an owner is none or an end of the edge of the spot.  So a spot has
at most six lifts.  The marked spots are at most three for each edge in neither forest, one for
each head and one for each special cell.

## Main results

* `LowDimensionalTopology.Tower.Bundle.FlagSurface.SplitForests.sum_markedLifts_le`, `card_le_flags`.
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower.Bundle

namespace FlagSurface

variable {Φ : Type} {B : FlagSurface Φ}

/-- A spot is known from its cells. -/
theorem spotCells_injective [Fintype B.CellPoint] :
    Function.Injective (B.spotCells : B.Spot → Finset B.CellPoint) := by
  intro g g' h
  refine Prod.ext (Option.ext fun c => ?_) (Prod.ext (Option.ext fun c => ?_)
    (Option.ext fun c => ?_))
  · rw [← (mem_spotCells (g := g)).1, ← (mem_spotCells (g := g')).1, h]
  · rw [← (mem_spotCells (g := g)).2.1, ← (mem_spotCells (g := g')).2.1, h]
  · rw [← (mem_spotCells (g := g)).2.2, ← (mem_spotCells (g := g')).2.2, h]

namespace SplitForests

variable (S : B.SplitForests)

/-- A point of a tree has cells of one flag of the component, and an owner at its edge. -/
theorem exists_flag_of_mem_verts [DecidableEq B.Point] {t : Bool × B.Component} {w : B.Point}
    (hw : w ∈ vertsOf (S.treeTriangles t)) : ∃ φ, B.componentOf φ = t.2 ∧ IsSpotOf φ w.1 ∧
      (w.2 = none ∨ w.2 = some (B.cellOf 0 φ) ∧ w.1.2.1 = some (B.cellOf 1 φ)) := by
  obtain ⟨σ, hσ, hwσ⟩ := hw
  obtain ⟨φ, hφ, hpts⟩ := S.exists_flag_of_tree hσ
  refine ⟨φ, hφ, (hpts w hwσ).isSpotOf, ?_⟩
  rcases hpts w hwσ with rfl | rfl | ⟨-, rfl | ⟨-, rfl⟩⟩ | ⟨-, rfl | ⟨-, rfl⟩⟩ <;>
    by_cases hT : B.cellOf 1 φ ∈ S.T <;> by_cases hF : B.cellOf 1 φ ∈ S.F <;> cases t.1 <;>
    simp [sideMid, cornerMid, vertexMid, edgeMid, edgePoint, vertexPoint, facePoint, owner, hT, hF]

variable [Fintype B.Point] [DecidableEq B.Point] [Fintype (Bool × B.Component)]

open scoped Classical in
/-- A spot has at most six lifts in the trees. -/
theorem card_lifts_le (g : B.Spot) :
    (Finset.univ.filter fun a : (_ : Bool × B.Component) × B.Point =>
      a.2 ∈ vertsOf (S.treeTriangles a.1) ∧ a.2.1 = g).card ≤ 6 := by
  rcases (Finset.univ.filter fun a : (_ : Bool × B.Component) × B.Point =>
    a.2 ∈ vertsOf (S.treeTriangles a.1) ∧ a.2.1 = g).eq_empty_or_nonempty with he | ⟨a₀, ha₀⟩
  · simp [he]
  obtain ⟨h₀, rfl⟩ := (Finset.mem_filter.1 ha₀).2
  obtain ⟨φ, -, hspot, -⟩ := S.exists_flag_of_mem_verts h₀
  let o : Fin 3 → Option (B.Cell 0) :=
    ![none, some (B.cellOf 0 φ), some (B.cellOf 0 (B.sv φ))]
  refine (Finset.card_le_card (t := (Finset.univ : Finset (Bool × Fin 3)).image fun p =>
    (⟨(p.1, B.componentOf φ), (a₀.2.1, o p.2)⟩ : (_ : Bool × B.Component) × B.Point))
    fun a ha => ?_).trans (Finset.card_image_le.trans (by simp))
  obtain ⟨ht, hg⟩ := (Finset.mem_filter.1 ha).2
  obtain ⟨⟨b, C⟩, w, o'⟩ := a
  obtain rfl : w = a₀.2.1 := hg
  obtain ⟨ψ, hψ, hspot', ho⟩ := S.exists_flag_of_mem_verts ht
  have hC : B.componentOf φ = C := (hspot.componentOf_eq hspot').trans hψ
  obtain ⟨i, hi⟩ : ∃ i, o i = o' := by
    rcases ho with h | ⟨h, hedge⟩
    · exact ⟨0, h.symm⟩
    · rcases B.flag_of_cellOf_one (hspot.2.1 _ hedge).symm with g | g | g | g <;> subst g
      · exact ⟨1, h.symm⟩
      · exact ⟨2, h.symm⟩
      · exact ⟨1, by rw [show o' = _ from h, B.cellOf_sf (by decide)]; rfl⟩
      · exact ⟨2, by rw [show o' = _ from h, B.sv_sf, B.cellOf_sf (by decide)]; rfl⟩
  exact Finset.mem_image.2 ⟨(b, i), Finset.mem_univ _, by rw [hi, hC]⟩

open scoped Classical in
/-- **The marked lifts are few.** -/
theorem sum_markedLifts_le [Fintype Φ] [Fintype B.CellPoint]
    (special : B.CellPoint → Prop) (l : Bool × B.Component → List B.Point)
    (hnd : ∀ t, (l t).Nodup) (hl : ∀ t, ∀ w ∈ l t, w ∈ vertsOf (S.treeTriangles t))
    {P : Set B.Spot} (hP : ∀ g ∈ P,
      g ∈ S.cutSpots ∨ g ∈ heads l ∨ ∃ p, special p ∧ B.spotCells g = {p}) :
    ∑ t, ((l t).filter fun w => decide (w.1 ∈ P)).length ≤
      100 * ({p | special p}.ncard + ((S.T ∪ S.F)ᶜ).ncard + Nat.card B.Component) := by
  let M : Finset ((_ : Bool × B.Component) × B.Point) :=
    Finset.univ.sigma fun t => ((l t).filter fun w => decide (w.1 ∈ P)).toFinset
  have hM : M.card = ∑ t, ((l t).filter fun w => decide (w.1 ∈ P)).length := by
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl fun t _ => List.toFinset_card_of_nodup ((hnd t).filter _)
  have hmem : ∀ a ∈ M, a.2 ∈ vertsOf (S.treeTriangles a.1) ∧ a.2.1 ∈ P := fun a ha => by
    have h := List.mem_toFinset.1 (Finset.mem_sigma.1 ha).2
    rw [List.mem_filter, decide_eq_true_iff] at h
    exact ⟨hl _ _ h.1, h.2⟩
  rw [← hM]
  refine (Finset.card_le_mul_card_image M 6 fun g _ => (Finset.card_le_card fun a ha =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, (hmem a (Finset.mem_filter.1 ha).1).1,
      (Finset.mem_filter.1 ha).2⟩).trans (S.card_lifts_le g)).trans ?_
  have : Fintype B.Spot := Fintype.ofFinite _
  choose ρ hρ using B.cellOf_surjective 1
  let cut : B.Cell 1 × Fin 3 → B.Spot := fun q => (none, some q.1,
    ![none, some (B.cellOf 2 (ρ q.1)), some (B.cellOf 2 (B.sf (ρ q.1)))] q.2)
  let Sp : Set B.Spot := {g | ∃ p, special p ∧ B.spotCells g = {p}}
  have hsub : (↑(M.image fun a => a.2.1) : Set B.Spot) ⊆
      cut '' ((S.T ∪ S.F)ᶜ ×ˢ univ) ∪ heads l ∪ Sp := by
    rintro g hg
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hg)
    obtain ⟨hv, hgP⟩ := hmem a ha
    rcases hP _ hgP with h | h | h
    · obtain ⟨h0, e, he, heT, heF⟩ := h
      obtain ⟨φ, -, ⟨-, he₁, hf₁, -⟩, -⟩ := S.exists_flag_of_mem_verts hv
      obtain ⟨i, hi⟩ : ∃ i : Fin 3, ![none, some (B.cellOf 2 (ρ e)),
          some (B.cellOf 2 (B.sf (ρ e)))] i = a.2.1.2.2 := by
        cases hf : a.2.1.2.2 with
        | none => exact ⟨0, rfl⟩
        | some f =>
          rcases B.flag_of_cellOf_one ((hρ e).trans (he₁ e he)) with g | g | g | g
          · exact ⟨1, by simp [hf₁ f hf, g]⟩
          · exact ⟨1, by simp [hf₁ f hf, g, B.cellOf_sv]⟩
          · exact ⟨2, by simp [hf₁ f hf, g]⟩
          · exact ⟨2, by simp [hf₁ f hf, g, B.cellOf_sv]⟩
      exact .inl (.inl ⟨(e, i), ⟨fun g => g.elim heT heF, mem_univ _⟩,
        Prod.ext h0.symm (Prod.ext he.symm hi)⟩)
    · exact .inl (.inr h)
    · exact .inr h
  have hcut : (cut '' ((S.T ∪ S.F)ᶜ ×ˢ univ)).ncard ≤ 3 * ((S.T ∪ S.F)ᶜ).ncard := by
    refine (ncard_image_le (toFinite _)).trans_eq ?_
    rw [ncard_prod, ncard_univ, Nat.card_fin, mul_comm]
  have hheads : (heads l).ncard ≤ 2 * Nat.card B.Component := by
    calc (heads l).ncard
        ≤ (range fun t => ((l t).head?.map Prod.fst)).ncard :=
          ncard_le_ncard_of_injOn some (by
            rintro g ⟨t, a, m, ht, rfl⟩
            exact ⟨t, by simp [ht]⟩) (fun _ _ _ _ h => Option.some_inj.1 h) (toFinite _)
      _ ≤ Nat.card (Bool × B.Component) := Finite.card_range_le _
      _ = 2 * Nat.card B.Component := by
        rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
  have hSp : Sp.ncard ≤ {p | special p}.ncard :=
    (ncard_le_ncard_of_injOn B.spotCells (t := (fun p => {p}) '' {p | special p})
      (fun g hg => hg.elim fun p hp => ⟨p, hp.1, hp.2.symm⟩) spotCells_injective.injOn
      (toFinite _)).trans (ncard_image_le (toFinite _))
  have hcard := ncard_le_ncard hsub (toFinite _)
  rw [ncard_coe_finset] at hcard
  have := (hcard.trans (ncard_union_le _ _)).trans (add_le_add (ncard_union_le _ _) le_rfl)
  omega

open scoped Classical in
/-- **The trees and points are no more than a power of the flags.** -/
theorem card_le_flags [Fintype Φ] :
    (∀ t, (S.treeTriangles t).ncard ≤ 4 * Fintype.card Φ) ∧
      Fintype.card B.Point ≤ (Fintype.card Φ + 1) ^ 4 ∧
      Fintype.card (Bool × B.Component) ≤ 2 * Fintype.card Φ := by
  have hcell : ∀ k, Nat.card (B.Cell k) ≤ Fintype.card Φ := fun k => by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_surjective _ (B.cellOf_surjective k)
  have hopt : ∀ k, Nat.card (Option (B.Cell k)) ≤ Fintype.card Φ + 1 := fun k => by
    rw [Finite.card_option]
    exact Nat.add_le_add_right (hcell k) 1
  refine ⟨fun t => ?_, ?_, ?_⟩
  · have hfan : ∀ (D : FanData B.Point Φ) (φ : Φ), (D.flagTriangles φ).ncard ≤ 4 := fun D φ => by
      simp only [FanData.flagTriangles]
      split
      · simp
      · exact (ncard_insert_le _ _).trans (by simp)
    have key : ∀ D : Φ → FanData B.Point Φ, ∀ s : Set Φ,
        (⋃ φ ∈ s, (D φ).flagTriangles φ).ncard ≤ 4 * Fintype.card Φ := fun D s => by
      refine (ncard_le_ncard (t := ⋃ φ ∈ (Finset.univ : Finset Φ), (D φ).flagTriangles φ)
        (iUnion₂_subset fun φ _ =>
          subset_iUnion₂ (s := fun φ (_ : φ ∈ (Finset.univ : Finset Φ)) => (D φ).flagTriangles φ)
            φ (Finset.mem_univ φ)) (toFinite _)).trans ?_
      refine (Finset.set_ncard_biUnion_le _ _).trans ?_
      refine (Finset.sum_le_sum fun φ _ => hfan (D φ) φ).trans ?_
      simp [mul_comm]
    obtain ⟨_ | _, C⟩ := t
    exacts [key _ _, key _ _]
  · rw [← Nat.card_eq_fintype_card, Nat.card_prod, Nat.card_prod, Nat.card_prod]
    refine (Nat.mul_le_mul (Nat.mul_le_mul (hopt 0) (Nat.mul_le_mul (hopt 1) (hopt 2)))
      (hopt 0)).trans_eq ?_
    ring
  · rw [← Nat.card_eq_fintype_card, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool),
      Fintype.card_bool, ← Nat.card_eq_fintype_card]
    exact Nat.mul_le_mul_left 2 (Nat.card_le_card_of_surjective _ Quotient.mk_surjective)

end SplitForests

end FlagSurface

end LowDimensionalTopology.Tower.Bundle
