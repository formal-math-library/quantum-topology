import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Separation.Regular

/-!
# Reaching a higher level

A set with a height reaches the level `b` from the level `a` when every component of its part of
height at least `a` has a point of height at least `b`.  For a compact slab this says that the
components of the part between the two levels all meet the upper end, the condition of a positive
boundary.  The formulation by upper parts is transitive in the levels and does not see changes of
the set below `a`.

## Main definitions

* `StableMappingClass.PositiveBoundary.Reaches S h a b`.

## Main results

* `StableMappingClass.PositiveBoundary.Reaches.trans`
* `StableMappingClass.PositiveBoundary.reaches_iff_slab`
-/

open Set
open scoped Topology

namespace StableMappingClass.PositiveBoundary

variable {Y Y' : Type*} [TopologicalSpace Y] [TopologicalSpace Y'] {S : Set Y} {h : Y → ℝ}
  {a b c : ℝ}

/-- Every component of the part of height at least `a` of `S` has a point of height at least
`b`. -/
def Reaches (S : Set Y) (h : Y → ℝ) (a b : ℝ) : Prop :=
  ∀ y ∈ S, a ≤ h y → ∃ z ∈ connectedComponentIn (S ∩ {x | a ≤ h x}) y, b ≤ h z

/-- A level reaches the levels below it. -/
theorem Reaches.of_le (hba : b ≤ a) : Reaches S h a b := fun y hy hay =>
  ⟨y, mem_connectedComponentIn ⟨hy, hay⟩, hba.trans hay⟩

/-- Reaching is transitive along increasing levels. -/
theorem Reaches.trans (hab : Reaches S h a b) (hbc : Reaches S h b c) (hle : a ≤ b) :
    Reaches S h a c := by
  intro y hy hay
  obtain ⟨z, hz, hbz⟩ := hab y hy hay
  obtain ⟨w, hw, hcw⟩ := hbc z (connectedComponentIn_subset _ _ hz).1 hbz
  refine ⟨w, ?_, hcw⟩
  rw [connectedComponentIn_eq hz]
  exact connectedComponentIn_mono z (inter_subset_inter_right _ fun x hx => hle.trans hx) hw

/-- Reaching is kept by a map that is continuous on the set and keeps the height. -/
theorem Reaches.image {f : Y → Y'} {h' : Y' → ℝ} (hf : ContinuousOn f S)
    (hh : ∀ x ∈ S, h' (f x) = h x) (hS : Reaches S h a b) : Reaches (f '' S) h' a b := by
  rintro _ ⟨y, hy, rfl⟩ hay
  rw [hh y hy] at hay
  obtain ⟨z, hz, hbz⟩ := hS y hy hay
  have hzS := connectedComponentIn_subset _ _ hz
  refine ⟨f z, connectedComponentIn_mono _ ?_
    ((hf.mono inter_subset_left).image_connectedComponentIn_subset ⟨hy, hay⟩
      ⟨z, hz, rfl⟩), (hh z hzS.1).symm ▸ hbz⟩
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨⟨x, hx.1, rfl⟩, (hx.2 : a ≤ h x).trans_eq (hh x hx.1).symm⟩

/-- The part of `S` between two levels. -/
abbrev slab (S : Set Y) (h : Y → ℝ) (a b : ℝ) : Set Y := S ∩ {x | a ≤ h x ∧ h x ≤ b}

variable [T2Space Y]

/-- In a compact slab a point whose component misses the upper end lies in a compact part below
the upper end which is open in the part above the lower end. -/
theorem exists_isolated (hh : Continuous h) (hK : IsCompact (slab S h a b)) {y : Y}
    (hy : y ∈ slab S h a b) (hno : ∀ z ∈ connectedComponentIn (slab S h a b) y, h z ≠ b) :
    ∃ O U : Set Y, IsCompact O ∧ IsOpen U ∧ y ∈ O ∧ O ⊆ {x | h x < b} ∧
      O = S ∩ {x | a ≤ h x} ∩ U := by
  set K := slab S h a b
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let B : Set K := {x | h x = b}
  have hB : IsClosed B := isClosed_eq (hh.comp continuous_subtype_val) continuous_const
  have hemp : (B ∩ ⋂ s : { s : Set K // IsClopen s ∧ (⟨y, hy⟩ : K) ∈ s }, (s : Set K)) = ∅ := by
    rw [← connectedComponent_eq_iInter_isClopen]
    refine eq_empty_of_forall_notMem fun x hx => hno x ?_ hx.1
    rw [connectedComponentIn_eq_image hy]
    exact ⟨x, hx.2, rfl⟩
  obtain ⟨t, ht⟩ := hB.isCompact.elim_finite_subfamily_closed
      _ (fun s : { s : Set K // IsClopen s ∧ (⟨y, hy⟩ : K) ∈ s } => s.2.1.1) hemp
  let C : Set K := ⋂ s ∈ t, (s : Set K)
  have hC : IsClopen C := isClopen_biInter_finset fun s _ => s.2.1
  have hCb : ∀ x ∈ C, h (x : Y) < b := fun x hx => lt_of_le_of_ne x.2.2.2 fun he =>
    (ht.subset ⟨he, hx⟩ : x ∈ (∅ : Set K))
  obtain ⟨V, hV, hVC⟩ := isOpen_induced_iff.1 hC.2
  have hO : Subtype.val '' C = S ∩ {x | a ≤ h x} ∩ (V ∩ {x | h x < b}) := by
    ext x
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x.2.1, x.2.2.1⟩, (hVC.symm ▸ hx : x ∈ Subtype.val ⁻¹' V), hCb x hx⟩
    · rintro ⟨⟨hxS, hxa⟩, hxV, hxb⟩
      exact ⟨⟨x, hxS, hxa, le_of_lt hxb⟩, hVC ▸ hxV, rfl⟩
  refine ⟨_, _, hC.1.isCompact.image continuous_subtype_val,
    hV.inter (isOpen_lt hh continuous_const), ⟨⟨y, hy⟩, mem_iInter₂.2 fun s _ => s.2.2, rfl⟩,
    ?_, hO⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hCb x hx

/-- A compact part below `b`, open in the part above `a`, keeps the set from reaching `b`. -/
theorem not_reaches_of_isolated {O U : Set Y} (hO : IsCompact O) (hU : IsOpen U) (hne : O.Nonempty)
    (hb : O ⊆ {x | h x < b}) (he : O = S ∩ {x | a ≤ h x} ∩ U) : ¬ Reaches S h a b := by
  intro hS
  obtain ⟨y, hy⟩ := hne
  have hy' : y ∈ S ∩ {x | a ≤ h x} ∩ U := he ▸ hy
  obtain ⟨z, hz, hbz⟩ := hS y hy'.1.1 hy'.1.2
  by_cases hzO : z ∈ O
  · exact not_lt.2 hbz (hb hzO)
  have hP := isPreconnected_connectedComponentIn (F := S ∩ {x | a ≤ h x}) (x := y)
  obtain ⟨x, hx, hxU, hxO⟩ := hP U Oᶜ hU hO.isClosed.isOpen_compl
    (fun x hx => (em (x ∈ O)).imp (fun hxO => ((he ▸ hxO : x ∈ _ ∩ U)).2) id)
    ⟨y, mem_connectedComponentIn hy'.1, hy'.2⟩ ⟨z, hz, hzO⟩
  exact hxO (he.symm ▸ ⟨connectedComponentIn_subset _ _ hx, hxU⟩)

/-- **Reaching in slab form**: for a compact slab, every component of the part between the
levels meets the upper one. -/
theorem reaches_iff_slab (hh : Continuous h) (hK : IsCompact (slab S h a b)) :
    Reaches S h a b ↔ ∀ y ∈ slab S h a b, ∃ z ∈ connectedComponentIn (slab S h a b) y, h z = b := by
  constructor
  · intro hS y hy
    by_contra hno
    simp only [not_exists, not_and] at hno
    obtain ⟨O, U, hO, hU, hyO, hOb, he⟩ := exists_isolated hh hK hy hno
    exact not_reaches_of_isolated hO hU ⟨y, hyO⟩ hOb he hS
  · intro hall y hy hay
    rcases le_total b (h y) with hby | hyb
    · exact ⟨y, mem_connectedComponentIn ⟨hy, hay⟩, hby⟩
    · obtain ⟨z, hz, hzb⟩ := hall y ⟨hy, hay, hyb⟩
      exact ⟨z, connectedComponentIn_mono y (inter_subset_inter_right S fun x hx => hx.1) hz,
        hzb.ge⟩

end StableMappingClass.PositiveBoundary
