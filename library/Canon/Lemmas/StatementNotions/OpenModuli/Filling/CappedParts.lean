/-
Parts of capped surfaces.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.Components
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.EndArcs

/-!
# Parts of capped surfaces

An open and closed part of a capped surface is a capped surface with the half plane charts in it.

## Main definitions

* `StatementNotions.OpenModuli.CappedSurface.part`: the part.
* `StatementNotions.OpenModuli.CappedSurface.partMap`: the surfaces without half discs.
-/

open Set Function Topology TopologicalSpace Manifold
open scoped ContDiff unitInterval

noncomputable section

namespace StatementNotions.OpenModuli.CappedSurface

variable {ι : Type} (M : CappedSurface ι) {U : Opens M.carrier} (hU : IsClosed (U : Set M.carrier))

theorem isLocalDiffeomorph_part (i : {i // range (M.cap i) ⊆ U}) :
    IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ fun y => (⟨M.cap i y, i.2 ⟨y, rfl⟩⟩ : U) := fun y =>
  .of_comp_left ((M.isLocalDiffeomorph_cap i).contMDiff.continuous.subtype_mk _).continuousAt
    (isLocalDiffeomorph_subtype_val U _) (M.isLocalDiffeomorph_cap i y)

/-- An open and closed part of a capped surface, with the half plane charts in it. -/
def part : CappedSurface {i // range (M.cap i) ⊆ U} where
  carrier := U
  compactSpace := isCompact_iff_compactSpace.1 hU.isCompact
  orientation := M.orientation.restrictOpens U
  cap i y := ⟨M.cap i y, i.2 ⟨y, rfl⟩⟩
  isLocalDiffeomorph_cap := M.isLocalDiffeomorph_part
  injective_cap i _ _ h := M.injective_cap i (congrArg Subtype.val h)
  preserves_cap i y := .of_comp_left (M.orientation.restrictOpens_preserves U _)
    (M.preserves_cap i y)
    ((isLocalDiffeomorph_subtype_val U _).mdifferentiableAt (n := ∞) (by simp))
    ((M.isLocalDiffeomorph_part i y).mdifferentiableAt (by simp))
  disjoint_cap i k hik := disjoint_left.2 (by
    rintro _ ⟨y, rfl⟩ ⟨z, hz⟩
    exact disjoint_left.1 (M.disjoint_cap fun h => hik (Subtype.ext h)) ⟨y, rfl⟩
      ⟨z, congrArg Subtype.val hz⟩)

include hU in
/-- The half plane charts that meet a part lie in it. -/
theorem range_cap_subset {i : ι} {y : EuclideanHalfSpace 2} (h : M.cap i y ∈ U) :
    range (M.cap i) ⊆ U :=
  range_subset_iff.2 (forall_mem_of_preconnectedSpace hU
    (M.isLocalDiffeomorph_cap i).contMDiff.continuous h)

theorem mem_opened_part (x : (M.part hU).carrier) :
    x ∈ (M.part hU).opened ↔ Subtype.val (p := (· ∈ U)) x ∈ M.opened := by
  simp only [opened, mem_compl_iff, mem_iUnion, not_exists]
  refine ⟨fun h i ⟨y, hy, hyx⟩ => ?_, fun h i ⟨y, hy, hyx⟩ => h i ⟨y, hy, congrArg Subtype.val hyx⟩⟩
  exact h ⟨i, M.range_cap_subset hU (hyx ▸ x.2)⟩ ⟨y, hy, Subtype.ext hyx⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {j : S → M.carrier}
  (hj : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ j)

/-- The part of the surface without half discs over a part of the capped surface. -/
def openedPart (U : Opens M.carrier) : Opens S :=
  ⟨j ⁻¹' U, U.isOpen.preimage hj.contMDiff.continuous⟩

/-- The embedding of a part. -/
def partMap (x : M.openedPart hj U) : (M.part hU).carrier := ⟨j x, x.2⟩

theorem isLocalDiffeomorph_partMap :
    IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ (M.partMap hU hj) := fun x =>
  .of_comp_left ((hj.contMDiff.continuous.comp continuous_subtype_val).subtype_mk _).continuousAt
    (isLocalDiffeomorph_subtype_val U _)
    (IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_subtype_val _ x) (hj x))

theorem injective_partMap (hji : Injective j) : Injective (M.partMap hU hj) := fun _ _ h =>
  Subtype.ext (hji (congrArg Subtype.val h))

theorem range_partMap (hjr : range j = M.opened) :
    range (M.partMap hU hj) = (M.part hU).opened := by
  ext x
  rw [M.mem_opened_part hU x, ← hjr]
  exact ⟨fun ⟨y, hy⟩ => ⟨y, congrArg Subtype.val hy⟩,
    fun ⟨y, hy⟩ => ⟨⟨y, (congrArg (· ∈ U) hy).mpr x.2⟩, Subtype.ext hy⟩⟩

variable {M}

include hU in
theorem isClosed_openedPart : IsClosed (M.openedPart hj U : Set S) :=
  hU.preimage hj.contMDiff.continuous

/-- The strips of a part run around the half discs of the part. -/
theorem RunsAround.part {κ : Type*} {l : κ → Strip S}
    {k : {k // range (l k).toFun ⊆ M.openedPart hj U}} {i : {i // range (M.cap i) ⊆ U}}
    (h : M.RunsAround j (l k) i) :
    (M.part hU).RunsAround (M.partMap hU hj) (partStrips l (M.openedPart hj U) k) i := by
  obtain ⟨r, hr, s, h | h⟩ := h
  · exact ⟨r, hr, s, .inl fun t => Subtype.ext (h t)⟩
  · exact ⟨r, hr, s, .inr fun t => Subtype.ext (h t)⟩

include hU in
/-- A strip that runs around a half disc of a part lies in the part, and conversely. -/
theorem RunsAround.range_subset_iff {κ : Strip S} {i : ι} (h : M.RunsAround j κ i) :
    range κ.toFun ⊆ M.openedPart hj U ↔ range (M.cap i) ⊆ U := by
  obtain ⟨z, y, hzy⟩ : ∃ z y, j (κ.toFun z) = M.cap i y := by
    obtain ⟨r, hr, s, h | h⟩ := h
    · exact ⟨_, _, h 0⟩
    · exact ⟨_, _, h 0⟩
  constructor
  · intro h
    refine M.range_cap_subset hU (y := y) ?_
    rw [← hzy]
    exact h ⟨z, rfl⟩
  · intro h
    refine κ.range_subset (isClosed_openedPart hU hj) (z := z) ?_
    show j _ ∈ U
    rw [hzy]
    exact h ⟨y, rfl⟩

end StatementNotions.OpenModuli.CappedSurface
