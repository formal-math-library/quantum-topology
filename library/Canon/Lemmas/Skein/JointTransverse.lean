/-
Vertical transversality of a stated tangle to several cuts at once.
-/
import Canon.Skein.TangleLift

/-!
# Joint vertical transversality

`Skein.StatedTangle.IsJointlyVerticallyTransverse c T` asks for one parametrisation of the
tangle `T` that is vertically transverse to every member `c k` of a family of subsets of the
surface.  This file contains its formal properties:

* it gives vertical transversality to each member
  (`Skein.StatedTangle.IsJointlyVerticallyTransverse.isVerticallyTransverse`);
* for a nonempty family all of whose members are one set it is vertical transversality to that
  set (`Skein.StatedTangle.isJointlyVerticallyTransverse_iff_of_forall_eq`);
* it depends only on the set of the members of the family
  (`Skein.StatedTangle.IsJointlyVerticallyTransverse.of_range_subset`,
  `Skein.StatedTangle.isJointlyVerticallyTransverse_congr`,
  `Skein.StatedTangle.isJointlyVerticallyTransverse_comp_iff`);
* a tangle that meets no member of the family is jointly transverse to it
  (`Skein.StatedTangle.isJointlyVerticallyTransverse_of_forall_notMem`), and members that the
  tangle does not meet can be added to a family
  (`Skein.StatedTangle.IsJointlyVerticallyTransverse.of_forall_mem_range_or_notMem`).
-/

open scoped Manifold ContDiff Topology
open Set

universe u

namespace Skein

namespace StatedTangle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type u} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {ι κ : Type*} {c : ι → Set S} {c' : κ → Set S} {c₀ : Set S}
  {T : StatedSurfaceTangle I S}

/-- A tangle that is vertically transverse to all members of a family at once is vertically
transverse to each of them. -/
theorem IsJointlyVerticallyTransverse.isVerticallyTransverse
    (h : T.IsJointlyVerticallyTransverse c) (k : ι) : T.IsVerticallyTransverse (c k) := by
  obtain ⟨n, m, cl, a, σ, hp, hT, hk⟩ := h
  exact ⟨n, m, cl, a, σ, hp, hT, (hk k).1, (hk k).2.1, (hk k).2.2⟩

/-- Joint vertical transversality passes to every family whose members are members of the given
family. -/
theorem IsJointlyVerticallyTransverse.of_range_subset (h : T.IsJointlyVerticallyTransverse c)
    (hsub : range c' ⊆ range c) : T.IsJointlyVerticallyTransverse c' := by
  obtain ⟨n, m, cl, a, σ, hp, hT, hk⟩ := h
  refine ⟨n, m, cl, a, σ, hp, hT, fun k' => ?_⟩
  obtain ⟨k, hk'⟩ := hsub (mem_range_self k')
  rw [← hk']
  exact hk k

/-- Joint vertical transversality depends only on the set of the members of the family. -/
theorem isJointlyVerticallyTransverse_congr (h : range c = range c') :
    T.IsJointlyVerticallyTransverse c ↔ T.IsJointlyVerticallyTransverse c' :=
  ⟨fun hT => hT.of_range_subset h.ge, fun hT => hT.of_range_subset h.le⟩

/-- Joint vertical transversality passes to the family with another indexing. -/
theorem IsJointlyVerticallyTransverse.comp (h : T.IsJointlyVerticallyTransverse c)
    (g : κ → ι) : T.IsJointlyVerticallyTransverse fun k => c (g k) :=
  h.of_range_subset (by rintro _ ⟨k, rfl⟩; exact mem_range_self (g k))

/-- For a surjective change of the indices, joint vertical transversality to the reindexed
family is joint vertical transversality to the family. -/
theorem isJointlyVerticallyTransverse_comp_iff {g : κ → ι} (hg : Function.Surjective g) :
    (T.IsJointlyVerticallyTransverse fun k => c (g k)) ↔ T.IsJointlyVerticallyTransverse c :=
  isJointlyVerticallyTransverse_congr (hg.range_comp c)

/-- **One cut.**  For a nonempty family all of whose members are the set `c₀`, joint vertical
transversality is vertical transversality to `c₀`. -/
theorem isJointlyVerticallyTransverse_iff_of_forall_eq [Nonempty ι] (hc : ∀ k, c k = c₀) :
    T.IsJointlyVerticallyTransverse c ↔ T.IsVerticallyTransverse c₀ := by
  constructor
  · intro h
    obtain ⟨k⟩ := ‹Nonempty ι›
    rw [← hc k]
    exact h.isVerticallyTransverse k
  · rintro ⟨n, m, cl, a, σ, hp, hT, h₁, h₂, h₃⟩
    refine ⟨n, m, cl, a, σ, hp, hT, fun k => ?_⟩
    rw [hc k]
    exact ⟨h₁, h₂, h₃⟩

/-- Vertical transversality to one set is joint vertical transversality to every family all of
whose members are this set. -/
theorem IsVerticallyTransverse.isJointlyVerticallyTransverse
    (h : T.IsVerticallyTransverse c₀) (hc : ∀ k, c k = c₀) :
    T.IsJointlyVerticallyTransverse c := by
  obtain ⟨n, m, cl, a, σ, hp, hT, h₁, h₂, h₃⟩ := h
  refine ⟨n, m, cl, a, σ, hp, hT, fun k => ?_⟩
  rw [hc k]
  exact ⟨h₁, h₂, h₃⟩

/-- A tangle that meets no member of a family is vertically transverse to all of them at
once. -/
theorem isJointlyVerticallyTransverse_of_forall_notMem
    (h : ∀ k, ∀ p ∈ T.1.1, p.1 ∉ c k) : T.IsJointlyVerticallyTransverse c := by
  obtain ⟨n, m, cl, a, σ, hp, hB, he⟩ := T.2
  refine ⟨n, m, cl, a, σ, hp, Prod.ext hB he, fun k => ⟨fun i p hp2 hpc => ?_,
    fun j p hpr hpc => ?_, fun p hpT _ _ hpc => absurd hpc (h k p hpT)⟩⟩
  · exact absurd hpc (h k _ (by rw [hB]; exact Or.inl ⟨i, p.1, p.2, abs_le.2 hp2, rfl⟩))
  · exact absurd hpc (h k _ (by rw [hB]; exact Or.inr (mem_iUnion.2 ⟨j, p, hpr, rfl⟩)))

/-- Joint vertical transversality passes to a family each of whose members is a member of the
given family or a set that the tangle does not meet. -/
theorem IsJointlyVerticallyTransverse.of_forall_mem_range_or_notMem
    (h : T.IsJointlyVerticallyTransverse c)
    (h' : ∀ k', c' k' ∈ range c ∨ ∀ p ∈ T.1.1, p.1 ∉ c' k') :
    T.IsJointlyVerticallyTransverse c' := by
  obtain ⟨n, m, cl, a, σ, hp, hT, hk⟩ := h
  have hB : T.1.1 = bandSystemSet cl a := congrArg Prod.fst hT
  refine ⟨n, m, cl, a, σ, hp, hT, fun k' => ?_⟩
  rcases h' k' with ⟨k, hk'⟩ | hno
  · rw [← hk']
    exact hk k
  · refine ⟨fun i p hp2 hpc => ?_, fun j p hpr hpc => ?_,
      fun p hpT _ _ hpc => absurd hpc (hno p hpT)⟩
    · exact absurd hpc (hno _ (by rw [hB]; exact Or.inl ⟨i, p.1, p.2, abs_le.2 hp2, rfl⟩))
    · exact absurd hpc (hno _ (by rw [hB]; exact Or.inr (mem_iUnion.2 ⟨j, p, hpr, rfl⟩)))

/-- Every tangle is vertically transverse to the members of the empty family at once. -/
theorem isJointlyVerticallyTransverse_of_isEmpty [IsEmpty ι] :
    T.IsJointlyVerticallyTransverse c := by
  obtain ⟨n, m, cl, a, σ, hp, hB, he⟩ := T.2
  exact ⟨n, m, cl, a, σ, hp, Prod.ext hB he, fun k => isEmptyElim k⟩

end StatedTangle

end Skein
