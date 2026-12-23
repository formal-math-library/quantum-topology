/-
Maps of surfaces given off a finite set whose values near it are near a finite set.
-/
import Canon.Lemmas.Sutured.DiagramOfField.Reach
import Mathlib.Topology.ExtendFrom

/-!
# Extension over finitely many punctures

A punctured disc of a surface is connected.  So a continuous map off finitely many points of a
surface, whose values near them are near a finite set, sends a small punctured disc about one of
them near one point of the finite set: the map extends continuously.

## Main results

* `Sutured.exists_nhds_isPreconnected_sdiff`: the punctured discs.
* `Sutured.exists_continuous_extension`: the extension.
-/

open Set Filter Topology Metric

noncomputable section

namespace Sutured

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {P : Set X}

/-- Every neighbourhood of a point of a surface contains one which is nonempty and preconnected
without a given finite set. -/
theorem exists_nhds_isPreconnected_sdiff (hP : P.Finite) (p : X) {N : Set X} (hN : N ∈ 𝓝 p) :
    ∃ B ∈ 𝓝 p, B ⊆ N ∧ (B \ P).Nonempty ∧ IsPreconnected (B \ P) := by
  set φ := chartAt ℂ p
  have hp : p ∈ φ.source := mem_chart_source ℂ p
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem
    (φ.open_target.mem_nhds (φ.map_source hp))
    ((φ.continuousAt_symm (φ.map_source hp)).preimage_mem_nhds (by rwa [φ.left_inv hp])))
  set B := φ.symm '' ball (φ p) ε
  set G := ball (φ p) ε ∩ φ.symm ⁻¹' P
  have hsub : ball (φ p) ε ⊆ φ.target := fun z hz => (hball hz).1
  have hinj : InjOn φ.symm (ball (φ p) ε) := φ.symm.injOn.mono hsub
  have hG : G.Finite := (hP.subset (image_subset_iff.2 inter_subset_right)).of_finite_image
    (hinj.mono inter_subset_left)
  have hdiff : B \ P = φ.symm '' (ball (φ p) ε \ G) := by
    ext x
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hx⟩
      exact ⟨z, ⟨hz, fun h => hx h.2⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hzG⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, fun h => hzG ⟨hz, h⟩⟩
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · refine (φ.symm.isOpen_image_of_subset_source isOpen_ball hsub).mem_nhds
      ⟨φ p, mem_ball_self hε, φ.left_inv hp⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (hball hz).2
  · rw [hdiff]
    exact ((infinite_of_mem_nhds (φ p) (ball_mem_nhds _ hε)).sdiff hG).nonempty.image _
  · rw [hdiff]
    exact (isPreconnected_ball_sdiff hε hG).image _
      (φ.continuousOn_symm.mono (sdiff_subset.trans hsub))

/-- Off finitely many points a surface is dense. -/
theorem dense_compl_of_finite (hP : P.Finite) : Dense Pᶜ := fun p => by
  refine mem_closure_iff_nhds.2 fun N hN => ?_
  obtain ⟨B, -, hBN, ⟨x, hx⟩, -⟩ := exists_nhds_isPreconnected_sdiff hP p hN
  exact ⟨x, hBN hx.1, hx.2⟩

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [RegularSpace Y]

/-- A map which is continuous off a finite set, near which its values are near a finite set,
extends continuously. -/
theorem exists_continuous_extension (hP : P.Finite) {P' : Set Y} (hP' : P'.Finite) {f : X → Y}
    (hf : ∀ x ∉ P, ContinuousAt f x)
    (hnear : ∀ p ∈ P, ∀ O, IsOpen O → P' ⊆ O → ∀ᶠ x in 𝓝[Pᶜ] p, f x ∈ O) :
    ∃ F : X → Y, Continuous F ∧ (∀ x ∉ P, F x = f x) ∧ ∀ p ∈ P, F p ∈ P' := by
  have hd := dense_compl_of_finite hP
  obtain ⟨U, hU, hdisj⟩ := hP'.t2_separation
  have hlim : ∀ p ∈ P, ∃ q ∈ P', Tendsto f (𝓝[Pᶜ] p) (𝓝 q) := by
    intro p hp
    obtain ⟨N, hN, hNU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
      (hnear p hp _ (isOpen_biUnion fun q _ => (hU q).2)
        fun q hq => mem_biUnion hq (hU q).1)
    obtain ⟨B, hB, hBN, ⟨x, hx⟩, hBc⟩ := exists_nhds_isPreconnected_sdiff hP p hN
    have hsub : f '' (B \ P) ⊆ ⋃ q ∈ P', U q :=
      image_subset_iff.2 fun y hy => hNU ⟨hBN hy.1, hy.2⟩
    obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 (hsub (mem_image_of_mem f hx))
    have hone : f '' (B \ P) ⊆ U q := by
      refine (hBc.image f fun y hy => (hf y hy.2).continuousWithinAt).subset_left_of_subset_union
        (v := ⋃ r ∈ P' \ {q}, U r) (hU q).2 (isOpen_biUnion fun r _ => (hU r).2)
        (disjoint_iUnion₂_right.2 fun r hr => hdisj hq hr.1 (Ne.symm hr.2))
        (fun y hy => ?_) ⟨f x, mem_image_of_mem f hx, hxq⟩
      obtain ⟨r, hr, hyr⟩ := mem_iUnion₂.1 (hsub hy)
      rcases eq_or_ne r q with rfl | hne
      · exact Or.inl hyr
      · exact Or.inr (mem_biUnion ⟨hr, hne⟩ hyr)
    refine ⟨q, hq, fun O hO => ?_⟩
    obtain ⟨O', hO'O, hO'o, hqO'⟩ := mem_nhds_iff.1 hO
    have hV := hnear p hp ((O' ∩ U q) ∪ ⋃ r ∈ P' \ {q}, U r)
      ((hO'o.inter (hU q).2).union (isOpen_biUnion fun r _ => (hU r).2)) fun r hr => by
        rcases eq_or_ne r q with rfl | hne
        · exact Or.inl ⟨hqO', (hU r).1⟩
        · exact Or.inr (mem_biUnion ⟨hr, hne⟩ (hU r).1)
    show ∀ᶠ y in 𝓝[Pᶜ] p, f y ∈ O
    filter_upwards [hV, inter_mem_nhdsWithin Pᶜ hB] with y hy hyB
    have hyU : f y ∈ U q := hone (mem_image_of_mem f ⟨hyB.2, hyB.1⟩)
    rcases hy with hy | hy
    · exact hO'O hy.1
    · obtain ⟨r, hr, hyr⟩ := mem_iUnion₂.1 hy
      exact absurd hyU fun h => disjoint_left.1 (hdisj hr.1 hq hr.2) hyr h
  have hon : ContinuousOn f Pᶜ := fun x hx => (hf x hx).continuousWithinAt
  refine ⟨extendFrom Pᶜ f, continuous_extendFrom hd fun x => ?_, extendFrom_extends hon,
    fun p hp => ?_⟩
  · by_cases hx : x ∈ P
    · exact (hlim x hx).imp fun _ => And.right
    · exact ⟨f x, hon x hx⟩
  · obtain ⟨q, hq, hqp⟩ := hlim p hp
    rwa [extendFrom_eq (hd p) hqp]

end Sutured

end
