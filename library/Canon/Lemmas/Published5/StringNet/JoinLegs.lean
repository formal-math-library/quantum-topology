import Canon.Lemmas.FurtherTheorems.AnnularNets.Agreement
import Canon.Lemmas.FurtherTheorems.AnnularNets.HeightMap
import Canon.Published5.StringNet.Join

/-!
# Parts of a composite graph

Off the second of two graphs that meet only in ends of legs their composite is the first one, and
off the first graph it is the second one.

## Main results

* `Published5.StringNet.MeetAtLegs.join_agreeOutside_left`, `join_agreeOutside_right`: the parts of
  the composite.
* `Published5.StringNet.MeetAtLegs.join_congr`: changes of the two graphs.
* `Published5.StringNet.MeetAtLegs.hasValue_left`, `hasValue_right`: values in discs that miss one
  of the two graphs.
-/

open CategoryTheory MonoidalCategory Set Topology
open BordismPresentation.StringNet BordismPresentation.StringNets
open FurtherTheorems.AnnularNets
open scoped Manifold

universe s v u

namespace Published5.StringNet

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S} {G₁ G₂ G₁' G₂' : ColouredGraph C σ U}

namespace MeetAtLegs

/-- Off the second graph the joined graph is the first one. -/
theorem join_agreeOutside_left (h : MeetAtLegs G₁ G₂) :
    h.join.AgreeOutside G₁.toGraphData G₂.support := by
  classical
  have := σ.t2Space
  exact h.isJoint.agreeOutside (b := true) (b' := false) (by simp)

/-- Off the first graph the joined graph is the second one. -/
theorem join_agreeOutside_right (h : MeetAtLegs G₁ G₂) :
    h.join.AgreeOutside G₂.toGraphData G₁.support := by
  classical
  have := σ.t2Space
  exact h.isJoint.agreeOutside (b := false) (b' := true) (by simp)

/-- The joined graph has no vertex where the two graphs meet. -/
theorem vertex_join_notMem (h : MeetAtLegs G₁ G₂) (v : Fin h.join.numVertices)
    (h₁ : h.join.vertex v ∈ G₁.support) : h.join.vertex v ∉ G₂.support := fun h₂ => by
  classical
  have := σ.t2Space
  obtain ⟨p, hp⟩ := h.isJoint.support _ h₁ h₂
  exact h.isJoint.vertex_ne v p hp

/-- The points of the joined graph. -/
theorem support_join_subset (h : MeetAtLegs G₁ G₂) : h.join.support ⊆ G₁.support ∪ G₂.support :=
  fun _ hx => or_iff_not_imp_right.2 fun h₂ =>
    have := σ.t2Space
    support_sdiff_subset (isClosed_support G₂) h.join_agreeOutside_left.1 ⟨hx, h₂⟩

/-- The common points of the two graphs are finitely many. -/
theorem finite (h : MeetAtLegs G₁ G₂) : (G₁.support ∩ G₂.support).Finite :=
  (finite_range G₁.vertex).subset fun x hx => by
    obtain ⟨e, -, he, -⟩ := h x hx.1 hx.2
    exact ⟨_, (G₁.edge_one e).symm.trans he⟩

/-- **The joined graph changes where the two graphs change**, when these changes are off the other
graph. -/
theorem join_congr (h : MeetAtLegs G₁ G₂) (h' : MeetAtLegs G₁' G₂') {K₁ K₂ : Set S}
    (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂) (a₁ : G₁.AgreeOutside G₁'.toGraphData K₁)
    (a₂ : G₂.AgreeOutside G₂'.toGraphData K₂) (d₁ : Disjoint K₁ (G₂.support ∪ G₂'.support))
    (d₂ : Disjoint K₂ (G₁.support ∪ G₁'.support)) :
    h.join.AgreeOutside h'.join.toGraphData (K₁ ∪ K₂) := by
  have := σ.t2Space
  have i₁ : ∀ x ∉ K₁, x ∈ G₁.support ↔ x ∈ G₁'.support := fun x hx =>
    ⟨fun h => support_sdiff_subset hK₁ a₁.1 ⟨h, hx⟩, fun h => support_sdiff_subset hK₁ a₁.2 ⟨h, hx⟩⟩
  have i₂ : ∀ x ∉ K₂, x ∈ G₂.support ↔ x ∈ G₂'.support := fun x hx =>
    ⟨fun h => support_sdiff_subset hK₂ a₂.1 ⟨h, hx⟩, fun h => support_sdiff_subset hK₂ a₂.2 ⟨h, hx⟩⟩
  have n₁ : ∀ {x}, x ∈ G₂.support → x ∉ K₁ := fun h hx => disjoint_left.1 d₁ hx (.inl h)
  have n₂ : ∀ {x}, x ∈ G₁.support → x ∉ K₂ := fun h hx => disjoint_left.1 d₂ hx (.inl h)
  refine agreeOutside_of_finite h.join h'.join h.finite (disjoint_left.2 ?_) (disjoint_left.2 ?_)
    (agreeOutside_of_local h.join h'.join fun x hx => ?_)
  · rintro _ hx ⟨v, rfl⟩
    exact h.vertex_join_notMem v hx.1 hx.2
  · rintro _ hx ⟨v, rfl⟩
    exact h'.vertex_join_notMem v ((i₁ _ (n₁ hx.2)).1 hx.1) ((i₂ _ (n₂ hx.1)).1 hx.2)
  obtain ⟨hxK, hxF⟩ := not_or.1 hx
  obtain ⟨hx₁, hx₂⟩ := not_or.1 hxK
  by_cases h₂ : x ∈ G₂.support
  · have h₁ : x ∉ G₁.support := fun h₁ => hxF ⟨h₁, h₂⟩
    refine ⟨(G₁.support ∪ G₁'.support ∪ K₂)ᶜ, (((isClosed_support G₁).union
      (isClosed_support G₁')).union hK₂).isOpen_compl.mem_nhds ?_, ?_⟩
    · rintro ((h | h) | h)
      exacts [h₁ h, h₁ ((i₁ x hx₁).2 h), hx₂ h]
    rw [compl_compl]
    exact AgreeOutside.trans (agreeOutside_mono (subset_union_left.trans subset_union_left)
      h.join_agreeOutside_right) (AgreeOutside.trans (agreeOutside_mono subset_union_right a₂)
        (agreeOutside_mono (subset_union_right.trans subset_union_left)
          ⟨h'.join_agreeOutside_right.2, h'.join_agreeOutside_right.1⟩))
  · refine ⟨(G₂.support ∪ G₂'.support ∪ K₁)ᶜ, (((isClosed_support G₂).union
      (isClosed_support G₂')).union hK₁).isOpen_compl.mem_nhds ?_, ?_⟩
    · rintro ((h | h) | h)
      exacts [h₂ h, h₂ ((i₂ x hx₂).2 h), hx₁ h]
    rw [compl_compl]
    exact AgreeOutside.trans (agreeOutside_mono (subset_union_left.trans subset_union_left)
      h.join_agreeOutside_left) (AgreeOutside.trans (agreeOutside_mono subset_union_right a₁)
        (agreeOutside_mono (subset_union_right.trans subset_union_left)
          ⟨h'.join_agreeOutside_left.2, h'.join_agreeOutside_left.1⟩))

variable [PivotalCategoryB C] {k : ℂ → S} {Q : Set ℂ} {L : List (Leg C)} {c : 𝟙_ C ⟶ legsObj L}

/-- In a piece off the second graph the joined graph has the values of the first one. -/
theorem hasValue_left (h : MeetAtLegs G₁ G₂) (hQ : IsPiece Q) (hd : Disjoint (k '' Q) G₂.support)
    (hv : HasValue G₁.toGraphData k Q L c) : HasValue h.join.toGraphData k Q L c :=
  have := σ.t2Space
  hasValue_of_agreeOutside (isClosed_support G₂)
    ⟨h.join_agreeOutside_left.2, h.join_agreeOutside_left.1⟩ hv hQ hd

/-- In a piece off the first graph the joined graph has the values of the second one. -/
theorem hasValue_right (h : MeetAtLegs G₁ G₂) (hQ : IsPiece Q) (hd : Disjoint (k '' Q) G₁.support)
    (hv : HasValue G₂.toGraphData k Q L c) : HasValue h.join.toGraphData k Q L c :=
  have := σ.t2Space
  hasValue_of_agreeOutside (isClosed_support G₁)
    ⟨h.join_agreeOutside_right.2, h.join_agreeOutside_right.1⟩ hv hQ hd

end MeetAtLegs

end Published5.StringNet
