/-
Adding an arc to a cut system.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Cuts.Proofs.Remove
import Canon.Lemmas.StatementNotions.OpenModuli.Cuts.Proofs.Separate

/-!
# Adding an arc

A strip whose middle arc avoids those of a finite cut system can be added to it: its arc cuts one
of the simply connected pieces into two.

## Main results

* `StatementNotions.OpenModuli.IsCutSystem.insert`
-/

open Set Topology TopologicalSpace Manifold
open scoped ContDiff unitInterval

noncomputable section

namespace StatementNotions.OpenModuli

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [T2Space S]
  {ι : Type*} [Finite ι]

/-- The middle arc of a strip cuts a simply connected piece into two. -/
theorem Strip.isSimplyConnected_component_diff (c : Strip S) {U : Set S} (hU : IsOpen U)
    (hsc : ∀ x ∈ U, IsSimplyConnected (connectedComponentIn U x)) (hc : range c.arc.1 ⊆ U) :
    (∀ x ∈ U \ range c.arc.1, IsSimplyConnected (connectedComponentIn (U \ range c.arc.1) x)) ∧
      ∃ δ > 0, ∀ x ∈ between (3 - δ) 3, ∀ y ∈ between 3 (3 + δ),
        connectedComponentIn (U \ range c.arc.1) (c.toFun x) ≠
          connectedComponentIn (U \ range c.arc.1) (c.toFun y) := by
  have : LocallyPathConnectedSpace S :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) S
  obtain ⟨δ, hδ, hd⟩ := c.exists_between_disjoint hU.isClosed_compl
    (disjoint_compl_right_iff_subset.2 hc)
  have he := c.isOpenEmbedding
  have : Nonempty halfAnnulus := ⟨middlePoint 0⟩
  set e := he.toOpenPartialHomeomorph
  have hinv : ∀ x, e.symm (c.toFun x) = x := fun x => e.left_inv (mem_univ x)
  set N := c.toFun '' between (3 - δ) (3 + δ)
  set r : S → ℝ := fun y => ‖(e.symm y).1.1‖ - 3
  have hr : ∀ x, r (c.toFun x) = ‖x.1.1‖ - 3 := fun x => by simp only [r, hinv]
  have hδ3 := hδ.1
  have hsimp : ∀ {a b : ℝ}, 3 - δ ≤ a → a < b → b ≤ 3 + δ →
      IsSimplyConnected (c.toFun '' between a b) := fun h1 h2 h3 =>
    he.isEmbedding.isSimplyConnected_image.2
      (isSimplyConnected_between (by linarith [hδ.2]) h2 (by linarith [hδ.2]))
  have hpos : N ∩ {y | 0 < r y} = c.toFun '' between 3 (3 + δ) := by
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      exact mem_image_of_mem _ ⟨sub_pos.1 (hr x ▸ hy), hx.2⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨mem_image_of_mem _ ⟨by linarith [hx.1], hx.2⟩, (sub_pos.2 hx.1).trans_eq (hr x).symm⟩
  have hneg : N ∩ {y | r y < 0} = c.toFun '' between (3 - δ) 3 := by
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      exact mem_image_of_mem _ ⟨hx.1, sub_neg.1 (hr x ▸ hy)⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨mem_image_of_mem _ ⟨hx.1, by linarith [hx.2]⟩, (hr x).trans_lt (sub_neg.2 hx.2)⟩
  have hLN : range c.arc.1 ⊆ N := by
    rw [c.range_arc]
    exact image_mono fun x (hx : ‖x.1.1‖ = 3) => ⟨by linarith, by linarith⟩
  have hrc : ContinuousOn r N := by
    refine .sub (.norm ?_) continuousOn_const
    refine (continuous_subtype_val.comp continuous_subtype_val).comp_continuousOn
      (e.continuousOn_symm.mono ?_)
    rintro _ ⟨x, -, rfl⟩
    exact e.map_source (mem_univ x)
  have hr0 : ∀ y ∈ N, r y = 0 ↔ y ∈ range c.arc.1 := by
    rintro _ ⟨x, -, rfl⟩
    rw [hr, sub_eq_zero, c.range_arc, he.injective.mem_set_image]
    rfl
  obtain ⟨h1, h2⟩ := StatementNotions.OpenModuli.isSimplyConnected_component_diff hU hsc
    c.isClosed_range_arc (he.isOpenMap _ (isOpen_between _ _)) hLN
    (disjoint_compl_right_iff_subset.1 hd) (hsimp le_rfl (by linarith) le_rfl).isPathConnected hrc
    hr0 (hpos ▸ hsimp (by linarith) (by linarith) le_rfl)
    (hneg ▸ hsimp le_rfl (by linarith) (by linarith))
  exact ⟨h1, δ, hδ.1, fun x hx y hy => (h2 _ (hpos.ge (mem_image_of_mem _ hy)) _
    (hneg.ge (mem_image_of_mem _ hx))).symm⟩

/-- A strip whose middle arc avoids those of a cut system can be added to it. -/
theorem IsCutSystem.insert {κ : ι → Strip S} (h : IsCutSystem κ) (c : Strip S)
    (hc : ∀ i, Disjoint (range c.arc.1) (range (κ i).arc.1)) :
    IsCutSystem fun i : Option ι => i.elim c κ where
  disjoint
    | none, none, hij => absurd rfl hij
    | none, some j, _ => hc j
    | some i, none, _ => (hc i).symm
    | some i, some j, hij => h.disjoint fun hij' => hij (congrArg some hij')
  simplyConnected x hx := by
    have hU : IsOpen (⋃ i, range (κ i).arc.1)ᶜ :=
      (isClosed_iUnion_of_finite fun i => (κ i).isClosed_range_arc).isOpen_compl
    have hV : (⋃ i : Option ι, range (i.elim c κ).arc.1)ᶜ =
        (⋃ i, range (κ i).arc.1)ᶜ \ range c.arc.1 := by
      rw [iUnion_option, compl_union, inter_comm]
      rfl
    rw [hV]
    exact (c.isSimplyConnected_component_diff hU (fun y hy => h.simplyConnected y hy)
      (disjoint_compl_right_iff_subset.1 (by simpa using hc))).1 x (hV ▸ hx)

end StatementNotions.OpenModuli
