/-
Thin strips and the cut systems of a part of a surface.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.Ends
import Canon.Lemmas.StatementNotions.OpenModuli.Cuts.Proofs.Remove
import Canon.Lemmas.StatementNotions.OpenModuli.Cuts.Proofs.Thicken

/-!
# Thin strips

A strip can be replaced by a strip with the same middle arc in a given neighbourhood of this arc. So
the arcs of a cut system that lie in an open part of the surface are middle arcs of strips of this
part, and they form a cut system of it if the other arcs separate the part from the rest.

## Main results

* `StatementNotions.OpenModuli.Strip.exists_thin`
* `StatementNotions.OpenModuli.IsCutSystem.comap`
-/

open Set Function Topology Manifold
open scoped ContDiff unitInterval

noncomputable section

namespace StatementNotions.OpenModuli

/-- A strip can be made thin: every neighbourhood of its middle arc contains a strip with the same
middle arc. -/
theorem Strip.exists_thin {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    (κ : Strip S) {U : Set S} (hU : IsOpen U) (h : range κ.arc.1 ⊆ U) :
    ∃ κ' : Strip S, κ'.arc = κ.arc ∧ range κ'.toFun ⊆ U := by
  obtain ⟨δ, hδ, hd⟩ := κ.exists_between_disjoint hU.isClosed_compl
    (disjoint_compl_right_iff_subset.2 h)
  obtain ⟨g, hg, hgi, hgδ, hg3⟩ := StatementNotions.OpenModuli.exists_thin hδ.1
  have hgm : ∀ z, g z ∈ halfAnnulus := fun z => by
    have := abs_lt.1 (hgδ z)
    exact ⟨by linarith [hδ.2], by linarith [hδ.2]⟩
  have h1 : ∀ z, (toHalfAnnulus (g z)).1 = g z := fun z => coe_toHalfAnnulus (hgm z)
  refine ⟨⟨κ.toFun ∘ toHalfAnnulus ∘ g, fun z => ?_, fun z w hzw => ?_⟩, ?_, ?_⟩
  · exact IsLocalDiffeomorphAt.comp (hf := IsLocalDiffeomorphAt.comp (hf := hg z)
      (hg := isLocalDiffeomorphAt_toHalfAnnulus (hgm z))) (hg := κ.isLocalDiffeomorph _)
  · exact hgi ((h1 z).symm.trans ((congrArg Subtype.val (κ.injective hzw)).trans (h1 w)))
  · refine Subtype.ext (ContinuousMap.ext fun t => congrArg κ.toFun (Subtype.ext ?_))
    exact (h1 _).trans (hg3 _ (norm_middlePoint _))
  · rintro _ ⟨z, rfl⟩
    refine not_not.1 fun h' => disjoint_left.1 hd (mem_image_of_mem _ ?_) h'
    show ‖(toHalfAnnulus (g z)).1.1‖ ∈ Ioo _ _
    have := abs_lt.1 (hgδ z)
    rw [h1]
    exact ⟨by linarith, by linarith⟩

/-- The arcs of a cut system that lie in a part of the surface cut this part into simply connected
pieces, if the other arcs separate the part from the rest. -/
theorem IsCutSystem.comap {Y Z ι ι' : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [ChartedSpace (EuclideanHalfSpace 2) Y] [ChartedSpace (EuclideanHalfSpace 2) Z] [T2Space Z]
    [Finite ι] {κ : ι → Strip Z} (hκ : IsCutSystem κ) {g : Y → Z} (hg : IsOpenEmbedding g)
    {V : Set Z} (hV : IsOpen V) (hd : Disjoint (range g) V)
    (hr : (⋃ i, range (κ i).arc.1)ᶜ ⊆ range g ∪ V) {ν : ι' → Strip Y}
    (hν : Pairwise fun i j => Disjoint (range (ν i).arc.1) (range (ν j).arc.1))
    (hνκ : ⋃ j, range (ν j).arc.1 = g ⁻¹' ⋃ i, range (κ i).arc.1) : IsCutSystem ν := by
  refine ⟨hν, fun y hy => ?_⟩
  set W := (⋃ i, range (κ i).arc.1)ᶜ with hWdef
  have hW : IsOpen W := (isClosed_iUnion_arc κ).isOpen_compl
  have hN : (⋃ j, range (ν j).arc.1)ᶜ = g ⁻¹' W := by rw [hνκ, preimage_compl]
  have hy' : y ∈ g ⁻¹' W := hN.le hy
  have h1 : W = g '' (g ⁻¹' W) ∪ V ∩ W := by
    rw [image_preimage_eq_inter_range, inter_comm W, ← union_inter_distrib_right, eq_comm,
      inter_eq_right]
    exact hr
  have h2 := connectedComponentIn_image_union hg (hW.preimage hg.continuous) (hV.inter hW)
    (hd.mono (image_subset_range _ _) inter_subset_left) hy'
  rw [← h1] at h2
  have h3 := hκ.simplyConnected (g y) hy'
  rw [← hWdef, h2] at h3
  rw [hN]
  exact (hg.isEmbedding.homeomorphImage _).toHomotopyEquiv.simplyConnectedSpace

end StatementNotions.OpenModuli
