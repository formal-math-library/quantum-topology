/-
Homeomorphisms of the complements of finite sets extend over the missing points.
-/
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Topology.Neighborhoods

/-!
# Filling in finitely many punctures

If the points of a finite set of a compact Hausdorff space are not isolated and have small
neighbourhoods staying connected without them, then a homeomorphism of the complement onto the
complement of such a set in another such space extends to a homeomorphism of the spaces.

## Main results

* `TopologicalSpace.exists_homeomorph_of_compl_finite`: the extension.
-/

open Set Filter Topology

noncomputable section

namespace TopologicalSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
  [CompactSpace Y] {P : Set X} {Q : Set Y}

/-- Arbitrarily small connected punctured neighbourhoods at the points of a set, none isolated. -/
def HasConnectedPunctures (P : Set X) : Prop :=
  ∀ p ∈ P, (𝓝[≠] p).NeBot ∧ ∀ N ∈ 𝓝 p, ∃ U ⊆ N, IsOpen U ∧ p ∈ U ∧ IsPreconnected (U \ {p})

omit [T2Space Y] [CompactSpace Y] [TopologicalSpace Y] in
/-- Near a point, a finite set has no other point. -/
theorem eventually_notMem_of_finite (hP : P.Finite) (p : X) : ∀ᶠ r in 𝓝[≠] p, r ∉ P := by
  filter_upwards [nhdsWithin_le_nhds ((hP.subset (sdiff_subset (t := {p}))).isClosed.isOpen_compl
    |>.mem_nhds (by simp : p ∈ (P \ {p})ᶜ)), self_mem_nhdsWithin] with r hr hr' hrP
  exact hr ⟨hrP, hr'⟩

/-- A map defined off a finite set with connected punctures, which is inverted continuously by
`g` off `Q`, has a limit in `Q` at each puncture. -/
theorem exists_tendsto_of_compl_finite (hP : P.Finite) (hP' : HasConnectedPunctures P)
    (hQ : Q.Finite) {f : X → Y} (hf : ContinuousOn f Pᶜ) {g : Y → X}
    (hg : ContinuousOn g Qᶜ) (hgm : MapsTo g Qᶜ Pᶜ) (hgf : LeftInvOn g f Pᶜ) {p : X} (hp : p ∈ P) :
    ∃ y ∈ Q, Tendsto f (𝓝[≠] p) (𝓝 y) := by
  obtain ⟨hne, hU⟩ := hP' p hp
  have hevP : ∀ᶠ r in 𝓝[≠] p, r ∈ Pᶜ := eventually_notMem_of_finite hP p
  have hclQ : ∀ y, MapClusterPt y (𝓝[≠] p) f → y ∈ Q := by
    intro y hy
    by_contra hyQ
    have hgy : ContinuousAt g y := hg.continuousAt (hQ.isClosed.isOpen_compl.mem_nhds hyQ)
    have h1 : MapClusterPt (g y) (𝓝[≠] p) (g ∘ f) := hy.continuousAt_comp hgy
    have h2 : Tendsto (g ∘ f) (𝓝[≠] p) (𝓝 p) :=
      (tendsto_id'.2 nhdsWithin_le_nhds).congr' (hevP.mono fun r hr => (hgf hr).symm)
    have h3 : ClusterPt (g y) (𝓝 p) := h1.clusterPt.mono h2
    exact hgm hyQ ((eq_of_nhds_neBot (ClusterPt.neBot h3) : g y = p) ▸ hp)
  obtain ⟨W, hW, hWdisj⟩ := hQ.t2_separation
  have hev : ∀ᶠ r in 𝓝[≠] p, f r ∈ ⋃ y ∈ Q, W y := by
    by_contra h
    have hcl : IsClosed (⋃ y ∈ Q, W y)ᶜ :=
      (isOpen_biUnion fun y _ => (hW y).2).isClosed_compl
    have : (map f (𝓝[≠] p) ⊓ 𝓟 (⋃ y ∈ Q, W y)ᶜ).NeBot := by
      rw [inf_principal_neBot_iff]
      intro s hs
      by_contra hs'
      refine h (mem_of_superset (mem_map.1 hs) fun r hr => ?_)
      by_contra hr'
      exact hs' ⟨f r, hr, hr'⟩
    obtain ⟨y, hy, hy'⟩ := hcl.isCompact (f := map f (𝓝[≠] p) ⊓ 𝓟 (⋃ y ∈ Q, W y)ᶜ) inf_le_right
    exact hy (mem_biUnion (hclQ y (hy'.mono inf_le_left)) (hW y).1)
  obtain ⟨U, hUN, hUo, hpU, hUc⟩ := hU _ (eventually_nhdsWithin_iff.1 (hev.and hevP))
  have hUP : U \ {p} ⊆ Pᶜ := fun r hr => (hUN hr.1 hr.2).2
  have hUW : f '' (U \ {p}) ⊆ ⋃ y ∈ Q, W y := by
    rintro _ ⟨r, hr, rfl⟩
    exact (hUN hr.1 hr.2).1
  have hmem : U \ {p} ∈ 𝓝[≠] p :=
    inter_mem (nhdsWithin_le_nhds (hUo.mem_nhds hpU)) self_mem_nhdsWithin
  obtain ⟨r₀, hr₀⟩ := Filter.nonempty_of_mem hmem
  obtain ⟨y₀, hy₀Q, hy₀⟩ := mem_iUnion₂.1 (hUW (mem_image_of_mem f hr₀))
  have hsub : f '' (U \ {p}) ⊆ W y₀ := by
    refine (hUc.image f (hf.mono hUP)).subset_left_of_subset_union
      (v := ⋃ y ∈ Q \ {y₀}, W y) (hW y₀).2 (isOpen_biUnion fun y _ => (hW y).2) ?_
      (fun z hz => ?_) ⟨_, mem_image_of_mem f hr₀, hy₀⟩
    · exact disjoint_iUnion₂_right.2 fun y hy => hWdisj hy₀Q hy.1 fun e => hy.2 e.symm
    · obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (hUW hz)
      rcases eq_or_ne y y₀ with rfl | hne'
      · exact Or.inl hzy
      · exact Or.inr (mem_biUnion (show y ∈ Q \ {y₀} from ⟨hy, hne'⟩) hzy)
  refine ⟨y₀, hy₀Q, le_nhds_of_unique_clusterPt fun y (hy : ClusterPt y _) => ?_⟩
  have hyQ := hclQ y hy
  by_contra hne'
  have h1 : f '' (U \ {p}) ∈ map f (𝓝[≠] p) := image_mem_map hmem
  obtain ⟨z, hz, hz'⟩ := clusterPt_iff_nonempty.1 hy ((hW y).2.mem_nhds (hW y).1) h1
  exact (hWdisj hyQ hy₀Q hne').le_bot ⟨hz, hsub hz'⟩

/-- A continuous extension over finitely many punctures. -/
theorem exists_continuous_extension (hP : P.Finite) (hP' : HasConnectedPunctures P)
    (hQ : Q.Finite) {f : X → Y} (hf : ContinuousOn f Pᶜ) {g : Y → X}
    (hg : ContinuousOn g Qᶜ) (hgm : MapsTo g Qᶜ Pᶜ) (hgf : LeftInvOn g f Pᶜ) :
    ∃ F : X → Y, Continuous F ∧ EqOn F f Pᶜ ∧ MapsTo F P Q := by
  classical
  choose y hyQ hy using fun p (hp : p ∈ P) =>
    exists_tendsto_of_compl_finite hP hP' hQ hf hg hgm hgf hp
  refine ⟨fun r => if h : r ∈ P then y r h else f r, continuous_iff_continuousAt.2 fun q => ?_,
    fun r hr => dif_neg hr, fun r hr => by simpa [hr] using hyQ r hr⟩
  by_cases hq : q ∈ P
  · rw [← continuousWithinAt_compl_self, ContinuousWithinAt, dif_pos hq]
    exact (hy q hq).congr' ((eventually_notMem_of_finite hP q).mono fun r hr => by simp [hr])
  · have ho := hP.isClosed.isOpen_compl
    exact ((hf.congr fun r hr => dif_neg hr).continuousAt (ho.mem_nhds hq))

/-- **Filling in punctures.**  A homeomorphism between the complements of finite sets with
connected punctures, in compact Hausdorff spaces, given by inverse maps `f` and `g`, extends to a
homeomorphism carrying the one set onto the other. -/
theorem exists_homeomorph_of_compl_finite [CompactSpace X] (hP : P.Finite)
    (hP' : HasConnectedPunctures P) (hQ : Q.Finite) (hQ' : HasConnectedPunctures Q) {f : X → Y}
    (hf : ContinuousOn f Pᶜ) (hfm : MapsTo f Pᶜ Qᶜ) {g : Y → X} (hg : ContinuousOn g Qᶜ)
    (hgm : MapsTo g Qᶜ Pᶜ) (hgf : LeftInvOn g f Pᶜ) (hfg : LeftInvOn f g Qᶜ) :
    ∃ Φ : X ≃ₜ Y, EqOn Φ f Pᶜ ∧ EqOn Φ.symm g Qᶜ ∧ Φ '' P = Q := by
  obtain ⟨F, hF, hFf, hFP⟩ := exists_continuous_extension hP hP' hQ hf hg hgm hgf
  obtain ⟨G, hG, hGg, hGQ⟩ := exists_continuous_extension hQ hQ' hP hg hf hfm hfg
  have hdX : Dense Pᶜ := fun p => by
    by_cases hp : p ∈ P
    · have := (hP' p hp).1
      refine mem_closure_of_tendsto (f := id) (b := 𝓝[≠] p) nhdsWithin_le_nhds ?_
      filter_upwards [nhdsWithin_le_nhds ((hP.subset (sdiff_subset (t := {p}))).isClosed.isOpen_compl
        |>.mem_nhds (by simp : p ∈ (P \ {p})ᶜ)), self_mem_nhdsWithin] with r hr hr' hrP
      exact hr ⟨hrP, hr'⟩
    · exact subset_closure hp
  have hdY : Dense Qᶜ := fun p => by
    by_cases hp : p ∈ Q
    · have := (hQ' p hp).1
      refine mem_closure_of_tendsto (f := id) (b := 𝓝[≠] p) nhdsWithin_le_nhds ?_
      filter_upwards [nhdsWithin_le_nhds ((hQ.subset (sdiff_subset (t := {p}))).isClosed.isOpen_compl
        |>.mem_nhds (by simp : p ∈ (Q \ {p})ᶜ)), self_mem_nhdsWithin] with r hr hr' hrP
      exact hr ⟨hrP, hr'⟩
    · exact subset_closure hp
  have hGF : G ∘ F = id := Continuous.ext_on hdX (hG.comp hF) continuous_id fun r hr => by
    simp [Function.comp, hFf hr, hGg (hfm hr), hgf hr]
  have hFG : F ∘ G = id := Continuous.ext_on hdY (hF.comp hG) continuous_id fun r hr => by
    simp [Function.comp, hGg hr, hFf (hgm hr), hfg hr]
  refine ⟨⟨⟨F, G, congrFun hGF, congrFun hFG⟩, hF, hG⟩, hFf, hGg, Subset.antisymm ?_ ?_⟩
  · exact hFP.image_subset
  · exact fun y hy => ⟨G y, hGQ hy, congrFun hFG y⟩

end TopologicalSpace

end
