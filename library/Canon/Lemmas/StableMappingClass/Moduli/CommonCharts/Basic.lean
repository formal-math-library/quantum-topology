/-
Surfaces with common coordinates in one space.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Beltrami.Chart
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.SeveralVariables
import Canon.Lemmas.StableMappingClass.Moduli.CommonCharts.NearIdentity
import Canon.Lemmas.SymmetricProduct.Atlas
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Common coordinates

A surface `X` and surfaces `Y a` are mapped to one space `E`, such as the total space of a family of
curves.  A function on an open part of `E` is a common coordinate if it is a coordinate on each of
the surfaces and the points of the `Y a` with a given coordinate tend to that of `X`.  Maps `h a`
from `X` to the `Y a` tend to the inclusion if they do so in `E` and their derivatives in the common
coordinates tend to the identity.

## Main definitions

* `StableMappingClass.Moduli.IsCommonChart`: a common coordinate.
* `StableMappingClass.Moduli.TendsToInclusion`: maps that tend to the inclusion near a point.

## Main results

* `StableMappingClass.Moduli.TendsToInclusion.tendsToId`: the notion is independent of the
  coordinate.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {α : Type*} {Y : α → Type*}
  [∀ a, TopologicalSpace (Y a)] [∀ a, ChartedSpace ℂ (Y a)] {l : Filter α} {E : Type*}
  [TopologicalSpace E] {i : X → E} {j : ∀ a, Y a → E}

omit [∀ a, TopologicalSpace (Y a)] [∀ a, ChartedSpace ℂ (Y a)] [TopologicalSpace E] in
/-- Changes of coordinates are holomorphic. -/
theorem differentiableAt_coordChange {e e' : OpenPartialHomeomorph X ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X)
    {w : ℂ} (hw : w ∈ e.target) (hw' : e.symm w ∈ e'.source) :
    DifferentiableAt ℂ (fun w => e' (e.symm w)) w := by
  have h := (exists_deriv_ne_zero_transition he he' (e.map_target hw) hw').1
  rwa [e.right_inv hw] at h

/-- The function `u` on the open set `O` is a **common coordinate** of the surfaces `X` and `Y a`
mapped to the space `E`: it is the chart `z` of `X` and the chart `φ a` of `Y a`, and the points of
the `Y a` with a given coordinate tend to that of `X`. -/
structure IsCommonChart (l : Filter α) (i : X → E) (j : ∀ a, Y a → E) (O : Set E) (u : E → ℂ)
    (z : OpenPartialHomeomorph X ℂ) (φ : ∀ a, OpenPartialHomeomorph (Y a) ℂ) : Prop where
  isOpen : IsOpen O
  continuousOn : ContinuousOn u O
  mem_atlas : z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X
  mem_of_mem : ∀ x ∈ z.source, i x ∈ O
  apply_eq : ∀ x ∈ z.source, z x = u (i x)
  eventually_chart : ∀ᶠ a in l, φ a ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (Y a) ∧
    (φ a).source = j a ⁻¹' O ∧ ∀ y ∈ (φ a).source, φ a y = u (j a y)
  tendsto_symm : ∀ x ∈ z.source, ∀ N ∈ 𝓝 (i x), ∀ᶠ p in l ×ˢ 𝓝 (z x),
    p.2 ∈ (φ p.1).target ∧ j p.1 ((φ p.1).symm p.2) ∈ N

/-- A common coordinate of the surfaces is one of a subsequence. -/
theorem IsCommonChart.comp {O : Set E} {u : E → ℂ} {z : OpenPartialHomeomorph X ℂ}
    {φ : ∀ a, OpenPartialHomeomorph (Y a) ℂ} (hc : IsCommonChart l i j O u z φ) {β : Type*}
    {l' : Filter β} {s : β → α} (hs : Tendsto s l' l) :
    IsCommonChart l' i (fun b => j (s b)) O u z fun b => φ (s b) where
  __ := hc
  eventually_chart := hs.eventually hc.eventually_chart
  tendsto_symm x hx N hN := (hs.prodMap tendsto_id).eventually (hc.tendsto_symm x hx N hN)

/-- The maps `h a` from `X` to the `Y a` **tend to the inclusion** near the point `x`, with their
derivatives. -/
structure TendsToInclusion (l : Filter α) (i : X → E) (j : ∀ a, Y a → E) (h : ∀ a, X → Y a)
    (x : X) : Prop where
  tendsto : Tendsto (fun p : α × X => j p.1 (h p.1 p.2)) (l ×ˢ 𝓝 x) (𝓝 (i x))
  exists_chart : ∃ O u z φ, IsCommonChart l i j O u z φ ∧ x ∈ z.source ∧
    TendsToId l (fun a w => φ a (h a (z.symm w))) (z x)

namespace TendsToInclusion

variable {h h' : ∀ a, X → Y a} {x : X}

/-- Subsequences tend to the inclusion. -/
theorem comp (H : TendsToInclusion l i j h x) {β : Type*} {l' : Filter β} {s : β → α}
    (hs : Tendsto s l' l) : TendsToInclusion l' i (fun b => j (s b)) (fun b => h (s b)) x where
  tendsto := H.tendsto.comp (hs.prodMap tendsto_id)
  exists_chart := by
    obtain ⟨O, u, z, φ, hc, hx, hT⟩ := H.exists_chart
    exact ⟨O, u, z, _, hc.comp hs, hx, hT.comp hs⟩

/-- The notion depends on the maps near the point only. -/
theorem congr (H : TendsToInclusion l i j h x) (he : ∀ᶠ p in l ×ˢ 𝓝 x, h p.1 p.2 = h' p.1 p.2) :
    TendsToInclusion l i j h' x where
  tendsto := H.tendsto.congr' (he.mono fun p hp => congrArg (j p.1) hp)
  exists_chart := by
    obtain ⟨O, u, z, φ, hc, hx, hT⟩ := H.exists_chart
    refine ⟨O, u, z, φ, hc, hx, hT.congr ?_⟩
    have h1 : Tendsto (fun p : α × ℂ => (p.1, z.symm p.2)) (l ×ˢ 𝓝 (z x)) (l ×ˢ 𝓝 x) := by
      have := (z.continuousAt_symm (z.map_source hx)).tendsto
      rw [z.left_inv hx] at this
      exact tendsto_fst.prodMk (this.comp tendsto_snd)
    exact (h1.eventually he).mono fun p hp => congrArg (φ p.1) hp

/-- **The notion does not depend on the coordinate.** -/
theorem tendsToId (H : TendsToInclusion l i j h x) {O : Set E} {u : E → ℂ}
    {z : OpenPartialHomeomorph X ℂ} {φ : ∀ a, OpenPartialHomeomorph (Y a) ℂ}
    (hc : IsCommonChart l i j O u z φ) (hx : x ∈ z.source) :
    TendsToId l (fun a w => φ a (h a (z.symm w))) (z x) := by
  obtain ⟨O₁, u₁, z₁, φ₁, hc₁, hx₁, hT⟩ := H.exists_chart
  -- the points near `x` in both charts
  have hs : ∀ᶠ x' in 𝓝 x, x' ∈ z.source ∧ x' ∈ z₁.source :=
    (z.open_source.eventually_mem hx).and (z₁.open_source.eventually_mem hx₁)
  have hz : Tendsto z.symm (𝓝 (z x)) (𝓝 x) := by
    simpa [z.left_inv hx] using (z.continuousAt_symm (z.map_source hx)).tendsto
  have hz₁ : Tendsto z₁.symm (𝓝 (z₁ x)) (𝓝 x) := by
    simpa [z₁.left_inv hx₁] using (z₁.continuousAt_symm (z₁.map_source hx₁)).tendsto
  have hw : ∀ᶠ w in 𝓝 (z x), w ∈ z.target ∧ z.symm w ∈ z.source ∧ z.symm w ∈ z₁.source :=
    (z.open_target.eventually_mem (z.map_source hx)).and (hz.eventually hs)
  have hw₁ : ∀ᶠ w in 𝓝 (z₁ x), w ∈ z₁.target ∧ z₁.symm w ∈ z.source ∧ z₁.symm w ∈ z₁.source :=
    (z₁.open_target.eventually_mem (z₁.map_source hx₁)).and (hz₁.eventually hs)
  have ha := hc.eventually_chart.and hc₁.eventually_chart
  refine (hT.conj (G := fun a w => φ a ((φ₁ a).symm w)) (g := fun w => z (z₁.symm w))
    (k := fun w => z₁ (z.symm w)) (c' := z x) ?_ ?_ ?_ ?_ ?_ ?_).congr ?_
  · filter_upwards [hc₁.tendsto_symm x hx₁ O (hc.isOpen.mem_nhds (hc.mem_of_mem x hx)),
      tendsto_fst.eventually ha] with p hp h1
    exact differentiableAt_coordChange h1.2.1 h1.1.1 hp.1 (h1.1.2.1 ▸ hp.2)
  · exact hw₁.mono fun w hw => differentiableAt_coordChange hc₁.mem_atlas hc.mem_atlas hw.1 hw.2.1
  · filter_upwards [hw₁] with w ⟨hw1, hw2, hw3⟩
    have h1 : Tendsto (fun p : α × ℂ => j p.1 ((φ₁ p.1).symm p.2)) (l ×ˢ 𝓝 w)
        (𝓝 (i (z₁.symm w))) := fun N hN => by
      have h2 := hc₁.tendsto_symm _ hw3 N hN
      rw [z₁.right_inv hw1] at h2
      exact h2.mono fun p hp => hp.2
    have h3 : ContinuousAt u (i (z₁.symm w)) :=
      hc.continuousOn.continuousAt (hc.isOpen.mem_nhds (hc.mem_of_mem _ hw2))
    refine ((h3.tendsto.comp h1).congr' ?_).trans_eq (congrArg 𝓝 (hc.apply_eq _ hw2).symm)
    filter_upwards [h1 (hc.isOpen.mem_nhds (hc.mem_of_mem _ hw2)), tendsto_fst.eventually ha]
      with p hp h4
    exact (h4.1.2.2 _ (h4.1.2.1 ▸ hp)).symm
  · exact hw.mono fun w hw => differentiableAt_coordChange hc.mem_atlas hc₁.mem_atlas hw.1 hw.2.2
  · simp only [z.left_inv hx]
  · filter_upwards [hw] with w ⟨hw1, hw2, hw3⟩
    simp only [z₁.left_inv hw3, z.right_inv hw1]
  · have h1 : Tendsto (fun p : α × ℂ => (p.1, z.symm p.2)) (l ×ˢ 𝓝 (z x)) (l ×ˢ 𝓝 x) :=
      tendsto_fst.prodMk (hz.comp tendsto_snd)
    filter_upwards [(H.tendsto.comp h1) (hc₁.isOpen.mem_nhds (hc₁.mem_of_mem x hx₁)),
      tendsto_fst.eventually ha, tendsto_snd.eventually hw] with p hp h2 h3
    simp only [z₁.left_inv h3.2.2]
    rw [(φ₁ p.1).left_inv]
    exact h2.2.2.1 ▸ hp

end TendsToInclusion

/-- **Extension over a coordinate disc.**  Maps that tend to the inclusion near a closed set `S` can
be changed away from `S` so that they tend to it near a closed part `V` of a common chart as well.
-/
theorem IsCommonChart.exists_extension [CompactSpace X] [RiemannSurface X] {O : Set E} {u : E → ℂ}
    {z : OpenPartialHomeomorph X ℂ} {φ : ∀ a, OpenPartialHomeomorph (Y a) ℂ}
    (hc : IsCommonChart l i j O u z φ) {h : ∀ a, X → Y a} {W S V : Set X} (hW : IsOpen W)
    (hh : ∀ x ∈ W, TendsToInclusion l i j h x) (hS : IsClosed S) (hSW : S ⊆ W) (hV : IsClosed V)
    (hVz : V ⊆ z.source) :
    ∃ (h' : ∀ a, X → Y a) (W' : Set X), IsOpen W' ∧ S ∪ V ⊆ W' ∧
      (∀ x ∈ W', TendsToInclusion l i j h' x) ∧
        ∀ x ∈ S, ∀ᶠ p in l ×ˢ 𝓝 x, h p.1 p.2 = h' p.1 p.2 := by
  classical
  have : IsManifold 𝓘(ℝ, ℂ) ∞ X := .real_of_complex X
  obtain ⟨θ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := 1) 𝓘(ℝ, ℂ)
    hW.isClosed_compl hS (disjoint_compl_left_iff_subset.2 hSW)
  obtain ⟨V₁, hV₁, hVV₁, hV₁z⟩ := normal_exists_closure_subset hV z.open_source hVz
  set N := interior {x | θ x = 1}
  have hSN : S ⊆ N := subset_interior_iff_mem_nhdsSet.2 h1
  have hN : ∀ x ∈ N, θ x = 1 := fun x hx => interior_subset (s := {x | θ x = 1}) hx
  have hNW : N ⊆ W := fun x hx => by
    by_contra hxW
    have h2 : θ x = 0 := (h0.filter_mono (nhds_le_nhdsSet hxW)).self_of_nhds
    exact zero_ne_one (h2.symm.trans (hN x hx))
  let h' : ∀ a, X → Y a := fun a x =>
    if x ∈ V₁ then (φ a).symm (z x + θ x • (φ a (h a x) - z x)) else h a x
  have hA : ∀ x ∈ N, ∀ᶠ p in l ×ˢ 𝓝 x, h p.1 p.2 = h' p.1 p.2 := fun x hx => by
    by_cases hxV : x ∈ closure V₁
    · filter_upwards [(hh x (hNW hx)).tendsto (hc.isOpen.mem_nhds (hc.mem_of_mem x (hV₁z hxV))),
        tendsto_fst.eventually hc.eventually_chart,
        tendsto_snd.eventually (isOpen_interior.eventually_mem hx)] with p hp ha hx'
      have hθ := hN _ hx'
      by_cases hpV : p.2 ∈ V₁
      · simp only [h', if_pos hpV, hθ, one_smul, add_sub_cancel]
        exact ((φ p.1).left_inv (ha.2.1 ▸ hp)).symm
      · simp only [h', if_neg hpV]
    · filter_upwards [tendsto_snd.eventually (isClosed_closure.isOpen_compl.eventually_mem hxV)]
        with p hp
      simp only [h', if_neg fun h => hp (subset_closure h)]
  refine ⟨h', N ∪ V₁, isOpen_interior.union hV₁, union_subset_union hSN hVV₁, ?_,
    fun x hx => hA x (hSN hx)⟩
  rintro x (hx | hx)
  · exact (hh x (hNW hx)).congr (hA x hx)
  -- the new maps in the coordinate
  have hxz := hV₁z (subset_closure hx)
  have hz : Tendsto z.symm (𝓝 (z x)) (𝓝 x) := by
    simpa [z.left_inv hxz] using (z.continuousAt_symm (z.map_source hxz)).tendsto
  have hχ : ContDiffAt ℝ 1 (fun w => θ (z.symm w)) (z x) := by
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 z.symm (z x) :=
      ((contMDiffOn_real_of_mdifferentiableOn z.open_target ((contMDiffOn_symm_of_mem_maximalAtlas
        hc.mem_atlas).mdifferentiableOn (by simp))).contMDiffAt (z.open_target.mem_nhds
          (z.map_source hxz))).of_le (by exact_mod_cast le_top)
    exact contMDiffAt_iff_contDiffAt.1 (θ.contMDiff.contMDiffAt.comp (z x) h2)
  have hT := TendsToId.damp (T := fun a w => φ a (h a (z.symm w))) (l := l) hχ <| by
    by_cases hxW : x ∈ W
    · exact Or.inr ((hh x hxW).tendsToId hc hxz)
    · exact Or.inl (hz.eventually (h0.filter_mono (nhds_le_nhdsSet hxW)))
  have hT1 : Tendsto (fun p : α × ℂ => (p.1, p.2 + θ (z.symm p.2) •
      (φ p.1 (h p.1 (z.symm p.2)) - p.2))) (l ×ˢ 𝓝 (z x)) (l ×ˢ 𝓝 (z x)) :=
    tendsto_fst.prodMk hT.tendsto
  have hzx : Tendsto (fun p : α × X => (p.1, z p.2)) (l ×ˢ 𝓝 x) (l ×ˢ 𝓝 (z x)) :=
    tendsto_fst.prodMk ((z.continuousAt hxz).tendsto.comp tendsto_snd)
  have hzV : ∀ᶠ x' in 𝓝 x, x' ∈ V₁ ∧ x' ∈ z.source :=
    (hV₁.eventually_mem hx).and (z.open_source.eventually_mem hxz)
  refine ⟨fun M hM => mem_map.2 ?_, O, u, z, φ, hc, hxz, hT.congr ?_⟩
  · filter_upwards [hzx.eventually (hT1.eventually (hc.tendsto_symm x hxz M hM)),
      tendsto_snd.eventually hzV] with p hp hpV
    rw [z.left_inv hpV.2] at hp
    change j p.1 (h' p.1 p.2) ∈ M
    simp only [h', if_pos hpV.1]
    exact hp.2
  · filter_upwards [hT1.eventually (hc.tendsto_symm x hxz univ univ_mem),
      tendsto_snd.eventually (hz.eventually hzV),
      tendsto_snd.eventually (z.open_target.eventually_mem (z.map_source hxz))] with p hp hpV hpz
    simp only [h', if_pos hpV.1, z.right_inv hpz]
    exact ((φ p.1).right_inv hp.1).symm

/-- **Maps that tend to the inclusion.**  Maps that tend to the inclusion near a closed set `S` can
be changed away from `S` so that they tend to it near a compact set covered by common charts. -/
theorem exists_tendsToInclusion [CompactSpace X] [RiemannSurface X] {K : Set X} (hK : IsCompact K)
    (hc : ∀ x ∈ K, ∃ O u z φ, IsCommonChart l i j O u z φ ∧ x ∈ z.source) {h : ∀ a, X → Y a}
    {W S : Set X} (hW : IsOpen W) (hh : ∀ x ∈ W, TendsToInclusion l i j h x) (hS : IsClosed S)
    (hSW : S ⊆ W) :
    ∃ (h' : ∀ a, X → Y a) (W' : Set X), IsOpen W' ∧ S ∪ K ⊆ W' ∧
      (∀ x ∈ W', TendsToInclusion l i j h' x) ∧
        ∀ x ∈ S, ∀ᶠ p in l ×ˢ 𝓝 x, h p.1 p.2 = h' p.1 p.2 := by
  let P : Set X → Prop := fun K => ∀ (h : ∀ a, X → Y a) (W S : Set X), IsOpen W →
    (∀ x ∈ W, TendsToInclusion l i j h x) → IsClosed S → S ⊆ W →
    ∃ (h' : ∀ a, X → Y a) (W' S' : Set X), IsOpen W' ∧ IsClosed S' ∧ S ∪ K ⊆ S' ∧ S' ⊆ W' ∧
      (∀ x ∈ W', TendsToInclusion l i j h' x) ∧
        ∀ x ∈ S, ∀ᶠ p in l ×ˢ 𝓝 x, h p.1 p.2 = h' p.1 p.2
  have key : P K := by
    refine hK.induction_on (fun h W S hW hh hS hSW => ⟨h, W, S, hW, hS, by simp, hSW, hh,
      fun _ _ => .of_forall fun _ => rfl⟩) (fun s t hst ht h W S hW hh hS hSW => ?_)
      (fun s t hs ht h W S hW hh hS hSW => ?_) fun x hx => ?_
    · obtain ⟨h', W', S', h1, h2, h3, h4⟩ := ht h W S hW hh hS hSW
      exact ⟨h', W', S', h1, h2, (union_subset_union_right S hst).trans h3, h4⟩
    · obtain ⟨h₁, W₁, S₁, hW₁, hS₁, hs₁, hSW₁, hh₁, he₁⟩ := hs h W S hW hh hS hSW
      obtain ⟨h₂, W₂, S₂, hW₂, hS₂, hs₂, hSW₂, hh₂, he₂⟩ := ht h₁ W₁ S₁ hW₁ hh₁ hS₁ hSW₁
      refine ⟨h₂, W₂, S₂, hW₂, hS₂, ?_, hSW₂, hh₂, fun x hx => ?_⟩
      · rw [← union_assoc]
        exact (union_subset_union_left t hs₁).trans hs₂
      · filter_upwards [he₁ x hx, he₂ x (hs₁ (Or.inl hx))] with p h1 h2 using h1.trans h2
    · obtain ⟨O, u, z, φ, hz, hxz⟩ := hc x hx
      obtain ⟨V, hV, hVc, hVz⟩ := exists_mem_nhds_isClosed_subset (z.open_source.mem_nhds hxz)
      refine ⟨V, mem_nhdsWithin_of_mem_nhds hV, fun h W S hW hh hS hSW => ?_⟩
      obtain ⟨h', W', hW', hSV, h1, h2⟩ := hz.exists_extension hW hh hS hSW hVc hVz
      exact ⟨h', W', S ∪ V, hW', hS.union hVc, Subset.rfl, hSV, h1, h2⟩
  obtain ⟨h', W', S', h1, -, h2, h3, h4⟩ := key h W S hW hh hS hSW
  exact ⟨h', W', h1, h2.trans h3, h4⟩

end StableMappingClass.Moduli
