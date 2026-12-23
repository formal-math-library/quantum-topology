/-
Sets killed by the circles in which the ascending discs of a height flow meet the middle level.
-/
import Canon.Lemmas.Sutured.DiagramOfField.SlabCoordinates
import Canon.Lemmas.Sutured.Slides.PotentialExtension
import Canon.Lemmas.Sutured.Slides.Systems

/-!
# The lower side of a height flow

The points below the middle level of a height flow retract along their orbits to the level, apart
from those whose orbits never get there; near one of the latter the crossing point is near the
circles in which the ascending discs of the zeros meet the level.  So a local cocycle on the level
that is trivial near these circles extends by the retraction to the whole lower side, and a curve
of the level that is contractible there is killed by the circles.

A curve whose points all descend to one zero is contracted by the flow, and two height flows with
the same middle level and the same bottom have the same lower side.

## Main definitions

* `Sutured.Slides.IsSideFlow ι c a v g Θ`: a flow with its middle level, zeros and circles.

## Main results

* `Sutured.IsHeightFlow.exists_cone`: the contraction.
* `Sutured.IsHeightFlow.height_nonpos_of_le`: comparison of two lower sides.
* `Sutured.Slides.IsSideFlow.isKilledBy`: the circles of a second flow with the same middle level
  are killed by those of the first.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Filter Function Topology FloerAnalysis IsLocalCocycle

noncomputable section

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]
  {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ} {Θ : ℝ → M → M}

namespace IsHeightFlow

variable (h : IsHeightFlow v g Θ)
include h

/-- If the orbits of the points of a compact connected family all descend to one zero, they do
so uniformly. -/
theorem eventually_forall_flow_mem {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [PreconnectedSpace Z] {c : C(Z, M)} {p : M}
    (hp : ∀ z, Tendsto (fun t => Θ t (c z)) atBot (𝓝 p))
    (hfin : {q | v q = 0 ∧ g q = g p}.Finite) {U : Set M} (hU : U ∈ 𝓝 p) :
    ∀ᶠ t in atBot, ∀ z, Θ t (c z) ∈ U := by
  rcases isEmpty_or_nonempty Z with hZ | ⟨⟨z₀⟩⟩
  · exact Eventually.of_forall fun _ z => isEmptyElim z
  have hgc := h.contMDiff_height.continuous
  have hv : v p = 0 := by
    by_contra hne
    have key : ∀ s, g (Θ s p) = g p := fun s => by
      refine tendsto_nhds_unique (((hgc.comp (h.continuous_time s)).tendsto p).comp (hp z₀)) ?_
      simpa [comp_def, h.map_add] using
        ((hgc.tendsto p).comp (hp z₀)).comp (tendsto_atBot_add_const_left atBot s tendsto_id)
    exact (h.strictMono_height hne one_pos).ne ((key 0).trans (key 1).symm)
  obtain ⟨V, hV, hdisj⟩ := hfin.t2_separation
  set F := {q | v q = 0 ∧ g q = g p}
  -- uniformly the orbits come near the zeros of that level
  have hev : ∀ᶠ t in atBot, ∀ z, Θ t (c z) ∈ (interior U ∩ V p) ∪ ⋃ q ∈ F \ {p}, V q := by
    by_contra hnot
    simp only [not_eventually, not_forall] at hnot
    set B := ((interior U ∩ V p) ∪ ⋃ q ∈ F \ {p}, V q)ᶜ
    have hBc : IsCompact B := (((isOpen_interior.inter (hV p).2)).union
      (isOpen_biUnion fun q _ => (hV q).2)).isClosed_compl.isCompact
    have : Nonempty Z := ⟨z₀⟩
    choose! Z' hZ' using fun t (ht : ∃ z, Θ t (c z) ∈ B) => ht
    obtain ⟨⟨q, z⟩, ⟨hqB, -⟩, hcl⟩ := (hBc.prod isCompact_univ).exists_mapClusterPt_of_frequently
      (l := atBot) (f := fun t : ℝ => (Θ t (c (Z' t)), Z' t))
      (hnot.mono fun t ht => ⟨hZ' t ht, mem_univ _⟩)
    have hlim : ∀ s, g (Θ s q) = g p := by
      intro s
      have hseq : MapClusterPt (g (Θ s q), z) atBot
          fun t => (g (Θ (s + t) (c (Z' t))), Z' t) := by
        have h2 := hcl.continuousAt_comp (f := fun x : M × Z => (g (Θ s x.1), x.2))
          (((hgc.comp (h.continuous_time s)).comp continuous_fst).prodMk
            continuous_snd).continuousAt
        simpa only [comp_def, h.map_add] using h2
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) ?_
      · obtain ⟨t₀, ht₀⟩ := eventually_atBot.1 (((hgc.tendsto p).comp (hp z)).eventually
          (eventually_lt_nhds (show g p < g p + ε / 2 by linarith)))
        have hz : ∀ᶠ x : ℝ × Z in 𝓝 (g (Θ s q), z),
            g (Θ s q) - ε / 2 < x.1 ∧ g (Θ t₀ (c x.2)) < g p + ε / 2 :=
          ((continuous_fst.tendsto _).eventually (eventually_gt_nhds (by linarith))).and
            (((hgc.comp ((h.continuous_time t₀).comp
              (c.continuous.comp continuous_snd))).tendsto _).eventually
              (eventually_lt_nhds (ht₀ t₀ le_rfl)))
        obtain ⟨t, ⟨h1, h2⟩, h3⟩ :=
          ((hseq.frequently hz).and_eventually (eventually_le_atBot (t₀ - s))).exists
        linarith [h.monotone_height (c (Z' t)) (show s + t ≤ t₀ by linarith)]
      · refine not_lt.1 fun hlt => ?_
        obtain ⟨t, ht⟩ := (hseq.frequently ((continuous_fst.tendsto _).eventually
          (eventually_lt_nhds hlt))).exists
        exact ((h.monotone_height (c (Z' t))).le_of_tendsto
          ((hgc.tendsto p).comp (hp _)) (s + t)).not_gt ht
    have hvq : v q = 0 := by_contra fun hne =>
      (h.strictMono_height hne one_pos).ne ((hlim 0).trans (hlim 1).symm)
    have hqF : q ∈ F := ⟨hvq, by simpa [h.map_zero] using hlim 0⟩
    refine hqB ?_
    rcases eq_or_ne q p with rfl | hqp
    · exact Or.inl ⟨mem_interior_iff_mem_nhds.2 hU, (hV q).1⟩
    · exact Or.inr (mem_biUnion ⟨hqF, hqp⟩ (hV q).1)
  -- by connectedness they all come near the one zero
  filter_upwards [hev, (hp z₀).eventually (inter_mem
    (interior_mem_nhds.2 hU) ((hV p).2.mem_nhds (hV p).1))] with t ht ht₀
  have hsub := ((isPreconnected_range ((h.continuous_time t).comp c.continuous))
    ).subset_left_of_subset_union (isOpen_interior.inter (hV p).2)
      (isOpen_biUnion fun q _ => (hV q).2)
      (disjoint_iUnion₂_right.2 fun q hq =>
        (hdisj ⟨hv, rfl⟩ hq.1 (Ne.symm hq.2)).mono_left inter_subset_right)
      (range_subset_iff.2 ht) ⟨_, mem_range_self z₀, ht₀⟩
  exact fun z => interior_subset (hsub (mem_range_self z)).1

/-- A compact connected family of points that descend to one zero contracts to it along the
orbits. -/
theorem exists_cone {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [PreconnectedSpace Z] {c : C(Z, M)} {p : M}
    (hp : ∀ z, Tendsto (fun t => Θ t (c z)) atBot (𝓝 p))
    (hfin : {q | v q = 0 ∧ g q = g p}.Finite) :
    ∃ K : C(I × Z, M), (∀ z, K (0, z) = p) ∧ (∀ z, K (1, z) = c z) ∧
      ∀ q, K q = p ∨ ∃ t ≤ 0, K q = Θ t (c q.2) := by
  classical
  refine ⟨⟨fun q => if q.1 = 0 then p else Θ (Real.log q.1) (c q.2),
    continuous_iff_continuousAt.2 fun q => ?_⟩, fun z => ?_, fun z => ?_, fun q => ?_⟩
  · by_cases hq : q.1 = 0
    · refine fun U hU => ?_
      simp only [hq, if_true] at hU
      obtain ⟨T, hT⟩ := eventually_atBot.1 (h.eventually_forall_flow_mem hp hfin hU)
      have hsmall : ∀ᶠ x : I × Z in 𝓝 q, (x.1 : ℝ) < Real.exp T :=
        ((continuous_subtype_val.comp continuous_fst).tendsto q).eventually
          (eventually_lt_nhds (by simp [comp_apply, hq, Real.exp_pos]))
      refine hsmall.mono fun x hx => ?_
      show (if x.1 = 0 then p else _) ∈ U
      split_ifs with hx0
      · exact mem_of_mem_nhds hU
      · exact hT _ ((Real.log_le_iff_le_exp
          (lt_of_le_of_ne x.1.2.1 fun e => hx0 (Subtype.ext e.symm))).2 hx.le) _
    · have hne : (q.1 : ℝ) ≠ 0 := fun e => hq (Subtype.ext e)
      have hc : ContinuousAt (fun x : I × Z => Θ (Real.log x.1) (c x.2)) q :=
        h.continuous_flow.continuousAt.comp (f := fun x : I × Z => (Real.log x.1, c x.2))
          (((continuous_subtype_val.comp continuous_fst).continuousAt.log hne).prodMk
            (c.continuous.comp continuous_snd).continuousAt)
      refine hc.congr ?_
      filter_upwards [(continuous_fst.tendsto q).eventually (isOpen_ne.mem_nhds hq)] with x hx
      rw [if_neg hx]
  · simp
  · simp [h.map_zero]
  · by_cases hq : q.1 = 0
    · exact Or.inl (if_pos hq)
    · exact Or.inr ⟨Real.log q.1, Real.log_nonpos q.1.2.1 q.1.2.2, if_neg hq⟩

/-- A continuous function with the same zeros in the interior that is negative at the bottom of
the flow is not positive below the middle level, if no zero of the field there is a local minimum
of the height. -/
theorem height_nonpos_of_le {f : M → ℝ} (hf : Continuous f)
    (hzero : ∀ q ∈ (𝓡∂ 3).interior M, f q = 0 ↔ g q = 0) (hbot : ∀ q, g q ≤ -1 → f q < 0)
    (hmin : ∀ q, v q = 0 → -1 < g q → g q < 0 →
      q ∈ (𝓡∂ 3).interior M ∧ ∃ᶠ y in 𝓝 q, g y < g q)
    {q : M} (hq : q ∈ (𝓡∂ 3).interior M) (hg : g q ≤ 0) : f q ≤ 0 := by
  refine not_lt.1 fun hpos => ?_
  have hgc := h.contMDiff_height.continuous
  have hint : IsOpen ((𝓡∂ 3).interior M) := Brouwer.isOpen_manifoldInterior (𝓡∂ 3)
  set W := (𝓡∂ 3).interior M ∩ {y | g y < 0} ∩ {y | 0 < f y}
  have hW : IsOpen W :=
    (hint.inter (isOpen_lt hgc continuous_const)).inter (isOpen_lt continuous_const hf)
  have hqW : q ∈ W :=
    ⟨⟨hq, hg.lt_of_ne fun e => hpos.ne' ((hzero q hq).2 e)⟩, hpos⟩
  obtain ⟨x, hx, hmx⟩ :=
    isClosed_closure.isCompact.exists_isMinOn ⟨q, subset_closure hqW⟩ hgc.continuousOn
  have hx0 : g x < 0 := (hmx (subset_closure hqW)).trans_lt hqW.1.2
  have hfx : 0 ≤ f x := closure_minimal
    (show W ⊆ {y | 0 ≤ f y} from fun y hy => le_of_lt (show 0 < f y from hy.2))
    (isClosed_le continuous_const hf) hx
  have hx1 : -1 < g x := not_le.1 fun h1 => (hbot x h1).not_ge hfx
  by_cases hvx : v x = 0
  · obtain ⟨hxi, hfreq⟩ := hmin x hvx hx1 hx0
    have hfx' : 0 < f x := hfx.lt_of_ne' fun e => hx0.ne ((hzero x hxi).1 e)
    obtain ⟨y, hy, hyW⟩ := (hfreq.and_eventually (hW.mem_nhds ⟨⟨hxi, hx0⟩, hfx'⟩)).exists
    exact (hmx (subset_closure hyW)).not_gt hy
  · have hlt : g (Θ (-1) x) < g x := by
      simpa [h.map_zero] using h.strictMono_height hvx (show (-1 : ℝ) < 0 by norm_num)
    obtain ⟨y, hy, hyW⟩ := mem_closure_iff_nhds.1 hx _
      (((hgc.comp (h.continuous_time (-1))).tendsto x).eventually (eventually_lt_nhds hlt))
    have hneg : ∀ t ≤ (0 : ℝ), g (Θ t y) < 0 := fun t ht =>
      (by simpa [h.map_zero] using h.monotone_height y ht : g (Θ t y) ≤ g y).trans_lt hyW.1.2
    have hfy : 0 < f (Θ (-1) y) := by
      by_contra hle
      obtain ⟨t, ht, hft⟩ := intermediate_value_Icc (show (-1 : ℝ) ≤ 0 by norm_num)
        (hf.comp (h.continuous_orbit y)).continuousOn
        ⟨not_lt.1 hle, by simpa [h.map_zero] using hyW.2.le⟩
      exact (hneg t ht.2).ne ((hzero _ ((h.mem_interior_iff t y).2 hyW.1.1)).1 hft)
    exact (hmx (subset_closure
      ⟨⟨(h.mem_interior_iff _ y).2 hyW.1.1, hneg _ (by norm_num)⟩, hfy⟩)).not_gt
        (show g (Θ (-1) y) < g x from hy)

end IsHeightFlow

namespace Slides

/-- A height flow whose middle level is the image of `ι`, with its zeros `a` below the level,
none of them a local minimum of the height, and the circles `c` of those points of the level
whose orbits descend to them. -/
structure IsSideFlow {S : Type*} [TopologicalSpace S] {d : ℕ} (ι : S → M)
    (c : Fin d → Circle → S) (a : Fin d → M) (v : ∀ q : M, TangentSpace (𝓡∂ 3) q) (g : M → ℝ)
    (Θ : ℝ → M → M) : Prop where
  /-- The flow. -/
  flow : IsHeightFlow v g Θ
  /-- The level is embedded. -/
  isEmbedding : IsEmbedding ι
  /-- The image is the middle level in the interior. -/
  range_eq : range ι = {q | q ∈ (𝓡∂ 3).interior M ∧ g q = 0}
  /-- There are no other zeros below the level. -/
  mem_range : ∀ q, v q = 0 → -1 < g q → g q ≤ 0 → q ∈ range a
  /-- The zeros are in the interior. -/
  mem_interior : ∀ i, a i ∈ (𝓡∂ 3).interior M
  /-- The zeros lie below the level. -/
  height_neg : ∀ i, g (a i) < 0
  /-- No zero is a local minimum. -/
  frequently_lt : ∀ i, ∃ᶠ q in 𝓝 (a i), g q < g (a i)
  /-- The circles are embedded. -/
  isEmbedding_circle : ∀ i, IsEmbedding (c i)
  /-- The circles are disjoint. -/
  disjoint : Pairwise fun i j => Disjoint (range (c i)) (range (c j))
  /-- The circles consist of the points that descend to the zeros. -/
  image_range : ∀ i, ι '' range (c i) =
    {q | q ∈ (𝓡∂ 3).interior M ∧ g q = 0 ∧ Tendsto (fun t => Θ t q) atBot (𝓝 (a i))}

namespace IsSideFlow

variable {S : Type*} [TopologicalSpace S] {d : ℕ} {ι : S → M} {c : Fin d → Circle → S}
  {a : Fin d → M}

/-- Near a point of the lower side that never reaches the level the crossing points are near the
circles. -/
theorem eventually_levelPoint_mem (H : IsSideFlow ι c a v g Θ) {y₀ : M}
    (hy₀ : y₀ ∈ (𝓡∂ 3).interior M) (hno : ¬∃ t, g (Θ t y₀) = 0) {O : Set M} (hO : IsOpen O)
    (hcO : ∀ i, ι '' range (c i) ⊆ O) :
    ∀ᶠ y in 𝓝[{q | q ∈ (𝓡∂ 3).interior M ∧ g q ≤ 0}] y₀,
      (∃ t, g (Θ t y) = 0) → levelPoint g Θ 0 y ∈ O := by
  have h := H.flow
  have hgc := h.contMDiff_height.continuous
  by_contra hnot
  obtain ⟨U, hU⟩ := @Ultrafilter.exists_le _
    (𝓝[{q | q ∈ (𝓡∂ 3).interior M ∧ g q ≤ 0}] y₀ ⊓
      𝓟 {y | ¬((∃ t, g (Θ t y) = 0) → levelPoint g Θ 0 y ∈ O)})
    (frequently_mem_iff_neBot.1 (not_eventually.1 hnot))
  have hUy : Tendsto id (↑U) (𝓝 y₀) := hU.trans (inf_le_left.trans nhdsWithin_le_nhds)
  have hUY : ∀ᶠ y in (↑U : Filter M), g y ≤ 0 :=
    (hU.trans inf_le_left) (eventually_mem_nhdsWithin.mono fun _ hy => hy.2)
  have hUb : ∀ᶠ y in (↑U : Filter M), (∃ t, g (Θ t y) = 0) ∧ levelPoint g Θ 0 y ∈ Oᶜ :=
    (hU.trans inf_le_right) ((eventually_principal.2 fun y hy => Classical.not_imp.1 hy))
  obtain ⟨q, hqO, hq⟩ := hO.isClosed_compl.isCompact.ultrafilter_le_nhds
    (U.map (levelPoint g Θ 0)) (le_principal_iff.2 (hUb.mono fun _ hy => hy.2))
  replace hq : Tendsto (levelPoint g Θ 0) (↑U) (𝓝 q) := hq
  have hq0 : g q = 0 := tendsto_nhds_unique ((hgc.tendsto q).comp hq)
    (tendsto_const_nhds.congr' (hUb.mono fun y hy => (IsHeightFlow.apply_levelTime hy.1).symm))
  have hvq : v q ≠ 0 := fun h0 => by
    obtain ⟨i, rfl⟩ := H.mem_range q h0 (by rw [hq0]; norm_num) hq0.le
    exact (H.height_neg i).ne hq0
  have hy₀1 : -1 < g y₀ := (abs_lt.1 (h.abs_lt_one y₀ hy₀)).1
  set b := min (-1 / 2) ((-1 + g y₀) / 2)
  have hb : b ≤ g q := by rw [hq0]; exact (min_le_left _ _).trans (by norm_num)
  have hb1 : -1 < b := lt_min (by norm_num) (by linarith)
  have hb2 : b < g y₀ := (min_le_right _ _).trans_lt (by linarith)
  rcases h.exists_time_or_tendsto_atBot hvq hb ((finite_range a).subset fun p hp =>
      H.mem_range p hp.1 (hb1.trans_le hp.2.1) (hp.2.2.trans_eq hq0)) with
    ⟨s, hs⟩ | ⟨p, hp0, hp, hlim⟩
  · -- the crossing times are bounded, so the point itself reaches the level
    have hsb : ∀ᶠ y in (↑U : Filter M), levelTime g Θ 0 y ∈ Icc 0 (-s) := by
      have hlt : ∀ᶠ y in (↑U : Filter M), g (Θ s (levelPoint g Θ 0 y)) < g y := by
        have h1 := ((hgc.comp (h.continuous_time s)).tendsto q).comp hq
        exact h1.eventually_lt ((hgc.tendsto y₀).comp hUy) (hs.trans_lt hb2)
      filter_upwards [hlt, hUb, hUY] with y hy hyb hyY
      have hz : g (Θ (levelTime g Θ 0 y) y) = 0 := IsHeightFlow.apply_levelTime hyb.1
      have hlt' : g (Θ (s + levelTime g Θ 0 y) y) < g (Θ 0 y) := by
        rwa [h.map_add, h.map_zero]
      by_cases hvy : v y = 0
      · simp [h.flow_of_eq_zero hvy] at hlt'
      refine ⟨(h.strictMono_height hvy).le_iff_le.1 ?_, ?_⟩
      · simp only [h.map_zero, hz]; exact hyY
      · linarith [(h.strictMono_height hvy).lt_iff_lt.1 hlt']
    obtain ⟨τ, -, hτ⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map (levelTime g Θ 0))
      (le_principal_iff.2 hsb)
    have hlim : Tendsto (fun y => Θ (levelTime g Θ 0 y) y) (↑U) (𝓝 (Θ τ y₀)) :=
      (h.continuous_flow.tendsto (τ, y₀)).comp (Tendsto.prodMk_nhds hτ hUy)
    exact hno ⟨τ, (congrArg g (tendsto_nhds_unique hlim hq)).trans hq0⟩
  · obtain ⟨i, rfl⟩ := H.mem_range p hp0 (hb1.trans_le hp.1) (hp.2.trans_eq hq0)
    by_cases hqi : q ∈ (𝓡∂ 3).interior M
    · exact hqO (hcO i ((H.image_range i).symm.subset ⟨hqi, hq0, hlim⟩))
    · obtain ⟨t, ht⟩ := (hlim.eventually
        ((Brouwer.isOpen_manifoldInterior (𝓡∂ 3)).mem_nhds (H.mem_interior i))).exists
      exact hqi ((h.mem_interior_iff t q).1 ht)

/-- A curve of the level that contracts in the lower side is killed when the circles are. -/
theorem killed_range_of_homotopy (H : IsSideFlow ι c a v g Θ) {G : Type*} [Group G]
    {φ : S → S → G} (hφ : IsLocalCocycle φ) (hc : ∀ i, Killed φ (range (c i)))
    {Z : Type*} [TopologicalSpace Z] {K : C(I × Z, M)} {p : M}
    (hK : ∀ q, K q ∈ (𝓡∂ 3).interior M ∧ g (K q) ≤ 0) (h0 : ∀ z, K (0, z) = p)
    {δ : Z → S} (hδ : IsEmbedding δ) (h1 : ∀ z, K (1, z) = ι (δ z)) :
    Killed φ (range δ) := by
  classical
  rcases isEmpty_or_nonempty Z with hZ | ⟨⟨z₀⟩⟩
  · exact ⟨1, fun x ⟨z, _⟩ => isEmptyElim z⟩
  have : Nonempty S := ⟨δ z₀⟩
  have h := H.flow
  have := H.isEmbedding.isInducing.regularSpace
  have := H.isEmbedding.t2Space
  obtain ⟨φ', hφ', hback, N, hN, hcN, hN1⟩ :=
    (Killed.iUnion (fun i => (isCompact_range (H.isEmbedding_circle i).continuous).isClosed)
      H.disjoint hc).exists_gauge hφ
      (isCompact_iUnion fun i => isCompact_range (H.isEmbedding_circle i).continuous)
  refine hback _ ?_
  obtain ⟨O, hO, hON⟩ := H.isEmbedding.isInducing.isOpen_iff.1 hN
  have hcO : ∀ i, ι '' range (c i) ⊆ O := fun i => by
    rw [image_subset_iff, hON]; exact (subset_iUnion _ i).trans hcN
  set Y := {q : M | q ∈ (𝓡∂ 3).interior M ∧ g q ≤ 0}
  -- the retraction of the lower side
  let R : Y → Prop := fun y => ∃ t, g (Θ t y) = 0
  let ρ : Y → S := fun y => invFun ι (levelPoint g Θ 0 y)
  have hρ : ∀ y, R y → ι (ρ y) = levelPoint g Θ 0 y := fun y hy => invFun_eq <|
    show levelPoint g Θ 0 y ∈ range ι from
      H.range_eq.symm.subset ⟨h.levelPoint_mem_interior y.2.1, IsHeightFlow.height_levelPoint hy⟩
  have hne : ∀ y, R y → v (y : M) ≠ 0 := fun y ⟨t, ht⟩ h0 => by
    rw [h.flow_of_eq_zero h0] at ht
    obtain ⟨i, hi⟩ := H.mem_range _ h0 (by rw [ht]; norm_num) ht.le
    exact (H.height_neg i).ne (hi ▸ ht)
  have hopen : ∀ y, R y → ∀ᶠ y' in 𝓝 y, R y' := fun y hy =>
    ((continuous_subtype_val.tendsto y).eventually
      (h.eventually_levelTime_mem (hne y hy) hy one_pos)).mono fun _ hy' => hy'.1
  have hρc : ∀ y, R y → Tendsto ρ (𝓝 y) (𝓝 (ρ y)) := fun y hy => by
    rw [H.isEmbedding.tendsto_nhds_iff, hρ y hy]
    refine ((h.continuousAt_flow_levelTime (hne y hy) hy).tendsto.comp
      (continuous_subtype_val.tendsto y)).congr' ?_
    exact (hopen y hy).mono fun y' hy' => (hρ y' hy').symm
  let ψ : Y → Y → G := fun y y' => if R y ∧ R y' then φ' (ρ y) (ρ y') else 1
  have hψ : IsLocalCocycle ψ := by
    refine ⟨fun y => ?_, fun y => ?_⟩
    · by_cases hy : R y <;> simp [ψ, hy, hφ'.self]
    by_cases hy : R y
    · filter_upwards [hopen y hy, (hρc y hy).eventually (hφ'.trans (ρ y))] with y' hy' htr
      filter_upwards [hopen y' hy', (hρc y' hy').eventually htr] with y'' hy'' htr'
      simpa [ψ, hy, hy', hy''] using htr'
    · have hnear : ∀ᶠ y' in 𝓝 y, R y' → levelPoint g Θ 0 y' ∈ O := by
        have h2 := H.eventually_levelPoint_mem y.2.1 hy hO hcO
        rw [show 𝓝[Y] (y : M) = 𝓝[Y] y.1 from rfl, nhdsWithin_eq_map_subtype_coe y.2,
          eventually_map] at h2
        exact h2
      filter_upwards [hnear] with y' hy'O
      by_cases hy' : R y'
      · have hρN : ρ y' ∈ N := by
          rw [← hON]
          show ι (ρ y') ∈ O
          rw [hρ y' hy']
          exact hy'O hy'
        filter_upwards [hopen y' hy', (hρc y' hy').eventually (hN1 _ hρN)] with y'' hy'' h2
        simp [ψ, hy, hy', hy'', h2]
      · exact Eventually.of_forall fun _ => by simp [ψ, hy, hy']
  let F : I × Z → Y := fun q => ⟨K q, hK q⟩
  obtain ⟨μ, hμ⟩ := exists_follows_of_homotopy hψ (K := F) (K.continuous.subtype_mk _)
    (ν := fun _ => (1 : G)) fun z => Eventually.of_forall fun z' => by
      show (1 : G) = ψ (F (0, z)) (F (0, z')) * 1
      rw [show F (0, z) = F (0, z') from Subtype.ext ((h0 z).trans (h0 z').symm), hψ.self, mul_one]
  refine killed_range hδ (ν := μ) fun z => (hμ z).mono fun z' hz' => ?_
  have hlev : ∀ x, R (F (1, x)) ∧ ρ (F (1, x)) = δ x := fun x => by
    have hx : g (ι (δ x)) = 0 := (H.range_eq.subset (mem_range_self (δ x))).2
    have hR : R (F (1, x)) :=
      ⟨0, (congrArg g ((h.map_zero _).trans (h1 x))).trans hx⟩
    refine ⟨hR, H.isEmbedding.injective ((hρ _ hR).trans ?_)⟩
    rw [h.levelPoint_self (hne _ hR) ((congrArg g (h1 x)).trans hx)]
    exact h1 x
  simpa only [ψ, (hlev z).1, (hlev z').1, (hlev z).2, (hlev z').2, and_self, if_true] using hz'

variable {S' : Type*} [TopologicalSpace S'] {d' : ℕ} {ι' : S' → M} {c' : Fin d' → Circle → S'}
  {a' : Fin d' → M} {v' : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g' : M → ℝ} {Θ' : ℝ → M → M}

/-- For two flows with the same middle level, the bottom of the second being below the level for
the first, the circles of the second are killed by those of the first. -/
theorem isKilledBy (H : IsSideFlow ι c a v g Θ) (H' : IsSideFlow ι' c' a' v' g' Θ')
    (hr : range ι' = range ι) (hbot : ∀ q, g' q ≤ -1 → g q < 0) (j : Fin d') :
    IsKilledBy (fun i => range (c i)) (ι ⁻¹' range (ι' ∘ c' j)) := by
  intro G _ φ hφ hc
  have h' := H'.flow
  let C : C(Circle, M) :=
    ⟨ι' ∘ c' j, H'.isEmbedding.continuous.comp (H'.isEmbedding_circle j).continuous⟩
  have hC : ∀ z, C z ∈ (𝓡∂ 3).interior M ∧ g' (C z) = 0 ∧
      Tendsto (fun t => Θ' t (C z)) atBot (𝓝 (a' j)) := fun z =>
    (H'.image_range j).subset (mem_image_of_mem ι' (mem_range_self z))
  have hj1 : -1 < g' (a' j) := (abs_lt.1 (h'.abs_lt_one _ (H'.mem_interior j))).1
  have hfin : {q | v' q = 0 ∧ g' q = g' (a' j)}.Finite := (finite_range a').subset fun q hq =>
    H'.mem_range q hq.1 (hq.2 ▸ hj1) (hq.2.trans_le (H'.height_neg j).le)
  obtain ⟨K, hK0, hK1, hK⟩ := h'.exists_cone (c := C) (fun z => (hC z).2.2) hfin
  have hside : ∀ {q}, q ∈ (𝓡∂ 3).interior M → g' q ≤ 0 → g q ≤ 0 := fun hq hle => by
    refine h'.height_nonpos_of_le H.flow.contMDiff_height.continuous (fun x hx => ?_) hbot
      (fun x h0 hx1 hx2 => ?_) hq hle
    · have := Set.ext_iff.1 (H'.range_eq.symm.trans (hr.trans H.range_eq)) x
      exact ⟨fun e => (this.2 ⟨hx, e⟩).2, fun e => (this.1 ⟨hx, e⟩).2⟩
    · obtain ⟨i, rfl⟩ := H'.mem_range x h0 hx1 hx2.le
      exact ⟨H'.mem_interior i, H'.frequently_lt i⟩
  have hKY : ∀ q, K q ∈ (𝓡∂ 3).interior M ∧ g (K q) ≤ 0 := fun q => by
    rcases hK q with e | ⟨t, ht, e⟩ <;> rw [e]
    · exact ⟨H'.mem_interior j, hside (H'.mem_interior j) (H'.height_neg j).le⟩
    · have hi := (h'.mem_interior_iff t (C q.2)).2 (hC q.2).1
      refine ⟨hi, hside hi ?_⟩
      simpa [h'.map_zero, (hC q.2).2.1] using h'.monotone_height (C q.2) ht
  choose δ hδ using fun z => show C z ∈ range ι from hr.subset (mem_range_self _)
  have hδc : ι ∘ δ = C := funext hδ
  have hδe : IsEmbedding δ :=
    H.isEmbedding.of_comp_iff.1
      (hδc.symm ▸ H'.isEmbedding.comp (H'.isEmbedding_circle j) : IsEmbedding (ι ∘ δ))
  rw [show ι' ∘ c' j = ι ∘ δ from hδc.symm, range_comp,
    preimage_image_eq _ H.isEmbedding.injective]
  exact H.killed_range_of_homotopy hφ hc hKY hK0 hδe fun z => (hK1 z).trans (hδ z).symm

end IsSideFlow

end Slides

end Sutured

end
