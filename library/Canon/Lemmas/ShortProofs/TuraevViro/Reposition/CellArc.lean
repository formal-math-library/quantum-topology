/-
Arcs in a space with one open cell, lifted to the disc and moved there.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.DiscIsotopy
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.FanIsotopy

/-!
# Arcs in a cell

Let a space be a closed disc with points of the rim identified, locally injectively.  An arc which
meets the image of the rim at its ends only lifts to a crosscut of the disc.  If an open connected
set off the arc and off the image of the rim has its closure in itself, the arc and a set `P`,
then one of the two arcs of the rim between the ends of the crosscut maps into `P`.  Two arcs with
crosscuts with the same ends, also in two characteristic maps which agree on the rim, are carried
onto each other by an isotopy fixed on the image of the rim.

## Main definitions

* `ShortProofs.TuraevViroExtended.IsCell`: the characteristic map.
* `ShortProofs.TuraevViroExtended.IsCrosscut`: a parametrised crosscut of the disc.

## Main results

* `IsCell.exists_lift`: the crosscut of an arc.
* `IsCell.exists_side`: the arc of the rim beside a region.
* `IsCell.exists_isotopy_crosscut`, `IsCell.exists_isotopy_crosscuts`: the isotopies.
-/

open Set Function Metric Topology Filter Jordan
open scoped unitInterval

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {X : Type*} [TopologicalSpace X] [T2Space X] {χ χ' : ℂ → X} {c c' : ℝ → ℂ}

/-- `χ` presents the space as the closed disc with points of the rim identified. -/
structure IsCell (χ : ℂ → X) : Prop where
  /-- The map is continuous on the disc. -/
  continuousOn : ContinuousOn χ (closedBall 0 1)
  /-- It is onto. -/
  image_eq : χ '' closedBall 0 1 = univ
  /-- It is injective inside. -/
  injOn : InjOn χ (ball 0 1)
  /-- Inner points are not identified with points of the rim. -/
  disjoint : Disjoint (χ '' ball 0 1) (χ '' sphere 0 1)
  /-- Nearby points of the rim are not identified. -/
  locInjOn : ∀ b ∈ sphere (0 : ℂ) 1, ∃ U ∈ 𝓝 b, InjOn χ (U ∩ sphere 0 1)

/-- `c` runs across the disc between two points of the rim. -/
structure IsCrosscut (c : ℝ → ℂ) : Prop where
  /-- It is continuous. -/
  continuousOn : ContinuousOn c (Icc 0 1)
  /-- It is simple. -/
  injOn : InjOn c (Icc 0 1)
  /-- It starts on the rim. -/
  left : c 0 ∈ sphere (0 : ℂ) 1
  /-- It ends on the rim. -/
  right : c 1 ∈ sphere (0 : ℂ) 1
  /-- Its inner points are inside. -/
  inner : ∀ t ∈ Ioo (0 : ℝ) 1, c t ∈ ball (0 : ℂ) 1

omit [T2Space X] in
private theorem ball_or_sphere {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    z ∈ ball (0 : ℂ) 1 ∨ z ∈ sphere (0 : ℂ) 1 :=
  (show closedBall (0 : ℂ) 1 = ball 0 1 ∪ sphere 0 1 from ball_union_sphere.symm).subset hz

namespace IsCell

variable (h : IsCell χ)
include h

omit [T2Space X] in
/-- Two points of the disc have one image only if they are one point or both on the rim. -/
theorem eq_or_sphere {z z' : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) (hz' : z' ∈ closedBall (0 : ℂ) 1)
    (e : χ z = χ z') : z = z' ∨ z ∈ sphere (0 : ℂ) 1 ∧ z' ∈ sphere (0 : ℂ) 1 := by
  rcases ball_or_sphere hz with hb | hs <;> rcases ball_or_sphere hz' with hb' | hs'
  · exact Or.inl (h.injOn hb hb' e)
  · exact absurd ⟨z', hs', e.symm⟩ (disjoint_left.1 h.disjoint (mem_image_of_mem χ hb))
  · exact absurd ⟨z, hs, e⟩ (disjoint_left.1 h.disjoint (mem_image_of_mem χ hb'))
  · exact Or.inr ⟨hs, hs'⟩

omit [T2Space X] in
/-- A point off the image of the rim comes from inside. -/
theorem exists_ball {x : X} (hx : x ∉ χ '' sphere 0 1) : ∃ z ∈ ball (0 : ℂ) 1, χ z = x := by
  obtain ⟨z, hz, hzx⟩ := h.image_eq.symm.subset (mem_univ x)
  exact ⟨z, (ball_or_sphere hz).resolve_right fun hs => hx ⟨z, hs, hzx⟩, hzx⟩

omit [T2Space X] in
/-- A section of the characteristic map. -/
theorem exists_section : ∃ sec : X → ℂ, ∀ x, sec x ∈ closedBall (0 : ℂ) 1 ∧ χ (sec x) = x :=
  ⟨fun x => (h.image_eq.symm.subset (mem_univ x)).choose,
    fun x => (h.image_eq.symm.subset (mem_univ x)).choose_spec⟩

/-- If a family approaches a point and each of its points in the disc has its image in the family,
then it lies near the preimages of that point. -/
theorem eventually_mem {ι : Type*} {l : Filter ι} {y : ι → ℂ} {x : X} {V : Set ℂ}
    (hy : ∀ᶠ i in l, y i ∈ closedBall (0 : ℂ) 1) (hl : Tendsto (fun i => χ (y i)) l (𝓝 x))
    (hV : IsOpen V) (hxV : ∀ z ∈ closedBall (0 : ℂ) 1, χ z = x → z ∈ V) :
    ∀ᶠ i in l, y i ∈ V := by
  have hcl : IsClosed (χ '' (closedBall (0 : ℂ) 1 \ V)) :=
    (((isCompact_closedBall 0 1).diff hV).image_of_continuousOn
      (h.continuousOn.mono sdiff_subset)).isClosed
  filter_upwards [hy, hl.eventually (hcl.isOpen_compl.mem_nhds
    fun ⟨z, hz, e⟩ => hz.2 (hxV z hz.1 e))] with i hi hni
  exact by_contra fun hiV => hni ⟨_, ⟨hi, hiV⟩, rfl⟩

/-- The fibres on the rim are finite. -/
theorem finite_fibre (x : X) : {z | z ∈ sphere (0 : ℂ) 1 ∧ χ z = x}.Finite := by
  have hc : IsCompact {z | z ∈ sphere (0 : ℂ) 1 ∧ χ z = x} :=
    (isCompact_sphere 0 1).of_isClosed_subset
      ((h.continuousOn.mono sphere_subset_closedBall).preimage_isClosed_of_isClosed
        isClosed_sphere isClosed_singleton) fun _ hz => hz.1
  refine hc.finite (isDiscrete_iff_forall_mem_exists_isOpen.2 fun w hw => ?_)
  obtain ⟨U, hU, hUi⟩ := h.locInjOn w hw.1
  obtain ⟨O, hOU, hO, hwO⟩ := _root_.mem_nhds_iff.1 hU
  exact ⟨O, hO, eq_singleton_iff_unique_mem.2 ⟨⟨hwO, hw⟩, fun v hv =>
    hUi ⟨hOU hv.1, hv.2.1⟩ ⟨hOU hwO, hw.1⟩ (hv.2.2.trans hw.2.symm)⟩⟩

/-- The lift of an arc off the image of the rim has a limit at an end on that image. -/
private theorem exists_limit {γ : ℝ → X} (hγ : ContinuousOn γ (Icc 0 1)) {y : ℝ → ℂ}
    (hy : ContinuousOn y (Ioo 0 1)) (hyb : ∀ t ∈ Ioo (0 : ℝ) 1, y t ∈ ball (0 : ℂ) 1)
    (hyγ : ∀ t ∈ Ioo (0 : ℝ) 1, χ (y t) = γ t) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (haΓ : γ a ∈ χ '' sphere 0 1) :
    ∃ b ∈ sphere (0 : ℂ) 1, χ b = γ a ∧ Tendsto y (𝓝[Ioo 0 1] a) (𝓝 b) := by
  have hfib : ∀ z ∈ closedBall (0 : ℂ) 1, χ z = γ a →
      z ∈ {z | z ∈ sphere (0 : ℂ) 1 ∧ χ z = γ a} := fun z hz e => by
    obtain ⟨b, hb, hbe⟩ := haΓ
    rcases h.eq_or_sphere hz (sphere_subset_closedBall hb) (e.trans hbe.symm) with rfl | ⟨hs, -⟩
    exacts [⟨hb, e⟩, ⟨hs, e⟩]
  set Fb := {z | z ∈ sphere (0 : ℂ) 1 ∧ χ z = γ a}
  obtain ⟨V, hV, hVd⟩ := (h.finite_fibre (γ a)).t2_separation
  have hlim : Tendsto (fun t => χ (y t)) (𝓝[Ioo 0 1] a) (𝓝 (γ a)) :=
    ((hγ a ha).mono Ioo_subset_Icc_self).congr' (eventually_nhdsWithin_of_forall
      fun t ht => (hyγ t ht).symm)
  have hin : ∀ᶠ t in 𝓝[Ioo 0 1] a, y t ∈ closedBall (0 : ℂ) 1 :=
    eventually_nhdsWithin_of_forall fun t ht => ball_subset_closedBall (hyb t ht)
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhdsWithin_iff.1 (h.eventually_mem hin hlim
    (isOpen_biUnion (s := Fb) fun w _ => (hV w).2)
    fun z hz e => mem_biUnion (hfib z hz e) (hV z).1)
  have hconn : IsPreconnected (y '' (ball a δ ∩ Ioo 0 1)) :=
    ((convex_ball a δ).inter (convex_Ioo 0 1)).isPreconnected.image _
      (hy.mono inter_subset_right)
  obtain ⟨t₀, ht₀⟩ : (ball a δ ∩ Ioo 0 1).Nonempty :=
    mem_closure_iff.1 (by rwa [closure_Ioo (zero_ne_one' ℝ)]) _ isOpen_ball (mem_ball_self hδ)
  obtain ⟨b, hb, ht₀b⟩ := mem_iUnion₂.1 (hδV ht₀)
  have hsub : y '' (ball a δ ∩ Ioo 0 1) ⊆ V b := by
    refine hconn.subset_left_of_subset_union (hV b).2
      (isOpen_biUnion (s := Fb \ {b}) fun w _ => (hV w).2) ?_ ?_
      ⟨_, mem_image_of_mem y ht₀, ht₀b⟩
    · exact disjoint_iUnion₂_right.2 fun w hw => hVd hb hw.1 (Ne.symm hw.2)
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨w, hw, htw⟩ := mem_iUnion₂.1 (hδV ht)
      by_cases e : w = b
      · exact Or.inl (e ▸ htw)
      · exact Or.inr (mem_biUnion (x := w) ⟨hw, e⟩ htw)
  refine ⟨b, hb.1, hb.2, tendsto_nhds.2 fun W hW hbW => ?_⟩
  filter_upwards [h.eventually_mem hin hlim
      (hW.union (isOpen_biUnion (s := Fb \ {b}) fun w _ => (hV w).2)) (fun z hz e => by
        by_cases e' : z = b
        · exact Or.inl (e' ▸ hbW)
        · exact Or.inr (mem_biUnion (x := z) ⟨hfib z hz e, e'⟩ (hV z).1)),
    inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a hδ)) self_mem_nhdsWithin] with t ht htb
  refine ht.resolve_right fun h' => ?_
  obtain ⟨w, hw, htw⟩ := mem_iUnion₂.1 h'
  exact disjoint_left.1 (hVd hw.1 hb hw.2) htw (hsub (mem_image_of_mem y htb))

/-- **The crosscut of an arc** with ends on the image of the rim and the rest off it. -/
theorem exists_lift {γ : ℝ → X} (hγ : ContinuousOn γ (Icc 0 1)) (hγi : InjOn γ (Icc 0 1))
    (h0 : γ 0 ∈ χ '' sphere 0 1) (h1 : γ 1 ∈ χ '' sphere 0 1)
    (hin : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∉ χ '' sphere 0 1) :
    ∃ c, IsCrosscut c ∧ ∀ t ∈ Icc (0 : ℝ) 1, χ (c t) = γ t := by
  have hpre : ∀ t : Ioo (0 : ℝ) 1, ∃ z ∈ ball (0 : ℂ) 1, χ z = γ t := fun t =>
    h.exists_ball (hin t t.2)
  choose sec hsec hsecγ using hpre
  let y : ℝ → ℂ := fun t => if ht : t ∈ Ioo (0 : ℝ) 1 then sec ⟨t, ht⟩ else 0
  have hyb : ∀ t ∈ Ioo (0 : ℝ) 1, y t ∈ ball (0 : ℂ) 1 := fun t ht => by
    simp only [y, dif_pos ht, hsec]
  have hyγ : ∀ t ∈ Ioo (0 : ℝ) 1, χ (y t) = γ t := fun t ht => by
    simp only [y, dif_pos ht, hsecγ]
  have hyc : ContinuousOn y (Ioo 0 1) := fun t ht => tendsto_nhds.2 fun V hV htV =>
    h.eventually_mem
      (eventually_nhdsWithin_of_forall fun s hs => ball_subset_closedBall (hyb s hs))
      (((hγ t (Ioo_subset_Icc_self ht)).mono Ioo_subset_Icc_self).congr'
        (eventually_nhdsWithin_of_forall fun s hs => (hyγ s hs).symm)) hV fun z hz e => by
      rcases h.eq_or_sphere hz (ball_subset_closedBall (hyb t ht)) (e.trans (hyγ t ht).symm)
        with rfl | ⟨hs, -⟩
      exacts [htV, absurd ⟨z, hs, e⟩ (hin t ht)]
  obtain ⟨b₀, hb₀, hb₀γ, hl₀⟩ := h.exists_limit hγ hyc hyb hyγ (left_mem_Icc.2 zero_le_one) h0
  obtain ⟨b₁, hb₁, hb₁γ, hl₁⟩ := h.exists_limit hγ hyc hyb hyγ (right_mem_Icc.2 zero_le_one) h1
  let c : ℝ → ℂ := extendFrom (Ioo 0 1) y
  have hcl : closure (Ioo (0 : ℝ) 1) = Icc 0 1 := closure_Ioo (zero_ne_one' ℝ)
  have hc0 : c 0 = b₀ := extendFrom_eq (hcl.symm.subset (left_mem_Icc.2 zero_le_one)) hl₀
  have hc1 : c 1 = b₁ := extendFrom_eq (hcl.symm.subset (right_mem_Icc.2 zero_le_one)) hl₁
  have hcy : ∀ t ∈ Ioo (0 : ℝ) 1, c t = y t := fun t ht =>
    extendFrom_eq (subset_closure ht) (hyc t ht)
  have hcases : ∀ t ∈ Icc (0 : ℝ) 1, t = 0 ∨ t = 1 ∨ t ∈ Ioo (0 : ℝ) 1 := fun t ht => by
    rcases ht.1.eq_or_lt with e | h0'
    · exact Or.inl e.symm
    rcases ht.2.eq_or_lt with e | h1'
    exacts [Or.inr (Or.inl e), Or.inr (Or.inr ⟨h0', h1'⟩)]
  have hcχ : ∀ t ∈ Icc (0 : ℝ) 1, χ (c t) = γ t := fun t ht => by
    rcases hcases t ht with rfl | rfl | ht'
    exacts [by rw [hc0, hb₀γ], by rw [hc1, hb₁γ], by rw [hcy t ht', hyγ t ht']]
  refine ⟨c, ⟨continuousOn_extendFrom hcl.symm.subset fun t ht => ?_,
    fun s hs t ht e => hγi hs ht (by rw [← hcχ s hs, ← hcχ t ht, e]), hc0 ▸ hb₀, hc1 ▸ hb₁,
    fun t ht => (hcy t ht).symm ▸ hyb t ht⟩, hcχ⟩
  rcases hcases t ht with rfl | rfl | ht'
  exacts [⟨_, hl₀⟩, ⟨_, hl₁⟩, ⟨_, hyc t ht'⟩]

/-- **The side of a crosscut beside a region.**  The open connected set `U` meets neither the arc
nor the image of the rim and its closure adds only points of the arc and points in `P`, on the image
of the rim.
Then an arc of the rim between the ends of the crosscut has its image in `P`. -/
theorem exists_side (hc : IsCrosscut c) {U P : Set X} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hUne : U.Nonempty) (hUΓ : Disjoint U (χ '' sphere 0 1))
    (hUγ : ∀ t ∈ Icc (0 : ℝ) 1, χ (c t) ∉ U)
    (hcl : closure U ⊆ U ∪ χ '' (c '' Icc 0 1) ∪ P) (hPΓ : P ⊆ χ '' sphere 0 1)
    (h0 : χ (c 0) ∈ P) (h1 : χ (c 1) ∈ P) :
    ∃ A, IsArc A (c 0) (c 1) ∧ A ⊆ sphere (0 : ℂ) 1 ∧ MapsTo χ A P := by
  set L := c '' Icc 0 1
  have hJ := isJordanCurve_sphere (r := 1) one_pos
  have hne : c 0 ≠ c 1 := hc.injOn.ne (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    zero_ne_one
  obtain ⟨J₁, J₂, h₁, h₂, hun, hint⟩ := hJ.exists_arcs hc.left hc.right hne
  have hin : inside (sphere (0 : ℂ) 1) = ball 0 1 := inside_sphere one_pos
  have hcut : IsCut (sphere (0 : ℂ) 1) J₁ J₂ L (c 0) (c 1) := by
    refine ⟨hJ, h₁, h₂, hun, hint, ⟨c, hc.continuousOn, hc.injOn, rfl, rfl, rfl⟩, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    rcases ht.1.eq_or_lt with rfl | h0'
    · exact Or.inr (Or.inl rfl)
    rcases ht.2.eq_or_lt with rfl | h1'
    · exact Or.inr (Or.inr rfl)
    exact Or.inl (hin.symm ▸ hc.inner t ⟨h0', h1'⟩)
  set W := ball (0 : ℂ) 1 ∩ χ ⁻¹' U
  have hWo : IsOpen W :=
    (h.continuousOn.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball hU
  have hWL : ∀ z ∈ W, z ∉ L := fun z hz ⟨t, ht, e⟩ => hUγ t ht (e.symm ▸ hz.2)
  -- the lift of a connected set is connected
  have hWc : IsPreconnected W := by
    refine isPreconnected_closed_iff.2 fun s t hs ht hsub ⟨z, hzW, hzs⟩ ⟨z', hz'W, hz't⟩ => ?_
    have hK : ∀ r : Set ℂ, IsClosed r → IsClosed (χ '' (closedBall 0 1 ∩ r)) := fun r hr =>
      (((isCompact_closedBall 0 1).inter_right hr).image_of_continuousOn
        (h.continuousOn.mono inter_subset_left)).isClosed
    obtain ⟨x, hxU, ⟨a, ha, hax⟩, ⟨b, hb, hbx⟩⟩ := isPreconnected_closed_iff.1 hUc _ _ (hK s hs)
      (hK t ht) (fun x hx => by
        obtain ⟨w, hw, rfl⟩ := h.exists_ball fun hΓ => disjoint_left.1 hUΓ hx hΓ
        rcases hsub ⟨hw, hx⟩ with hws | hwt
        exacts [Or.inl ⟨w, ⟨ball_subset_closedBall hw, hws⟩, rfl⟩,
          Or.inr ⟨w, ⟨ball_subset_closedBall hw, hwt⟩, rfl⟩])
      ⟨_, hzW.2, z, ⟨ball_subset_closedBall hzW.1, hzs⟩, rfl⟩
      ⟨_, hz'W.2, z', ⟨ball_subset_closedBall hz'W.1, hz't⟩, rfl⟩
    have hab : a ∈ ball (0 : ℂ) 1 := (ball_or_sphere ha.1).resolve_right fun hs' =>
      disjoint_left.1 hUΓ hxU ⟨a, hs', hax⟩
    rcases h.eq_or_sphere ha.1 hb.1 (hax.trans hbx.symm) with rfl | ⟨hs', -⟩
    · exact ⟨a, ⟨hab, show χ a ∈ U from hax.symm ▸ hxU⟩, ha.2, hb.2⟩
    · exact absurd hs' fun hs'' => (mem_ball.1 hab).ne (mem_sphere.1 hs'')
  obtain ⟨z, hz⟩ : W.Nonempty := by
    obtain ⟨x, hx⟩ := hUne
    obtain ⟨w, hw, rfl⟩ := h.exists_ball fun hΓ => disjoint_left.1 hUΓ hx hΓ
    exact ⟨w, hw, hx⟩
  -- inside one of the two halves, and all of it
  have key : ∀ {A : Set ℂ}, IsArc A (c 0) (c 1) → A ⊆ sphere (0 : ℂ) 1 → IsJordanCurve (A ∪ L) →
      inside (A ∪ L) ⊆ ball (0 : ℂ) 1 \ L → W ⊆ inside (A ∪ L) → MapsTo χ A P := by
    intro A hA hAs hJA hsub hWA x hx
    have hWeq : W = inside (A ∪ L) := by
      refine hWA.antisymm (hJA.isConnected_inside.isPreconnected.subset_of_closure_inter_subset hWo
        ⟨z, hWA hz, hz⟩ fun w ⟨hw, hwin⟩ => ?_)
      refine ⟨(hsub hwin).1, ?_⟩
      have hwB : closure W ⊆ closedBall 0 1 :=
        closure_minimal (inter_subset_left.trans ball_subset_closedBall) isClosed_closedBall
      have hmem : χ w ∈ closure U :=
        (((h.continuousOn.mono hwB) w hw).mono subset_closure).mem_closure hw fun _ h' => h'.2
      have hnΓ : χ w ∉ χ '' sphere 0 1 := fun hΓ =>
        disjoint_left.1 h.disjoint (mem_image_of_mem χ (hsub hwin).1) hΓ
      rcases hcl hmem with (hU' | ⟨v, hv, hvw⟩) | hP
      · exact hU'
      · have hvB : v ∈ closedBall (0 : ℂ) 1 := by
          obtain ⟨t, ht, rfl⟩ := hv
          rcases ht.1.eq_or_lt with rfl | h0'
          · exact sphere_subset_closedBall hc.left
          rcases ht.2.eq_or_lt with rfl | h1'
          · exact sphere_subset_closedBall hc.right
          exact ball_subset_closedBall (hc.inner t ⟨h0', h1'⟩)
        rcases h.eq_or_sphere (ball_subset_closedBall (hsub hwin).1) hvB hvw.symm
          with rfl | ⟨-, hs⟩
        · exact absurd hv (hsub hwin).2
        · exact absurd ⟨v, hs, hvw⟩ hnΓ
      · exact absurd (hPΓ hP) hnΓ
    have hxS := hAs hx
    have hxW : x ∈ closure W := by
      rw [hWeq, hJA.closure_inside]
      exact Or.inr (Or.inl hx)
    have hmem : χ x ∈ closure U :=
      (((h.continuousOn.mono (closure_minimal (inter_subset_left.trans ball_subset_closedBall)
        isClosed_closedBall)) x hxW).mono subset_closure).mem_closure hxW fun _ h' => h'.2
    rcases hcl hmem with (hU' | ⟨v, hv, hvx⟩) | hP
    · exact absurd ⟨x, hxS, rfl⟩ (disjoint_left.1 hUΓ hU')
    · obtain ⟨t, ht, rfl⟩ := hv
      rcases ht.1.eq_or_lt with rfl | h0'
      · exact hvx ▸ h0
      rcases ht.2.eq_or_lt with rfl | h1'
      · exact hvx ▸ h1
      exact absurd ⟨x, hxS, hvx.symm⟩
        (disjoint_left.1 h.disjoint (mem_image_of_mem χ (hc.inner t ⟨h0', h1'⟩)))
    · exact hP
  have hWd : W ⊆ inside (J₁ ∪ L) ∪ inside (J₂ ∪ L) := fun w hw => by
    have hw' : w ∈ inside (sphere (0 : ℂ) 1) := hin.symm ▸ hw.1
    rw [hcut.inside_eq] at hw'
    exact hw'.resolve_right fun hL => hWL w hw hL.1
  have hout : ∀ {J₁ J₂ : Set ℂ}, IsCut (sphere (0 : ℂ) 1) J₁ J₂ L (c 0) (c 1) →
      inside (J₁ ∪ L) ⊆ ball (0 : ℂ) 1 \ L := fun hk w hw =>
    ⟨hin ▸ hk.inside_left_subset hw, fun hL => hw.1 (Or.inr hL)⟩
  rcases hWc.subset_or_subset hcut.isJordanCurve_left.isOpen_inside
    hcut.isJordanCurve_right.isOpen_inside hcut.disjoint_inside hWd with hW' | hW'
  · exact ⟨J₁, h₁, hcut.left_subset, key h₁ hcut.left_subset hcut.isJordanCurve_left (hout hcut)
      hW'⟩
  · exact ⟨J₂, h₂, hcut.right_subset, key h₂ hcut.right_subset hcut.isJordanCurve_right
      (hout hcut.symm) hW'⟩

/-- A map which fixes the image of the rim and is carried to the disc is continuous. -/
theorem continuous_descend {Y : Type*} [TopologicalSpace Y] {Ω : Y → ℂ → ℂ} {g : Y → X → X}
    (hΩ : Continuous fun q : Y × ℂ => Ω q.1 q.2)
    (hB : ∀ t, ∀ z ∈ closedBall (0 : ℂ) 1, Ω t z ∈ closedBall (0 : ℂ) 1)
    {χ₂ : ℂ → X} (hχ₂ : ContinuousOn χ₂ (closedBall 0 1))
    (hg : ∀ t, ∀ z ∈ closedBall (0 : ℂ) 1, g t (χ z) = χ₂ (Ω t z)) :
    Continuous fun q : Y × X => g q.1 q.2 := by
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  let q : Y × closedBall (0 : ℂ) 1 → Y × X := Prod.map id fun z => χ z
  have hproper : IsProperMap q := isProperMap_id.prodMap h.continuousOn.domRestrict.isProperMap
  have hqs : Surjective q := fun r => by
    obtain ⟨z, hz, e⟩ := h.image_eq.symm.subset (mem_univ r.2)
    exact ⟨(r.1, ⟨z, hz⟩), Prod.ext rfl e⟩
  refine (hproper.isClosedMap.isQuotientMap hproper.continuous hqs).continuous_iff.2 ?_
  have hc : Continuous fun r : Y × closedBall (0 : ℂ) 1 => χ₂ (Ω r.1 r.2) :=
    hχ₂.comp_continuous (hΩ.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))) fun r => hB _ _ r.2.2
  exact hc.congr fun r => (hg r.1 r.2 r.2.2).symm

/-- **Two crosscuts with the same ends**: their arcs differ by an isotopy fixed on the image of
the rim. -/
theorem exists_isotopy_crosscut (hc : IsCrosscut c) (hc' : IsCrosscut c') (e0 : c' 0 = c 0)
    (e1 : c' 1 = c 1) :
    ∃ G : I → X → X, Continuous (fun q : I × X => G q.1 q.2) ∧ (∀ t, Bijective (G t)) ∧
      (∀ x, G 0 x = x) ∧ (∀ t, ∀ b ∈ sphere (0 : ℂ) 1, G t (χ b) = χ b) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, G 1 (χ (c' s)) = χ (c s) := by
  have hne : c 0 ≠ c 1 := hc.injOn.ne (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    zero_ne_one
  have hin : inside (sphere (0 : ℂ) 1) = ball 0 1 := inside_sphere one_pos
  have fan : ∀ {d : ℝ → ℂ}, IsCrosscut d → d 0 = c 0 → d 1 = c 1 →
      IsFan (sphere (0 : ℂ) 1) (c 0) (fun _ : Fin 1 => c 1) fun _ => d :=
    fun {d} hd h0 h1 => ⟨fun _ => hd.continuousOn, fun _ => hd.injOn, fun _ => h0, fun _ => h1,
      fun _ t ht => hin.symm ▸ hd.inner t ht, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  obtain ⟨Ψ, hΨ, hΨ0, hfix, hΨ1⟩ := exists_isotopy_fan (isJordanCurve_sphere one_pos) hc.left
    (fun _ => hc.right) (fun _ => hne.symm) (fun i j _ => Subsingleton.elim i j) (fan hc' e0 e1)
    (fan hc rfl rfl)
  simp only [hin] at hfix
  have hS : ∀ t, ∀ b ∈ sphere (0 : ℂ) 1, Ψ t b = b := fun t b hb =>
    hfix t b fun hb' => (mem_ball.1 hb').ne (mem_sphere.1 hb)
  have hball : ∀ t z, Ψ t z ∈ ball (0 : ℂ) 1 ↔ z ∈ ball (0 : ℂ) 1 := fun t z =>
    ⟨fun h' => by_contra fun hz => hz (hfix t z hz ▸ h'),
      fun hz => mapsTo_of_fix_compl (Ψ t) (hfix t) hz⟩
  have hB : ∀ t, ∀ z ∈ closedBall (0 : ℂ) 1, Ψ t z ∈ closedBall (0 : ℂ) 1 := fun t z hz =>
    (ball_or_sphere hz).elim (fun h' => ball_subset_closedBall ((hball t z).2 h'))
      fun h' => (hS t z h').symm ▸ hz
  obtain ⟨sec, hsec⟩ := h.exists_section
  let G : I → X → X := fun t x => χ (Ψ t (sec x))
  have hGχ : ∀ t, ∀ z ∈ closedBall (0 : ℂ) 1, G t (χ z) = χ (Ψ t z) := fun t z hz => by
    rcases h.eq_or_sphere (hsec (χ z)).1 hz (hsec (χ z)).2 with e | ⟨hs, hs'⟩
    · simp only [G, e]
    · simp only [G, hS t _ hs, hS t _ hs', (hsec (χ z)).2]
  refine ⟨G, h.continuous_descend hΨ hB h.continuousOn hGχ,
    fun t => ⟨fun x x' hxx => ?_, fun x => ?_⟩,
    fun x => by simp only [G, hΨ0, Homeomorph.refl_apply, id_eq, (hsec x).2],
    fun t b hb => by rw [hGχ t b (sphere_subset_closedBall hb), hS t b hb], fun s hs => ?_⟩
  · rcases h.eq_or_sphere (hB t _ (hsec x).1) (hB t _ (hsec x').1) hxx with e | ⟨hs, hs'⟩
    · rw [← (hsec x).2, ← (hsec x').2, (Ψ t).injective e]
    · have hsph : ∀ y, Ψ t (sec y) ∈ sphere (0 : ℂ) 1 → sec y ∈ sphere (0 : ℂ) 1 := fun y hy =>
        (ball_or_sphere (hsec y).1).resolve_left fun hb =>
          (mem_ball.1 ((hball t _).2 hb)).ne (mem_sphere.1 hy)
      simp only [G, hS t _ (hsph x hs), hS t _ (hsph x' hs'), (hsec x).2, (hsec x').2] at hxx
      exact hxx
  · have hmem : (Ψ t).symm (sec x) ∈ closedBall (0 : ℂ) 1 := by
      rcases ball_or_sphere (hsec x).1 with hb | hb
      · exact ball_subset_closedBall ((hball t _).1 (by rwa [Homeomorph.apply_symm_apply]))
      · rw [(Ψ t).symm_apply_eq.2 (hS t _ hb).symm]
        exact sphere_subset_closedBall hb
    exact ⟨χ ((Ψ t).symm (sec x)), by rw [hGχ t _ hmem, Homeomorph.apply_symm_apply, (hsec x).2]⟩
  · have hs' : c' s ∈ closedBall (0 : ℂ) 1 := by
      rcases hs.1.eq_or_lt with rfl | h0'
      · exact sphere_subset_closedBall hc'.left
      rcases hs.2.eq_or_lt with rfl | h1'
      · exact sphere_subset_closedBall hc'.right
      exact ball_subset_closedBall (hc'.inner s ⟨h0', h1'⟩)
    rw [hGχ 1 _ hs']
    exact congrArg χ (hΨ1 0 s hs)

/-- **Two crosscuts with the same ends in two cells with the same rim**: their arcs differ by an
isotopy fixed on the image of the rim. -/
theorem exists_isotopy_crosscuts (h' : IsCell χ') (heq : EqOn χ χ' (sphere 0 1))
    (hone : ∃ b ∈ sphere (0 : ℂ) 1, ∀ b' ∈ sphere (0 : ℂ) 1, χ b' = χ b → b' = b)
    (hc : IsCrosscut c) (hc' : IsCrosscut c') (e0 : c' 0 = c 0) (e1 : c' 1 = c 1) :
    ∃ G : I → X → X, Continuous (fun q : I × X => G q.1 q.2) ∧ (∀ t, Bijective (G t)) ∧
      (∀ x, G 0 x = x) ∧ (∀ t, ∀ b ∈ sphere (0 : ℂ) 1, G t (χ b) = χ b) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, G 1 (χ' (c' s)) = χ (c s) := by
  obtain ⟨sec, hsec⟩ := h'.exists_section
  let g : X → X := fun x => χ (sec x)
  have hg : ∀ z ∈ closedBall (0 : ℂ) 1, g (χ' z) = χ z := fun z hz => by
    rcases h'.eq_or_sphere (hsec (χ' z)).1 hz (hsec (χ' z)).2 with e | ⟨hs, hs'⟩
    · simp only [g, e]
    · simp only [g, heq hs, heq hs', (hsec (χ' z)).2]
  have hgc : Continuous g := (h'.continuous_descend (Y := Unit) (Ω := fun _ z => z)
    (g := fun _ => g) continuous_snd (fun _ _ hz => hz) h.continuousOn fun _ => hg).comp
      ((continuous_const (y := ())).prodMk continuous_id)
  have hgb : Bijective g := by
    refine ⟨fun x x' hxx => ?_, fun x => ?_⟩
    · rcases h.eq_or_sphere (hsec x).1 (hsec x').1 hxx with e | ⟨hs, hs'⟩
      · rw [← (hsec x).2, ← (hsec x').2, e]
      · rw [← (hsec x).2, ← (hsec x').2, ← heq hs, ← heq hs']
        exact hxx
    · obtain ⟨z, hz, rfl⟩ := h.image_eq.symm.subset (mem_univ x)
      exact ⟨χ' z, hg z hz⟩
  have hgfix : ∀ b ∈ sphere (0 : ℂ) 1, g (χ b) = χ b := fun b hb => by
    rw [heq hb, hg b (sphere_subset_closedBall hb), ← heq hb]
  obtain ⟨G₁, hG₁, hG₁b, hG₁0, hG₁1, hG₁S⟩ := exists_isotopy_of_cell h.continuousOn h.image_eq
    h.injOn h.disjoint h.locInjOn hone g hgc hgb hgfix
  obtain ⟨G₂, hG₂, hG₂b, hG₂0, hG₂S, hG₂1⟩ := h.exists_isotopy_crosscut hc hc' e0 e1
  refine ⟨fun t => G₂ t ∘ G₁ t, hG₂.comp (continuous_fst.prodMk hG₁),
    fun t => (hG₂b t).comp (hG₁b t), fun x => by simp [hG₁0, hG₂0],
    fun t b hb => by simp [hG₁S t b hb, hG₂S t b hb], fun s hs => ?_⟩
  have hs' : c' s ∈ closedBall (0 : ℂ) 1 := by
    rcases hs.1.eq_or_lt with rfl | h0'
    · exact sphere_subset_closedBall hc'.left
    rcases hs.2.eq_or_lt with rfl | h1'
    · exact sphere_subset_closedBall hc'.right
    exact ball_subset_closedBall (hc'.inner s ⟨h0', h1'⟩)
  simp only [comp_apply, hG₁1, hg _ hs', hG₂1 s hs]

end IsCell

end ShortProofs.TuraevViroExtended
