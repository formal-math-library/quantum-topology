import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.GenericPair.LocalPicture
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.Kinds
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.Stability
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.Swap
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.Sweep

/-!
# The crossing at the cuts of the two sweeps

In a window of a pair of thin knots, neither an unknot, the levels with a stable low kind and
those with a stable high kind are disjoint open sets, so they have a cut; likewise for the dual
knot. If no pair of the window has good levels the pair of the cuts is singular, no free quadrant
is at it, and the two folds crossing there separate four regions: low and high kind of the knot
on the left and right, low and high kind of the dual knot below and above.

## Main definitions

* `Canon.GordonLuecke.LevelWindow.lowLevels`, `Canon.GordonLuecke.LevelWindow.highLevels`
* `Canon.GordonLuecke.LevelWindow.IsKindCrossing`

## Main results

* `Canon.GordonLuecke.LevelWindow.exists_isCut_levels`
* `Canon.GordonLuecke.LevelWindow.nonempty_goodLevels_or_isKindCrossing`
-/

noncomputable section

open Set Filter Topology Metric Function

attribute [local instance] finrank_real_complex_fact'

namespace Canon.GordonLuecke.LevelWindow

open ThinPosition

variable {S : SurgeryPair} (W : LevelWindow S)

/-- The pairs of the window near which every pair has the low kind. -/
def lowPairs : Set (ℝ × ℝ) := W.pairs ∩ interior {q | S.HasLowDisc q.1 q.2}

/-- The pairs of the window near which every pair has the high kind. -/
def highPairs : Set (ℝ × ℝ) := W.pairs ∩ interior {q | S.HasHighDisc q.1 q.2}

/-- The levels of the knot over which some pair of the window has the stable low kind. -/
def lowLevels : Set ℝ := Prod.fst '' W.lowPairs

/-- The levels of the knot over which some pair of the window has the stable high kind. -/
def highLevels : Set ℝ := Prod.fst '' W.highPairs

theorem isOpen_pairs : IsOpen W.pairs := isOpen_Ioo.prod isOpen_Ioo

theorem mem_lowPairs {p : ℝ × ℝ} (hp : p ∈ W.pairs)
    (h : ∀ᶠ q in 𝓝 p, S.HasLowDisc q.1 q.2) : p ∈ W.lowPairs :=
  ⟨hp, mem_interior_iff_mem_nhds.2 h⟩

theorem mem_highPairs {p : ℝ × ℝ} (hp : p ∈ W.pairs)
    (h : ∀ᶠ q in 𝓝 p, S.HasHighDisc q.1 q.2) : p ∈ W.highPairs :=
  ⟨hp, mem_interior_iff_mem_nhds.2 h⟩

/-- The levels of the window are regular values of the height on the knot. -/
theorem notMem_critical {a : ℝ} (ha : a ∈ Icc W.lo W.hi) :
    a ∉ height S.knot '' critical S.knot := by
  rintro ⟨t, ht, rfl⟩
  obtain ⟨θ, hθ, h0, -⟩ := exists_angle_of_critical S.seifert.1.isOpenEmbedding
    S.seifert.1.isLocalDiffeomorph S.seifert.1.range_core ht.2
  have hθ' : (S.tube (Circle.exp θ, 0)).1 3 = height S.knot t :=
    congrArg (fun x : SphereThree => x.1 3) hθ
  have he : (fun s => (S.tube (Circle.exp θ * Circle.exp s, 0)).1 3) =
      fun s => (fun u => tubeHeight S.tube (u, 0)) (θ + s) :=
    funext fun s => by simp [tubeHeight, Circle.exp_add]
  have hc := W.knot_interval.crossing (Circle.exp θ) (hθ' ▸ ha)
  rw [he, deriv_comp_const_add (f := fun u => tubeHeight S.tube (u, 0)), add_zero] at hc
  exact hc h0

variable {W}

/-- For a thin knot other than the unknot no level has both stable kinds. -/
theorem disjoint_levels (hK : IsThin S.knot) (hunk : ¬IsUnknotInSphere S.knot.1.sphereImage) :
    Disjoint W.lowLevels W.highLevels := by
  rw [disjoint_left]
  rintro a ⟨⟨a, b⟩, ⟨hp, hlow⟩, rfl⟩ ⟨⟨a', b'⟩, ⟨-, hhigh⟩, e : a' = a⟩
  rw [e] at hhigh
  have hline : ∀ᶠ t in 𝓝 b, S.HasLowDisc a t := (Continuous.prodMk_right a).continuousAt
    |>.eventually (p := fun q : ℝ × ℝ => S.HasLowDisc q.1 q.2)
      (mem_interior_iff_mem_nhds.1 hlow)
  have hne : ∀ᶠ t in 𝓝[≠] b, t ≠ b' := by
    rcases eq_or_ne b b' with rfl | h
    exacts [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ne.mem_nhds h)]
  obtain ⟨t, ht, htb⟩ := ((hline.filter_mono nhdsWithin_le_nhds).and hne).exists
  exact SurgeryPair.not_hasHighDisc hK hunk
    (W.notMem_critical (Ioo_subset_Icc_self hp.1)) htb ht (interior_subset hhigh :)

theorem disjoint_kindPairs (hK : IsThin S.knot)
    (hunk : ¬IsUnknotInSphere S.knot.1.sphereImage) : Disjoint W.lowPairs W.highPairs :=
  disjoint_left.2 fun _ hl hh =>
    disjoint_left.1 (disjoint_levels hK hunk) (mem_image_of_mem _ hl) (mem_image_of_mem _ hh)

/-- The levels of the stable kinds have a cut. -/
theorem exists_isCut_levels (hK : IsThin S.knot) (hunk : ¬IsUnknotInSphere S.knot.1.sphereImage) :
    ∃ c, IsCut W.lo W.hi W.lowLevels W.highLevels c :=
  exists_isCut W.knot_interval.lt (isOpenMap_fst _ (W.isOpen_pairs.inter isOpen_interior))
    (isOpenMap_fst _ (W.isOpen_pairs.inter isOpen_interior)) (disjoint_levels hK hunk)
    (let ⟨_, hη, h⟩ := W.lowDiscs_at_lo
    h.mono fun _ h => by
      rintro ⟨q, hq, rfl⟩
      exact h.not_hasHighDisc hη hK hunk (W.notMem_critical (Ioo_subset_Icc_self hq.1.1)) q.2
        (interior_subset hq.2 :))
    (let ⟨_, hη, h⟩ := W.highDiscs_at_hi
    h.mono fun _ h => by
      rintro ⟨q, hq, rfl⟩
      exact h.not_hasLowDisc hη hK hunk (W.notMem_critical (Ioo_subset_Icc_self hq.1.1)) q.2
        (interior_subset hq.2 :))

variable (W) in
/-- Arcs trivial on the dual level give a stable low or high kind at regular pairs. -/
def HasStableKinds : Prop :=
  ∀ p ∈ W.pairs, S.IsRegularPair p → W.HasKnotArc p →
    (∀ᶠ q in 𝓝 p, S.HasLowDisc q.1 q.2) ∨ ∀ᶠ q in 𝓝 p, S.HasHighDisc q.1 q.2

section

variable (hstab : W.HasStableKinds) {c : ℝ}
  (hc : IsCut W.lo W.hi W.lowLevels W.highLevels c)
include hstab hc

/-- Over the cut no regular pair has an arc trivial on the dual level. -/
theorem not_hasKnotArc_of_isCut {p : ℝ × ℝ} (hp : p ∈ W.pairs) (hR : S.IsRegularPair p)
    (he : p.1 = c) : ¬W.HasKnotArc p := fun h => by
  rcases hstab p hp hR h with h' | h'
  exacts [hc.notMem_low ⟨p, mem_lowPairs W hp h', he⟩,
    hc.notMem_high ⟨p, mem_highPairs W hp h', he⟩]

variable (hK : IsThin S.knot) (hunk : ¬IsUnknotInSphere S.knot.1.sphereImage) {s : Set (ℝ × ℝ)}
  (hs : IsPreconnected s) (hsub : s ⊆ W.pairs) (hreg : ∀ q ∈ s, S.IsRegularPair q)
  (harc : ∀ q ∈ s, W.HasKnotArc q)
include hK hunk hs hsub hreg harc

/-- A connected set of regular pairs with arcs that reaches below the cut has the low kind. -/
theorem eventually_hasLowDisc_of_isCut (hleft : ∃ q ∈ s, q.1 < c) :
    ∀ q ∈ s, ∀ᶠ r in 𝓝 q, S.HasLowDisc r.1 r.2 := by
  have hcover : s ⊆ W.lowPairs ∪ W.highPairs := fun q hq =>
    (hstab q (hsub hq) (hreg q hq) (harc q hq)).imp (mem_lowPairs W (hsub hq))
      (mem_highPairs W (hsub hq))
  have hall : s ⊆ W.lowPairs := by
    refine hs.subset_left_of_subset_union (W.isOpen_pairs.inter isOpen_interior)
      (W.isOpen_pairs.inter isOpen_interior) (disjoint_kindPairs hK hunk) hcover ?_
    obtain ⟨q, hq, hqc⟩ := hleft
    exact ⟨q, hq, (hcover hq).resolve_right fun h =>
      hc.left q.1 ⟨(hsub hq).1.1, hqc⟩ (mem_image_of_mem _ h)⟩
  exact fun q hq => mem_interior_iff_mem_nhds.1 (hall hq).2

/-- A connected set of regular pairs with arcs that holds a segment to the right of the cut has
the high kind. -/
theorem eventually_hasHighDisc_of_isCut {d δ : ℝ} (hδ : 0 < δ)
    (hright : ∀ a ∈ Ioo c (c + δ), (a, d) ∈ s) :
    ∀ q ∈ s, ∀ᶠ r in 𝓝 q, S.HasHighDisc r.1 r.2 := by
  have hcover : s ⊆ W.lowPairs ∪ W.highPairs := fun q hq =>
    (hstab q (hsub hq) (hreg q hq) (harc q hq)).imp (mem_lowPairs W (hsub hq))
      (mem_highPairs W (hsub hq))
  have hall : s ⊆ W.highPairs := by
    refine hs.subset_right_of_subset_union (W.isOpen_pairs.inter isOpen_interior)
      (W.isOpen_pairs.inter isOpen_interior) (disjoint_kindPairs hK hunk) hcover ?_
    obtain ⟨a, haA, ha⟩ :=
      (hc.right.and_eventually (Ioo_mem_nhdsGT (lt_add_of_pos_right c hδ))).exists
    exact ⟨(a, d), hright a ha, (hcover (hright a ha)).resolve_left fun h =>
      haA (mem_image_of_mem _ h)⟩
  exact fun q hq => mem_interior_iff_mem_nhds.1 (hall hq).2

end

variable (W) in
/-- A crossing in the window where the regions on the left and the right have arcs trivial on the
dual level only, of low and of high kind, and those below and above arcs trivial on the level of
the knot only, of low and of high kind. -/
structure IsKindCrossing (p : ℝ × ℝ) (x y : SphereThree) (ψ χ : ℝ → ℝ) (δ : ℝ) : Prop where
  crossing : S.IsCrossing p x y ψ χ δ
  subset : closedBall p δ ⊆ W.pairs
  left : ∀ q ∈ crossingRegion p ψ χ δ true false,
    W.HasKnotArc q ∧ ¬W.HasDualArc q ∧ ∀ᶠ r in 𝓝 q, S.HasLowDisc r.1 r.2
  right : ∀ q ∈ crossingRegion p ψ χ δ false true,
    W.HasKnotArc q ∧ ¬W.HasDualArc q ∧ ∀ᶠ r in 𝓝 q, S.HasHighDisc r.1 r.2
  lower : ∀ q ∈ crossingRegion p ψ χ δ false false,
    W.HasDualArc q ∧ ¬W.HasKnotArc q ∧ ∀ᶠ r in 𝓝 q, S.symm.HasLowDisc r.2 r.1
  upper : ∀ q ∈ crossingRegion p ψ χ δ true true,
    W.HasDualArc q ∧ ¬W.HasKnotArc q ∧ ∀ᶠ r in 𝓝 q, S.symm.HasHighDisc r.2 r.1

/-- A generic window has good levels or a kind crossing. -/
theorem nonempty_goodLevels_or_isKindCrossing (hK : IsThin S.knot) (hK' : IsThin S.dual)
    (hunk : ¬IsUnknotInSphere S.knot.1.sphereImage)
    (hunk' : ¬IsUnknotInSphere S.dual.1.sphereImage)
    (hgen : S.IsGenericOver (Icc W.lo W.hi ×ˢ Icc W.dualLo W.dualHi))
    (hstab : W.HasStableKinds) (hstab' : W.symm.HasStableKinds) :
    Nonempty S.GoodLevels ∨ ∃ p x y ψ χ δ, W.IsKindCrossing p x y ψ χ δ := by
  refine or_iff_not_imp_left.2 fun hgood => ?_
  have harc : ∀ q ∈ W.pairs, S.IsRegularPair q → W.HasKnotArc q ∨ W.HasDualArc q :=
    fun q hq hR => by
      by_contra h
      rw [not_or] at h
      exact hgood (W.nonempty_goodLevels hq hR h.1 h.2)
  obtain ⟨c, hc⟩ := exists_isCut_levels (W := W) hK hunk
  obtain ⟨d, hd⟩ := exists_isCut_levels (W := W.symm) hK' hunk'
  have hnoK : ∀ q ∈ W.pairs, S.IsRegularPair q → q.1 = c → ¬W.HasKnotArc q :=
    fun q hq hR he => not_hasKnotArc_of_isCut hstab hc hq hR he
  have hnoD : ∀ q ∈ W.pairs, S.IsRegularPair q → q.2 = d → ¬W.HasDualArc q := fun q hq hR he =>
    fun h => not_hasKnotArc_of_isCut hstab' hd (W.swap_mem_pairs hq) hR.symm he
      (W.hasDualArc_iff.1 h)
  have hp : (c, d) ∈ W.pairs := ⟨hc.mem, hd.mem⟩
  obtain ⟨ρ, hρ, hρW⟩ := nhds_basis_closedBall.mem_iff.1 (W.isOpen_pairs.mem_nhds hp)
  have hd1 : d ^ 2 ≠ 1 := fun h => by
    have := W.dual_interval.subset (Ioo_subset_Icc_self hd.mem)
    nlinarith [this.1, this.2]
  rcases SurgeryPair.exists_free_quadrant_or_isCrossing
      (hgen.mono (hρW.trans (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
        isClosed_closedBall) (closedBall_mem_nhds (c, d) hρ) hd1 with
    ⟨R, hR, hRW, hreg, ⟨h, hh, hhd, -⟩, v, hv, hvc, -⟩ | ⟨x, y, ψ, χ, δ, hX, hball⟩
  · have hsub := hRW.trans hρW
    have hKh := (harc h (hsub hh) (hreg h hh)).resolve_right (hnoD h (hsub hh) (hreg h hh) hhd)
    exact absurd ((W.hasKnotArc_iff_of_isPreconnected hR hsub hreg hh hv).1 hKh)
      (hnoK v (hsub hv) (hreg v hv) hvc)
  refine ⟨(c, d), x, y, ψ, χ, δ, ?_⟩
  have hsub : ∀ {u v : Bool}, crossingRegion (c, d) ψ χ δ u v ⊆ W.pairs :=
    fun {_ _} q hq => hρW (hball hq.1)
  have hreg : ∀ {u v : Bool}, ∀ q ∈ crossingRegion (c, d) ψ χ δ u v, S.IsRegularPair q :=
    fun q hq => hX.isRegularPair hq
  have hax : ∀ t ∈ Ioc 0 δ, (c, d + t) ∈ crossingRegion (c, d) ψ χ δ true true ∧
      (c, d - t) ∈ crossingRegion (c, d) ψ χ δ false false ∧
      (c + t, d) ∈ crossingRegion (c, d) ψ χ δ false true ∧
      (c - t, d) ∈ crossingRegion (c, d) ψ χ δ true false := fun t ht =>
    mem_crossingRegion_axes hX.rising hX.falling hX.rising_self hX.falling_self ht
  have hδ := hX.pos
  have hδ' : δ ∈ Ioc 0 δ := right_mem_Ioc.2 hδ
  have hknot : ∀ u v : Bool, (∃ q ∈ crossingRegion (c, d) ψ χ δ u v, q.2 = d) →
      ∀ q ∈ crossingRegion (c, d) ψ χ δ u v, W.HasKnotArc q ∧ ¬W.HasDualArc q :=
    fun u v ⟨r, hr, hrd⟩ q hq => by
      have hno : ¬W.HasDualArc q := fun h => hnoD r (hsub hr) (hreg r hr) hrd
        ((W.hasDualArc_iff_of_isPreconnected (hX.isPreconnected u v) hsub hreg hq hr).1 h)
      exact ⟨(harc q (hsub hq) (hreg q hq)).resolve_right hno, hno⟩
  have hdual : ∀ u v : Bool, (∃ q ∈ crossingRegion (c, d) ψ χ δ u v, q.1 = c) →
      ∀ q ∈ crossingRegion (c, d) ψ χ δ u v, W.HasDualArc q ∧ ¬W.HasKnotArc q :=
    fun u v ⟨r, hr, hrc⟩ q hq => by
      have hno : ¬W.HasKnotArc q := fun h => hnoK r (hsub hr) (hreg r hr) hrc
        ((W.hasKnotArc_iff_of_isPreconnected (hX.isPreconnected u v) hsub hreg hq hr).1 h)
      exact ⟨(harc q (hsub hq) (hreg q hq)).resolve_left hno, hno⟩
  have hpre : ∀ u v : Bool, IsPreconnected (Prod.swap '' crossingRegion (c, d) ψ χ δ u v) :=
    fun u v => (hX.isPreconnected u v).image _ continuous_swap.continuousOn
  have hpsub : ∀ u v : Bool, Prod.swap '' crossingRegion (c, d) ψ χ δ u v ⊆ W.symm.pairs :=
    fun u v => image_subset_iff.2 fun z hz => W.swap_mem_pairs (hsub hz)
  have hpreg : ∀ u v : Bool, ∀ q ∈ Prod.swap '' crossingRegion (c, d) ψ χ δ u v,
      S.symm.IsRegularPair q := fun u v => forall_mem_image.2 fun z hz => (hreg z hz).symm
  refine ⟨hX, hball.trans hρW, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩
  · have H := hknot true false ⟨_, (hax δ hδ').2.2.2, rfl⟩
    exact ⟨(H q hq).1, (H q hq).2, eventually_hasLowDisc_of_isCut hstab hc hK hunk
      (hX.isPreconnected _ _) hsub hreg (fun r hr => (H r hr).1)
      ⟨_, (hax δ hδ').2.2.2, sub_lt_self c hδ⟩ q hq⟩
  · have H := hknot false true ⟨_, (hax δ hδ').2.2.1, rfl⟩
    exact ⟨(H q hq).1, (H q hq).2, eventually_hasHighDisc_of_isCut hstab hc hK hunk
      (hX.isPreconnected _ _) hsub hreg (fun r hr => (H r hr).1) (d := d) hδ
      (fun a ha => by
        have := (hax (a - c) ⟨sub_pos.2 ha.1, by linarith [ha.2]⟩).2.2.1
        rwa [add_sub_cancel] at this) q hq⟩
  · have H := hdual false false ⟨_, (hax δ hδ').2.1, rfl⟩
    refine ⟨(H q hq).1, (H q hq).2, (continuous_swap.tendsto q).eventually
      (eventually_hasLowDisc_of_isCut hstab' hd hK' hunk' (hpre _ _) (hpsub _ _) (hpreg _ _)
        (forall_mem_image.2 fun r hr => W.hasDualArc_iff.1 (H r hr).1)
        ⟨_, mem_image_of_mem _ (hax δ hδ').2.1, sub_lt_self d hδ⟩ _ (mem_image_of_mem _ hq))⟩
  · have H := hdual true true ⟨_, (hax δ hδ').1, rfl⟩
    refine ⟨(H q hq).1, (H q hq).2, (continuous_swap.tendsto q).eventually
      (eventually_hasHighDisc_of_isCut hstab' hd hK' hunk' (hpre _ _) (hpsub _ _) (hpreg _ _)
        (forall_mem_image.2 fun r hr => W.hasDualArc_iff.1 (H r hr).1) (d := c) hδ
        (fun b hb => by
          have := (hax (b - d) ⟨sub_pos.2 hb.1, by linarith [hb.2]⟩).1
          rw [add_sub_cancel] at this
          exact ⟨_, this, rfl⟩) _ (mem_image_of_mem _ hq))⟩

end Canon.GordonLuecke.LevelWindow

end
