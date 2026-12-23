import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabSmoothedSquare
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabStack
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SmoothedCode

/-!
# Codes of tangles that differ by a smoothing in a straight box

When two tangles in the slab are the same outside a straight box over whose square nothing else is
seen, and inside one is the crossing and the other a smoothing, the code of the second is that of
the first with the crossing in the box smoothed.

## Main results

* `Canon.VirtualTangleDiagram.IsProjectionOf.exists_isSmoothedAt`
-/

noncomputable section

open Set Function Filter Topology

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A function leaving zero with nonzero derivative has the sign of the derivative just after. -/
private lemma eventually_pos_iff {f : ℝ → ℝ} {d : ℝ} (h : HasDerivWithinAt f d (Ici 0) 0)
    (h0 : f 0 = 0) (hd : d ≠ 0) : ∀ᶠ t in 𝓝[>] (0 : ℝ), (0 < f t ↔ 0 < d) := by
  have hs := h.Ioi_of_Ici
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at hs
  have key : ∀ t : ℝ, t ≠ 0 → f t = slope f 0 t * t := fun t ht => by
    rw [slope_def_field, h0, sub_zero, sub_zero, div_mul_cancel₀ _ ht]
  rcases lt_or_gt_of_ne hd with hd' | hd'
  · filter_upwards [hs.eventually (eventually_lt_nhds hd'), self_mem_nhdsWithin] with t hlt ht
    have := mul_neg_of_neg_of_pos hlt ht
    rw [← key t (ne_of_gt ht)] at this
    exact iff_of_false this.not_gt hd'.not_gt
  · filter_upwards [hs.eventually (eventually_gt_nhds hd'), self_mem_nhdsWithin] with t hlt ht
    have := mul_pos hlt ht
    rw [← key t (ne_of_gt ht)] at this
    exact iff_of_true this hd'

/-- A function that is eventually constant has derivative zero from the right. -/
private lemma eq_zero_of_eventually_eq {f : ℝ → ℝ} {d a : ℝ} (h : HasDerivWithinAt f d (Ici 0) 0)
    (h0 : f 0 = a) (he : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t = a) : d = 0 := by
  have h' := h.Ioi_of_Ici
  refine (uniqueDiffWithinAt_Ioi 0).eq_deriv _ h' ?_
  exact (hasDerivWithinAt_const (0 : ℝ) (Ioi 0) a).congr_of_eventuallyEq he h0

namespace Skein

open UnorientedVirtualTangleDiagram

/-- Of four directions turning anticlockwise, the first and third along the second axis and the
others along the first, two lie to one side of a smoothing exactly when it joins them. -/
lemma smoothingSide_eq_iff (β : Bool) {v : Fin 4 → EuclideanSpace ℝ (Fin 3)} (h0 : v 0 0 = 0)
    (h1 : v 1 1 = 0) (h2 : v 2 0 = 0) (h3 : v 3 1 = 0)
    (hc : ∀ s, 0 < Link.planeCross (v s 0, v s 1) (v (s + 1) 0, v (s + 1) 1)) :
    (∀ s, v s 0 - smoothingFlip β * v s 1 ≠ 0) ∧
      ∀ s t, smoothingSide β (v s) = smoothingSide β (v t) ↔ t = s ∨ t = smoothSlot β s := by
  have k0 := hc 0
  have k1 := hc 1
  have k2 := hc 2
  simp [Link.planeCross, h0, h1, h2, h3] at k0 k1 k2
  have hside : ∀ s, smoothingSide β (v s) =
      if 0 < v s 0 - smoothingFlip β * v s 1 then 1 else -1 := fun s => rfl
  have ne : v 0 1 ≠ 0 := fun e => by simp [e] at k0
  rcases lt_or_gt_of_ne ne with a | a
  · have b1 : 0 < v 1 0 := by nlinarith
    have b2 : 0 < v 2 1 := by nlinarith
    have b3 : v 3 0 < 0 := by nlinarith
    refine ⟨fun s => ?_, fun s t => ?_⟩
    · fin_cases s <;> cases β <;> simp only [Fin.reduceFinMk] <;>
        simp [smoothingFlip, h0, h1, h2, h3, a.ne, b1.ne', b2.ne', b3.ne]
    · rw [hside, hside]
      fin_cases s <;> fin_cases t <;> cases β <;> simp only [Fin.reduceFinMk] <;>
        norm_num [smoothingFlip, smoothSlot, h0, h1, h2, h3, a, a.not_gt, b1, b1.not_gt, b2,
          b2.not_gt, b3, b3.not_gt] <;> decide
  · have b1 : v 1 0 < 0 := by nlinarith
    have b2 : v 2 1 < 0 := by nlinarith
    have b3 : 0 < v 3 0 := by nlinarith
    refine ⟨fun s => ?_, fun s t => ?_⟩
    · fin_cases s <;> cases β <;> simp only [Fin.reduceFinMk] <;>
        simp [smoothingFlip, h0, h1, h2, h3, a.ne', b1.ne, b2.ne, b3.ne']
    · rw [hside, hside]
      fin_cases s <;> fin_cases t <;> cases β <;> simp only [Fin.reduceFinMk] <;>
        norm_num [smoothingFlip, smoothSlot, h0, h1, h2, h3, a, a.not_gt, b1, b1.not_gt, b2,
          b2.not_gt, b3, b3.not_gt] <;> decide

end Skein

namespace IsModelSquare

open UnorientedVirtualTangleDiagram

variable {F A : Set E} {c : E} {ε : ℝ} {b : ℕ} {T : UnorientedVirtualTangleDiagram b}

/-- In a picture one crossing is seen in the square, and near each of its slots the smoothing
carries the edge to the middle of an arc, two slots to the same one exactly when it joins them. -/
lemma exists_crossing (hF : IsModelSquare Skein.crossingModel c ε F)
    {P : T.Picture A (branchPoints F)} (hP : P.IsEmbedded) (hAF : A ⊆ F)
    (hA : branchPoints F ⊆ A) :
    ∃ d : Fin T.numCrossings, (∀ y, IsSeenInSquare c ε (P.pos (.inl y)) ↔ y.1 = d) ∧
      ∀ β : Bool, ∃ side : Fin 4 → ℝ, (∀ s, side s = 1 ∨ side s = -1) ∧
        (∀ s t, side s = side t ↔ t = s ∨ t = smoothSlot β s) ∧
        ∀ s, Tendsto (fun t => squareSmoothing β c ε (P.arc (.inl (d, s)) t)) (𝓝[>] 0)
          (𝓝 (c + ε • Skein.smoothingMiddle β (side s))) := by
  have hε := hF.scale_ne
  set h : ℝ := Skein.bend (0 ^ 2) with hh
  have hpos : 0 < h := Skein.bend_pos (by norm_num)
  have hcen : ∀ z, z = 0 ∨ z = h →
      IsSeenInSquare c ε (c + ε • Skein.modelPoint 0 0 z) ∧
        c + ε • Skein.modelPoint 0 0 z ∈ branchPoints F := by
    intro z hz
    have hm : Skein.modelPoint 0 0 z ∈ Skein.crossingModel ∩ Skein.modelBox := by
      refine ⟨?_, Skein.modelPoint_mem_modelBox.2 ⟨by simp, by simp, ?_⟩⟩
      · rcases hz with rfl | rfl
        exacts [.inr ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩]
      · rcases hz with rfl | rfl
        · simp
        · rw [abs_of_pos hpos]; exact (Skein.bend_le _).trans_lt (by norm_num)
    have hs := isSeenInSquare_add_smul (c := c) hε hm.2
    exact ⟨hs, (hF.mem_branchPoints_iff hs).2 ⟨hF.add_smul_mem hm,
      by rw [boxCoord_add_smul hε]; simp, by rw [boxCoord_add_smul hε]; simp⟩⟩
  -- the slots over the centre
  have hslot : ∀ z, z = 0 ∨ z = h → ∃ y, P.pos (.inl y) = c + ε • Skein.modelPoint 0 0 z :=
    fun z hz => P.exists_pos_of_mem (hA (hcen z hz).2) (hcen z hz).2
  obtain ⟨⟨d, a⟩, hda⟩ := hslot 0 (.inl rfl)
  obtain ⟨⟨d', a'⟩, hda'⟩ := hslot h (.inr rfl)
  obtain rfl : d' = d := hP.shadow_injective _ _ (by
    rw [← P.shadow_slot d' a', ← P.shadow_slot d a, hda, hda']
    simp)
  have hheight : P.pos (.inl (d', a)) 2 < P.pos (.inl (d', a')) 2 := by
    rw [hda, hda']
    simpa using mul_pos hF.scale_pos hpos
  have hlow : P.pos (.inl (d', 0)) = c + ε • Skein.modelPoint 0 0 0 ∧
      P.pos (.inl (d', 1)) = c + ε • Skein.modelPoint 0 0 h := by
    rw [P.pos_slot d' a] at hda hheight
    rw [P.pos_slot d' a'] at hda' hheight
    have := P.height_lt d'
    split_ifs at hda hda' hheight
    exacts [absurd hheight (lt_irrefl _), ⟨hda, hda'⟩, absurd hheight this.not_gt,
      absurd hheight (lt_irrefl _)]
  obtain ⟨hlow0, hlow1⟩ := hlow
  have hposd : ∀ s : Fin 4, P.pos (.inl (d', s)) =
      c + ε • Skein.modelPoint 0 0 (if (s : ℕ) % 2 = 0 then 0 else h) := fun s => by
    rw [P.pos_slot]
    split_ifs <;> assumption
  refine ⟨d', fun y => ⟨fun hy => ?_, fun hy => ?_⟩, fun β => ?_⟩
  · obtain ⟨hyF, e0, e1⟩ := (hF.mem_branchPoints_iff hy).1 (P.pos_mem y)
    have hu := ((hF.mem_iff _ hy).1 hyF).1
    set u := boxCoord c ε (P.pos (.inl y)) with hudef
    obtain ⟨s, hs⟩ : ∃ s, P.pos (.inl y) = P.pos (.inl (d', s)) := by
      have hz : u = Skein.modelPoint 0 0 (u 2) := Skein.eq_modelPoint_iff.2 ⟨e0, e1, rfl⟩
      have hpy : P.pos (.inl y) = c + ε • Skein.modelPoint 0 0 (u 2) := by
        rw [← hz, add_smul_boxCoord hε]
      rcases hu with ⟨-, e2⟩ | ⟨-, e2⟩
      · exact ⟨1, by rw [hlow1, hpy, e2, e0]⟩
      · exact ⟨0, by rw [hlow0, hpy, e2]⟩
    exact P.pos_inj y (d', s) hs
  · obtain ⟨y1, y2⟩ := y
    subst hy
    rw [hposd]
    split_ifs
    exacts [(hcen 0 (.inl rfl)).1, (hcen h (.inr rfl)).1]
  -- the edges leave along the strands
  let γ : Fin 4 → ℝ → E := fun s t => boxCoord c ε (P.arc (.inl (d', s)) t)
  have hγ0 : ∀ s, γ s 0 = Skein.modelPoint 0 0 (if (s : ℕ) % 2 = 0 then 0 else h) := fun s => by
    simp only [γ, P.arc_zero, hposd, boxCoord_add_smul hε]
  have htend : ∀ s, Tendsto (γ s) (𝓝[>] 0) (𝓝 (γ s 0)) := fun s => by
    have := (P.continuousOn_arc (.inl (d', s))) 0 (left_mem_Icc.2 zero_le_one)
    have h' := (continuous_boxCoord (c := c) (ε := ε)).continuousAt.comp_continuousWithinAt this
    exact h'.mono_left (nhdsWithin_Ioc_eq_nhdsGT (zero_lt_one (α := ℝ)) ▸
      nhdsWithin_mono _ Ioc_subset_Icc_self)
  have hcoord : ∀ s i, Tendsto (fun t => γ s t i) (𝓝[>] 0) (𝓝 (γ s 0 i)) := fun s i =>
    ((PiLp.continuous_apply 2 _ i).tendsto _).comp (htend s)
  have hseen : ∀ s, ∀ᶠ t in 𝓝[>] (0 : ℝ), IsSeenInSquare c ε (P.arc (.inl (d', s)) t) ∧
      γ s t ∈ Skein.crossingModel ∧ (γ s t 0 ≠ 0 ∨ γ s t 1 ≠ 0) := by
    intro s
    have e0 : γ s 0 0 = 0 := by simp [hγ0]
    have e1 : γ s 0 1 = 0 := by simp [hγ0]
    filter_upwards [(hcoord s 0).abs.eventually (eventually_lt_nhds
      (show |γ s 0 0| < 1 by simp [e0])), (hcoord s 1).abs.eventually (eventually_lt_nhds
      (show |γ s 0 1| < 1 by simp [e1])), Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with t a0 a1 ht
    have := hF.mem_arm ⟨a0, a1⟩ (hAF (P.arc_mem (Ioo_subset_Icc_self ht)))
      (P.arc_notMem _ t ht)
    exact ⟨⟨a0, a1⟩, this.1.1, this.2⟩
  have hstraight : ∀ (s : Fin 4) (i : Fin 3), (i = if (s : ℕ) % 2 = 0 then 0 else 1) →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), γ s t i = 0 := by
    intro s i hi
    have h2 := hcoord s 2
    have hb : Tendsto (fun t => Skein.bend (γ s t 0 ^ 2)) (𝓝[>] 0) (𝓝 h) := by
      have := ((Skein.continuous_bend.comp (continuous_pow 2)).tendsto (γ s 0 0)).comp (hcoord s 0)
      simpa [hγ0, hh, Function.comp_def] using this
    rw [hγ0] at h2
    by_cases hs : (s : ℕ) % 2 = 0
    · rw [if_pos hs, Skein.modelPoint_two] at h2
      rw [if_pos hs] at hi
      subst hi
      filter_upwards [hseen s, h2.eventually (eventually_lt_nhds (half_pos hpos)),
        hb.eventually (eventually_gt_nhds (half_lt_self hpos))] with t ht a b
      rcases Skein.crossing_cases ht.2.1 ht.2.2 with ⟨-, e, -⟩ | ⟨e, -, -⟩
      exacts [absurd (e ▸ a) (not_lt.2 b.le), e]
    · rw [if_neg hs, Skein.modelPoint_two] at h2
      rw [if_neg hs] at hi
      subst hi
      filter_upwards [hseen s, h2.eventually (eventually_gt_nhds (half_lt_self hpos))] with t ht a
      rcases Skein.crossing_cases ht.2.1 ht.2.2 with ⟨e, -, -⟩ | ⟨-, e, -⟩
      exacts [e, absurd (e ▸ a) (not_lt.2 (half_pos hpos).le)]
  -- their directions
  have hderiv : ∀ s, ∃ ρ : ℝ, 0 < ρ ∧ ∀ i : Fin 3,
      HasDerivWithinAt (fun t => γ s t i) (ρ * P.vel (d', s) i) (Ici 0) 0 := by
    intro s
    obtain ⟨r, hr, hd⟩ := P.germ (d', s)
    refine ⟨ε⁻¹ * r, mul_pos (inv_pos.2 hF.scale_pos) hr, fun i => ?_⟩
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt 0 hd
    have h2 := (h1.sub_const (c i)).const_mul ε⁻¹
    simp only [γ, boxCoord_apply]
    simpa [Function.comp_def, mul_assoc] using h2
  have hvel : ∀ (s : Fin 4) (i : Fin 3), (i = if (s : ℕ) % 2 = 0 then 0 else 1) →
      P.vel (d', s) i = 0 := by
    intro s i hi
    obtain ⟨ρ, hρ, hd⟩ := hderiv s
    have := eq_zero_of_eventually_eq (hd i) (a := 0) (by
      rw [hγ0]; subst hi; by_cases hs : (s : ℕ) % 2 = 0 <;> simp [hs]) (hstraight s i hi)
    exact (mul_eq_zero.1 this).resolve_left hρ.ne'
  obtain ⟨hne, hpair⟩ := Skein.smoothingSide_eq_iff β (v := fun s => P.vel (d', s)) (hvel 0 0 rfl)
    (hvel 1 1 rfl) (hvel 2 0 rfl) (hvel 3 1 rfl) (P.cross_pos d')
  refine ⟨fun s => Skein.smoothingSide β (P.vel (d', s)), fun s => Skein.smoothingSide_eq β _,
    hpair, fun s => ?_⟩
  obtain ⟨ρ, hρ, hd⟩ := hderiv s
  have hside : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      Skein.smoothingSide β (γ s t) = Skein.smoothingSide β (P.vel (d', s)) := by
    have hd' := (hd 0).sub ((hd 1).const_mul (Skein.smoothingFlip β))
    have hne' : ρ * P.vel (d', s) 0 - Skein.smoothingFlip β * (ρ * P.vel (d', s) 1) ≠ 0 := by
      rw [show ρ * P.vel (d', s) 0 - Skein.smoothingFlip β * (ρ * P.vel (d', s) 1) =
        ρ * (P.vel (d', s) 0 - Skein.smoothingFlip β * P.vel (d', s) 1) by ring]
      exact mul_ne_zero hρ.ne' (hne s)
    filter_upwards [eventually_pos_iff hd' (by simp [hγ0]) hne'] with t ht
    simp only [Skein.smoothingSide]
    refine if_congr (ht.trans ?_) rfl rfl
    rw [show ρ * P.vel (d', s) 0 - Skein.smoothingFlip β * (ρ * P.vel (d', s) 1) =
      ρ * (P.vel (d', s) 0 - Skein.smoothingFlip β * P.vel (d', s) 1) by ring,
      mul_pos_iff_of_pos_left hρ]
  have hlim := Skein.tendsto_smoothingPush (β := β) (γ := γ s) hside
    (by simpa [hγ0] using hcoord s 0) (by simpa [hγ0] using hcoord s 1)
  refine ((hlim.const_smul ε).const_add c).congr' ?_
  filter_upwards [hseen s] with t ht
  rw [squareSmoothing, if_pos ht.1]

end IsModelSquare

namespace VirtualTangleDiagram

open Tangle UnorientedVirtualTangleDiagram

variable {n m : ℕ} {D : VirtualTangleDiagram (n + m)} {X : Tangle n m} {K : Set E} {p : E} {ε : ℝ}

/-- **The code of a tangle smoothed in a box.** If a tangle is the crossing in a straight box over
whose square none of its other points is seen, its code has a crossing such that the code of each
tangle that is a smoothing in the box and the same outside is the code smoothed there. -/
theorem IsProjectionOf.exists_isSmoothedAt (hD : D.IsProjectionOf X) (hε : 0 < ε)
    (hX : X.image = K ∪ slabBoxPoint p ε '' (Skein.crossingModel ∩ Skein.modelBox))
    (hK : ∀ x ∈ K, ε ≤ |x 0 - p 0| ∨ ε ≤ |x 2 - p 2|) :
    ∃ d : Fin D.numCrossings, ∀ (β : Bool) {Y : Tangle n m}
      {U : VirtualTangleDiagram (n + m)}, U.IsProjectionOf Y →
      Y.image = K ∪ slabBoxPoint p ε '' (Skein.smoothingModelOf β ∩ Skein.modelBox) →
      ∃ G : UnorientedVirtualTangleDiagram (n + m), G.IsIso U.toUnorientedVirtualTangleDiagram ∧
        ∃ e, D.toUnorientedVirtualTangleDiagram.IsSmoothedAt d β G e := by
  classical
  obtain ⟨hF, hXout⟩ := Tangle.isModelSquare_of_image hε hX hK
  set c := frontToVertical p
  set F := X.frontImage
  obtain ⟨A₀, P, f₀, hP, hf₀, hA₀, hP0⟩ := hD.exists_picture
  have hAF : A₀ ⊆ F := subset_union_left.trans hA₀.subset
  have hdA : branchPoints F ⊆ A₀ := fun q hq => (hA₀.superset hq.1).resolve_right fun h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (hf₀.disjoint_dbl i) hi hq
  -- the standard boundary points are not seen in the square
  have hends : ∀ i, ¬ IsSeenInSquare c ε (P.pos (.inr i)) := by
    intro i hs
    have hlev : ∀ r : ℝ, |r| < 1 → c 1 + ε * r ∈ Icc (0 : ℝ) 1 := fun r hr => by
      have := X.frontImage_level (hF.add_smul_mem (u := Skein.modelPoint 0 r 0)
        ⟨.inr ⟨rfl, rfl⟩, Skein.modelPoint_mem_modelBox.2 ⟨by simp, hr, by simp⟩⟩)
      simpa using this
    set q := P.pos (.inr i) with hq
    set r := boxCoord c ε q 1 with hr
    have he : q 1 = c 1 + ε * r := by
      rw [hr, boxCoord_apply, mul_inv_cancel_left₀ hε.ne']; ring
    obtain ⟨hr1, hr2⟩ := abs_lt.1 hs.2
    have l1 := hlev ((r - 1) / 2) (abs_lt.2 ⟨by linarith, by linarith⟩)
    have l2 := hlev ((r + 1) / 2) (abs_lt.2 ⟨by linarith, by linarith⟩)
    have hq01 : q 1 = 0 ∨ q 1 = 1 := by
      rw [hq, hP0]
      rcases (stripBoundaryEquiv n m).symm i with a | a
      exacts [.inl (by simp [tangleBoundaryPoint]), .inr (by simp [tangleBoundaryPoint])]
    rcases hq01 with e | e <;> rw [e] at he
    · nlinarith [l1.1, mul_pos hε (show 0 < 1 + r by linarith)]
    · nlinarith [l2.2, mul_pos hε (show 0 < 1 - r by linarith),
        mul_pos hε (show 0 < 1 + r by linarith)]
  obtain ⟨d, hseen, hdir⟩ := hF.exists_crossing hP hAF hdA
  refine ⟨d, fun β Y U hU hY => ?_⟩
  obtain ⟨hG, hYout⟩ := Tangle.isModelSquare_of_image hε hY hK
  set G := Y.frontImage
  have hout : ∀ q, ¬ IsSeenInSquare c ε q → (q ∈ F ↔ q ∈ G) := fun q hq =>
    (hXout q hq).trans (hYout q hq).symm
  obtain ⟨side, hσ, hpair, hlim⟩ := hdir β
  obtain ⟨A, R, g, hR, hg, hA, hR0⟩ := hU.exists_picture
  let DU := D.toUnorientedVirtualTangleDiagram
  let wire : DU.Place → DU.Place := DU.slotWire d β
  let Ψ : E → E := squareSmoothing β c ε
  -- the edges pushed onto the smoothing
  let start : DU.Place → E := fun x =>
    match x with
    | .inl y => if y.1 = d then c + ε • Skein.smoothingMiddle β (side y.2) else P.pos (.inl y)
    | .inr i => P.pos (.inr i)
  have hcases : ∀ x : DU.Place, (∃ s, x = .inl (d, s)) ∨
      (¬ IsSeenInSquare c ε (P.pos x) ∧ start x = P.pos x ∧ wire x = x) := by
    rintro (⟨e, s⟩ | i)
    · by_cases he : e = d
      · exact .inl ⟨s, he ▸ rfl⟩
      · exact .inr ⟨fun h => he ((hseen (e, s)).1 h), if_neg he,
          by simp [wire, slotWire, he]⟩
    · exact .inr ⟨hends i, rfl, rfl⟩
  have hstartd : ∀ s, start (.inl (d, s)) = c + ε • Skein.smoothingMiddle β (side s) := fun s =>
    if_pos rfl
  have hwired : ∀ s, wire (.inl (d, s)) = .inl (d, smoothSlot β s) := fun s => by
    simp [wire, slotWire]
  let arc : DU.Place → ℝ → E := fun x t =>
    if t = 0 then start x else if t = 1 then start (DU.edge x) else Ψ (P.arc x t)
  have harc0 : ∀ x, arc x 0 = start x := fun x => if_pos rfl
  have harc1 : ∀ x, arc x 1 = start (DU.edge x) := fun x => by simp [arc]
  have harcI : ∀ x, ∀ t ∈ Ioo (0 : ℝ) 1, arc x t = Ψ (P.arc x t) := fun x t ht => by
    simp [arc, ht.1.ne', ht.2.ne]
  have hin : ∀ x, ∀ t ∈ Ioo (0 : ℝ) 1, P.arc x t ∈ F ∧ P.arc x t ∉ branchPoints F := fun x t ht =>
    ⟨hAF (P.arc_mem (Ioo_subset_Icc_self ht)), P.arc_notMem x t ht⟩
  have hΨmem := fun q hq hd => hF.squareSmoothing_mem hG hout (q := q) hq hd
  have hdbl := hG.branchPoints_eq hout
  have hfix : ∀ q, ¬ IsSeenInSquare c ε q → Ψ q = q := fun q hq => if_neg hq
  -- a pushed point is not a start
  have hΨstart : ∀ q ∈ F, q ∉ branchPoints F → ∀ x, Ψ q = start x →
      q = P.pos x ∧ ∀ s, x ≠ .inl (d, s) := by
    intro q hq hd x e
    rcases hcases x with ⟨s, rfl⟩ | ⟨hs, hx, -⟩
    · exact absurd (e.trans (hstartd s)) (hF.squareSmoothing_ne_middle hq hd (hσ s))
    · rw [hx] at e
      refine ⟨?_, fun s h => hs (h ▸ (hseen (d, s)).2 rfl)⟩
      rwa [hfix q fun h => hs (e ▸ (hF.isSeenInSquare_squareSmoothing hq hd).2 h)] at e
  have hcont0 : ∀ x, Tendsto (fun t => Ψ (P.arc x t)) (𝓝[>] 0) (𝓝 (start x)) := by
    intro x
    rcases hcases x with ⟨s, rfl⟩ | ⟨hs, hx, -⟩
    · rw [hstartd]
      exact hlim s
    · have h1 : Tendsto (P.arc x) (𝓝[>] 0) (𝓝 (P.pos x)) := by
        rw [← P.arc_zero x]
        exact ((P.continuousOn_arc x) 0 (left_mem_Icc.2 zero_le_one)).mono_left
          (nhdsWithin_Ioc_eq_nhdsGT (zero_lt_one (α := ℝ)) ▸
            nhdsWithin_mono _ Ioc_subset_Icc_self)
      rw [hx]
      refine h1.congr' ?_
      filter_upwards [h1.eventually (hF.eventually_squareSmoothing_eq_self (β := β) hs),
        Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with t ht ht'
      exact (ht (hin x t ht').1).symm
  have harc_edge : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, arc (DU.edge x) t = arc x (1 - t) := by
    intro x t ht
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
    · rw [sub_zero, harc0, harc1]
    · rw [sub_self, harc1, harc0, DU.edge_edge]
    · rw [harcI _ t h, harcI _ _ ⟨by linarith [h.2], by linarith [h.1]⟩, P.arc_edge x t ht]
  have hcontarc : ∀ x, ContinuousOn (arc x) (Icc 0 1) := by
    intro x t ht
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
    · refine (continuousWithinAt_Ioi_iff_Ici.1 ?_).mono Icc_subset_Ici_self
      rw [ContinuousWithinAt, harc0]
      refine (hcont0 x).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with t ht'
      rw [harcI x t ht']
    · refine (continuousWithinAt_Iio_iff_Iic.1 ?_).mono Icc_subset_Iic_self
      have h1 : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds ?_, ?_⟩
        · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_id (x := 𝓝 (1 : ℝ)))
        · filter_upwards [self_mem_nhdsWithin] with t (ht' : t < 1)
          exact sub_pos.2 ht'
      rw [ContinuousWithinAt, harc1]
      refine ((hcont0 (DU.edge x)).comp h1).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with t ht'
      simp only [Function.comp]
      rw [P.arc_edge x _ ⟨by linarith [ht'.2], by linarith [ht'.1]⟩, sub_sub_cancel, harcI x t ht']
    · refine ContinuousAt.continuousWithinAt ?_
      have h1 : ContinuousWithinAt (P.arc x) (Ioo 0 1) t :=
        (P.continuousOn_arc x t ht).mono Ioo_subset_Icc_self
      have h2 := (hF.continuousWithinAt_squareSmoothing (β := β) (hin x t h).1 (hin x t h).2).comp
        h1 fun u hu => (hin x u hu).1
      exact ((h2.congr (fun u hu => harcI x u hu) (harcI x t h)).continuousAt
        (Ioo_mem_nhds h.1 h.2))
  have hnet : IsArcNet DU.edge wire arc (branchPoints G) := by
    refine
    { edge_edge := DU.edge_edge
      arc_edge := harc_edge
      continuousOn_arc := hcontarc
      zero_wire := fun x => ?_
      notMem_start := fun x y t ht e => ?_
      notMem_dbl := fun x t ht => ?_
      wire_eq_self := fun x hx => ?_
      eq_start := fun x y e hd => ?_
      disjoint := fun x y hne => ?_ }
    · rw [harc0, harc0]
      rcases hcases x with ⟨s, rfl⟩ | ⟨-, -, hx⟩
      · rw [hwired, hstartd, hstartd, (hpair s _).2 (.inr rfl)]
      · rw [hx]
    · rw [harcI x t ht, harc0] at e
      have := hΨstart _ (hin x t ht).1 (hin x t ht).2 y e
      rcases y with y | i
      exacts [P.arc_notMem x t ht (this.1 ▸ P.pos_mem y), hP.notMem_end x i t ht this.1]
    · rw [harcI x t ht]
      exact (hΨmem _ (hin x t ht).1 (hin x t ht).2).2
    · rw [harc0] at hx
      rcases hcases x with ⟨s, rfl⟩ | ⟨-, -, h⟩
      · rw [hstartd] at hx
        exact absurd (isSeenInSquare_add_smul hε.ne'
          (Skein.smoothingMiddle_mem_modelBox β (hσ s))) (hdbl.subset hx).2
      · exact h
    · rw [harc0, harc0] at e
      rw [harc0] at hd
      rcases hcases x with ⟨s, rfl⟩ | ⟨hs, hx, -⟩ <;> rcases hcases y with ⟨s', rfl⟩ | ⟨hs', hy, -⟩
      · rw [hstartd, hstartd] at e
        have := Skein.smoothingStrand_inj (hσ s) (hσ s')
          (smul_right_injective E hε.ne' (add_left_cancel e))
        rcases (hpair s s').1 this.1 with h | h
        exacts [.inl (h ▸ rfl), .inr (by rw [hwired, h])]
      · rw [hstartd, hy] at e
        exact absurd (e ▸ isSeenInSquare_add_smul hε.ne'
          (Skein.smoothingMiddle_mem_modelBox β (hσ s))) hs'
      · rw [hstartd, hx] at e
        exact absurd (e ▸ isSeenInSquare_add_smul hε.ne'
          (Skein.smoothingMiddle_mem_modelBox β (hσ s'))) hs
      · rw [hx, hy] at e
        rw [hx, hdbl] at hd
        rcases x with z | i
        · exact absurd ⟨P.pos_mem z, hs⟩ hd
        rcases y with z | i'
        exacts [absurd (e ▸ P.pos_mem z) (P.end_notMem i),
          .inl (congrArg Sum.inr (hP.end_injective e.symm))]
    · obtain ⟨q, ⟨s, hs, hsq⟩, t, ht, htq⟩ := hne
      rw [← htq, harcI x s hs, harcI y t ht] at hsq
      exact hP.disjoint x y ⟨_, ⟨s, hs, rfl⟩, t, ht, (hF.squareSmoothing_injOn (hin x s hs).1
        (hin x s hs).2 (hin y t ht).1 (hin y t ht).2 hsq).symm⟩
  -- the crossings outside the square
  let eN : Fin (Fintype.card {e // e ≠ d}) ≃ {e // e ≠ d} := (Fintype.equivFin _).symm
  let slot : Fin (Fintype.card {e // e ≠ d}) × Fin 4 → DU.Place := fun y => .inl ((eN y.1).1, y.2)
  have hkept : ∀ x, wire x = x ↔ x ∈ range slot ∪ range (Sum.inr : Fin (n + m) → DU.Place) := by
    intro x
    refine ⟨fun h => ?_, ?_⟩
    · rcases x with ⟨e, s⟩ | i
      · by_cases he : e = d
        · subst he
          rw [hwired, Sum.inl.injEq, Prod.ext_iff] at h
          exfalso
          revert h
          cases β <;> fin_cases s <;> simp [smoothSlot, Fin.ext_iff]
        · exact .inl ⟨(eN.symm ⟨e, he⟩, s), by simp [slot]⟩
      · exact .inr ⟨i, rfl⟩
    · rintro (⟨⟨e, s⟩, rfl⟩ | ⟨i, rfl⟩)
      · simp [slot, wire, slotWire, (eN e).2]
      · rfl
  have hslot : ∀ y, ¬ IsSeenInSquare c ε (P.pos (slot y)) ∧ arc (slot y) 0 = P.pos (slot y) :=
    fun y => ⟨fun h => (eN y.1).2 ((hseen _).1 h), (harc0 _).trans (if_neg (eN y.1).2)⟩
  have hgerm : ∀ y, ∃ r : ℝ, 0 < r ∧
      HasDerivWithinAt (arc (slot y)) (r • P.vel ((eN y.1).1, y.2)) (Ici 0) 0 := by
    intro y
    obtain ⟨r, hr, hd⟩ := P.germ ((eN y.1).1, y.2)
    refine ⟨r, hr, hd.congr_of_eventuallyEq ?_ ((hslot y).2.trans (P.arc_zero _).symm)⟩
    rw [← Ioi_insert, nhdsWithin_insert]
    refine eventually_sup.2 ⟨by simp [(hslot y).2, P.arc_zero, slot], ?_⟩
    have h1 : Tendsto (P.arc (slot y)) (𝓝[>] 0) (𝓝 (P.pos (slot y))) := by
      rw [← P.arc_zero]
      exact hd.continuousWithinAt.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    filter_upwards [h1.eventually (hF.eventually_squareSmoothing_eq_self (β := β) (hslot y).1),
      Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with t ht ht'
    exact (harcI (slot y) t ht').trans (ht (hin (slot y) t ht').1)
  have hslotdbl : ∀ y, arc (slot y) 0 ∈ branchPoints G := fun y => by
    rw [(hslot y).2, hdbl]
    exact ⟨P.pos_mem _, (hslot y).1⟩
  have hslotA : ∀ y, arc (slot y) 0 ∈ A := fun y => (hA.superset (hslotdbl y).1).resolve_right
    fun h => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (hg.disjoint_dbl i) hi (hslotdbl y)
  obtain ⟨κ, hκ⟩ : ∃ κ : Fin (Fintype.card {e // e ≠ d}) ≃ Fin U.numCrossings,
      ∀ c s, R.pos (.inl (κ c, s)) = arc (slot (c, s)) 0 := by
    refine hR.exists_equiv_points (p := fun y => arc (slot y) 0) (fun c s => ?_)
      (fun y => ⟨hslotA y, hslotdbl y⟩) (fun c => ?_) (fun c => ?_) (fun x y e => ?_)
      fun q hq hd => ?_
    all_goals simp only [(hslot _).2] at *
    · exact P.pos_add_two _ s
    · exact P.shadow_eq _
    · exact P.height_lt _
    · exact eN.injective (Subtype.ext (P.pos_inj ((eN x.1).1, x.2) ((eN y.1).1, y.2) e))
    · obtain ⟨hq0, hqs⟩ := hdbl.subset hd
      obtain ⟨⟨e, s⟩, he⟩ := P.exists_pos_of_mem (hdA hq0) hq0
      have hed : e ≠ d := fun h => hqs (he ▸ (hseen (e, s)).2 h)
      exact ⟨(eN.symm ⟨e, hed⟩, s), by simp [slot, he]⟩
  have hend : ∀ i, R.pos (.inr i) = arc (Sum.inr i) 0 := fun i =>
    ((hR0 i).trans (hP0 i).symm).trans (harc0 (.inr i)).symm
  -- the circles beside
  set V : Set E := ⋃ x, arc x '' Icc (0 : ℝ) 1 with hV
  have hstartV : ∀ x, start x ∈ V := fun x =>
    mem_iUnion.2 ⟨x, 0, left_mem_Icc.2 zero_le_one, harc0 x⟩
  let free : Fin D.numFreeCircles → Set E := fun i => Ψ '' f₀ i
  have hfF : ∀ i, f₀ i ⊆ F := fun i q hq => hA₀.subset (.inr (mem_iUnion.2 ⟨i, hq⟩))
  have hfd : ∀ i, ∀ q ∈ f₀ i, q ∉ branchPoints F := fun i q hq =>
    disjoint_left.1 (hf₀.disjoint_dbl i) hq
  have hfc : ∀ i, ContinuousOn Ψ (f₀ i) := fun i q hq =>
    (hF.continuousWithinAt_squareSmoothing (hfF i hq) (hfd i q hq)).mono (hfF i)
  have hfree : IsLoopFamily V (branchPoints G) free := by
    refine ⟨fun i => (hf₀.isConnected i).image _ (hfc i), fun i => ?_, fun i j hij => ?_,
      fun i => ?_, fun i => ?_⟩
    · exact ((X.isCompact_frontImage.of_isClosed_subset (hf₀.isClosed i) (hfF i)
        ).image_of_continuousOn (hfc i)).isClosed
    · refine disjoint_left.2 ?_
      rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', e⟩
      exact disjoint_left.1 (hf₀.disjoint hij) hq (hF.squareSmoothing_injOn (hfF j hq')
        (hfd j q' hq') (hfF i hq) (hfd i q hq) e ▸ hq')
    · refine disjoint_left.2 ?_
      rintro _ ⟨q, hq, rfl⟩ hqV
      obtain ⟨x, t, ht, e⟩ := mem_iUnion.1 hqV
      have hnot : ∀ z, Ψ q ≠ start z := fun z h => disjoint_left.1 (hf₀.disjoint_picture i) hq
        ((hΨstart q (hfF i hq) (hfd i q hq) z h).1 ▸ P.pos_mem_carrier z)
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
      · exact hnot x ((harc0 x).symm.trans e).symm
      · exact hnot _ ((harc1 x).symm.trans e).symm
      · rw [harcI x t h] at e
        have := hF.squareSmoothing_injOn (hin x t h).1 (hin x t h).2 (hfF i hq) (hfd i q hq) e
        exact disjoint_left.1 (hf₀.disjoint_picture i) hq
          (this ▸ P.arc_mem (Ioo_subset_Icc_self h))
    · refine disjoint_left.2 ?_
      rintro _ ⟨q, hq, rfl⟩ hd
      exact (hΨmem q (hfF i hq) (hfd i q hq)).2 hd
  have htotal : A ∪ ⋃ i, g i = V ∪ ⋃ i, free i := by
    rw [hA]
    refine subset_antisymm (fun q hq => ?_) (union_subset ?_ ?_)
    · rcases hF.exists_of_mem hG hout hq with ⟨σ, hσ', rfl⟩ | hd | ⟨v, hv, hvd, rfl⟩
      · obtain ⟨s, rfl⟩ : ∃ s, side s = σ := by
          have hne : side 0 ≠ side 2 := fun h => by
            rcases (hpair 0 2).1 h with h' | h' <;> revert h' <;> cases β <;>
              simp [smoothSlot]
          rcases hσ 0 with e | e <;> rcases hσ 2 with e' | e' <;> rcases hσ' with rfl | rfl
          all_goals first | exact ⟨_, e⟩ | exact ⟨_, e'⟩ | exact absurd (e.trans e'.symm) hne
        exact .inl (hstartd s ▸ hstartV (.inl (d, s)))
      · obtain ⟨hd0, hds⟩ := hdbl.subset hd
        obtain ⟨⟨e, s⟩, he⟩ := P.exists_pos_of_mem (hdA hd0) hd0
        have hed : e ≠ d := fun h => hds (he ▸ (hseen (e, s)).2 h)
        exact .inl
          ((show start (.inl (e, s)) = q from (if_neg hed).trans he) ▸ hstartV (.inl (e, s)))
      · rcases hA₀.superset hv with hv' | hv'
        · obtain ⟨x, t, ht, rfl⟩ := (P.cover v).1 hv'
          have key : ∀ z, P.pos z = P.arc x t → Ψ (P.arc x t) ∈ V := fun z hz => by
            rcases z with y | i
            · exact absurd (hz ▸ P.pos_mem y) hvd
            · rw [← hz, hfix _ (hends i)]
              exact hstartV (.inr i)
          rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
          · exact .inl (key x (P.arc_zero x).symm)
          · exact .inl (key _ (P.arc_one x).symm)
          · exact .inl (mem_iUnion.2 ⟨x, t, ht, harcI x t h⟩)
        · obtain ⟨i, hi⟩ := mem_iUnion.1 hv'
          exact .inr (mem_iUnion.2 ⟨i, v, hi, rfl⟩)
    · have hstartG : ∀ x, start x ∈ G := fun x => by
        rcases hcases x with ⟨s, rfl⟩ | ⟨hs, hx, -⟩
        · rw [hstartd]
          have hm := Skein.smoothingStrand_mem (β := β) (hσ s) (show |(0 : ℝ)| < 1 by simp)
          exact (hG.mem_iff _ (isSeenInSquare_add_smul hε.ne' hm.2)).2
            (by rw [boxCoord_add_smul hε.ne']; exact hm)
        · exact hx ▸ (hout _ hs).1 (hAF (P.pos_mem_carrier x))
      refine iUnion_subset fun x => ?_
      rintro _ ⟨t, ht, rfl⟩
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
      · exact harc0 x ▸ hstartG x
      · exact harc1 x ▸ hstartG _
      · exact harcI x t h ▸ (hΨmem _ (hin x t h).1 (hin x t h).2).1
    · refine iUnion_subset fun i => ?_
      rintro _ ⟨q, hq, rfl⟩
      exact (hΨmem q (hfF i hq) (hfd i q hq)).1
  obtain ⟨Z, hZ, e, hedge, hnum⟩ := hnet.exists_isIso (o := Sum.inr)
    (vel := fun y => P.vel ((eN y.1).1, y.2)) hkept hgerm (fun c s => P.cross_pos _ s) R hg κ hκ
    hend hfree htotal
  refine ⟨Z, hZ, eN.symm.trans e, fun z => ?_, hnum⟩
  have hplace : ∀ z, smoothPlace (eN.symm.trans e) z =
      Sum.elim (fun y => slot (e.symm y.1, y.2)) Sum.inr z := by
    rintro (y | i) <;> rfl
  rw [hplace, hplace]
  exact hedge z

end VirtualTangleDiagram

end Canon
