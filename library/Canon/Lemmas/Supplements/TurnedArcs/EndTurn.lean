/-
A relative framed link turned by a half turn near one of its framed points.
-/
import Canon.Lemmas.Supplements.TurnedArcs.Compose
import Canon.Lemmas.Supplements.TurnedArcs.Families
import Canon.Lemmas.Supplements.TurnedArcs.Flip
import Canon.Lemmas.Supplements.TurnedArcs.HalfTurn
import Canon.Lemmas.Supplements.TurnedArcs.ReverseEnd
import Canon.Lemmas.Skein.Relative.EndNormal.JunctionFamily
import Canon.Lemmas.Skein.Relative.EndNormal.Surgery

/-!
# A half turn near a framed point

A relative framed link is turned by a half turn near one of its framed points.  The result is a
relative framed link for this framed point run through backwards.  For links which agree near the
framed point the same piece can be taken out and the same half turn put in.

## Main results

* `Supplements.TurnedArcs.exists_endTurn_of_eq`: a half turn near a framed point, for all links at
  once whose rectangles agree there.
* `Supplements.TurnedArcs.exists_endTurn`: the same for all links at once which agree there.
-/

open scoped Manifold ContDiff Topology
open Set Skein KRel

noncomputable section

namespace Supplements.TurnedArcs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {N : Set W} {k n m : ℕ} {ζ : Fin k → ℝ → W}
  {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

/-- **A half turn near a framed point, for rectangles which agree there.**  Let the first end of the
rectangle `a j` of a relative framed link be the framed point `ζ i`, and let its part up to the
depth `r` lie in the open set `U`.  There is a subset `T` of `U` such that every relative framed
link with a rectangle which is `a j` up to the depth `r`, and with no further points in `U`, becomes
a relative framed link for the framed point `ζ i` run through backwards when this part of the
rectangle is replaced by `T`.  The old rectangles turned by a half turn more than the new ones have
the same class. -/
theorem exists_endTurn_of_eq (o : Manifold.Orientation I W) (hE : Module.finrank ℝ E = 3)
    (h : IsRelLinkParam I N ζ b a) {i : Fin k} {j : Fin m}
    (hj : ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a j) false (0, t) = ζ i t) {r : ℝ} (hr : 0 < r)
    (hr2 : r ≤ 1 / 2) {U : Set W} (hU : IsOpen U)
    (haU : ∀ q ∈ Icc (0 : ℝ) r ×ˢ Icc (-1 : ℝ) 1, a j q ∈ U) (ξ : Fin k → ℝ → W) (R : Type*)
    [CommRing R] (A : Rˣ) :
    ∃ T ⊆ U, ∀ {n' m' : ℕ} {b' : Fin n' → ℝ × ℝ → W} {a' : Fin m' → ℝ × ℝ → W} {j' : Fin m'},
      IsRelLinkParam I N ζ b' a' → (∀ q ∈ Icc (0 : ℝ) r ×ˢ Icc (-1 : ℝ) 1, a' j' q = a j q) →
      (bandSet b' ∪ arcSet a') ∩ U ⊆ bandSet b ∪ arcSet a →
      ∃ B : ℝ × ℝ → W, IsRelLinkParam I N (Function.update ζ i fun t => ζ i (-t)) b'
          (Function.update a' j' B) ∧
        bandSet b' ∪ arcSet (Function.update a' j' B) =
          ((bandSet b' ∪ arcSet a') \ a j '' (Icc (0 : ℝ) r ×ˢ Icc (-1 : ℝ) 1)) ∪ T ∧
        (∀ q, r < q.1 → B q = a' j' q) ∧
        ∀ (z : ℤ) (x : Directed.RelSkeinModule o N ξ R A),
          IsTurned o N ξ R A b' (Function.update a' j' B) z x →
            IsTurned o N ξ R A b' a' (z + 1) x := by
  classical
  obtain ⟨D, θ, w, η₁, η₂, hD, hθ, hw, hη₁, hη₁₂, hη₂, hl, hrr, hw01, hpos, hg⟩ :=
    exists_halfTurn o hE h j hr (by linarith) hU haU
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ × ℝ → W, ∀ q, g q = turnRect D θ (a j) (q.1, w q.1 * q.2) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨hgimm, hginj, hgbd⟩ := hg g hgdef
  have hsub : Icc (0 : ℝ) r ×ˢ Icc (-1 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    rect_subset_of_le (by linarith)
  -- the flip across the band
  have hflip : ∀ q ∈ Icc (0 : ℝ) r ×ˢ Icc (-1 : ℝ) 1,
      (q.1, -q.2) ∈ Icc (0 : ℝ) r ×ˢ Icc (-1 : ℝ) 1 := fun q hq =>
    ⟨hq.1, by linarith [hq.2.2], by linarith [hq.2.1]⟩
  have hgl : ∀ q : ℝ × ℝ, q.1 ≤ η₁ → g q = a j (q.1, -q.2) := fun q hq => by
    simp [hgdef, turnRect, hl q.1 hq, hD.zero]
  have hgr : ∀ q : ℝ × ℝ, η₂ ≤ q.1 → g q = a j q := fun q hq => by
    simp [hgdef, turnRect, hrr q.1 hq, hD.zero]
  have hgs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ g (Icc (0 : ℝ) r ×ˢ Icc (-1 : ℝ) 1) := by
    have h1 := contMDiffOn_turnRect (D := fun _ => D) (θ := fun _ => θ) (a := fun _ => a j)
      (hD.contMDiff.comp contMDiff_snd) (hθ.comp contDiff_snd)
      ((h.2.2.1 j).comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2)
    have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((0, q.1, w q.1 * q.2) : ℝ × ℝ × ℝ) :=
      contDiff_const.prodMk (contDiff_fst.prodMk ((hw.comp contDiff_fst).mul contDiff_snd))
    refine (h1.comp h2.contMDiff.contMDiffOn fun q hq => ⟨mem_univ _, (hsub hq).1, ?_⟩).congr
      fun q _ => hgdef q
    refine abs_le.1 ?_
    rw [abs_mul, abs_of_pos (hw01 q.1).1]
    exact mul_le_one₀ (hw01 q.1).2 (abs_nonneg _) (abs_le.2 hq.2)
  refine ⟨g '' (Icc (0 : ℝ) r ×ˢ Icc (-1 : ℝ) 1), ?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact (hgbd q hq).2.1
  intro n' m' b' a' j' h' heq hL
  let X : ℝ × ℝ → W := fun q => g (q.1, -q.2)
  have hfl : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((q.1, -q.2) : ℝ × ℝ) :=
    contDiff_fst.prodMk contDiff_snd.neg
  have hgerm : ∀ q ∈ Icc (0 : ℝ) r ×ˢ Icc (-1 : ℝ) 1, endGerm (a' j') false q = a j (q.1, -q.2) :=
    fun q hq => heq _ (hflip q hq)
  have himage : endGerm (a' j') false '' (Icc (0 : ℝ) r ×ˢ Icc (-1 : ℝ) 1) =
      a j '' (Icc (0 : ℝ) r ×ˢ Icc (-1 : ℝ) 1) := by
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨_, hflip q hq, (hgerm q hq).symm⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨_, hflip q hq, by rw [hgerm _ (hflip q hq), neg_neg]⟩
  have hX : IsRelLinkParam I N (Function.update ζ i fun t => ζ i (-t)) b'
      (Function.update a' j' (replaceEnd (a' j') false r X)) := by
    refine isRelLinkParam_update_replaceEnd_reverse h' j' false hr.le hη₂ (by linarith)
      (hgs.comp hfl.contMDiff.contMDiffOn hflip) (fun q hq => ?_) (fun t ht => ?_) (fun q hq => ?_)
      (fun q hq q' hq' hqq => ?_) (fun q hq => ?_) (fun q hq hqL => ?_) fun t ht => ?_
    · rw [hgerm q ⟨⟨by linarith [hq.1.1], hq.1.2⟩, hq.2⟩]
      exact hgr _ hq.1.1
    · rw [hgerm (0, -t) (hflip (0, t) ⟨⟨le_rfl, hr.le⟩, ht⟩)]
      exact hgl _ hη₁.le
    · refine KRel.injective_mfderivWithin_comp_of_within hgs
        ((uniqueDiffOn_Icc hr).prod (uniqueDiffOn_Icc (by norm_num))) hflip hq
        ((hfl.differentiable (by simp)) q).differentiableWithinAt
        (injective_fderivWithin_endFlip false
          (((uniqueDiffOn_Icc hr).prod (uniqueDiffOn_Icc (by norm_num))) q hq))
        (hgimm _ (hflip q hq))
    · have h1 := hginj (hflip q hq) (hflip q' hq') hqq
      simp only [Prod.mk.injEq, neg_inj] at h1
      exact Prod.ext h1.1 h1.2
    · exact ⟨(hgbd _ (hflip q hq)).1, (hgbd _ (hflip q hq)).2.2.1⟩
    · rw [himage]
      exact (hgbd _ (hflip q hq)).2.2.2 (hL ⟨hqL, (hgbd _ (hflip q hq)).2.1⟩)
    · rw [hgerm _ ⟨⟨le_rfl, hr.le⟩, ht⟩]
      exact hj t ht
  refine ⟨replaceEnd (a' j') false r X, hX, ?_, fun q hq => ?_, fun z x hx => ?_⟩
  · rw [h'.bandSet_union_arcSet_update_replaceEnd j' false (by linarith) X, himage]
    congr 1
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨_, hflip q hq, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨_, hflip q hq, by simp [X]⟩
  · exact if_neg (not_le.2 hq)
  -- the new rectangle is the old one, turned and made narrower
  have hrect : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, replaceEnd (a' j') false r X p =
      turnRect D θ (a' j') (p.1, w p.1 * p.2) := by
    intro p hp
    rcases le_or_gt p.1 r with hpr | hpr
    · have h1 : replaceEnd (a' j') false r X p = g p := (if_pos hpr).trans (by simp [X, endFlip])
      have h2 : w p.1 * p.2 * Real.cos (θ p.1) ∈ Icc (-1 : ℝ) 1 := by
        refine mul_cos_mem (abs_le.1 ?_) _
        rw [abs_mul, abs_of_pos (hw01 p.1).1]
        exact mul_le_one₀ (hw01 p.1).2 (abs_nonneg _) (abs_le.2 hp.2)
      rw [h1, hgdef, turnRect, turnRect,
        heq (p.1, w p.1 * p.2 * Real.cos (θ p.1)) ⟨⟨hp.1.1, hpr⟩, h2⟩]
    · have h1 : replaceEnd (a' j') false r X p = a' j' p := if_neg (not_le.2 hpr)
      rw [h1]
      simp [turnRect, hrr p.1 (hη₂.trans hpr).le, hD.zero]
  have hm := min_le_right η₁ (1 / 4)
  have hm' := min_le_left η₁ (1 / 4)
  refine IsTurned.of_turn_update hE h' j' (lt_min hη₁ (by norm_num)) (hm.trans_lt (by norm_num)) hD
    hθ (fun s hs => by rw [(hl s (hs.trans hm')).1, (hl 0 hη₁.le).1])
    (fun s hs => by rw [(hrr s (by linarith)).1, (hrr 1 (by linarith)).1])
    (by simp [hl 0 hη₁.le]) (by simp [hrr 1 (by linarith)]) (fun s hs hs' => ?_)
    (by simp [hl 0 hη₁.le, hrr 1 (by linarith)]) hw (fun s _ => hw01 s)
    ⟨(hl 0 hη₁.le).2, (hrr 1 (by linarith)).2⟩ hrect hX hx
  have hs1 : η₁ ≤ s := by
    by_contra hc
    exact hs' (by simp [hl s (not_le.1 hc).le])
  have hs2 : s ≤ η₂ := by
    by_contra hc
    exact hs' (by simp [hrr s (not_le.1 hc).le])
  have hc : ∀ i : Fin 3, Continuous fun q : EuclideanSpace ℝ (Fin 3) => q i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
  refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq (hpos s ⟨hs1, hs2⟩) ?_
  filter_upwards [(hc 0).continuousAt.preimage_mem_nhds (Icc_mem_nhds (a := 0) (b := r)
    (by simp; linarith) (by simp; linarith)),
    (hc 1).continuousAt.preimage_mem_nhds (Icc_mem_nhds (a := -1) (b := 1) (by simp) (by simp))]
    with q h0 h1
  simp only [thicken, heq (q 0, q 1) ⟨h0, h1⟩]

/-- **A half turn near a framed point.**  Let `U` be an open set which contains the framed point
`ζ i`, and `(b, a)` a relative framed link.  There are subsets `C r` and `T r` of `U`, for small
`r > 0`, such that every relative framed link `(b', a')` which agrees with `(b, a)` in `U` becomes,
for small `r`, a relative framed link for the framed point `ζ i` run through backwards when `C r` is
taken out and `T r` is put in.  The rectangles `a'` change in `U` only, and turned by a half turn
more than the new rectangles they have the same class. -/
theorem exists_endTurn (o : Manifold.Orientation I W) (hE : Module.finrank ℝ E = 3)
    (hζ : IsFramedPoints I N ζ) (h : IsRelLinkParam I N ζ b a) (i : Fin k) {U : Set W}
    (hU : IsOpen U) (hUζ : ∀ t ∈ Icc (-1 : ℝ) 1, ζ i t ∈ U) (ξ : Fin k → ℝ → W) (R : Type*)
    [CommRing R] (A : Rˣ) :
    ∃ C T : ℝ → Set W, (∀ᶠ r in 𝓝[>] (0 : ℝ), C r ⊆ U ∧ T r ⊆ U) ∧
      ∀ {n' m' : ℕ} {b' : Fin n' → ℝ × ℝ → W} {a' : Fin m' → ℝ × ℝ → W},
        IsRelLinkParam I N ζ b' a' →
        (bandSet b' ∪ arcSet a') ∩ U = (bandSet b ∪ arcSet a) ∩ U →
        ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ a'' : Fin m' → ℝ × ℝ → W,
          IsRelLinkParam I N (Function.update ζ i fun t => ζ i (-t)) b' a'' ∧
          bandSet b' ∪ arcSet a'' = ((bandSet b' ∪ arcSet a') \ C r) ∪ T r ∧
          (∀ j, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, a' j q ∉ U → a'' j q = a' j q) ∧
          ∀ (z : ℤ) (x : Directed.RelSkeinModule o N ξ R A), IsTurned o N ξ R A b' a'' z x →
            IsTurned o N ξ R A b' a' (z + 1) x := by
  classical
  -- all rectangles are run through from their second ends, if need be
  have hflip : ∀ {n' m' : ℕ} {b' : Fin n' → ℝ × ℝ → W} {a' : Fin m' → ℝ × ℝ → W},
      IsRelLinkParam I N ζ b' a' → ∃ (j' : Fin m') (e : Bool) (δ : ℝ), 0 < δ ∧
        (∀ t ∈ Icc (-1 : ℝ) 1, endGerm (fun p => a' j' (KRel.rectFlip e p)) false (0, t) = ζ i t) ∧
        ∀ q ∈ Icc (0 : ℝ) δ ×ˢ Icc (-1 : ℝ) 1, a' j' (KRel.rectFlip e q) ∈ U := by
    intro n' m' b' a' h'
    obtain ⟨j', e, hje⟩ := h'.exists_endGerm_eq hζ i
    have h0 : ∀ t ∈ Icc (-1 : ℝ) 1,
        endGerm (fun p => a' j' (KRel.rectFlip e p)) false (0, t) = ζ i t := fun t ht => by
      rw [← hje t ht]
      cases e <;> simp [endGerm]
    obtain ⟨δ, hδ, -, hδU⟩ := exists_depth_forall_mem_of_isOpen
      ((h'.rectFlip fun _ => e).contMDiffOn_endGerm j' false).continuousOn hU
      fun t ht => (h0 t ht).symm ▸ hUζ t ht
    refine ⟨j', e, δ, hδ, h0, fun q hq => ?_⟩
    have h1 := hδU (q.1, -q.2) ⟨hq.1, by linarith [hq.2.2], by linarith [hq.2.1]⟩
    rwa [endGerm_false, neg_neg] at h1
  obtain ⟨j, e, δ, hδ, hj, hjU⟩ := hflip h
  have h₀ := h.rectFlip fun _ => e
  have hset := arcSet_rectFlip a fun _ => e
  have key : ∀ r : ℝ, ∃ T : Set W, r ∈ Ioc 0 (min δ (1 / 2)) → T ⊆ U ∧
      ∀ {n' m' : ℕ} {b' : Fin n' → ℝ × ℝ → W} {a' : Fin m' → ℝ × ℝ → W} {j' : Fin m'},
      IsRelLinkParam I N ζ b' a' →
      (∀ q ∈ Icc (0 : ℝ) r ×ˢ Icc (-1 : ℝ) 1, a' j' q = a j (KRel.rectFlip e q)) →
      (bandSet b' ∪ arcSet a') ∩ U ⊆ bandSet b ∪ arcSet a →
      ∃ B : ℝ × ℝ → W, IsRelLinkParam I N (Function.update ζ i fun t => ζ i (-t)) b'
          (Function.update a' j' B) ∧
        bandSet b' ∪ arcSet (Function.update a' j' B) = ((bandSet b' ∪ arcSet a') \
          (fun q => a j (KRel.rectFlip e q)) '' (Icc (0 : ℝ) r ×ˢ Icc (-1 : ℝ) 1)) ∪ T ∧
        (∀ q, r < q.1 → B q = a' j' q) ∧
        ∀ (z : ℤ) (x : Directed.RelSkeinModule o N ξ R A),
          IsTurned o N ξ R A b' (Function.update a' j' B) z x →
            IsTurned o N ξ R A b' a' (z + 1) x := by
    intro r
    by_cases hr : r ∈ Ioc 0 (min δ (1 / 2))
    · obtain ⟨T, hT, h1⟩ := exists_endTurn_of_eq o hE h₀ hj hr.1 (hr.2.trans (min_le_right _ _)) hU
        (fun q hq => hjU q ⟨⟨hq.1.1, hq.1.2.trans (hr.2.trans (min_le_left _ _))⟩, hq.2⟩) ξ R A
      rw [hset] at h1
      exact ⟨T, fun _ => ⟨hT, @h1⟩⟩
    · exact ⟨∅, fun h => absurd h hr⟩
  choose T hT using key
  have hδ' : 0 < min δ (1 / 2) := lt_min hδ (by norm_num)
  refine ⟨fun r => (fun q => a j (KRel.rectFlip e q)) '' (Icc (0 : ℝ) r ×ˢ Icc (-1 : ℝ) 1), T, ?_,
    ?_⟩
  · filter_upwards [Ioc_mem_nhdsGT hδ'] with r hr
    refine ⟨?_, (hT r hr).1⟩
    rintro _ ⟨q, hq, rfl⟩
    exact hjU q ⟨⟨hq.1.1, hq.1.2.trans (hr.2.trans (min_le_left _ _))⟩, hq.2⟩
  intro n' m' b' a' h' hL
  obtain ⟨j', e', δ', hδ', hj', hjU'⟩ := hflip h'
  have h'₀ := h'.rectFlip fun _ => e'
  have hset' := arcSet_rectFlip a' fun _ => e'
  obtain ⟨a₀', ha₀'⟩ : ∃ a₀' : Fin m' → ℝ × ℝ → W, ∀ j p, a₀' j p = a' j (KRel.rectFlip e' p) :=
    ⟨_, fun _ _ => rfl⟩
  have e0 : (fun j p => a' j (KRel.rectFlip e' p)) = a₀' := by
    funext j p
    rw [ha₀']
  rw [e0] at h'₀ hset'
  -- the rectangle of the second link is joined to one which agrees with the first close to the end
  obtain ⟨η, hη, hηδ, B, hfam, hB0, hdepth, hBset, hgerm⟩ := h'₀.exists_junction_family h₀ hU hUζ
    (by rw [hset, hset', hL]) (j := j') (e := false) (by simpa only [← ha₀'] using hj') (j' := j)
    (e' := false) hj hδ'
  have h₁ : IsRelLinkParam I N ζ b' (Function.update a₀' j' (B 1)) :=
    hfam.2.2 1 ⟨zero_le_one, le_rfl⟩
  filter_upwards [Ioc_mem_nhdsGT (lt_min hη (lt_min hδ (by norm_num : (0 : ℝ) < 1 / 2)))] with r hr
  have hrη : r ≤ η := hr.2.trans (min_le_left _ _)
  have hneg : ∀ t ∈ Icc (-1 : ℝ) 1, -t ∈ Icc (-1 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨B', hB', hB'set, hB'r, hB'x⟩ := (hT r ⟨hr.1, hr.2.trans (min_le_right _ _)⟩).2
    (j' := j') h₁ (fun q hq => by
      have h2 := hgerm (q.1, -q.2) ⟨⟨hq.1.1, hq.1.2.trans hrη⟩, hneg _ hq.2⟩
      rw [endGerm_false, endGerm_false, neg_neg] at h2
      rw [Function.update_self]
      exact h2) (by
      rw [hBset, hset', hL]
      exact inter_subset_left)
  rw [Function.update_idem] at hB' hB'set hB'x
  refine ⟨fun j p => Function.update a₀' j' B' j (KRel.rectFlip e' p), hB'.rectFlip fun _ => e', ?_,
    fun j₁ q hq hqU => ?_, fun z x hx => ?_⟩
  · rw [arcSet_rectFlip _ fun _ => e', hB'set, hBset, hset']
  · change Function.update a₀' j' B' j₁ (KRel.rectFlip e' q) = a' j₁ q
    by_cases hj₁ : j₁ = j'
    · subst hj₁
      have hq' := KRel.rectFlip_mem e' hq
      have h2 : a₀' j₁ (KRel.rectFlip e' q) = a' j₁ q := by rw [ha₀', KRel.rectFlip_rectFlip]
      have h3 : δ' < (KRel.rectFlip e' q).1 := by
        by_contra hc
        have h4 := hjU' (KRel.rectFlip e' q) ⟨⟨hq'.1.1, not_lt.1 hc⟩, hq'.2⟩
        rw [KRel.rectFlip_rectFlip] at h4
        exact hqU h4
      have h4 := hdepth 1 _ ⟨h3.le, hq'.1.2⟩ _ (hneg _ hq'.2)
      rw [endGerm_false, endGerm_false, neg_neg] at h4
      rw [Function.update_self, hB'r _ ((hrη.trans hηδ).trans_lt h3), Function.update_self, ← h2]
      exact h4
    · rw [Function.update_of_ne hj₁, ha₀', KRel.rectFlip_rectFlip]
  · have h2 := hx.rectFlip (hB'.rectFlip fun _ => e') e'
    simp only [KRel.rectFlip_rectFlip] at h2
    -- back along the family to the second link
    have h3 := hfam.comp (τ := fun v => 1 - v) (contDiff_const.sub contDiff_id)
      fun v hv => ⟨by linarith [hv.2], by linarith [hv.1]⟩
    have h4 := IsTurned.of_family hE hζ h3 (by simpa using hB'x z x h2)
    have h5 := (h4.congr (a' := a₀') fun j₁ q hq => by
      by_cases hj₁ : j₁ = j'
      · subst hj₁
        simpa using (hB0 q hq).symm
      · simp [Function.update_of_ne hj₁]).rectFlip h'₀ e'
    simpa only [ha₀', KRel.rectFlip_rectFlip] using h5

end Supplements.TurnedArcs
