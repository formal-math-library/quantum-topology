import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.CurlStraightening
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.CutLoopTurning
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.SelfCrossingRelation
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.ShortcutMove
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.TurnBackMove

/-!
# The resolution of a curl at the moving side

A graph pinned beside the moving side, with a curl round it, is up to a power of `-A³` the curl
with one crossing. Its two smoothings are the graph that passes the side on the other side, and a
graph of the same class beside a loop that is a meridian. So the curled graph is a combination of
these two, beside every link above.

## Main results

* `Canon.PretzelTwoThree.exists_mk_union_curl_eq`
-/

noncomputable section

open Real Set Function
open scoped Manifold ContDiff Topology

namespace Canon.PretzelTwoThree

variable {n a : ℤ} {θ : ℝ}

/-- A point of straight coordinates above the distance of a point of the sphere is another. -/
lemma toSphereThree_straightPoint_ne {p : (modelKnot n).sphereComplement} {y : ℝ × ℝ × ℝ}
    (hy : y.2.2 = θ) (h : (p.1.1 2) ^ 2 + (p.1.1 3) ^ 2 < knotRadius θ ^ 2) :
    toSphereThree (straightPoint n y) ≠ p.1 := fun e => by
  subst hy
  rw [← e, straightPoint, coe_toSphereThree_torusPoint (knotRadius_sq_lt_one _)] at h
  simp only [torusVector, PiLp.toLp_apply, Matrix.cons_val, mul_pow] at h
  rw [← mul_add, cos_sq_add_sin_sq, mul_one] at h
  exact lt_irrefl _ h

/-- Raised to any time, the shortcut of the curl misses the loop cut off it. -/
lemma straightPoint_shortKnot_ne (hθ : θ ∈ Icc (3 / 20 : ℝ) (9 / 20)) (t u : ℝ) :
    straightPoint n (levelCurve θ (planeShadow (isSelfCrossing_curlCrossing n a).shortKnot) t) ≠
      straightPoint n ((isSelfCrossing_curlCrossing n a).loopKnot u) := fun e => by
  have h := isSelfCrossing_curlCrossing n a
  obtain ⟨-, k, l, e1, e2⟩ := eq_of_straightPoint_eq
    (h.isStraightKnot_loopKnot.1.time_mem u) hθ e.symm
  refine h.loopKnot_ne_shortKnot u t k l (Prod.ext e1 (Prod.ext e2 ?_))
  simpa using (time_loopKnot u).trans (time_shortKnot t).symm

variable {L ν : FramedLink (𝓡 3) (modelKnot n).sphereComplement}

/-- Beside every link above, the turn back of the curl is the graph on the other side. -/
lemma isIsotopic_union_backKnot {g : ℝ → ℝ} (hg : IsGraph n (a - 1) (a + 1) g)
    (hL : ∀ p ∈ L.image, (p.1.1 2) ^ 2 + (p.1.1 3) ^ 2 < knotRadius (18 / 100) ^ 2)
    {μ : FramedLink (𝓡 3) (modelKnot n).sphereComplement}
    (hμ : IsStraightBand n μ (isSelfCrossing_curlCrossing n a).backKnot)
    (hν : IsStraightBand n ν (levelCurve (18 / 100) (graphLoop g)))
    (hd : Disjoint L.image μ.image) (hd' : Disjoint L.image ν.image) :
    (L.union μ hd).IsIsotopic (L.union ν hd') := by
  obtain ⟨kB, aB⟩ := (isSelfCrossing_curlCrossing n a).isStraightKnot_backKnot
  obtain ⟨k, av⟩ :=
    isStraightKnot_levelCurve (θ := 20 / 100) hg.isLevelLoop ⟨by norm_num, by norm_num⟩
  obtain ⟨ν', hν'⟩ := exists_isStraightBand (n := n) k av
  have hL' : ∀ p ∈ L.image, (p.1.1 2) ^ 2 + (p.1.1 3) ^ 2 < knotRadius (20 / 100) ^ 2 :=
    fun p hp => sq_lt_knotRadius_sq (hL p hp) (by norm_num) (by norm_num) (by norm_num)
  have hd'' : Disjoint L.image ν'.image := hν'.disjoint fun _ => hL'
  exact .trans _ _ _ (isIsotopic_union_levelCurve_of_moves (θ := 20 / 100)
    (levelMoves_backKnot_graphLoop hg)
    (isLevelLoop_planeShadow (K := n) (J := 1) kB aB time_backKnot
      fun t => unitRepeat_add_one _ _ t) ⟨by norm_num, by norm_num⟩ hL'
    (by rw [levelCurve_planeShadow time_backKnot]; exact hμ) hν' hd hd'')
    (.symm _ _ (isIsotopic_union_levelCurve_times hg.isLevelLoop
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hL hν hν' hd' hd''))

/-- Beside the loop cut off and every link above, the shortcut of the curl rises above both and is
a graph of the class of the base. -/
lemma isIsotopic_union_shortKnot {g : ℝ → ℝ} (hg : IsGraph n a (a + 1) g)
    (hL : ∀ p ∈ L.image, (p.1.1 2) ^ 2 + (p.1.1 3) ^ 2 < knotRadius (18 / 100) ^ 2)
    {μc μ : FramedLink (𝓡 3) (modelKnot n).sphereComplement}
    (hc : IsStraightBand n μc (isSelfCrossing_curlCrossing n a).loopKnot)
    (hμ : IsStraightBand n μ (isSelfCrossing_curlCrossing n a).shortKnot)
    (hν : IsStraightBand n ν (levelCurve (24 / 100) (graphLoop g)))
    (hdc : Disjoint L.image μc.image) (hd : Disjoint (L.union μc hdc).image μ.image)
    (hd' : Disjoint (L.union μc hdc).image ν.image) :
    ((L.union μc hdc).union μ hd).IsIsotopic ((L.union μc hdc).union ν hd') := by
  have h := isSelfCrossing_curlCrossing n a
  obtain ⟨kS, aS⟩ := h.isStraightKnot_shortKnot
  set c := planeShadow h.shortKnot
  have hS : IsLevelLoop c := isLevelLoop_planeShadow (K := n) (J := 1) kS aS time_shortKnot
    fun t => unitRepeat_add_one _ _ t
  have hs : ∀ s ∈ Icc (0 : ℝ) 1, 20 / 100 + s * (4 / 100) ∈ Icc (20 / 100 : ℝ) (24 / 100) :=
    fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hk := fun s h0 => isStraightKnot_levelCurve (θ := 20 / 100 + s * (4 / 100)) hS
    ⟨by linarith [(hs s h0).1], by linarith [(hs s h0).2]⟩
  have hmem : ∀ p ∈ μc.image, ∃ u, toSphereThree (straightPoint n (h.loopKnot u)) = p.1 :=
    fun p hp => (Knot.IsSpaceBand.image_val (P := fun u => straightPoint n (h.loopKnot u))
      hc).subset (mem_image_of_mem _ hp)
  have hoff : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, ∀ p ∈ (L.union μc hdc).image,
      toSphereThree (straightPoint n (levelCurve (20 / 100 + s * (4 / 100)) c t)) ≠ p.1 := by
    intro s h0 t p hp
    rw [FramedLink.image_union] at hp
    rcases hp with hp | hp
    · exact toSphereThree_straightPoint_ne (θ := 20 / 100 + s * (4 / 100)) rfl
        (sq_lt_knotRadius_sq (hL p hp) (by norm_num) (by linarith [(hs s h0).1])
          (by linarith [(hs s h0).2]))
    · obtain ⟨u, hu⟩ := hmem p hp
      rw [← hu]
      exact fun e => straightPoint_shortKnot_ne ⟨by linarith [(hs s h0).1],
        by linarith [(hs s h0).2]⟩ t u (toSphereThree_injective e)
  obtain ⟨μ', hμ'⟩ :=
    exists_isStraightBand (n := n) (hk 1 ⟨zero_le_one, le_rfl⟩).1 (hk 1 ⟨zero_le_one, le_rfl⟩).2
  have hd'' : Disjoint (L.union μc hdc).image μ'.image :=
    Knot.IsSpaceBand.disjoint (P := fun t => straightPoint n
      (levelCurve (20 / 100 + 1 * (4 / 100)) c t)) hμ' (hoff 1 ⟨zero_le_one, le_rfl⟩)
  have hsm : ContDiff ℝ ∞ fun x : ℝ × ℝ => levelCurve (20 / 100 + x.1 * (4 / 100)) c x.2 := by
    have := hS.smooth.comp (contDiff_snd (E := ℝ) (F := ℝ))
    exact this.fst.prodMk (this.snd.prodMk (contDiff_const.add (contDiff_fst.mul contDiff_const)))
  have rise : ((L.union μc hdc).union μ hd).IsIsotopic ((L.union μc hdc).union μ' hd'') :=
    (modelKnot n).isIsotopic_union_of_family
      (fun x => straightPoint n (levelCurve (20 / 100 + x.1 * (4 / 100)) c x.2))
      (fun x => straightField n (levelCurve (20 / 100 + x.1 * (4 / 100)) c x.2))
      (contDiff_straightPoint.comp hsm)
      (((contDiff_straightPoint.fderiv_right le_rfl).clm_apply contDiff_const).comp hsm)
      (fun s h0 => (hk s h0).1.isSpaceKnot)
      (fun s h0 t => straightPoint_notMem (hk s h0).2 ((hk s h0).1.time_mem t)) hoff
      (by simpa [c, levelCurve_planeShadow time_shortKnot, IsStraightBand] using hμ)
      hμ' hd hd''
  refine .trans _ _ _ rise (isIsotopic_union_levelCurve_of_moves (θ := 24 / 100)
    (levelMoves_shortKnot_graphLoop hg) hS ⟨by norm_num, by norm_num⟩ (fun p hp => ?_)
    (by rw [show (24 / 100 : ℝ) = 20 / 100 + 1 * (4 / 100) by norm_num]; exact hμ') hν hd'' hd')
  rw [FramedLink.image_union] at hp
  rcases hp with hp | hp
  · exact sq_lt_knotRadius_sq (hL p hp) (by norm_num) (by norm_num) (by norm_num)
  · obtain ⟨u, hu⟩ := hmem p hp
    rw [← hu, straightPoint, coe_toSphereThree_torusPoint (knotRadius_sq_lt_one _)]
    simp only [torusVector, PiLp.toLp_apply, Matrix.cons_val, mul_pow, time_loopKnot]
    rw [← mul_add, cos_sq_add_sin_sq, mul_one]
    refine pow_lt_pow_left₀ ?_ (mul_nonneg (by norm_num) (sin_nonneg_of_nonneg_of_le_pi
      (by positivity) (by linarith [pi_pos]))) two_ne_zero
    exact mul_lt_mul_of_pos_left (sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos])
      (by linarith [pi_pos]) (by linarith [pi_pos])) (by norm_num)

/-- The loop cut off the curl is a meridian beside a graph above it. -/
lemma exists_isMeridianExtension_union_loopKnot {g : ℝ → ℝ} (hg : IsGraph n a (a + 1) g)
    (hL : ∀ p ∈ L.image, (p.1.1 2) ^ 2 + (p.1.1 3) ^ 2 < knotRadius (18 / 100) ^ 2)
    {μc : FramedLink (𝓡 3) (modelKnot n).sphereComplement}
    (hc : IsStraightBand n μc (isSelfCrossing_curlCrossing n a).loopKnot)
    (hν : IsStraightBand n ν (levelCurve (24 / 100) (graphLoop g)))
    (hd : Disjoint L.image ν.image) (hdc : Disjoint (L.union ν hd).image μc.image) :
    ∃ U, (modelKnot n).IsMeridianExtension (L.union ν hd) U ∧
      ((L.union ν hd).union μc hdc).IsIsotopic U := by
  have hround : IsStraightBand n μc fun t =>
      (3 / 4 + (curlLoopOffset n a t).1, 1 / 4 + (curlLoopOffset n a t).2, 20 / 100) :=
    hc.translate (-a) 0 fun t => by
      refine Prod.ext ?_ (Prod.ext ?_ ((time_loopKnot (n := n) (a := a) t).symm.trans ?_)) <;>
        simp [curlLoopOffset, planeShadow]
      ring
  refine exists_isMeridianExtension_union_roundLoop (isRoundLoop_loopKnot n a)
    (θ := 20 / 100) ⟨by norm_num, by norm_num⟩ (fun p hp y _ _ hy => ?_) hround hdc
  obtain ⟨y1, y2⟩ := abs_lt.1 hy
  rw [FramedLink.image_union] at hp
  rcases hp with hp | hp
  · exact toSphereThree_straightPoint_ne (θ := y.2.2) rfl
      (sq_lt_knotRadius_sq (hL p hp) (by norm_num) (by linarith) (by linarith))
  · intro e
    obtain ⟨u, hu⟩ := (Knot.IsSpaceBand.image_val
      (P := fun u => straightPoint n (levelCurve (24 / 100) (graphLoop g) u)) hν).subset
      (mem_image_of_mem _ hp)
    obtain ⟨et, -⟩ := eq_of_straightPoint_eq
      (x := levelCurve (24 / 100) (graphLoop g) u) (y := y)
      ((isStraightKnot_levelCurve hg.isLevelLoop ⟨by norm_num, by norm_num⟩).1.time_mem u)
      ⟨by linarith, by linarith⟩ (toSphereThree_injective (hu.trans e.symm))
    simp only [levelCurve] at et
    linarith

/-- The curled graph at the top is, beside every link above and up to a power of `-A³`, `A` times
the graph of the class one less at the moving side and `A⁻¹` times the graph of its own class
beside a meridian. -/
theorem exists_mk_union_curl_eq {ε : ℝ} {g gG gB : ℝ → ℝ} (hε0 : ε ≠ 0)
    (hε : |ε| ≤ 1 / 10) (hg : IsGraph n a (a + 1) g) (hp : IsPinned a ε g)
    {νG νB : FramedLink (𝓡 3) (modelKnot n).sphereComplement}
    (hL : ∀ p ∈ L.image, (p.1.1 2) ^ 2 + (p.1.1 3) ^ 2 < knotRadius (18 / 100) ^ 2)
    (hν : IsStraightBand n ν (curlCurve (18 / 100) (1 / 6) 1 (3 / 100) (graphLoop g)))
    (hgG : IsGraph n a (a + 1) gG) (hgB : IsGraph n (a - 1) (a + 1) gB)
    (hνG : IsStraightBand n νG (levelCurve (18 / 100) (graphLoop gG)))
    (hνB : IsStraightBand n νB (levelCurve (18 / 100) (graphLoop gB)))
    (hd : Disjoint L.image ν.image) (hdG : Disjoint L.image νG.image)
    (hdB : Disjoint L.image νB.image) {R : Type*} [CommRing R] (A : Rˣ) :
    ∃ L' U, L'.IsIsotopic (L.union νG hdG) ∧ (modelKnot n).IsMeridianExtension L' U ∧
      Skein.IsFramingMultiple (modelKnot n).complementOrientation R A
        (SkeinModule.mk (modelKnot n).complementOrientation R A (L.union ν hd))
        ((A : R) • SkeinModule.mk (modelKnot n).complementOrientation R A (L.union νB hdB) +
          (↑A⁻¹ : R) • SkeinModule.mk (modelKnot n).complementOrientation R A U) := by
  have h := isSelfCrossing_curlCrossing n a
  have hLt : ∀ θ ∈ Icc (18 / 100 : ℝ) (30 / 100), ∀ p ∈ L.image,
      (p.1.1 2) ^ 2 + (p.1.1 3) ^ 2 < knotRadius θ ^ 2 := fun θ hθ p hp' =>
    sq_lt_knotRadius_sq (hL p hp') (by norm_num) hθ.1 (by linarith [hθ.2])
  have h20 : (20 / 100 : ℝ) ∈ Icc (18 / 100 : ℝ) (30 / 100) := by norm_num
  obtain ⟨νK, hνK⟩ := exists_isStraightBand (n := n) h.knot h.avoids
  have hdK : Disjoint L.image νK.image := hνK.disjoint fun t p hp' => by
    have ht : (curlCrossing n a t).2.2 ∈ Icc (20 / 100 : ℝ) (21 / 100) := by
      simpa [curlCrossing, unitRepeat] using curlLift_time_mem (n := n) (a := a) (Int.fract t)
    exact hLt _ ⟨by linarith [ht.1], by linarith [ht.2]⟩ p hp'
  obtain ⟨μB, hμB⟩ :=
    exists_isStraightBand (n := n) h.isStraightKnot_backKnot.1 h.isStraightKnot_backKnot.2
  obtain ⟨μc, hμc⟩ :=
    exists_isStraightBand (n := n) h.isStraightKnot_loopKnot.1 h.isStraightKnot_loopKnot.2
  obtain ⟨μS, hμS⟩ :=
    exists_isStraightBand (n := n) h.isStraightKnot_shortKnot.1 h.isStraightKnot_shortKnot.2
  have hdμB : Disjoint L.image μB.image :=
    hμB.disjoint fun t p hp' => by rw [time_backKnot]; exact hLt _ h20 p hp'
  have hdc : Disjoint L.image μc.image :=
    hμc.disjoint fun t p hp' => by rw [time_loopKnot]; exact hLt _ h20 p hp'
  have hdS : Disjoint (L.union μc hdc).image μS.image := by
    rw [FramedLink.image_union, disjoint_union_left]
    refine ⟨hμS.disjoint fun t p hp' => by rw [time_shortKnot]; exact hLt _ h20 p hp', ?_⟩
    refine Knot.IsSpaceBand.disjoint (P := fun t => straightPoint n (h.shortKnot t)) hμS
      fun t p hp' e => ?_
    obtain ⟨u, hu⟩ := (Knot.IsSpaceBand.image_val (P := fun u => straightPoint n (h.loopKnot u))
      hμc).subset (mem_image_of_mem _ hp')
    have he := straightPoint_shortKnot_ne (n := n) (a := a) (θ := 20 / 100)
      ⟨by norm_num, by norm_num⟩ t u
    rw [levelCurve_planeShadow time_shortKnot] at he
    exact he (toSphereThree_injective (e.trans hu.symm))
  obtain ⟨kG, aG⟩ :=
    isStraightKnot_levelCurve (θ := 24 / 100) hgG.isLevelLoop ⟨by norm_num, by norm_num⟩
  obtain ⟨νG', hνG'⟩ := exists_isStraightBand (n := n) kG aG
  have hdG' : Disjoint L.image νG'.image :=
    hνG'.disjoint fun _ => hLt (24 / 100) ⟨by norm_num, by norm_num⟩
  have hcG : Disjoint μc.image νG'.image :=
    Knot.IsSpaceBand.disjoint
      (P := fun u => straightPoint n (levelCurve (24 / 100) (graphLoop gG) u)) hνG'
      fun t p hp' e => by
    obtain ⟨u, hu⟩ := (Knot.IsSpaceBand.image_val (P := fun u => straightPoint n (h.loopKnot u))
      hμc).subset (mem_image_of_mem _ hp')
    have := (eq_of_straightPoint_eq (x := levelCurve (24 / 100) (graphLoop gG) t)
      (y := h.loopKnot u) (kG.time_mem t) (h.isStraightKnot_loopKnot.1.time_mem u)
      (toSphereThree_injective (e.trans hu.symm))).1
    rw [time_loopKnot] at this
    norm_num [levelCurve] at this
  have hdcG : Disjoint (L.union μc hdc).image νG'.image := by
    rw [FramedLink.image_union, disjoint_union_left]
    exact ⟨hdG', hcG⟩
  have hdLc : Disjoint (L.union νG' hdG').image μc.image := by
    rw [FramedLink.image_union, disjoint_union_left]
    exact ⟨hdc, hcG.symm⟩
  obtain ⟨U, hU, iU⟩ :=
    exists_isMeridianExtension_union_loopKnot hgG hL hμc hνG' hdG' hdLc
  have iC : ((L.union μc hdc).union μS hdS).IsIsotopic U :=
    .trans _ _ _ (isIsotopic_union_shortKnot hgG hL hμc hμS hνG' hdc hdS hdcG)
      (.trans _ ((L.union νG' hdG').union μc hdLc) _
        (FramedLink.isIsotopic_of_support_eq (by
          simp only [FramedLink.support_union]; exact union_right_comm _ _ _)) iU)
  have rel := h.mk_union_eq hνK hμB hμc hμS (fun p hp' q hq => by
    refine toSphereThree_straightPoint_ne rfl (hLt _ ?_ p hp')
    obtain ⟨q1, q2⟩ := abs_lt.1 (hq 2)
    simp only [windowPoint, Prod.snd_add]
    constructor <;> linarith) hdK hdμB hdc hdS A
  rw [SkeinModule.mk_eq_mk_of_isIsotopic (isIsotopic_union_backKnot hgB hL hμB hνB hdμB hdB),
    SkeinModule.mk_eq_mk_of_isIsotopic iC] at rel
  exact ⟨_, U, .symm _ _ (isIsotopic_union_levelCurve_times hgG.isLevelLoop
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hL hνG hνG' hdG hdG'), hU,
    (mk_union_curl_isFramingMultiple_crossing hε0 hε hg hp hL hν hνK hd hdK A).trans
      (Skein.IsFramingMultiple.of_eq rel)⟩

end Canon.PretzelTwoThree

end
