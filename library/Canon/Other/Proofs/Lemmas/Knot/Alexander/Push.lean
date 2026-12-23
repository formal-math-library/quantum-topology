import Canon.Other.Proofs.Lemmas.Knot.Alexander.Revolution
import Canon.Other.Proofs.Lemmas.Knot.Alexander.SphereGerm
import Canon.Other.Proofs.Lemmas.Knot.Alexander.Squeeze
import Canon.Other.Proofs.Lemmas.Knot.PrimeSummand.Coordinates
import Canon.Other.Proofs.Lemmas.Manifold.BallEmbedding

/-!
# Pushing half of a cut sphere across a ball

Let a surface in a three-dimensional manifold meet a coordinate box in the vertical unit cylinder,
and let its lower half, closed off by a standard cap in the box, bound a smooth ball which misses
the middle of the box. Then a diffeomorphism supported near that ball and the box carries the
surface onto its upper half closed off by a cap: near the cap the ball is a puck of the box, so
the lower half is squeezed across the ball onto the cap and the box is shifted up.

## Main results

* `Canon.Alexander.exists_turn_eq_puck`: the ball reads as the puck near the cap;
* `Canon.Alexander.upper_subset_ball_or_compl`, `Canon.Alexander.exists_diffeomorph_pushAcross`.
-/

noncomputable section

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon.Alexander

/-- The box of radius `1 + κ` and half-height `5`. -/
def cutBox (κ : ℝ) : Set (ℂ × ℝ) := closedBall 0 (1 + κ) ×ˢ Icc (-5) 5

/-- The box is compact. -/
lemma isCompact_cutBox (κ : ℝ) : IsCompact (cutBox κ) :=
  (isCompact_closedBall _ _).prod isCompact_Icc

/-- The box is convex. -/
lemma convex_cutBox (κ : ℝ) : Convex ℝ (cutBox κ) :=
  (convex_closedBall _ _).prod (convex_Icc _ _)

/-- A point of the closed cylinder between the heights `-5` and `5` is in the box. -/
lemma mem_cutBox {ε : ℝ} (hε : 0 ≤ ε) {p : ℂ × ℝ} (h1 : ‖p.1‖ ≤ 1) (h2 : -5 ≤ p.2) (h3 : p.2 ≤ 5) :
    p ∈ cutBox ε :=
  ⟨mem_closedBall_zero_iff.2 (by linarith), h2, h3⟩

/-- The top of a cap below `2` is the point of height one on the axis. -/
lemma axis_one_mem_capBelow : ((0 : ℂ), (1 : ℝ)) ∈ capBelow 2 := by
  refine ⟨by norm_num, ?_⟩
  rw [capProfile_eq_mul]
  norm_num

/-- The puck between the two caps used to replace the lower half. -/
lemma exists_puck :
    ∃ G : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), (∀ p, (G p).2 = -5 / 2 + 3 / 2 * p.2) ∧
      (∀ p, p.1 = 0 → (G p).1 = 0) ∧ ∀ p, ∃ c : ℝ, 0 < c ∧
        ‖(G p).1‖ ^ 2 - capProfile (-3 - (G p).2) * capProfile ((G p).2 + 2) =
          c * (sqNorm p - 1) := by
  obtain ⟨G, h1, h3, h2⟩ := exists_diffeomorph_revolution (m := -4) (M := -1)
    (q := fun z => capProfile (-3 - z) * capProfile (z + 2))
    (k := fun z => capFactor (-3 - z) * capFactor (z + 2)) (by norm_num)
    ((contDiff_capFactor.comp (contDiff_const.sub contDiff_id)).mul
      (contDiff_capFactor.comp (contDiff_id.add contDiff_const)))
    (fun z => mul_pos (capFactor_pos _) (capFactor_pos _))
    fun z => by simp only [capProfile_eq_mul]; ring
  exact ⟨G, fun p => by rw [h1]; norm_num, h3, h2⟩

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  {κ F₀ : OpenPartialHomeomorph (ℂ × ℝ) M} {ε : ℝ} {P Q : Set M}

/-- The closed unit ball of the round sphere. -/
lemma isCompact_setOf_sqNorm_le : IsCompact {p : ℂ × ℝ | sqNorm p ≤ 1} :=
  isCompact_of_isClosed_isBounded (isClosed_le contDiff_sqNorm.continuous continuous_const)
    ((isBounded_closedBall (x := (0 : ℂ × ℝ)) (r := 1)).subset fun p hp => by
      have hp' : ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ 1 := hp
      rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs]
      exact ⟨by nlinarith [sq_nonneg p.2, norm_nonneg p.1],
        abs_le.2 ⟨by nlinarith [sq_nonneg ‖p.1‖], by nlinarith [sq_nonneg ‖p.1‖]⟩⟩)

omit [NormedSpace ℝ E] [ChartedSpace H M] in
/-- A connected set off the image of the sphere is inside the ball or outside it. -/
lemma subset_ball_or_compl (hF : F₀.source = univ) {Y : Set M} (hY : IsPreconnected Y)
    (hd : Disjoint Y (F₀ '' roundSphere)) :
    Y ⊆ F₀ '' roundBall ∨ Y ⊆ (F₀ '' {p | sqNorm p ≤ 1})ᶜ := by
  have hcl : IsClosed (F₀ '' {p : ℂ × ℝ | sqNorm p ≤ 1}) :=
    (isCompact_setOf_sqNorm_le.image_of_continuousOn
      (F₀.continuousOn.mono (hF ▸ subset_univ _))).isClosed
  refine hY.subset_or_subset (F₀.isOpen_image_of_subset_source isOpen_roundBall
    (hF ▸ subset_univ _)) hcl.isOpen_compl
    (disjoint_compl_right.mono_left (image_mono fun p (hp : sqNorm p < 1) => hp.le))
    fun y hy => ?_
  by_cases hy' : y ∈ F₀ '' {p | sqNorm p ≤ 1}
  · obtain ⟨p, hp, rfl⟩ := hy'
    rcases (show sqNorm p ≤ 1 from hp).lt_or_eq with h | h
    · exact Or.inl ⟨p, h, rfl⟩
    · exact absurd ⟨p, h, rfl⟩ (disjoint_left.1 hd hy)
  · exact Or.inr hy'

omit [NormedSpace ℝ E] [ChartedSpace H M] [T2Space M] in
/-- A point of the box is on the capped lower half only on its cylinder or on the cap. -/
lemma not_mem_capped_lower (hε : 0 ≤ ε) (hbox : cutBox ε ⊆ κ.source)
    (hQ : ∀ p ∈ cutBox ε, κ p ∈ Q ↔ p ∈ cylinder (Icc (-5) (-2))) {p : ℂ × ℝ} (hp : p ∈ cutBox ε)
    (hc : ‖p.1‖ = 1 → -2 < p.2)
    (hcap : -2 ≤ p.2 → ‖p.1‖ ^ 2 ≠ capProfile (p.2 + 2)) : κ p ∉ Q ∪ κ '' capAbove (-2) := by
  rintro (h | ⟨q, hq, hqp⟩)
  · obtain ⟨h1, -, h2⟩ := (hQ p hp).1 h
    exact not_le.2 (hc h1) h2
  · obtain ⟨hz, hn⟩ := mem_capAbove_bounds hq
    obtain rfl := κ.injOn (hbox (mem_cutBox hε hn (by linarith [hz.1]) (by linarith [hz.2])))
      (hbox hp) hqp
    exact hcap hq.1 (by simpa [sub_neg_eq_add] using hq.2)

omit [NormedSpace ℝ E] [ChartedSpace H M] in
/-- When the middle of the box is outside the ball of the capped lower half, the part of the box
below the cap is inside it. -/
lemma below_mem_image_ball (hε : 0 ≤ ε) (hbox : cutBox ε ⊆ κ.source) (hF : F₀.source = univ)
    (hQ : ∀ p ∈ cutBox ε, κ p ∈ Q ↔ p ∈ cylinder (Icc (-5) (-2)))
    (hS : F₀ '' roundSphere = Q ∪ κ '' capAbove (-2))
    (h0 : κ 0 ∉ F₀ '' {p | sqNorm p ≤ 1}) {p : ℂ × ℝ} (hp : -5 < p.2) (hp' : p.2 < 0)
    (hlt : ‖p.1‖ ^ 2 < capProfile (p.2 + 2)) : κ p ∈ F₀ '' roundBall := by
  have hseg : ∀ {a b : ℂ × ℝ}, a ∈ cutBox ε → b ∈ cutBox ε →
      (∀ y ∈ segment ℝ a b, (‖y.1‖ = 1 → -2 < y.2) ∧
        (-2 ≤ y.2 → ‖y.1‖ ^ 2 ≠ capProfile (y.2 + 2))) →
      (κ a ∈ F₀ '' roundBall ↔ κ b ∈ F₀ '' roundBall) := by
    intro a b ha hb h
    have hsub : segment ℝ a b ⊆ cutBox ε := (convex_cutBox ε).segment_subset ha hb
    have hne : ∀ {y}, y ∈ (F₀ '' {p | sqNorm p ≤ 1})ᶜ → y ∉ F₀ '' roundBall :=
      fun hy hy' => hy (image_mono (fun q (hq : sqNorm q < 1) => hq.le) hy')
    have hl : κ a ∈ κ '' segment ℝ a b := mem_image_of_mem _ (left_mem_segment ℝ a b)
    have hr : κ b ∈ κ '' segment ℝ a b := mem_image_of_mem _ (right_mem_segment ℝ a b)
    rcases subset_ball_or_compl hF ((convex_segment a b).isPreconnected.image κ
      (κ.continuousOn.mono (hsub.trans hbox))) (disjoint_left.2 (by
        rintro _ ⟨y, hy, rfl⟩
        rw [hS]
        exact not_mem_capped_lower hε hbox hQ (hsub hy) (h y hy).1 (h y hy).2)) with h' | h'
    · exact iff_of_true (h' hl) (h' hr)
    · exact iff_of_false (hne (h' hl)) (hne (h' hr))
  -- the two sides of the cap
  have hUp : ∀ y : ℂ × ℝ, ‖y.1‖ < 1 → -3 / 2 < y.2 → y.2 ≤ 0 →
      capProfile (y.2 + 2) < ‖y.1‖ ^ 2 → κ y ∉ F₀ '' roundBall := by
    intro y h1 h2 h3 h4
    have hy : y ∈ cutBox ε := mem_cutBox hε h1.le (by linarith) (by linarith)
    have hy0 : (y.1, (0 : ℝ)) ∈ cutBox ε := mem_cutBox hε h1.le (by norm_num) (by norm_num)
    rw [hseg hy hy0 fun z hz => ?_, hseg hy0 (mem_cutBox (p := (0 : ℂ × ℝ)) hε (by simp)
      (by simp) (by simp)) fun z hz => ?_]
    · exact fun h => h0 (image_mono (fun q (hq : sqNorm q < 1) => hq.le) h)
    · rw [segment_eq_image] at hz
      obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hz
      dsimp only
      have hn : ‖((1 - s) • (y.1, (0 : ℝ)) + s • (0 : ℂ × ℝ)).1‖ < 1 := by
        simp only [Prod.smul_fst, smul_zero, add_zero, norm_smul,
          Real.norm_of_nonneg (sub_nonneg.2 hs1)]
        nlinarith [norm_nonneg y.1]
      refine ⟨fun h => absurd h hn.ne, fun _ h => ?_⟩
      have : capProfile ((0 : ℝ) + 2) < 0 := by
        rw [capProfile_eq_mul]
        nlinarith [capFactor_pos ((0 : ℝ) + 2)]
      have e : ((1 - s) • (y.1, (0 : ℝ)) + s • (0 : ℂ × ℝ)).2 = 0 := by simp
      rw [e] at h
      linarith [sq_nonneg ‖((1 - s) • (y.1, (0 : ℝ)) + s • (0 : ℂ × ℝ)).1‖]
    · rw [segment_eq_image] at hz
      obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hz
      dsimp only
      have e : (1 - s) • y + s • (y.1, (0 : ℝ)) = (y.1, (1 - s) * y.2) := by
        refine Prod.ext ?_ (by simp)
        simp only [Prod.fst_add, Prod.smul_fst, ← add_smul]
        simp
      rw [e]
      refine ⟨fun h => absurd h h1.ne, fun _ h => ?_⟩
      linarith [antitone_capProfile
        (show y.2 + 2 ≤ (1 - s) * y.2 + 2 by nlinarith)]
  have hDown : ∀ y : ℂ × ℝ, -5 < y.2 → y.2 < 0 → ‖y.1‖ ^ 2 < capProfile (y.2 + 2) →
      (κ y ∈ F₀ '' roundBall ↔ κ ((0 : ℂ), (-4 : ℝ)) ∈ F₀ '' roundBall) := by
    intro y h1 h2 h3
    have hn : ‖y.1‖ < 1 := by nlinarith [capProfile_le_one (y.2 + 2), norm_nonneg y.1]
    have hy : y ∈ cutBox ε := mem_cutBox hε hn.le h1.le (by linarith)
    have hy4 : (y.1, (-4 : ℝ)) ∈ cutBox ε := mem_cutBox hε hn.le (by norm_num) (by norm_num)
    rw [← hseg hy4 hy fun z hz => ?_, hseg hy4 (mem_cutBox (p := ((0 : ℂ), (-4 : ℝ))) hε
      (by simp) (by norm_num) (by norm_num)) fun z hz => ?_]
    · rw [segment_eq_image] at hz
      obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hz
      dsimp only
      have hn' : ‖((1 - s) • (y.1, (-4 : ℝ)) + s • ((0 : ℂ), (-4 : ℝ))).1‖ < 1 := by
        simp only [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero, norm_smul,
          Real.norm_of_nonneg (sub_nonneg.2 hs1)]
        nlinarith [norm_nonneg y.1]
      have e : ((1 - s) • (y.1, (-4 : ℝ)) + s • ((0 : ℂ), (-4 : ℝ))).2 = -4 := by simp; ring
      exact ⟨fun h => absurd h hn'.ne, fun h => by rw [e] at h; norm_num at h⟩
    · rw [segment_eq_image] at hz
      obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hz
      dsimp only
      have e : (1 - s) • (y.1, (-4 : ℝ)) + s • y = (y.1, (1 - s) * (-4) + s * y.2) := by
        refine Prod.ext ?_ (by simp)
        simp only [Prod.fst_add, Prod.smul_fst, ← add_smul]
        simp
      rw [e]
      refine ⟨fun h => absurd h hn.ne, fun hz hcap => ?_⟩
      dsimp at hcap hz
      rcases le_total (-4) y.2 with h | h
      · linarith [antitone_capProfile
          (show (1 - s) * (-4) + s * y.2 + 2 ≤ y.2 + 2 by nlinarith)]
      · nlinarith
  -- points of the ball near the top of the cap are below it
  refine (hDown p hp hp' hlt).2 ?_
  have htop : κ ((0 : ℂ), (-1 : ℝ)) ∈ F₀ '' roundSphere := hS ▸ Or.inr (mem_image_of_mem _
    ⟨by norm_num, by rw [capProfile_eq_mul]; norm_num⟩)
  obtain ⟨s, hs, hse⟩ := htop
  have hsrc : ((0 : ℂ), (-1 : ℝ)) ∈ κ.source :=
    hbox (mem_cutBox hε (by simp) (by norm_num) (by norm_num))
  have hopen : IsOpen (κ '' (κ.source ∩ ball (0 : ℂ) 1 ×ˢ Ioo (-3 / 2 : ℝ) (-1 / 2))) :=
    κ.isOpen_image_source_inter (isOpen_ball.prod isOpen_Ioo)
  have hc : ContinuousAt (fun t : ℝ => F₀ (t • s)) 1 := by
    refine (F₀.continuousAt (by rw [hF]; exact mem_univ _)).comp ?_
    exact (continuous_id.smul continuous_const).continuousAt
  have hev : ∀ᶠ t : ℝ in 𝓝 1,
      F₀ (t • s) ∈ κ '' (κ.source ∩ ball (0 : ℂ) 1 ×ˢ Ioo (-3 / 2 : ℝ) (-1 / 2)) :=
    hc.preimage_mem_nhds (hopen.mem_nhds (by
      rw [one_smul, hse]
      exact mem_image_of_mem _ ⟨hsrc, mem_ball_self one_pos, by norm_num⟩))
  obtain ⟨t, ⟨y, ⟨-, hy1, hy2, hy3⟩, hye⟩, ht0, ht1⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))).exists
  rw [mem_ball_zero_iff] at hy1
  have hball : sqNorm (t • s) < 1 := by
    have hs' : ‖s.1‖ ^ 2 + s.2 ^ 2 = 1 := hs
    show ‖t • s.1‖ ^ 2 + (t • s.2) ^ 2 < 1
    rw [norm_smul, Real.norm_of_nonneg ht0.le, smul_eq_mul]
    have htt : t * t < 1 := by nlinarith
    nlinarith
  have hyB : κ y ∈ F₀ '' roundBall := hye ▸ mem_image_of_mem F₀ hball
  rcases lt_trichotomy (capProfile (y.2 + 2)) (‖y.1‖ ^ 2) with h | h | h
  · exact absurd hyB (hUp y hy1 hy2 (by linarith) h)
  · have hyS : κ y ∈ F₀ '' roundSphere :=
      hS ▸ Or.inr (mem_image_of_mem _ ⟨by linarith, by rw [sub_neg_eq_add]; exact h.symm⟩)
    obtain ⟨u, hu, hue⟩ := hyS
    rw [hye] at hue
    have hut := F₀.injOn (by rw [hF]; exact mem_univ _) (by rw [hF]; exact mem_univ _) hue
    exact absurd (show sqNorm (t • s) = 1 from hut ▸ hu) hball.ne
  · exact (hDown y (by linarith) (by linarith) h).1 hyB

/-- When the middle of the box is outside a ball bounded by the capped lower half, a turn of the
ball makes it read as the puck near the upper hemisphere. -/
theorem exists_turn_eq_puck (hε : 0 < ε) (hbox : cutBox ε ⊆ κ.source)
    (hκ : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) I ∞ κ κ.source)
    (hκ' : ContMDiffOn I 𝓘(ℝ, ℂ × ℝ) ∞ κ.symm κ.target) (hF : F₀.source = univ)
    (hF₀ : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) I ∞ F₀ F₀.source)
    (hF₀' : ContMDiffOn I 𝓘(ℝ, ℂ × ℝ) ∞ F₀.symm F₀.target)
    (hQ : ∀ p ∈ cutBox ε, κ p ∈ Q ↔ p ∈ cylinder (Icc (-5) (-2)))
    (hS : F₀ '' roundSphere = Q ∪ κ '' capAbove (-2))
    (h0 : κ 0 ∉ F₀ '' {p | sqNorm p ≤ 1}) {G : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}
    (hG2 : ∀ p, (G p).2 = -5 / 2 + 3 / 2 * p.2)
    (hG : ∀ p, ∃ c : ℝ, 0 < c ∧
      ‖(G p).1‖ ^ 2 - capProfile (-3 - (G p).2) * capProfile ((G p).2 + 2) = c * (sqNorm p - 1)) :
    ∃ (θ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) (N : Set (ℂ × ℝ)), θ '' roundSphere = roundSphere ∧
      θ '' {p | sqNorm p ≤ 1} = {p | sqNorm p ≤ 1} ∧ IsOpen N ∧
      roundSphere ∩ {u | 0 ≤ u.2} ⊆ N ∧ ∀ u ∈ N, G u ∈ κ.source ∧ F₀ (θ u) = κ (G u) := by
  set q : ℝ → ℝ := fun z => capProfile (-3 - z) * capProfile (z + 2) with hq
  have hsign : ∀ u, (sqNorm u = 1 ↔ ‖(G u).1‖ ^ 2 = q (G u).2) ∧
      (sqNorm u < 1 ↔ ‖(G u).1‖ ^ 2 < q (G u).2) :=
    fun u => by
      obtain ⟨c, hc, e⟩ := hG u
      simp only [hq]
      refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩ <;> nlinarith
  have hqe : ∀ z, -3 ≤ z → q z = capProfile (z + 2) := fun z hz => by
    simp only [hq]; rw [capProfile_of_nonpos (by linarith : -3 - z ≤ 0), one_mul]
  have hql : ∀ z, z < -3 → q z < 1 := fun z hz => by
    simp only [hq]
    rw [capProfile_of_nonpos (show z + 2 ≤ 0 by linarith), mul_one]
    exact capProfile_lt_one (by linarith)
  have hGz : ∀ u, sqNorm u ≤ 1 → (G u).2 ∈ Icc (-4 : ℝ) (-1) := fun u hu => by
    rw [sqNorm] at hu
    rw [hG2]
    constructor <;> nlinarith [sq_nonneg ‖u.1‖, sq_nonneg (u.2 - 1), sq_nonneg (u.2 + 1)]
  have hGb : ∀ u, sqNorm u ≤ 1 → G u ∈ cutBox ε := fun u hu => by
    have hz := hGz u hu
    refine mem_cutBox hε.le ?_ (by linarith [hz.1]) (by linarith [hz.2])
    have hq1 : q (G u).2 ≤ 1 := by
      rcases le_or_gt (-3) (G u).2 with h | h
      · rw [hqe _ h]; exact capProfile_le_one _
      · exact (hql _ h).le
    have : ‖(G u).1‖ ^ 2 ≤ q (G u).2 := (show sqNorm u ≤ 1 from hu).lt_or_eq.elim
      (fun h => ((hsign u).2.1 h).le) fun h => ((hsign u).1.1 h).le
    nlinarith [norm_nonneg (G u).1]
  -- the puck lies in the ball, so it reads there
  have hmem : ∀ u, sqNorm u ≤ 1 → κ (G u) ∈ F₀.target := fun u hu => by
    have hz := hGz u hu
    rcases lt_or_eq_of_le hu with h | h
    · have h' := (hsign u).2.1 h
      refine image_subset_iff.2 (fun a _ => F₀.map_source (hF ▸ mem_univ a))
        (below_mem_image_ball hε.le hbox hF hQ hS h0 (p := G u) (by linarith [hz.1])
          (by linarith [hz.2]) ?_)
      rcases le_or_gt (-3) (G u).2 with hz' | hz'
      · rwa [hqe _ hz'] at h'
      · rw [capProfile_of_nonpos (show (G u).2 + 2 ≤ 0 by linarith)]
        linarith [hql _ hz']
    · have h' := (hsign u).1.1 h
      rcases le_or_gt (-3) (G u).2 with hz' | hz'
      · rw [hqe _ hz'] at h'
        refine image_subset_iff.2 (fun a _ => F₀.map_source (hF ▸ mem_univ a))
          (show κ (G u) ∈ F₀ '' roundSphere from hS ▸ ?_)
        rcases le_or_gt (G u).2 (-2) with hz2 | hz2
        · refine Or.inl ((hQ _ (hGb u hu)).2 ⟨?_, by linarith [hz.1], hz2⟩)
          rwa [capProfile_of_nonpos (by linarith),
            pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at h'
        · exact Or.inr ⟨G u, ⟨hz2.le, by rwa [sub_neg_eq_add]⟩, rfl⟩
      · refine image_subset_iff.2 (fun a _ => F₀.map_source (hF ▸ mem_univ a))
          (below_mem_image_ball hε.le hbox hF hQ hS h0 (p := G u) (by linarith [hz.1])
            (by linarith [hz.2]) ?_)
        rw [capProfile_of_nonpos (show (G u).2 + 2 ≤ 0 by linarith), h']
        exact hql _ hz'
  set U₁ : Set (ℂ × ℝ) := G ⁻¹' (κ.source ∩ κ ⁻¹' F₀.target)
  have hU₁ : IsOpen U₁ := (κ.isOpen_inter_preimage F₀.open_target).preimage G.continuous
  set h₁ : ℂ × ℝ → ℂ × ℝ := fun u => F₀.symm (κ (G u))
  have hh₁ : ContDiffOn ℝ ∞ h₁ U₁ := contMDiffOn_iff_contDiffOn.1
    (hF₀'.comp (hκ.comp G.contDiff.contMDiff.contMDiffOn fun u hu => hu.1) fun u hu => hu.2)
  have hleft : ∀ u ∈ U₁, G.symm (κ.symm (F₀ (h₁ u))) = u := fun u hu => by
    simp only [h₁]
    rw [F₀.right_inv hu.2, κ.left_inv hu.1, G.symm_apply_apply]
  have hd₁ : ∀ u ∈ U₁, Function.Injective (fderiv ℝ h₁ u) := fun u hu => by
    set V : Set (ℂ × ℝ) := F₀.source ∩ F₀ ⁻¹' κ.target
    have hV : IsOpen V := F₀.isOpen_inter_preimage κ.open_target
    have hk : ContDiffOn ℝ ∞ (fun v => G.symm (κ.symm (F₀ v))) V := contMDiffOn_iff_contDiffOn.1
      (G.symm.contDiff.contMDiff.comp_contMDiffOn
        (hκ'.comp (hF₀.mono inter_subset_left) fun v hv => hv.2))
    have huV : h₁ u ∈ V := ⟨F₀.map_target hu.2, by
      show F₀ (F₀.symm (κ (G u))) ∈ κ.target
      rw [F₀.right_inv hu.2]
      exact κ.map_source hu.1⟩
    have h1 := ((hh₁.differentiableOn (by simp)).differentiableAt (hU₁.mem_nhds hu)).hasFDerivAt
    have h2 := ((hk.differentiableOn (by simp)).differentiableAt (hV.mem_nhds huV)).hasFDerivAt
    have h3 : HasFDerivAt ((fun v => G.symm (κ.symm (F₀ v))) ∘ h₁)
        (ContinuousLinearMap.id ℝ (ℂ × ℝ)) u :=
      (hasFDerivAt_id u).congr_of_eventuallyEq (eventually_of_mem (hU₁.mem_nhds hu) hleft)
    have h4 := (h2.comp u h1).unique h3
    refine Function.LeftInverse.injective (g := fderiv ℝ (fun v => G.symm (κ.symm (F₀ v))) (h₁ u))
      fun v => ?_
    exact congrArg (fun L : (ℂ × ℝ) →L[ℝ] (ℂ × ℝ) => L v) h4
  -- a global diffeomorphism which is that near the ball
  let L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℂ × ℝ := Knot.cylCoord
  have hLball : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, sqNorm (L x) ≤ 1 :=
    fun x hx => by
      rw [Knot.sqNorm_cylCoord, sq_le_one_iff₀ (norm_nonneg _)]
      exact mem_closedBall_zero_iff.1 hx
  obtain ⟨H', hH'⟩ := exists_diffeomorph_eqOn_closedBall (h := fun x => L.symm (h₁ (L x)))
    (hU₁.preimage L.continuous)
    (fun x hx => ⟨hbox (hGb _ (hLball x hx)), hmem _ (hLball x hx)⟩)
    (L.symm.contDiff.comp_contDiffOn (hh₁.comp L.contDiff.contDiffOn fun x hx => hx))
    (fun a ha b hb hab => L.injective (by
      have := congrArg (fun v => G.symm (κ.symm (F₀ v))) (L.symm.injective hab)
      simpa [hleft _ ha, hleft _ hb] using this))
    fun x hx => by
      have h := (L.symm.hasFDerivAt.comp x
        ((((hh₁.differentiableOn (by simp)).differentiableAt (hU₁.mem_nhds hx)).hasFDerivAt).comp x
          L.hasFDerivAt)).fderiv
      simp only [Function.comp_def] at h
      rw [h]
      exact L.symm.injective.comp ((hd₁ _ hx).comp L.injective)
  obtain ⟨U₂, hU₂, hBU₂, hU₂e⟩ := eventually_nhdsSet_iff_exists.1 hH'
  set Hg : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) :=
    (L.symm.toDiffeomorph.trans H').trans L.toDiffeomorph
  have hHg : ∀ u, L.symm u ∈ U₂ → Hg u = h₁ u := fun u hu => by
    show L (H' (L.symm u)) = h₁ u
    rw [hU₂e _ hu, L.apply_symm_apply, L.apply_symm_apply]
  -- the region of the box about the upper half of the puck
  set U₀ : Set (ℂ × ℝ) := ball 0 (1 + ε) ×ˢ Ioo (-11 / 4 : ℝ) 0
  have hU₀ : IsOpen U₀ := isOpen_ball.prod isOpen_Ioo
  have hU₀box : U₀ ⊆ cutBox ε := fun p hp => ⟨ball_subset_closedBall hp.1,
    by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hU₀S : ∀ p ∈ U₀, κ p ∈ Q ∪ κ '' capAbove (-2) ↔ ‖p.1‖ ^ 2 = q p.2 := fun p hp => by
    rw [hqe _ (by linarith [hp.2.1])]
    constructor
    · rintro (h | ⟨y, hy, hye⟩)
      · have h' := (hQ p (hU₀box hp)).1 h
        rw [h'.1, one_pow, capProfile_of_nonpos (by linarith [h'.2.2])]
      · obtain ⟨hz, hn⟩ := mem_capAbove_bounds hy
        obtain rfl := κ.injOn (hbox (mem_cutBox hε.le hn (by linarith [hz.1])
          (by linarith [hz.2]))) (hbox (hU₀box hp)) hye
        simpa [sub_neg_eq_add] using hy.2
    · intro h
      rcases le_or_gt p.2 (-2) with hz | hz
      · refine Or.inl ((hQ p (hU₀box hp)).2 ⟨?_, by linarith [hp.2.1], hz⟩)
        rwa [capProfile_of_nonpos (by linarith), pow_eq_one_iff_of_nonneg (norm_nonneg _)
          two_ne_zero] at h
      · exact Or.inr (mem_image_of_mem _ ⟨hz.le, by rw [sub_neg_eq_add]; exact h⟩)
  set U : Set (ℂ × ℝ) := G ⁻¹' U₀ ∩ L.symm ⁻¹' U₂ ∩ U₁
  have hU : IsOpen U :=
    ((hU₀.preimage G.continuous).inter (hU₂.preimage L.symm.continuous)).inter hU₁
  set A : Set (ℂ × ℝ) := roundSphere ∩ {u | 0 ≤ u.2}
  have hAU : A ⊆ U := fun u hu => by
    have hu1 : sqNorm u = 1 := hu.1
    have hu2 : 0 ≤ u.2 := hu.2
    have hz := hGz u hu1.le
    have h2 := hG2 u
    refine ⟨⟨⟨?_, by linarith, by linarith [hz.2]⟩, hBU₂ (mem_closedBall_zero_iff.2 ?_)⟩,
      hbox (hGb u hu1.le), hmem u hu1.le⟩
    · rw [mem_ball_zero_iff]
      linarith [mem_closedBall_zero_iff.1 (show G u ∈ cutBox 0 from ⟨mem_closedBall_zero_iff.2
        (by
          have h3 := (hsign u).1.1 hu.1
          rw [hqe _ (by linarith)] at h3
          nlinarith [capProfile_le_one ((G u).2 + 2), norm_nonneg (G u).1]),
        by linarith [hz.1], by linarith [hz.2]⟩).1]
    · rw [← sq_le_one_iff₀ (norm_nonneg _), ← Knot.sqNorm_cylCoord]
      exact (congrArg sqNorm (L.apply_symm_apply u)).le.trans hu1.le
  obtain ⟨θ, hθ, hθA⟩ := exists_sphere_germ (h := Hg) (t := 0) (by norm_num) hU hAU
    (fun u hu => by
      rw [hHg u hu.1.2, (hsign u).1, ← hU₀S _ hu.1.1, ← hS]
      exact ⟨fun h => ⟨_, h, F₀.right_inv hu.2.2⟩, fun ⟨v, hv, hve⟩ => by
        show sqNorm (F₀.symm (κ (G u))) = 1
        rw [← hve, F₀.left_inv (hF ▸ mem_univ v)]; exact hv⟩)
    (fun u hu hlt => by
      rw [hHg u hu.1.2]
      have h3 := (hsign u).2.1 hlt
      rw [hqe _ (by linarith [hu.1.1.2.1])] at h3
      obtain ⟨v, hv, hve⟩ := below_mem_image_ball hε.le hbox hF hQ hS h0 (p := G u)
        (by linarith [hu.1.1.2.1]) hu.1.1.2.2 h3
      show sqNorm (F₀.symm (κ (G u))) < 1
      rw [← hve, F₀.left_inv (hF ▸ mem_univ v)]; exact hv)
  have hθe : θ '' roundExterior = roundExterior := by
    simpa using image_exterior_eq (Φ' := θ) (Φ := Diffeomorph.refl _ _ _) (by simpa using hθ)
  have hθle : θ '' {p | sqNorm p ≤ 1} = {p | sqNorm p ≤ 1} := by
    have e : {p : ℂ × ℝ | sqNorm p ≤ 1} = roundExteriorᶜ := by ext p; simp [roundExterior]
    rw [e, image_compl_eq (f := ⇑θ) θ.bijective, hθe]
  obtain ⟨N, hN, hAN, hNe⟩ := eventually_nhdsSet_iff_exists.1 hθA
  refine ⟨θ, N ∩ U, hθ, hθle, hN.inter hU, subset_inter hAN hAU, fun u hu => ⟨hu.2.2.1, ?_⟩⟩
  · show F₀ (θ u) = κ (G u)
    rw [hNe u hu.1, hHg u hu.2.1.2]
    exact F₀.right_inv hu.2.2.2

omit [NormedSpace ℝ E] [ChartedSpace H M] in
/-- The capped upper half, the cylinder above the cap and the middle of the box lie on one side of
the sphere of the capped lower half. -/
theorem upper_subset_ball_or_compl (hε : 0 ≤ ε) (hbox : cutBox ε ⊆ κ.source) (hF : F₀.source = univ)
    (hPb : ∀ p ∈ cutBox ε, κ p ∈ P ↔ p ∈ cylinder (Icc 2 5))
    (hQ : ∀ p ∈ cutBox ε, κ p ∈ Q ↔ p ∈ cylinder (Icc (-5) (-2))) (hPQ : Disjoint P Q)
    (hPc : IsPreconnected (P ∪ κ '' capBelow 2))
    (hS : F₀ '' roundSphere = Q ∪ κ '' capAbove (-2)) :
    insert (κ 0) (P ∪ κ '' cylinder (Ioc (-2) 2)) ⊆ F₀ '' roundBall ∨
      insert (κ 0) (P ∪ κ '' cylinder (Ioc (-2) 2)) ⊆ (F₀ '' {p | sqNorm p ≤ 1})ᶜ := by
  set A : Set (ℂ × ℝ) := {0} ×ˢ Icc (0 : ℝ) 1
  set C : Set (ℂ × ℝ) := sphere (0 : ℂ) 1 ×ˢ Ioc (-2 : ℝ) 2
  have hC : cylinder (Ioc (-2) 2) = C := by ext p; simp [cylinder, C]
  have hAb : A ⊆ cutBox ε := fun p hp => mem_cutBox hε (by rw [show p.1 = 0 from hp.1]; simp)
    (by linarith [hp.2.1]) (by linarith [hp.2.2])
  have hCb : C ⊆ cutBox ε := fun p hp => mem_cutBox hε (mem_sphere_zero_iff_norm.1 hp.1).le
    (by linarith [hp.2.1]) (by linarith [hp.2.2])
  have hK : ∀ p ∈ capBelow 2, p ∈ cutBox ε ∧ -2 < p.2 ∧ capProfile (p.2 + 2) < 0 := fun p hp => by
    obtain ⟨hz, hn⟩ := mem_capBelow_bounds hp
    refine ⟨mem_cutBox hε hn (by linarith [hz.1]) (by linarith [hz.2]), by linarith [hz.1], ?_⟩
    rw [capProfile_eq_mul]
    nlinarith [capFactor_pos (p.2 + 2), hz.1]
  have hY : IsPreconnected ((P ∪ κ '' capBelow 2) ∪ κ '' A ∪ κ '' C) := by
    refine (IsPreconnected.union (κ ((0 : ℂ), (1 : ℝ)))
      (Or.inr (mem_image_of_mem _ axis_one_mem_capBelow))
      (mem_image_of_mem κ (show ((0 : ℂ), (1 : ℝ)) ∈ A from ⟨rfl, by norm_num⟩)) hPc
      ((isPreconnected_singleton.prod
        isPreconnected_Icc).image κ (κ.continuousOn.mono (hAb.trans hbox)))).union
      (κ ((1 : ℂ), (2 : ℝ))) (Or.inl (Or.inr (mem_image_of_mem _ ⟨le_refl (2 : ℝ), by
        rw [capProfile_of_nonpos (by norm_num)]; simp⟩)))
      (mem_image_of_mem κ (show ((1 : ℂ), (2 : ℝ)) ∈ C from ⟨by simp, by norm_num⟩)) ?_
    exact ((isPreconnected_sphere (by simp [Complex.rank_real_complex]) 0 1).prod
      isPreconnected_Ioc).image κ (κ.continuousOn.mono (hCb.trans hbox))
  have hd : Disjoint ((P ∪ κ '' capBelow 2) ∪ κ '' A ∪ κ '' C) (F₀ '' roundSphere) := by
    rw [hS]
    refine disjoint_left.2 ?_
    rintro y (((hy | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩)
    · rintro (hy' | ⟨b, hb, rfl⟩)
      · exact disjoint_left.1 hPQ hy hy'
      · obtain ⟨hz, hn⟩ := mem_capAbove_bounds hb
        have h := (hPb b (mem_cutBox hε hn (by linarith [hz.1]) (by linarith [hz.2]))).1 hy
        linarith [h.2.1, hz.2]
    · obtain ⟨hb, hz, hneg⟩ := hK a ha
      exact not_mem_capped_lower hε hbox hQ hb (fun _ => hz) fun _ h => by
        linarith [sq_nonneg ‖a.1‖]
    · refine not_mem_capped_lower hε hbox hQ (hAb ha) (fun _ => by linarith [ha.2.1]) fun _ h => ?_
      have : capProfile (a.2 + 2) < 0 := by
        rw [capProfile_eq_mul]
        nlinarith [capFactor_pos (a.2 + 2), ha.2.1]
      linarith [sq_nonneg ‖a.1‖]
    · refine not_mem_capped_lower hε hbox hQ (hCb ha) (fun _ => ha.2.1) fun _ h => ?_
      rw [mem_sphere_zero_iff_norm.1 ha.1, one_pow] at h
      exact (capProfile_lt_one (by linarith [ha.2.1])).ne h.symm
  have hsub : insert (κ 0) (P ∪ κ '' cylinder (Ioc (-2) 2)) ⊆
      (P ∪ κ '' capBelow 2) ∪ κ '' A ∪ κ '' C := by
    rw [hC]
    rintro y (rfl | hy | hy)
    · exact Or.inl (Or.inr (mem_image_of_mem _ ⟨rfl, by norm_num⟩))
    · exact Or.inl (Or.inl (Or.inl hy))
    · exact Or.inr hy
  exact (subset_ball_or_compl hF hY hd).imp hsub.trans hsub.trans

/-- When the middle of the box is outside the ball of the capped lower half, a diffeomorphism
supported in an open set which holds the ball and the box carries the surface onto its capped
upper half. -/
theorem exists_diffeomorph_pushAcross (hε : 0 < ε) (hbox : cutBox ε ⊆ κ.source)
    (hκ : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) I ∞ κ κ.source)
    (hκ' : ContMDiffOn I 𝓘(ℝ, ℂ × ℝ) ∞ κ.symm κ.target) (hF : F₀.source = univ)
    (hF₀ : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) I ∞ F₀ F₀.source)
    (hF₀' : ContMDiffOn I 𝓘(ℝ, ℂ × ℝ) ∞ F₀.symm F₀.target) {O : Set M} (hO : IsOpen O)
    (hκO : κ '' cutBox ε ⊆ O) (hFO : F₀ '' {p | sqNorm p ≤ 1} ⊆ O) (hP : IsCompact P)
    (hPb : ∀ p ∈ cutBox ε, κ p ∈ P ↔ p ∈ cylinder (Icc 2 5))
    (hQ : ∀ p ∈ cutBox ε, κ p ∈ Q ↔ p ∈ cylinder (Icc (-5) (-2))) (hPQ : Disjoint P Q)
    (hPc : IsPreconnected (P ∪ κ '' capBelow 2))
    (hS : F₀ '' roundSphere = Q ∪ κ '' capAbove (-2))
    (h0 : κ 0 ∉ F₀ '' {p | sqNorm p ≤ 1}) :
    ∃ Ψ : M ≃ₘ^∞⟮I, I⟯ M, (∀ y ∉ O, Ψ y = y) ∧
      Ψ '' (P ∪ κ '' cylinder (Icc (-2) 2) ∪ Q) = P ∪ κ '' capBelow 2 := by
  obtain ⟨G, hG2, -, hG⟩ := exists_puck
  set q : ℝ → ℝ := fun z => capProfile (-3 - z) * capProfile (z + 2) with hq
  have hsign : ∀ u, (sqNorm u = 1 ↔ ‖(G u).1‖ ^ 2 = q (G u).2) ∧
      (sqNorm u < 1 ↔ ‖(G u).1‖ ^ 2 < q (G u).2) ∧
      (1 ≤ sqNorm u ↔ q (G u).2 ≤ ‖(G u).1‖ ^ 2) :=
    fun u => by
      obtain ⟨c, hc, e⟩ := hG u
      simp only [hq]
      refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
      all_goals nlinarith
  have hqe : ∀ z, -3 ≤ z → q z = capProfile (z + 2) := fun z hz => by
    simp only [hq]; rw [capProfile_of_nonpos (by linarith : -3 - z ≤ 0), one_mul]
  set A : Set (ℂ × ℝ) := roundSphere ∩ {u | 0 ≤ u.2}
  obtain ⟨θ, N, hθ, hθle, hN, hAN, hFG⟩ :=
    exists_turn_eq_puck hε hbox hκ hκ' hF hF₀ hF₀' hQ hS h0 hG2 hG
  let F : OpenPartialHomeomorph (ℂ × ℝ) M := θ.toHomeomorph.toOpenPartialHomeomorph.trans F₀
  have hFu : F.source = univ := by ext u; simp [F, hF]
  have hFs : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) I ∞ F F.source :=
    (hF₀.comp θ.contDiff.contMDiff.contMDiffOn fun u _ => hF ▸ mem_univ _).congr fun u _ => rfl
  have hFs' : ContMDiffOn I 𝓘(ℝ, ℂ × ℝ) ∞ F.symm F.target :=
    (θ.symm.contDiff.contMDiff.comp_contMDiffOn (hF₀'.mono fun y hy => hy.1)).congr fun u _ => rfl
  have hFS : F '' roundSphere = Q ∪ κ '' capAbove (-2) := by
    show (F₀ ∘ θ) '' _ = _
    rw [image_comp, hθ, hS]
  have hFB : F '' {p | sqNorm p ≤ 1} = F₀ '' {p | sqNorm p ≤ 1} := by
    show (F₀ ∘ θ) '' _ = _
    rw [image_comp, hθle]
  have hFsrc : ∀ u, u ∈ F.source := fun u => hFu ▸ mem_univ u
  replace hFG : ∀ u ∈ N, G u ∈ κ.source ∧ F u = κ (G u) := hFG
  have hcyl : cylinder (Icc (-5 / 2) 2) ⊆ cutBox ε := fun p hp =>
    mem_cutBox hε.le hp.1.le (by linarith [hp.2.1]) (by linarith [hp.2.2])
  -- the outside part
  set C : Set M := P ∪ κ '' cylinder (Icc (-5 / 2) 2)
  have hC : IsClosed C := by
    have e : cylinder (Icc (-5 / 2) 2) = sphere (0 : ℂ) 1 ×ˢ Icc (-5 / 2 : ℝ) 2 := by
      ext p; simp [cylinder]
    refine hP.isClosed.union (IsCompact.isClosed ?_)
    rw [e] at hcyl ⊢
    exact ((isCompact_sphere 0 1).prod isCompact_Icc).image_of_continuousOn
      (κ.continuousOn.mono (hcyl.trans hbox))
  have hPout : ∀ y ∈ P ∪ κ '' cylinder (Ioc (-2) 2), y ∉ F₀ '' {p | sqNorm p ≤ 1} := fun y hy =>
    ((upper_subset_ball_or_compl hε.le hbox hF hPb hQ hPQ hPc hS).resolve_left fun h => h0
      (image_mono (fun u (hu : sqNorm u < 1) => hu.le) (h (mem_insert _ _)))) (Or.inr hy)
  -- points of the upper hemisphere
  have hcylA : ∀ p ∈ cylinder (Icc (-5 / 2) (-2)), ∃ u ∈ A, G u = p := fun y hy => by
    refine ⟨G.symm y, ⟨(hsign _).1.2 ?_, ?_⟩, G.apply_symm_apply y⟩
    · rw [G.apply_symm_apply, hqe _ (by linarith [hy.2.1]),
        capProfile_of_nonpos (by linarith [hy.2.2]), hy.1, one_pow]
    · have := hG2 (G.symm y)
      rw [G.apply_symm_apply] at this
      show 0 ≤ (G.symm y).2
      linarith [hy.2.1]
  have hGbox : ∀ u, sqNorm u ≤ 1 → G u ∈ ball (0 : ℂ) (1 + ε) ×ˢ Ioo (-5 : ℝ) 5 := fun u hu => by
    have hu' : ‖u.1‖ ^ 2 + u.2 ^ 2 ≤ 1 := hu
    have hq' : ‖(G u).1‖ ^ 2 ≤ q (G u).2 := by
      rcases (show sqNorm u ≤ 1 from hu).lt_or_eq with h | h
      · exact ((hsign u).2.1.1 h).le
      · exact ((hsign u).1.1 h).le
    have h2 := hG2 u
    have hu2 : |u.2| ≤ 1 :=
      abs_le.2 ⟨by nlinarith [sq_nonneg ‖u.1‖], by nlinarith [sq_nonneg ‖u.1‖]⟩
    rw [abs_le] at hu2
    refine ⟨mem_ball_zero_iff.2 ?_, by rw [h2]; constructor <;> linarith [hu2.1, hu2.2]⟩
    have hq1 : q (G u).2 ≤ 1 := by
      simp only [hq]
      have : 0 ≤ capProfile ((G u).2 + 2) := by
        rw [capProfile_eq_mul]
        exact mul_nonneg (by rw [h2]; linarith [hu2.2]) (capFactor_pos _).le
      calc _ ≤ 1 * capProfile ((G u).2 + 2) :=
            mul_le_mul_of_nonneg_right (capProfile_le_one _) this
        _ ≤ 1 := by rw [one_mul]; exact capProfile_le_one _
    nlinarith [norm_nonneg (G u).1]
  have hFc : Continuous F := continuousOn_univ.1 (hFu ▸ F.continuousOn)
  set W : Set (ℂ × ℝ) :=
    ((F ⁻¹' Cᶜ ∪ N) ∩ F ⁻¹' O) ∩ G ⁻¹' (ball 0 (1 + ε) ×ˢ Ioo (-5) 5)
  have hW : IsOpen W := (((hC.isOpen_compl.preimage hFc).union hN).inter
    (hO.preimage hFc)).inter ((isOpen_ball.prod isOpen_Ioo).preimage G.continuous)
  have hBW : {u : ℂ × ℝ | sqNorm u ≤ 1} ⊆ W := fun u hu => by
    refine ⟨⟨?_, hFO (hFB ▸ mem_image_of_mem F hu)⟩, hGbox u hu⟩
    by_cases hFu' : F u ∈ C
    · refine Or.inr ?_
      have hnot : F u ∉ P ∪ κ '' cylinder (Ioc (-2) 2) :=
        fun h => hPout _ h (hFB ▸ mem_image_of_mem F hu)
      rcases hFu' with h | ⟨p, hp, hpe⟩
      · exact absurd (Or.inl h) hnot
      have hz : p.2 ≤ -2 := not_lt.1 fun hz => hnot (Or.inr ⟨p, ⟨hp.1, hz, hp.2.2⟩, hpe⟩)
      obtain ⟨v, hv, rfl⟩ := hcylA p ⟨hp.1, hp.2.1, hz⟩
      rw [← (hFG v (hAN hv)).2] at hpe
      exact F.injOn (hFsrc v) (hFsrc u) hpe ▸ hAN hv
    · exact Or.inl hFu'
  obtain ⟨sq, -, -, hsW, hsfix, hsK⟩ := exists_squeeze hN hAN hW hBW
  set D : Set (ℂ × ℝ) := G.symm '' cutBox ε
  have hD : IsCompact D := (isCompact_cutBox ε).image G.symm.continuous
  have hWD : W ⊆ D := fun u hu => ⟨G u, ⟨ball_subset_closedBall hu.2.1,
    hu.2.2.1.le, hu.2.2.2.le⟩, G.symm_apply_apply u⟩
  let eG : OpenPartialHomeomorph (ℂ × ℝ) M := G.toHomeomorph.toOpenPartialHomeomorph.trans κ
  have hDe : D ⊆ eG.source := by
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨mem_univ _, ?_⟩
    show G (G.symm p) ∈ κ.source
    rw [G.apply_symm_apply]
    exact hbox hp
  have hsW' : ∀ p ∉ D, sq p = p := fun p hp => hsW p fun h => hp (hWD h)
  have hsW'' : ∀ p ∉ W, sq.symm p = p := fun p hp => by
    conv_lhs => rw [← hsW p hp]
    exact sq.symm_apply_apply p
  obtain ⟨Ψ₁, hΨ₁, hΨ₁'⟩ := exists_diffeomorph_transplant hFs hFs' sq hD
    (fun u _ => hFsrc u) hsW'
  obtain ⟨Ψ₂, hΨ₂, hΨ₂'⟩ := exists_diffeomorph_transplant (e := eG)
    ((hκ.comp G.contDiff.contMDiff.contMDiffOn fun u hu => hu.2).congr fun u _ => rfl)
    ((G.symm.contDiff.contMDiff.comp_contMDiffOn (hκ'.mono fun y hy => hy.1)).congr
      fun u _ => rfl) sq.symm hD hDe fun p hp => hsW'' p fun h => hp (hWD h)
  have hfixC : ∀ v ∈ W, κ (G v) ∈ C → sq v = v := fun v hv hy => by
    have hb : G v ∈ cutBox ε :=
      ⟨ball_subset_closedBall hv.2.1, hv.2.2.1.le, hv.2.2.2.le⟩
    have hy' : ‖(G v).1‖ = 1 ∧ -5 / 2 ≤ (G v).2 := by
      rcases hy with hy | ⟨p, hp, hpe⟩
      · have h := (hPb _ hb).1 hy
        exact ⟨h.1, by linarith [h.2.1]⟩
      · obtain rfl := κ.injOn (hbox (hcyl hp)) (hbox hb) hpe
        exact ⟨hp.1, hp.2.1⟩
    refine hsfix _ (by linarith [hG2 v, hy'.2]) ((hsign _).2.2.2 ?_)
    rw [hqe _ (by linarith [hy'.2]), hy'.1, one_pow]
    exact capProfile_le_one _
  have hΨ₁C : ∀ y ∈ C, Ψ₁ y = y := fun y hy => by
    by_cases hm : y ∈ F '' D
    · obtain ⟨u, -, rfl⟩ := hm
      rw [hΨ₁ u (hFsrc u)]
      by_cases huW : u ∈ W
      · rcases huW.1.1 with h | h
        · exact absurd hy h
        · rw [hfixC u huW ((hFG u h).2 ▸ hy)]
      · rw [hsW u huW]
    · exact hΨ₁' y hm
  have hΨ₂C : ∀ y ∈ C, Ψ₂ y = y := fun y hy => by
    by_cases hm : y ∈ eG '' D
    · obtain ⟨u, hu, rfl⟩ := hm
      rw [hΨ₂ u (hDe hu)]
      by_cases huW : u ∈ W
      · conv_lhs => rw [← hfixC u huW hy, sq.symm_apply_apply]
      · rw [hsW'' u huW]
    · exact hΨ₂' y hm
  have hΨK : ∀ u ∈ roundSphere, u.2 < 0 → Ψ₂ (Ψ₁ (F u)) = κ (G u) := fun u hu hu0 => by
    obtain ⟨h1, h2⟩ := hFG _ (hsK u hu hu0)
    rw [hΨ₁ u (hFsrc u), h2]
    show Ψ₂ (eG (sq u)) = _
    rw [hΨ₂ _ ⟨mem_univ _, h1⟩, sq.symm_apply_apply]
    rfl
  have hΨO : ∀ y ∉ O, Ψ₂ (Ψ₁ y) = y := fun y hy => by
    have h1 : Ψ₁ y = y := by
      by_cases hm : y ∈ F '' D
      · obtain ⟨u, -, rfl⟩ := hm
        rw [hΨ₁ u (hFsrc u), hsW u fun h => hy h.1.2]
      · exact hΨ₁' y hm
    rw [h1]
    refine hΨ₂' y fun ⟨u, ⟨p, hp, hpu⟩, hye⟩ => hy (hκO ⟨p, hp, ?_⟩)
    rw [← hye, ← hpu]
    show κ p = κ (G (G.symm p))
    rw [G.apply_symm_apply]
  set K : Set (ℂ × ℝ) := roundSphere ∩ {u | u.2 < 0}
  have hdecomp : P ∪ κ '' cylinder (Icc (-2) 2) ∪ Q = C ∪ F '' K := by
    ext y
    constructor
    · rintro ((hy | ⟨p, hp, rfl⟩) | hy)
      · exact Or.inl (Or.inl hy)
      · exact Or.inl (Or.inr ⟨p, ⟨hp.1, by linarith [hp.2.1], hp.2.2⟩, rfl⟩)
      · obtain ⟨u, hu, rfl⟩ : y ∈ F '' roundSphere := hFS ▸ Or.inl hy
        rcases lt_or_ge u.2 0 with h | h
        · exact Or.inr ⟨u, ⟨hu, h⟩, rfl⟩
        · refine Or.inl (Or.inr ⟨G u, ?_, (hFG u (hAN ⟨hu, h⟩)).2.symm⟩)
          rw [(hFG u (hAN ⟨hu, h⟩)).2] at hy
          have hb := hGbox u (le_of_eq hu)
          have hm := (hQ _ ⟨ball_subset_closedBall hb.1, hb.2.1.le, hb.2.2.le⟩).1 hy
          exact ⟨hm.1, by rw [hG2]; linarith, by linarith [hm.2.2]⟩
    · rintro ((hy | ⟨p, hp, rfl⟩) | ⟨u, ⟨hu, hu0⟩, rfl⟩)
      · exact Or.inl (Or.inl hy)
      · rcases le_or_gt (-2) p.2 with h | h
        · exact Or.inl (Or.inr ⟨p, ⟨hp.1, h, hp.2.2⟩, rfl⟩)
        · exact Or.inr ((hQ p (hcyl hp)).2 ⟨hp.1, by linarith [hp.2.1], h.le⟩)
      · rcases (hFS ▸ mem_image_of_mem F hu : F u ∈ Q ∪ κ '' capAbove (-2)) with h | ⟨p, hp, hpe⟩
        · exact Or.inr h
        · exfalso
          obtain ⟨hz, -⟩ := mem_capAbove_bounds hp
          have hvA : G.symm p ∈ A := by
            refine ⟨(hsign _).1.2 ?_, ?_⟩
            · rw [G.apply_symm_apply, hqe _ (by linarith [hz.1])]
              simpa [sub_neg_eq_add] using hp.2
            · have := hG2 (G.symm p)
              rw [G.apply_symm_apply] at this
              show 0 ≤ (G.symm p).2
              linarith [hz.1]
          have e := (hFG _ (hAN hvA)).2
          rw [G.apply_symm_apply, hpe] at e
          have hu0' : u.2 < 0 := hu0
          rw [← F.injOn (hFsrc _) (hFsrc u) e] at hu0'
          exact not_le.2 hu0' hvA.2
  -- the shift in the box
  obtain ⟨χ, hχ, hχin, hχout, hχb⟩ : ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ x, ‖x‖ ≤ 1 → χ x = 5) ∧ (∀ x, 1 + ε ≤ ‖x‖ → χ x = 0) ∧ ∀ x, |χ x| ≤ 5 := by
    let b : ContDiffBump (0 : ℂ) := ⟨1, 1 + ε, one_pos, by linarith⟩
    refine ⟨fun x => 5 * b x, contDiff_const.mul b.contDiff, fun x hx => ?_, fun x hx => ?_,
      fun x => ?_⟩
    · show 5 * b x = _
      rw [b.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hx), mul_one]
    · show 5 * b x = _
      rw [b.zero_of_le_dist (by simpa [b] using hx), mul_zero]
    · show |5 * b x| ≤ _
      rw [abs_of_nonneg (mul_nonneg (by norm_num) b.nonneg)]
      linarith [b.le_one (x := x)]
  obtain ⟨T, hT1, hTm, hT2, hT3⟩ := exists_diffeomorph_shift hχ (S := 5) hχb
    (l := -9 / 2) (a := -21 / 5) (b := 11 / 5) (u := 9 / 2) (by norm_num) (by norm_num)
  have hTbox : ∀ p ∉ cutBox ε, T p = p := fun p hp => by
    refine hT3 p.1 p.2 ?_
    by_cases h : ‖p.1‖ < 1 + ε
    · refine Or.inr fun hm => hp ⟨mem_closedBall_zero_iff.2 h.le, ?_⟩
      exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
    · exact Or.inl (hχout _ (not_lt.1 h))
  obtain ⟨Ψ₃, hΨ₃, hΨ₃'⟩ := exists_diffeomorph_transplant hκ hκ' T (isCompact_cutBox ε) hbox hTbox
  refine ⟨(Ψ₁.trans Ψ₂).trans Ψ₃, fun y hy => ?_, ?_⟩
  · show Ψ₃ (Ψ₂ (Ψ₁ y)) = y
    rw [hΨO y hy, hΨ₃' y fun h => hy (hκO h)]
  show (Ψ₃ ∘ Ψ₂ ∘ Ψ₁) '' _ = _
  rw [image_comp, image_comp, hdecomp, image_union, image_congr hΨ₁C, image_id', image_union,
    image_congr hΨ₂C, image_id', ← image_comp, ← image_comp,
    image_congr (f := (Ψ₂ ∘ Ψ₁) ∘ F) (g := κ ∘ G) fun u hu => hΨK u hu.1 hu.2]
  -- the surface is now the upper half, the cylinder and a cap below it
  have hGK : C ∪ (κ ∘ G) '' K =
      P \ κ '' cutBox ε ∪ κ '' (cylinder (Icc (-3) 5) ∪ capBelow (-3)) := by
    ext y
    constructor
    · rintro ((hy | ⟨p, hp, rfl⟩) | ⟨u, ⟨hu, hu0⟩, rfl⟩)
      · by_cases hb : y ∈ κ '' cutBox ε
        · obtain ⟨p, hp, rfl⟩ := hb
          have h := (hPb p hp).1 hy
          exact Or.inr ⟨p, Or.inl ⟨h.1, by linarith [h.2.1], h.2.2⟩, rfl⟩
        · exact Or.inl ⟨hy, hb⟩
      · exact Or.inr ⟨p, Or.inl ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩, rfl⟩
      · have h2 := hG2 u
        have hu0 : u.2 < 0 := hu0
        have h3 := (hsign u).1.1 hu
        refine Or.inr ⟨G u, ?_, rfl⟩
        rcases le_or_gt (-3) (G u).2 with h | h
        · refine Or.inl ⟨?_, h, by linarith⟩
          rwa [hqe _ h, capProfile_of_nonpos (by linarith),
            pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at h3
        · refine Or.inr ⟨h.le, ?_⟩
          rw [h3]
          simp only [hq]
          rw [capProfile_of_nonpos (by linarith : (G u).2 + 2 ≤ 0), mul_one]
    · rintro (hy | ⟨p, hp | hp, rfl⟩)
      · exact Or.inl (Or.inl hy.1)
      · rcases le_or_gt p.2 2 with h | h
        · rcases le_or_gt (-5 / 2) p.2 with h' | h'
          · exact Or.inl (Or.inr ⟨p, ⟨hp.1, h', h⟩, rfl⟩)
          · refine Or.inr ⟨G.symm p, ⟨(hsign _).1.2 ?_, ?_⟩,
              congrArg κ (G.apply_symm_apply p)⟩
            · rw [G.apply_symm_apply, hqe _ hp.2.1, capProfile_of_nonpos (by linarith), hp.1,
                one_pow]
            · have := hG2 (G.symm p)
              rw [G.apply_symm_apply] at this
              show (G.symm p).2 < 0
              linarith
        · exact Or.inl (Or.inl ((hPb p (mem_cutBox hε.le hp.1.le (by linarith [hp.2.1])
            hp.2.2)).2 ⟨hp.1, h.le, hp.2.2⟩))
      · have hp1 : p.2 ≤ -3 := hp.1
        refine Or.inr ⟨G.symm p, ⟨(hsign _).1.2 ?_, ?_⟩, congrArg κ (G.apply_symm_apply p)⟩
        · rw [G.apply_symm_apply]
          simp only [hq]
          rw [capProfile_of_nonpos (by linarith : p.2 + 2 ≤ 0), mul_one]
          exact hp.2
        · have := hG2 (G.symm p)
          rw [G.apply_symm_apply] at this
          show (G.symm p).2 < 0
          linarith
  rw [hGK]
  -- the shift moves the cylinder and its cap up
  have hmove : ∀ (x : ℂ) (z : ℝ), ‖x‖ ≤ 1 → z ∈ Icc (-4 : ℝ) (-3) → T (x, z) = (x, z + 5) :=
    fun x z hx hz => by
      rw [hT2 x z ⟨by linarith [hz.1], by linarith [hz.2]⟩
        (by rw [hχin x hx]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩), hχin x hx]
  have h5 : ∀ x : ℂ, T (x, 5) = (x, 5) := fun x =>
    hT3 x 5 (Or.inr fun hm => by linarith [hm.2])
  have hcylT : ∀ x : ℂ, ‖x‖ = 1 → ∀ z, ((T (x, z)).2 ∈ Icc (2 : ℝ) 5 ↔ z ∈ Icc (-3 : ℝ) 5) := by
    intro x hx z
    have e1 : (T (x, -3)).2 = 2 := by
      rw [hmove x (-3) hx.le ⟨by norm_num, le_rfl⟩]; norm_num
    have e2 : (T (x, 5)).2 = 5 := by rw [h5]
    constructor
    · intro h
      exact ⟨(hTm x).le_iff_le.1 (show (T (x, -3)).2 ≤ (T (x, z)).2 by rw [e1]; exact h.1),
        (hTm x).le_iff_le.1 (show (T (x, z)).2 ≤ (T (x, 5)).2 by rw [e2]; exact h.2)⟩
    · intro h
      exact ⟨e1 ▸ (hTm x).monotone h.1, e2 ▸ (hTm x).monotone h.2⟩
  have hTimg : T '' (cylinder (Icc (-3) 5) ∪ capBelow (-3)) =
      cylinder (Icc 2 5) ∪ capBelow 2 := by
    ext y
    constructor
    · rintro ⟨w, hw | hw, rfl⟩
      · exact Or.inl ⟨by rw [hT1]; exact hw.1, (hcylT w.1 hw.1 w.2).2 hw.2⟩
      · obtain ⟨hz, hn⟩ := mem_capBelow_bounds hw
        refine Or.inr ?_
        rw [← Prod.mk.eta (p := w), hmove w.1 w.2 hn ⟨by linarith [hz.1], hz.2⟩]
        refine ⟨by linarith [hz.2], ?_⟩
        show ‖w.1‖ ^ 2 = _
        rw [hw.2]; congr 1; ring
    · rintro (hy | hy)
      · obtain ⟨w, hw⟩ : ∃ w, T w = y := T.surjective y
        have e : w.1 = y.1 := by rw [← hw, hT1]
        refine ⟨w, Or.inl ⟨e ▸ hy.1, (hcylT w.1 (e ▸ hy.1) w.2).1 ?_⟩, hw⟩
        rw [Prod.mk.eta, hw]; exact hy.2
      · obtain ⟨hz, hn⟩ := mem_capBelow_bounds hy
        refine ⟨(y.1, y.2 - 5), Or.inr ⟨by linarith [hz.2], ?_⟩, ?_⟩
        · show ‖y.1‖ ^ 2 = _
          rw [hy.2]; congr 1; ring
        · rw [hmove _ _ hn ⟨by linarith [hz.1], by linarith [hz.2]⟩, sub_add_cancel]
  have hsub : cylinder (Icc (-3) 5) ∪ capBelow (-3) ⊆ cutBox ε := by
    rintro p (hp | hp)
    · exact mem_cutBox hε.le hp.1.le (by linarith [hp.2.1]) hp.2.2
    · obtain ⟨hz, hn⟩ := mem_capBelow_bounds hp
      exact mem_cutBox hε.le hn (by linarith [hz.1]) (by linarith [hz.2])
  rw [image_union, image_congr (g := id) fun y hy => hΨ₃' y hy.2, image_id, ← image_comp,
    image_congr (f := Ψ₃ ∘ κ) (g := κ ∘ T) fun p hp => hΨ₃ p (hbox (hsub hp)), image_comp, hTimg]
  ext y
  constructor
  · rintro (hy | ⟨p, hp | hp, rfl⟩)
    · exact Or.inl hy.1
    · exact Or.inl ((hPb p (mem_cutBox hε.le hp.1.le (by linarith [hp.2.1]) hp.2.2)).2 hp)
    · exact Or.inr ⟨p, hp, rfl⟩
  · rintro (hy | ⟨p, hp, rfl⟩)
    · by_cases hb : y ∈ κ '' cutBox ε
      · obtain ⟨p, hp, rfl⟩ := hb
        exact Or.inr ⟨p, Or.inl ((hPb p hp).1 hy), rfl⟩
      · exact Or.inl ⟨hy, hb⟩
    · exact Or.inr ⟨p, Or.inr hp, rfl⟩

end Canon.Alexander

end
