import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.Box

/-!
# Boxes below a single strand

At a point of the complement over which exactly one point of the link lies there are small boxes
that this strand cuts in two. Points moved to the left of the strand enter the positive half.

## Main results

* `Canon.Link.exists_simpleBox`
-/

noncomputable section

open Set Filter Topology
open scoped unitInterval ContDiff

namespace Canon.Link

variable (L : Link)

/-- Component `i` at parameter `t` lies over `q`, and nothing else does. -/
def OnlyUnder (i : Fin L.numComponents) (t : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : Prop :=
  L.Overlies i t q ∧ ∀ j u, L.Overlies j u q → j = i ∧ ∃ k : ℤ, u = t + k

/-- The frame of component `i` at parameter `t` and its straight normal line. -/
def normalFrame (i : Fin L.numComponents) (t : ℝ) (h : deriv (L.shadow i) t ≠ 0) : PlaneFrame where
  fst := L.shadow i
  snd b := L.shadow i t + b • turnLeft (deriv (L.shadow i) t)
  fstTime := t
  sndTime := 0
  fst_smooth := L.contDiff_shadow_infty i
  snd_smooth := contDiff_const.add (contDiff_id.smul contDiff_const)
  meets := by simp
  transverse := by
    rw [deriv_const_add, deriv_smul_const differentiableAt_id, deriv_id'', one_smul]
    exact (planeCross_turnLeft_pos h).ne'

/-- A set cut in two by the strand of component `i`, which alone lies over it. -/
structure SimpleBox (i : Fin L.numComponents) where
  /-- The points of the box. -/
  carrier : Set ↥L.complement
  /-- The parameter of the nearest point of the strand's shadow. -/
  param : ↥L.complement → ℝ
  /-- The signed distance to the strand's shadow, positive on the left. -/
  side : ↥L.complement → ℝ
  isOpen : IsOpen carrier
  isSimplyConnected : IsSimplyConnected carrier
  continuousOn_side : ContinuousOn side carrier
  overlies_iff : ∀ p ∈ carrier, ∀ j u,
    L.Overlies j u p.1 ↔ side p = 0 ∧ j = i ∧ ∃ k : ℤ, u = param p + k
  joined : ∀ p ∈ carrier, ∀ p' ∈ carrier, ∃ γ : Path p p', ∀ τ, γ τ ∈ carrier ∧
    param (γ τ) = AffineMap.lineMap (param p) (param p') (τ : ℝ) ∧
    side (γ τ) = AffineMap.lineMap (side p) (side p') (τ : ℝ)
  push_side : ∀ p ∈ carrier, side p = 0 → ∀ᶠ u in 𝓝 (0 : ℝ),
    ∀ h : L.push i (param p) u p.1 ∈ L.complement,
      (⟨_, h⟩ : ↥L.complement) ∈ carrier → u ≠ 0 → 0 < u * side ⟨_, h⟩
  exists_center : ∃ p ∈ carrier, side p = 0

namespace SimpleBox

variable {L} {i : Fin L.numComponents} (S : L.SimpleBox i) {p p' : ↥L.complement}

lemma mem_upperRegion_iff (hp : p ∈ S.carrier) : p ∈ L.upperRegion ↔ S.side p ≠ 0 := by
  refine ⟨fun h hs => h i (S.param p) ((S.overlies_iff p hp _ _).2 ⟨hs, rfl, 0, by simp⟩),
    fun h j u hu => h ((S.overlies_iff p hp j u).1 hu).1⟩

lemma onlyUnder (hp : p ∈ S.carrier) (hs : S.side p = 0) : L.OnlyUnder i (S.param p) p.1 :=
  ⟨(S.overlies_iff p hp _ _).2 ⟨hs, rfl, 0, by simp⟩, fun j u h =>
    ((S.overlies_iff p hp j u).1 h).2⟩

/-- Two points on the same side are joined in the box among the points seen from above. -/
lemma joinedIn (hp : p ∈ S.carrier) (hp' : p' ∈ S.carrier) (h : 0 < S.side p * S.side p') :
    JoinedIn (S.carrier ∩ L.upperRegion) p p' := by
  obtain ⟨γ, hγ⟩ := S.joined p hp p' hp'
  refine ⟨γ, fun τ => ⟨(hγ τ).1, (S.mem_upperRegion_iff (hγ τ).1).2 ?_⟩⟩
  rw [(hγ τ).2.2]
  exact lineMap_ne_zero_of_mul_pos h τ

end SimpleBox

variable {L}

/-- Small boxes cut by the only strand over a point exist around it. -/
theorem exists_simpleBox (hL : L.IsGeneric) {i : Fin L.numComponents} {t : ℝ} {q : ↥L.complement}
    (hq : L.OnlyUnder i t q.1) {O : Set ↥L.complement} (hO : O ∈ 𝓝 q) :
    ∃ S : L.SimpleBox i, q ∈ S.carrier ∧ S.carrier ⊆ O ∧ S.param q = t ∧ S.side q = 0 := by
  have hv : deriv (L.shadow i) t ≠ 0 := hL.immersed i t
  let F := L.normalFrame i t hv
  obtain ⟨r₀, hr₀, hbox⟩ := F.exists_box L
  obtain ⟨r₁, hr₁, hsign⟩ := F.exists_planeCross_mul_pos
  obtain ⟨r', hr', hside⟩ := F.eventually_side
  -- the strand stays above half way up
  set mid := (q.1 2 + L.curve i t 2) / 2
  have hmid : q.1 2 < mid ∧ mid < L.curve i t 2 := by
    have := hq.1.lt q.2
    constructor <;> simp only [mid] <;> linarith
  have hz : Continuous fun a => L.curve i a 2 := by
    have := (L.smooth i).continuous
    fun_prop
  obtain ⟨δ₀, hδ₀, hhigh⟩ := Metric.mem_nhds_iff.1
    (hz.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hmid.2))
  set δ := min (min r₀ δ₀) (min r₁ r')
  have hδ : 0 < δ := lt_min (lt_min hr₀ hδ₀) (lt_min hr₁ hr')
  let U : Fin L.numComponents → Set ℝ := fun j =>
    {u | j = i ∧ ∃ k : ℤ, |u - (t + k)| < δ}
  have hU : ∀ j, IsOpen (U j) := fun j => by
    by_cases hj : j = i
    · simp only [U, hj, true_and, ofPred_exists]
      exact isOpen_iUnion fun k => isOpen_lt (by fun_prop) continuous_const
    · simp [U, hj]
  have hnear := L.eventually_overlies hU (fun j u m ⟨hj, k, hk⟩ => ⟨hj, k + m, by
      push_cast; convert hk using 2; ring⟩)
    fun j u hu => ⟨(hq.2 j u hu).1, by
      obtain ⟨k, rfl⟩ := (hq.2 j u hu).2
      exact ⟨k, by simpa using hδ⟩⟩
  have hlow : ∀ᶠ p : ↥L.complement in 𝓝 q, p.1 2 < mid :=
    (show Continuous fun p : ↥L.complement => p.1 2 by fun_prop).continuousAt.eventually
      (eventually_lt_nhds hmid.1)
  obtain ⟨B, hqB, hBO, hBr, hBq, hB⟩ := hbox q hq.1.1.symm _
    (Filter.inter_mem hO (((continuous_subtype_val.tendsto q).eventually hnear).and hlow)) δ hδ
  have hr : ∀ p ∈ B.carrier, |(B.coord p).1 - t| < δ ∧ |(B.coord p).2| < δ := fun p hp => by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := F.square_mono hBr (B.coord_mem p hp)
    exact ⟨abs_lt.2 ⟨by simp only [F, normalFrame] at h1; linarith,
      by simp only [F, normalFrame] at h2; linarith⟩,
      abs_lt.2 ⟨by simp only [F, normalFrame] at h3; linarith,
        by simp only [F, normalFrame] at h4; linarith⟩⟩
  have hfst : ∀ p ∈ B.carrier, (B.coord p).2 = 0 →
      groundPoint p.1 = L.shadow i (B.coord p).1 := fun p hp h0 => by
    rw [← B.map_coord p hp, show B.coord p = ((B.coord p).1, F.sndTime) from Prod.ext rfl h0,
      F.map_fst_axis]
    rfl
  refine ⟨{ carrier := B.carrier
            param := fun p => (B.coord p).1
            side := fun p => (B.coord p).2
            isOpen := B.isOpen
            isSimplyConnected := B.isSimplyConnected
            continuousOn_side := continuous_snd.comp_continuousOn B.continuousOn
            overlies_iff := ?_
            joined := ?_
            push_side := ?_
            exists_center := ⟨q, hqB, congrArg Prod.snd hBq⟩ },
    hqB, hBO.trans inter_subset_left, congrArg Prod.fst hBq, congrArg Prod.snd hBq⟩
  · intro p hp j u
    obtain ⟨hpnear, hplow⟩ := (hBO hp).2
    constructor
    · intro hu
      obtain ⟨rfl, k, hk⟩ := hpnear j u hu
      have hx : (u - k, F.sndTime) ∈ F.square r₀ := F.mem_square_of_pos <| by
        show |u - k - t| < r₀
        rw [sub_sub, add_comm (k : ℝ)]
        exact hk.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have hc := hB p hp _ hx <| by
        rw [F.map_fst_axis, ← hu.1, show F.fst = L.shadow j from rfl,
          ← L.shadow_add_int j (u - k) k, sub_add_cancel]
      exact ⟨by rw [hc]; rfl, rfl, k, by rw [hc]; simp⟩
    · rintro ⟨h0, rfl, k, rfl⟩
      rw [L.overlies_add_int_iff]
      refine ⟨(hfst p hp h0).symm, (hplow.le.trans (le_of_lt ?_))⟩
      exact hhigh (show (B.coord p).1 ∈ Metric.ball t δ₀ by
        rw [Metric.mem_ball, Real.dist_eq]
        exact (hr p hp).1.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  · intro p hp p' hp'
    obtain ⟨γ, hγ⟩ := B.joined p hp p' hp'
    refine ⟨γ, fun τ => ⟨(hγ τ).1, ?_, ?_⟩⟩ <;>
      simp [(hγ τ).2, AffineMap.lineMap_apply_module]
  · intro p hp h0
    set a := (B.coord p).1
    have ha : |a - t| < δ := (hr p hp).1
    have hcross : 0 < planeCross (deriv (L.shadow i) a) (turnLeft (deriv (L.shadow i) a)) :=
      planeCross_turnLeft_pos (hL.immersed i a)
    have hd : HasDerivAt (fun u : ℝ => L.shadow i a + u • turnLeft (deriv (L.shadow i) a))
        (turnLeft (deriv (L.shadow i) a)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const _).const_add (L.shadow i a)
    filter_upwards [hside a (ha.trans_le ((min_le_right _ _).trans (min_le_right _ _))) _ _ hd
      (by simp [F, normalFrame]) hcross.ne'] with u hu h hmem hu0
    have hsq := F.square_mono (hBr.trans ((min_le_right _ _).trans (min_le_right _ _)))
      (B.coord_mem _ hmem)
    have hpos := hu _ hsq (by
      rw [B.map_coord _ hmem, L.groundPoint_push, hfst p hp h0]) hu0
    -- the normal of the frame still crosses the strand from its right at `a`
    have hK : 0 < planeCross (deriv F.fst a) (deriv F.snd F.sndTime) := by
      have := hsign a (ha.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      have ht : 0 < planeCross (deriv F.fst F.fstTime) (deriv F.snd F.sndTime) := by
        simp only [F, normalFrame]
        rw [deriv_const_add, deriv_smul_const differentiableAt_id, deriv_id'', one_smul]
        exact planeCross_turnLeft_pos hv
      exact (pos_iff_pos_of_mul_pos this).1 ht
    have hpos' := (pos_iff_pos_of_mul_pos hpos).2 hcross
    have := (pos_iff_pos_of_mul_pos hpos').2 hK
    simpa [F, normalFrame] using this

namespace SimpleBox

variable {i j : Fin L.numComponents} (S : L.SimpleBox i) {p p' : ↥L.complement}

/-- Points joined in the box among those seen from above are on the same side. -/
lemma mul_pos_of_joinedIn (h : JoinedIn (S.carrier ∩ L.upperRegion) p p') :
    0 < S.side p * S.side p' := by
  obtain ⟨γ, hγ⟩ := h
  have hne : ∀ τ, S.side (γ τ) ≠ 0 := fun τ => (S.mem_upperRegion_iff (hγ τ).1).1 (hγ τ).2
  have hc : Continuous fun τ => S.side (γ τ) :=
    S.continuousOn_side.comp_continuous γ.continuous fun τ => (hγ τ).1
  by_contra hn
  have h0 := hne 0
  have h1 := hne 1
  rw [γ.source] at h0
  rw [γ.target] at h1
  rcases lt_or_gt_of_ne h0 with ha | ha <;> rcases lt_or_gt_of_ne h1 with hb | hb
  · exact hn (mul_pos_of_neg_of_neg ha hb)
  · obtain ⟨τ, hτ⟩ := intermediate_value_univ (0 : I) 1 hc
      (show (0 : ℝ) ∈ Icc _ _ by simp only [Path.source, Path.target]; exact ⟨ha.le, hb.le⟩)
    exact hne τ hτ
  · obtain ⟨τ, hτ⟩ := intermediate_value_univ (1 : I) 0 hc
      (show (0 : ℝ) ∈ Icc _ _ by simp only [Path.source, Path.target]; exact ⟨hb.le, ha.le⟩)
    exact hne τ hτ
  · exact hn (mul_pos ha hb)

/-- Near a point of its strand a box has points on both sides that are in any given open set. -/
lemma exists_left_right (hp : p ∈ S.carrier) (hs : S.side p = 0) {O : Set ↥L.complement}
    (hO : O ∈ 𝓝 p) : ∃ u > 0, ∀ v : ℝ, |v| ≤ u → v ≠ 0 →
      ∃ h : L.push i (S.param p) v p.1 ∈ L.complement,
        (⟨_, h⟩ : ↥L.complement) ∈ S.carrier ∩ O ∧ 0 < v * S.side ⟨_, h⟩ := by
  obtain ⟨W, hW, hWo, hpW⟩ := mem_nhds_iff.1 hO
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1
    ((L.eventually_push_mem (i := i) (t := S.param p) (S.isOpen.inter hWo) ⟨hp, hpW⟩).and
      (S.push_side p hp hs))
  refine ⟨ε / 2, half_pos hε, fun v hv hv0 => ?_⟩
  obtain ⟨⟨hX, hS, hvW⟩, hside⟩ := h (show dist v 0 < ε by rw [Real.dist_0_eq_abs]; linarith)
  exact ⟨hX, ⟨hS, hW hvW⟩, hside hX hS hv0⟩

/-- A continuous function that vanishes nowhere among the nearby points seen from above and
takes the sign `ε₀` just to the left of the strand has there the sign `ε₀` times the side. -/
lemma eventually_side_mul_pos (hL : L.IsGeneric) (hp : p ∈ S.carrier) (hs : S.side p = 0)
    {g : ↥L.complement → ℝ} {ε₀ : ℝ} {O : Set ↥L.complement} (hO : O ∈ 𝓝 p)
    (hg : ContinuousOn g O) (hne : ∀ r ∈ O, r ∈ L.upperRegion → g r ≠ 0)
    (hpush : ∀ᶠ v in 𝓝 (0 : ℝ), ∀ h : L.push i (S.param p) v p.1 ∈ L.complement,
      (⟨_, h⟩ : ↥L.complement) ∈ O → v ≠ 0 → 0 < v * ε₀ * g ⟨_, h⟩) :
    ∀ᶠ r in 𝓝[L.upperRegion] p, 0 < ε₀ * g r * S.side r := by
  obtain ⟨C, hpC, hC, hCp, hCs⟩ := exists_simpleBox hL (S.onlyUnder hp hs)
    (Filter.inter_mem hO (S.isOpen.mem_nhds hp))
  obtain ⟨u₁, hu₁, h₁⟩ := C.exists_left_right hpC hCs (C.isOpen.mem_nhds hpC)
  obtain ⟨ε, hε, h₂⟩ := Metric.eventually_nhds_iff.1 (hpush.and (S.push_side p hp hs))
  refine eventually_nhdsWithin_iff.2 ?_
  filter_upwards [C.isOpen.mem_nhds hpC] with r hr hrR
  have hr0 := (C.mem_upperRegion_iff hr).1 hrR
  set u := min u₁ (ε / 2)
  have hu : 0 < u := lt_min hu₁ (half_pos hε)
  have key : ∀ v, |v| = u → 0 < v * C.side r → 0 < ε₀ * g r * S.side r := by
    intro v hv hvr
    have hv0 : v ≠ 0 := fun h => by simp [h] at hv; linarith
    obtain ⟨hX, ⟨hXC, -⟩, hside⟩ := h₁ v (hv.le.trans (min_le_left _ _)) hv0
    obtain ⟨h2, h2'⟩ := h₂ (show dist v 0 < ε by
      rw [Real.dist_0_eq_abs, hv]; linarith [min_le_right u₁ (ε / 2)])
    set w : ↥L.complement := ⟨_, hX⟩
    have hw : ∀ h : L.push i (S.param p) v p.1 ∈ L.complement, (⟨_, h⟩ : ↥L.complement) = w :=
      fun h => Subtype.ext (by simp [w, hCp])
    rw [hCp] at hX
    have hgw : 0 < v * ε₀ * g w := by
      have := h2 hX (by rw [hw]; exact (hC hXC).1) hv0
      rwa [hw] at this
    have hSw : 0 < v * S.side w := by
      have := h2' hX (by rw [hw]; exact (hC hXC).2) hv0
      rwa [hw] at this
    have hj := C.joinedIn hXC hr (by
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos (mul_pos hside hvr) with ⟨a, b⟩ | ⟨a, b⟩ <;>
        nlinarith [mul_self_pos.2 hv0])
    have e := S.mul_pos_of_joinedIn
      (hj.mono (inter_subset_inter_left _ (hC.trans inter_subset_right)))
    -- the function keeps its sign along the joining path
    obtain ⟨γ, hγ⟩ := hj
    have hc : Continuous fun τ => g (γ τ) :=
      hg.comp_continuous γ.continuous fun τ => (hC (hγ τ).1).1
    have e' : 0 < g w * g r := by
      by_contra hn
      have h0 : (0 : ℝ) ∈ uIcc (g w) (g r) := by
        rcases mul_nonpos_iff.1 (not_lt.1 hn) with ⟨a, b⟩ | ⟨a, b⟩
        exacts [mem_uIcc.2 (.inr ⟨b, a⟩), mem_uIcc.2 (.inl ⟨a, b⟩)]
      obtain ⟨τ, -, hτ⟩ := intermediate_value_uIcc (a := (0 : I)) (b := 1) hc.continuousOn
        (by simpa using h0)
      exact hne _ (hC (hγ τ).1).1 (hγ τ).2 hτ
    have h3 : 0 < ε₀ * (g w * S.side w) := by
      nlinarith [mul_pos hgw hSw, mul_self_nonneg v]
    nlinarith [mul_pos (mul_pos h3 e) e', mul_self_nonneg (S.side w * g w)]
  rcases lt_or_gt_of_ne hr0 with h | h
  · exact key (-u) (by simp [abs_of_pos hu]) (by nlinarith)
  · exact key u (abs_of_pos hu) (mul_pos hu h)

/-- Two boxes agree about the sides of a strand near a point of it. -/
lemma eventually_mul_pos (hL : L.IsGeneric) (S' : L.SimpleBox j) (hp : p ∈ S.carrier)
    (hp' : p ∈ S'.carrier) (hs : S.side p = 0) :
    ∀ᶠ r in 𝓝[L.upperRegion] p, 0 < S.side r * S'.side r := by
  obtain ⟨hs', rfl, k, hk⟩ := (S'.overlies_iff p hp' i (S.param p)).1
    ((S.overlies_iff p hp _ _).2 ⟨hs, rfl, 0, by simp⟩)
  have hpush : ∀ v, L.push i (S'.param p) v p.1 = L.push i (S.param p) v p.1 := fun v => by
    simp only [push, hk, deriv_shadow_add_int]
  refine (S.eventually_side_mul_pos hL hp hs (ε₀ := 1) (S'.isOpen.mem_nhds hp') S'.continuousOn_side
    (fun r hr hR => (S'.mem_upperRegion_iff hr).1 hR) ?_).mono fun r hr => by linarith
  filter_upwards [S'.push_side p hp' hs'] with v hv h hmem hv0
  simp only [← hpush] at h hmem ⊢
  simpa using hv h hmem hv0

end SimpleBox

end Canon.Link
