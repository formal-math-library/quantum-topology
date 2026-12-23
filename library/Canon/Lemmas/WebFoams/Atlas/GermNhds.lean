/-
Charts of a bifold along a compact set fit together near it.
-/
import Canon.Lemmas.GaugeAnalysis.BifoldSigns
import Canon.Lemmas.StatementNotions.ConicalBifold
import Canon.Lemmas.WebFoams.Atlas.GermField

/-!
# Fields of charts near a compact set

A chart in normal coordinates is one about each of its points, with the group of the signs that fix
the point.  If charts about the points of a compact set fit together there, then finitely many of
them cover the set, and near it any two of these agree.  So they give charts about all singular
points near the set.

## Main results

* `WebFoams.IsConicalChart.exists_ball`: a chart about each point of its domain.
* `WebFoams.IsBifoldChart.sameChart`: a chart agrees with itself at two points of an orbit.
* `WebFoams.IsGermField.exists_nhds`: charts along a compact set fit together near it.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric InstantonWeb

noncomputable section

namespace WebFoams

variable {n : ℕ}

/-! ### Signs that fix a point -/

/-- Signs that change only axes on which `x` vanishes are in the group of these axes. -/
theorem mem_signGroup_filter {J : Finset (Fin n)} {x : Coord n} {s : Fin n → ℤˣ}
    (hs : s ∈ signGroup J) (h : ∀ k, x k ≠ 0 → s k = 1) : s ∈ signGroup {k ∈ J | x k = 0} :=
  ⟨fun k hk => by
    by_cases hJ : k ∈ J
    · exact h k fun h0 => hk (Finset.mem_filter.2 ⟨hJ, h0⟩)
    · exact hs.1 k hJ, hs.2⟩

/-- The signs of the axes on which `x` vanishes fix `x`. -/
theorem mem_signGroup_of_filter {J : Finset (Fin n)} {x : Coord n} {s : Fin n → ℤˣ}
    (hs : s ∈ signGroup {k ∈ J | x k = 0}) : s ∈ signGroup J ∧ ∀ k, x k ≠ 0 → s k = 1 :=
  ⟨⟨fun k hk => hs.1 k fun h => hk (Finset.mem_filter.1 h).1, hs.2⟩,
    fun k hk => hs.1 k fun h => hk (Finset.mem_filter.1 h).2⟩

/-- Signs that fix `x` are linear about `x`. -/
theorem signAct_add_of_fixes {s : Fin n → ℤˣ} {x : Coord n} (h : ∀ k, x k ≠ 0 → s k = 1)
    (v : Coord n) : signAct s (x + v) = x + signAct s v := by
  ext k
  change ((s k : ℤ) : ℝ) * (x k + v k) = x k + ((s k : ℤ) : ℝ) * v k
  by_cases hk : x k = 0
  · rw [hk, zero_add, zero_add]
  · rw [h k hk, Units.val_one, Int.cast_one, one_mul, one_mul]

/-- Sign changes keep the norm. -/
theorem norm_signAct (s : Fin n → ℤˣ) (v : Coord n) : ‖(signAct s v : Coord n)‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun k _ => ?_)
  change ‖((s k : ℤ) : ℝ) * v k‖ ^ 2 = _
  rcases Int.units_eq_one_or (s k) with h | h <;> simp [h]

/-- Sign changes are diffeomorphisms. -/
theorem isLocalDiffeomorphAt_signAct (s : Fin n → ℤˣ) (x : Coord n) :
    IsLocalDiffeomorphAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ (signAct s) x :=
  have h : Function.Involutive (signAct s) := fun v => by
    ext k
    change ((s k : ℤ) : ℝ) * (((s k : ℤ) : ℝ) * v k) = v k
    rcases Int.units_eq_one_or (s k) with h | h <;> simp [h]
  Diffeomorph.isLocalDiffeomorph
    { h.toPerm with
      contMDiff_toFun := (GaugeAnalysis.contDiff_signAct s).contMDiff
      contMDiff_invFun := (GaugeAnalysis.contDiff_signAct s).contMDiff } x

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {J : Finset (Fin n)} {D : Set (Coord n)} {f : Coord n → M}

/-! ### One chart -/

/-- Over one point a chart agrees with itself up to coordinates. -/
theorem IsBifoldChart.sameChart (h : IsBifoldChart I S J D f) {x y : Coord n} (hx : x ∈ D)
    (hy : y ∈ D) (e : f x = f y) : SameChart f f x y := by
  obtain ⟨s, hs, rfl⟩ := (h.eq_iff x hx y hy).1 e
  refine ⟨signAct s, isLocalDiffeomorphAt_signAct s x, rfl, ?_⟩
  filter_upwards [h.isOpen_domain.mem_nhds hx] with r hr
  exact ((h.eq_iff r hr _ (h.stable_domain s hs hr)).2 ⟨s, hs, rfl⟩).symm

/-- A chart in normal coordinates is one about each of its points. -/
theorem IsConicalChart.exists_ball (h : IsConicalChart I S J D f) {x : Coord n} (hx : x ∈ D) :
    ∃ r > 0, IsConicalChart I S {k ∈ J | x k = 0} (ball 0 r) fun v => f (x + v) := by
  obtain ⟨R, hR, hD⟩ := Metric.isOpen_iff.1 h.isOpen_domain x hx
  obtain ⟨r, ⟨hk, hrR⟩, hr : 0 < r⟩ := (((eventually_all.2 fun k : Fin n => show
      ∀ᶠ r in 𝓝[>] (0 : ℝ), x k ≠ 0 → r < |x k| by
    by_cases hk : x k = 0
    · exact .of_forall fun _ h => absurd hk h
    · exact ((eventually_lt_nhds (abs_pos.2 hk)).filter_mono nhdsWithin_le_nhds).mono
        fun _ h _ => h).and ((eventually_lt_nhds hR).filter_mono nhdsWithin_le_nhds)).and
    self_mem_nhdsWithin).exists
  have hle : ∀ v ∈ ball (0 : Coord n) r, ∀ k, |v k| < r := fun v hv k =>
    (PiLp.norm_apply_le v k).trans_lt (mem_ball_zero_iff.1 hv)
  have hmem : ∀ v ∈ ball (0 : Coord n) r, x + v ∈ D := fun v hv => hD <| by
    rw [mem_ball, dist_self_add_left]
    exact (mem_ball_zero_iff.1 hv).trans hrR
  have hzero : ∀ v ∈ ball (0 : Coord n) r, ∀ k, x k ≠ 0 → x k + v k ≠ 0 := fun v hv k hxk e => by
    have := hle v hv k
    rw [eq_neg_of_add_eq_zero_right e, abs_neg] at this
    exact (hk k hxk).not_gt this
  have hfix : ∀ s : Fin n → ℤˣ, ∀ v ∈ ball (0 : Coord n) r, ∀ w ∈ ball (0 : Coord n) r,
      x + w = signAct s (x + v) → ∀ k, x k ≠ 0 → s k = 1 := fun s v hv w hw e k hxk => by
    refine (Int.units_eq_one_or (s k)).resolve_right fun hs => ?_
    have e : x k + w k = ((s k : ℤ) : ℝ) * (x k + v k) := congrArg (fun v : Coord n => v k) e
    rw [hs, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at e
    have h1 := abs_lt.1 (hle v hv k)
    have h2 := abs_lt.1 (hle w hw k)
    have h3 := hk k hxk
    rcases abs_cases (x k) with ⟨h4, -⟩ | ⟨h4, -⟩ <;> rw [h4] at h3 <;> linarith
  have hfree : ∀ v ∈ ball (0 : Coord n) r,
      (IsFree J (x + v) ↔ IsFree {k ∈ J | x k = 0} v) := fun v hv =>
    ⟨fun hf s hs e => hf s (mem_signGroup_of_filter hs).1 <| by
      rw [signAct_add_of_fixes (mem_signGroup_of_filter hs).2, e],
    fun hf s hs e => hf s (mem_signGroup_filter hs (hfix s v hv v hv e.symm)) <| by
      rwa [signAct_add_of_fixes (hfix s v hv v hv e.symm), add_right_inj] at e⟩
  refine ⟨r, hr, ?_⟩
  refine ⟨⟨isOpen_ball, fun s _ v hv => ?_, ?_, fun U hU hUr => ?_, fun v hv w hw => ?_,
    fun v hv => (h.mem_iff _ (hmem v hv)).trans (not_congr (hfree v hv)), fun v hv hf => ?_⟩,
    fun v hv hS => ?_⟩
  · rw [mem_ball_zero_iff, norm_signAct]
    exact mem_ball_zero_iff.1 hv
  · exact h.continuousOn.comp (by fun_prop) hmem
  · rw [← image_image f (fun v => x + v)]
    exact h.isOpen_image _ ((Homeomorph.addLeft x).isOpenMap U hU)
      (image_subset_iff.2 fun v hv => hmem v (hUr hv))
  · rw [h.eq_iff _ (hmem v hv) _ (hmem w hw)]
    constructor
    · rintro ⟨s, hs, e⟩
      refine ⟨s, mem_signGroup_filter hs (hfix s v hv w hw e), ?_⟩
      rwa [signAct_add_of_fixes (hfix s v hv w hw e), add_right_inj] at e
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s, (mem_signGroup_of_filter hs).1,
        (signAct_add_of_fixes (mem_signGroup_of_filter hs).2 v).symm⟩
  · exact (StatementNotions.ConicalBifold.isLocalDiffeomorphAt_add x v).comp _ _
      (h.isLocalDiffeomorphAt _ (hmem v hv) ((hfree v hv).2 hf))
  · have hJ : ({k ∈ J | (x + v) k = 0} : Finset (Fin n)) = {k ∈ {k ∈ J | x k = 0} | v k = 0} := by
      ext k
      simp only [Finset.mem_filter, and_assoc]
      refine and_congr_right fun _ => ⟨fun e => ?_, fun e => ?_⟩
      · have hxk : x k = 0 := by_contra fun hxk => hzero v hv k hxk e
        exact ⟨hxk, by simpa [hxk] using e⟩
      · change x k + v k = 0
        rw [e.1, e.2, add_zero]
    exact hJ ▸ (SameChart.of_coordinates
      (StatementNotions.ConicalBifold.isLocalDiffeomorphAt_add x v)).symm.isNormalAt
        (h.isNormalAt _ (hmem v hv) hS)

/-! ### Charts near a compact set -/

/-- The points at which two charts agree up to coordinates form an open set. -/
theorem isOpen_setOf_sameChart {f g : Coord n → M} {J' : Finset (Fin n)} {D' : Set (Coord n)}
    (hf : IsBifoldChart I S J D f) (hg : IsBifoldChart I S J' D' g) :
    IsOpen {z | ∃ x ∈ D, ∃ y ∈ D', f x = z ∧ SameChart f g x y} := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨x, hx, y, hy, rfl, h⟩
  obtain ⟨φ, hφ, rfl, he⟩ := h.eventually
  obtain ⟨U, hU, hUo, hxU⟩ := _root_.mem_nhds_iff.1 ((he.and (hφ.eventually
    (hg.isOpen_domain.mem_nhds hy))).and (hf.isOpen_domain.mem_nhds hx))
  refine mem_of_superset ((hf.isOpen_image U hUo fun r hr => (hU hr).2).mem_nhds
    (mem_image_of_mem f hxU)) ?_
  rintro _ ⟨r, hr, rfl⟩
  exact ⟨r, (hU hr).2, φ r, (hU hr).1.2, rfl, (hU hr).1.1⟩

/-- **Charts along a compact set fit together near it.** -/
theorem IsGermField.exists_nhds [T2Space M] {K : Set M} {J : M → Finset (Fin n)}
    {σ : M → Coord n → M} (hK : IsCompact K) (h : IsGermField I S K J σ) :
    ∃ (N : Set M) (J' : M → Finset (Fin n)) (σ' : M → Coord n → M), IsOpen N ∧ K ⊆ N ∧
      IsGermField I S (N ∩ S) J' σ' ∧ ∀ p ∈ K, J' p = J p ∧ σ' p = σ p := by
  classical
  have hR : ∀ p, ∃ R r : ℝ, 0 < r ∧ r < R ∧ (p ∈ K → IsConicalChart I S (J p) (ball 0 R) (σ p) ∧
      ∀ y ∈ closedBall (0 : Coord n) r, σ p y ∈ K → SameChart (σ p) (σ (σ p y)) y 0) := fun p => by
    by_cases hp : p ∈ K
    · obtain ⟨R, hR, hc⟩ := h.isConicalChart p hp
      obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff_ball.1 (h.sameChart p hp)
      refine ⟨R, min R ε / 2, by positivity, ?_, fun _ => ⟨hc, fun y hy => he y ?_⟩⟩
      · have := min_le_left R ε
        linarith
      · refine closedBall_subset_ball ?_ hy
        have := min_le_right R ε
        linarith
    · exact ⟨2, 1, by norm_num, by norm_num, fun h => absurd h hp⟩
  choose R r hr hrR hσ using hR
  have hsub : ∀ p, closedBall (0 : Coord n) (r p) ⊆ ball 0 (R p) := fun p =>
    closedBall_subset_ball (hrR p)
  have hopen : ∀ p ∈ K, IsOpen (σ p '' ball 0 (r p)) := fun p hp =>
    (hσ p hp).1.isOpen_image _ isOpen_ball (ball_subset_closedBall.trans (hsub p))
  obtain ⟨T, hTK, hT, hcover⟩ := hK.elim_finite_subcover_image hopen fun p hp =>
    mem_biUnion hp ⟨0, mem_ball_self (hr p), h.apply_zero p hp⟩
  let C : M → Set M := fun p => σ p '' closedBall 0 (r p)
  let G : M → M → Set M := fun p q =>
    {z | ∃ x ∈ ball 0 (R p), ∃ y ∈ ball 0 (R q), σ p x = z ∧ SameChart (σ p) (σ q) x y}
  have hC : ∀ p ∈ T, IsClosed (C p) := fun p hp =>
    ((isCompact_closedBall 0 (r p)).image_of_continuousOn
      ((hσ p (hTK hp)).1.continuousOn.mono (hsub p))).isClosed
  let N : Set M := (⋃ p ∈ T, σ p '' ball 0 (r p)) \ ⋃ p ∈ T, ⋃ q ∈ T, (C p ∩ C q) \ G p q
  have hN : IsOpen N := (isOpen_biUnion fun p hp => hopen p (hTK hp)).sdiff <|
    hT.isClosed_biUnion fun p hp => hT.isClosed_biUnion fun q hq =>
      ((hC p hp).inter (hC q hq)).inter
        (isOpen_setOf_sameChart (hσ p (hTK hp)).1.toIsBifoldChart
          (hσ q (hTK hq)).1.toIsBifoldChart).isClosed_compl
  have hKN : K ⊆ N := fun z hz => by
    refine ⟨hcover hz, ?_⟩
    simp only [mem_iUnion, not_exists]
    rintro p hp q hq ⟨⟨⟨x, hx, rfl⟩, y, hy, e⟩, hG⟩
    exact hG ⟨x, hsub p hx, y, hsub q hy, rfl, ((hσ p (hTK hp)).2 x hx hz).trans
      (e ▸ (hσ q (hTK hq)).2 y hy (e ▸ hz)).symm⟩
  have hpick : ∀ z, ∃ p x, z ∈ N → p ∈ T ∧ x ∈ ball (0 : Coord n) (r p) ∧ σ p x = z := fun z => by
    by_cases hz : z ∈ N
    · obtain ⟨p, hp, x, hx, e⟩ := mem_iUnion₂.1 hz.1
      exact ⟨p, x, fun _ => ⟨hp, hx, e⟩⟩
    · exact ⟨z, 0, fun h => absurd h hz⟩
  choose p x hpx using hpick
  let J' : M → Finset (Fin n) := fun z => if z ∈ K then J z else {k ∈ J (p z) | x z k = 0}
  let σ' : M → Coord n → M := fun z => if z ∈ K then σ z else fun v => σ (p z) (x z + v)
  have hJK : ∀ z ∈ K, J' z = J z := fun z hz => if_pos hz
  have hσK : ∀ z ∈ K, σ' z = σ z := fun z hz => if_pos hz
  have hJN : ∀ z ∉ K, J' z = {k ∈ J (p z) | x z k = 0} := fun z hz => if_neg hz
  have hσN : ∀ z ∉ K, σ' z = fun v => σ (p z) (x z + v) := fun z hz => if_neg hz
  have hsame : ∀ z ∈ N, SameChart (σ (p z)) (σ' z) (x z) 0 := fun z hz => by
    obtain ⟨hp, hx, e⟩ := hpx z hz
    by_cases hzK : z ∈ K
    · have := (hσ (p z) (hTK hp)).2 (x z) (ball_subset_closedBall hx) (by rwa [e])
      rwa [e, ← hσK z hzK] at this
    · rw [hσN z hzK]
      have := (SameChart.of_coordinates (f := σ (p z))
        (StatementNotions.ConicalBifold.isLocalDiffeomorphAt_add (x z) 0)).symm
      rwa [add_zero] at this
  refine ⟨N, J', σ', hN, hKN, ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩,
    fun z hz => ⟨hJK z hz, hσK z hz⟩⟩
  · obtain ⟨hp, hx, -⟩ := hpx z hz.1
    by_cases hzK : z ∈ K
    · exact hJK z hzK ▸ hσK z hzK ▸ h.isConicalChart z hzK
    · exact hJN z hzK ▸ hσN z hzK ▸
        (hσ (p z) (hTK hp)).1.exists_ball (hsub _ (ball_subset_closedBall hx))
  · exact (hsame z hz.1).apply_eq.symm.trans (hpx z hz.1).2.2
  · obtain ⟨hp, hx, -⟩ := hpx z hz.1
    obtain ⟨φ, hφ, hφ0, he⟩ := (hsame z hz.1).symm.eventually
    filter_upwards [he, hφ.eventually (isOpen_ball.mem_nhds (hφ0 ▸ hx))] with v hv hφv hw
    have e := hv.apply_eq
    obtain ⟨hp', hx', e'⟩ := hpx (σ' z v) hw.1
    have hG : σ' z v ∈ G (p z) (p (σ' z v)) := by_contra fun hG => hw.1.2 <|
      mem_iUnion₂.2 ⟨p z, hp, mem_iUnion₂.2 ⟨p (σ' z v), hp', ⟨⟨φ v, ball_subset_closedBall hφv,
        e.symm⟩, x (σ' z v), ball_subset_closedBall hx', e'⟩, hG⟩⟩
    obtain ⟨a, ha, b, hb, eab, hab⟩ := hG
    exact hv.trans <| ((hσ (p z) (hTK hp)).1.sameChart (hsub _ (ball_subset_closedBall hφv)) ha
      (e.symm.trans eab.symm)).trans <| hab.trans <|
        ((hσ (p (σ' z v)) (hTK hp')).1.sameChart hb (hsub _ (ball_subset_closedBall hx'))
          (hab.apply_eq.symm.trans (eab.trans e'.symm))).trans (hsame _ hw.1)

end WebFoams
