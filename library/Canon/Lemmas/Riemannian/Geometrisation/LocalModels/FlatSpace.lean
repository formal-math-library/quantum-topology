/-
Euclidean factors of three-dimensional models.
-/
import Canon.Lemmas.Riemannian.Coordinate.Defs
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.Port.Topology.OneManifoldCircle
import Canon.Lemmas.Riemannian.Geometrisation.LocalModels.Splitting
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# Euclidean factors in dimension three

The Euclidean factor of a model that is a three-manifold has dimension at most three, and the
model is Euclidean space if it has dimension three.  If it has dimension two and the fibre has no
line, the fibre is bounded: by invariance of domain the open segments are open in the fibre and
no ray fills it, so every ray extends backwards and an unbounded fibre would contain a line.

## Main results

* `LocalModels.exists_line_of_no_end`: a non-compact geodesic space without ends contains a line.
* `LocalModels.EuclideanFactor.le_three`, `LocalModels.EuclideanFactor.exists_isometryEquiv`:
  the dimension is at most three, and in dimension three the space is flat.
* `LocalModels.EuclideanFactor.isCompact_fiber_of_two`: in dimension two a fibre without lines is
  compact.
* `LocalModels.EuclideanFactor.exists_seg_mem_Ioo_of_two`: that fibre has no end.
* `LocalModels.EuclideanFactor.false_of_two`: if the space is simply connected there is no such
  factor, as the compact fibre would be a circle onto which the space retracts.
-/

noncomputable section

open Filter Metric Set Function
open scoped Topology

namespace LocalModels

open Riemannian.Coord (Space)

/-- Limits of curves that are asymptotically isometric on a set of parameters. -/
private theorem exists_limit_isometric {N : Type*} [MetricSpace N] [ProperSpace N] {S : Set ℝ}
    (h0 : (0 : ℝ) ∈ S) {σ : ℕ → ℝ → N} {o : N} (hσ0 : ∀ i, σ i 0 = o)
    (hσ : ∀ s ∈ S, ∀ t ∈ S, Tendsto (fun i => dist (σ i s) (σ i t)) atTop (𝓝 |s - t|)) :
    ∃ g : ℝ → N, (∀ s ∈ S, ∀ t ∈ S, dist (g s) (g t) = |s - t|) ∧
      ∀ t ∈ S, ∀ p, (∀ᶠ i in atTop, σ i t = p) → g t = p := by
  classical
  have hU : (hyperfilter ℕ : Filter ℕ) ≤ atTop :=
    Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite
  obtain ⟨g, hg⟩ := exists_tendsto_of_bounded (hyperfilter ℕ)
    (fun i t => if t ∈ S then σ i t else o) o fun t => ⟨|t| + 1, by
      refine Eventually.filter_mono hU ?_
      by_cases ht : t ∈ S
      · filter_upwards [(hσ t ht 0 h0).eventually_le_const
          (show |t - 0| < |t| + 1 by simp)] with i hi
        simpa [ht, hσ0] using hi
      · filter_upwards with i
        simp only [if_neg ht, dist_self]
        positivity⟩
  refine ⟨g, fun s hs t ht => tendsto_nhds_unique ((hg s).dist (hg t)) ?_, fun t ht p hp => ?_⟩
  · simpa [hs, ht] using (hσ s hs t ht).mono_left hU
  · refine tendsto_nhds_unique (hg t) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hp.filter_mono hU] with i hi
    simp [ht, hi]

/-- **A line in a space without ends.**  A non-compact proper geodesic space contains a line if
its open segments are open and it is not the image of a ray. -/
theorem exists_line_of_no_end {N : Type*} [MetricSpace N] [ProperSpace N] [Nonempty N]
    (hseg : ∀ x y : N, ∃ γ, IsSeg γ x y) (hnc : ¬ IsCompact (univ : Set N))
    (hopen : ∀ γ : ℝ → N, ∀ x y, IsSeg γ x y → x ≠ y → IsOpen (γ '' Ioo 0 1))
    (hend : ∀ r : ℝ → N, (∀ s ∈ Ici (0 : ℝ), ∀ t ∈ Ici (0 : ℝ), dist (r s) (r t) = |s - t|) →
      r '' Ici 0 ≠ univ) : ∃ σ : ℝ → N, Isometry σ := by
  obtain ⟨o⟩ := ‹Nonempty N›
  let IsRay : (ℝ → N) → Prop := fun r =>
    ∀ s ∈ Ici (0 : ℝ), ∀ t ∈ Ici (0 : ℝ), dist (r s) (r t) = |s - t|
  -- a ray
  obtain ⟨r, hr⟩ : ∃ r, IsRay r := by
    have hfar : ∀ i : ℕ, ∃ y, (i : ℝ) < dist o y := fun i => by
      by_contra hcon
      push Not at hcon
      exact hnc ((isCompact_closedBall o i).of_isClosed_subset isClosed_univ
        fun y _ => mem_closedBall'.2 (hcon y))
    choose y hy using hfar
    choose c hc using fun i => hseg o (y i)
    have hL : ∀ i, 0 < dist o (y i) := fun i => (Nat.cast_nonneg i).trans_lt (hy i)
    have hev : ∀ t : ℝ, 0 ≤ t → ∀ᶠ i : ℕ in atTop, t / dist o (y i) ∈ Icc (0 : ℝ) 1 :=
      fun t ht => by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop t] with i hi
      exact ⟨div_nonneg ht (hL i).le, (div_le_one (hL i)).2 (hi.trans (hy i).le)⟩
    obtain ⟨r, hr, -⟩ := exists_limit_isometric (S := Ici 0) self_mem_Ici (o := o)
      (σ := fun i t => c i (t / dist o (y i))) (fun i => by simp [(hc i).1])
      fun s hs t ht => tendsto_const_nhds.congr' (by
        filter_upwards [hev s hs, hev t ht] with i hi hj
        rw [(hc i).2.2 _ hi _ hj, ← sub_div, abs_div, abs_of_pos (hL i),
          div_mul_cancel₀ _ (hL i).ne'])
    exact ⟨r, hr⟩
  -- every ray extends backwards
  have hext : ∀ r, IsRay r → ∃ L > 0, ∃ σ : ℝ → N,
      (∀ s ∈ Ici (-L), ∀ t ∈ Ici (-L), dist (σ s) (σ t) = |s - t|) ∧ EqOn σ r (Ici 0) := by
    intro r hr
    obtain ⟨p, hp⟩ := (ne_univ_iff_exists_notMem _).1 (hend r hr)
    have hp0 : r 0 ≠ p := fun h => hp ⟨0, self_mem_Ici, h⟩
    have hcl : IsClosed (r '' Ici 0) := by
      have h : Isometry fun t : Ici (0 : ℝ) => r t :=
        Isometry.of_dist_eq fun s t => hr s s.2 t t.2
      have := properSpace_of_isClosed (isClosed_Ici (a := (0 : ℝ)))
      simpa [← image_eq_range] using h.isClosedEmbedding.isClosed_range
    have hop : IsOpen (r '' Ioi 0) := by
      have : r '' Ioi 0 = ⋃ T : Ioi (0 : ℝ), (fun t => r (T * t)) '' Ioo 0 1 := by
        ext z
        simp only [mem_iUnion, mem_image]
        refine ⟨?_, ?_⟩
        · rintro ⟨t, ht, rfl⟩
          have ht' : (0 : ℝ) < t := ht
          exact ⟨⟨2 * t, by simp [ht']⟩, 1 / 2, by norm_num, by ring_nf⟩
        · rintro ⟨⟨T, hT⟩, t, ht, rfl⟩
          exact ⟨T * t, mul_pos hT ht.1, rfl⟩
      rw [this]
      refine isOpen_iUnion fun ⟨T, hT⟩ => hopen _ (r 0) (r T) ⟨by simp, by simp,
        fun s hs t ht => ?_⟩ fun h => ?_
      · rw [hr _ (mul_nonneg (le_of_lt (show (0 : ℝ) < T from hT)) hs.1) _
            (mul_nonneg (le_of_lt (show (0 : ℝ) < T from hT)) ht.1),
          hr _ self_mem_Ici _ (le_of_lt (show (0 : ℝ) < T from hT)), zero_sub, abs_neg, ← mul_sub,
          abs_mul, mul_comm]
      · have := hr _ self_mem_Ici _ (le_of_lt (show (0 : ℝ) < T from hT))
        rw [h, dist_self, zero_sub, abs_neg, abs_of_pos hT] at this
        exact (ne_of_gt hT) this.symm
    -- the segments from `p` to the ray pass through its initial point
    have hsplit : ∀ T : ℝ, 0 ≤ T → dist p (r T) = dist p (r 0) + T := by
      intro T hT
      rcases hT.eq_or_lt with rfl | hT'
      · simp
      obtain ⟨β, hβ⟩ := hseg (r T) p
      have hβc : ContinuousOn β (Icc 0 1) :=
        (LipschitzOnWith.of_dist_le_mul (K := ⟨dist (r T) p, dist_nonneg⟩) fun s hs t ht => by
          rw [hβ.2.2 s hs t ht, Real.dist_eq, mul_comm]; rfl).continuousOn
      obtain ⟨s, hs, hs0⟩ : ∃ s ∈ Icc (0 : ℝ) 1, β s = r 0 := by
        by_contra hcon
        push Not at hcon
        obtain ⟨z, -, ⟨u, hu, rfl⟩, hz⟩ := (isPreconnected_Icc.image β hβc) _ _ hop
          hcl.isOpen_compl (fun z ⟨s, hs, hsz⟩ => by
            by_cases hz : z ∈ r '' Ici 0
            · obtain ⟨u, hu, rfl⟩ := hz
              refine Or.inl ⟨u, lt_of_le_of_ne (mem_Ici.1 hu) fun h => hcon s hs ?_, rfl⟩
              rw [hsz, ← h]
            · exact Or.inr hz)
          ⟨r T, ⟨0, left_mem_Icc.2 zero_le_one, hβ.1⟩, T, hT', rfl⟩
          ⟨p, ⟨1, right_mem_Icc.2 zero_le_one, hβ.2.1⟩, hp⟩
        exact hz ⟨u, le_of_lt (mem_Ioi.1 hu), rfl⟩
      have h1 := hβ.dist_left hs
      have h2 := hβ.dist_right hs
      rw [hs0] at h1 h2
      rw [hr _ hT _ self_mem_Ici, sub_zero, abs_of_nonneg hT] at h1
      rw [dist_comm p, dist_comm p, h2]
      linarith
    obtain ⟨α, hα⟩ := hseg (r 0) p
    set L := dist (r 0) p with hLdef
    have hL : 0 < L := dist_pos.2 hp0
    refine ⟨L, hL, fun t => if 0 ≤ t then r t else α (-t / L), ?_,
      fun t ht => if_pos (mem_Ici.1 ht)⟩
    have hneg : ∀ a : ℝ, -L ≤ a → a < 0 → -a / L ∈ Icc (0 : ℝ) 1 := fun a ha ha' =>
      ⟨div_nonneg (by linarith) hL.le, (div_le_one hL).2 (by linarith)⟩
    have hmix : ∀ a : ℝ, -L ≤ a → a < 0 → ∀ b : ℝ, 0 ≤ b →
        dist (α (-a / L)) (r b) = b - a := fun a ha ha' b hb => by
      have h1 := hα.dist_left (hneg a ha ha')
      have h2 := hα.dist_right (hneg a ha ha')
      rw [← hLdef, div_mul_cancel₀ _ hL.ne'] at h1
      rw [← hLdef, sub_mul, one_mul, div_mul_cancel₀ _ hL.ne'] at h2
      have h3 := dist_triangle p (α (-a / L)) (r b)
      rw [hsplit b hb, dist_comm p (r 0), ← hLdef, dist_comm p (α _), h2] at h3
      have h4 := dist_triangle (α (-a / L)) (r 0) (r b)
      rw [dist_comm (α _) (r 0), h1, hr _ self_mem_Ici _ hb, zero_sub, abs_neg,
        abs_of_nonneg hb] at h4
      linarith
    intro a ha b hb
    rcases le_or_gt 0 a with ha' | ha' <;> rcases le_or_gt 0 b with hb' | hb'
    · simp only [if_pos ha', if_pos hb']
      exact hr a ha' b hb'
    · simp only [if_pos ha', if_neg hb'.not_ge]
      rw [dist_comm, hmix b hb hb' a ha', abs_of_pos (by linarith)]
    · simp only [if_pos hb', if_neg ha'.not_ge]
      rw [hmix a ha ha' b hb', abs_sub_comm, abs_of_pos (by linarith)]
    · simp only [if_neg ha'.not_ge, if_neg hb'.not_ge]
      rw [hα.2.2 _ (hneg a ha ha') _ (hneg b hb hb'), ← hLdef, ← sub_div, abs_div, abs_of_pos hL,
        div_mul_cancel₀ _ hL.ne', neg_sub_neg, abs_sub_comm]
  -- the amounts by which `r` extends backwards
  set S := {L : ℝ | 0 ≤ L ∧ ∃ σ : ℝ → N,
    (∀ s ∈ Ici (-L), ∀ t ∈ Ici (-L), dist (σ s) (σ t) = |s - t|) ∧ EqOn σ r (Ici 0)}
  have hSne : S.Nonempty := ⟨0, le_rfl, r, by rw [neg_zero]; exact hr, eqOn_refl _ _⟩
  by_cases hbdd : BddAbove S
  · exfalso
    obtain ⟨u, -, hu, huS⟩ := exists_seq_tendsto_sSup hSne hbdd
    set L := sSup S
    choose hu0 σ hσ hσr using huS
    have hL0 : 0 ≤ L := ge_of_tendsto' hu hu0
    have hmax : ∀ t : ℝ, -L ≤ t → Tendsto (fun i => max t (-u i)) atTop (𝓝 t) := fun t ht => by
      simpa [max_eq_left ht] using (tendsto_const_nhds (x := t)).max hu.neg
    obtain ⟨g, hg, hgr⟩ := exists_limit_isometric (S := Ici (-L)) (o := r 0)
      (show (0 : ℝ) ∈ Ici (-L) by simpa using hL0)
      (σ := fun i t => σ i (max t (-u i)))
      (fun i => by rw [max_eq_left (by simpa using hu0 i)]; exact hσr i self_mem_Ici)
      fun s hs t ht => (((hmax s hs).sub (hmax t ht)).abs).congr fun i =>
        (hσ i _ (mem_Ici.2 (le_max_right _ _)) _ (mem_Ici.2 (le_max_right _ _))).symm
    obtain ⟨L', hL', σ', hσ', hσ'g⟩ := hext (fun t => g (t - L)) fun s hs t ht => by
      rw [mem_Ici] at hs ht
      rw [hg _ (by simp [hs]) _ (by simp [ht]), sub_sub_sub_cancel_right]
    have hmem : L + L' ∈ S := by
      refine ⟨by linarith, fun t => σ' (t + L), fun s hs t ht => ?_, fun t ht => ?_⟩
      · rw [mem_Ici] at hs ht
        show dist (σ' (s + L)) (σ' (t + L)) = _
        rw [hσ' _ (by simp only [mem_Ici]; linarith) _ (by simp only [mem_Ici]; linarith),
          add_sub_add_right_eq_sub]
      · rw [mem_Ici] at ht
        show σ' (t + L) = r t
        rw [hσ'g (show (0 : ℝ) ≤ t + L by linarith)]
        simp only [add_sub_cancel_right]
        exact hgr t (by simp only [mem_Ici]; linarith) _ (Eventually.of_forall fun i => by
          rw [max_eq_left (by linarith [hu0 i])]
          exact hσr i ht)
    linarith [le_csSup hbdd hmem]
  · rw [not_bddAbove_iff] at hbdd
    choose u huS hu using fun i : ℕ => hbdd i
    choose hu0 σ hσ hσr using huS
    have hmax : ∀ t : ℝ, ∀ᶠ i in atTop, max t (-u i) = t := fun t => by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (-t)] with i hi
      exact max_eq_left (by linarith [hu i])
    obtain ⟨g, hg, -⟩ := exists_limit_isometric (S := univ) (o := r 0) (mem_univ (0 : ℝ))
      (σ := fun i t => σ i (max t (-u i)))
      (fun i => by rw [max_eq_left (by simpa using hu0 i)]; exact hσr i self_mem_Ici)
      fun s _ t _ => tendsto_const_nhds.congr' (by
        filter_upwards [hmax s, hmax t] with i hi hj
        rw [hσ i _ (mem_Ici.2 (le_max_right _ _)) _ (mem_Ici.2 (le_max_right _ _)), hi, hj])
    exact ⟨g, Isometry.of_dist_eq fun s t => by rw [hg s trivial t trivial, Real.dist_eq]⟩

namespace EuclideanFactor

variable {Y : Type*} [MetricSpace Y] [ChartedSpace (Space 3) Y] {o : Y} {k : ℕ}

omit [ChartedSpace (Space 3) Y] in
/-- The points of the space, in the two coordinates of a factor. -/
private theorem exists_lift (F : EuclideanFactor Y o k) :
    ∃ T : EuclideanSpace ℝ (Fin k) × F.fiber → Y,
      Continuous T ∧ Injective T ∧ ∀ p, F.P (T p) = p.1 ∧ F.π (T p) = p.2 := by
  choose T hTP hTπ using fun p : EuclideanSpace ℝ (Fin k) × F.fiber => F.surj p.2 p.1
  have hπ : ∀ p, F.π (T p) = (p.2 : Y) := fun p =>
    (hTπ p).trans (F.π_of_P_eq_zero _ p.2.2)
  refine ⟨T, ?_, fun p q h => Prod.ext (hTP p ▸ hTP q ▸ congrArg F.P h)
    (Subtype.ext (hπ p ▸ hπ q ▸ congrArg F.π h)), fun p => ⟨hTP p, hπ p⟩⟩
  refine (LipschitzWith.of_dist_le_mul (K := 2) fun p q => ?_).continuous
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
  rw [F.dist_sq, hTP, hTP, hπ, hπ, NNReal.coe_ofNat, mul_pow, Prod.dist_eq, Subtype.dist_eq]
  have h1 := pow_le_pow_left₀ dist_nonneg (le_max_left (dist p.1 q.1) (dist (p.2 : Y) q.2)) 2
  have h2 := pow_le_pow_left₀ dist_nonneg (le_max_right (dist p.1 q.1) (dist (p.2 : Y) q.2)) 2
  nlinarith

/-- Invariance of domain for maps of Euclidean space into the space. -/
private theorem isOpenMap_of_injective {g : Space 3 → Y} (hg : Continuous g) (hi : Injective g) :
    IsOpenMap g :=
  Brouwer.isOpenMap_of_continuous_of_injective (E := Space 3) (F := Space 3) rfl (ι := id)
    continuous_id injective_id (fun _ => ⟨OpenPartialHomeomorph.refl (Space 3), trivial⟩)
    (fun q => ⟨chartAt (Space 3) q, mem_chart_source (Space 3) q⟩) hg hi

/-- A factor of a three-manifold has dimension at most three. -/
theorem le_three (F : EuclideanFactor Y o k) : k ≤ 3 := by
  by_contra hk
  push Not at hk
  obtain ⟨T, hTc, hTi, hT⟩ := F.exists_lift
  let j : Space 3 → EuclideanSpace ℝ (Fin k) := fun x =>
    WithLp.toLp 2 fun i => if h : (i : ℕ) < 3 then x ⟨i, h⟩ else 0
  have hjc : Continuous j := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    by_cases h : (i : ℕ) < 3 <;> simp only [h, dite_true, dite_false] <;> fun_prop)
  have hji : Injective j := fun x y h => PiLp.ext fun i => by
    have hi : (i : ℕ) < k := by omega
    have h' := congrArg (fun z : EuclideanSpace ℝ (Fin k) => z.ofLp ⟨i, hi⟩) h
    simp only [j] at h'
    rw [dif_pos i.2, dif_pos i.2] at h'
    exact h'
  have hop := (isOpenMap_of_injective (g := fun x => T (j x, ⟨o, F.base_mem_fiber⟩))
    (hTc.comp (hjc.prodMk continuous_const))
    fun x y h => hji (congrArg Prod.fst (hTi h))).isOpen_range
  have hgc : Continuous fun s : ℝ =>
      T (s • EuclideanSpace.single (⟨3, hk⟩ : Fin k) (1 : ℝ), ⟨o, F.base_mem_fiber⟩) :=
    hTc.comp (Continuous.prodMk (by fun_prop) continuous_const)
  have h0 : T ((0 : ℝ) • EuclideanSpace.single (⟨3, hk⟩ : Fin k) (1 : ℝ), ⟨o, F.base_mem_fiber⟩) ∈
      range fun x => T (j x, ⟨o, F.base_mem_fiber⟩) :=
    ⟨0, congrArg T (Prod.ext (PiLp.ext fun i => by simp [j]) rfl)⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hop.preimage hgc) 0 h0
  obtain ⟨x, hx⟩ := hball (show ε / 2 ∈ ball (0 : ℝ) ε by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
    linarith)
  have := congrArg (fun z => z (⟨3, hk⟩ : Fin k)) (congrArg Prod.fst (hTi hx))
  simp [j] at this
  linarith

/-- A factor of dimension three of a connected three-manifold is all of it. -/
theorem exists_isometryEquiv [PreconnectedSpace Y] (F : EuclideanFactor Y o 3) :
    ∃ Φ : Y ≃ᵢ Space 3, ∀ y, Φ y = F.P y := by
  obtain ⟨T, hTc, hTi, hT⟩ := F.exists_lift
  set p : Space 3 → Y := fun v => T (v, ⟨o, F.base_mem_fiber⟩)
  have hp : ∀ v, F.P (p v) = v ∧ F.π (p v) = o := fun v => hT _
  have hiso : Isometry p := Isometry.of_dist_eq fun v w => by
    refine (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_
    rw [F.dist_sq, (hp v).1, (hp w).1, (hp v).2, (hp w).2, dist_self]
    ring
  have huniv : range p = univ := IsClopen.eq_univ
    ⟨hiso.isClosedEmbedding.isClosed_range,
      (isOpenMap_of_injective hiso.continuous hiso.injective).isOpen_range⟩ ⟨_, 0, rfl⟩
  have hb : Bijective p := ⟨hiso.injective, range_eq_univ.1 huniv⟩
  refine ⟨(IsometryEquiv.mk (Equiv.ofBijective p hb) hiso).symm, fun y => ?_⟩
  obtain ⟨v, rfl⟩ := hb.2 y
  rw [(hp v).1]
  exact (Equiv.ofBijective p hb).symm_apply_apply v

/-- Open segments in the fibre under a two-dimensional factor are open. -/
theorem isOpen_image_Ioo_of_two (F : EuclideanFactor Y o 2) {γ : ℝ → F.fiber} {x y : F.fiber}
    (hγ : IsSeg γ x y) (hxy : x ≠ y) : IsOpen (γ '' Ioo 0 1) := by
  obtain ⟨T, hTc, hTi, hT⟩ := F.exists_lift
  let pr : Space 3 → EuclideanSpace ℝ (Fin 2) := fun x => WithLp.toLp 2 ![x 0, x 1]
  have hprc : Continuous pr := (PiLp.continuous_toLp 2 _).comp (by fun_prop)
  have hγi : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, γ s = γ t → s = t :=
    fun s hs t ht h => by
    have := hγ.2.2 s hs t ht
    rw [h, dist_self, zero_eq_mul] at this
    exact sub_eq_zero.1 (abs_eq_zero.1 (this.resolve_right (dist_pos.2 hxy).ne'))
  have hmem : ∀ u, Real.sigmoid u ∈ Icc (0 : ℝ) 1 := fun u =>
    Ioo_subset_Icc_self (Real.range_sigmoid ▸ mem_range_self u)
  have hγc : ContinuousOn γ (Icc 0 1) :=
    (LipschitzOnWith.of_dist_le_mul (K := ⟨dist x y, dist_nonneg⟩) fun s hs t ht => by
      rw [hγ.2.2 s hs t ht, Real.dist_eq, mul_comm]; rfl).continuousOn
  set g : Space 3 → Y := fun x => T (pr x, γ (Real.sigmoid (x 2))) with hgdef
  have hgc : Continuous g := hTc.comp (hprc.prodMk
    (hγc.comp_continuous (_root_.continuous_sigmoid.comp (by fun_prop)) fun z => hmem _))
  have hgi : Injective g := fun a b h => by
    have h' := hTi h
    have h2 := Real.sigmoid_injective (hγi _ (hmem _) _ (hmem _) (congrArg Prod.snd h'))
    have h01 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => (v 0, v 1)) (congrArg Prod.fst h')
    simp only [pr, Prod.mk.injEq] at h01
    exact PiLp.ext fun i => by fin_cases i <;> simp_all
  have heq : γ '' Ioo 0 1 = Subtype.val ⁻¹' range g := by
    ext z
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ht, rfl⟩
      rw [← Real.range_sigmoid] at ht
      obtain ⟨u, rfl⟩ := ht
      refine ⟨WithLp.toLp 2 ![0, 0, u], F.ext ?_ ?_⟩
      · rw [hgdef, (hT _).1, (γ _).2]
        exact PiLp.ext fun i => by fin_cases i <;> simp [pr]
      · rw [hgdef, (hT _).2, F.π_of_P_eq_zero _ (γ _).2]
        simp
    · rintro ⟨a, ha⟩
      refine ⟨Real.sigmoid (a 2), Real.range_sigmoid ▸ mem_range_self _, Subtype.ext ?_⟩
      have := congrArg F.π ha
      rwa [hgdef, (hT _).2, F.π_of_P_eq_zero _ z.2] at this
  rw [heq]
  exact (isOpenMap_of_injective hgc hgi).isOpen_range.preimage continuous_subtype_val

/-- **Two dimensions.**  A fibre without lines under a two-dimensional factor is compact. -/
theorem isCompact_fiber_of_two [ProperSpace Y] (hY : IsNonnegCurved Y)
    (F : EuclideanFactor Y o 2) (hF : ¬ ∃ σ : ℝ → Y, Isometry σ ∧ ∀ t, σ t ∈ F.fiber) :
    IsCompact F.fiber := by
  obtain ⟨T, hTc, hTi, hT⟩ := F.exists_lift
  have : ProperSpace F.fiber := properSpace_of_isClosed F.isClosed_fiber
  have : Nonempty F.fiber := ⟨⟨o, F.base_mem_fiber⟩⟩
  by_contra hnc
  let pr : Space 3 → EuclideanSpace ℝ (Fin 2) := fun x => WithLp.toLp 2 ![x 0, x 1]
  have hprc : Continuous pr := (PiLp.continuous_toLp 2 _).comp (by fun_prop)
  suffices h : ∃ σ : ℝ → F.fiber, Isometry σ by
    obtain ⟨σ, hσ⟩ := h
    exact hF ⟨fun t => σ t, isometry_subtype_coe.comp hσ, fun t => (σ t).2⟩
  refine exists_line_of_no_end (hY.subtype F.isGeodConvex_fiber).exists_seg
    (fun h => hnc (by simpa using h.image continuous_subtype_val)) (fun γ x y hγ hxy => ?_)
    (fun r hr huniv => ?_)
  · exact F.isOpen_image_Ioo_of_two hγ hxy
  · -- no ray fills the fibre
    let Θ : Y → Space 3 := fun y =>
      WithLp.toLp 2 ![F.P y 0, F.P y 1, dist (F.π y) (r 0 : Y)]
    have hπc : Continuous F.π :=
      (LipschitzWith.of_dist_le_mul (K := 1) fun a b => by simpa using (F.dist_le a b).2).continuous
    have hΘc : Continuous Θ := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i
      exacts [(PiLp.continuous_apply 2 _ 0).comp F.continuous_P,
        (PiLp.continuous_apply 2 _ 1).comp F.continuous_P, hπc.dist continuous_const])
    have hray : ∀ y, ∃ t ∈ Ici (0 : ℝ), (r t : Y) = F.π y ∧ dist (F.π y) (r 0 : Y) = t :=
      fun y => by
      obtain ⟨t, ht, he⟩ := huniv.ge (mem_univ (⟨F.π y, F.P_π y⟩ : F.fiber))
      have he' : (r t : Y) = F.π y := congrArg Subtype.val he
      refine ⟨t, ht, he', ?_⟩
      rw [← he', ← Subtype.dist_eq, hr t ht 0 self_mem_Ici, sub_zero, abs_of_nonneg ht]
    have hΘi : Injective Θ := fun a b h => by
      obtain ⟨s, hs, hsa, hsd⟩ := hray a
      obtain ⟨t, ht, htb, htd⟩ := hray b
      have h0 := congrArg (fun v : (Space 3) => v 0) h
      have h1 := congrArg (fun v : (Space 3) => v 1) h
      have h2 := congrArg (fun v : (Space 3) => v 2) h
      simp [Θ] at h0 h1 h2
      refine F.ext (PiLp.ext fun i => by fin_cases i <;> assumption) ?_
      rw [← hsa, ← htb, ← hsd, h2, htd]
    have hop := (Brouwer.isOpenMap_of_continuous_of_injective (E := Space 3) (F := Space 3) rfl
      (ι := id) continuous_id injective_id
      (fun q : Y => ⟨chartAt (Space 3) q, mem_chart_source (Space 3) q⟩)
      (fun _ => ⟨OpenPartialHomeomorph.refl (Space 3), trivial⟩) hΘc hΘi).isOpen_range
    set y := T (0, r 0)
    have hy : Θ y = 0 := PiLp.ext fun i => by fin_cases i <;> simp [Θ, y, (hT _).1, (hT _).2]
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hop _ ⟨y, hy⟩
    obtain ⟨z, hz⟩ := hball (show EuclideanSpace.single (2 : Fin 3) (-(ε / 2)) ∈
        ball (0 : Space 3) ε by
      rw [mem_ball_zero_iff, PiLp.norm_single, norm_neg, Real.norm_eq_abs,
        abs_of_pos (half_pos hε)]
      linarith)
    have h2 := congrArg (fun v : (Space 3) => v 2) hz
    simp [Θ] at h2
    linarith [dist_nonneg (x := F.π z) (y := (r 0 : Y))]

/-- Every point of the fibre under a two-dimensional factor lies inside a segment: at an end the
factor and the distance from it would embed a neighbourhood in a half space. -/
theorem exists_seg_mem_Ioo_of_two [ProperSpace Y] (hY : IsNonnegCurved Y)
    (F : EuclideanFactor Y o 2) (y : F.fiber) :
    ∃ (γ : ℝ → F.fiber) (a b : F.fiber), IsSeg γ a b ∧ a ≠ b ∧ y ∈ γ '' Ioo 0 1 := by
  by_contra hend
  push Not at hend
  -- near `y` the distance from `y` tells the points apart
  obtain ⟨L, hL, hinj⟩ : ∃ L > 0, InjOn (fun w => dist y w) (ball y L) := by
    by_cases hN : ∀ w, w = y
    · exact ⟨1, one_pos, fun v _ w _ _ => (hN v).trans (hN w).symm⟩
    push Not at hN
    obtain ⟨z, hz⟩ := hN
    obtain ⟨γ, hγ⟩ := (hY.subtype F.isGeodConvex_fiber).exists_seg y z
    set L := dist y z
    have hL : 0 < L := dist_pos.2 hz.symm
    have hcont : ∀ {δ : ℝ → F.fiber} {a b}, IsSeg δ a b → ContinuousOn δ (Icc 0 1) :=
      fun {δ a b} hδ => (LipschitzOnWith.of_dist_le_mul (K := ⟨dist a b, dist_nonneg⟩)
        fun s hs t ht => by rw [hδ.2.2 s hs t ht, Real.dist_eq, mul_comm]; rfl).continuousOn
    have hO := F.isOpen_image_Ioo_of_two hγ hz.symm
    have hcl : IsClosed (γ '' Icc 0 1) := (isCompact_Icc.image_of_continuousOn (hcont hγ)).isClosed
    have hsub : ball y L \ {y} ⊆ γ '' Ioo 0 1 := by
      intro w hw
      by_contra hwO
      -- a set in the punctured ball that avoids the open segment
      have hsep : ∀ S : Set F.fiber, IsPreconnected S → S ⊆ ball y L \ {y} →
          ∀ v ∈ S, v ∈ γ '' Ioo 0 1 → S ⊆ γ '' Ioo 0 1 := by
        refine fun S hS hSW v hv hvO => hS.subset_left_of_subset_union hO hcl.isOpen_compl
          (disjoint_compl_right.mono_left (image_mono Ioo_subset_Icc_self)) (fun u hu => ?_)
          ⟨v, hv, hvO⟩
        by_cases h : u ∈ γ '' Icc 0 1
        · obtain ⟨t, ht, rfl⟩ := h
          have hd := hγ.dist_left ht
          refine Or.inl ⟨t, ⟨ht.1.lt_of_ne fun h0 => (hSW hu).2 ?_,
            ht.2.lt_of_ne fun h1 => ?_⟩, rfl⟩
          · rw [← h0, hγ.1]
            rfl
          · have := mem_ball'.1 (hSW hu).1
            rw [hd, h1, one_mul] at this
            exact this.false
        · exact Or.inr h
      obtain ⟨β, hβ⟩ := (hY.subtype F.isGeodConvex_fiber).exists_seg y w
      set d := dist y w
      have hd : 0 < d := dist_pos.2 fun h => hw.2 h.symm
      have hdL : d < L := mem_ball'.1 hw.1
      have hβO : ∀ s ∈ Ioc (0 : ℝ) 1, β s ∉ γ '' Ioo 0 1 := fun s hs hsO =>
        hwO (hβ.2.1 ▸ hsep (β '' Ioc 0 1)
          (isPreconnected_Ioc.image β ((hcont hβ).mono Ioc_subset_Icc_self))
          (by
            rintro _ ⟨t, ht, rfl⟩
            have := hβ.dist_left (Ioc_subset_Icc_self ht)
            refine ⟨mem_ball'.2 (this ▸ ?_), fun h => ?_⟩
            · exact (mul_le_of_le_one_left hd.le ht.2).trans_lt hdL
            · rw [mem_singleton_iff.1 h, dist_self] at this
              exact (mul_pos ht.1 hd).ne this)
          _ (mem_image_of_mem β hs) hsO (mem_image_of_mem β ⟨one_pos, le_rfl⟩))
      -- two points near `y` on the two sides, joined by a segment through `y`
      have h4 : (1 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      set a := γ (1 / 4) with ha
      set b := β (1 / 4)
      have hab : a ≠ b := fun h => hβO (1 / 4) ⟨by norm_num, by norm_num⟩
        ⟨1 / 4, ⟨by norm_num, by norm_num⟩, h⟩
      obtain ⟨α, hα⟩ := (hY.subtype F.isGeodConvex_fiber).exists_seg a b
      have hya := hγ.dist_left h4
      have hyb := hβ.dist_left h4
      by_cases hy : y ∈ α '' Icc 0 1
      · obtain ⟨t, ht, hty⟩ := hy
        refine hend α a b hα hab ⟨t, ⟨ht.1.lt_of_ne fun h0 => ?_, ht.2.lt_of_ne fun h1 => ?_⟩, hty⟩
        · rw [← h0, hα.1] at hty
          rw [← ha, hty, dist_self] at hya
          linarith
        · rw [h1, hα.2.1] at hty
          rw [show β (1 / 4) = y from hty, dist_self] at hyb
          linarith
      refine hβO (1 / 4) ⟨by norm_num, by norm_num⟩ (hsep (α '' Icc 0 1)
        (isPreconnected_Icc.image α (hcont hα)) ?_ a ⟨0, left_mem_Icc.2 zero_le_one, hα.1⟩
        ⟨1 / 4, ⟨by norm_num, by norm_num⟩, rfl⟩ ⟨1, right_mem_Icc.2 zero_le_one, hα.2.1⟩)
      rintro _ ⟨t, ht, rfl⟩
      refine ⟨mem_ball'.2 ?_, fun h => hy ⟨t, ht, h⟩⟩
      have h1 := dist_triangle y a (α t)
      have h2 := hα.dist_left ht
      have h3 := dist_triangle_left a b y
      have h5 : t * dist a b ≤ dist a b := mul_le_of_le_one_left dist_nonneg ht.2
      rw [← ha] at hya
      rw [show β (1 / 4) = b from rfl] at hyb
      linarith
    have hball : ∀ v ∈ ball y L, ∃ t ∈ Icc (0 : ℝ) 1, γ t = v ∧ dist y v = t * L := fun v hv => by
      rcases eq_or_ne v y with rfl | hne
      · exact ⟨0, left_mem_Icc.2 zero_le_one, hγ.1, by simp⟩
      obtain ⟨t, ht, rfl⟩ := hsub ⟨hv, hne⟩
      exact ⟨t, Ioo_subset_Icc_self ht, rfl, hγ.dist_left (Ioo_subset_Icc_self ht)⟩
    refine ⟨L, hL, fun v hv w hw hvw => ?_⟩
    obtain ⟨s, -, rfl, hsd⟩ := hball v hv
    obtain ⟨t, -, rfl, htd⟩ := hball w hw
    rw [mul_right_cancel₀ hL.ne' (hsd.symm.trans (hvw.trans htd))]
  -- so the factor and this distance embed a neighbourhood of `y` in a half space
  let π : Y → F.fiber := fun p => ⟨F.π p, F.P_π p⟩
  have hπc : Continuous π := Continuous.subtype_mk
    (LipschitzWith.of_dist_le_mul (K := 1) fun a b => by simpa using (F.dist_le a b).2).continuous _
  have hπy : π y = y := Subtype.ext (F.π_of_P_eq_zero _ y.2)
  let Θ : Y → Space 3 := fun p => WithLp.toLp 2 ![F.P p 0, F.P p 1, dist y (π p)]
  have hΘc : Continuous Θ := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i
    exacts [(PiLp.continuous_apply 2 _ 0).comp F.continuous_P,
      (PiLp.continuous_apply 2 _ 1).comp F.continuous_P, continuous_const.dist hπc])
  set e := chartAt (Space 3) (y : Y)
  have hye : (y : Y) ∈ e.source := mem_chart_source _ _
  set U := e.target ∩ e.symm ⁻¹' (π ⁻¹' ball y L) with hU
  have hUo : IsOpen U :=
    e.isOpen_inter_preimage_symm (isOpen_ball.preimage hπc)
  have hi : InjOn (Θ ∘ e.symm) U := fun u hu v hv huv => by
    have h0 := congrArg (fun w : Space 3 => w 0) huv
    have h1 := congrArg (fun w : Space 3 => w 1) huv
    have h2 := congrArg (fun w : Space 3 => w 2) huv
    simp [Θ] at h0 h1 h2
    refine e.symm.injOn hu.1 hv.1 (F.ext (PiLp.ext fun i => by fin_cases i <;> assumption) ?_)
    exact congrArg Subtype.val (hinj hu.2 hv.2 h2)
  have hop := Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl hUo
    (hΘc.comp_continuousOn (e.continuousOn_symm.mono inter_subset_left)) hi
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hop 0 ⟨e y, ⟨e.map_source hye, by
    simp [e.left_inv hye, hπy, hL]⟩, PiLp.ext fun i => by
    have hy0 : F.P (y : Y) = 0 := y.2
    fin_cases i <;> simp [Θ, e.left_inv hye, hπy, hy0]⟩
  obtain ⟨u, -, hu⟩ := hball (show EuclideanSpace.single (2 : Fin 3) (-(ε / 2)) ∈
      ball (0 : Space 3) ε by
    rw [mem_ball_zero_iff, PiLp.norm_single, norm_neg, Real.norm_eq_abs,
      abs_of_pos (half_pos hε)]
    linarith)
  have h2 := congrArg (fun v : Space 3 => v 2) hu
  simp [Θ] at h2
  linarith [dist_nonneg (x := y) (y := π (e.symm u))]

/-- **No lineless plane factor.**  A simply connected three-dimensional model has no
two-dimensional factor without lines in its fibre, as the fibre would be a circle. -/
theorem false_of_two [ProperSpace Y] [SimplyConnectedSpace Y] (hY : IsNonnegCurved Y)
    (F : EuclideanFactor Y o 2) (hF : ¬ ∃ σ : ℝ → Y, Isometry σ ∧ ∀ t, σ t ∈ F.fiber) : False := by
  let i : C(F.fiber, Y) := ⟨Subtype.val, continuous_subtype_val⟩
  let r : C(Y, F.fiber) := ⟨fun p => ⟨F.π p, F.P_π p⟩, Continuous.subtype_mk
    (LipschitzWith.of_dist_le_mul (K := 1) fun a b => by simpa using (F.dist_le a b).2).continuous
    _⟩
  have hr : ∀ p, r (i p) = p := fun p => Subtype.ext (F.π_of_P_eq_zero _ p.2)
  have : CompactSpace F.fiber := isCompact_iff_compactSpace.1 (F.isCompact_fiber_of_two hY hF)
  have : PathConnectedSpace F.fiber :=
    Function.Surjective.pathConnectedSpace (fun p => ⟨i p, hr p⟩) r.continuous
  have harcs : Port.HasArcs F.fiber := fun y => by
    obtain ⟨γ, a, b, hγ, hab, hy⟩ := F.exists_seg_mem_Ioo_of_two hY y
    have hc : Continuous fun t : unitInterval => γ t := continuousOn_iff_continuous_domRestrict.1
      (LipschitzOnWith.of_dist_le_mul (K := ⟨dist a b, dist_nonneg⟩) fun s hs t ht => by
        rw [hγ.2.2 s hs t ht, Real.dist_eq, mul_comm]; rfl).continuousOn
    have hi : Injective fun t : unitInterval => γ t := fun s t h => Subtype.ext <| by
      have h' := hγ.2.2 s s.2 t t.2
      rw [show γ s = γ t from h, dist_self, zero_eq_mul] at h'
      exact sub_eq_zero.1 (abs_eq_zero.1 (h'.resolve_right (dist_pos.2 hab).ne'))
    have hrange : range ((fun t : unitInterval => γ t) ∘ unitInterval.sigmoid) = γ '' Ioo 0 1 := by
      rw [range_comp, unitInterval.range_sigmoid]
      ext z
      exact ⟨fun ⟨t, ht, h⟩ => ⟨t, ⟨ht.1, ht.2⟩, h⟩,
        fun ⟨t, ht, h⟩ => ⟨⟨t, Ioo_subset_Icc_self ht⟩, ⟨ht.1, ht.2⟩, h⟩⟩
    exact ⟨_, ⟨(hc.isClosedEmbedding hi).isEmbedding.comp Topology.isEmbedding_sigmoid,
      hrange ▸ F.isOpen_image_Ioo_of_two hγ hab⟩, hrange ▸ hy⟩
  obtain ⟨φ⟩ := harcs.nonempty_homeomorph_circle
  let i' : C(Circle, Y) := i.comp (φ.symm : C(Circle, F.fiber))
  let r' : C(Y, Circle) := (φ : C(F.fiber, Circle)).comp r
  have hr' : ∀ z, r' (i' z) = z := fun z => by simp [r', i', hr]
  refine Circle.not_simplyConnectedSpace (simply_connected_iff_paths_homotopic'.2
    ⟨φ.surjective.pathConnectedSpace φ.continuous, fun {x y} p p' => ?_⟩)
  have h := (SimplyConnectedSpace.paths_homotopic (p.map i'.continuous)
    (p'.map i'.continuous)).map r'
  have hcast : ∀ q : Path x y, ((q.map i'.continuous).map r'.continuous).cast (hr' x).symm
      (hr' y).symm = q := fun q => by ext t; exact congrArg Subtype.val (hr' (q t))
  rw [← hcast p, ← hcast p']
  exact h.pathCast _ _

end EuclideanFactor

end LocalModels
