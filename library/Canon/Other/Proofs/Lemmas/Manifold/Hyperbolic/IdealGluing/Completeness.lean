import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealGluing.Stars
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.StraightPath

/-!
# Completeness of the glued ideal tetrahedra

As the horospheres match, the least pairing of a point with the null forms at the vertices of a
tetrahedron, cut off at a small constant, agrees on all tetrahedra of a star. Along a segment it
falls at most exponentially, and where it is bounded below stars continue on balls of a fixed
radius. Hence stars continue along segments, and the placed tetrahedra tile hyperbolic space.

## Main results

* `Canon.IdealGluing.exists_mem_tile`
* `Canon.IdealGluing.mem_tileStar_of_mem`
-/

noncomputable section

open Matrix Set Filter Topology Real
open scoped MatrixGroups

namespace Canon.IdealGluing

open UpperHalfSpace3 IdealTetrahedron

variable {ι : Type*} {D : IdealGluing ι} {G : Type*} [Group G] [MulAction G UpperHalfSpace3]
  {p : ι → Fin 4 → G}

/-- Translation of placed tetrahedra. -/
def translateTile (γ : G) (t : G × ι) : G × ι := (γ * t.1, t.2)

theorem tileCoord_translateTile (γ : G) (t : G × ι) (x : UpperHalfSpace3) :
    D.tileCoord (translateTile γ t) (γ • x) = D.tileCoord t x := by
  simp [tileCoord, translateTile, mul_smul]

theorem mem_tile_translateTile (γ : G) (t : G × ι) (x : UpperHalfSpace3) :
    γ • x ∈ D.tile (translateTile γ t) ↔ x ∈ D.tile t := by
  simp [tile, tileCoord_translateTile]

theorem Cross.translate {x : UpperHalfSpace3} {t t' : G × ι} (h : D.Cross p x t t') (γ : G) :
    D.Cross p (γ • x) (translateTile γ t) (translateTile γ t') := by
  obtain ⟨a, ht, ha, rfl⟩ := h
  exact ⟨a, (mem_tile_translateTile γ t x).2 ht, by rw [tileCoord_translateTile, ha],
    Prod.ext (mul_assoc γ t.1 _).symm rfl⟩

theorem tileStar_translateTile (γ : G) (t : G × ι) (x : UpperHalfSpace3) :
    D.tileStar p (γ • x) (translateTile γ t) = translateTile γ '' D.tileStar p x t := by
  refine subset_antisymm (fun t' h => ?_) ?_
  · induction h with
    | refl => exact mem_image_of_mem _ (mem_tileStar_self x t)
    | @tail u v _ hc ih =>
      obtain ⟨u, hu, rfl⟩ := ih
      have h' := hc.translate γ⁻¹
      rw [inv_smul_smul, show translateTile γ⁻¹ (translateTile γ u) = u from
        Prod.ext (inv_mul_cancel_left γ u.1) rfl] at h'
      exact ⟨_, hu.tail h', Prod.ext (mul_inv_cancel_left γ v.1) rfl⟩
  · rintro _ ⟨t', h, rfl⟩
    induction h with
    | refl => exact mem_tileStar_self _ _
    | tail _ hc ih => exact ih.tail (hc.translate γ)

variable (D) in
/-- The least pairing of a point with the forms at the vertices of a placed tetrahedron, cut off
at `ε`. -/
def cuspGap (ε : ℝ) (t : G × ι) (x : UpperHalfSpace3) : ℝ :=
  min ε (Finset.univ.inf' Finset.univ_nonempty
    fun k => formPairing (t.1⁻¹ • x).toHermitian (nullForm (D.vertex t.2 k)))

theorem cuspGap_pos (hD : D.IsMatched) {ε : ℝ} (hε : 0 < ε) (t : G × ι) (x : UpperHalfSpace3) :
    0 < D.cuspGap ε t x :=
  lt_min hε <| (Finset.lt_inf'_iff _).2 fun k _ => formPairing_toHermitian_pos _ fun h =>
    (hD.independent t.2).ne_zero k (by simp [h, nullForm])

theorem cuspGap_le (ε : ℝ) (t : G × ι) (x : UpperHalfSpace3) (k : Fin 4) :
    D.cuspGap ε t x ≤ formPairing (t.1⁻¹ • x).toHermitian (nullForm (D.vertex t.2 k)) :=
  (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ k))

/-- The cut-off agrees on neighbours through a point, when it is below the horoballs that reach
opposite faces. -/
theorem Cross.cuspGap_eq (hD : D.IsMatched) (hp : D.IsGauge p) {ε : ℝ}
    (hε : ∀ i, ∀ z ∈ closedCell (D.vertex i), ∀ a, pointCoord (D.vertex i) z a = 0 →
      ε ≤ formPairing z.toHermitian (nullForm (D.vertex i a)))
    {x : UpperHalfSpace3} {t t' : G × ι} (h : D.Cross p x t t') :
    D.cuspGap ε t' x = D.cuspGap ε t x := by
  suffices key : ∀ t t', D.Cross p x t t' → D.cuspGap ε t x ≤ D.cuspGap ε t' x from
    le_antisymm (key _ _ (h.symm hD hp)) (key _ _ h)
  intro t t' h
  have hm := h.mem hD hp
  obtain ⟨a, ht, ha, rfl⟩ := h
  refine le_min (min_le_left _ _) (Finset.le_inf' _ _ fun l _ => ?_)
  obtain ⟨b, rfl⟩ := (D.perm t.2 a).surjective l
  by_cases hb : b = a
  · subst hb
    exact (min_le_left _ _).trans (hε _ _ hm _ (by
      exact (tileCoord_neighbourTile_of_zero hD hp ha b).trans ha))
  · refine (cuspGap_le ε t x b).trans (le_of_eq ?_)
    simp only [neighbourTile, _root_.mul_inv_rev, inv_inv, mul_smul, hp.smul_eq, toHermitian_smul]
    rw [← hD.nullForm_pairing _ _ _ hb, nullForm_mulVec, formPairing_congr]

theorem cuspGap_eq_of_mem (hD : D.IsMatched) (hp : D.IsGauge p) {ε : ℝ}
    (hε : ∀ i, ∀ z ∈ closedCell (D.vertex i), ∀ a, pointCoord (D.vertex i) z a = 0 →
      ε ≤ formPairing z.toHermitian (nullForm (D.vertex i a)))
    {x : UpperHalfSpace3} {t t' : G × ι} (h : t' ∈ D.tileStar p x t) :
    D.cuspGap ε t' x = D.cuspGap ε t x := by
  induction h with
  | refl => rfl
  | tail _ hc ih => exact (hc.cuspGap_eq hD hp hε).trans ih

variable [IsIsometricSMul G UpperHalfSpace3]

/-- The cut-off changes at most exponentially in the distance. -/
theorem cuspGap_le_exp_mul {ε : ℝ} (hε : 0 ≤ ε) (t : G × ι) (x y : UpperHalfSpace3) :
    D.cuspGap ε t y ≤ exp (dist x y) * D.cuspGap ε t x := by
  rw [cuspGap, cuspGap, mul_min_of_nonneg _ _ (exp_pos _).le]
  refine min_le_min (le_mul_of_one_le_left hε (one_le_exp dist_nonneg)) ?_
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin 4))
    fun k => formPairing (t.1⁻¹ • x).toHermitian (nullForm (D.vertex t.2 k))
  rw [hk]
  refine (Finset.inf'_le _ (Finset.mem_univ k)).trans ?_
  rw [← dist_smul t.1⁻¹ x y]
  exact formPairing_le_exp_mul _ _ _

variable [Finite ι]

omit [Group G] [MulAction G UpperHalfSpace3] [IsIsometricSMul G UpperHalfSpace3] in
/-- One cut-off serves all the tetrahedra. -/
theorem exists_cutoff (hD : D.IsMatched) : ∃ ε > 0, ∀ i, ∀ z ∈ closedCell (D.vertex i), ∀ a,
    pointCoord (D.vertex i) z a = 0 →
      ε ≤ formPairing z.toHermitian (nullForm (D.vertex i a)) := by
  have := Fintype.ofFinite ι
  choose e he hle using fun i => exists_pos_le_formPairing (hD.independent i)
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨1, one_pos, fun i => h.elim i⟩
  · exact ⟨Finset.univ.inf' Finset.univ_nonempty e, (Finset.lt_inf'_iff _).2 fun i _ => he i,
      fun i z hz a ha => (Finset.inf'_le _ (Finset.mem_univ i)).trans (hle i z hz a ha)⟩

/-- Where the cut-off is bounded below, stars continue on balls of one radius. -/
theorem exists_uniform_radius (hD : D.IsMatched) (hp : D.IsGauge p) {ε c : ℝ} (hc : 0 < c) :
    ∃ r > 0, ∀ t x, x ∈ D.tile t → c ≤ D.cuspGap ε t x →
      ∃ σ, (D.starSystem hD hp).IsContinuation id σ (Metric.ball x r) ∧
        σ x = D.tileStar p x t := by
  have hsec : ∀ i z, z ∈ D.tile ((1 : G), i) → ∃ ρ > 0, (D.starSystem hD hp).IsContinuation id
      (fun y => D.tileStar p z ((1 : G), i) ∩ tilesAt D.tile y) (Metric.ball z (2 * ρ)) := by
    intro i z hz
    obtain ⟨U, hU, hzU, h⟩ := StarSystem.IsStar.exists_isContinuation
      (S := D.starSystem hD hp) ⟨_, hz, rfl⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU z hzU
    exact ⟨δ / 2, half_pos hδ, h.mono (by rw [mul_div_cancel₀ δ two_ne_zero]; exact hball)⟩
  choose ρ hρ hsec using hsec
  have := Fintype.ofFinite ι
  have hcov : ∀ i, ∃ r > 0, ∀ x, x ∈ D.tile ((1 : G), i) → c ≤ D.cuspGap ε ((1 : G), i) x →
      ∃ σ, (D.starSystem hD hp).IsContinuation id σ (Metric.ball x r) ∧
        σ x = D.tileStar p x ((1 : G), i) := by
    intro i
    set K := {z ∈ closedCell (D.vertex i) |
      ∀ k, c ≤ formPairing z.toHermitian (nullForm (D.vertex i k))}
    have hK : K ⊆ D.tile ((1 : G), i) := fun z hz => by
      rw [mem_tile_iff, inv_one, one_smul]; exact hz.1
    obtain ⟨s, hs⟩ := (isCompact_thickPart (hD.independent i) hc).elim_finite_subcover
      (fun z : K => Metric.ball z.1 (ρ i z.1 (hK z.2))) (fun z => Metric.isOpen_ball)
      fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, Metric.mem_ball_self (hρ _ _ _)⟩
    rcases s.eq_empty_or_nonempty with rfl | hne
    · refine ⟨1, one_pos, fun x hx hgap => absurd (hs (show x ∈ K from ⟨?_, fun k => ?_⟩)) ?_⟩
      · rwa [mem_tile_iff, inv_one, one_smul] at hx
      · simpa using hgap.trans (cuspGap_le ε _ x k)
      · simp
    refine ⟨s.inf' hne fun z => ρ i z.1 (hK z.2),
      (Finset.lt_inf'_iff _).2 fun z _ => hρ _ _ _, fun x hx hgap => ?_⟩
    have hxK : x ∈ K := ⟨by rwa [mem_tile_iff, inv_one, one_smul] at hx,
      fun k => by simpa using hgap.trans (cuspGap_le ε _ x k)⟩
    obtain ⟨z, hzs, hxz⟩ := mem_iUnion₂.1 (hs hxK)
    have hr : s.inf' hne (fun z => ρ i z.1 (hK z.2)) ≤ ρ i z.1 (hK z.2) :=
      Finset.inf'_le _ hzs
    have hsub : Metric.ball x (s.inf' hne fun z => ρ i z.1 (hK z.2)) ⊆
        Metric.ball z.1 (2 * ρ i z.1 (hK z.2)) := by
      refine Metric.ball_subset_ball' ?_
      linarith [Metric.mem_ball.1 hxz]
    refine ⟨_, (hsec i z.1 (hK z.2)).mono hsub, ?_⟩
    have hstar := (hsec i z.1 (hK z.2) x (hsub (Metric.mem_ball_self
      ((Finset.lt_inf'_iff _).2 fun z _ => hρ _ _ _)))).1
    exact hstar.eq_star ⟨mem_tileStar_self _ _, hx⟩
  choose r hr hcov using hcov
  obtain ⟨r₀, hr₀, hle⟩ : ∃ r₀ > 0, ∀ i, r₀ ≤ r i := by
    rcases isEmpty_or_nonempty ι with h | h
    · exact ⟨1, one_pos, fun i => h.elim i⟩
    · exact ⟨Finset.univ.inf' Finset.univ_nonempty r, (Finset.lt_inf'_iff _).2 fun i _ => hr i,
        fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩
  refine ⟨r₀, hr₀, fun t x hx hgap => ?_⟩
  obtain ⟨γ, i⟩ := t
  have hγ : translateTile γ ((1 : G), i) = (γ, i) := Prod.ext (mul_one γ) rfl
  have hx' : γ⁻¹ • x ∈ D.tile ((1 : G), i) := by
    rw [← mem_tile_translateTile γ, smul_inv_smul, hγ]; exact hx
  obtain ⟨σ, hσ, hσx⟩ := hcov i _ hx' (by simpa [cuspGap] using hgap)
  refine ⟨fun y => translateTile γ '' σ (γ⁻¹ • y), fun y hy => ?_, ?_⟩
  · have hy' : γ⁻¹ • y ∈ Metric.ball (γ⁻¹ • x) (r i) := by
      rw [Metric.mem_ball, dist_smul]
      exact (Metric.mem_ball.1 hy).trans_le (hle i)
    obtain ⟨⟨t', ht', hstar⟩, hev⟩ := hσ _ hy'
    refine ⟨⟨translateTile γ t', ?_, ?_⟩, ?_⟩
    · rw [id_eq, ← smul_inv_smul γ y]
      exact (mem_tile_translateTile γ t' _).2 ht'
    · change translateTile γ '' σ (γ⁻¹ • y) = D.tileStar p y (translateTile γ t')
      conv_rhs => rw [← smul_inv_smul γ y]
      rw [tileStar_translateTile]
      exact congrArg _ hstar
    · rw [Metric.isOpen_ball.nhdsWithin_eq hy'] at hev
      filter_upwards [nhdsWithin_le_nhds
        ((isometry_smul UpperHalfSpace3 γ⁻¹).continuous.continuousAt.eventually hev)] with z hz
      simp only [hz, id_eq]
      ext u
      constructor
      · rintro ⟨v, ⟨hv, hv'⟩, rfl⟩
        refine ⟨mem_image_of_mem _ hv, ?_⟩
        show z ∈ D.tile (translateTile γ v)
        rw [← smul_inv_smul γ z]
        exact (mem_tile_translateTile γ v _).2 hv'
      · rintro ⟨⟨v, hv, rfl⟩, hv'⟩
        refine ⟨v, ⟨hv, ?_⟩, rfl⟩
        show γ⁻¹ • z ∈ D.tile v
        rw [← mem_tile_translateTile γ, smul_inv_smul]
        exact hv'
  · simp only [hσx]
    rw [← tileStar_translateTile, smul_inv_smul, hγ]

/-- Stars continue along straight paths. -/
theorem exists_continuation_segment (hD : D.IsMatched) (hp : D.IsGauge p) {x₀ : UpperHalfSpace3}
    {t₀ : G × ι} (ht₀ : x₀ ∈ D.tile t₀) (y : UpperHalfSpace3) :
    ∃ σ, (D.starSystem hD hp).IsContinuation (segmentPath x₀ y) σ (Icc 0 1) ∧
      σ 0 = D.tileStar p x₀ t₀ := by
  set P := segmentPath x₀ y with hP
  have hP0 : P 0 = x₀ := by
    ext1 <;> simp [P, segmentPath]
  have hPc : Continuous P :=
    (continuous_segmentPath x₀).comp (continuous_const.prodMk continuous_id)
  obtain ⟨L, hL, hlip⟩ := exists_dist_segmentPath_le x₀ y
  obtain ⟨ε, hε, hcut⟩ := exists_cutoff hD
  set c := exp (-L) * D.cuspGap ε t₀ x₀ with hcdef
  obtain ⟨r, hr, hball⟩ :=
    exists_uniform_radius hD hp (ε := ε) (mul_pos (exp_pos (-L)) (cuspGap_pos hD hε t₀ x₀))
  have hbound : ∀ σ τ, 0 ≤ τ → τ ≤ 1 →
      (D.starSystem hD hp).IsContinuation P σ (Icc 0 τ) → σ 0 = D.tileStar p x₀ t₀ →
      ∀ t ∈ σ τ, c ≤ D.cuspGap ε t (P τ) := by
    intro σ τ hτ0 hτ1 hσ h0 t ht
    have hne : ∀ s, s ∈ Icc 0 τ → ∃ u, u ∈ σ s := fun s hs => (hσ s hs).1.nonempty
    classical
    set F : ℝ → ℝ := fun s => if h : s ∈ Icc 0 τ then D.cuspGap ε (hne s h).choose (P s) else 1
    have hF : ∀ s ∈ Icc 0 τ, ∀ u ∈ σ s, F s = D.cuspGap ε u (P s) := fun s hs u hu => by
      simp only [F, dif_pos hs]
      refine cuspGap_eq_of_mem hD hp hcut ?_
      show (hne s hs).choose ∈ (D.starSystem hD hp).star (P s) u
      rw [← (hσ s hs).1.eq_star hu]
      exact (hne s hs).choose_spec
    have hFpos : ∀ s ∈ Icc 0 τ, 0 < F s := fun s hs => by
      simp only [F, dif_pos hs]
      exact cuspGap_pos hD hε _ _
    have hmono : log (F 0) + L * 0 ≤ log (F τ) + L * τ := by
      refine le_of_locally_monotone (H := fun s => log (F s) + L * s) hτ0 fun s hs => ?_
      filter_upwards [(hσ s hs).2, self_mem_nhdsWithin] with s' hs' hs'τ
      obtain ⟨u, hu⟩ := hne s' hs'τ
      have hu' : u ∈ σ s := (hs' ▸ hu : u ∈ σ s ∩ _).1
      have key : ∀ a ∈ Icc 0 τ, ∀ b ∈ Icc 0 τ, u ∈ σ a → u ∈ σ b →
          log (F a) ≤ log (F b) + L * |a - b| := by
        intro a ha b hb hua hub
        rw [← log_exp (L * |a - b|), ← log_mul (hFpos b hb).ne' (exp_pos _).ne']
        refine log_le_log (hFpos a ha) ?_
        rw [hF a ha u hua, hF b hb u hub, mul_comm]
        refine (cuspGap_le_exp_mul hε.le u (P b) (P a)).trans ?_
        refine mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) (cuspGap_pos hD hε _ _).le
        rw [dist_comm]
        exact hlip a ⟨ha.1, ha.2.trans hτ1⟩ b ⟨hb.1, hb.2.trans hτ1⟩
      constructor <;> intro hle
      · have := key s hs s' hs'τ hu' hu
        rw [abs_of_nonpos (sub_nonpos.2 hle)] at this
        linarith
      · have := key s' hs'τ s hs hu hu'
        rw [abs_of_nonpos (sub_nonpos.2 hle)] at this
        linarith
    have hstart : F 0 = D.cuspGap ε t₀ x₀ := by
      rw [hF 0 (left_mem_Icc.2 hτ0) t₀ (h0 ▸ mem_tileStar_self x₀ t₀), hP0]
    have hend := hF τ (right_mem_Icc.2 hτ0) t ht
    rw [← hend, hcdef, ← hstart, ← log_le_log_iff
      (mul_pos (exp_pos _) (hFpos 0 (left_mem_Icc.2 hτ0))) (hFpos τ (right_mem_Icc.2 hτ0)),
      log_mul (exp_pos _).ne' (hFpos 0 (left_mem_Icc.2 hτ0)).ne', log_exp]
    nlinarith [mul_le_mul_of_nonneg_left hτ1 hL]
  obtain ⟨N, hN⟩ := exists_nat_gt (L / r)
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg hL hr.le) hN
  set h := (1 : ℝ) / N with hh
  have hh0 : 0 < h := by positivity
  have hLh : L * h < r := by
    rw [div_lt_iff₀ hr] at hN
    rw [hh, mul_one_div, div_lt_iff₀ hN0]
    linarith
  suffices hk : ∀ k : ℕ, k ≤ N →
      ∃ σ, (D.starSystem hD hp).IsContinuation P σ (Icc 0 (k * h)) ∧
        σ 0 = D.tileStar p x₀ t₀ by
    obtain ⟨σ, hσ, h0⟩ := hk N le_rfl
    rw [hh, mul_one_div_cancel hN0.ne'] at hσ
    exact ⟨σ, hσ, h0⟩
  intro k
  induction k with
  | zero =>
    refine fun _ => ⟨fun _ => D.tileStar p x₀ t₀, fun s hs => ?_, rfl⟩
    obtain rfl : s = 0 := by simp at hs; exact hs
    refine ⟨⟨t₀, by rwa [hP0], by rw [hP0]; rfl⟩, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s' hs'
    obtain rfl : s' = 0 := by simp at hs'; exact hs'
    rw [hP0]
    exact (inter_eq_left.2 fun t ht =>
      show x₀ ∈ D.tile t from mem_of_mem_tileStar hD hp ht₀ ht).symm
  | succ k ih =>
    intro hk
    obtain ⟨σ, hσ, h0⟩ := ih (Nat.le_of_succ_le hk)
    set a := (k : ℝ) * h with ha
    have ha0 : 0 ≤ a := by positivity
    have ha1 : a + h ≤ 1 := by
      have : ((k : ℝ) + 1) * h ≤ N * h :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hh0.le
      rw [hh, mul_one_div_cancel hN0.ne'] at this
      rw [ha]
      linarith [show ((k : ℝ) + 1) * h = k * h + h by ring]
    rw [Nat.cast_succ, add_mul, one_mul, ← ha]
    obtain ⟨t, ht⟩ := (hσ a (right_mem_Icc.2 ha0)).1.nonempty
    obtain ⟨sec, hsec, hsa⟩ := hball t (P a) ((hσ a (right_mem_Icc.2 ha0)).1.subset ht)
      (hbound σ a ha0 (by linarith) hσ h0 t ht)
    have hmaps : MapsTo P (Icc (max 0 (a - h)) (a + h)) (Metric.ball (P a) r) := fun s hs => by
      rw [Metric.mem_ball]
      refine (hlip s ⟨(le_max_left _ _).trans hs.1, hs.2.trans ha1⟩ a
        ⟨ha0, by linarith⟩).trans_lt (lt_of_le_of_lt ?_ hLh)
      refine mul_le_mul_of_nonneg_left ?_ hL
      rw [abs_le]
      constructor <;> linarith [hs.2, (le_max_right 0 (a - h)).trans hs.1]
    have hnext := hsec.comp (g := P) hPc.continuousOn hmaps
    have hmid : max 0 (a - h) ≤ a := max_le ha0 (by linarith)
    have heq : EqOn σ (sec ∘ P) (Icc (max 0 (a - h)) a) :=
      (hσ.mono (Icc_subset_Icc (le_max_left _ _) le_rfl)).eqOn
        (hnext.mono (Icc_subset_Icc le_rfl (by linarith))) isPreconnected_Icc
        (right_mem_Icc.2 hmid)
        (((hσ a (right_mem_Icc.2 ha0)).1.eq_star ht).trans hsa.symm)
    classical
    refine ⟨fun s => if s ≤ a then σ s else sec (P s), fun s hs => ?_, by simp [ha0, h0]⟩
    rcases lt_trichotomy s a with hlt | hsa' | hgt
    · simp only [if_pos hlt.le]
      refine ⟨(hσ s ⟨hs.1, hlt.le⟩).1, ?_⟩
      have hev := (hσ s ⟨hs.1, hlt.le⟩).2
      have hnh : 𝓝[Icc 0 (a + h)] s ≤ 𝓝[Icc 0 a] s := by
        refine nhdsWithin_le_iff.2 (mem_nhdsWithin.2 ⟨Iio a, isOpen_Iio, hlt, ?_⟩)
        exact fun z hz => ⟨hz.2.1, le_of_lt hz.1⟩
      filter_upwards [hnh hev, nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with z hz hza
      simp only [if_pos (le_of_lt (mem_Iio.1 hza)), hz]
    · subst hsa'
      simp only [le_refl, if_true]
      refine ⟨(hσ a (right_mem_Icc.2 ha0)).1, ?_⟩
      have hsmem : a ∈ Icc (max 0 (a - h)) (a + h) := ⟨hmid, by linarith⟩
      have hev := (hnext a hsmem).2
      have hnh : Icc (max 0 (a - h)) (a + h) ∈ 𝓝[Icc 0 (a + h)] a := by
        refine mem_nhdsWithin.2 ⟨Ioi (a - h), isOpen_Ioi, by simp [hh0], fun z hz => ?_⟩
        exact ⟨max_le hz.2.1 (mem_Ioi.1 hz.1).le, hz.2.2⟩
      filter_upwards [nhdsWithin_le_iff.2 hnh hev, hnh] with z hz hzI
      simp only [Function.comp_apply, id_eq] at hz
      rw [heq (right_mem_Icc.2 hmid)]
      split_ifs with hza
      · rw [heq ⟨hzI.1, hza⟩]; exact hz
      · exact hz
    · have hsmem : s ∈ Icc (max 0 (a - h)) (a + h) := ⟨hmid.trans hgt.le, hs.2⟩
      simp only [if_neg (not_le.2 hgt)]
      refine ⟨(hnext s hsmem).1, ?_⟩
      have hnh : Icc (max 0 (a - h)) (a + h) ∈ 𝓝[Icc 0 (a + h)] s := by
        refine mem_nhdsWithin.2 ⟨Ioi a, isOpen_Ioi, hgt, fun z hz => ?_⟩
        exact ⟨hmid.trans (mem_Ioi.1 hz.1).le, hz.2.2⟩
      filter_upwards [nhdsWithin_le_iff.2 hnh (hnext s hsmem).2,
        nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with z hz hza
      simp only [if_neg (not_le.2 (mem_Ioi.1 hza))]
      exact hz

omit [IsIsometricSMul G UpperHalfSpace3] [Finite ι] in
/-- Neighbours across a face share a point. -/
theorem exists_cross (hD : D.IsMatched) (t : G × ι) (a : Fin 4) :
    ∃ x, D.Cross p x t (D.neighbourTile p t a) := by
  set u : Fin 4 → ℝ := fun b => if b = a then 0 else 1 / 3 with hudef
  have hu : u ∈ weightSimplex := by
    refine ⟨⟨fun b => by simp only [hudef]; split_ifs <;> norm_num, ?_⟩,
      fun b => by simp only [hudef]; split_ifs <;> norm_num⟩
    fin_cases a <;> simp [hudef, Fin.sum_univ_four] <;> norm_num
  have hy := cellPoint_mem (hD.independent t.2) hu
  refine ⟨t.1 • cellPoint (D.vertex t.2) u, a, by rw [mem_tile_iff, inv_smul_smul]; exact hy,
    ?_, rfl⟩
  rw [tileCoord, inv_smul_smul, pointCoord_cellPoint (hD.independent t.2) hu]
  simp [hudef]

omit [Finite ι] in
/-- The stars link all placed tetrahedra, when the pairings generate the group. -/
theorem eqvGen_star (hD : D.IsMatched) (hp : D.IsGauge p)
    (hgen : Subgroup.closure (range fun q : ι × Fin 4 => p q.1 q.2) = ⊤) (t t' : G × ι) :
    Relation.EqvGen (fun t t' => ∃ x, x ∈ D.tile t ∧ t' ∈ (D.starSystem hD hp).star x t) t t' := by
  set R := fun t t' : G × ι => ∃ x, x ∈ D.tile t ∧ t' ∈ (D.starSystem hD hp).star x t
  have hnb : ∀ t a, Relation.EqvGen R t (D.neighbourTile p t a) := fun t a => by
    obtain ⟨x, hx⟩ := exists_cross (p := p) hD t a
    exact .rel _ _ ⟨x, hx.choose_spec.1, Relation.ReflTransGen.single hx⟩
  have hmove : ∀ γ i j, Relation.EqvGen R (γ, i) (γ, j) := fun γ i j => by
    induction hp.connected i j with
    | rel i j h =>
      obtain ⟨a, rfl, ha⟩ := h
      simpa [neighbourTile, ha] using hnb (γ, i) a
    | refl i => exact .refl _
    | symm i j _ ih => exact ih.symm _ _
    | trans i j k _ _ ih ih' => exact ih.trans _ _ _ ih'
  have hone : ∀ γ i, Relation.EqvGen R (γ, i) ((1 : G), i) := by
    intro γ
    have hγ : γ ∈ Subgroup.closure (range fun q : ι × Fin 4 => p q.1 q.2) := hgen ▸ trivial
    induction hγ using Subgroup.closure_induction_right with
    | one => exact fun i => .refl _
    | mul_right x _ y hy ih =>
      obtain ⟨⟨j, a⟩, rfl⟩ := hy
      intro i
      have h := hnb (x * p j a, j) a
      simp only [neighbourTile, mul_inv_cancel_right] at h
      exact ((hmove _ i j).trans _ _ _ h).trans _ _ _ ((hmove _ _ i).trans _ _ _ (ih i))
    | mul_inv_cancel x _ y hy ih =>
      obtain ⟨⟨j, a⟩, rfl⟩ := hy
      intro i
      have h := hnb (x, j) a
      simp only [neighbourTile] at h
      exact (((hmove _ i _).trans _ _ _ (h.symm _ _)).trans _ _ _ (hmove _ _ i)).trans _ _ _ (ih i)
  exact ((hone t.1 t.2).trans _ _ _ (hmove 1 t.2 t'.2)).trans _ _ _ ((hone t'.1 t'.2).symm _ _)

/-- Every point has one star, the placed tetrahedra there, and it covers a neighbourhood. -/
theorem exists_globalStar [Nonempty ι] (hD : D.IsMatched) (hp : D.IsGauge p)
    (hgen : Subgroup.closure (range fun q : ι × Fin 4 => p q.1 q.2) = ⊤) :
    ∃ stars : UpperHalfSpace3 → Set (G × ι),
      (D.starSystem hD hp).IsContinuation id stars univ ∧ ∀ x, stars x = tilesAt D.tile x := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨x₀, hx₀⟩ := exists_cross (p := p) hD ((1 : G), i) 0
  obtain ⟨a, ht₀, -⟩ := hx₀
  refine StarSystem.exists_global (S := D.starSystem hD hp) (isPreconnected_tile hD)
    (eqvGen_star hD hp hgen) ht₀
    (segmentPath x₀) (continuous_segmentPath x₀) (fun y => ?_) (fun y => ?_) (fun r => ?_)
    (exists_continuation_segment hD hp ht₀)
  · ext1 <;> simp [segmentPath]
  · ext1 <;> simp [segmentPath]
  · ext1
    · simp [segmentPath, sub_smul]
    · simp [segmentPath]; ring

/-- The placed tetrahedra cover hyperbolic space. -/
theorem exists_mem_tile [Nonempty ι] (hD : D.IsMatched) (hp : D.IsGauge p)
    (hgen : Subgroup.closure (range fun q : ι × Fin 4 => p q.1 q.2) = ⊤) (x : UpperHalfSpace3) :
    ∃ t : G × ι, x ∈ D.tile t := by
  obtain ⟨stars, hstars, heq⟩ := exists_globalStar hD hp hgen
  obtain ⟨t, ht⟩ := (hstars x trivial).1.nonempty
  exact ⟨t, (heq x ▸ ht : t ∈ tilesAt D.tile x)⟩

/-- Any two placed tetrahedra at a point are in one star there. -/
theorem mem_tileStar_of_mem (hD : D.IsMatched) (hp : D.IsGauge p)
    (hgen : Subgroup.closure (range fun q : ι × Fin 4 => p q.1 q.2) = ⊤) {x : UpperHalfSpace3}
    {t t' : G × ι} (ht : x ∈ D.tile t) (ht' : x ∈ D.tile t') : t' ∈ D.tileStar p x t := by
  have : Nonempty ι := ⟨t.2⟩
  obtain ⟨stars, hstars, heq⟩ := exists_globalStar hD hp hgen
  have h := (hstars x trivial).1.eq_star (show t ∈ stars x from heq x ▸ ht)
  rw [heq] at h
  show t' ∈ (D.starSystem hD hp).star (id x) t
  rw [← h]
  exact ht'

/-- Each point has only finitely many placed tetrahedra, and near it there are no others. -/
theorem finite_and_eventually_mem (hD : D.IsMatched) (hp : D.IsGauge p)
    (hgen : Subgroup.closure (range fun q : ι × Fin 4 => p q.1 q.2) = ⊤) (x : UpperHalfSpace3) :
    (tilesAt (D.tile (G := G)) x).Finite ∧
      ∀ᶠ y in 𝓝 x, ∀ t : G × ι, y ∈ D.tile t → x ∈ D.tile t := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨toFinite _, Eventually.of_forall fun y t => h.elim t.2⟩
  obtain ⟨stars, hstars, heq⟩ := exists_globalStar hD hp hgen
  refine ⟨?_, ?_⟩
  · obtain ⟨t, ht, hstar⟩ := (hstars x trivial).1
    rw [← heq, hstar]
    exact finite_tileStar hD hp ht
  · have h := (hstars x trivial).2
    rw [nhdsWithin_univ] at h
    filter_upwards [h] with y hy t ht
    have : t ∈ stars y := heq y ▸ ht
    rw [hy] at this
    exact (heq x ▸ this.1 : t ∈ tilesAt D.tile x)

end Canon.IdealGluing

end
