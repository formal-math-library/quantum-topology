import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.CappedComponents

/-!
# The parts of the edge of a filling as collapsed parts of the piece

In given charts about the handles, each of `R₊` and `R₋` of the piece goes onto that of the
filling by the diffeomorphism outside the boxes and, in each of them, by taking the collar at the
filled suture radially onto the cap, the suture to the centre.

## Main definitions

* `Canon.Sutured.IsPartCollapse`

## Main results

* `Canon.Sutured.IsFilling.exists_collapse`
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- `f` is `ι` on the part of the edge of `P` with sign `σ` near the points outside of `box`, takes
the collars `j` at the filled sutures radially onto the discs `k`, and is onto the part of the
edge of `Q` with that sign, injective but on the sutures it collapses. -/
structure IsPartCollapse (ι : N → M) (P : Piece N) (Q : Piece M) (box : Set M) (σ : ℝ)
    (f : N → M) (j : P.filledCircles → Circle × Ico (0 : ℝ) 1 → N)
    (k : P.filledCircles → ball (0 : ℂ) 1 → M) : Prop where
  continuousOn : ContinuousOn f {y ∈ P.edge | 0 ≤ σ * P.sign y}
  image_eq : f '' {y ∈ P.edge | 0 ≤ σ * P.sign y} = {z ∈ Q.edge | 0 ≤ σ * Q.sign z}
  eventually_eq : ∀ y, y ∈ P.edge → 0 ≤ σ * P.sign y → ι y ∉ box →
    ∀ᶠ z in 𝓝[{y ∈ P.edge | 0 ≤ σ * P.sign y}] y, f z = ι z
  apply_suture : ∀ y ∈ P.sutures \ P.filled, f y ∈ Q.sutures
  isEmbedding_collar : ∀ C, IsEmbedding (j C)
  isOpen_collar : ∀ C, IsOpen (Subtype.val ⁻¹' range (j C) :
    Set {y : N // y ∈ P.edge ∧ 0 ≤ σ * P.sign y})
  collar_subset : ∀ C, range (j C) ⊆ {y ∈ P.edge | 0 ≤ σ * P.sign y}
  collar_box : ∀ C, ι '' range (j C) ⊆ box
  collar_zero : ∀ (C : P.filledCircles), ∀ y ∈ (C : Set N), ∃ u, j C (u, ⟨0, by simp⟩) = y
  isEmbedding_disc : ∀ C, IsEmbedding (k C)
  isOpen_disc : ∀ C, IsOpen (Subtype.val ⁻¹' range (k C) :
    Set {z : M // z ∈ Q.edge ∧ 0 ≤ σ * Q.sign z})
  disjoint_disc : Pairwise fun C D => Disjoint (range (k C)) (range (k D))
  collar_apply : ∀ C p, ∃ w : ball (0 : ℂ) 1,
    (w : ℂ) = (p.2 : ℝ) • (p.1 : ℂ) ∧ f (j C p) = k C w
  preimage_disc : ∀ C y, y ∈ P.edge → 0 ≤ σ * P.sign y → f y ∈ range (k C) → y ∈ range (j C)
  fibre : ∀ a b, a ∈ P.edge → 0 ≤ σ * P.sign a → b ∈ P.edge → 0 ≤ σ * P.sign b → f a = f b →
    a = b ∨ ∃ C : P.filledCircles, a ∈ (C : Set N) ∧ b ∈ (C : Set N)

variable {ι : N → M} {γ : ℝ → M} {P : Piece N} {Q : Piece M} {σ : ℝ}

/-- The cap on one side of a handle, over the closed disc. -/
theorem IsHandleChart.exists_cap {x : N} {e : ℂ × ℝ → M} {τ : ℝ → ℝ}
    (h : IsHandleChart ι γ P Q x e τ) (hσ : σ = 1 ∨ σ = -1) :
    ∃ (cap : ℂ → ℝ) (b : ℝ), b ∈ Ioo (1 : ℝ) 2 ∧ ContinuousOn cap (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1,
        σ * cap z ∈ Ioo (1 : ℝ) 2 ∧ handleHeight τ (z, cap z) = 0) ∧
      (∀ z : ℂ, ‖z‖ = 1 → cap z = σ * b) ∧
      (∀ z : ℂ, ‖z‖ = 1 → ∀ t ∈ Ioo (-2 : ℝ) 2, 0 ≤ σ * t →
        (0 < handleHeight τ (z, t) ↔ σ * t < b)) ∧
      ∀ z : ℂ, ‖z‖ < 1 → ∀ t ∈ Ioo (-2 : ℝ) 2, 0 ≤ σ * t → handleHeight τ (z, t) = 0 →
        t = cap z := by
  obtain ⟨bot, top, hbc, htc, hlev⟩ := h.exists_levels
  have hmem : ∀ {z : ℂ}, ‖z‖ ≤ 1 → z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2
  have h1 : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := hmem (by simp)
  have hK : ∀ {z w : ℂ} (t : ℝ), ‖z‖ = ‖w‖ → handleHeight τ (z, t) = handleHeight τ (w, t) :=
    fun t h => by simp [handleHeight, h]
  -- on the circle the levels are constant
  have hconst : ∀ z : ℂ, ‖z‖ = 1 → top z = top 1 ∧ bot z = bot 1 := fun z hz => by
    obtain ⟨hb, ht, hKb, hKt, hmid, -⟩ := hlev z (hmem hz.le)
    obtain ⟨hb', ht', hKb', hKt', hmid', -⟩ := hlev 1 h1
    have hn : ‖z‖ = ‖(1 : ℂ)‖ := by simp [hz]
    refine ⟨?_, ?_⟩
    · rcases lt_trichotomy (top z) (top 1) with hl | hl | hl
      · have := hmid' (top z) ⟨by linarith [hb'.2, ht.1], hl⟩
        rw [← hK _ hn] at this
        linarith
      · exact hl
      · have := hmid (top 1) ⟨by linarith [hb.2, ht'.1], hl⟩
        rw [hK _ hn] at this
        linarith
    · rcases lt_trichotomy (bot z) (bot 1) with hl | hl | hl
      · have := hmid (bot 1) ⟨hl, by linarith [hb'.2, ht.1]⟩
        rw [hK _ hn] at this
        linarith
      · exact hl
      · have := hmid' (bot z) ⟨hl, by linarith [hb.2, ht'.1]⟩
        rw [← hK _ hn] at this
        linarith
  rcases hσ with rfl | rfl
  · refine ⟨top, top 1, (hlev 1 h1).2.1, htc, fun z hz => ?_, fun z hz => ?_,
      fun z hz t ht h0 => ?_, fun z hz t ht h0 hKt => ?_⟩
    · exact ⟨by simpa using (hlev z hz).2.1, (hlev z hz).2.2.2.1⟩
    · rw [one_mul]
      exact (hconst z hz).1
    · rw [one_mul] at h0 ⊢
      obtain ⟨hb, -, -, hKt, hmid, hout⟩ := hlev z (hmem hz.le)
      rw [← (hconst z hz).1]
      refine ⟨fun hpos => not_le.1 fun hge => ?_, fun hlt => hmid t ⟨by linarith [hb.2], hlt⟩⟩
      rcases hge.eq_or_lt with rfl | hgt
      exacts [hpos.ne' hKt, hpos.ne' ((hout t ht (.inr hgt)).2 hz)]
    · rw [one_mul] at h0
      obtain ⟨hb, -, -, -, hmid, hout⟩ := hlev z (hmem hz.le)
      rcases lt_trichotomy t (top z) with hl | hl | hl
      exacts [absurd hKt (hmid t ⟨by linarith [hb.2], hl⟩).ne', hl,
        absurd hKt ((hout t ht (.inr hl)).1 hz).ne]
  · have hflip : ∀ {t : ℝ}, t ∈ Ioo (-2 : ℝ) (-1) → -1 * t ∈ Ioo (1 : ℝ) 2 := fun ht =>
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine ⟨bot, -1 * bot 1, hflip (hlev 1 h1).1, hbc, fun z hz => ?_, fun z hz => ?_,
      fun z hz t ht h0 => ?_, fun z hz t ht h0 hKt => ?_⟩
    · exact ⟨hflip (hlev z hz).1, (hlev z hz).2.2.1⟩
    · rw [(hconst z hz).2]
      ring
    · obtain ⟨-, htop, hKb, -, hmid, hout⟩ := hlev z (hmem hz.le)
      rw [← (hconst z hz).2]
      refine ⟨fun hpos => not_le.1 fun hge => ?_, fun hlt =>
        hmid t ⟨by linarith, by linarith [htop.1]⟩⟩
      rcases (show t ≤ bot z by linarith).eq_or_lt with rfl | hgt
      exacts [hpos.ne' hKb, hpos.ne' ((hout t ht (.inl hgt)).2 hz)]
    · obtain ⟨-, htop, -, -, hmid, hout⟩ := hlev z (hmem hz.le)
      rcases lt_trichotomy t (bot z) with hl | hl | hl
      exacts [absurd hKt ((hout t ht (.inl hl)).1 hz).ne, hl,
        absurd hKt (hmid t ⟨hl, by linarith [htop.1]⟩).ne']

variable [T2Space N] [IsManifold (𝓡 3) ∞ N] [T2Space M]

/-- Each part of the edge of the piece collapses onto that of the filling. -/
theorem IsFilling.exists_collapse (hQ : IsFilling ι γ P Q) {e : N → ℂ × ℝ → M} {τ : N → ℝ → ℝ}
    (hch : ∀ x ∈ P.filled, IsHandleChart ι γ P Q x (e x) (τ x))
    (hconst : ∀ x ∈ P.filled, ∀ y ∈ connectedComponentIn P.filled x, e y = e x ∧ τ y = τ x)
    (hdisj : ∀ x ∈ P.filled, ∀ y ∈ P.filled, y ∉ connectedComponentIn P.filled x →
      Disjoint (e x '' handleBox) (e y '' handleBox))
    (hcover : ∀ y ∈ Q.side \ ι '' P.side, ∃ x ∈ P.filled, y ∈ e x '' handleBox)
    (hσ : σ = 1 ∨ σ = -1) :
    ∃ f j k, IsPartCollapse ι P Q (⋃ x ∈ P.filled, e x '' handleBox) σ f j k := by
  classical
  obtain ⟨U, hU, hPU, hιo, -, -⟩ := hQ.exists_nhds
  have hιc : ContinuousOn ι U := continuousOn_iff_continuous_domRestrict.2 hιo.continuous
  have hιi : InjOn ι U := injOn_iff_injective.2 hιo.injective
  have hedge : P.edge ⊆ U := fun y hy => hPU (show 0 ≤ P.height y from (hy : P.height y = 0).ge)
  set A : Set N := {y ∈ P.edge | 0 ≤ σ * P.sign y}
  set A' : Set M := {z ∈ Q.edge | 0 ≤ σ * Q.sign z}
  have hAU : A ⊆ U := fun y hy => hedge hy.1
  have hA : IsCompact A := P.isCompact_edge.inter_right
    (isClosed_le continuous_const (continuous_const.mul P.continuous_sign))
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have := P.finite_filledCircles.to_subtype
  choose r hr hrC using fun C : P.filledCircles => C.2
  choose cap b hb hcap hcap0 hcap1 hpos hcapu using fun C => (hch _ (hr C)).exists_cap hσ
  -- equal charts on a circle, disjoint boxes on different ones
  have hrep : ∀ {x} (hx : x ∈ P.filled), e (r ⟨_, mem_image_of_mem _ hx⟩) = e x ∧
      τ (r ⟨_, mem_image_of_mem _ hx⟩) = τ x := fun {x} hx => by
    have h := hconst _ (hr ⟨_, mem_image_of_mem _ hx⟩) x
      (by rw [hrC]; exact mem_connectedComponentIn hx)
    exact ⟨h.1.symm, h.2.symm⟩
  have hbd : ∀ C D, ∀ p ∈ handleBox, ∀ q ∈ handleBox, e (r C) p = e (r D) q → C = D := by
    intro C D p hp q hq he
    by_contra hCD
    exact disjoint_left.1 (hdisj _ (hr C) _ (hr D) fun hm => hCD (Subtype.ext (by
      rw [← hrC C, ← hrC D]; exact connectedComponentIn_eq hm)))
      ⟨p, hp, rfl⟩ ⟨q, hq, he.symm⟩
  have hbox : ∀ {z : ℂ} {t : ℝ}, ‖z‖ ≤ 1 → |t| < 2 → (z, t) ∈ handleBox := fun hz ht =>
    ⟨mem_ball_zero_iff.2 (hz.trans_lt one_lt_two), abs_lt.1 ht⟩
  -- the collars in the charts
  have hp : ∀ C (q : Circle × Icc (0 : ℝ) 1), ((q.1 : ℂ), σ * (b C * q.2)) ∈ handleBox :=
    fun C q => by
      refine hbox (Circle.norm_coe _).le ?_
      rw [abs_mul, show |σ| = 1 by rcases hσ with rfl | rfl <;> simp, one_mul,
        abs_of_nonneg (mul_nonneg (by linarith [(hb C).1]) q.2.2.1)]
      nlinarith [(hb C).1, (hb C).2, q.2.2.2]
  choose H hHE hHι hHs using fun C q =>
    (hch _ (hr C)).exists_edge_point hU hPU hιo (hp C q) (Circle.norm_coe _)
  have hHA : ∀ C q, H C q ∈ A := fun C q => by
    refine ⟨hHE C q, ?_⟩
    obtain ⟨h1, h2⟩ := hHs C q
    rcases eq_or_lt_of_le q.2.2.1 with h0 | h0
    · rw [h2.2 (by rw [← h0]; ring), mul_zero]
    have hbq : 0 < b C * q.2 := mul_pos (by linarith [(hb C).1]) h0
    rcases hσ with rfl | rfl
    · linarith [h1.2 (by linarith)]
    · have : ¬ 0 < P.sign (H C q) := fun h => by linarith [h1.1 h]
      linarith [not_lt.1 this]
  have hHc : ∀ C, Continuous (H C) := fun C => by
    have : Continuous fun q => (⟨H C q, hAU (hHA C q)⟩ : U) := by
      rw [hιo.isEmbedding.continuous_iff]
      exact ((hch _ (hr C)).continuousOn.comp_continuous (by fun_prop) (hp C)).congr
        fun q => (hHι C q).symm
    exact continuous_subtype_val.comp this
  have hHi : ∀ C D q q', H C q = H D q' → C = D ∧ q = q' := fun C D q q' he => by
    have he' : e (r C) _ = e (r D) _ := (hHι C q).symm.trans ((congrArg ι he).trans (hHι D q'))
    obtain rfl := hbd C D _ (hp C q) _ (hp D q') he'
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ((hch _ (hr C)).injOn (hp C q) (hp C q') he')
    refine ⟨rfl, Prod.ext (Circle.coe_injective h1) (Subtype.ext ?_)⟩
    have h3 := mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hσσ) h2
    exact mul_left_cancel₀ (by linarith [(hb C).1] : b C ≠ 0) h3
  -- the map
  let G : P.filledCircles × Circle × Icc (0 : ℝ) 1 → M := fun v =>
    e (r v.1) ((v.2.2 : ℝ) • (v.2.1 : ℂ), cap v.1 ((v.2.2 : ℝ) • (v.2.1 : ℂ)))
  set f : N → M := Function.extend (fun v => H v.1 v.2) G ι
  have hfH : ∀ C q, f (H C q) = G (C, q) := fun C q => Injective.extend_apply
    (fun v w h => Prod.ext (hHi _ _ _ _ h).1 (hHi _ _ _ _ h).2) G ι (C, q)
  have hw : ∀ q : Circle × Icc (0 : ℝ) 1, ‖(q.2 : ℝ) • (q.1 : ℂ)‖ = q.2 := fun q => by
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_of_nonneg q.2.2.1]
  have hcapbox : ∀ C, ∀ z ∈ closedBall (0 : ℂ) 1, (z, cap C z) ∈ handleBox := fun C z hz => by
    obtain ⟨⟨h1, h2⟩, -⟩ := hcap0 C z hz
    refine hbox (mem_closedBall_zero_iff.1 hz) ?_
    rw [abs_lt]
    rcases hσ with rfl | rfl <;> constructor <;> linarith
  -- the open collars and the rest
  let O : P.filledCircles → Set M := fun C => e (r C) '' (handleBox ∩ {p | σ * p.2 < b C})
  have hO : ∀ C, IsOpen (O C) := fun C => (hch _ (hr C)).isOpen_image
    ((isOpen_ball.prod isOpen_Ioo).inter
      (isOpen_lt (continuous_const.mul continuous_snd) continuous_const)) inter_subset_left
  have hside : ∀ C, ∀ y ∈ A, ∀ p ∈ handleBox, e (r C) p = ι y → ‖p.1‖ = 1 ∧ 0 ≤ σ * p.2 := by
    intro C y hy p hp' he
    refine ⟨(hch _ (hr C)).norm_eq_one_of_mem_edge hU hPU hιo hp' hy.1 he, ?_⟩
    obtain ⟨h1, h2⟩ := (hch _ (hr C)).sign_edge p hp' y hy.1 he.symm
    have h3 := hy.2
    rcases lt_trichotomy p.2 0 with hl | hl | hl
    · have : P.sign y < 0 := (not_lt.1 fun h => hl.not_gt (h1.1 h)).lt_of_ne
        fun h => hl.ne (h2.1 h)
      rcases hσ with rfl | rfl <;> linarith
    · rw [hl, mul_zero]
    · have := h1.2 hl
      rcases hσ with rfl | rfl <;> linarith
  have hO' : ∀ C, ∀ y ∈ A, (ι y ∈ O C ↔ ∃ q, (q.2 : ℝ) < 1 ∧ H C q = y) := by
    intro C y hy
    refine ⟨fun ⟨p, ⟨hp', hlt⟩, he⟩ => ?_, ?_⟩
    · obtain ⟨hn, h0⟩ := hside C y hy p hp' he
      have hb0 : 0 < b C := by linarith [(hb C).1]
      let u : Circle := ⟨p.1, mem_sphere_zero_iff_norm.2 hn⟩
      refine ⟨(u, ⟨σ * p.2 / b C, div_nonneg h0 hb0.le, (div_le_one hb0).2 (le_of_lt hlt)⟩),
        (div_lt_one hb0).2 hlt, hιi (hAU (hHA C _)) (hAU hy) ?_⟩
      rw [hHι, ← he]
      congr 1
      refine Prod.ext rfl ?_
      show σ * (b C * (σ * p.2 / b C)) = p.2
      rw [mul_div_cancel₀ _ hb0.ne', ← mul_assoc, hσσ, one_mul]
    · rintro ⟨q, hlt, rfl⟩
      refine ⟨_, ⟨hp C q, ?_⟩, (hHι C q).symm⟩
      show σ * (σ * (b C * q.2)) < b C
      rw [← mul_assoc, hσσ, one_mul]
      nlinarith [(hb C).1]
  set R : Set N := {y | y ∈ A ∧ ∀ C, ι y ∉ O C}
  have hfR : ∀ y ∈ R, f y = ι y := fun y hy => by
    by_cases hex : ∃ v : P.filledCircles × Circle × Icc (0 : ℝ) 1, H v.1 v.2 = y
    · obtain ⟨⟨C, q⟩, rfl⟩ := hex
      have hq1 : (q.2 : ℝ) = 1 :=
        q.2.2.2.antisymm (not_lt.1 fun h => hy.2 C ((hO' C _ hy.1).2 ⟨q, h, rfl⟩))
      rw [hfH, hHι]
      simp only [G, hq1, one_smul, mul_one, hcap1 C _ (Circle.norm_coe q.1)]
    · exact extend_apply' _ _ _ hex
  have hRQ : ∀ y ∈ R, ι y ∈ Q.edge ∧ 0 ≤ σ * Q.sign (ι y) := fun y hy => by
    have hE : ι y ∈ Q.edge := by
      refine (hQ.mem_edge_or_mem_band hch hconst hcover hy.1.1).resolve_right ?_
      rintro ⟨x, hx, p, hp', hn, he, hpos'⟩
      rw [← (hrep hx).1] at he
      rw [← (hrep hx).2] at hpos'
      set C : P.filledCircles := ⟨_, mem_image_of_mem _ hx⟩
      refine hy.2 C ⟨p, ⟨hp', (hpos C p.1 hn p.2 hp'.2 (hside C y hy.1 p hp' he).2).1 ?_⟩, he⟩
      rw [handleHeight, hn]
      linarith
    refine ⟨hE, ?_⟩
    obtain ⟨h1, h2⟩ := hQ.sign y hy.1.1 hE
    have h3 := hy.1.2
    rcases lt_trichotomy (Q.sign (ι y)) 0 with hl | hl | hl
    · have : P.sign y < 0 := (not_lt.1 fun h => hl.not_gt (h1.1 h)).lt_of_ne
        fun h => hl.ne (h2.1 h)
      rcases hσ with rfl | rfl <;> linarith
    · rw [hl, mul_zero]
    · have := h1.2 hl
      rcases hσ with rfl | rfl <;> linarith
  have hcases : ∀ y ∈ A, y ∈ R ∨ ∃ C q, (q.2 : ℝ) < 1 ∧ H C q = y := fun y hy => by
    by_cases h : ∀ C, ι y ∉ O C
    · exact .inl ⟨hy, h⟩
    · push Not at h
      obtain ⟨C, hC⟩ := h
      exact .inr ⟨C, (hO' C y hy).1 hC⟩
  -- the discs
  have hk : ∀ C (w : ball (0 : ℂ) 1), ((w : ℂ), cap C w) ∈ handleBox := fun C w =>
    hcapbox C w (ball_subset_closedBall w.2)
  let k : P.filledCircles → ball (0 : ℂ) 1 → M := fun C w => e (r C) ((w : ℂ), cap C w)
  have hkA : ∀ C w, k C w ∈ A' ∧ k C w ∉ ι '' P.side := fun C w => by
    obtain ⟨⟨hc1, -⟩, hc0⟩ := hcap0 C w (ball_subset_closedBall w.2)
    have hn : ‖(w : ℂ)‖ < 1 := mem_ball_zero_iff.1 w.2
    refine ⟨⟨((hch _ (hr C)).mem_edge_iff (hk C w)).2 hc0, ?_⟩,
      fun h => hn.not_ge (((hch _ (hr C)).mem_side _ (hk C w)).1 h)⟩
    obtain ⟨h1, h2⟩ := (hch _ (hr C)).sign_cap _ (hk C w) hn hc0
    rcases hσ with rfl | rfl
    · rw [one_mul] at hc1 ⊢
      exact (h1.2 (by show 0 < cap C w; linarith)).le
    · have : ¬ 0 < Q.sign (k C w) := fun h => by linarith [show 0 < cap C w from h1.1 h]
      linarith [not_lt.1 this]
  have hfk : ∀ C q (hq : (q.2 : ℝ) < 1), ∃ w : ball (0 : ℂ) 1,
      (w : ℂ) = (q.2 : ℝ) • (q.1 : ℂ) ∧ f (H C q) = k C w := fun C q hq =>
    ⟨⟨_, mem_ball_zero_iff.2 ((hw q).trans_lt hq)⟩, rfl, hfH C q⟩
  let ext : Ico (0 : ℝ) 1 → Icc (0 : ℝ) 1 := inclusion Ico_subset_Icc_self
  let j : P.filledCircles → Circle × Ico (0 : ℝ) 1 → N := fun C p => H C (Prod.map id ext p)
  have hjmem : ∀ C q, (q.2 : ℝ) < 1 → H C q ∈ range (j C) := fun C q hq =>
    ⟨(q.1, ⟨q.2, q.2.2.1, hq⟩), rfl⟩
  have hdisc : ∀ C, ∀ y ∈ A, f y ∈ range (k C) → y ∈ range (j C) := by
    rintro C y hy ⟨w, hwy⟩
    rcases hcases y hy with hR | ⟨D, q, hq, rfl⟩
    · rw [hfR y hR] at hwy
      exact absurd ⟨y, show 0 ≤ P.height y from (hy.1 : P.height y = 0).ge, hwy.symm⟩
        (hkA C w).2
    · obtain ⟨w', -, hw'⟩ := hfk D q hq
      obtain rfl := hbd C D _ (hk C w) _ (hk D w') (hwy.trans hw')
      exact hjmem C q hq
  have hfib : ∀ a ∈ A, ∀ a' ∈ A, f a = f a' →
      a = a' ∨ ∃ C : P.filledCircles, a ∈ (C : Set N) ∧ a' ∈ (C : Set N) := by
    intro a ha a' ha' he
    have hzero : ∀ (C : P.filledCircles) (q : Circle × Icc (0 : ℝ) 1), (q.2 : ℝ) = 0 →
        H C q ∈ (C : Set N) := fun C q h0 => by
      obtain ⟨y, hy, hye⟩ := (hch _ (hr C)).circle.le
        ⟨((q.1 : ℂ), σ * (b C * q.2)), ⟨mem_sphere_zero_iff_norm.2 (Circle.norm_coe _),
          by simp [h0]⟩, rfl⟩
      rw [hrC C] at hy
      obtain rfl : y = H C q := hιi
        (hedge (P.filled_subset (Piece.filledCircle_subset C hy)).1) (hAU (hHA C q))
        (hye.trans (hHι C q).symm)
      exact hy
    rcases hcases a ha with hR | ⟨C, q, hq, rfl⟩ <;>
      rcases hcases a' ha' with hR' | ⟨D, q', hq', rfl⟩
    · rw [hfR a hR, hfR a' hR'] at he
      exact .inl (hιi (hAU ha) (hAU ha') he)
    · obtain ⟨w, -, hwe⟩ := hfk D q' hq'
      rw [hfR a hR, hwe] at he
      exact absurd ⟨a, (ha.1 : P.height a = 0).ge, he⟩ (hkA D w).2
    · obtain ⟨w, -, hwe⟩ := hfk C q hq
      rw [hfR a' hR', hwe] at he
      exact absurd ⟨a', (ha'.1 : P.height a' = 0).ge, he.symm⟩ (hkA C w).2
    · obtain ⟨w, hwv, hwe⟩ := hfk C q hq
      obtain ⟨w', hwv', hwe'⟩ := hfk D q' hq'
      rw [hwe, hwe'] at he
      obtain rfl := hbd C D _ (hk C w) _ (hk D w') he
      have hv : (w : ℂ) = w' := (Prod.ext_iff.1 ((hch _ (hr C)).injOn (hk C w) (hk C w') he)).1
      rw [hwv, hwv'] at hv
      have hs : (q.2 : ℝ) = q'.2 := by rw [← hw q, ← hw q', hv]
      rcases eq_or_ne (q.2 : ℝ) 0 with h0 | h0
      · exact .inr ⟨C, hzero C q h0, hzero C q' (hs ▸ h0)⟩
      · rw [← hs] at hv
        exact .inl (congrArg (H C)
          (Prod.ext (Subtype.ext (smul_right_injective ℂ h0 hv)) (Subtype.ext hs)))
  have hjA : ∀ C, range (j C) ⊆ A := fun C => range_subset_iff.2 fun p => hHA C _
  have hHemb : ∀ C, IsClosedEmbedding (H C) := fun C =>
    (hHc C).isClosedEmbedding fun q q' h => (hHi C C q q' h).2
  refine ⟨f, j, k, ?_, ?_, ?_, ?_, fun C => ?_, fun C => ?_, hjA, ?_, ?_, fun C => ?_, fun C => ?_,
    ?_, fun C p => ?_, fun C y hy hys => hdisc C y ⟨hy, hys⟩,
    fun a a' ha has ha' has' => hfib a ⟨ha, has⟩ a' ⟨ha', has'⟩⟩
  · -- continuous on each closed piece
    have hRc : IsClosed R := by
      have : R = A ∩ ι ⁻¹' (⋃ C, O C)ᶜ := Set.ext fun y => by simp [R]
      rw [this]
      exact (hιc.mono hAU).preimage_isClosed_of_isClosed hA.isClosed
        (isOpen_iUnion hO).isClosed_compl
    refine ((((hιc.mono fun y hy => hAU hy.1).congr hfR)).union_of_isClosed
      ((locallyFinite_of_finite _).continuousOn_iUnion (fun C => (hHemb C).isClosed_range)
        fun C => ?_) hRc (isClosed_iUnion_of_finite fun C => (hHemb C).isClosed_range)).mono ?_
    · have hG : Continuous fun q => G (C, q) :=
        (hch _ (hr C)).continuousOn.comp_continuous ((by fun_prop : Continuous fun q :
          Circle × Icc (0 : ℝ) 1 => (q.2 : ℝ) • (q.1 : ℂ)).prodMk
          ((hcap C).comp_continuous (by fun_prop) fun q =>
            mem_closedBall_zero_iff.2 ((hw q).trans_le q.2.2.2)))
          fun q => hcapbox C _ (mem_closedBall_zero_iff.2 ((hw q).trans_le q.2.2.2))
      rw [continuousOn_iff_continuous_domRestrict]
      refine (hG.comp (hHemb C).isEmbedding.toHomeomorph.symm.continuous).congr fun y => ?_
      obtain ⟨y, q, rfl⟩ := y
      simp only [comp_apply, domRestrict_apply, hfH]
      congr 1
      exact Prod.ext rfl ((hHemb C).isEmbedding.toHomeomorph_symm_apply q)
    · intro y hy
      rcases hcases y hy with h | ⟨C, q, -, rfl⟩
      exacts [.inl h, .inr (mem_iUnion.2 ⟨C, q, rfl⟩)]
  · refine Subset.antisymm ?_ fun z hz => ?_
    · rintro _ ⟨y, hy, rfl⟩
      rcases hcases y hy with hR | ⟨C, q, hq, rfl⟩
      · rw [hfR y hR]; exact hRQ y hR
      · obtain ⟨w, -, hwe⟩ := hfk C q hq
        rw [hwe]; exact (hkA C w).1
    by_cases hzP : z ∈ ι '' P.side
    · obtain ⟨y, hy, rfl⟩ := hzP
      have hyE : y ∈ P.edge := le_antisymm
        (not_lt.1 fun h => (hQ.height_pos_image h).ne' hz.1) hy
      have hyA : y ∈ A := by
        refine ⟨hyE, ?_⟩
        obtain ⟨h1, h2⟩ := hQ.sign y hyE hz.1
        have h3 := hz.2
        rcases lt_trichotomy (P.sign y) 0 with hl | hl | hl
        · have : Q.sign (ι y) < 0 := (not_lt.1 fun h => hl.not_gt (h1.2 h)).lt_of_ne
            fun h => hl.ne (h2.2 h)
          rcases hσ with rfl | rfl <;> linarith
        · rw [hl, mul_zero]
        · have := h1.1 hl
          rcases hσ with rfl | rfl <;> linarith
      rcases hcases y hyA with hR | ⟨C, q, hq, rfl⟩
      · exact ⟨y, hyA, hfR y hR⟩
      · exfalso
        have hlt : σ * (σ * (b C * q.2)) < b C := by
          rw [← mul_assoc, hσσ, one_mul]; nlinarith [(hb C).1]
        have h0 : 0 ≤ σ * (σ * (b C * q.2)) := by
          rw [← mul_assoc, hσσ, one_mul]
          exact mul_nonneg (by linarith [(hb C).1]) q.2.2.1
        have := (hpos C _ (Circle.norm_coe q.1) _ (hp C q).2 h0).2 hlt
        rw [← (hch _ (hr C)).height_pos_iff (hp C q), ← hHι] at this
        exact this.ne' hz.1
    · obtain ⟨x, hx, p, hp', rfl⟩ :=
        hcover z ⟨show 0 ≤ Q.height z from (hz.1 : Q.height z = 0).ge, hzP⟩
      rw [← (hrep hx).1] at hz hzP ⊢
      set C : P.filledCircles := ⟨_, mem_image_of_mem _ hx⟩
      have hn : ‖p.1‖ < 1 := not_le.1 fun h => hzP (((hch _ (hr C)).mem_side p hp').2 h)
      have hK := ((hch _ (hr C)).mem_edge_iff hp').1 hz.1
      obtain ⟨h1, h2⟩ := (hch _ (hr C)).sign_cap p hp' hn hK
      have hσt : 0 ≤ σ * p.2 := by
        have h3 := hz.2
        rcases hσ with rfl | rfl
        · have h4 : 0 < Q.sign (e (r C) p) := lt_of_le_of_ne (by linarith) h2.symm
          linarith [h1.1 h4]
        · have h4 : ¬ 0 < p.2 := fun h => by linarith [h1.2 h]
          linarith [not_lt.1 h4]
      let u : Circle := Circle.exp (Complex.arg p.1)
      let q : Circle × Icc (0 : ℝ) 1 := (u, ⟨‖p.1‖, norm_nonneg _, hn.le⟩)
      refine ⟨H C q, hHA C q, ?_⟩
      have hu : (q.2 : ℝ) • (q.1 : ℂ) = p.1 := by
        simp [q, u, Complex.real_smul, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
      rw [hfH]
      simp only [G, hu, ← hcapu C p.1 hn p.2 hp'.2 hσt hK]
  · -- the identity away from the boxes
    intro y hy hys hout
    have hK : IsClosed (⋃ C, range (H C)) :=
      isClosed_iUnion_of_finite fun C => (hHemb C).isClosed_range
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hK.isOpen_compl.mem_nhds (fun h => by
      obtain ⟨C, q, rfl⟩ := mem_iUnion.1 h
      exact hout (mem_biUnion (hr C) (hHι C q ▸ mem_image_of_mem _ (hp C q)))))] with z hz
    exact extend_apply' _ _ _ fun ⟨v, hv⟩ => hz (mem_iUnion.2 ⟨v.1, v.2, hv⟩)
  · intro y hy
    have hyA : y ∈ A := ⟨hy.1.1, by rw [hy.1.2, mul_zero]⟩
    rcases hcases y hyA with hR | ⟨C, q, -, rfl⟩
    · rw [hfR y hR]
      exact ⟨(hRQ y hR).1, (hQ.sign y hy.1.1 (hRQ y hR).1).2.1 hy.1.2⟩
    · refine absurd ?_ hy.2
      have h0 : σ * (b C * q.2) = 0 := (hHs C q).2.1 hy.1.2
      obtain ⟨z, hz, hze⟩ := (hch _ (hr C)).circle.le
        ⟨((q.1 : ℂ), σ * (b C * q.2)), ⟨mem_sphere_zero_iff_norm.2 (Circle.norm_coe _), h0⟩, rfl⟩
      have hzF := connectedComponentIn_subset _ _ hz
      obtain rfl : z = H C q :=
        hιi (hedge (P.filled_subset hzF).1) (hAU hyA) (hze.trans (hHι C q).symm)
      exact hzF
  · exact (hHemb C).isEmbedding.comp (IsEmbedding.id.prodMap (IsEmbedding.inclusion _))
  · show IsOpen (Subtype.val ⁻¹' range (j C) : Set A)
    convert (hιc.mono hAU).domRestrict.isOpen_preimage _ (hO C) using 1
    ext ⟨y, hy⟩
    refine ⟨?_, fun hyO => ?_⟩
    · rintro ⟨p, hpy⟩
      exact (hO' C y hy).2 ⟨Prod.map id ext p, p.2.2.2, hpy⟩
    · obtain ⟨q, hq, rfl⟩ := (hO' C y hy).1 hyO
      exact hjmem C q hq
  · rintro C _ ⟨_, ⟨p, rfl⟩, rfl⟩
    exact mem_biUnion (hr C) (hHι C (Prod.map id ext p) ▸ mem_image_of_mem _ (hp C _))
  · intro C y hy
    rw [← hrC C] at hy
    obtain ⟨⟨z, t⟩, ⟨hz, (rfl : t = 0)⟩, hzy⟩ := (hch _ (hr C)).circle.ge (mem_image_of_mem ι hy)
    refine ⟨⟨z, hz⟩, hιi (hAU (hHA C _)) ?_ ?_⟩
    · exact hedge (P.filled_subset (connectedComponentIn_subset _ _ hy)).1
    · rw [← hzy, hHι]
      simp only [ext, Prod.map, inclusion, mul_zero]
      rfl
  · have h2 : IsEmbedding fun w : ball (0 : ℂ) 1 => ((w : ℂ), cap C w) :=
      IsEmbedding.of_comp (continuous_subtype_val.prodMk ((hcap C).comp_continuous
        continuous_subtype_val fun w => ball_subset_closedBall w.2)) continuous_fst
        IsEmbedding.subtypeVal
    exact (hch _ (hr C)).isOpenEmbedding.isEmbedding.comp (h2.codRestrict handleBox (hk C))
  · have hO2 : IsOpen (e (r C) '' (handleBox ∩ {p | ‖p.1‖ < 1})) := (hch _ (hr C)).isOpen_image
      ((isOpen_ball.prod isOpen_Ioo).inter (isOpen_lt continuous_fst.norm continuous_const))
      inter_subset_left
    show IsOpen (Subtype.val ⁻¹' range (k C) : Set A')
    convert hO2.preimage (continuous_subtype_val (p := (· ∈ A'))) using 1
    ext ⟨z, hz⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨w, rfl⟩
      exact ⟨_, ⟨hk C w, mem_ball_zero_iff.1 w.2⟩, rfl⟩
    · rintro ⟨p, ⟨hp', hn⟩, rfl⟩
      have hK := ((hch _ (hr C)).mem_edge_iff hp').1 hz.1
      obtain ⟨h1, h2⟩ := (hch _ (hr C)).sign_cap p hp' hn hK
      refine ⟨⟨p.1, mem_ball_zero_iff.2 hn⟩, ?_⟩
      have hσt : 0 ≤ σ * p.2 := by
        have h3 := hz.2
        rcases hσ with rfl | rfl
        · linarith [h1.1 (lt_of_le_of_ne (by linarith) h2.symm)]
        · have h4 : ¬ 0 < p.2 := fun h => by linarith [h1.2 h]
          linarith [not_lt.1 h4]
      simp only [k, ← hcapu C p.1 hn p.2 hp'.2 hσt hK]
  · intro C D hCD
    refine disjoint_left.2 ?_
    rintro _ ⟨w, rfl⟩ ⟨w', hw'⟩
    exact hCD (hbd C D _ (hk C w) _ (hk D w') hw'.symm)
  · exact hfk C (Prod.map id ext p) p.2.2.2

end Canon.Sutured

end
