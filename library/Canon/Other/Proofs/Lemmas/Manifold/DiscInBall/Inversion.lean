import Canon.Other.Proofs.Lemmas.Manifold.DiscInBall.Shell
import Canon.Other.Proofs.Lemmas.Manifold.Irreducible
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain

/-!
# The side of a collared disc with a standard shell

Inversion carries a collared disc with a standard outer shell, capped by a flat disc, to a
bicollared sphere in space. The ball that it bounds, with the flat cap bent back onto a hemisphere,
is the inverse image of one side of the disc.
-/

noncomputable section

open Set Metric Function

namespace Canon.DiscInBall

/-- Inversion in the unit sphere, fixing the origin. -/
def invert (x : Space) : Space := (‖x‖ ^ 2)⁻¹ • x

/-- Inversion inverts the length. -/
theorem norm_invert (x : Space) : ‖invert x‖ = ‖x‖⁻¹ := by
  rcases eq_or_ne x 0 with rfl | h
  · simp [invert]
  · rw [invert, norm_smul, norm_inv, norm_pow, norm_norm]
    field_simp

/-- Inversion is an involution. -/
theorem invert_invert (x : Space) : invert (invert x) = x := by
  rcases eq_or_ne x 0 with rfl | h
  · simp [invert]
  · have : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 h
    have hi : invert (invert x) = (‖x‖⁻¹ ^ 2)⁻¹ • invert x := by rw [invert, norm_invert]
    rw [hi, invert, smul_smul, inv_pow, inv_inv, mul_inv_cancel₀ (pow_ne_zero 2 this), one_smul]

/-- Inversion is continuous away from the centre. -/
theorem continuousOn_invert : ContinuousOn invert {x | x ≠ 0} :=
  ((continuous_norm.pow 2).continuousOn.inv₀
    fun _ hx => pow_ne_zero 2 (norm_ne_zero_iff.2 hx)).smul continuousOn_id

/-- Inversion carries the band on the sphere of radius two to the one of radius one half. -/
theorem invert_smul_band {q : Plane} {s : ℝ} (hq : ‖q‖ = 1) (hs : |s| ≤ 1) :
    invert ((2 : ℝ) • band q s) = (1 / 2 : ℝ) • band q s := by
  rw [invert, norm_smul, norm_band hs, hq, smul_smul]
  norm_num

/-- The height of an inverted point. -/
theorem height_invert (x : Space) : height (invert x) = (‖x‖ ^ 2)⁻¹ * height x := by
  rw [invert, ← pt_flat_height x, smul_pt, height_pt, height_pt]

/-- An injective continuous map of the collared sphere into space is an open embedding. -/
theorem isOpenEmbedding_of_sphere {Ψ : Space × ℝ → Space}
    (hΨ : ContinuousOn Ψ (sphere (0 : Space) 1 ×ˢ Ioo (-1 : ℝ) 1))
    (hΨi : InjOn Ψ (sphere (0 : Space) 1 ×ˢ Ioo (-1 : ℝ) 1)) :
    Topology.IsOpenEmbedding fun p : sphere (0 : Space) 1 × Ioo (-1 : ℝ) 1 =>
      Ψ ((p.1 : Space), (p.2 : ℝ)) := by
  let f : sphere (0 : Space) 1 × Ioo (-1 : ℝ) 1 → Space := fun p => Ψ ((p.1 : Space), (p.2 : ℝ))
  have hf : Continuous f := hΨ.comp_continuous (by fun_prop) fun p => ⟨p.1.2, p.2.2⟩
  let W : Set Space := {x | x ≠ 0 ∧ ‖x‖ < 2}
  have hW : IsOpen W := isOpen_ne.inter (isOpen_lt continuous_norm continuous_const)
  have hpol : ∀ x ∈ W, ‖x‖⁻¹ • x ∈ sphere (0 : Space) 1 ∧ ‖x‖ - 1 ∈ Ioo (-1 : ℝ) 1 := fun x hx =>
    ⟨mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hx.1),
      by constructor <;> linarith [norm_pos_iff.2 hx.1, hx.2]⟩
  have hpolc : ContinuousOn (fun x : Space => ((‖x‖⁻¹ • x, ‖x‖ - 1) : Space × ℝ)) W :=
    ((continuous_norm.continuousOn.inv₀ fun x hx => norm_ne_zero_iff.2 hx.1).smul
      continuousOn_id).prodMk (continuous_norm.sub continuous_const).continuousOn
  have hback : ∀ p : sphere (0 : Space) 1 × Ioo (-1 : ℝ) 1,
      (1 + (p.2 : ℝ)) • (p.1 : Space) ∈ W ∧
        ((‖(1 + (p.2 : ℝ)) • (p.1 : Space)‖⁻¹ • (1 + (p.2 : ℝ)) • (p.1 : Space),
          ‖(1 + (p.2 : ℝ)) • (p.1 : Space)‖ - 1) : Space × ℝ) = ((p.1 : Space), (p.2 : ℝ)) := by
    intro p
    have h0 : 0 < 1 + (p.2 : ℝ) := by linarith [p.2.2.1]
    have hn : ‖(1 + (p.2 : ℝ)) • (p.1 : Space)‖ = 1 + p.2 := by
      rw [norm_smul, mem_sphere_zero_iff_norm.1 p.1.2, mul_one, Real.norm_of_nonneg h0.le]
    refine ⟨⟨norm_pos_iff.1 (hn.symm ▸ h0), by rw [hn]; linarith [p.2.2.2]⟩, ?_⟩
    rw [hn, smul_smul, inv_mul_cancel₀ h0.ne', one_smul, add_sub_cancel_left]
  refine .of_continuous_injective_isOpenMap hf (fun p q h => ?_) fun V hV => ?_
  · have := hΨi (x₁ := ((p.1 : Space), (p.2 : ℝ))) ⟨p.1.2, p.2.2⟩
      (x₂ := ((q.1 : Space), (q.2 : ℝ))) ⟨q.1.2, q.2.2⟩ h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst this)) (Subtype.ext (congrArg Prod.snd this))
  · obtain ⟨V', hV', rfl⟩ : ∃ V' : Set (Space × ℝ), IsOpen V' ∧
        (fun p : sphere (0 : Space) 1 × Ioo (-1 : ℝ) 1 => ((p.1 : Space), (p.2 : ℝ))) ⁻¹' V' = V :=
      (Topology.IsInducing.subtypeVal.prodMap Topology.IsInducing.subtypeVal).isOpen_iff.1 hV
    let pol : Space → Space × ℝ := fun x => (‖x‖⁻¹ • x, ‖x‖ - 1)
    have hU : IsOpen (W ∩ pol ⁻¹' V') := hpolc.isOpen_inter_preimage hW hV'
    have heq : f '' ((fun p : sphere (0 : Space) 1 × Ioo (-1 : ℝ) 1 =>
        ((p.1 : Space), (p.2 : ℝ))) ⁻¹' V') = (Ψ ∘ pol) '' (W ∩ pol ⁻¹' V') := by
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        refine ⟨(1 + (p.2 : ℝ)) • (p.1 : Space), ⟨(hback p).1, ?_⟩, congrArg Ψ (hback p).2⟩
        show pol _ ∈ V'
        rw [show pol ((1 + (p.2 : ℝ)) • (p.1 : Space)) = _ from (hback p).2]
        exact hp
      · rintro ⟨x, ⟨hxW, hxV⟩, rfl⟩
        exact ⟨(⟨_, (hpol x hxW).1⟩, ⟨_, (hpol x hxW).2⟩), hxV, rfl⟩
    show IsOpen (f '' _)
    rw [heq]
    have hmaps : MapsTo pol W (sphere (0 : Space) 1 ×ˢ Ioo (-1 : ℝ) 1) :=
      fun x hx => ⟨(hpol x hx).1, (hpol x hx).2⟩
    have hcomp : ContinuousOn (Ψ ∘ pol) W := ContinuousOn.comp (g := Ψ) (f := pol) hΨ hpolc hmaps
    refine isOpen_image_of_continuousOn_injOn hU (hcomp.mono inter_subset_left) ?_
    intro x hx y hy h
    have h' : Ψ (pol x) = Ψ (pol y) := h
    have : pol x = pol y := hΨi (hmaps hx.1) (hmaps hy.1) h'
    have hn : ‖x‖ = ‖y‖ := sub_left_inj.1 (congrArg Prod.snd this)
    have h1 := congrArg Prod.fst this
    simp only [pol, ← hn] at h1
    exact smul_right_injective Space (inv_ne_zero (norm_ne_zero_iff.2 hx.1.1)) h1

/-- The cap that replaces the flat disc: the closed hemisphere of radius one half on the side
`ε`. -/
def cap (ε : ℝ) : Set Space := {y | ‖y‖ = 1 / 2 ∧ 0 ≤ ε * height y}

variable {C : Plane × ℝ → Space}

/-- For a collared disc in the ball of radius two that is standard in an outer shell, inversion
and Brown's theorem give a ball outside the small ball whose sphere is the inverted disc together
with a hemisphere. -/
theorem exists_side_ball {δ R : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) (hR : 1 ≤ R) (hR' : R < 2)
    (hC : ContinuousOn C (closedBall (0 : Plane) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hCi : InjOn C (closedBall (0 : Plane) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hC0 : ∀ q ∈ closedBall (0 : Plane) 1 ×ˢ Icc (-1 : ℝ) 1,
      C q ≠ 0 ∧ ‖C q‖ ≤ 2 ∧ (‖C q‖ = 2 → ‖q.1‖ = 1))
    (hCb : ∀ u : Plane, ‖u‖ = 1 → ∀ s : ℝ, |s| ≤ 1 → C (u, s) = (2 : ℝ) • band u (δ * s))
    (hshell : ∀ p ∈ closedBall (0 : Plane) 1, R ≤ ‖C (p, 0)‖ → height (C (p, 0)) = 0)
    (hplane : ∀ v : Plane, R ≤ ‖v‖ → ‖v‖ ≤ 2 → ∃ p ∈ closedBall (0 : Plane) 1, C (p, 0) = pt v 0) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∃ κ : Space → Space,
      ContinuousOn κ (closedBall 0 1) ∧ InjOn κ (closedBall 0 1) ∧
      (∀ x ∈ closedBall (0 : Space) 1, 1 / 2 ≤ ‖κ x‖) ∧
      κ '' sphere 0 1 = (fun p => invert (C (p, 0))) '' closedBall (0 : Plane) 1 ∪ cap ε := by
  classical
  -- the bicollared sphere
  let low : Space × ℝ → Space := fun q =>
    pt ((√(1 - (δ * q.2) ^ 2) / 2) • flat q.1) (δ * q.2 / 2)
  let up : Space × ℝ → Space := fun q => invert (C (flat q.1, q.2))
  let Ψ : Space × ℝ → Space := fun q => if 0 ≤ height q.1 then up q else low q
  set S := sphere (0 : Space) 1 ×ˢ Ioo (-1 : ℝ) 1 with hSdef
  have hflat : ∀ q ∈ S, (flat q.1, q.2) ∈ closedBall (0 : Plane) 1 ×ˢ Icc (-1 : ℝ) 1 ∧
      |δ * q.2| ≤ 1 / 4 := fun q hq => by
    refine ⟨⟨mem_closedBall_zero_iff.2 ((norm_flat_le _).trans (mem_sphere_zero_iff_norm.1 hq.1).le),
      Ioo_subset_Icc_self hq.2⟩, ?_⟩
    rw [abs_mul, abs_of_pos hδ]
    calc δ * |q.2| ≤ δ * 1 := mul_le_mul_of_nonneg_left (abs_le.2 ⟨hq.2.1.le, hq.2.2.le⟩) hδ.le
      _ ≤ 1 / 4 := by rwa [mul_one]
  have hequator : ∀ q ∈ S, height q.1 = 0 → ‖flat q.1‖ = 1 ∧ up q = low q := fun q hq h => by
    have hn : ‖flat q.1‖ = 1 := by
      have := norm_sq_eq q.1
      rw [mem_sphere_zero_iff_norm.1 hq.1, h] at this
      nlinarith [norm_nonneg (flat q.1)]
    refine ⟨hn, ?_⟩
    simp only [up, low]
    rw [hCb _ hn _ (abs_le.2 ⟨hq.2.1.le, hq.2.2.le⟩),
      invert_smul_band hn (by linarith [(hflat q hq).2]), band, smul_pt, smul_smul, hn]
    congr 1
    · ring_nf
    · ring
  have hup : ∀ q ∈ S, 0 ≤ height q.1 →
      1 / 2 ≤ ‖up q‖ ∧ (‖up q‖ = 1 / 2 → height q.1 = 0) := fun q hq _ => by
    obtain ⟨h0, h2, h2'⟩ := hC0 _ (hflat q hq).1
    have hp := norm_pos_iff.2 h0
    simp only [up, norm_invert]
    refine ⟨by rw [one_div]; exact (inv_le_inv₀ two_pos hp).2 h2, fun h => ?_⟩
    rw [one_div, inv_inj] at h
    have := norm_sq_eq q.1
    rw [mem_sphere_zero_iff_norm.1 hq.1, show ‖flat q.1‖ = 1 from h2' h] at this
    nlinarith
  have hlow : ∀ q ∈ S, height q.1 < 0 → ‖low q‖ < 1 / 2 := fun q hq h => by
    refine (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).1 ?_
    have ht := abs_le.1 (hflat q hq).2
    have ht2 : (δ * q.2) ^ 2 ≤ 1 / 16 := by nlinarith
    have hf : ‖flat q.1‖ ^ 2 < 1 := by
      have := norm_sq_eq q.1
      rw [mem_sphere_zero_iff_norm.1 hq.1] at this
      nlinarith
    simp only [low]
    rw [norm_pt_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow,
      Real.sq_sqrt (by linarith)]
    nlinarith
  have hΨc : ContinuousOn Ψ S := by
    have hg : Continuous fun q : Space × ℝ => height q.1 := continuous_height.comp continuous_fst
    refine ContinuousOn.if (fun q hq => ?_) ?_ ?_
    · refine (hequator q hq.1 ?_).2
      exact (frontier_le_subset_eq continuous_const hg hq.2).symm
    · exact ((continuousOn_invert.comp (hC.comp (by fun_prop) fun q hq => (hflat q hq).1)
        fun q hq => (hC0 _ (hflat q hq).1).1)).mono inter_subset_left
    · exact (by fun_prop : Continuous low).continuousOn
  have hΨi : InjOn Ψ S := by
    intro q hq q' hq' h
    have hback : ∀ {w z : Space}, ‖w‖ = 1 → ‖z‖ = 1 → flat w = flat z →
        0 ≤ height w * height z → w = z := fun {w z} hw hz hf hs => by
      have h2 : height w ^ 2 = height z ^ 2 := by
        have h1 := norm_sq_eq w
        have h3 := norm_sq_eq z
        rw [hw, hf] at h1
        rw [hz] at h3
        linarith
      rw [← pt_flat_height w, hf]
      rcases eq_or_eq_neg_of_sq_eq_sq _ _ h2 with h' | h'
      · rw [h', pt_flat_height]
      · rw [h'] at hs
        rw [show height w = height z by nlinarith, pt_flat_height]
    have h1 := mem_sphere_zero_iff_norm.1 hq.1
    have h1' := mem_sphere_zero_iff_norm.1 hq'.1
    simp only [Ψ] at h
    split_ifs at h with ha hb hb
    · have := hCi (hflat q hq).1 (hflat q' hq').1
        (by have := congrArg invert h; simpa only [up, invert_invert] using this)
      obtain ⟨e1, e2⟩ := Prod.mk.inj this
      exact Prod.ext (hback h1 h1' e1 (mul_nonneg ha hb)) e2
    · have := (hup q hq ha).1
      rw [h] at this
      linarith [hlow q' hq' (not_le.1 hb)]
    · have := (hup q' hq' hb).1
      rw [← h] at this
      linarith [hlow q hq (not_le.1 ha)]
    · obtain ⟨e1, e2⟩ := pt_inj.1 h
      have hs : q.2 = q'.2 := mul_left_cancel₀ hδ.ne' (by linarith)
      rw [hs] at e1
      have ht := abs_le.1 (hflat q' hq').2
      have : √(1 - (δ * q'.2) ^ 2) / 2 ≠ 0 :=
        div_ne_zero (Real.sqrt_pos.2 (by nlinarith)).ne' two_ne_zero
      exact Prod.ext (hback h1 h1' (smul_right_injective Plane this e1)
        (mul_nonneg_of_nonpos_of_nonpos (not_le.1 ha).le (not_le.1 hb).le)) hs
  obtain ⟨B, hB, hfr, -, -, hBcl, φ, hφ⟩ := exists_ball_of_collar one_lt_rank_euclideanSpace_three
    (isOpenEmbedding_of_sphere hΨc hΨi)
  -- the sphere
  let top : Set Space := (fun p => invert (C (p, 0))) '' closedBall (0 : Plane) 1
  let disc : Set Space := (fun v => pt v 0) '' closedBall (0 : Plane) (1 / 2)
  have hS0 : ∀ x ∈ sphere (0 : Space) 1, (x, (0 : ℝ)) ∈ S := fun x hx => ⟨hx, by norm_num⟩
  have hfr' : frontier B = top ∪ disc := by
    rw [hfr]
    apply Subset.antisymm
    · rintro _ ⟨u, rfl⟩
      have hu := mem_sphere_zero_iff_norm.1 u.2
      by_cases h : 0 ≤ height (u : Space)
      · exact Or.inl ⟨flat u, mem_closedBall_zero_iff.2 ((norm_flat_le _).trans hu.le),
          by simp [Ψ, up, h]⟩
      · refine Or.inr ⟨(1 / 2 : ℝ) • flat u, mem_closedBall_zero_iff.2 ?_, by simp [Ψ, low, h]⟩
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith [norm_flat_le (u : Space)]
    · have hsph : ∀ v : Plane, ‖v‖ ≤ 1 → ∀ σ : ℝ, σ ^ 2 = 1 →
          pt v (σ * √(1 - ‖v‖ ^ 2)) ∈ sphere (0 : Space) 1 := fun v hv σ hσ => by
        rw [mem_sphere_zero_iff_norm, norm_pt_eq_one_iff, mul_pow, hσ,
          Real.sq_sqrt (by nlinarith [norm_nonneg v])]
        ring
      rintro y (⟨p, hp, rfl⟩ | ⟨v, hv, rfl⟩)
      · refine ⟨⟨_, hsph p (mem_closedBall_zero_iff.1 hp) 1 (one_pow 2)⟩, ?_⟩
        show Ψ (_, 0) = _
        simp [Ψ, up, Real.sqrt_nonneg]
      · have hv' : ‖(2 : ℝ) • v‖ ≤ 1 := by
          rw [norm_smul, Real.norm_two]
          linarith [mem_closedBall_zero_iff.1 hv]
        refine ⟨⟨_, hsph _ hv' (-1) (by norm_num)⟩, ?_⟩
        set x : Space := pt ((2 : ℝ) • v) (-1 * √(1 - ‖(2 : ℝ) • v‖ ^ 2)) with hx
        have hmem : (x, (0 : ℝ)) ∈ S := hS0 _ (hsph _ hv' (-1) (by norm_num))
        show Ψ (x, 0) = pt v 0
        have hl : low (x, 0) = pt v 0 := by simp [low, x]
        simp only [Ψ]
        split_ifs with h
        · rw [(hequator _ hmem (le_antisymm (by simp [x, Real.sqrt_nonneg]) h)).2, hl]
        · exact hl
  -- the horizontal plane near the origin
  set b := 2 / (R + 2) with hb
  have hb2 : 1 / 2 < b := by rw [hb, lt_div_iff₀ (by linarith)]; linarith
  have hbR : b < R⁻¹ := by
    rw [hb, div_lt_iff₀ (by linarith), ← div_eq_inv_mul, lt_div_iff₀ (by linarith)]
    linarith
  have htop : ∀ y ∈ top, 1 / 2 ≤ ‖y‖ ∧ (‖y‖ ≤ R⁻¹ → height y = 0) := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨h0, h2, -⟩ := hC0 (p, 0) ⟨hp, by norm_num, by norm_num⟩
    rw [norm_invert, height_invert]
    refine ⟨by rw [one_div]; exact (inv_le_inv₀ two_pos (norm_pos_iff.2 h0)).2 h2, fun h => ?_⟩
    rw [hshell p hp ((inv_le_inv₀ (norm_pos_iff.2 h0) (by linarith)).1 h), mul_zero]
  have hpl : ∀ y : Space, ‖y‖ < R⁻¹ → (y ∈ frontier B ↔ height y = 0) := fun y hy => by
    rw [hfr']
    refine ⟨fun h => h.elim (fun h' => (htop y h').2 hy.le) ?_, fun h => ?_⟩
    · rintro ⟨v, -, rfl⟩; simp
    · have hy' : y = pt (flat y) 0 := by rw [← h, pt_flat_height]
      have hfy : ‖flat y‖ = ‖y‖ := by
        have := norm_sq_eq y
        rw [h] at this
        exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith))
      rcases le_total ‖y‖ (1 / 2) with h' | h'
      · exact Or.inr ⟨flat y, mem_closedBall_zero_iff.2 (hfy.trans_le h'), hy'.symm⟩
      · have hp : 0 < ‖y‖ := by linarith
        have hn : ‖invert y‖ = ‖flat (invert y)‖ := by
          have := norm_sq_eq (invert y)
          rw [height_invert, h, mul_zero] at this
          exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith))
        obtain ⟨p, hp', he⟩ := hplane (flat (invert y))
          (by rw [← hn, norm_invert]; exact ((lt_inv_comm₀ (by linarith) hp).2 hy).le)
          (by rw [← hn, norm_invert]; rw [one_div] at h'; exact (inv_le_comm₀ hp two_pos).2 h')
        refine Or.inl ⟨p, hp', ?_⟩
        show invert (C (p, 0)) = y
        rw [he, show (0 : ℝ) = height (invert y) by rw [height_invert, h, mul_zero],
          pt_flat_height, invert_invert]
  let H : ℝ → Set Space := fun σ => ball 0 R⁻¹ ∩ {y | 0 < σ * height y}
  have hlin : ∀ (w z : Space) (a a' : ℝ), height (a • w + a' • z) = a * height w + a' * height z :=
    fun w z a a' => by
      simp [height, planeProdLine]
  have hside : ∀ σ : ℝ, σ ≠ 0 → H σ ⊆ interior B ∨ H σ ⊆ Bᶜ := fun σ hσ => by
    have hcv : Convex ℝ (H σ) := (convex_ball _ _).inter fun w hw z hz a a' ha ha' haa => by
      simp only [mem_ofPred_eq, hlin] at hw hz ⊢
      rcases ha.lt_or_eq with h | h
      · nlinarith [mul_pos h hw, mul_nonneg ha' hz.le]
      · rw [← h, zero_add] at haa
        rw [← h, haa]
        linarith
    have hd : ∀ y ∈ H σ, y ∈ interior B ∨ y ∈ Bᶜ := fun y hy => by
      by_contra hc
      push Not at hc
      have : y ∈ frontier B := by
        rw [hB.isClosed.frontier_eq]
        exact ⟨not_not.1 hc.2, hc.1⟩
      rw [hpl y (mem_ball_zero_iff.1 hy.1)] at this
      have h0 : 0 < σ * height y := hy.2
      rw [this, mul_zero] at h0
      exact lt_irrefl _ h0
    by_cases hne : (H σ ∩ interior B).Nonempty
    · exact Or.inl (hcv.isPreconnected.subset_left_of_subset_union isOpen_interior
        hB.isClosed.isOpen_compl (disjoint_compl_right.mono_left interior_subset) hd hne)
    · exact Or.inr fun y hy => (hd y hy).resolve_left fun h => hne ⟨y, hy, h⟩
  have hR0 : (0 : ℝ) < R⁻¹ := inv_pos.2 (by linarith)
  have h00 : (0 : Space) ∈ frontier B :=
    (hpl 0 (by simpa using hR0)).2 (by simp [height, planeProdLine])
  obtain ⟨ε, hε, hin, hout⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ H ε ⊆ interior B ∧ H (-ε) ⊆ Bᶜ := by
    rcases hside 1 one_ne_zero with h1 | h1 <;> rcases hside (-1) (by norm_num) with h2 | h2
    · refine absurd ?_ (disjoint_left.1 disjoint_interior_frontier.symm h00)
      refine interior_maximal (fun y hy => ?_) isOpen_ball (mem_ball_self hR0)
      rcases lt_trichotomy (height y) 0 with h | h | h
      · exact interior_subset (h2 ⟨hy, show 0 < -1 * height y by linarith⟩)
      · exact hB.isClosed.frontier_subset ((hpl y (mem_ball_zero_iff.1 hy)).2 h)
      · exact interior_subset (h1 ⟨hy, show 0 < 1 * height y by linarith⟩)
    · exact ⟨1, Or.inl rfl, h1, h2⟩
    · exact ⟨-1, Or.inr rfl, h2, by rwa [neg_neg]⟩
    · have hcl : (0 : Space) ∈ closure (interior B) := by
        rw [hBcl]
        exact hB.isClosed.frontier_subset h00
      obtain ⟨y, hy, hyi⟩ := mem_closure_iff.1 hcl _ isOpen_ball (mem_ball_self hR0)
      rcases lt_trichotomy (height y) 0 with h | h | h
      · exact absurd (interior_subset hyi) (h2 ⟨hy, show 0 < -1 * height y by linarith⟩)
      · exact absurd ((hpl y (mem_ball_zero_iff.1 hy)).2 h)
          (disjoint_left.1 disjoint_interior_frontier hyi)
      · exact absurd (interior_subset hyi) (h1 ⟨hy, show 0 < 1 * height y by linarith⟩)
  have hBiff : ∀ y : Space, ‖y‖ < R⁻¹ → (y ∈ B ↔ 0 ≤ ε * height y) := fun y hy => by
    rcases lt_trichotomy (ε * height y) 0 with h | h | h
    · exact iff_of_false (hout ⟨mem_ball_zero_iff.2 hy, show 0 < -ε * height y by linarith⟩)
        (not_le.2 h)
    · refine iff_of_true (hB.isClosed.frontier_subset ((hpl y hy).2 ?_)) h.ge
      rcases hε with rfl | rfl <;> linarith
    · exact iff_of_true (interior_subset (hin ⟨mem_ball_zero_iff.2 hy, h⟩)) h.le
  -- bending the hemisphere flat
  let F : Space → Space := fun y =>
    pt (flat y) (height y * max 0 (min 1 ((‖y‖ - 1 / 2) / (b - 1 / 2))))
  let B₀ : Set Space := B ∩ {y | 1 / 2 ≤ ‖y‖}
  have hFc : Continuous F := by
    refine continuous_pt_comp continuous_flat (continuous_height.mul ?_)
    exact continuous_const.max (continuous_const.min
      ((continuous_norm.sub continuous_const).div_const _))
  have hFid : ∀ y : Space, b ≤ ‖y‖ ∨ height y = 0 → F y = y := fun y h => by
    rcases h with h | h
    · simp only [F]
      rw [min_eq_left ((one_le_div (by linarith)).2 (by linarith)), max_eq_right zero_le_one,
        mul_one, pt_flat_height]
    · simp only [F]
      rw [h, zero_mul, ← h, pt_flat_height]
  have hμ : ∀ y : Space, 1 / 2 ≤ ‖y‖ → ‖y‖ ≤ b →
      max 0 (min 1 ((‖y‖ - 1 / 2) / (b - 1 / 2))) = (‖y‖ - 1 / 2) / (b - 1 / 2) ∧
      0 ≤ (‖y‖ - 1 / 2) / (b - 1 / 2) ∧ (‖y‖ - 1 / 2) / (b - 1 / 2) ≤ 1 := fun y h1 h2 => by
    have h0 : 0 ≤ (‖y‖ - 1 / 2) / (b - 1 / 2) := div_nonneg (by linarith) (by linarith)
    have h1' : (‖y‖ - 1 / 2) / (b - 1 / 2) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    exact ⟨by rw [min_eq_right h1', max_eq_right h0], h0, h1'⟩
  have hFsq : ∀ y : Space, height (F y) ^ 2 ≤ height y ^ 2 ∧ ‖F y‖ ≤ ‖y‖ := fun y => by
    have h0 : 0 ≤ max 0 (min 1 ((‖y‖ - 1 / 2) / (b - 1 / 2))) := le_max_left _ _
    have h1 : max 0 (min 1 ((‖y‖ - 1 / 2) / (b - 1 / 2))) ≤ 1 :=
      max_le zero_le_one (min_le_left _ _)
    have h : height (F y) ^ 2 ≤ height y ^ 2 := by
      simp only [F, height_pt, mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ h0 h1)
    refine ⟨h, (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_⟩
    rw [norm_sq_eq, norm_sq_eq y]
    simp only [F, flat_pt] at h ⊢
    linarith
  have hmaps : MapsTo F B₀ B := fun y hy => by
    rcases le_total b ‖y‖ with h | h
    · rw [hFid y (Or.inl h)]; exact hy.1
    · refine (hBiff _ ((hFsq y).2.trans_lt (h.trans_lt hbR))).2 ?_
      simp only [F, height_pt, ← mul_assoc]
      exact mul_nonneg ((hBiff y (h.trans_lt hbR)).1 hy.1) (le_max_left _ _)
  have hinj : InjOn F B₀ := by
    -- an equal image forces equal distances from the origin
    have key : ∀ y ∈ B₀, ∀ y' ∈ B₀, ‖y‖ < ‖y'‖ → F y ≠ F y' := by
      intro y hy y' hy' hlt he
      by_cases hy'b : b ≤ ‖y'‖
      · rw [hFid y' (Or.inl hy'b)] at he
        have := (hFsq y).2
        rw [he] at this
        linarith
      · obtain ⟨e1, e2⟩ := pt_inj.1 he
        obtain ⟨hm, hm0, -⟩ := hμ y hy.2 (hlt.le.trans (le_of_not_ge hy'b))
        obtain ⟨hm', -, -⟩ := hμ y' hy'.2 (le_of_not_ge hy'b)
        rw [hm, hm'] at e2
        have hsq : height y ^ 2 < height y' ^ 2 := by
          have h1 := norm_sq_eq y
          have h2 := norm_sq_eq y'
          rw [e1] at h1
          have : ‖y‖ ^ 2 < ‖y'‖ ^ 2 := pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero
          linarith
        have hmlt : (‖y‖ - 1 / 2) / (b - 1 / 2) < (‖y'‖ - 1 / 2) / (b - 1 / 2) :=
          (div_lt_div_iff_of_pos_right (by linarith)).2 (by linarith)
        have h3 := congrArg (· ^ 2) e2
        simp only [mul_pow] at h3
        have := mul_lt_mul'' hsq (pow_lt_pow_left₀ hmlt hm0 two_ne_zero) (sq_nonneg _) (sq_nonneg _)
        linarith
    intro y hy y' hy' he
    rcases lt_trichotomy ‖y‖ ‖y'‖ with h | h | h
    · exact absurd he (key y hy y' hy' h)
    · by_cases hyb : b ≤ ‖y‖
      · rwa [hFid y (Or.inl hyb), hFid y' (Or.inl (h ▸ hyb))] at he
      · obtain ⟨e1, -⟩ := pt_inj.1 he
        have h1 := (hBiff y ((not_le.1 hyb).trans hbR)).1 hy.1
        have h2 := (hBiff y' (h ▸ (not_le.1 hyb).trans hbR)).1 hy'.1
        have hsq : height y ^ 2 = height y' ^ 2 := by
          have h3 := norm_sq_eq y
          have h4 := norm_sq_eq y'
          rw [h, e1] at h3
          linarith
        rw [← pt_flat_height y, e1, show height y = height y' by
          rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsq with h5 | h5
          · exact h5
          · rcases hε with rfl | rfl <;> linarith, pt_flat_height]
    · exact absurd he.symm (key y' hy' y hy h)
  have hsurj : SurjOn F B₀ B := fun y hy => by
    by_cases hyb : b ≤ ‖y‖
    · exact ⟨y, ⟨hy, show 1 / 2 ≤ ‖y‖ by linarith⟩, hFid y (Or.inl hyb)⟩
    rw [not_le] at hyb
    set a := max (1 / 2) ‖flat y‖ with ha
    have hab : a ≤ b := max_le hb2.le ((norm_flat_le y).trans hyb.le)
    let g : ℝ → ℝ := fun t => (t - 1 / 2) / (b - 1 / 2) * √(t ^ 2 - ‖flat y‖ ^ 2)
    have hga : g a = 0 := by
      rcases max_choice (1 / 2) ‖flat y‖ with h | h <;> simp only [g, ha, h] <;> simp
    have hgb : |height y| ≤ g b := by
      simp only [g]
      rw [div_self (by linarith), one_mul]
      refine (Real.le_sqrt (abs_nonneg _) ?_).2 ?_
      · nlinarith [norm_flat_le y, norm_nonneg (flat y)]
      · rw [sq_abs]
        nlinarith [norm_sq_eq y, norm_nonneg y]
    obtain ⟨t, ht, hgt⟩ : |height y| ∈ g '' Icc a b :=
      intermediate_value_Icc hab (Continuous.continuousOn (by fun_prop))
        ⟨hga.le.trans (abs_nonneg _), hgb⟩
    have ht1 : 1 / 2 ≤ t := (le_max_left _ _).trans ht.1
    have htf : ‖flat y‖ ≤ t := (le_max_right _ _).trans ht.1
    have hεy := (hBiff y (hyb.trans hbR)).1 hy
    set x := pt (flat y) (ε * √(t ^ 2 - ‖flat y‖ ^ 2)) with hx
    have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hxn : ‖x‖ = t := by
      refine (sq_eq_sq₀ (norm_nonneg _) (by linarith)).1 ?_
      rw [hx, norm_pt_sq, mul_pow, hε2,
        Real.sq_sqrt (by nlinarith [norm_nonneg (flat y)])]
      ring
    refine ⟨x, ⟨(hBiff x (by rw [hxn]; exact ht.2.trans_lt hbR)).2 ?_,
      show 1 / 2 ≤ ‖x‖ by rw [hxn]; exact ht1⟩, ?_⟩
    · rw [hx, height_pt, ← mul_assoc, ← sq, hε2, one_mul]
      exact Real.sqrt_nonneg _
    · simp only [F]
      rw [(hμ x (hxn ▸ ht1) (hxn ▸ ht.2)).1, hxn, hx, flat_pt, height_pt, mul_assoc,
        mul_comm √(t ^ 2 - _),
          show (t - 1 / 2) / (b - 1 / 2) * √(t ^ 2 - ‖flat y‖ ^ 2) = g t from rfl,
        hgt]
      rcases hε with rfl | rfl
      · rw [abs_of_nonneg (by linarith), one_mul, pt_flat_height]
      · rw [abs_of_nonpos (by linarith), neg_one_mul, neg_neg, pt_flat_height]
  obtain ⟨G, hG, hGF⟩ := exists_continuousOn_leftInvOn
    (hB.inter_right (isClosed_le continuous_const continuous_norm)) hFc.continuousOn hinj
  rw [show F '' B₀ = B from hmaps.image_subset.antisymm hsurj] at hG
  have hGB : ∀ y ∈ B, G y ∈ B₀ ∧ F (G y) = y := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hsurj hy
    rw [hGF hx]
    exact ⟨hx, rfl⟩
  let κ : Space → Space := fun x =>
    if h : x ∈ closedBall (0 : Space) 1 then G (φ.symm ⟨x, h⟩ : Space) else 0
  have hκ : ∀ x (h : x ∈ closedBall (0 : Space) 1), κ x = G (φ.symm ⟨x, h⟩ : Space) :=
    fun x h => dif_pos h
  refine ⟨ε, hε, κ, ?_, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (hG.comp_continuous (continuous_subtype_val.comp φ.symm.continuous)
      fun x => (φ.symm x).2).congr fun x => (hκ x x.2).symm
  · intro x hx x' hx' h
    rw [hκ x hx, hκ x' hx'] at h
    have := congrArg F h
    rw [(hGB _ (φ.symm _).2).2, (hGB _ (φ.symm _).2).2] at this
    exact congrArg Subtype.val (φ.symm.injective (Subtype.ext this))
  · exact fun x hx => (hκ x hx).symm ▸ (hGB _ (φ.symm _).2).1.2
  · have himg : κ '' sphere 0 1 = G '' frontier B := by
      apply Subset.antisymm
      · rintro _ ⟨x, hx, rfl⟩
        refine ⟨_, (hφ (φ.symm ⟨x, sphere_subset_closedBall hx⟩)).1 ?_, (hκ x _).symm⟩
        rw [φ.apply_symm_apply]
        exact mem_sphere_zero_iff_norm.1 hx
      · rintro _ ⟨y, hy, rfl⟩
        have hyB : y ∈ B := hB.isClosed.frontier_subset hy
        refine ⟨φ ⟨y, hyB⟩, mem_sphere_zero_iff_norm.2 ((hφ ⟨y, hyB⟩).2 hy), ?_⟩
        rw [hκ _ (φ ⟨y, hyB⟩).2]
        simp
    rw [himg, hfr', image_union]
    congr 1
    · have hfix : ∀ y ∈ top, G y = y := fun y hy => by
        obtain ⟨h1, h2⟩ := htop y hy
        have hyB : y ∈ B₀ := ⟨hB.isClosed.frontier_subset (hfr'.symm ▸ Or.inl hy), h1⟩
        have hFy : F y = y := hFid y ((le_total b ‖y‖).imp id fun h => h2 (h.trans hbR.le))
        conv_lhs => rw [← hFy]
        exact hGF hyB
      rw [image_congr hfix, image_id']
    · apply Subset.antisymm
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        have hv' := mem_closedBall_zero_iff.1 hv
        set x := pt v (ε * √((1 / 2) ^ 2 - ‖v‖ ^ 2)) with hx
        have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
        have hxn : ‖x‖ = 1 / 2 := by
          refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).1 ?_
          rw [hx, norm_pt_sq, mul_pow, hε2, Real.sq_sqrt (by nlinarith [norm_nonneg v])]
          ring
        have hxε : 0 ≤ ε * height x := by
          rw [hx, height_pt, ← mul_assoc, ← sq, hε2, one_mul]
          exact Real.sqrt_nonneg _
        have hxB : x ∈ B₀ := ⟨(hBiff x (by rw [hxn]; linarith)).2 hxε, hxn.ge⟩
        have hFx : F x = pt v 0 := by
          show pt (flat x) _ = pt v 0
          rw [hxn]
          simp [x]
        show G (pt v 0) ∈ cap ε
        rw [← hFx, hGF hxB]
        exact ⟨hxn, hxε⟩
      · rintro y ⟨hn, hy⟩
        refine ⟨F y, ⟨flat y, mem_closedBall_zero_iff.2 ((norm_flat_le y).trans hn.le),
          by simp [F, hn]⟩, hGF ⟨(hBiff y (by rw [hn]; linarith)).2 hy, hn.ge⟩⟩

end Canon.DiscInBall
