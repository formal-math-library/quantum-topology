/-
The fibred solid torus over a closed disc of the space of fibres.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.TubeAdapt
import Canon.Lemmas.Manifold3.SeifertIsotopy.RadialStretch
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Large.RegularProduct

/-!
# The tube over a disc

A closed disc of the space of fibres with regular points off its centre lies under a fibred solid
torus.  A small tube about the fibre over the centre is stretched along the rays of the disc: the
stretch is made of two homeomorphisms with support in planes of regular points, which lift.

## Main results

* `Manifold3.SeifertIsotopy.exists_lift_stretch`: the stretch of a small disc onto the disc.
* `Manifold3.SeifertIsotopy.exists_fibredTube_disc`: the tube.
-/

open Set Function Topology Metric
open Jordan (dir)
open scoped Manifold

noncomputable section

universe u

namespace Manifold3.SeifertIsotopy

variable {M : Type u} [TopologicalSpace M] [T2Space M] {S : SeifertFibration M}

/-- The slit plane in logarithmic coordinates: an open plane holding the directions of real part
at least `-1/2`. -/
theorem exists_sector (w : Circle) :
    ∃ e : ℝ × ℝ → ℂ, IsOpenEmbedding e ∧ (∀ x, e x ≠ 0) ∧
      ∀ v : ℂ, v ≠ 0 → -(1 / 2 : ℝ) ≤ ((dir v : ℂ) * (w : ℂ)).re → v ∈ range e := by
  let θ : ℝ → ℝ := fun b => 5 / 3 * Real.arctan b
  have hθ : ∀ b, θ b ∈ Ioo (-(5 * Real.pi / 6)) (5 * Real.pi / 6) := fun b => by
    simp only [θ, mem_Ioo]
    constructor <;>
      linarith [Real.neg_pi_div_two_lt_arctan b, Real.arctan_lt_pi_div_two b]
  let L : ℂ → ℂ := fun z => Complex.exp ((z.re : ℂ) + (θ z.im : ℂ) * Complex.I) / (w : ℂ)
  have hLc : Continuous L := by
    have : Continuous θ := by fun_prop
    fun_prop
  have hLi : Injective L := by
    intro x y h
    simp only [L, div_left_inj' (Circle.coe_ne_zero w)] at h
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    have him := congrArg Complex.im hn
    have hre := congrArg Complex.re hn
    simp at him hre
    have h1 := hθ x.im
    have h2 := hθ y.im
    have hn0 : n = 0 := by
      have hp := Real.pi_pos
      have a : (n : ℝ) < 1 := by nlinarith [h1.2, h2.1]
      have b : (-1 : ℝ) < n := by nlinarith [h1.1, h2.2]
      have a' : n < 1 := by exact_mod_cast a
      have b' : -1 < n := by exact_mod_cast b
      omega
    refine Complex.ext hre (Real.arctan_injective ?_)
    simp only [θ, hn0, Int.cast_zero, zero_mul, add_zero] at him
    linarith
  let κ : ℝ × ℝ ≃ₜ ℂ := Complex.equivRealProdCLM.toHomeomorph.symm
  have hLo : IsOpenEmbedding L := .of_continuous_injective_isOpenMap hLc hLi fun U hU =>
    Complex.isOpen_image_of_continuousOn_of_injOn hU hLc.continuousOn hLi.injOn
  refine ⟨L ∘ κ, hLo.comp κ.isOpenEmbedding,
    fun x => div_ne_zero (Complex.exp_ne_zero _) (Circle.coe_ne_zero w), fun v hv hre => ?_⟩
  set u : ℂ := v * (w : ℂ) with hu
  have hu0 : u ≠ 0 := mul_ne_zero hv (Circle.coe_ne_zero w)
  have hre' : -(1 / 2 : ℝ) * ‖u‖ ≤ u.re := by
    have hn : ‖u‖ = ‖v‖ := by rw [hu, norm_mul, Circle.norm_coe, mul_one]
    have hvd : u = (‖v‖ : ℂ) * ((dir v : ℂ) * (w : ℂ)) := by
      rw [hu, ← mul_assoc, Jordan.coe_dir hv, mul_div_cancel₀ _
        (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hv))]
    have hvd' : u.re = ‖v‖ * ((dir v : ℂ) * (w : ℂ)).re := by
      rw [hvd, Complex.re_ofReal_mul]
    rw [hn, hvd', mul_comm]
    exact mul_le_mul_of_nonneg_left hre (norm_nonneg v)
  have harg : |u.arg| < 5 * Real.pi / 6 := by
    by_contra h
    push Not at h
    have hp := Real.pi_pos
    have hcos : Real.cos u.arg ≤ Real.cos (5 * Real.pi / 6) := by
      rw [← Real.cos_abs]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (Complex.abs_arg_le_pi u) h
    rw [show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_six, Complex.cos_arg hu0, div_le_iff₀ (norm_pos_iff.2 hu0)] at hcos
    have h3 : (1 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
    nlinarith [norm_pos_iff.2 hu0]
  refine ⟨(Real.log ‖u‖, Real.tan (3 / 5 * u.arg)), ?_⟩
  have ht : θ (Real.tan (3 / 5 * u.arg)) = u.arg := by
    simp only [θ]
    rw [Real.arctan_tan (by linarith [(abs_lt.1 harg).1]) (by linarith [(abs_lt.1 harg).2])]
    ring
  have hκ : ∀ a b : ℝ, (κ (a, b)).re = a ∧ (κ (a, b)).im = b := fun a b => by simp [κ]
  show L (κ _) = v
  simp only [L]
  rw [(hκ _ _).1, (hκ _ _).2, ht]
  rw [div_eq_iff (Circle.coe_ne_zero w), ← hu]
  conv_rhs => rw [← Complex.exp_log hu0]
  rw [Complex.log]

/-- A stretch along rays that moves only directions in a slit plane lifts. -/
theorem exists_lift_rayHomeomorph {K : ℂ → Quotient S.fibres} (hK : IsOpenEmbedding K)
    (hreg : ∀ v, v ≠ 0 → K v ∈ S.regularPart) (G : ℂ ≃ₜ ℂ) {a b : ℝ} (ha : 0 < a) (w : Circle)
    (hG : ∀ v, ¬(a ≤ ‖v‖ ∧ ‖v‖ ≤ b ∧ -(1 / 2 : ℝ) ≤ ((dir v : ℂ) * (w : ℂ)).re) → G v = v) :
    ∃ (g : Quotient S.fibres ≃ₜ Quotient S.fibres) (H : M ≃ₜ M),
      (∀ v, g (K v) = K (G v)) ∧ ∀ x, S.fibreMk (H x) = g (S.fibreMk x) := by
  have := S.t2Space_fibreSpace
  obtain ⟨e, he, he0, hmem⟩ := exists_sector w
  let A : Set ℂ := {v | a ≤ ‖v‖ ∧ ‖v‖ ≤ b} ∩
    (fun v => ((dir v : ℂ) * (w : ℂ)).re) ⁻¹' Ici (-(1 / 2 : ℝ))
  have hann : IsCompact {v : ℂ | a ≤ ‖v‖ ∧ ‖v‖ ≤ b} :=
    (isCompact_closedBall (0 : ℂ) b).of_isClosed_subset
      ((isClosed_Ici.preimage continuous_norm).inter (isClosed_Iic.preimage continuous_norm))
      fun v hv => mem_closedBall_zero_iff.2 hv.2
  have hAc : IsCompact A := by
    refine hann.of_isClosed_subset (ContinuousOn.preimage_isClosed_of_isClosed ?_ hann.isClosed
      isClosed_Ici) inter_subset_left
    exact Complex.continuous_re.comp_continuousOn
      (((continuous_subtype_val.comp_continuousOn Jordan.continuousOn_dir).mul
        continuousOn_const).mono fun v hv => norm_pos_iff.1 (ha.trans_le hv.1))
  have hG' : ∀ v, v ∉ A → G v = v := fun v hv => hG v fun h => hv ⟨⟨h.1, h.2.1⟩, h.2.2⟩
  let g := Surface.transplantHomeomorph hK G hAc hG'
  obtain ⟨H, hH⟩ := exists_lift_homeomorph (e := K ∘ e) (hK.comp he)
    (by rintro _ ⟨x, rfl⟩; exact hreg _ (he0 x)) g (hAc.image hK.continuous)
    (by
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨x, rfl⟩ := hmem v (norm_pos_iff.1 (ha.trans_le hv.1.1)) hv.2
      exact mem_range_self x)
    fun b hb => Surface.transplantHomeomorph_of_notMem hK G hAc hG' hb
  exact ⟨g, H, Surface.transplantHomeomorph_apply hK G hAc hG', hH⟩

/-- **The stretch of a small disc onto a disc lifts.** -/
theorem exists_lift_stretch {K : ℂ → Quotient S.fibres} (hK : IsOpenEmbedding K)
    (hreg : ∀ v, v ≠ 0 → K v ∈ S.regularPart) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ (g : Quotient S.fibres ≃ₜ Quotient S.fibres) (H : M ≃ₜ M),
      g '' (K '' closedBall 0 ρ) = K '' closedBall 0 1 ∧
      g '' (K '' ball 0 ρ) = K '' ball 0 1 ∧ ∀ x, S.fibreMk (H x) = g (S.fibreMk x) := by
  set A := ρ / 2 with hA
  let R : ℝ := 2
  let P : Circle → ℝ := fun _ => ρ - A
  let t : Circle → ℝ := fun u => max 0 (min 1 ((u : ℂ).re + 1 / 2))
  let Q : Circle → ℝ := fun u => (ρ - A) + (1 - ρ) * t u
  let T : Circle → ℝ := fun _ => 1 - A
  have ht : ∀ u, 0 ≤ t u ∧ t u ≤ 1 := fun u =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hP : ∀ u, P u ∈ Ioo 0 R := fun u => ⟨by simp only [P, A]; linarith,
    by simp only [P, R, A]; linarith⟩
  have hQ : ∀ u, Q u ∈ Ioo 0 R := fun u => ⟨by simp only [Q, A]; nlinarith [ht u],
    by simp only [Q, R, A]; nlinarith [ht u]⟩
  have hT : ∀ u, T u ∈ Ioo 0 R := fun u => ⟨by simp only [T, A]; linarith,
    by simp only [T, R, A]; linarith⟩
  have hQc : Continuous Q := by fun_prop
  have hAp : 0 < A := by positivity
  obtain ⟨G₁, h1a, h1b, h1c, h1le, h1lt⟩ :=
    exists_rayStretch hAp (continuous_const : Continuous P) hQc hP hQ
  obtain ⟨G₂, h2a, h2b, -, h2le, h2lt⟩ :=
    exists_rayStretch hAp hQc (continuous_const : Continuous T) hQ hT
  obtain ⟨g₁, H₁, hg₁, hH₁⟩ := exists_lift_rayHomeomorph hK hreg G₁ (b := A + R) hAp 1
    fun v hv => by
      by_cases h : ‖v‖ ≤ A ∨ A + R ≤ ‖v‖
      · exact h1a v h
      · push Not at h
        refine h1b v ?_
        have hre : ((dir v : ℂ)).re < -(1 / 2 : ℝ) := by
          by_contra hre
          push Not at hre
          exact hv ⟨h.1.le, h.2.le, by simpa using hre⟩
        simp only [Q, t, max_eq_left ((min_le_right _ _).trans
          (by linarith : ((dir v : ℂ)).re + 1 / 2 ≤ 0)), mul_zero, add_zero]
  obtain ⟨g₂, H₂, hg₂, hH₂⟩ := exists_lift_rayHomeomorph hK hreg G₂ (b := A + R) hAp
    (Circle.exp Real.pi) fun v hv => by
      by_cases h : ‖v‖ ≤ A ∨ A + R ≤ ‖v‖
      · exact h2a v h
      · push Not at h
        refine h2b v ?_
        have hre : 1 / 2 < ((dir v : ℂ)).re := by
          by_contra hre
          push Not at hre
          exact hv ⟨h.1.le, h.2.le, by simp [Circle.coe_exp]; linarith⟩
        simp only [Q, t, min_eq_left (by linarith : 1 ≤ ((dir v : ℂ)).re + 1 / 2),
          max_eq_right zero_le_one, mul_one]
        ring
  have hdir : ∀ v, v ≠ 0 → dir (G₁ v) = dir v := fun v hv => (h1c v hv).2
  have h0 : G₁ 0 = 0 := h1a 0 (Or.inl (by simpa using hAp.le))
  have h20 : G₂ 0 = 0 := h2a 0 (Or.inl (by simpa using hAp.le))
  have key : ∀ (p : ℝ → ℝ → Prop), (∀ v, p ‖G₁ v‖ (A + Q (dir v)) ↔ p ‖v‖ (A + P (dir v))) →
      (∀ v, p ‖G₂ v‖ (A + T (dir v)) ↔ p ‖v‖ (A + Q (dir v))) → (∀ c, 0 < c → p 0 c) →
      ∀ v, p ‖G₂ (G₁ v)‖ 1 ↔ p ‖v‖ ρ := by
    intro p e1 e2 hp v
    rcases eq_or_ne v 0 with rfl | hv
    · simp only [h0, h20, norm_zero]
      exact iff_of_true (hp 1 one_pos) (hp ρ hρ)
    · have hT' : A + T (dir (G₁ v)) = 1 := by simp only [T]; ring
      rw [← hT', e2, hdir v hv, e1]
      simp only [P, add_sub_cancel]
  have himage : ∀ (s : ℝ → Set ℂ) (p : ℝ → ℝ → Prop), (∀ r v, v ∈ s r ↔ p ‖v‖ r) →
      (∀ v, p ‖G₂ (G₁ v)‖ 1 ↔ p ‖v‖ ρ) →
      g₁.trans g₂ '' (K '' s ρ) = K '' s 1 := by
    intro s p hs hp
    ext b
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨G₂ (G₁ v), (hs _ _).2 ((hp v).2 ((hs _ _).1 hv)),
        by simp [hg₁, hg₂]⟩
    · rintro ⟨v, hv, rfl⟩
      refine ⟨K (G₁.symm (G₂.symm v)), ⟨_, (hs _ _).2 ((hp _).1 ?_), rfl⟩, by simp [hg₁, hg₂]⟩
      simpa using (hs _ _).1 hv
  refine ⟨g₁.trans g₂, H₁.trans H₂, himage _ (· ≤ ·) (fun r v => mem_closedBall_zero_iff)
      (key _ h1le h2le fun c hc => hc.le),
    himage _ (· < ·) (fun r v => mem_ball_zero_iff) (key _ h1lt h2lt fun c hc => hc),
    fun x => ?_⟩
  simp [hH₁, hH₂]

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- **The tube over a disc.** -/
theorem exists_fibredTube_disc {K : ℂ → Quotient S.fibres} (hK : IsOpenEmbedding K)
    (hreg : ∀ v, v ≠ 0 → K v ∈ S.regularPart) :
    ∃ V : S.FibredTube, range V.toFun = S.fibreMk ⁻¹' (K '' closedBall 0 1) ∧
      V.openPart = S.fibreMk ⁻¹' (K '' ball 0 1) := by
  obtain ⟨p, q, φ, ρ₀, hρ₀, hφ, hφK⟩ :=
    S.exists_adapted_tube TopManifold.boundary_eq_empty_of_chartedSpace hK
  set r : ℝ := min 1 (1 / (2 * ρ₀)) with hr_def
  have hr : 0 < r := lt_min one_pos (by positivity)
  let h : ℝ → ℝ := fun t => ρ₀ * t / √(1 + t ^ 2)
  have hh : ∀ z, ‖discMap 0 ρ₀ z‖ = h ‖z‖ := fun z => by
    simp only [discMap, zero_add, norm_mul, Complex.norm_real, h]
    rw [Real.norm_of_nonneg hρ₀.le,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (√(1 + ‖z‖ ^ 2))⁻¹)]
    ring
  have hle : ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t → (h s ≤ h t ↔ s ≤ t) := fun {s t} hs ht => by
    simp only [h, mul_div_assoc, mul_le_mul_iff_right₀ hρ₀]
    rw [div_le_div_iff₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_pos.2 (by positivity)),
      ← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    constructor <;> intro h1
    · exact (pow_le_pow_iff_left₀ hs ht two_ne_zero).1 (by linarith)
    · nlinarith [pow_le_pow_left₀ hs h1 2]
  have hrq : r ^ q ≤ r := pow_le_of_le_one hr.le (min_le_left _ _) hφ.ne_zero
  set σ : ℝ := h (r ^ q) with hσdef
  have hσ : 0 < σ := by positivity
  have hσ1 : σ < 1 := by
    have h1 : σ ≤ ρ₀ * r ^ q := by
      refine div_le_self (by positivity) (Real.one_le_sqrt.2 ?_)
      nlinarith [sq_nonneg (r ^ q)]
    have h2 : ρ₀ * r ≤ 1 / 2 := by
      calc ρ₀ * r ≤ ρ₀ * (1 / (2 * ρ₀)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hρ₀.le
        _ = 1 / 2 := by field_simp
    nlinarith
  obtain ⟨g, H, hgc, hgo, hH⟩ := exists_lift_stretch hK hreg hσ hσ1
  have hTube : S.IsTube p q (H ∘ φ) := by
    refine ⟨H.isOpenEmbedding.comp hφ.isOpenEmbedding, hφ.isCoprime, hφ.ne_zero, fun a x => ?_⟩
    obtain ⟨y, rfl⟩ := H.surjective x
    rw [show S.fibres.r ((H ∘ φ) a) (H y) ↔ S.fibres.r (φ a) y from
      fibres_apply_iff_of_lift g.injective hH _ _, hφ.rel_iff]
    exact exists_congr fun θ => ⟨congrArg H, fun e => H.injective e⟩
  have hn : ∀ a : ℂ × Circle, ‖discMap 0 ρ₀ (tubeProj p q a)‖ = h (‖a.1‖ ^ q) :=
    fun a => by rw [hh, norm_tubeProj]
  -- the small tube lies over the small disc
  have hpre : ∀ (s : ℝ → Set ℂ) (p' : ℝ → ℝ → Prop), (∀ r v, v ∈ s r ↔ p' ‖v‖ r) →
      (∀ a : ℂ × Circle, p' (h (‖a.1‖ ^ q)) σ ↔ p' ‖a.1‖ r) → (∀ t, p' t σ → t ≤ σ) →
      φ '' {a | p' ‖a.1‖ r} = S.fibreMk ⁻¹' (K '' s σ) := by
    intro s p' hs hp hp'
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨_, (hs _ _).2 ((hn a).symm ▸ (hp a).2 ha), (hφK a).symm⟩
    · rintro ⟨v, hv, hvx⟩
      have hv' := (hs _ _).1 hv
      obtain ⟨w, rfl⟩ : v ∈ range (discMap 0 ρ₀) := by
        rw [discMap_eq_univBall 0 hρ₀]
        refine ⟨_, OpenPartialHomeomorph.right_inv (e := OpenPartialHomeomorph.univBall 0 ρ₀) ?_⟩
        rw [OpenPartialHomeomorph.univBall_target 0 hρ₀]
        refine mem_ball_zero_iff.2 ((hp' _ hv').trans_lt ?_)
        have h2 : r ^ q < √(1 + (r ^ q) ^ 2) := Real.lt_sqrt_of_sq_lt (by linarith)
        rw [hσdef]
        simp only [h]
        rw [div_lt_iff₀ (Real.sqrt_pos.2 (by positivity))]
        exact mul_lt_mul_of_pos_left h2 hρ₀
      obtain ⟨a, rfl⟩ := tubeProj_surjective (p := p) hφ.ne_zero w
      obtain ⟨θ, hθ⟩ := (hφ.rel_iff a x).1 (S.fibreMk_eq_iff.1 ((hφK a).trans hvx))
      refine ⟨_, ?_, hθ.symm⟩
      rw [hn] at hv'
      simpa [tubeAct, norm_mul, Circle.norm_coe] using (hp a).1 hv'
  have hmono : ∀ a : ℂ × Circle, (h (‖a.1‖ ^ q) ≤ σ ↔ ‖a.1‖ ≤ r) ∧
      (h (‖a.1‖ ^ q) < σ ↔ ‖a.1‖ < r) := fun a => by
    refine ⟨?_, ?_⟩
    · rw [hσdef, hle (by positivity) (by positivity),
        pow_le_pow_iff_left₀ (norm_nonneg _) hr.le hφ.ne_zero]
    · rw [← not_le, hσdef, hle (by positivity) (by positivity),
        pow_le_pow_iff_left₀ hr.le (norm_nonneg _) hφ.ne_zero, not_le]
  have hlift : ∀ B, H '' (S.fibreMk ⁻¹' B) = S.fibreMk ⁻¹' (g '' B) := fun B => by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_, hy, (hH y).symm⟩
    · rintro ⟨b, hb, hbx⟩
      obtain ⟨y, rfl⟩ := H.surjective x
      rw [hH] at hbx
      rw [g.injective hbx] at hb
      exact ⟨y, hb, rfl⟩
  have hscale : ∀ (p' : ℝ → ℝ → Prop), (∀ t, 0 ≤ t → (p' (r * t) r ↔ p' t 1)) →
      (∀ t, p' t r → t ≤ r) →
      (fun x : closedBall (0 : ℂ) 1 × Circle => φ ((r : ℂ) * x.1, x.2)) '' {x | p' ‖(x.1 : ℂ)‖ 1}
        = φ '' {a | p' ‖a.1‖ r} := by
    intro p' hp hp'
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨_, ?_, rfl⟩
      simpa [abs_of_pos hr] using (hp _ (norm_nonneg _)).2 hx
    · rintro ⟨a, ha, rfl⟩
      have h1 : ‖(r : ℂ)⁻¹ * a.1‖ = r⁻¹ * ‖a.1‖ := by simp [abs_of_pos hr]
      refine ⟨(⟨(r : ℂ)⁻¹ * a.1, mem_closedBall_zero_iff.2 ?_⟩, a.2), ?_, ?_⟩
      · rw [h1, inv_mul_le_iff₀ hr, mul_one]
        exact hp' _ ha
      · show p' ‖(r : ℂ)⁻¹ * a.1‖ 1
        rw [h1, ← hp _ (by positivity), mul_inv_cancel_left₀ hr.ne']
        exact ha
      · simp [mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hr.ne')]
  refine ⟨hTube.toFibredTube hr, ?_, ?_⟩
  · rw [← hgc, ← hlift, ← hpre (closedBall 0) (· ≤ ·) (fun r v => mem_closedBall_zero_iff)
        (fun a => (hmono a).1) fun t ht => ht,
      ← hscale (· ≤ ·) (fun t _ => mul_le_iff_le_one_right hr) fun t ht => ht, ← image_comp]
    rw [show {x : closedBall (0 : ℂ) 1 × Circle | ‖(x.1 : ℂ)‖ ≤ 1} = univ from
      eq_univ_of_forall fun x => mem_closedBall_zero_iff.1 x.1.2, image_univ]
    rfl
  · rw [← hgo, ← hlift, ← hpre (ball 0) (· < ·) (fun r v => mem_ball_zero_iff)
        (fun a => (hmono a).2) fun t ht => le_of_lt ht,
      ← hscale (· < ·) (fun t _ => mul_lt_iff_lt_one_right hr) fun t ht => le_of_lt ht,
      ← image_comp]
    rfl

end Manifold3.SeifertIsotopy

end
