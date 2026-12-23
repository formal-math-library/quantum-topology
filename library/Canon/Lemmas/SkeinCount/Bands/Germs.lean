/-
Lemmas only: germs of straight bands close in the first derivatives.
-/
import Canon.Lemmas.SkeinCount.Bands.SolidTorus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Close germs of straight bands

* `Skein.SolidTorus.isBandGermMod_fieldLift_of_bands`: straight bands upstairs along bands.
* `Skein.SolidTorus.exists_pos_forall_fieldLift_near`: straight bands upstairs with cores, core
  velocities and fields close to those of a germ of bands give, when thin, bands of the same class.
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff Real

noncomputable section

namespace Skein.SolidTorus

/-- The cover does not expand the first coordinate. -/
theorem norm_coe_exp_sub_le (x y : ℝ) :
    ‖(Circle.exp x : ℂ) - (Circle.exp y : ℂ)‖ ≤ |x - y| := by
  have e : (Circle.exp x : ℂ) - (Circle.exp y : ℂ) =
      (Circle.exp y : ℂ) * (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, Circle.coe_exp, Circle.coe_exp, ← Complex.exp_add]
    push_cast
    ring_nf
  rw [e, norm_mul, Circle.norm_coe, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- The derivative of a function periodic up to a translation is periodic. -/
theorem deriv_add_one {a : ℝ → ℝ × ℂ} (ha : ContDiff ℝ ∞ a) {c : ℝ × ℂ}
    (hper : ∀ s, a (s + 1) = a s + c) (s : ℝ) : deriv a (s + 1) = deriv a s := by
  have h1 : HasDerivAt (fun x => a (x + 1)) (deriv a (s + 1)) s :=
    (ha.differentiable (by simp) (s + 1)).hasDerivAt.comp_add_const s 1
  simp only [hper] at h1
  exact (h1.unique ((ha.differentiable (by simp) s).hasDerivAt.add_const c) :)

/-- A deck translation of length below one turn is trivial. -/
theorem eq_zero_of_norm_zsmul_deck_lt {z : ℤ} (h : ‖z • ((2 * π, 0) : ℝ × ℂ)‖ < 2 * π) : z = 0 := by
  rw [← Int.cast_smul_eq_zsmul ℝ z ((2 * π, 0) : ℝ × ℂ), norm_smul,
    show ‖((2 * π, 0) : ℝ × ℂ)‖ = 2 * π by simp [Prod.norm_def, abs_of_pos Real.pi_pos,
      Real.pi_pos.le]] at h
  have h1 : ‖(z : ℝ)‖ < 1 := by
    by_contra h1
    nlinarith [Real.pi_pos]
  rw [Real.norm_eq_abs] at h1
  exact Int.abs_lt_one_iff.1 (by exact_mod_cast h1)

variable {n : ℕ}

/-- Straight bands upstairs with the cores of a family of bands are germs of bands when the bands
are framed by positive multiples of their fields modulo the core direction. -/
theorem isBandGermMod_fieldLift_of_bands {b : Fin n → ℝ × ℝ → Circle × ℂ}
    (hb : IsBandFamily ((𝓡 1).prod 𝓘(ℝ, ℂ)) b) {a v : Fin n → ℝ → ℝ × ℂ}
    (ha : ∀ k, ContDiff ℝ ∞ (a k)) (hv : ∀ k, ContDiff ℝ ∞ (v k))
    (hvp : ∀ k s, v k (s + 1) = v k s) (hcore : ∀ k s, cover (a k s) = b k (s, 0))
    (hframe : ∀ k s, ∃ r q : ℝ, 0 < r ∧
      (show EuclideanSpace ℝ (Fin 1) × ℂ from
          mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (b k) (s, 0) (0, 1)) =
        r • (show (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ from
            mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) cover (a k s)) (v k s) +
          q • (show EuclideanSpace ℝ (Fin 1) × ℂ from
            mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (b k) (s, 0) (1, 0))) :
    IsBandGermMod deck fun k => fieldLift (a k) (v k) := by
  have hπ := isLatticeCover_cover
  refine ⟨fun k => contDiff_fieldLift (ha k) (hv k), fun k s t => ?_, fun k s => ?_,
    fun i j s s' h => ?_⟩
  · have e : fieldLift (a k) (v k) (s + 1, t) - fieldLift (a k) (v k) (s, t) =
        a k (s + 1) - a k s := by
      simp only [fieldLift, hvp k s]
      abel
    rw [e]
    exact (hπ.2.2.2 _ _).1 (by rw [hcore, hcore, hb.2.1])
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    rw [fderiv_fieldLift (ha k) (hv k)] at hx
    obtain ⟨r, q, hr, he⟩ := hframe k s
    let D : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ :=
      mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (b k) (s, 0)
    let Dc : (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ :=
      mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) cover (a k s)
    have h1 : D (1, 0) = Dc (deriv (a k) s) := by
      have hl : HasFDerivAt (fun x : ℝ => (x, (0 : ℝ))) (ContinuousLinearMap.inl ℝ ℝ ℝ) s :=
        (hasFDerivAt_id s).prodMk (hasFDerivAt_const 0 s)
      have e1 := ((hb.1 k).mdifferentiableAt (by simp) (x := (s, 0))).hasMFDerivAt.comp s
        hl.hasMFDerivAt
      have e2 := (contMDiff_cover.mdifferentiableAt (by simp) (x := a k s)).hasMFDerivAt.comp s
        (((ha k).differentiable (by simp)) s).hasDerivAt.hasFDerivAt.hasMFDerivAt
      rw [show cover ∘ a k = b k ∘ fun x => (x, 0) from funext (hcore k)] at e2
      refine (DFunLike.congr_fun (hasMFDerivAt_unique e1 e2) (1 : ℝ)).trans ?_
      exact congrArg Dc (by simp : ContinuousLinearMap.toSpanSingleton ℝ (deriv (a k) s) (1 : ℝ) = _)
    have h3 : x.1 • D (1, 0) + x.2 • Dc (v k s) = 0 := by
      rw [h1, ← map_smul, ← map_smul, ← map_add, hx, map_zero]
    have h4 : D ((x.1 - x.2 / r * q, x.2 / r) : ℝ × ℝ) = 0 := by
      rw [show ((x.1 - x.2 / r * q, x.2 / r) : ℝ × ℝ) =
        (x.1 - x.2 / r * q) • ((1 : ℝ), (0 : ℝ)) + (x.2 / r) • ((0 : ℝ), (1 : ℝ)) by
          ext <;> simp, map_add, map_smul, map_smul,
        show D (0, 1) = r • Dc (v k s) + q • D (1, 0) from he, smul_add, smul_smul (x.2 / r) r,
        div_mul_cancel₀ _ hr.ne', ← h3]
      module
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1
      ((injective_iff_map_eq_zero D).1 (hb.2.2.1 k s 0 (by simp)) _ h4)
    simp only [Prod.fst_zero, Prod.snd_zero] at e1 e2
    have e2' : x.2 = 0 := by simpa [hr.ne'] using e2
    exact Prod.ext (by simpa [e2'] using e1) e2'
  · simp only [fieldLift_core] at h
    obtain ⟨hij, -, hk⟩ := hb.2.2.2.1 i j s 0 s' 0 (by simp) (by simp)
      (by rw [← hcore, ← hcore]; exact (hπ.2.2.2 _ _).2 h)
    exact ⟨hij, hk⟩

/-- **Close germs.**  Near a germ of straight bands upstairs, in the values and velocities of the
cores and in the fields, the straight bands give, when thin, bands of the same class. -/
theorem exists_pos_forall_fieldLift_near {a₀ v₀ : Fin n → ℝ → ℝ × ℂ}
    (ha₀ : ∀ k, ContDiff ℝ ∞ (a₀ k)) (hv₀ : ∀ k, ContDiff ℝ ∞ (v₀ k))
    (hv₀p : ∀ k s, v₀ k (s + 1) = v₀ k s)
    (hg : IsBandGermMod deck fun k => fieldLift (a₀ k) (v₀ k)) :
    ∃ ε > 0, ∀ a v : Fin n → ℝ → ℝ × ℂ, (∀ k, ContDiff ℝ ∞ (a k)) → (∀ k, ContDiff ℝ ∞ (v k)) →
      (∀ k s, a k (s + 1) - a k s ∈ deck) → (∀ k s, v k (s + 1) = v k s) →
      (∀ k, ∀ s ∈ Icc (0 : ℝ) 1, ‖a k s - a₀ k s‖ < ε ∧ ‖deriv (a k) s - deriv (a₀ k) s‖ < ε ∧
        ‖v k s - v₀ k s‖ < ε) →
      ∃ (w : ℝ) (_ : 0 < w)
        (h₀ : IsBandFamily ((𝓡 1).prod 𝓘(ℝ, ℂ))
          (thinBand w fun k p => cover (fieldLift (a₀ k) (v₀ k) p)))
        (h₁ : IsBandFamily ((𝓡 1).prod 𝓘(ℝ, ℂ))
          (thinBand w fun k p => cover (fieldLift (a k) (v k) p))),
        OrientedLinkClass.mk _ h₀ = OrientedLinkClass.mk _ h₁ := by
  classical
  have hπ := isLatticeCover_cover
  obtain ⟨-, hmem, himm, hcores⟩ := hg
  have hper₀ : ∀ k, ∃ c ∈ deck, ∀ s, a₀ k (s + 1) = a₀ k s + c := fun k => by
    obtain ⟨c, hc, h⟩ := hπ.exists_period (contDiff_fieldLift (ha₀ k) (hv₀ k)).continuous
      (hmem k)
    exact ⟨c, hc, fun s => by simpa [fieldLift_core] using h (s, 0)⟩
  choose c₀ hc₀ hc₀a using hper₀
  -- immersion
  let L : (ℝ × ℂ) × (ℝ × ℂ) → (ℝ × ℝ) →L[ℝ] ℝ × ℂ := fun y =>
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight y.1 + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight y.2
  have hL : ∀ (a v : ℝ → ℝ × ℂ), ContDiff ℝ ∞ a → ContDiff ℝ ∞ v → ∀ s,
      fderiv ℝ (fieldLift a v) (s, 0) = L (deriv a s, v s) := fun a v ha hv s => by
    refine ContinuousLinearMap.ext fun x => ?_
    rw [fderiv_fieldLift ha hv]
    rfl
  have hLc : Continuous L :=
    (((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) (ℝ × ℂ))
      (ContinuousLinearMap.fst ℝ ℝ ℝ)).continuous.comp continuous_fst).add
      (((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) (ℝ × ℂ))
        (ContinuousLinearMap.snd ℝ ℝ ℝ)).continuous.comp continuous_snd)
  set O : Set ((ℝ × ℂ) × (ℝ × ℂ)) := L ⁻¹' {T | Function.Injective T}
  have hO : IsOpen O := ContinuousLinearMap.isOpen_injective.preimage hLc
  have hK : IsCompact (⋃ k, (fun s => (deriv (a₀ k) s, v₀ k s)) '' Icc (0 : ℝ) 1) :=
    isCompact_iUnion fun k => isCompact_Icc.image
      (((ha₀ k).continuous_deriv (by simp)).prodMk (hv₀ k).continuous)
  obtain ⟨r, hr, hrO⟩ := hK.exists_thickening_subset_open hO (by
    rintro _ ⟨_, ⟨k, rfl⟩, s, -, rfl⟩
    show Function.Injective (L (deriv (a₀ k) s, v₀ k s))
    rw [← hL _ _ (ha₀ k) (hv₀ k) s]
    exact himm k s)
  -- a lower bound for the velocities
  obtain ⟨m, hm, hmle⟩ : ∃ m > 0, ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, m ≤ ‖deriv (a₀ k) s‖ := by
    have hne : ∀ k s, deriv (a₀ k) s ≠ 0 := fun k s h0 => by
      have h := himm k s
      rw [hL _ _ (ha₀ k) (hv₀ k) s, h0] at h
      exact one_ne_zero (congrArg Prod.fst (h (a₁ := ((1 : ℝ), (0 : ℝ))) (a₂ := 0) (by simp [L])))
    rcases isEmpty_or_nonempty (Fin n) with h | h
    · exact ⟨1, one_pos, fun k => (h.false k).elim⟩
    have hKd : IsCompact (⋃ k, (fun s => ‖deriv (a₀ k) s‖) '' Icc (0 : ℝ) 1) :=
      isCompact_iUnion fun k => isCompact_Icc.image ((ha₀ k).continuous_deriv (by simp)).norm
    obtain ⟨k⟩ := h
    obtain ⟨m, hm, hmin⟩ := hKd.exists_isLeast
      ⟨_, mem_iUnion.2 ⟨k, mem_image_of_mem _ (left_mem_Icc.2 zero_le_one)⟩⟩
    refine ⟨m, ?_, fun k s hs => hmin (mem_iUnion.2 ⟨k, mem_image_of_mem _ hs⟩)⟩
    obtain ⟨k, s, -, rfl⟩ := mem_iUnion.1 hm
    exact norm_pos_iff.2 (hne k s)
  -- the linear approximation on short intervals
  have huc : ∀ k, ∃ δ > 0, ∀ s ∈ Icc (-1 : ℝ) 2, ∀ t ∈ Icc (-1 : ℝ) 2, |t - s| < δ →
      ‖deriv (a₀ k) t - deriv (a₀ k) s‖ < m / 4 ∧ ‖a₀ k t - a₀ k s‖ < 1 := fun k => by
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous
        ((ha₀ k).continuous_deriv (by simp)).continuousOn) (m / 4) (by positivity)
    obtain ⟨δ', hδ', h'⟩ := Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous (ha₀ k).continuous.continuousOn) 1 one_pos
    refine ⟨min δ δ', lt_min hδ hδ', fun s hs t ht hst => ⟨?_, ?_⟩⟩
    · exact dist_eq_norm (deriv (a₀ k) t) _ ▸
        h t ht s hs (by rw [Real.dist_eq]; exact hst.trans_le (min_le_left _ _))
    · exact dist_eq_norm (a₀ k t) _ ▸
        h' t ht s hs (by rw [Real.dist_eq]; exact hst.trans_le (min_le_right _ _))
  choose δ hδ hδd using huc
  -- separation of distant core points
  let ι : ℝ × ℂ → ℂ × ℂ := fun x => ((Circle.exp x.1 : ℂ), x.2)
  have hιc : Continuous ι :=
    ((continuous_subtype_val.comp Circle.exp.continuous).comp continuous_fst).prodMk continuous_snd
  have hιle : ∀ x y, ‖ι x - ι y‖ ≤ ‖x - y‖ := fun x y =>
    max_le ((norm_coe_exp_sub_le x.1 y.1).trans
      ((Real.norm_eq_abs _).symm.trans_le (norm_fst_le (x - y)))) (norm_snd_le (x - y))
  have hιeq : ∀ x y, ι x = ι y → x - y ∈ deck := fun x y h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    exact (hπ.2.2.2 x y).1 (Prod.ext (Circle.ext h1) h2)
  let F : Fin n → Fin n → Set (ℝ × ℝ) := fun i j => (Icc 0 1 ×ˢ Icc 0 1) ∩
    {p | i = j → δ i ≤ |p.2 - p.1| ∧ δ i ≤ |p.2 - p.1 - 1| ∧ δ i ≤ |p.2 - p.1 + 1|}
  have hF : ∀ i j, IsCompact (F i j) := fun i j => by
    refine (isCompact_Icc.prod isCompact_Icc).inter_right ?_
    by_cases hij : i = j
    · simp only [hij, forall_const, Set.ofPred_and]
      exact (isClosed_le continuous_const (by fun_prop)).inter
        ((isClosed_le continuous_const (by fun_prop)).inter
          (isClosed_le continuous_const (by fun_prop)))
    · simp [hij]
  obtain ⟨η, hη, hηle⟩ : ∃ η > 0, ∀ i j, ∀ p ∈ F i j, η ≤ ‖ι (a₀ i p.1) - ι (a₀ j p.2)‖ := by
    have h1 : ∀ i j, ∃ η > 0, ∀ p ∈ F i j, η ≤ ‖ι (a₀ i p.1) - ι (a₀ j p.2)‖ := fun i j => by
      rcases (F i j).eq_empty_or_nonempty with h | h
      · exact ⟨1, one_pos, by simp [h]⟩
      have hc : Continuous fun p : ℝ × ℝ => ‖ι (a₀ i p.1) - ι (a₀ j p.2)‖ :=
        ((hιc.comp ((ha₀ i).continuous.comp continuous_fst)).sub
          (hιc.comp ((ha₀ j).continuous.comp continuous_snd))).norm
      obtain ⟨p, hp, hmin⟩ := (hF i j).exists_isMinOn h hc.continuousOn
      refine ⟨_, norm_pos_iff.2 (sub_ne_zero.2 fun he => ?_), fun q hq => hmin hq⟩
      obtain ⟨hij, z, hz⟩ := hcores i j p.1 p.2
        (by simpa [fieldLift_core] using hιeq _ _ he)
      obtain ⟨hd1, hd2, hd3⟩ := hp.2 hij
      obtain ⟨⟨h10, h11⟩, ⟨h20, h21⟩⟩ := hp.1
      have hz' : -1 ≤ z ∧ z ≤ 1 := by
        have a1 : (-1 : ℝ) ≤ z := by linarith
        have a2 : (z : ℝ) ≤ 1 := by linarith
        exact ⟨by exact_mod_cast a1, by exact_mod_cast a2⟩
      have hpos := hδ i
      rcases (by omega : z = -1 ∨ z = 0 ∨ z = 1) with rfl | rfl | rfl <;> push_cast at hz
      · rw [show p.2 - p.1 + 1 = 0 by linarith, abs_zero] at hd3; linarith
      · rw [show p.2 - p.1 = 0 by linarith, abs_zero] at hd1; linarith
      · rw [show p.2 - p.1 - 1 = 0 by linarith, abs_zero] at hd2; linarith
    choose η hη hηle using h1
    rcases isEmpty_or_nonempty (Fin n × Fin n) with h | h
    · exact ⟨1, one_pos, fun i j => (h.false (i, j)).elim⟩
    obtain ⟨⟨i₀, j₀⟩, h0⟩ := Finite.exists_min fun q : Fin n × Fin n => η q.1 q.2
    exact ⟨η i₀ j₀, hη i₀ j₀, fun i j p hp => (h0 (i, j)).trans (hηle i j p hp)⟩
  refine ⟨min (min (r / 2) (m / 4)) (min (η / 3) 1), by positivity,
    fun a v ha hv hap hvp hclose => ?_⟩
  set ε := min (min (r / 2) (m / 4)) (min (η / 3) 1)
  have hεr : ε ≤ r / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hεm : ε ≤ m / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hεη : ε ≤ η / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have hε1 : ε ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  -- the same periods
  have hc : ∀ k s, a k (s + 1) = a k s + c₀ k := fun k s => by
    have h := hπ.eq_of_forall_sub_mem (g := fun s => a k (s + 1) - a k s)
      (((ha k).continuous.comp (continuous_id.add continuous_const)).sub (ha k).continuous)
      (hap k) s 0
    simp only [zero_add] at h
    have hd : a k 1 - a k 0 - c₀ k ∈ deck := by simpa using sub_mem (hap k 0) (hc₀ k)
    have hsmall : ‖a k 1 - a k 0 - c₀ k‖ < 2 * π := by
      have e : a k 1 - a k 0 - c₀ k = (a k 1 - a₀ k 1) - (a k 0 - a₀ k 0) := by
        have := hc₀a k 0
        rw [zero_add] at this
        rw [this]
        abel
      rw [e]
      have := norm_sub_le (a k 1 - a₀ k 1) (a k 0 - a₀ k 0)
      have := (hclose k 1 (right_mem_Icc.2 zero_le_one)).1
      have := (hclose k 0 (left_mem_Icc.2 zero_le_one)).1
      linarith [Real.pi_gt_three]
    obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.1 hd
    have hz0 : z = 0 := eq_zero_of_norm_zsmul_deck_lt (hz ▸ hsmall)
    rw [hz0, zero_smul, eq_comm, sub_eq_zero] at hz
    rw [← hz, ← h, add_sub_cancel]
  have hperiod : ∀ k (z : ℤ) s, a k (s + z) - a₀ k (s + z) = a k s - a₀ k s ∧
      deriv (a k) (s + z) = deriv (a k) s ∧ deriv (a₀ k) (s + z) = deriv (a₀ k) s ∧
      v k (s + z) = v k s ∧ v₀ k (s + z) = v₀ k s := fun k z s => by
    have p1 : Function.Periodic (fun s => a k s - a₀ k s) 1 := fun s => by
      simp only [hc k s, hc₀a k s]
      abel
    have p2 : Function.Periodic (deriv (a k)) 1 := deriv_add_one (ha k) (hc k)
    have p3 : Function.Periodic (deriv (a₀ k)) 1 := deriv_add_one (ha₀ k) (hc₀a k)
    exact ⟨by simpa using p1.int_mul z s, by simpa using p2.int_mul z s,
      by simpa using p3.int_mul z s, by simpa using (show Function.Periodic (v k) 1 from hvp k).int_mul z s,
      by simpa using (show Function.Periodic (v₀ k) 1 from hv₀p k).int_mul z s⟩
  have hall : ∀ k s, ‖a k s - a₀ k s‖ < ε ∧ ‖deriv (a k) s - deriv (a₀ k) s‖ < ε ∧
      ‖v k s - v₀ k s‖ < ε ∧ m ≤ ‖deriv (a₀ k) s‖ ∧
      (deriv (a₀ k) s, v₀ k s) ∈ ⋃ k, (fun s => (deriv (a₀ k) s, v₀ k s)) '' Icc (0 : ℝ) 1 :=
    fun k s => by
    obtain ⟨e1, e2, e3, e4, e5⟩ := hperiod k ⌊s⌋ (Int.fract s)
    rw [Int.fract_add_floor] at e1 e2 e3 e4 e5
    have hs : Int.fract s ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
    obtain ⟨q1, q2, q3⟩ := hclose k _ hs
    rw [e1, e2, e3, e4, e5]
    exact ⟨q1, q2, q3, hmle k _ hs, mem_iUnion.2 ⟨k, mem_image_of_mem _ hs⟩⟩
  -- the straight path
  let G : ℝ → Fin n → ℝ × ℝ → ℝ × ℂ := fun u k =>
    fieldLift (fun s => a₀ k s + u • (a k s - a₀ k s)) fun s => v₀ k s + u • (v k s - v₀ k s)
  have hGa : ∀ (u : ℝ) k, ContDiff ℝ ∞ fun s => a₀ k s + u • (a k s - a₀ k s) := fun u k =>
    (ha₀ k).add (((ha k).sub (ha₀ k)).const_smul u)
  have hGv : ∀ (u : ℝ) k, ContDiff ℝ ∞ fun s => v₀ k s + u • (v k s - v₀ k s) := fun u k =>
    (hv₀ k).add (((hv k).sub (hv₀ k)).const_smul u)
  have hGd : ∀ (u : ℝ) k s, deriv (fun s => a₀ k s + u • (a k s - a₀ k s)) s =
      deriv (a₀ k) s + u • (deriv (a k) s - deriv (a₀ k) s) := fun u k s =>
    (((ha₀ k).differentiable (by simp) s).hasDerivAt.add
      ((((ha k).differentiable (by simp) s).hasDerivAt.sub
        ((ha₀ k).differentiable (by simp) s).hasDerivAt).const_smul u)).deriv
  have hu01 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x : ℝ × ℂ, ‖u • x‖ ≤ ‖x‖ := fun u hu x => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hu.2
  have hgerm : ∀ u ∈ Icc (0 : ℝ) 1, IsBandGermMod deck (G u) := fun u hu => by
    refine ⟨fun k => contDiff_fieldLift (hGa u k) (hGv u k), fun k s t => ?_, fun k s => ?_,
      fun i j s s' hd => ?_⟩
    · have e : G u k (s + 1, t) - G u k (s, t) = c₀ k := by
        simp only [G, fieldLift, hc k s, hc₀a k s, hvp k s, hv₀p k s]
        module
      rw [e]
      exact hc₀ k
    · rw [show G u k = fieldLift _ _ from rfl, hL _ _ (hGa u k) (hGv u k), hGd]
      obtain ⟨-, q2, q3, -, hmemK⟩ := hall k s
      refine hrO (mem_thickening_iff.2 ⟨_, hmemK, ?_⟩)
      rw [dist_eq_norm, Prod.norm_def]
      simp only [Prod.fst_sub, Prod.snd_sub, add_sub_cancel_left]
      exact max_lt (((hu01 u hu _).trans_lt q2).trans_le (hεr.trans (half_le_self hr.le)))
        (((hu01 u hu _).trans_lt q3).trans_le (hεr.trans (half_le_self hr.le)))
    · simp only [G, fieldLift_core] at hd
      -- move both parameters to one period
      obtain ⟨e1, -, -, -, -⟩ := hperiod i (-⌊s⌋) s
      obtain ⟨e1', -, -, -, -⟩ := hperiod j (-⌊s'⌋) s'
      set σ := s + ((-⌊s⌋ : ℤ) : ℝ) with hσdef
      set σ' := s' + ((-⌊s'⌋ : ℤ) : ℝ) with hσ'def
      have hσ : σ ∈ Icc (0 : ℝ) 1 := by
        have := Int.fract_nonneg s
        have := (Int.fract_lt_one s).le
        rw [Int.fract] at *
        rw [hσdef]; push_cast
        constructor <;> linarith
      have hσ' : σ' ∈ Icc (0 : ℝ) 1 := by
        have := Int.fract_nonneg s'
        have := (Int.fract_lt_one s').le
        rw [Int.fract] at *
        rw [hσ'def]; push_cast
        constructor <;> linarith
      have hper : ∀ k s (z : ℤ), a₀ k (s + z) - a₀ k s ∈ deck := fun k s z =>
        (hπ.2.2.2 _ _).1 (by
          have p : Function.Periodic (fun x => cover (a₀ k x)) 1 := fun x =>
            (hπ.2.2.2 _ _).2 (by rw [hc₀a k x]; simpa using hc₀ k)
          simpa using p.int_mul z s)
      have hd' : (a₀ i σ + u • (a i σ - a₀ i σ)) - (a₀ j σ' + u • (a j σ' - a₀ j σ')) ∈ deck := by
        rw [e1, e1']
        have := add_mem (sub_mem (hper i s (-⌊s⌋)) (hper j s' (-⌊s'⌋))) hd
        rw [← hσdef, ← hσ'def] at this
        convert this using 1
        abel
      suffices h : i = j ∧ ∃ z : ℤ, σ' = σ + z by
        obtain ⟨hij, z, hz⟩ := h
        refine ⟨hij, z - ⌊s⌋ + ⌊s'⌋, ?_⟩
        rw [hσdef, hσ'def] at hz
        push_cast at hz ⊢
        linarith
      by_cases hfar : (σ, σ') ∈ F i j
      · exfalso
        have hι : ι (a₀ i σ + u • (a i σ - a₀ i σ)) = ι (a₀ j σ' + u • (a j σ' - a₀ j σ')) := by
          have h := (hπ.2.2.2 _ _).2 hd'
          exact congrArg (fun y : Circle × ℂ => ((y.1 : ℂ), y.2)) h
        have h1 : ‖ι (a₀ i σ) - ι (a₀ i σ + u • (a i σ - a₀ i σ))‖ < ε := by
          refine (hιle _ _).trans_lt ?_
          rw [sub_add_cancel_left, norm_neg]
          exact (hu01 u hu _).trans_lt (hall i σ).1
        have h2 : ‖ι (a₀ j σ') - ι (a₀ j σ' + u • (a j σ' - a₀ j σ'))‖ < ε := by
          refine (hιle _ _).trans_lt ?_
          rw [sub_add_cancel_left, norm_neg]
          exact (hu01 u hu _).trans_lt (hall j σ').1
        have h3 := hηle i j _ hfar
        simp only at h3
        rw [hι] at h1
        have := norm_sub_le_norm_sub_add_norm_sub (ι (a₀ i σ))
          (ι (a₀ j σ' + u • (a j σ' - a₀ j σ'))) (ι (a₀ j σ'))
        rw [norm_sub_rev (ι (a₀ j σ' + _))] at this
        linarith
      · -- close parameters on one core
        simp only [F, mem_inter_iff, mem_prod, hσ, hσ', true_and, mem_ofPred_eq, Classical.not_imp,
          not_and_or, not_le] at hfar
        obtain ⟨rfl, hnear⟩ := hfar
        refine ⟨rfl, ?_⟩
        obtain ⟨z, hz, hzI⟩ : ∃ z : ℤ, |σ' - z - σ| < δ i ∧ σ' - z ∈ Icc (-1 : ℝ) 2 := by
          rcases hnear with h | h | h
          · exact ⟨0, by simpa using h, by push_cast; constructor <;> linarith [hσ'.1, hσ'.2]⟩
          · exact ⟨1, by push_cast; rwa [show σ' - 1 - σ = σ' - σ - 1 by ring],
              by push_cast; constructor <;> linarith [hσ'.1, hσ'.2]⟩
          · exact ⟨-1, by push_cast; rwa [show σ' - -1 - σ = σ' - σ + 1 by ring],
              by push_cast; constructor <;> linarith [hσ'.1, hσ'.2]⟩
        set τ := σ' - (z : ℝ) with hτ
        set g : ℝ → ℝ × ℂ := fun x => a₀ i x + u • (a i x - a₀ i x) with hg
        have hdτ : g τ - g σ ∈ deck := by
          obtain ⟨e1, -, -, -, -⟩ := hperiod i (-z) σ'
          have e : σ' + ((-z : ℤ) : ℝ) = τ := by rw [hτ]; push_cast; ring
          rw [e] at e1
          have := sub_mem (e ▸ hper i σ' (-z)) hd'
          simp only [hg, e1]
          convert this using 1
          abel
        set D := deriv (a₀ i) σ with hD
        have hσI : σ ∈ Icc (-1 : ℝ) 2 := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
        -- the chord is close to the velocity
        have hb : ∀ x ∈ uIcc σ τ, ‖deriv g x - D‖ ≤ m / 2 := fun x hx => by
          have hxI : x ∈ Icc (-1 : ℝ) 2 := uIcc_subset_Icc hσI hzI hx
          have hxd : |x - σ| < δ i := (abs_sub_left_of_mem_uIcc hx).trans_lt hz
          have h1 := (hδd i σ hσI x hxI hxd).1
          rw [hGd, add_sub_right_comm]
          have h2 := (hu01 u hu _).trans_lt (hall i x).2.1
          have := norm_add_le (deriv (a₀ i) x - D) (u • (deriv (a i) x - deriv (a₀ i) x))
          linarith
        have hmvt : ‖g τ - g σ - (τ - σ) • D‖ ≤ m / 2 * |τ - σ| := by
          have hdg : ∀ x ∈ uIcc σ τ, HasDerivWithinAt (fun x => g x - x • D) (deriv g x - D)
              (uIcc σ τ) x := fun x _ => by
            refine ((((hGa u i).differentiable (by simp) x).hasDerivAt.sub ?_)).hasDerivWithinAt
            simpa using (hasDerivAt_id x).smul_const D
          have := (convex_uIcc σ τ).norm_image_sub_le_of_norm_hasDerivWithin_le hdg hb
            left_mem_uIcc right_mem_uIcc
          rw [Real.norm_eq_abs] at this
          refine (le_of_eq (congrArg norm ?_)).trans this
          module
        have h0 : g τ - g σ = 0 := by
          obtain ⟨y, hy⟩ := AddSubgroup.mem_zmultiples_iff.1 hdτ
          have hlt : ‖g τ - g σ‖ < 2 * π := by
            have e : g τ - g σ = (u • (a i τ - a₀ i τ) - u • (a i σ - a₀ i σ)) +
                (a₀ i τ - a₀ i σ) := by simp only [hg]; abel
            rw [e]
            have := norm_add_le (u • (a i τ - a₀ i τ) - u • (a i σ - a₀ i σ)) (a₀ i τ - a₀ i σ)
            have := norm_sub_le (u • (a i τ - a₀ i τ)) (u • (a i σ - a₀ i σ))
            have := (hu01 u hu _).trans_lt (hall i τ).1
            have := (hu01 u hu _).trans_lt (hall i σ).1
            have := (hδd i σ hσI τ hzI hz).2
            linarith [Real.pi_gt_three]
          rw [← hy] at hlt ⊢
          rw [eq_zero_of_norm_zsmul_deck_lt hlt, zero_smul]
        have hm' : m ≤ ‖D‖ := (hall i σ).2.2.2.1
        have hτσ : τ = σ := by
          rw [h0, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs] at hmvt
          by_contra hne
          have hp : 0 < |τ - σ| := abs_pos.2 (sub_ne_zero.2 hne)
          nlinarith
        exact ⟨z, by rw [← hτσ, hτ]; ring⟩
  have hΦ : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
      fun q : ℝ × ℝ × ℝ => cover (G q.1 k q.2) := fun k => hπ.1.comp (ContDiff.contMDiff (by
    simp only [G, fieldLift]
    exact ((((ha₀ k).comp (contDiff_fst.comp contDiff_snd)).add
      (contDiff_fst.smul (((ha k).sub (ha₀ k)).comp (contDiff_fst.comp contDiff_snd))))).add
      ((contDiff_snd.comp contDiff_snd).smul
        (((hv₀ k).comp (contDiff_fst.comp contDiff_snd)).add
          (contDiff_fst.smul (((hv k).sub (hv₀ k)).comp (contDiff_fst.comp contDiff_snd)))))))
  obtain ⟨w, hw, hfam⟩ := exists_pos_forall_isBandFamily_thinBand
    (Φ := fun u k p => cover (G u k p)) hΦ
    fun u hu => hπ.isBandGerm (hgerm u hu)
  have e0 : (fun k p => cover (G 0 k p)) = fun k p => cover (fieldLift (a₀ k) (v₀ k) p) := by
    funext k p
    simp [G]
  have e1 : (fun k p => cover (G 1 k p)) = fun k p => cover (fieldLift (a k) (v k) p) := by
    funext k p
    simp [G]
  have h₀ := hfam 0 (left_mem_Icc.2 zero_le_one) w hw le_rfl
  have h₁ := hfam 1 (right_mem_Icc.2 zero_le_one) w hw le_rfl
  simp only [e0, e1] at h₀ h₁
  refine ⟨w, hw, h₀, h₁, Quotient.sound ?_⟩
  refine OrientedFramedLink.isotopic_of_family h₀ h₁
    (F := fun u => thinBand w fun k p => cover (G u k p)) (fun k => ?_)
    (fun u hu => hfam u hu w hw le_rfl) (by simp only [e0]) (by simp only [e1])
  have h2 : (fun q : ℝ × ℝ × ℝ => thinBand w (fun k p => cover (G q.1 k p)) k q.2) =
      (fun q : ℝ × ℝ × ℝ => cover (G q.1 k q.2)) ∘
        fun q : ℝ × ℝ × ℝ => (q.1, widthAffine 0 w q.2) := by
    funext q
    rfl
  rw [h2]
  exact (hΦ k).comp
    (contDiff_fst.prodMk ((contDiff_widthAffine 0 w).comp contDiff_snd)).contMDiff

end Skein.SolidTorus
