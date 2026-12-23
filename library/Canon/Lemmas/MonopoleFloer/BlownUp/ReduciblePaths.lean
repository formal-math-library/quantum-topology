/-
Families of tame perturbations that separate reducible paths.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.Separation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.NearPair
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.ImaginaryEigenvalue
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.LineNorm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.ReducibleWaves
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.WaveFamily

/-!
# Separating reducible paths

The lift of a perturbation to the blow-up depends at a reducible pair on its values and on its
derivatives in the direction of the spinor.  Products of waves with quadratic functions have no
values at the reducible pairs, and their derivatives determine the second variation up to a real
multiple of `i φ`.  The waves then determine the first variation up to the velocity and gauge.

## Main result

* `MonopoleFloer.separatesReducible`: families with these perturbations separate the paths.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Real Topology
open Set Manifold MeasureTheory SeibergWitten FurtherProofs.MonopoleKnot Filter

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}

section Products

variable (he)
include he

/-- The second derivative of a product where one factor vanishes to first order. -/
private theorem fieldInner_fieldDerivative_mul {M N : Field Y → ℝ} {p r q : Field Y → Field Y}
    (hp : IsSmoothMap p) (hr : IsSmoothMap r) (hq : IsSmoothMap q) (hM : IsGradientOf e M p)
    (hN : IsGradientOf e N r) (hMN : IsGradientOf e (fun x => M x * N x) q) {x h k : Field Y}
    (hx : IsSmoothField x) (hh : IsSmoothField h) (hk : IsSmoothField k) (hN0 : N x = 0)
    (hr0 : r x = 0) :
    fieldInner e (fieldDerivative q ![h] x) k =
      M x * fieldInner e (fieldDerivative r ![h] x) k := by
  have h0 (k : Field Y) : fieldInner e (r x) k = 0 := by simp [hr0, fieldInner]
  have h1 (s : ℝ) : fieldInner e (q (x + s • h)) k =
      M (x + s • h) * fieldInner e (r (x + s • h)) k +
        N (x + s • h) * fieldInner e (p (x + s • h)) k := by
    have hs := isSmoothField_add_smul hx hh s
    have h2 := (hM _ k hs hk).mul (hN _ k hs hk)
    rw [zero_smul, add_zero] at h2
    exact (hMN _ k hs hk).unique (h2.congr_deriv (by ring))
  have h2 := ((hM x h hx hh).mul (hasDerivAt_fieldInner he hr hx hh hk)).add
    ((hN x h hx hh).mul (hasDerivAt_fieldInner he hp hx hh hk))
  simp only [zero_smul, add_zero, hN0, h0, mul_zero, zero_mul, zero_add] at h2
  exact (hasDerivAt_fieldInner he hq hx hh hk).unique
    (h2.congr_of_eventuallyEq (.of_forall fun s => h1 s))

/-- The scalar product with the form of one pair and the spinor of another. -/
private theorem fieldInner_mk {x y w : Field Y} (hx : IsSmoothField x) (hy : IsSmoothField y)
    (hw : IsSmoothField w) :
    fieldInner e (x.1, y.2) w = fieldInner e x (w.1, 0) + fieldInner e y (0, w.2) := by
  have h1 : IsSmoothField ((w.1, 0) : Field Y) := ⟨hw.1, contMDiff_const⟩
  have h2 : IsSmoothField ((0, w.2) : Field Y) := ⟨contMDiff_const, hw.2⟩
  rw [fieldInner, fieldInner, fieldInner, ← integral_add
    (integrable_frameVolume he (continuous_fieldInner hx h1))
    (integrable_frameVolume he (continuous_fieldInner hy h2))]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp [add_comm]

/-- The parts of a variation. -/
private theorem fieldNorm_le {w : Field Y} (hw : IsSmoothField w) :
    fieldNorm e 0 (w.1, 0) ≤ fieldNorm e 0 w ∧ fieldNorm e 0 (0, w.2) ≤ fieldNorm e 0 w := by
  have hn (x : Field Y) : 0 ≤ fieldNorm e 0 x := Real.sqrt_nonneg _
  have h1 : Continuous fun y => ∑ i, w.1 y i ^ 2 := continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp hw.1.continuous).pow 2
  have h2 : Continuous fun y => ‖w.2 y‖ ^ 2 := hw.2.continuous.norm.pow 2
  constructor <;> refine (sq_le_sq₀ (hn _) (hn _)).1 ?_ <;>
    rw [fieldNorm_zero_sq, fieldNorm_zero_sq]
  · exact integral_mono (integrable_frameVolume he (by simpa using h1))
      (integrable_frameVolume he (h2.add h1)) fun y => by simp
  · exact integral_mono (integrable_frameVolume he (by simpa using h2))
      (integrable_frameVolume he (h2.add h1)) fun y => by
        simpa using Finset.sum_nonneg fun i _ => sq_nonneg (w.1 y i)

end Products

variable [T2Space Y]

/-- The derivative of a tame perturbation in the direction of a spinor is orthogonal to the multiple
of this spinor by `i`. -/
private theorem fieldInner_fieldDerivative_smul {q : Field Y → Field Y} (hq : IsTame he u q)
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {a : Y → Fin 3 → ℝ}
    (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) {φ : Y → ℍ[ℝ]}
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) :
    fieldInner e (fieldDerivative q ![(0, φ)] (a, 0))
      (0, fun y => spinorSMul (direction he u y) Complex.I (φ y)) = 0 := by
  have hn := contMDiff_direction he u hu hu0
  have hI := contMDiff_spinorSMul hn (contMDiff_const (c := Complex.I)) hφ
  have hx : IsSmoothField ((a, 0) : Field Y) := ⟨ha, contMDiff_const⟩
  have hh : IsSmoothField ((0, φ) : Field Y) := ⟨contMDiff_const, hφ⟩
  refine (hasDerivAt_fieldInner he hq.smooth hx hh ⟨contMDiff_const, hI⟩).unique
    ((hasDerivAt_const 0 0).congr_of_eventuallyEq (.of_forall fun r => ?_))
  have hr := isSmoothField_add_smul hx hh r
  rcases eq_or_ne r 0 with rfl | hr0
  · simp [fieldInner, apply_snd_eq_zero hq hu0 hn ha]
  have h1 := fieldInner_gradient_orbitDirection (f := fun _ => 1) contMDiff_const hu hu0 hq hr
  rw [gradient_eq_add, fieldInner_add_left he (isSmoothField_gradient he hn hr)
    (isSmoothField_apply hq.smooth hr) (isSmoothField_orbitDirection contMDiff_const hn hr),
    fieldInner_gradient_zero_orbitDirection contMDiff_const hu hu0 hr, zero_add] at h1
  have h2 : orbitDirection he u ((a, 0) + r • ((0, φ) : Field Y)) (fun _ => 1) =
      r • ((0, fun y => spinorSMul (direction he u y) Complex.I (φ y)) : Field Y) := by
    refine Prod.ext (funext fun y => funext fun k => ?_) (funext fun y => ?_)
    · simp [orbitDirection, FrameHodge.frameDeriv_constant]
    · simp [orbitDirection, spinorSMul_smul]
  rw [h2, fieldInner_comm, fieldInner_smul_left, mul_eq_zero] at h1
  exact (fieldInner_comm _ _).trans (h1.resolve_left hr0)

/-- The derivatives of a tame perturbation along a path with limits are bounded. -/
private theorem exists_fieldNorm_fieldDerivative_le {q : Field Y → Field Y} (hq : IsTame he u q)
    {z : ℝ → Field Y} (hz : IsSmoothFamily z) {x y : Field Y} (hx : IsSmoothField x)
    (hy : IsSmoothField y) (hzx : TendsToField e atBot z x) (hzy : TendsToField e atTop z y) :
    ∃ C : ℝ, ∀ t h, IsSmoothField h →
      fieldNorm e 0 (fieldDerivative q ![h] (z t)) ≤ C * fieldNorm e 0 h := by
  have hzs := fun t => isSmoothField_slice hz t
  -- near a pair
  have h1 {x : Field Y} (hx : IsSmoothField x) {l : Filter ℝ} (hl : TendsToField e l z x) :
      ∃ C : ℝ, ∀ᶠ t in l, ∀ h, IsSmoothField h →
        fieldNorm e 0 (fieldDerivative q ![h] (z t)) ≤ C * fieldNorm e 0 h := by
    obtain ⟨ε, hε, C, hC⟩ := exists_le_of_extendsContinuously he hq.smooth
      (hq.derivative_sobolev 2 le_rfl 0 (Nat.zero_le _) 0) hx
    refine ⟨C, (((tendsToField_iff he hzs hx).1 hl 2).eventually_le_const hε).mono
      fun t ht h hh => ?_⟩
    have h2 := hC _ (hzs t) ht ![h] fun i => by
      fin_cases i
      exact hh
    rw [Fin.prod_univ_one] at h2
    exact h2.trans_eq (congrArg (C * ·) (pathNormNat_const 0 _))
  obtain ⟨C₁, h₁⟩ := h1 hx hzx
  obtain ⟨C₂, h₂⟩ := h1 hy hzy
  obtain ⟨A, hA⟩ := eventually_atBot.1 h₁
  obtain ⟨B, hB⟩ := eventually_atTop.1 h₂
  have hmax {C C' : ℝ} (hC : C ≤ C') {t : ℝ} {h : Field Y}
      (h1 : fieldNorm e 0 (fieldDerivative q ![h] (z t)) ≤ C * fieldNorm e 0 h) :
      fieldNorm e 0 (fieldDerivative q ![h] (z t)) ≤ C' * fieldNorm e 0 h :=
    h1.trans (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _))
  obtain ⟨C₃, h₃⟩ : ∃ C : ℝ, ∀ t ∈ Icc A B, ∀ h, IsSmoothField h →
      fieldNorm e 0 (fieldDerivative q ![h] (z t)) ≤ C * fieldNorm e 0 h := by
    refine isCompact_Icc.induction_on ⟨0, by simp⟩ (fun s t hst ⟨C, hC⟩ =>
      ⟨C, fun x hx => hC x (hst hx)⟩) (fun s t ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨max C C', ?_⟩) fun t _ => ?_
    · rintro x (hx | hx) h hh
      exacts [hmax (le_max_left _ _) (hC x hx h hh), hmax (le_max_right _ _) (hC' x hx h hh)]
    · have h2 : TendsToField e (𝓝[Icc A B] t) z (z t) :=
        (tendsToField_iff he hzs (hzs t)).2 fun k => by
          have h3 : IsSmoothFamily fun s => z s - z t := by
            have h4 := isSmoothFamily_const (P := ℝ) (hzs t)
            exact ⟨hz.1.sub h4.1, hz.2.sub h4.2⟩
          have h5 := ((continuous_fieldNorm_family he h3 k).tendsto t).mono_left
            (nhdsWithin_le_nhds (s := Icc A B))
          rwa [sub_self, fieldNorm_zero_field he] at h5
      obtain ⟨C, hC⟩ := h1 (hzs t) h2
      exact ⟨_, hC, C, fun s hs => hs⟩
  refine ⟨max C₁ (max C₂ C₃), fun t h hh => ?_⟩
  rcases le_total t A with ht | ht
  · exact hmax (le_max_left _ _) (hA t ht h hh)
  rcases le_total B t with ht' | ht'
  · exact hmax ((le_max_left _ _).trans (le_max_right _ _)) (hB t ht' h hh)
  · exact hmax ((le_max_right _ _).trans (le_max_right _ _)) (h₃ t ⟨ht, ht'⟩ h hh)

/-- **Families that separate reducible paths.**  The function `H` vanishes exactly on `C`, and the
functions `N k` are quadratic in the spinors at the reducible pairs.  The one-forms are separated if
the gradients `p i` of the waves belong to the family. -/
theorem separatesReducible [ConnectedSpace Y]
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    {C : Set (Field Y)}
    (hC : ∀ x ∈ C, IsSmoothField x ∧ ∀ g ∈ gaugeGroup Y, gaugeField he u g x ∈ C)
    {H : Field Y → ℝ} (hH : IsCosineFamily e fun _ : ℝ × ℝ => H)
    (hH0 : ∀ x, IsSmoothField x → (H x = 0 ↔ x ∈ C)) {N : ℕ → Field Y → ℝ}
    {q' : ℕ → Field Y → Field Y} (hq' : ∀ k, IsTame he u (q' k))
    (hN : ∀ k, IsGradientOf e (N k) (q' k)) (hN0 : ∀ k a, N k (a, 0) = 0)
    (hq'0 : ∀ k a, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a → q' k (a, 0) = 0)
    (hsep : ∀ (a : Y → Fin 3 → ℝ) (φ η : Y → ℍ[ℝ]), ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ η → φ ≠ 0 →
      (∀ k, fieldInner e (fieldDerivative (q' k) ![(0, φ)] (a, 0)) (0, η) = 0) →
        ∃ r : ℝ, η = fun y => r • spinorSMul (direction he u y) Complex.I (φ y))
    (P : PhaseAtlas e) (V : DenseCurve Y P.Test) {d : ℕ → ℝ × ℝ}
    (hd : Icc 0 1 ×ˢ Icc (-π) π ⊆ closure (range d)) {p : ℕ → Field Y → Field Y}
    (hp : ∀ i, IsTame he u (p i))
    (hM : ∀ i, IsGradientOf e (fun x => H x * H x * P.wave he u V (d i) x) (p i)) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : TameFamily he u E}
    (hMN : ∀ i k, ∃ ε, IsGradientOf e (fun x => H x * H x * P.wave he u V (d i) x * N k x)
      (Q.map ε)) : Q.SeparatesReducible C fun z w =>
        AreSpinorsTurned he u z w ∧ ((∀ i, ∃ ε, Q.map ε = p i) → AreFormsTangent he u z w) := by
  intro a b ha hb z w hz hw hz0 hzC hza hzb ⟨K, hK⟩ hinj himm hwi horth
  have hq (ε) : IsSmoothMap (Q.map ε) := (Q.isTame ε).smooth
  choose ε' hMN using hMN
  have hzs := fun t => isSmoothField_slice hz t
  have hws := fun t => isSmoothField_slice hw t
  obtain ⟨x, hx⟩ : ∃ x : ℝ → Field Y, x = fun t => ((z t).1, 0) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ → Field Y, c = fun t => ((w t).1, 0) := ⟨_, rfl⟩
  have hxs : IsSmoothFamily x := hx ▸ ⟨hz.1, contMDiff_const⟩
  have hcs : IsSmoothFamily c := hc ▸ ⟨hw.1, contMDiff_const⟩
  have hx0 (t : ℝ) : (x t).2 = 0 := by rw [hx]
  have hc0 (t : ℝ) : (c t).2 = 0 := by rw [hc]
  have hxC (t : ℝ) : H (x t) ≠ 0 := fun h => hzC t (by
    have h1 := (hH0 _ (isSmoothField_slice hxs t)).1 h
    rwa [hx] at h1)
  have hend {b : Y → Fin 3 → ℝ} (hb : (b, 0) ∈ C) (t : ℝ) (g) (hg : g ∈ gaugeGroup Y) :
      x t ≠ gaugeField he u g (b, 0) := fun h => hzC t (by
    rw [← congrFun hx t, h]
    exact (hC _ hb).2 g hg)
  have hinj' (t s : ℝ) (g) (hg : g ∈ gaugeGroup Y) (h : x s = gaugeField he u g (x t)) : s = t :=
    hinj s t g hg (by simpa only [hx] using h)
  have himm' (t : ℝ) (f : Y → ℝ) (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
      timeDeriv 1 x t ≠ orbitDirection he u (x t) f := fun h => himm t f hf (by
    subst hx
    have h1 := congrArg Prod.fst h
    exact h1)
  have hHc : Continuous fun t => H (x t) :=
    (hH.contDiff he (s := fun _ => 0) contDiff_const hxs).continuous
  -- the spinors
  have key (k : ℕ) (t : ℝ) : fieldInner e (fieldDerivative (q' k) ![(0, (z t).2)] (x t))
      (0, (w t).2) = 0 := by
    obtain ⟨q, hqk⟩ : ∃ q, q = q' k := ⟨_, rfl⟩
    have hqt : IsTame he u q := hqk ▸ hq' k
    have hφ : IsSmoothFamily fun t => ((0, (z t).2) : Field Y) := ⟨contMDiff_const, hz.2⟩
    have hη : IsSmoothFamily fun t => ((0, (w t).2) : Field Y) := ⟨contMDiff_const, hw.2⟩
    have hD : IsSmoothFamily fun t => fieldDerivative q ![(0, (z t).2)] (x t) := by
      have h1 (t : ℝ) : (![(0, (z t).2)] : Fin 1 → Field Y) = fun _ => (0, (z t).2) :=
        funext (Fin.forall_fin_one.2 rfl)
      simp only [h1]
      exact isSmoothFamily_fieldDerivative hqt.smooth (h := fun _ t => (0, (z t).2))
        (fun _ => hφ) hxs
    obtain ⟨m, hm⟩ : ∃ m : ℝ → ℝ, m = fun t => H (x t) * H (x t) *
        fieldInner e (fieldDerivative q ![(0, (z t).2)] (x t)) (0, (w t).2) := ⟨_, rfl⟩
    have hmc : Continuous m := hm ▸ (hHc.mul hHc).mul (contDiff_fieldInner he hD hη).continuous
    have hmi : Integrable m := by
      obtain ⟨B, hB⟩ := hH.exists_abs_le
      obtain ⟨D, hD'⟩ := exists_fieldNorm_fieldDerivative_le hqt hxs (hC _ ha).1 (hC _ hb).1
        (hx ▸ hza) (hx ▸ hzb)
      refine (hwi.const_mul (B * B * (|D| * K))).mono' hmc.aestronglyMeasurable
        (ae_of_all _ fun t => ?_)
      have hn (x : Field Y) : 0 ≤ fieldNorm e 0 x := Real.sqrt_nonneg _
      have h1 := hB 0 _ (isSmoothField_slice hxs t)
      have h2 : fieldNorm e 0 (fieldDerivative q ![(0, (z t).2)] (x t)) ≤ |D| * K :=
        (hD' t _ (isSmoothField_slice hφ t)).trans
          (mul_le_mul (le_abs_self D) (hK t) (hn _) (abs_nonneg D))
      have h3 := (abs_fieldInner_le he (isSmoothField_slice hD t) (isSmoothField_slice hη t)).trans
        (mul_le_mul h2 (fieldNorm_le he (hws t)).2 (hn _) ((hn _).trans h2))
      rw [hm, norm_mul, norm_mul, mul_assoc (B * B)]
      exact mul_le_mul (mul_le_mul h1 h1 (abs_nonneg _) ((abs_nonneg _).trans h1)) h3 (abs_nonneg _)
        (mul_self_nonneg B)
    have h1 (i : ℕ) (t : ℝ) : m t * P.wave he u V (d i) (x t) = fieldInner e
        ((Q.map (ε' i k) ((z t).1, 0)).1,
          (fieldDerivative (Q.map (ε' i k)) ![(0, (z t).2)] ((z t).1, 0)).2) (w t) := by
      have hxt := isSmoothField_slice hxs t
      have h1 : IsSmoothField ((0, (z t).2) : Field Y) := ⟨contMDiff_const, (hzs t).2⟩
      have h5 : IsSmoothField ((0, (w t).2) : Field Y) := ⟨contMDiff_const, (hws t).2⟩
      have h2 : N k (x t) = 0 := by rw [hx, hN0]
      have h3 : q (x t) = 0 := by rw [hx, hqk, hq'0 _ _ (hzs t).1]
      rw [show ((z t).1, (0 : Y → ℍ[ℝ])) = x t by rw [hx], fieldInner_mk he
        (isSmoothField_apply (hq _) hxt) (isSmoothField_fieldDerivative (hq _) hxt h1) (hws t),
        fieldInner_fieldDerivative_mul he (hp i).smooth hqt.smooth (hq _) (hM i) (hqk ▸ hN k)
          (hMN i k) hxt h1 h5 h2 h3, hm]
      have h4 := (hMN i k (x t) ((w t).1, 0) hxt ⟨(hws t).1, contMDiff_const⟩).unique
        ((hasDerivAt_const 0 0).congr_of_eventuallyEq (.of_forall fun r => by
          simp [hx, hN0]))
      rw [h4]
      ring
    have h1 := P.eq_zero_of_integral_mul_wave he V ⟨hu, hu0⟩ hd hxs hx0 (hC _ ha).1
      (hC _ hb).1 (hx ▸ hza) (hx ▸ hzb) (hinj' t) (himm' t) (fun g hg => ⟨hend ha t g hg,
        hend hb t g hg⟩) hmc hmi fun i => (integral_congr_ae (ae_of_all _ (h1 i))).trans (horth _)
    rw [hm, mul_eq_zero] at h1
    exact hqk ▸ h1.resolve_left (mul_self_ne_zero.2 (hxC t))
  obtain ⟨l, hl⟩ : ∃ l : ℝ → ℝ, ∀ t, (w t).2 =
      fun y => l t • spinorSMul (direction he u y) Complex.I ((z t).2 y) := by
    choose l hl using fun t => hsep (z t).1 (z t).2 (w t).2 (hzs t).1 (hzs t).2 (hws t).2 (hz0 t)
      fun k => by simpa only [hx] using key k t
    exact ⟨l, hl⟩
  refine ⟨fun t => ⟨l t, hl t⟩, fun hpQ t => ?_⟩
  -- the forms
  choose ε hε using hpQ
  have hHH := hH.mul he hH
  obtain ⟨m, hm⟩ : ∃ m : ℝ → ℝ, m = fun t => deriv (fun a : ℝ =>
    H (x t + a • c t) * H (x t + a • c t)) 0 := ⟨_, rfl⟩
  have hmc : Continuous m := hm ▸ (hHH.continuous_deriv he hxs hcs).comp
    (Continuous.prodMk_left (0 : ℝ))
  have hn (x : Field Y) : 0 ≤ fieldNorm e 0 x := Real.sqrt_nonneg _
  have hcw (t : ℝ) : fieldNorm e 0 (c t) ≤ fieldNorm e 0 (w t) := hc ▸ (fieldNorm_le he (hws t)).1
  have hmi : Integrable m := by
    obtain ⟨D, hD⟩ := hHH.exists_abs_deriv_le he (isCompact_singleton (x := 0))
    refine (hwi.const_mul |D|).mono' hmc.aestronglyMeasurable (ae_of_all _ fun t => ?_)
    have h1 := hD 0 rfl _ _ (isSmoothField_slice hxs t) (isSmoothField_slice hcs t)
    simp only [hx0, Pi.zero_apply, norm_zero, zero_pow two_ne_zero, integral_zero, Real.sqrt_zero,
      zero_add, mul_one] at h1
    rw [hm]
    exact h1.trans (mul_le_mul (le_abs_self D) (hcw t) (hn _) (abs_nonneg D))
  have hκi : Integrable fun t => H (x t) * H (x t) * fieldNorm e 0 (c t) := by
    obtain ⟨B, hB⟩ := hHH.exists_abs_le
    refine (hwi.const_mul B).mono' ((hHc.mul hHc).mul
      (continuous_fieldNorm_family he hcs 0)).aestronglyMeasurable (ae_of_all _ fun t => ?_)
    have h1 := hB 0 _ (isSmoothField_slice hxs t)
    rw [norm_mul, Real.norm_of_nonneg (hn _)]
    exact mul_le_mul h1 (hcw t) (hn _) ((abs_nonneg _).trans h1)
  have h1 (i : ℕ) (t : ℝ) : m t * P.wave he u V (d i) (x t) + H (x t) * H (x t) *
      deriv (fun a : ℝ => P.wave he u V (d i) (x t + a • c t)) 0 = fieldInner e
        ((Q.map (ε i) ((z t).1, 0)).1,
          (fieldDerivative (Q.map (ε i)) ![(0, (z t).2)] ((z t).1, 0)).2) (w t) := by
    have hxt := isSmoothField_slice hxs t
    have hct := isSmoothField_slice hcs t
    have h1 : IsSmoothField ((0, (z t).2) : Field Y) := ⟨contMDiff_const, (hzs t).2⟩
    have h2 := fieldInner_fieldDerivative_smul (Q.isTame (ε i)) hu hu0
      (hzs t).1 (hzs t).2
    have h3 : ((0, (w t).2) : Field Y) =
        l t • (0, fun y => spinorSMul (direction he u y) Complex.I ((z t).2 y)) := by
      rw [hl, Prod.smul_mk, smul_zero]
      rfl
    have h4 := (hHH.contDiff he (s := fun _ => 0) contDiff_const
      (isSmoothFamily_add_smul hxt hct)).differentiable (by simp) 0
    have h5 := ((P.isCosineFamily_wave he ⟨hu, hu0⟩ V).contDiff he (s := fun _ => d i)
      contDiff_const (isSmoothFamily_add_smul hxt hct)).differentiable (by simp) 0
    have h6 := (hM i (x t) (c t) hxt hct).unique (h4.hasDerivAt.mul h5.hasDerivAt)
    rw [← hε] at h6
    have h7 : ((z t).1, (0 : Y → ℍ[ℝ])) = x t := by rw [hx]
    have h8 : ((w t).1, (0 : Y → ℍ[ℝ])) = c t := by rw [hc]
    rw [h7] at h2
    rw [h7, fieldInner_mk he (isSmoothField_apply (hq _) hxt) (isSmoothField_fieldDerivative
      (hq _) hxt h1) (hws t), h3, fieldInner_comm _ (_ • _), fieldInner_smul_left,
      fieldInner_comm _ (fieldDerivative _ _ _), h2, mul_zero, add_zero, h8, h6, hm]
    simp
  obtain ⟨r, f, hf, h⟩ := P.exists_eq_timeDeriv_add_of_reducible he V ⟨hu, hu0⟩ hd hxs hx0
    (hC _ ha).1 (hC _ hb).1 (hx ▸ hza) (hx ▸ hzb) (hinj' t) (himm' t) (fun g hg => ⟨hend ha t g hg,
      hend hb t g hg⟩) hcs hc0 hmc hmi (hHc.mul hHc) hκi
        (fun i => (integral_congr_ae (ae_of_all _ (h1 i))).trans (horth _))
          (mul_self_ne_zero.2 (hxC t))
  refine ⟨r, f, hf, ?_⟩
  subst hx hc
  exact congrArg Prod.fst h

end MonopoleFloer
