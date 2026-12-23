/-
Curves leaving a point of the plane in distinct directions form a fan.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Surface.GraphFaces
import Canon.Lemmas.Surface.PolarAngle
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Straightening curves with distinct directions

Continuously differentiable curves that leave the origin of the plane with non-zero velocities of
distinct directions meet every small circle once each, at angles that are continuous in the radius
and keep their cyclic order. The map that is linear in the angle between consecutive ones, on each
circle, carries a star of rays onto their union.

## Main results

* `Surface.exists_radial`: a curve parametrised by its distance from the origin.
* `Surface.exists_fan_of_curves`: the fan.
-/

open Set Function Topology Filter Metric
open scoped Real

noncomputable section

namespace Surface

/-- Two continuous maps of a compact space onto Hausdorff spaces with the same fibres differ by a
homeomorphism. -/
private theorem exists_homeomorph_of_fibres_eq {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] [CompactSpace X] [T2Space Y] [T2Space Z]
    {f : C(X, Y)} {g : C(X, Z)} (hf : Surjective f) (hg : Surjective g)
    (h : ∀ x x', f x = f x' ↔ g x = g x') :
    ∃ e : Y ≃ₜ Z, ∀ x, e (f x) = g x := by
  have : CompactSpace Y := hf.compactSpace f.continuous
  let e : Y → Z := fun y => g (surjInv hf y)
  have he : ∀ x, e (f x) = g x := fun x => (h _ _).1 (surjInv_eq hf _)
  have hc : Continuous e :=
    (f.continuous.isClosedMap.isQuotientMap f.continuous hf).continuous_iff.2
      (by rw [show e ∘ f = g from funext he]; exact g.continuous)
  have hb : Bijective e :=
    ⟨fun y y' hy => by
      rw [← surjInv_eq hf y, ← surjInv_eq hf y']
      exact (h _ _).2 hy,
    fun z => by
      obtain ⟨x, rfl⟩ := hg z
      exact ⟨f x, he x⟩⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective e hb) hc, he⟩

/-- A curve leaving the origin with non-zero velocity, parametrised by the distance from it. -/
theorem exists_radial {β : ℝ → ℂ} (hβ : ContDiff ℝ 1 β) (h0 : β 0 = 0) (hv : deriv β 0 ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ ρ : ℝ) (u : C(ℝ, ℂ)), 0 < δ ∧ δ ≤ ε ∧ 0 < ρ ∧ u 0 = ‖deriv β 0‖⁻¹ • deriv β 0 ∧
      (∀ r, ‖u r‖ = 1) ∧
      ∀ r, 0 < r → r ≤ ρ → ∀ z, (‖z‖ = r ∧ ∃ s ∈ Icc 0 δ, β s = z) ↔ z = (r : ℂ) * u r := by
  set q : ℝ → ℂ := dslope β 0
  have hd : Differentiable ℝ β := hβ.differentiable one_ne_zero
  have hqc : Continuous q := continuous_iff_continuousAt.2 fun s => by
    rcases eq_or_ne s 0 with rfl | hs
    · exact continuousAt_dslope_same.2 (hd 0)
    · exact (continuousAt_dslope_of_ne hs).2 (hd s).continuousAt
  have hq0 : q 0 = deriv β 0 := dslope_same β 0
  have hq : ∀ s, β s = (s : ℂ) * q s := fun s => by
    have := sub_smul_dslope β 0 s
    simp only [sub_zero, h0, Complex.real_smul] at this
    exact this.symm
  -- near the origin the distance grows
  have hpos : 0 < ((starRingEnd ℂ) (q 0) * deriv β 0).re := by
    rw [hq0, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    exact Complex.normSq_pos.2 hv
  obtain ⟨δ₀, hδ₀, hnear⟩ := Metric.eventually_nhds_iff.1
    ((((Complex.continuous_conj.comp hqc).mul (hβ.continuous_deriv le_rfl)).continuousAt
      (x := (0 : ℝ))).eventually ((Complex.continuous_re.tendsto _).eventually (lt_mem_nhds hpos))
      |>.and (hqc.continuousAt.eventually (isOpen_compl_singleton.mem_nhds (hq0 ▸ hv : q 0 ≠ 0))))
  set δ := min (δ₀ / 2) ε
  have hδ : 0 < δ := lt_min (half_pos hδ₀) hε
  have hin : ∀ s ∈ Icc 0 δ, 0 < ((starRingEnd ℂ) (q s) * deriv β s).re ∧ q s ≠ 0 := fun s hs =>
    hnear (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      linarith [hs.2, min_le_left (δ₀ / 2) ε])
  set φ : ℝ → ℝ := fun s => ‖β s‖
  have hφc : Continuous φ := hβ.continuous.norm
  have hmono : StrictMonoOn φ (Icc 0 δ) := by
    have h2 : StrictMonoOn (fun s => ‖β s‖ ^ 2) (Icc 0 δ) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 δ) (hφc.pow 2).continuousOn fun s hs => by
        rw [interior_Icc] at hs
        rw [((hd s).hasDerivAt.norm_sq).deriv]
        have h := (hin s (Ioo_subset_Icc_self hs)).1
        rw [Complex.inner, hq s]
        simp only [map_mul, Complex.conj_ofReal]
        rw [show deriv β s * ((s : ℂ) * (starRingEnd ℂ) (q s)) =
          (s : ℂ) * ((starRingEnd ℂ) (q s) * deriv β s) by ring, Complex.re_ofReal_mul]
        exact mul_pos two_pos (mul_pos hs.1 h)
    exact fun a ha b hb hab => lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (h2 ha hb hab)
  set ρ := φ δ
  have hφ0 : φ 0 = 0 := by simp [φ, h0]
  have hρ : 0 < ρ := hφ0 ▸ hmono (left_mem_Icc.2 hδ.le) (right_mem_Icc.2 hδ.le) hδ
  have hmaps : ∀ s ∈ Icc 0 δ, φ s ∈ Icc 0 ρ := fun s hs =>
    ⟨norm_nonneg _, hmono.monotoneOn hs (right_mem_Icc.2 hδ.le) hs.2⟩
  let Φ : C(Icc (0 : ℝ) δ, Icc (0 : ℝ) ρ) :=
    ⟨fun s => ⟨φ s, hmaps s s.2⟩, (hφc.comp continuous_subtype_val).subtype_mk _⟩
  have hΦ : Bijective Φ := ⟨fun a b hab => Subtype.ext
    (hmono.injOn a.2 b.2 (congrArg Subtype.val hab)), fun r => by
      obtain ⟨s, hs, hsr⟩ := intermediate_value_Icc hδ.le hφc.continuousOn
        (show (r : ℝ) ∈ Icc (φ 0) (φ δ) by rw [hφ0]; exact r.2)
      exact ⟨⟨s, hs⟩, Subtype.ext hsr⟩⟩
  let h := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Φ hΦ) Φ.continuous
  let u : C(ℝ, ℂ) := ⟨IccExtend hρ.le fun r => q (h.symm r) / (‖q (h.symm r)‖ : ℂ), by
    refine continuous_IccExtend_iff.2
      ((hqc.comp (continuous_subtype_val.comp h.symm.continuous)).div
      (Complex.continuous_ofReal.comp (hqc.comp (continuous_subtype_val.comp
        h.symm.continuous)).norm) fun r => ?_)
    simpa using (hin _ (h.symm r).2).2⟩
  refine ⟨δ, ρ, u, hδ, min_le_right _ _, hρ, ?_, fun r => ?_, fun r hr hrρ z => ?_⟩
  · have h00 : h.symm ⟨0, left_mem_Icc.2 hρ.le⟩ = ⟨0, left_mem_Icc.2 hδ.le⟩ :=
      h.symm_apply_eq.2 (Subtype.ext hφ0.symm)
    simp only [u, ContinuousMap.coe_mk]
    rw [IccExtend_of_mem _ _ (left_mem_Icc.2 hρ.le), h00, hq0, Complex.real_smul,
      Complex.ofReal_inv, div_eq_inv_mul]
  · simp only [u, ContinuousMap.coe_mk, IccExtend_apply, norm_div, Complex.norm_real, norm_norm]
    exact div_self (norm_ne_zero_iff.2 (hin _ (h.symm _).2).2)
  · set s := h.symm ⟨r, hr.le, hrρ⟩
    have hs : φ s = r := congrArg Subtype.val (h.apply_symm_apply ⟨r, hr.le, hrρ⟩)
    have hzs : β s = (r : ℂ) * u r := by
      have hu : u r = q s / (‖q s‖ : ℂ) := by
        simp only [u, ContinuousMap.coe_mk]
        exact IccExtend_of_mem _ _ ⟨hr.le, hrρ⟩
      have hn : (s : ℝ) * ‖q s‖ = r := by
        rw [← hs]
        show (s : ℝ) * ‖q s‖ = ‖β s‖
        rw [hq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg s.2.1]
      rw [hu, hq, ← hn, Complex.ofReal_mul]
      field_simp [norm_ne_zero_iff.2 (hin _ s.2).2]
    refine ⟨fun ⟨hz, t, ht, htz⟩ => ?_, fun hz => ⟨?_, s, s.2, hzs.trans hz.symm⟩⟩
    · obtain rfl : t = s := hmono.injOn ht s.2 (by rw [hs, ← hz, ← htz])
      rw [← htz, hzs]
    · rw [hz, ← hzs]
      exact hs

variable {ρ : ℝ} {k : ℕ} {g : ℝ → ℝ → ℝ}

/-- **A fan of curves**: in a set that near the origin consists of curves leaving it in distinct
directions there is, in every neighbourhood, a plane in which it is a star. -/
theorem exists_fan_of_curves (hk : 2 ≤ k) {G : Set ℂ} {ε : ℝ} (hε : 0 < ε)
    (β : Fin k → ℝ → ℂ) (hβ : ∀ i, ContDiff ℝ 1 (β i)) (h0 : ∀ i, β i 0 = 0)
    (hv : ∀ i, deriv (β i) 0 ≠ 0)
    (hdir : ∀ i i', ∀ r : ℝ, 0 < r → deriv (β i) 0 = r • deriv (β i') 0 → i = i')
    (hne : ∀ i, ∀ s ∈ Ioc 0 ε, β i s ≠ 0)
    (hG : ∀ᶠ z in 𝓝 0, z ∈ G ↔ ∃ i, ∃ s ∈ Icc 0 ε, β i s = z) {U : Set ℂ} (hU : U ∈ 𝓝 0) :
    ∃ e : ℂ → ℂ, IsOpenEmbedding e ∧ e 0 = 0 ∧ range e ⊆ U ∧ ∀ z, e z ∈ G ↔ z ∈ star k := by
  classical
  choose δ ρ₁ u hδ hδε hρ₁ hu0 hu1 hu using fun i => exists_radial (hβ i) (h0 i) (hv i) hε
  -- the directions in order
  set a : Fin k → ℝ := fun i => (u i 0).arg
  have hainj : Injective a := fun i i' he => by
    have hui : u i 0 = u i' 0 := Complex.ext_norm_arg (by simp [hu1]) he
    rw [hu0, hu0] at hui
    refine hdir i i' (‖deriv (β i) 0‖ / ‖deriv (β i') 0‖)
      (div_pos (norm_pos_iff.2 (hv i)) (norm_pos_iff.2 (hv i'))) ?_
    rw [div_eq_mul_inv, mul_smul, ← hui, smul_inv_smul₀ (norm_ne_zero_iff.2 (hv i))]
  set π' : Equiv.Perm (Fin k) := Tuple.sort a
  have hord : ∀ i i' : Fin k, i < i' → a (π' i) < a (π' i') := fun i i' hii =>
    lt_of_le_of_ne (Tuple.monotone_sort a hii.le) fun he => hii.ne (π'.injective (hainj he))
  have hk0 : 0 < k := by omega
  let ang : Fin k → ℝ → ℝ := fun i r => a i + (u i r / u i 0).arg
  have hu0ne : ∀ i, u i 0 ≠ 0 := fun i h => by simpa [h] using hu1 i 0
  have hang0 : ∀ i, ang i 0 = a i := fun i => by simp [ang, div_self (hu0ne i)]
  have hexp : ∀ i r, Complex.exp (ang i r * Complex.I) = u i r := fun i r => by
    have e1 : Complex.exp (a i * Complex.I) = u i 0 := by
      simpa [hu1, a] using Complex.norm_mul_exp_arg_mul_I (u i 0)
    have e2 : Complex.exp ((u i r / u i 0).arg * Complex.I) = u i r / u i 0 := by
      simpa [hu1] using Complex.norm_mul_exp_arg_mul_I (u i r / u i 0)
    simp only [ang, Complex.ofReal_add, add_mul, Complex.exp_add, e1, e2]
    exact mul_div_cancel₀ _ (hu0ne i)
  let θ : ℕ → ℝ → ℝ := fun j r =>
    if hj : j < k then ang (π' ⟨j, hj⟩) r else ang (π' ⟨0, hk0⟩) r + 2 * π
  have hθc : ∀ j, ∀ᶠ r in 𝓝 0, ContinuousAt (θ j) r := fun j => by
    have : ∀ i, ∀ᶠ r in 𝓝 0, ContinuousAt (ang i) r := fun i => by
      have hs : ∀ᶠ r in 𝓝 0, u i r / u i 0 ∈ Complex.slitPlane :=
        ((u i).continuous.div_const _).continuousAt.preimage_mem_nhds
          (Complex.isOpen_slitPlane.mem_nhds (by simp [div_self (hu0ne i), Complex.slitPlane]))
      filter_upwards [hs] with r hr
      exact continuousAt_const.add (ContinuousAt.comp (f := fun r => u i r / u i 0)
        (Complex.continuousAt_arg hr) ((u i).continuous.div_const _).continuousAt)
    by_cases hj : j < k
    · simpa [θ, hj] using this (π' ⟨j, hj⟩)
    · filter_upwards [this (π' ⟨0, hk0⟩)] with r hr
      simpa [θ, hj] using hr.add_const (2 * π)
  have hθ0 : ∀ j < k, θ j 0 < θ (j + 1) 0 := fun j hj => by
    by_cases hj' : j + 1 < k
    · simpa [θ, hj, hj', hang0] using hord ⟨j, hj⟩ ⟨j + 1, hj'⟩ (by simp)
    · simp only [θ, hj, hj', hang0, dite_true, dite_false, a]
      linarith [Complex.arg_le_pi (u (π' ⟨j, hj⟩) 0), Complex.neg_pi_lt_arg (u (π' ⟨0, hk0⟩) 0)]
  -- a small radius
  have hrest : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ i, ∀ s ∈ Icc (δ i) ε, β i s ≠ z := by
    refine eventually_all.2 fun i => ?_
    refine ((isCompact_Icc.image (hβ i).continuous).isClosed.isOpen_compl.eventually_mem
      (fun ⟨s, hs, hs'⟩ => hne i s ⟨(hδ i).trans_le hs.1, hs.2⟩ hs')).mono
      fun z hz s hs he => hz ⟨s, hs, he⟩
  obtain ⟨ρa, hρa, hballz⟩ := Metric.eventually_nhds_iff.1 ((hG.and hrest).and hU)
  obtain ⟨ρb, hρb, hballr⟩ := Metric.eventually_nhds_iff.1
    (((Finset.range (k + 1)).eventually_all.2 fun j _ => hθc j).and
      ((Finset.range k).eventually_all.2 fun j hj =>
        (hθc j).self_of_nhds.eventually_lt (hθc (j + 1)).self_of_nhds
          (hθ0 j (Finset.mem_range.1 hj))))
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin k)) ρ₁
    ⟨⟨0, hk0⟩, Finset.mem_univ _⟩
  set R := min (min (ρa / 2) (ρb / 2)) (ρ₁ i₀)
  have hR : 0 < R := lt_min (lt_min (half_pos hρa) (half_pos hρb)) (hρ₁ i₀)
  have hRr : ∀ r ∈ Icc 0 R, dist r 0 < ρb := fun r hr => by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
    linarith [hr.2, min_le_left (min (ρa / 2) (ρb / 2)) (ρ₁ i₀), min_le_right (ρa / 2) (ρb / 2)]
  -- the two polar coordinates
  let lin : ℝ → ℝ → ℝ := fun _ x => 2 * π * x / k
  have hlin : ∀ r ∈ Icc 0 R, StrictMonoOn (lin r) (Icc 0 k) := fun r _ x _ y _ hxy => by
    have : (0 : ℝ) < k := by exact_mod_cast hk0
    simp only [lin]
    gcongr
  have hlinturn : ∀ r ∈ Icc 0 R, lin r k = lin r 0 + 2 * π := fun r _ => by
    have : (k : ℝ) ≠ 0 := by exact_mod_cast hk0.ne'
    simp only [lin]
    field_simp
    ring
  let T : ℝ → ℝ → ℝ := fun r x => interpolate (fun j => θ j r) k x
  have hTmono : ∀ r ∈ Icc 0 R, StrictMonoOn (T r) (Icc 0 k) := fun r hr =>
    strictMonoOn_interpolate fun j hj => (hballr (hRr r hr)).2 j (Finset.mem_range.2 hj)
  have hTval : ∀ r, ∀ j ≤ k, T r j = θ j r := fun r j hj =>
    interpolate_natCast (fun j => θ j r) hj
  have hTturn : ∀ r ∈ Icc 0 R, T r k = T r 0 + 2 * π := fun r _ => by
    have h1 := hTval r k le_rfl
    have h2 := hTval r 0 k.zero_le
    rw [Nat.cast_zero] at h2
    rw [h1, h2]
    simp [θ, hk0]
  have hTc : ∀ r, Continuous (T r) := fun r =>
    continuous_interpolate (fun _ => continuous_const) continuous_id
  have hball : ∀ r : Icc (0 : ℝ) R, ∀ x, circleMap 0 r x ∈ closedBall (0 : ℂ) R := fun r x => by
    simp [norm_circleMap_zero, abs_of_nonneg r.2.1, r.2.2]
  let P : C((↥(Icc (0 : ℝ) R) × ↥(Icc (0 : ℝ) k)), closedBall (0 : ℂ) R) :=
    ⟨fun p => ⟨circleMap 0 p.1 (lin p.1 p.2), hball p.1 _⟩, by
      simp only [circleMap, lin]
      fun_prop⟩
  have hTcont : Continuous fun p : (↥(Icc (0 : ℝ) R) × ↥(Icc (0 : ℝ) k)) => T p.1 p.2 := by
    -- the angles are continuous up to the radius
    have hb : ∀ j ≤ k, Continuous fun r : Icc (0 : ℝ) R => θ j r := fun j hj =>
      continuous_iff_continuousAt.2 fun r =>
        ((hballr (hRr r r.2)).1 j (Finset.mem_range.2 (Nat.lt_succ_of_le hj))).comp
          continuous_subtype_val.continuousAt
    have := continuous_interpolate (X := (↥(Icc (0 : ℝ) R) × ↥(Icc (0 : ℝ) k))) (k := k)
      (a := fun j p => if j ≤ k then θ j p.1 else 0) (x := fun p => (p.2 : ℝ)) (fun j => by
        by_cases hj : j ≤ k
        · simp only [hj, if_true]
          exact (hb j hj).comp continuous_fst
        · simpa [hj] using continuous_const) (continuous_subtype_val.comp continuous_snd)
    refine this.congr fun p => ?_
    simp only [T, interpolate, Nat.zero_le, if_true]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j hj => ?_)
    rw [if_pos (Nat.succ_le_of_lt (Finset.mem_range.1 hj)), if_pos (Finset.mem_range.1 hj).le]
  let Q : C((↥(Icc (0 : ℝ) R) × ↥(Icc (0 : ℝ) k)), closedBall (0 : ℂ) R) :=
    ⟨fun p => ⟨circleMap 0 p.1 (T p.1 p.2), hball p.1 _⟩, by
      exact Continuous.subtype_mk (continuous_const.add ((Complex.continuous_ofReal.comp
        (continuous_subtype_val.comp continuous_fst)).mul (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp hTcont).mul continuous_const)))) _⟩
  have hsurj : ∀ (g : ℝ → ℝ → ℝ), (∀ r ∈ Icc 0 R, ContinuousOn (g r) (Icc 0 k)) →
      (∀ r ∈ Icc 0 R, g r k = g r 0 + 2 * π) → ∀ z : closedBall (0 : ℂ) R,
      ∃ p : (↥(Icc (0 : ℝ) R) × ↥(Icc (0 : ℝ) k)), circleMap 0 p.1 (g p.1 p.2) = (z : ℂ) :=
      fun g hc ht z => by
    have hzR : ‖(z : ℂ)‖ ≤ R := mem_closedBall_zero_iff.1 z.2
    obtain ⟨x, hx, he⟩ := exists_polarAngle_eq hc ht hzR
    exact ⟨(⟨_, norm_nonneg _, hzR⟩, ⟨x, hx⟩), he⟩
  obtain ⟨E, hE⟩ := exists_homeomorph_of_fibres_eq (f := P) (g := Q)
    (fun z => (hsurj lin (fun r _ => by simp only [lin]; fun_prop) hlinturn z).imp
      fun p hp => Subtype.ext hp)
    (fun z => (hsurj T (fun r _ => (hTc r).continuousOn) hTturn z).imp fun p hp => Subtype.ext hp)
    fun p p' => by
      rw [Subtype.ext_iff, Subtype.ext_iff]
      show circleMap 0 (p.1 : ℝ) _ = circleMap 0 (p'.1 : ℝ) _ ↔
        circleMap 0 (p.1 : ℝ) _ = circleMap 0 (p'.1 : ℝ) _
      rw [polar_eq_iff hlin hlinturn p.1.2 p'.1.2 p.2.2 p'.2.2,
        polar_eq_iff hTmono hTturn p.1.2 p'.1.2 p.2.2 p'.2.2]
  -- the curves on a circle
  have hmemG : ∀ z : ℂ, ‖z‖ ≤ R → z ≠ 0 → (z ∈ G ↔ ∃ i, z = (‖z‖ : ℂ) * u i ‖z‖) := by
    intro z hzR hz0
    have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz0
    have hz : dist z 0 < ρa := by
      rw [dist_zero_right]
      linarith [min_le_left (min (ρa / 2) (ρb / 2)) (ρ₁ i₀), min_le_left (ρa / 2) (ρb / 2)]
    obtain ⟨⟨hzG, hzrest⟩, -⟩ := hballz hz
    have hzi : ∀ i, ‖z‖ ≤ ρ₁ i := fun i =>
      hzR.trans ((min_le_right _ _).trans (hi₀ i (Finset.mem_univ i)))
    rw [hzG]
    refine exists_congr fun i => ⟨fun ⟨s, hs, hsz⟩ => (hu i _ hzn (hzi i) z).1
      ⟨rfl, s, ⟨hs.1, not_lt.1 fun hlt => hzrest i s ⟨hlt.le, hs.2⟩ hsz⟩, hsz⟩, fun he => ?_⟩
    obtain ⟨-, s, hs, hsz⟩ := (hu i _ hzn (hzi i) z).2 he
    exact ⟨s, ⟨hs.1, hs.2.trans (hδε i)⟩, hsz⟩
  have h0G : (0 : ℂ) ∈ G :=
    (hballz (by simpa using hρa)).1.1.2 ⟨⟨0, hk0⟩, 0, left_mem_Icc.2 hε.le, h0 _⟩
  have hnormP : ∀ p : (↥(Icc (0 : ℝ) R) × ↥(Icc (0 : ℝ) k)), ‖(P p : ℂ)‖ = (p.1 : ℝ) := fun p => by
    show ‖circleMap 0 (p.1 : ℝ) _‖ = _
    rw [norm_circleMap_zero, abs_of_nonneg p.1.2.1]
  have hnormQ : ∀ p : (↥(Icc (0 : ℝ) R) × ↥(Icc (0 : ℝ) k)), ‖(Q p : ℂ)‖ = (p.1 : ℝ) := fun p => by
    show ‖circleMap 0 (p.1 : ℝ) _‖ = _
    rw [norm_circleMap_zero, abs_of_nonneg p.1.2.1]
  have hEnorm : ∀ z, ‖(E z : ℂ)‖ = ‖(z : ℂ)‖ := fun z => by
    obtain ⟨p, hp⟩ := hsurj lin (fun r _ => by simp only [lin]; fun_prop) hlinturn z
    obtain rfl : P p = z := Subtype.ext hp
    rw [hE, hnormP, hnormQ]
  have hEG : ∀ z, ((E z : ℂ) ∈ G ↔ (z : ℂ) ∈ star k) := by
    intro z
    rcases eq_or_ne (z : ℂ) 0 with hz0 | hz0
    · have : (E z : ℂ) = 0 := norm_eq_zero.1 (by rw [hEnorm, hz0, norm_zero])
      rw [hz0, this]
      exact ⟨fun _ => zero_mem_star (by omega), fun _ => h0G⟩
    have hzR : ‖(z : ℂ)‖ ∈ Icc 0 R := ⟨norm_nonneg _, mem_closedBall_zero_iff.1 z.2⟩
    have hne' : (E z : ℂ) ≠ 0 := by
      rw [← norm_pos_iff, hEnorm]
      exact norm_pos_iff.2 hz0
    rw [hmemG _ ((hEnorm z).trans_le hzR.2) hne', hEnorm]
    have hPj : ∀ (j : ℕ) (hj : j < k),
        (P (⟨_, hzR⟩, ⟨j, j.cast_nonneg, Nat.cast_le.2 hj.le⟩) : ℂ) =
          (‖(z : ℂ)‖ : ℂ) * Complex.exp (((2 * π * j / k : ℝ) : ℂ) * Complex.I) ∧
        (Q (⟨_, hzR⟩, ⟨j, j.cast_nonneg, Nat.cast_le.2 hj.le⟩) : ℂ) =
          (‖(z : ℂ)‖ : ℂ) * u (π' ⟨j, hj⟩) ‖(z : ℂ)‖ := fun j hj => by
      constructor
      · show circleMap 0 _ _ = _
        simp [circleMap, lin]
      · show circleMap 0 _ (T _ _) = _
        rw [hTval _ j hj.le, circleMap, zero_add]
        simp only [θ, hj, dite_true, hexp]
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨⟨j, hj⟩, rfl⟩ := π'.surjective i
      obtain ⟨e1, e2⟩ := hPj j hj
      rw [← e2, ← hE] at hi
      rw [← E.injective (Subtype.ext hi.symm), e1]
      have hz : (0 : ℝ) ≤ ‖(z : ℂ)‖ ^ k := by positivity
      simp only [star, mem_ofPred_eq, mul_pow, ← Complex.exp_nat_mul]
      rw [show (k : ℂ) * (((2 * π * j / k : ℝ) : ℂ) * Complex.I) =
        (j : ℂ) * (2 * π * Complex.I) by
          have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
          push_cast
          field_simp, Complex.exp_nat_mul_two_pi_mul_I,
        mul_one, ← Complex.ofReal_pow]
      exact ⟨Complex.ofReal_im _, hz⟩
    · intro hs
      obtain ⟨w, x, hw, hw1, hx, hzw⟩ := exists_ray hs hz0
      obtain ⟨j, hj, rfl⟩ := exists_eq_rayStep_pow (by omega : k ≠ 0) hw
      obtain ⟨e1, e2⟩ := hPj j hj
      refine ⟨π' ⟨j, hj⟩, ?_⟩
      rw [← e2, ← hE]
      congr 2
      refine Subtype.ext ?_
      rw [e1, hzw, norm_mul, hw1, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
  -- on the open ball
  let B : ℂ → ℂ := fun z => (R : ℂ) * OpenPartialHomeomorph.univUnitBall (E := ℂ) z
  have hBz : ∀ z, B z = ((R * (√(1 + ‖z‖ ^ 2))⁻¹ : ℝ) : ℂ) * z := fun z => by
    simp [B, OpenPartialHomeomorph.univUnitBall_apply, Complex.real_smul, mul_assoc]
  have hBmem : ∀ z, B z ∈ ball (0 : ℂ) R := fun z => by
    have hu : OpenPartialHomeomorph.univUnitBall (E := ℂ) z ∈ ball (0 : ℂ) 1 :=
      (OpenPartialHomeomorph.univUnitBall (E := ℂ)).map_source (x := z) (mem_univ z)
    rw [mem_ball_zero_iff] at hu ⊢
    simp only [B, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
    exact mul_lt_of_lt_one_right hR hu
  have hBemb : IsOpenEmbedding B :=
    (Homeomorph.mulLeft₀ (R : ℂ) (Complex.ofReal_ne_zero.2 hR.ne')).isOpenEmbedding.comp
      (OpenPartialHomeomorph.isOpenEmbedding _ rfl)
  let e : ℂ → ℂ := fun z => (E ⟨B z, ball_subset_closedBall (hBmem z)⟩ : ℂ)
  have hec : Continuous e :=
    continuous_subtype_val.comp (E.continuous.comp (hBemb.continuous.subtype_mk _))
  have hei : Injective e := fun z w hzw =>
    hBemb.injective (congrArg Subtype.val (E.injective (Subtype.ext hzw)))
  have hB0 : B 0 = 0 := by simp [hBz]
  refine ⟨e, IsOpenEmbedding.of_continuous_injective_isOpenMap hec hei
    (Brouwer.isOpenMap_of_continuous_of_injective (E := ℂ) (F := ℂ) rfl continuous_id injective_id
      (fun z => ⟨OpenPartialHomeomorph.refl ℂ, mem_univ z⟩)
      (fun z => ⟨OpenPartialHomeomorph.refl ℂ, mem_univ z⟩) hec hei),
    norm_eq_zero.1 (by simp only [e, hEnorm, hB0, norm_zero]), ?_, fun z => ?_⟩
  · rintro _ ⟨z, rfl⟩
    refine (hballz ?_).2
    rw [dist_zero_right]
    simp only [e, hEnorm]
    linarith [mem_ball_zero_iff.1 (hBmem z), min_le_left (min (ρa / 2) (ρb / 2)) (ρ₁ i₀),
      min_le_left (ρa / 2) (ρb / 2)]
  · rw [hEG]
    show B z ∈ star k ↔ z ∈ star k
    rw [hBz]
    exact smul_mem_star_iff (by positivity)

end Surface

end
