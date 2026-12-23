import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.BandCrossing
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Parallels
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Parameters

/-!
# A band at a common crossing of three curves

Three curves meet pairwise at one point only and transversely. A band about the first has the
second as fibre and shows the third as a steep path falling across the core from the right.

## Main results

* `Canon.exists_slanted_band`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- At a common point of three curves, two of them transverse, the velocity of the third is a
combination of theirs; the first may be turned so that the coefficients have opposite signs. -/
private theorem exists_opposite_coordinates {a b y : SimpleClosedCurve (𝓡 2) F} (q : F)
    (ha : a 0 = q) (hb : b 0 = q) (hy : y 0 = q) (hab : a.IsTransverse b) (hay : a.IsTransverse y)
    (hby : b.IsTransverse y) :
    ∃ (a' : SimpleClosedCurve (𝓡 2) F) (A B : ℝ), a'.range = a.range ∧ a' 0 = q ∧ A * B < 0 ∧
      y.velocity 0 = A • a'.velocity 0 + B • b.velocity 0 := by
  have htop := hab 0 0 (ha.trans hb.symm)
  obtain ⟨A, B, h⟩ := Submodule.mem_span_pair.1
    (htop.symm ▸ Submodule.mem_top (x := y.velocity 0))
  have key : ∀ (c : SimpleClosedCurve (𝓡 2) F) (k : ℝ), c 0 = q → c.IsTransverse y →
      y.velocity 0 = k • c.velocity 0 → False := fun c k hc hcy hk => by
    have h2 := hcy 0 0 (hc.trans hy.symm)
    rw [hk] at h2
    have hle : Submodule.span ℝ {c.velocity 0, k • c.velocity 0} ≤
        Submodule.span ℝ {c.velocity 0} := Submodule.span_le.2 fun v hv => by
      rcases hv with rfl | rfl
      · exact Submodule.mem_span_singleton_self _
      · exact Submodule.smul_mem _ k (Submodule.mem_span_singleton_self _)
    have hfin : Module.finrank ℝ (Submodule.span ℝ {c.velocity 0}) ≤ 1 :=
      (finrank_span_le_card _).trans (by simp)
    have htop' : Submodule.span ℝ {c.velocity 0} = ⊤ := top_le_iff.1 (h2 ▸ hle)
    rw [htop', finrank_top, finrank_euclideanSpace_fin] at hfin
    omega
  have hA : A ≠ 0 := fun h0 => key b B hb hby (by rw [← h, h0, zero_smul, zero_add])
  have hB : B ≠ 0 := fun h0 => key a A ha hay (by rw [← h, h0, zero_smul, add_zero])
  rcases (mul_ne_zero hA hB).lt_or_gt with hlt | hgt
  · exact ⟨a, A, B, rfl, ha, hlt, h.symm⟩
  · refine ⟨a.reparam _ SimpleClosedCurve.isParameterChange_neg, -A, B, a.range_reparam _,
      by rw [← ha]; exact congrArg a.toFun neg_zero, by linarith [neg_mul A B], ?_⟩
    rw [a.velocity_reparam_neg, neg_zero, smul_neg, neg_smul, neg_neg, h]

variable [T2Space F] [IsManifold (𝓡 2) ∞ F]

/-- About the first of three curves meeting pairwise at one point `q` only and transversely runs a
band with the second as fibre over zero; in its coordinates the third falls steeply across the
core at the origin from the right, and meets a thin strip only there. -/
theorem exists_slanted_band (o : ManifoldOrientation (𝓡 2) F) {U : Set F} (hU : IsOpen U)
    {a b y : SimpleClosedCurve (𝓡 2) F} {q : F} (haU : a.range ⊆ U) (hay : a.IsTransverse y)
    (hby : b.IsTransverse y) (hab : a.IsTransverse b) (hiay : a.range ∩ y.range = {q})
    (hiab : a.range ∩ b.range = {q}) :
    ∃ (a' b' y' : SimpleClosedCurve (𝓡 2) F) (e : ℝ × ℝ → F) (w η : ℝ) (L : ℝ → ℝ × ℝ),
      (a'.range = a.range ∧ b'.range = b.range ∧ y'.range = y.range) ∧
      (a' 0 = q ∧ b' 0 = q ∧ y' 0 = q) ∧ ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ e ∧
      IsFibredBand e b' w ∧ (∀ x, e (x, 0) = a' x) ∧ e '' strip w ⊆ U ∧ 0 < η ∧ L 0 = (0, 0) ∧
      (∀ t ∈ Icc (-η) η, DifferentiableAt ℝ L t ∧ e (L t) = y' t ∧ |(L t).1| < 1 / 4 ∧
        (deriv L t).1 < 0 ∧ 0 < (deriv L t).1 + (deriv L t).2) ∧
      (∀ᶠ t in 𝓝 0, L t ∈ strip w) ∧
      ∀ p ∈ strip w, e p ∈ y.range →
        ∃ (t : ℝ) (m : ℤ), |t| < η ∧ p = ((L t).1 + m, (L t).2) := by
  obtain ⟨⟨s, hs⟩, t, ht⟩ : q ∈ a.range ∩ b.range := hiab.symm ▸ mem_singleton q
  obtain ⟨t', ht'⟩ : q ∈ y.range := (hiay.symm ▸ mem_singleton q : q ∈ a.range ∩ y.range).2
  obtain ⟨a₁, ha₁, hra, -⟩ := a.exists_shift s
  obtain ⟨b₁, hb₁, hrb, -⟩ := b.exists_shift t
  obtain ⟨y₁, hy₁, hry, -⟩ := y.exists_shift t'
  obtain ⟨a', A, B, hra', ha', hAB, hvel⟩ := exists_opposite_coordinates q
    (a := a₁) (b := b₁) (y := y₁) (by rw [ha₁, zero_add, hs]) (by rw [hb₁, zero_add, ht])
    (by rw [hy₁, zero_add, ht']) (hab.of_range_eq hra hrb) (hay.of_range_eq hra hry)
    (hby.of_range_eq hrb hry)
  rw [hra] at hra'
  -- slow the second curve down at the point
  have hA : A ≠ 0 := fun h => by simp [h] at hAB
  have hB : B ≠ 0 := fun h => by simp [h] at hAB
  set k := min 1 (|B| / (4 * |A|)) with hk
  have hk0 : 0 < k := lt_min one_pos (by positivity)
  have hkA : k * |A| ≤ |B| / 4 := by
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg A)).trans (le_of_eq ?_)
    field_simp
  obtain ⟨u, hu, hu0, hud⟩ := exists_isParameterChange_deriv_eq ⟨hk0, min_le_left _ _⟩
  set b' := b₁.reparam u hu
  have hrb' : b'.range = b.range := (b₁.range_reparam hu).trans hrb
  have hb'0 : b' 0 = q := by
    change b₁ (u 0) = q
    rw [hu0, hb₁, zero_add, ht]
  have hb'v : b'.velocity 0 = k • b₁.velocity 0 := by
    have h := curveVelocity_comp (I := 𝓡 2) (γ := b₁.toFun) (h := u) (t := (0 : ℝ))
      (b₁.contMDiff_toFun.mdifferentiableAt (by simp)) (hu.contDiff.differentiable (by simp) 0)
    rw [hud, hu0] at h
    exact h
  obtain ⟨e, w₀, hes, hb₀, hcore, heU⟩ := exists_isFibredBand o (a := b') (b := a')
    (hb'0.trans ha'.symm) (hab.symm.of_range_eq hrb' hra')
    (SimpleClosedCurve.exists_int_of_inter_subset
      (by rw [hrb', hra', inter_comm, hiab, hb'0]))
    hU (hra' ▸ haU)
  have hay' : y.IsTransverse a' := hay.symm.of_range_eq rfl hra'
  obtain ⟨y', L, hry', hy'0, hL0, hL2, hev⟩ :=
    exists_crossing_lift hb₀.band hcore hay' (x₀ := 0) (by rw [ha']; exact ⟨t', ht'⟩)
  rw [ha'] at hy'0
  obtain ⟨hLs, hmem, -⟩ := hev.self_of_nhds
  have hLd := hLs.differentiableAt (by simp)
  -- the slope of the path at the point
  have hslope : (deriv L 0).1 * (4 : ℝ) < 0 ∧ 0 < (deriv L 0).1 + (deriv L 0).2 := by
    obtain ⟨v, l, hl, hv, hvv⟩ :=
      SimpleClosedCurve.exists_velocity_eq_smul (hry'.trans hry.symm) 0
    obtain ⟨m, hm⟩ := y₁.injective_mod 0 v (by rw [hv, hy'0, hy₁, zero_add, ht'])
    have hbv : b'.velocity 0 = mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (0, 0) (0, 1) := by
      have hd : HasDerivAt (fun u : ℝ => ((0, u) : ℝ × ℝ)) (0, 1) 0 :=
        (hasDerivAt_const _ _).prodMk (hasDerivAt_id' 0)
      refine (hb₀.band.velocity_eq hd.differentiableAt (mk_zero_mem_strip hb₀.band.pos 0) ?_).trans
        (congrArg (fun v : ℝ × ℝ => mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (0, 0) v) hd.deriv)
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hb₀.band.pos] with x hx
      exact hb₀.fibre x (by simpa [Real.dist_eq] using hx)
    set D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (0, 0)
    have hD : Injective D := (hb₀.band.bijective_mfderiv _ (mk_zero_mem_strip hb₀.band.pos 0)).1
    have hyv : y'.velocity 0 = D (deriv L 0) := by
      rw [hb₀.band.velocity_eq hLd hmem (hev.mono fun t h => h.2.2), hL0]
      rfl
    have hva : a'.velocity 0 = D (1, 0) := hb₀.band.velocity_core hcore 0
    have hb₁v : b₁.velocity 0 = k⁻¹ • b'.velocity 0 := by
      rw [hb'v, smul_smul, inv_mul_cancel₀ hk0.ne', one_smul]
    have hL' : deriv L 0 = (l * A, l * B * k⁻¹) := by
      refine hD ?_
      rw [← hyv, hvv, show v = 0 + (m : ℝ) by rw [hm], y₁.velocity_add_int, hvel, hva, hb₁v, hbv,
        show ((l * A, l * B * k⁻¹) : ℝ × ℝ) =
          l • (A • ((1 : ℝ), (0 : ℝ)) + (B * k⁻¹) • ((0 : ℝ), (1 : ℝ))) by
            ext <;> simp [mul_assoc],
        map_smul, map_add, map_smul, map_smul]
      exact congrArg (fun v => l • (A • D (1, 0) + v)) (smul_smul B k⁻¹ _)
    rw [hL'] at hL2 ⊢
    simp only at hL2 ⊢
    have hk' : k⁻¹ * k = 1 := inv_mul_cancel₀ hk0.ne'
    have hlB : 0 < l * B := by nlinarith
    have hlA : l * A < 0 := by
      by_contra! h
      have : 0 ≤ l * l * (A * B) := by nlinarith
      nlinarith [mul_self_pos.2 hl]
    refine ⟨by linarith, ?_⟩
    have h1 : k * |l * A| ≤ |l * B| / 4 := by
      rw [abs_mul, abs_mul]
      nlinarith [abs_nonneg l]
    rw [abs_of_neg hlA, abs_of_pos hlB] at h1
    have h2 : k * (l * B * k⁻¹) = l * B := by field_simp
    nlinarith
  -- the same near the point
  have hcd : ContinuousAt (deriv L) 0 :=
    ((hLs.fderiv_right (m := ∞) (by simp)).continuousAt.clm_apply
    (continuousAt_const (y := (1 : ℝ)))).congr (.of_forall fun u => fderiv_apply_one_eq_deriv)
  have hev' : ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ L t ∧ e (L t) = y' t ∧ |(L t).1| < 1 / 4 ∧
      (deriv L t).1 < 0 ∧ 0 < (deriv L t).1 + (deriv L t).2 := by
    have h₁ : ∀ᶠ t in 𝓝 0, |(L t).1| < 1 / 4 :=
      hLs.continuousAt.fst.abs.eventually_lt continuousAt_const (by simp [hL0])
    have h₂ : ∀ᶠ t in 𝓝 0, (deriv L t).1 < 0 :=
      hcd.fst.eventually_lt continuousAt_const (by linarith [hslope.1])
    have h₃ : ∀ᶠ t in 𝓝 0, 0 < (deriv L t).1 + (deriv L t).2 :=
      continuousAt_const.eventually_lt (hcd.fst.add hcd.snd) hslope.2
    filter_upwards [hev, h₁, h₂, h₃] with t h h₁ h₂ h₃
    exact ⟨h.1.differentiableAt (by simp), h.2.2, h₁, h₂, h₃⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hev'.and (hev.mono fun t h => h.2.1))
  have hη : ∀ t ∈ Icc (-(ε / 2)) (ε / 2), dist t 0 < ε := fun t ht => by
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  -- thin enough to meet the third curve only there
  obtain ⟨w₁, hw₁, hw₁le, havoid⟩ := hb₀.band.exists_strip_avoid hcore
    (SimpleClosedCurve.exists_int_of_inter_subset
      (a := y') (b := a') (by rw [hry', hra', inter_comm, hiay, hy'0])) (half_pos hε)
  obtain ⟨w, hw, hww₁, hb, heU'⟩ := exists_isFibredBand_of_band (hb₀.band.mono hw₁ hw₁le) hcore
    (fun x hx => hb₀.fibre x (hx.trans_le hw₁le))
    (SimpleClosedCurve.exists_int_of_inter_subset (by rw [hrb', hra', inter_comm, hiab, hb'0]))
    hU (hra' ▸ haU)
  refine ⟨a', b', y', e, w, ε / 2, L, ⟨hra', hrb', hry'⟩, ⟨ha', hb'0, hy'0⟩, hes, hb, hcore, heU',
    half_pos hε, hL0, fun t ht => (hball (hη t ht)).1, ?_, fun p hp hpy => ?_⟩
  · exact hLs.continuousAt.eventually ((isOpen_strip w).mem_nhds (hL0 ▸ mk_zero_mem_strip hw 0))
  · obtain ⟨x, hx⟩ : e p ∈ y'.range := hry'.symm ▸ hpy
    have hpw : p ∈ strip w₁ := show |p.2| < w₁ from lt_of_lt_of_le hp hww₁
    obtain ⟨m, hm⟩ := havoid x (hx ▸ mem_image_of_mem e hpw)
    obtain ⟨h₁, h₂⟩ := abs_lt.1 hm
    obtain ⟨⟨-, hy'', -⟩, hstrip⟩ := hball (hη (x - m) ⟨h₁.le, h₂.le⟩)
    have he : e (L (x - m)) = e p := by
      rw [hy'', ← hx]
      simpa using y'.periodic.sub_int_mul_eq m
    obtain ⟨h2', n, h1'⟩ :=
      hb₀.band.injective_mod _ hstrip p (show |p.2| < w₀ from lt_of_lt_of_le hpw hw₁le) he
    exact ⟨x - m, n, hm, Prod.ext h1' h2'.symm⟩

end Canon
