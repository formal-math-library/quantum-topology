import Canon.Other.Proofs.Lemmas.Knot.Alexander.DefiningFunction
import Canon.Other.Proofs.Lemmas.Analysis.FibreDiffeomorph
import Canon.Other.Proofs.Lemmas.Analysis.DiffeomorphStep
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Shears that make a thin level of a surface a graph

If a compact surface has at most one critical point of the height at a level, then a shear of the
horizontal planes near that level makes the surface there a graph over the plane: it moves each
horizontal plane along the horizontal normal of the level curve, faster than the surface tilts.

## Main results

* `Canon.Alexander.DefiningFunction.exists_shear`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Alexander

/-- A displacement of the first factor of `ℂ × ℝ` with slope at most one half in it is a
diffeomorphism. -/
lemma exists_diffeomorph_horizontal {v : ℂ × ℝ → ℂ} (hv : ContDiff ℝ ∞ v)
    (hsmall : ∀ p a, ‖fderiv ℝ v p (a, 0)‖ ≤ 1 / 2 * ‖a‖) :
    ∃ Φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), ∀ p, Φ p = (p.1 + v p, p.2) := by
  let σ : (ℝ × ℂ) →L[ℝ] (ℂ × ℝ) :=
    (ContinuousLinearMap.snd ℝ ℝ ℂ).prod (ContinuousLinearMap.fst ℝ ℝ ℂ)
  have hd : ∀ q w, fderiv ℝ (fun q : ℝ × ℂ => v (q.2, q.1)) q (0, w) =
      fderiv ℝ v (q.2, q.1) (w, 0) := fun q w => by
    have h : HasFDerivAt (fun q : ℝ × ℂ => v (q.2, q.1)) ((fderiv ℝ v (q.2, q.1)).comp σ) q :=
      (hv.differentiable (by simp) (q.2, q.1)).hasFDerivAt.comp q σ.hasFDerivAt
    rw [h.fderiv]
    rfl
  obtain ⟨T, hT⟩ := exists_diffeomorph_fibre (v := fun q : ℝ × ℂ => v (q.2, q.1))
    (hv.comp σ.contDiff) fun q w => by rw [hd]; exact hsmall _ _
  let c : (ℂ × ℝ) ≃ₘ[ℝ] (ℝ × ℂ) := (ContinuousLinearEquiv.prodComm ℝ ℂ ℝ).toDiffeomorph
  exact ⟨(c.trans T).trans c.symm, fun p => by
    show c.symm (T (p.2, p.1)) = _
    rw [hT]
    rfl⟩

namespace DefiningFunction

variable {S : Set (ℂ × ℝ)} (u : DefiningFunction S)

/-- At a level with at most one critical point, some multiple of the squared horizontal slope
outweighs the vertical slope taken with the sign of the critical point. -/
lemma exists_tilt_bound (hS : IsCompact S) {c : ℝ}
    (hone : ∀ x ∈ S, ∀ y ∈ S, x.2 = c → y.2 = c → u.IsCritical x → u.IsCritical y → x = y) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ Λ : ℝ, ∀ x ∈ S, x.2 = c →
      0 < σ * fderiv ℝ u.toFun x (0, 1) +
        Λ * (fderiv ℝ u.toFun x (1, 0) ^ 2 + fderiv ℝ u.toFun x (Complex.I, 0) ^ 2) := by
  obtain ⟨σ, hσ, hσc⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ x ∈ S, x.2 = c → u.IsCritical x → 0 < σ * fderiv ℝ u.toFun x (0, 1) := by
    by_cases h : ∃ p ∈ S, p.2 = c ∧ u.IsCritical p
    · obtain ⟨p, hp, hpc, hpcrit⟩ := h
      rcases (u.vertical_ne_zero hp hpcrit).lt_or_gt with hlt | hlt
      · exact ⟨-1, Or.inr rfl, fun x hx hxc hxcrit => by
          rw [hone x hx p hp hxc hpc hxcrit hpcrit]; linarith⟩
      · exact ⟨1, Or.inl rfl, fun x hx hxc hxcrit => by
          rw [hone x hx p hp hxc hpc hxcrit hpcrit]; linarith⟩
    · exact ⟨1, Or.inl rfl, fun x hx hxc hxcrit => absurd ⟨x, hx, hxc, hxcrit⟩ h⟩
  refine ⟨σ, hσ, ?_⟩
  set f : ℂ × ℝ → ℝ := fun x =>
    fderiv ℝ u.toFun x (1, 0) ^ 2 + fderiv ℝ u.toFun x (Complex.I, 0) ^ 2
  set g : ℂ × ℝ → ℝ := fun x => σ * fderiv ℝ u.toFun x (0, 1)
  have hc1 : ∀ v : ℂ × ℝ, ContinuousOn (fun x => fderiv ℝ u.toFun x v) S := fun v =>
    (u.continuousOn_fderiv.mono u.subset_dom).clm_apply continuousOn_const
  have hf : ContinuousOn f S := ((hc1 _).pow 2).add ((hc1 _).pow 2)
  have hg : ContinuousOn g S := continuousOn_const.mul (hc1 _)
  set K : Set (ℂ × ℝ) := S ∩ {x | x.2 = c}
  have hKc : IsCompact K := hS.inter_right (isClosed_eq continuous_snd continuous_const)
  have hf0 : ∀ x ∈ K, g x ≤ 0 → 0 < f x := fun x hx hgx => by
    by_contra hfx
    rw [not_lt] at hfx
    have h1 : fderiv ℝ u.toFun x (1, 0) ^ 2 ≤ 0 := by
      nlinarith [sq_nonneg (fderiv ℝ u.toFun x (Complex.I, 0))]
    have h2 : fderiv ℝ u.toFun x (Complex.I, 0) ^ 2 ≤ 0 := by
      nlinarith [sq_nonneg (fderiv ℝ u.toFun x (1, 0))]
    refine not_lt.2 hgx (hσc x hx.1 hx.2 fun a => ?_)
    have e : ((a, 0) : ℂ × ℝ) = a.re • ((1 : ℂ), (0 : ℝ)) + a.im • (Complex.I, (0 : ℝ)) := by
      refine Prod.ext ?_ (by simp)
      simp [Complex.real_smul]
    rw [e, map_add, map_smul, map_smul, pow_eq_zero_iff two_ne_zero |>.1 (h1.antisymm (sq_nonneg _)),
      pow_eq_zero_iff two_ne_zero |>.1 (h2.antisymm (sq_nonneg _))]
    simp
  have hbad : IsCompact (K ∩ g ⁻¹' Iic 0) :=
    hKc.of_isClosed_subset ((hg.mono inter_subset_left).preimage_isClosed_of_isClosed hKc.isClosed
      isClosed_Iic) inter_subset_left
  rcases (K ∩ g ⁻¹' Iic 0).eq_empty_or_nonempty with h | h
  · refine ⟨0, fun x hx hxc => ?_⟩
    rw [zero_mul, add_zero]
    by_contra hgx
    have : x ∈ K ∩ g ⁻¹' Iic 0 := ⟨⟨hx, hxc⟩, not_lt.1 hgx⟩
    rwa [h] at this
  obtain ⟨p, hp, hpm⟩ := hbad.exists_isMinOn h (hf.mono fun x hx => hx.1.1)
  obtain ⟨q, hq, hqm⟩ := hbad.exists_isMinOn h (hg.mono fun x hx => hx.1.1)
  have hfp : 0 < f p := hf0 p hp.1 hp.2
  have hgq : g q ≤ 0 := hq.2
  refine ⟨-g q / f p + 1, fun x hx hxc => ?_⟩
  show 0 < g x + (-g q / f p + 1) * f x
  have hfx : 0 ≤ f x := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hΛ : (0 : ℝ) ≤ -g q / f p := div_nonneg (by linarith) hfp.le
  by_cases hgx : g x ≤ 0
  · have h1 : f p ≤ f x := hpm ⟨⟨hx, hxc⟩, hgx⟩
    have h2 : g q ≤ g x := hqm ⟨⟨hx, hxc⟩, hgx⟩
    have h3 : -g q / f p * f p = -g q := div_mul_cancel₀ _ hfp.ne'
    nlinarith [mul_le_mul_of_nonneg_left h1 hΛ]
  · nlinarith [not_le.1 hgx, mul_nonneg (by linarith : (0 : ℝ) ≤ -g q / f p + 1) hfx]

/-- Near each level with at most one critical point of the height, some diffeomorphism keeping
heights makes the surface a graph over the plane. -/
theorem exists_shear (hS : IsCompact S) {c : ℝ}
    (hone : ∀ x ∈ S, ∀ y ∈ S, x.2 = c → y.2 = c → u.IsCritical x → u.IsCritical y → x = y) :
    ∃ (G : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) (I : Set ℝ), IsOpen I ∧ c ∈ I ∧ (∀ p, (G p).2 = p.2) ∧
      InjOn (fun p => (G p).1) (S ∩ Prod.snd ⁻¹' I) ∧
      ∀ x ∈ S, x.2 ∈ I → ∀ v, fderiv ℝ u.toFun x v = 0 →
        fderiv ℝ (fun p => (G p).1) x v = 0 → v = 0 := by
  obtain ⟨σ, hσ, Λ, hΛ⟩ := u.exists_tilt_bound hS hone
  -- the horizontal gradient at the level, cut off
  set U : Set ℂ := {a | (a, c) ∈ u.dom}
  have hUo : IsOpen U := u.isOpen_dom.preimage (Continuous.prodMk_left c)
  set K₁ : Set ℂ := {a | (a, c) ∈ S}
  have hK₁ : IsCompact K₁ := by
    refine ((hS.inter_right (isClosed_eq continuous_snd (continuous_const (y := c)))).image
      continuous_fst).of_isClosed_subset (hS.isClosed.preimage (Continuous.prodMk_left c)) ?_
    exact fun a ha => ⟨(a, c), ⟨ha, rfl⟩, rfl⟩
  obtain ⟨χ, hχ, hχ1, hχs, hχU⟩ :=
    exists_contDiff_bump hK₁ hUo fun a (ha : (a, c) ∈ S) => u.subset_dom ha
  set V : ℂ → ℂ := fun a => χ a • (σ • ((fderiv ℝ u.toFun (a, c) (1, 0) : ℂ) +
    (fderiv ℝ u.toFun (a, c) (Complex.I, 0) : ℂ) * Complex.I))
  have hV : ContDiff ℝ ∞ V := contDiff_iff_contDiffAt.2 fun a => by
    by_cases ha : a ∈ tsupport χ
    · have hd : ∀ v : ℂ × ℝ, ContDiffAt ℝ ∞ (fun b : ℂ => fderiv ℝ u.toFun (b, c) v) a := fun v =>
        (((u.contDiffAt (hχU ha)).fderiv_right (m := ∞) (by simp)).comp a
          (contDiffAt_id.prodMk contDiffAt_const)).clm_apply contDiffAt_const
      exact hχ.contDiffAt.smul (((Complex.ofRealCLM.contDiff.contDiffAt.comp a (hd _)).add
        ((Complex.ofRealCLM.contDiff.contDiffAt.comp a (hd _)).mul contDiffAt_const)).const_smul σ)
    · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        (eventually_of_mem ((isClosed_tsupport χ).isOpen_compl.mem_nhds ha) fun b hb => by
          simp [V, image_eq_zero_of_notMem_tsupport hb])
  have hVc : HasCompactSupport V := hχs.smul_right
  obtain ⟨M, hM⟩ := (hV.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hVc.fderiv (𝕜 := ℝ))
  -- the speed of the shear
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  set η : ℝ := 1 / (4 * (|Λ| + 1) * (|M| + 1))
  have hη : 0 < η := by positivity
  set m : ℝ → ℝ := fun z => -Λ * (z - c) * b ((z - c) / η)
  have hm : ContDiff ℝ ∞ m :=
    (contDiff_const.mul (contDiff_id.sub contDiff_const)).mul
      (b.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))
  have hmb : ∀ z, |m z| ≤ 2 * |Λ| * η := fun z => by
    rcases le_or_gt (2 * η) |z - c| with h | h
    · have hz : 2 ≤ dist ((z - c) / η) 0 := by
        rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hη, le_div_iff₀ hη]
        exact h
      simp only [m, b.zero_of_le_dist hz, mul_zero, abs_zero]
      positivity
    · calc |m z| = |Λ| * |z - c| * b ((z - c) / η) := by
            simp only [m, abs_mul, abs_neg, abs_of_nonneg b.nonneg]
        _ ≤ |Λ| * (2 * η) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left h.le (abs_nonneg _)) b.le_one b.nonneg
              (by positivity)
        _ = _ := by ring
  set w : ℂ × ℝ → ℂ := fun p => m p.2 • V p.1
  have hw : ContDiff ℝ ∞ w := (hm.comp contDiff_snd).smul (hV.comp contDiff_fst)
  have hwd : ∀ p, HasFDerivAt w (m p.2 • (fderiv ℝ V p.1).comp (.fst ℝ ℂ ℝ) +
      ((fderiv ℝ m p.2).comp (.snd ℝ ℂ ℝ)).smulRight (V p.1)) p := fun p =>
    ((hm.differentiable (by simp) p.2).hasFDerivAt.comp p hasFDerivAt_snd).smul
      ((hV.differentiable (by simp) p.1).hasFDerivAt.comp p hasFDerivAt_fst)
  have hsmall : ∀ p a, ‖fderiv ℝ w p (a, 0)‖ ≤ 1 / 2 * ‖a‖ := fun p a => by
    have e : fderiv ℝ w p (a, 0) = m p.2 • fderiv ℝ V p.1 a := by
      rw [(hwd p).fderiv]; simp
    rw [e, norm_smul, Real.norm_eq_abs]
    calc |m p.2| * ‖fderiv ℝ V p.1 a‖ ≤ 2 * |Λ| * η * (|M| * ‖a‖) :=
          mul_le_mul (hmb _) (((fderiv ℝ V p.1).le_opNorm a).trans
            (mul_le_mul_of_nonneg_right ((hM _).trans (le_abs_self M)) (norm_nonneg _)))
            (norm_nonneg _) (by positivity)
      _ = |Λ| / (|Λ| + 1) * (|M| / (|M| + 1)) * (1 / 2 * ‖a‖) := by
          simp only [η]; field_simp; ring
      _ ≤ 1 * 1 * (1 / 2 * ‖a‖) := by
          gcongr
          · exact div_le_one_of_le₀ (by linarith) (by positivity)
          · exact div_le_one_of_le₀ (by linarith) (by positivity)
      _ = _ := by ring
  obtain ⟨G, hG⟩ := exists_diffeomorph_horizontal hw hsmall
  set f : ℂ × ℝ → ℂ := fun p => (G p).1
  have hfs : ContDiff ℝ ∞ f := contDiff_fst.comp G.contDiff
  have hfe : f = fun p => p.1 + w p := funext fun p => by simp [f, hG]
  have hm0 : m c = 0 := by simp [m]
  have hmd : HasDerivAt m (-Λ) c := by
    have hev : m =ᶠ[𝓝 c] fun z => -Λ * (z - c) := by
      filter_upwards [Metric.ball_mem_nhds c hη] with z hz
      have : (z - c) / η ∈ Metric.closedBall (0 : ℝ) b.rIn := by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hη,
          div_le_iff₀ hη]
        show |z - c| ≤ 1 * η
        rw [one_mul]
        exact (show |z - c| < η from hz).le
      simp [m, b.one_of_mem_closedBall this]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    simpa using ((hasDerivAt_id c).sub_const c).const_mul (-Λ)
  -- at the level the shear is transverse to the surface
  set K : Set (ℂ × ℝ) := S ∩ {x | x.2 = c}
  have hK : IsCompact K := hS.inter_right (isClosed_eq continuous_snd continuous_const)
  have hlevel : ∀ x ∈ K, ∀ v, fderiv ℝ u.toFun x v = 0 → fderiv ℝ f x v = 0 → v = 0 := by
    rintro ⟨a, z⟩ ⟨hx, rfl : z = c⟩ v hu hf
    have hd : HasFDerivAt f (ContinuousLinearMap.fst ℝ ℂ ℝ + fderiv ℝ w (a, z)) (a, z) := by
      rw [hfe]
      exact hasFDerivAt_fst.add (hw.differentiable (by simp) _).hasFDerivAt
    rw [hd.fderiv, (hwd _).fderiv] at hf
    simp only [hm0, hmd.hasFDerivAt.fderiv, add_apply, smul_apply, zero_smul, zero_add,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at hf
    have h1 : χ a = 1 := hχ1.self_of_nhdsSet a hx
    have hv : v = v.2 • ((Λ • V a : ℂ), (1 : ℝ)) := by
      refine Prod.ext ?_ (by simp)
      rw [eq_neg_of_add_eq_zero_left hf]
      show -((v.2 * -Λ) • V a) = v.2 • Λ • V a
      generalize V a = q
      rw [smul_smul, ← neg_smul]
      congr 1; ring
    rw [hv, map_smul, smul_eq_mul, mul_eq_zero] at hu
    rcases hu with hu | hu
    · rw [hv, hu, zero_smul]
    · exfalso
      set d1 := fderiv ℝ u.toFun (a, z) (1, 0)
      set dI := fderiv ℝ u.toFun (a, z) (Complex.I, 0)
      set d0 := fderiv ℝ u.toFun (a, z) (0, 1)
      have hVa : V a = (σ * d1) • (1 : ℂ) + (σ * dI) • Complex.I := by
        simp only [V, h1, one_smul]
        simp only [Complex.real_smul, d1, dI]
        push_cast; ring
      have e : ((Λ • V a : ℂ), (1 : ℝ)) = (Λ * σ * d1) • ((1 : ℂ), (0 : ℝ)) +
          (Λ * σ * dI) • (Complex.I, (0 : ℝ)) + ((0 : ℂ), (1 : ℝ)) := by
        refine Prod.ext ?_ (by simp)
        rw [hVa]
        simp [mul_assoc]
      rw [e, map_add, map_add, map_smul, map_smul] at hu
      have h := hΛ (a, z) hx rfl
      change Λ * σ * d1 * d1 + Λ * σ * dI * dI + d0 = 0 at hu
      change 0 < σ * d0 + Λ * (d1 ^ 2 + dI ^ 2) at h
      rcases hσ with rfl | rfl <;> nlinarith
  -- spread to nearby levels
  have hopen : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, y ∈ u.dom ∧
      Injective ((fderiv ℝ f y).prod (fderiv ℝ u.toFun y)) := fun x hx => by
    have hc : ContinuousAt (fun y => (fderiv ℝ f y).prod (fderiv ℝ u.toFun y)) x :=
      (ContinuousLinearMap.prodₗᵢ ℝ).continuous.continuousAt.comp'
        ((hfs.continuous_fderiv (by simp)).continuousAt.prodMk
          (u.continuousOn_fderiv.continuousAt (u.isOpen_dom.mem_nhds (u.subset_dom hx.1))))
    refine (show ∀ᶠ y in 𝓝 x, y ∈ u.dom from u.isOpen_dom.mem_nhds (u.subset_dom hx.1)).and
      (hc.eventually_mem (ContinuousLinearMap.isOpen_injective.mem_nhds ?_))
    exact (injective_iff_map_eq_zero _).2 fun v hv =>
      hlevel x hx v (congrArg Prod.snd hv) (congrArg Prod.fst hv)
  have hinjK : InjOn f K := by
    rintro ⟨a, z⟩ ⟨-, rfl : z = c⟩ ⟨a', z'⟩ ⟨-, rfl : z' = _⟩ h
    simp only [hfe, w, hm0, zero_smul, add_zero] at h
    rw [h]
  obtain ⟨t, hto, hKt, htinj⟩ : ∃ t, IsOpen t ∧ K ⊆ t ∧ InjOn f (S ∩ t) := by
    set F : ℂ × ℝ → ℂ × ℝ := fun y => (f y, u.toFun y)
    obtain ⟨t, ht, hKt, hti⟩ := Set.InjOn.exists_isOpen_superset (f := F)
      (fun x hx y hy (h : F x = F y) => hinjK hx hy (congrArg (fun p : ℂ × ℝ => p.1) h :)) hK
      (fun x hx => hfs.continuous.continuousAt.prodMk
        (u.contDiffAt (u.subset_dom hx.1)).continuousAt) fun x hx => by
      have hinj : Injective ((fderiv ℝ f x).prod (fderiv ℝ u.toFun x)) :=
        (hopen x hx).self_of_nhds.2
      have hF : ContDiffAt ℝ ∞ F x :=
        hfs.contDiffAt.prodMk (u.contDiffAt (u.subset_dom hx.1))
      let e : (ℂ × ℝ) ≃L[ℝ] (ℂ × ℝ) := (LinearEquiv.ofInjectiveEndo
        ((fderiv ℝ f x).prod (fderiv ℝ u.toFun x)).toLinearMap hinj).toContinuousLinearEquiv
      have hd' : HasFDerivAt F (e : ℂ × ℝ →L[ℝ] ℂ × ℝ) x :=
        (hfs.differentiable (by simp) x).hasFDerivAt.prodMk
          ((u.contDiffAt (u.subset_dom hx.1)).differentiableAt (by simp)).hasFDerivAt
      let P := hF.toOpenPartialHomeomorph F hd' (by simp)
      exact ⟨_, P.open_source.mem_nhds (hF.mem_toOpenPartialHomeomorph_source hd' (by simp)),
        P.injOn⟩
    refine ⟨t ∩ u.dom, ht.inter u.isOpen_dom, subset_inter hKt fun x hx => u.subset_dom hx.1,
      fun a ha b hb h => hti ha.2.1 hb.2.1 (Prod.ext h ?_)⟩
    show u.toFun a = u.toFun b
    rw [(u.mem_iff a ha.2.2).1 ha.1, (u.mem_iff b hb.2.2).1 hb.1]
  obtain ⟨t', ht'o, hKt', ht'⟩ :=
    eventually_nhdsSet_iff_exists.1 (eventually_nhdsSet_iff_forall.2 hopen)
  -- a band inside both neighbourhoods
  have hband : ∀ᶠ z in 𝓝 c, ∀ x ∈ S, x.2 = z → x ∈ t ∩ t' := by
    set B : Set ℝ := Prod.snd '' (S \ (t ∩ t'))
    have hB : IsClosed B :=
      (((hS.diff (hto.inter ht'o)).image continuous_snd)).isClosed
    have hcB : c ∉ B := by
      rintro ⟨x, ⟨hx, hxn⟩, hxc⟩
      exact hxn ⟨hKt ⟨hx, hxc⟩, hKt' ⟨hx, hxc⟩⟩
    filter_upwards [hB.isOpen_compl.mem_nhds hcB] with z hz x hx hxz
    by_contra hn
    exact hz ⟨x, ⟨hx, hn⟩, hxz⟩
  obtain ⟨I, hI, hIo, hcI⟩ := eventually_nhds_iff.1 hband
  exact ⟨G, I, hIo, hcI, fun p => by rw [hG],
    fun x hx y hy h => htinj ⟨hx.1, (hI _ hx.2 x hx.1 rfl).1⟩ ⟨hy.1, (hI _ hy.2 y hy.1 rfl).1⟩ h,
    fun x hx hxI v hu hf => (injective_iff_map_eq_zero _).1 (ht' x (hI _ hxI x hx rfl).2).2 v
      (Prod.ext hf hu)⟩

end DefiningFunction

end Canon.Alexander

end
