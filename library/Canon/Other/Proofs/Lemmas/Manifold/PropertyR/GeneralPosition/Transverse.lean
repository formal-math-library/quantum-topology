import Canon.Other.Proofs.Lemmas.Analysis.FibreDiffeomorph
import Canon.Other.Proofs.Lemmas.Analysis.RegularLevelCount
import Canon.Other.Proofs.Lemmas.Manifold.Interval.Shift
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.GeneralPosition.SmoothSphere
import Canon.Other.Proofs.Lemmas.TQFT.Surface.CircleReparam
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# A collared sphere meeting a tube in meridian discs

A level of the collar of a sphere crosses the core of a tube transversally. Near each crossing a
small displacement along the core, in a tube squeezed enough, straightens that level into a
meridian disc, so a diffeomorphism carries it to a sphere that meets a thinner tube exactly in the
discs over finitely many points of the core.

## Main results

* `Canon.exists_diffeomorph_straighten_crossing`
* `Canon.exists_sphere_meeting_tube_in_discs`
-/

noncomputable section

open Set Metric Function Topology Filter Real
open scoped Manifold ContDiff

namespace Canon

/-- Angle and squeezed disc as coordinates about a point of the core of the model tube. -/
private theorem isLocalDiffeomorph_angle (s₀ : ℝ) {b : ℝ} (hb : b ≠ 0) :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
      fun p : ℂ × ℝ => (Circle.exp (s₀ + arctan p.2), b • p.1) := fun p => by
  have ha : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun θ => s₀ + arctan θ :=
    isLocalDiffeomorph_of_bijective_mfderiv (contDiff_const.add contDiff_arctan).contMDiff
      fun x => by
        rw [mfderiv_eq_fderiv, ((hasDerivAt_arctan x).const_add s₀).hasFDerivAt.fderiv]
        show Bijective fun v : ℝ => v * (1 / (1 + x ^ 2))
        exact (Equiv.mulRight₀ (1 / (1 + x ^ 2) : ℝ) (by positivity)).bijective
  let A : (ℂ × ℝ) ≃L[ℝ] ℝ × ℂ := (ContinuousLinearEquiv.prodComm ℝ ℂ ℝ).trans
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.smulLeft (Units.mk0 b hb)))
  have hB : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
      fun q : ℝ × ℂ => (Circle.exp (s₀ + arctan q.1), q.2) := by
    intro q
    have h := (ha.prodMap (Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph q).comp _ _
      ((TQFT.isLocalDiffeomorph_circleExp.prodMap
        (Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph) _)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h
  exact (A.toDiffeomorph.isLocalDiffeomorph p).comp _ _ (hB _)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M]
  {σ : Circle × ℂ → M}

/-- A smooth function vanishing on the core of a tube at a point, with a speed along it, has near
that point a diffeomorphism carrying its zero set to the meridian disc, which fixes the point,
keeps the core and is the identity off a given neighbourhood. -/
theorem exists_diffeomorph_straighten_crossing
    (hσ : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ σ) (hσi : Injective σ) {z₀ : Circle}
    {U : Set M} (hU : IsOpen U) (hzU : σ (z₀, 0) ∈ U) {h : M → ℝ}
    (hh : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ h U) (h0 : h (σ (z₀, 0)) = 0)
    (hreg : deriv (fun t => h (σ (z₀ * Circle.exp t, 0))) 0 ≠ 0) :
    ∃ Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, (∀ x ∉ U, Φ x = x) ∧ Φ (σ (z₀, 0)) = σ (z₀, 0) ∧
      (∀ z, ∃ z', Φ.symm (σ (z, 0)) = σ (z', 0)) ∧
      ∀ᶠ q in 𝓝 (z₀, (0 : ℂ)), (h (Φ.symm (σ q)) = 0 ↔ q.1 = z₀) := by
  set s₀ := Complex.arg (z₀ : ℂ)
  have hs₀ : Circle.exp s₀ = z₀ := Circle.exp_arg z₀
  let e : ℝ → ℂ × ℝ → Circle × ℂ := fun b p => (Circle.exp (s₀ + arctan p.2), b • p.1)
  have heI : ∀ x y, Circle.exp (s₀ + arctan x) = Circle.exp (s₀ + arctan y) → x = y := by
    intro x y hxy
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hxy
    have hm1 : m < 1 := by
      by_contra! h1
      have h1' : (1 : ℝ) ≤ m := by exact_mod_cast h1
      nlinarith [arctan_lt_pi_div_two x, neg_pi_div_two_lt_arctan y, pi_pos]
    have hm2 : -1 < m := by
      by_contra! h1
      have h1' : (m : ℝ) ≤ -1 := by exact_mod_cast h1
      nlinarith [arctan_lt_pi_div_two y, neg_pi_div_two_lt_arctan x, pi_pos]
    obtain rfl : m = 0 := by omega
    exact arctan_injective (by simpa using hm)
  -- the function in angle and disc coordinates
  set B : ℂ × ℝ → ℝ := fun p => h (σ (e 1 p)) with hBdef
  set W₁ := (fun p => σ (e 1 p)) ⁻¹' U
  have he1 : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (e 1) :=
    isLocalDiffeomorph_angle s₀ one_ne_zero
  have hψ₁ : ContMDiff 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ fun p => σ (e 1 p) :=
    hσ.contMDiff.comp he1.contMDiff
  have hW₁ : IsOpen W₁ := hU.preimage hψ₁.continuous
  have h0W : (0 : ℂ × ℝ) ∈ W₁ := by simp [W₁, e, hs₀, hzU]
  have hB : ∀ p ∈ W₁, ContDiffAt ℝ ∞ B p := fun p hp =>
    contMDiffAt_iff_contDiffAt.1 ((hh.contMDiffAt (hU.mem_nhds hp)).comp p (hψ₁ p))
  set T := fderiv ℝ B 0
  set a := T (0, 1)
  have ha : a ≠ 0 := by
    have d1 : HasDerivAt (fun θ => B (0, θ)) a 0 :=
      ((hB 0 h0W).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
        ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).prodMk (hasDerivAt_id 0)) rfl
    have d2 := (differentiableAt_of_deriv_ne_zero hreg).hasDerivAt.comp_of_eq 0
      (hasDerivAt_arctan 0) arctan_zero.symm
    have e2 : (fun t => h (σ (z₀ * Circle.exp t, 0))) ∘ arctan = fun θ => B (0, θ) := by
      funext θ
      simp [B, e, Circle.exp_add, hs₀]
    rw [e2] at d2
    rw [d1.unique d2]
    simpa using hreg
  -- a squeeze of the disc makes the remainder small
  let φ : ContDiffBump (0 : ℂ × ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hφ : ContDiff ℝ ∞ φ := φ.contDiff
  obtain ⟨C, hC⟩ := (hφ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (φ.hasCompactSupport.fderiv ℝ)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set k : ℝ := 1 / (4 * (C + 1))
  have hk : 0 < k := by positivity
  set b : ℝ := k / (|a⁻¹| * ‖T‖ + 1)
  have hb : 0 < b := by positivity
  have hbk : b * (|a⁻¹| * ‖T‖) < k := by
    have : b * (|a⁻¹| * ‖T‖ + 1) = k := div_mul_cancel₀ k (by positivity)
    nlinarith
  let L : ℂ × ℝ →L[ℝ] ℂ × ℝ :=
    (b • ContinuousLinearMap.fst ℝ ℂ ℝ).prod (ContinuousLinearMap.snd ℝ ℂ ℝ)
  set R : ℂ × ℝ → ℝ := fun p => a⁻¹ * B (L p) - p.2
  have hR : ∀ p ∈ L ⁻¹' W₁, ContDiffAt ℝ ∞ R p := fun p hp =>
    (contDiffAt_const.mul ((hB _ hp).comp p L.contDiff.contDiffAt)).sub contDiffAt_snd
  have h0L : (0 : ℂ × ℝ) ∈ L ⁻¹' W₁ := by rw [mem_preimage, map_zero]; exact h0W
  have hDR : ‖fderiv ℝ R 0‖ < k := by
    have d : HasFDerivAt R (a⁻¹ • T.comp L - ContinuousLinearMap.snd ℝ ℂ ℝ) 0 :=
      (((show HasFDerivAt B T (L 0) by
        rw [map_zero]
        exact ((hB 0 h0W).differentiableAt (by simp)).hasFDerivAt).comp 0
          L.hasFDerivAt).const_mul a⁻¹).sub hasFDerivAt_snd
    rw [d.fderiv]
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      fun q => ?_) hbk
    obtain ⟨w, t⟩ := q
    have hT : T (b • w, t) = b * T (w, 0) + t * a := by
      rw [show ((b • w, t) : ℂ × ℝ) = b • (w, (0 : ℝ)) + t • ((0 : ℂ), (1 : ℝ)) by simp,
        map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    calc ‖(a⁻¹ • T.comp L - ContinuousLinearMap.snd ℝ ℂ ℝ) (w, t)‖
        = b * (|a⁻¹| * |T (w, 0)|) := by
          simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.coe_snd', smul_eq_mul]
          rw [show T (L (w, t)) = b * T (w, 0) + t * a from hT,
            show a⁻¹ * (b * T (w, 0) + t * a) - t = b * (a⁻¹ * T (w, 0)) by field_simp; ring,
            Real.norm_eq_abs, abs_mul, abs_of_pos hb, abs_mul]
      _ ≤ b * (|a⁻¹| * (‖T‖ * ‖(w, t)‖)) := by
          gcongr
          refine (T.le_opNorm _).trans ?_
          gcongr
          simp [Prod.norm_mk]
      _ = _ := by ring
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    ((((hR 0 h0L).fderiv_right (m := 0) (by simp)).continuousAt.norm.eventually_lt
      continuousAt_const hDR).and ((hW₁.preimage L.continuous).mem_nhds h0L))
  set ρ := ε / 4
  have hρ : 0 < ρ := by positivity
  set K := closedBall (0 : ℂ × ℝ) (2 * ρ)
  have hKε : ∀ p ∈ K, ‖fderiv ℝ R p‖ < k ∧ p ∈ L ⁻¹' W₁ := fun p hp =>
    hball (lt_of_le_of_lt (mem_closedBall.1 hp) (by simp only [ρ]; linarith))
  have hR0 : R 0 = 0 := by simp [R, B, e, hs₀, h0]
  have hRK : ∀ p ∈ K, |R p| ≤ k * (2 * ρ) := fun p hp => by
    have := (convex_closedBall (0 : ℂ × ℝ) (2 * ρ)).norm_image_sub_le_of_norm_fderiv_le
      (fun q hq => (hR q (hKε q hq).2).differentiableAt (by simp))
      (fun q hq => (hKε q hq).1.le) (mem_closedBall_self (by positivity)) hp
    rw [hR0, sub_zero, sub_zero, Real.norm_eq_abs] at this
    exact this.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hp) hk.le)
  set v : ℂ × ℝ → ℝ := fun p => φ (ρ⁻¹ • p) * R p
  have hv0 : ∀ p ∉ K, v p = 0 := fun p hp => by
    refine mul_eq_zero_of_left (φ.zero_of_le_dist ?_) _
    rw [dist_zero_right, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hρ,
      le_inv_mul_iff₀ hρ]
    rw [mem_closedBall_zero_iff, not_le] at hp
    show ρ * 2 ≤ _
    linarith
  have hvf : ∀ p ∉ K, v =ᶠ[𝓝 p] fun _ => 0 := fun p hp =>
    eventually_of_mem (isClosed_closedBall.isOpen_compl.mem_nhds hp) hv0
  have hscale : ∀ p, HasFDerivAt (fun q : ℂ × ℝ => φ (ρ⁻¹ • q))
      ((fderiv ℝ φ (ρ⁻¹ • p)).comp (ρ⁻¹ • ContinuousLinearMap.id ℝ (ℂ × ℝ))) p := fun p =>
    (hφ.differentiable (by simp) _).hasFDerivAt.comp p ((hasFDerivAt_id p).const_smul ρ⁻¹)
  have hv : ContDiff ℝ ∞ v := contDiff_iff_contDiffAt.2 fun p => by
    by_cases hp : p ∈ K
    · exact ((hφ.comp (contDiff_id.const_smul ρ⁻¹)).contDiffAt).mul (hR p (hKε p hp).2)
    · exact contDiffAt_const.congr_of_eventuallyEq (hvf p hp)
  have hDv : ∀ p, ‖fderiv ℝ v p‖ ≤ 1 / 2 := fun p => by
    by_cases hp : p ∈ K
    · have d : HasFDerivAt v _ p :=
        (hscale p).mul ((hR p (hKε p hp).2).differentiableAt (by simp)).hasFDerivAt
      rw [d.fderiv]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg φ.nonneg]
      have h1 : ‖(fderiv ℝ φ (ρ⁻¹ • p)).comp (ρ⁻¹ • ContinuousLinearMap.id ℝ (ℂ × ℝ))‖ ≤
          C * ρ⁻¹ := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        refine mul_le_mul (hC _) ?_ (norm_nonneg _) hC0
        rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hρ]
        exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
      calc φ (ρ⁻¹ • p) * ‖fderiv ℝ R p‖ + |R p| * _
          ≤ 1 * k + k * (2 * ρ) * (C * ρ⁻¹) := add_le_add
            (mul_le_mul φ.le_one (hKε p hp).1.le (norm_nonneg _) zero_le_one)
            (mul_le_mul (hRK p hp) h1 (norm_nonneg _) (by positivity))
        _ = (2 * C + 1) / (4 * (C + 1)) := by simp only [k]; field_simp; ring
        _ ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
    · rw [(hvf p hp).fderiv_eq]
      simp
  obtain ⟨g, hg⟩ := exists_diffeomorph_fibre hv fun p w => by
    refine ((fderiv ℝ v p).le_of_opNorm_le (hDv p) _).trans (le_of_eq ?_)
    simp [Prod.norm_mk]
  have hgK : ∀ p ∉ K, g p = p := fun p hp => by simp [hg, hv0 p hp]
  have hg0 : g 0 = 0 := by simp [hg, v, hR0]
  -- carried to the manifold
  set ψ : ℂ × ℝ → M := fun p => σ (e b p)
  have hψl : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ ψ := fun p =>
    (isLocalDiffeomorph_angle s₀ hb.ne' p).comp _ _ (hσ _)
  have hψi : Injective ψ := fun p q hpq =>
    Prod.ext (smul_right_injective ℂ hb.ne' (congrArg Prod.snd (hσi hpq) :))
      (heI _ _ (congrArg Prod.fst (hσi hpq) :))
  have hψL : ∀ p, ψ p = σ (e 1 (L p)) := fun p => by simp [ψ, e, L]
  have hψ0 : ψ 0 = σ (z₀, 0) := by simp [ψ, e, hs₀]
  set Φ := Manifold.extendDiffeomorph hψi hψl g (isCompact_closedBall 0 (2 * ρ)) hgK
  have hΦ : ∀ p, Φ (ψ p) = ψ (g p) :=
    Manifold.extendDiffeomorph_apply hψi hψl g (isCompact_closedBall 0 (2 * ρ)) hgK
  have hΦs : ∀ p, Φ.symm (ψ p) = ψ (g.symm p) := fun p => by
    conv_lhs => rw [← g.apply_symm_apply p, ← hΦ, Φ.symm_apply_apply]
  have hout : ∀ x, x ∉ ψ '' K → Φ x = x := fun x hx =>
    Manifold.extend_comp_id_of_notMem hψi hgK hx
  have hgs : ∀ p, (g.symm p).1 = p.1 := fun p => by
    conv_rhs => rw [← g.apply_symm_apply p, hg]
  refine ⟨Φ, fun x hx => hout x ?_, ?_, fun z => ?_, ?_⟩
  · rintro ⟨p, hp, rfl⟩
    exact hx (hψL p ▸ (hKε p hp).2)
  · rw [← hψ0, hΦ, hg0]
  · by_cases hz : σ (z, 0) ∈ ψ '' K
    · obtain ⟨p, -, hp⟩ := hz
      have hp1 : p.1 = 0 := by simpa [e, hb.ne'] using congrArg Prod.snd (hσi hp)
      refine ⟨(e b (g.symm p)).1, ?_⟩
      rw [← hp, hΦs]
      exact congrArg σ (Prod.ext rfl (by simp [e, hgs, hp1]))
    · refine ⟨z, ?_⟩
      conv_lhs => rw [← hout _ hz, Φ.symm_apply_apply]
  · have heb := (isLocalDiffeomorph_angle s₀ hb.ne').isLocalHomeomorph.map_nhds_eq (0 : ℂ × ℝ)
    rw [show ((z₀, (0 : ℂ)) : Circle × ℂ) = (Circle.exp (s₀ + arctan (0 : ℂ × ℝ).2),
      b • (0 : ℂ × ℝ).1) by simp [hs₀], ← heb, eventually_map]
    have hgc : Tendsto g.symm (𝓝 0) (𝓝 0) := by
      have := (g.symm.continuous.tendsto 0)
      rwa [show g.symm 0 = 0 by conv_lhs => rw [← hg0, g.symm_apply_apply]] at this
    filter_upwards [hgc.eventually (closedBall_mem_nhds (0 : ℂ × ℝ) hρ)] with p hp
    set q := g.symm p
    have hq : φ (ρ⁻¹ • q) = 1 := φ.one_of_mem_closedBall <| by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hρ,
        inv_mul_le_iff₀ hρ]
      simpa [φ] using mem_closedBall_zero_iff.1 hp
    have hp2 : p.2 = a⁻¹ * B (L q) := by
      conv_lhs => rw [← g.apply_symm_apply p, hg]
      show q.2 + v q = _
      simp only [v, hq, one_mul, R]
      ring
    show h (Φ.symm (ψ p)) = 0 ↔ Circle.exp (s₀ + arctan p.2) = z₀
    rw [hΦs, hψL, show h (σ (e 1 (L q))) = B (L q) from rfl]
    refine ⟨fun h1 => by simp [hp2, h1, hs₀], fun h1 => ?_⟩
    have := heI p.2 0 (by simpa [hs₀] using h1)
    rw [hp2] at this
    exact (mul_eq_zero.1 this).resolve_left (inv_ne_zero ha)

/-- A sphere with a smooth collar, bounding no ball, gives one that meets a thin tube about a
circle exactly in the discs over finitely many points of the circle. -/
theorem exists_sphere_meeting_tube_in_discs (hσ : IsOpenEmbedding σ)
    (hσd : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ σ)
    {c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M} (hc : IsOpenEmbedding c)
    (hcd : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ c)
    (hb : ¬ BoundsBall (range fun u => c (u, 0))) :
    ∃ (c' : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M) (Z : Finset Circle) (ε : ℝ),
      IsOpenEmbedding c' ∧ IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ c' ∧
      ¬ BoundsBall (range fun u => c' (u, 0)) ∧ 0 < ε ∧
      ∀ z w, ‖w‖ < ε → (σ (z, w) ∈ range (fun u => c' (u, 0)) ↔ z ∈ Z) := by
  classical
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  have hcore : Continuous fun z : Circle => σ (z, 0) := hσ.continuous.comp (by fun_prop)
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) :=
    ⟨(⟨EuclideanSpace.single 0 1, by simp⟩, 0)⟩
  -- a regular level of the height along the core
  set G : ℝ → ℝ := fun s => (invFun c (σ (Circle.exp s, 0))).2
  set U₀ := (fun s => σ (Circle.exp s, 0)) ⁻¹' range c
  have hht : ∀ t₀ : ℝ, ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun x => (invFun c x).2 - t₀) (range c) := by
    rintro t₀ _ ⟨q, rfl⟩
    refine ((hcd q).contMDiffAt_comp_iff_o.1 ?_).contMDiffWithinAt
    exact ((contMDiffAt_snd (I := 𝓡 2) (J := 𝓘(ℝ))).sub
      (contMDiffAt_const (c := t₀))).congr_of_eventuallyEq
      (.of_forall fun p => by simp [leftInverse_invFun hc.injective p])
  have hG : ∀ s ∈ U₀, DifferentiableAt ℝ G s := fun s hs => by
    have h1 := ((hht 0).contMDiffAt (hc.isOpen_range.mem_nhds hs)).comp s
      ((hσd.contMDiff.comp (contMDiff_circleExp.prodMk contMDiff_const)) s)
    simpa [G, Function.comp_def] using
      (contMDiffAt_iff_contDiffAt.1 h1).differentiableAt (by simp)
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, ∀ s ∈ U₀, G s = t₀ → deriv G s ≠ 0 := by
    by_contra! hne
    have hnull := volume_iUnion_critical_eq_zero (ι := Unit) (f := fun _ => G) (s := fun _ => U₀)
      fun _ => hG
    have hu : G '' {s | s ∈ U₀ ∧ deriv G s = 0} = univ := eq_univ_of_forall fun t =>
      let ⟨s, hs, hst, hs0⟩ := hne t; ⟨s, ⟨hs, hs0⟩, hst⟩
    rw [iUnion_const, hu, Real.volume_univ] at hnull
    exact ENNReal.top_ne_zero hnull
  set c₁ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M := fun p => c (p.1, p.2 + t₀)
  let τ : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ :=
    ⟨Equiv.addRight t₀, (contDiff_id.add contDiff_const).contMDiff,
      (contDiff_id.add contDiff_const).contMDiff⟩
  have hc₁ : IsOpenEmbedding c₁ :=
    hc.comp ((Homeomorph.refl _).prodCongr τ.toHomeomorph).isOpenEmbedding
  have hc₁d : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ c₁ := fun p =>
    ((Diffeomorph.refl (𝓡 2) _ ∞).prodCongr τ).isLocalDiffeomorph p |>.comp _ _ (hcd _)
  have hb₁ : ¬ BoundsBall (range fun u => c₁ (u, 0)) := fun hB => by
    obtain ⟨Ψ, hΨ⟩ := exists_homeomorph_collar_level hc t₀
    have := hB.image Ψ
    rw [← range_comp] at this
    exact hb (by simpa [Function.comp_def, c₁, hΨ] using this)
  set Q := range fun u => c₁ (u, 0)
  have hQ : IsClosed Q :=
    (isCompact_range (hc₁.continuous.comp (Continuous.prodMk_left (0 : ℝ)))).isClosed
  set h : M → ℝ := fun x => (invFun c x).2 - t₀
  have hQh : ∀ x, x ∈ Q ↔ x ∈ range c ∧ h x = 0 := fun x => by
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨⟨_, rfl⟩, by simp [h, c₁, leftInverse_invFun hc.injective (u, t₀)]⟩
    · rintro ⟨⟨⟨u, t⟩, rfl⟩, hx⟩
      refine ⟨u, ?_⟩
      simp only [h, leftInverse_invFun hc.injective (u, t), sub_eq_zero] at hx
      simp [c₁, hx]
  -- the crossings are isolated, so finitely many
  set Z₀ : Set Circle := {z | σ (z, 0) ∈ Q}
  have hreg : ∀ z ∈ Z₀, deriv (fun t => h (σ (z * Circle.exp t, 0))) 0 ≠ 0 := fun z hz => by
    obtain ⟨hz1, hz2⟩ := (hQh _).1 hz
    have hd : deriv G (Complex.arg (z : ℂ)) ≠ 0 :=
      ht₀ _ (by simpa [U₀, Circle.exp_arg] using hz1)
        (by simpa [G, Circle.exp_arg, h, sub_eq_zero] using hz2)
    rw [show (fun t => h (σ (z * Circle.exp t, 0))) =
        fun t => G (Complex.arg (z : ℂ) + t) - t₀ from funext fun t => by
      simp [G, h, Circle.exp_add, Circle.exp_arg]]
    rw [deriv_sub_const, deriv_comp_const_add]
    simpa using hd
  have hiso : ∀ z ∈ Z₀, ∀ᶠ z' in 𝓝 z, z' ∈ Z₀ → z' = z := fun z hz => by
    have hd := (differentiableAt_of_deriv_ne_zero (hreg z hz)).hasDerivAt.eventually_ne
      (c := 0) (hreg z hz)
    have hex := TQFT.isLocalDiffeomorph_circleExp.isLocalHomeomorph.map_nhds_eq
      (Complex.arg (z : ℂ))
    rw [Circle.exp_arg] at hex
    rw [← hex, eventually_map]
    have hsub : Tendsto (fun s => s - Complex.arg (z : ℂ)) (𝓝 (Complex.arg (z : ℂ))) (𝓝 0) :=
      (continuous_id.sub continuous_const).tendsto' _ _ (sub_self _)
    filter_upwards [hsub.eventually (eventually_nhdsWithin_iff.1 hd)] with s hs hsZ
    by_contra hne
    refine hs (show s - Complex.arg (z : ℂ) ≠ 0 from fun h0 => hne ?_) ?_
    · rw [sub_eq_zero.1 h0, Circle.exp_arg]
    · have : z * Circle.exp (s - Complex.arg (z : ℂ)) = Circle.exp s := by
        conv_rhs => rw [show s = Complex.arg (z : ℂ) + (s - Complex.arg (z : ℂ)) by ring,
          Circle.exp_add, Circle.exp_arg]
      simpa [this] using ((hQh _).1 hsZ).2
  have hZf : Z₀.Finite := by
    obtain ⟨t, -, hsub⟩ := (hQ.preimage hcore).isCompact.elim_nhds_subcover
      (fun z => {z' | z' ∈ Z₀ → z' = z}) hiso
    refine t.finite_toSet.subset fun z hz => ?_
    obtain ⟨x, hx, hxz⟩ := mem_iUnion₂.1 (hsub hz)
    exact (hxz hz) ▸ hx
  set Z := hZf.toFinset
  have hZ : ∀ z, z ∈ Z ↔ σ (z, 0) ∈ Q := fun z => hZf.mem_toFinset
  -- disjoint neighbourhoods of the crossings
  obtain ⟨V, hV, hVd⟩ := (hZf.image fun z => σ (z, (0 : ℂ))).t2_separation
  set U : Circle → Set M := fun z => V (σ (z, 0)) ∩ range c
  have hU : ∀ z, IsOpen (U z) := fun z => (hV _).2.inter hc.isOpen_range
  have hzU : ∀ z ∈ Z, σ (z, 0) ∈ U z := fun z hz =>
    ⟨(hV _).1, ((hQh _).1 ((hZ z).1 hz)).1⟩
  have hUd : ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → Disjoint (U z) (U z') := fun z hz z' hz' hne =>
    (hVd (mem_image_of_mem _ (hZf.mem_toFinset.1 hz)) (mem_image_of_mem _ (hZf.mem_toFinset.1 hz'))
      fun he => hne
        (congrArg Prod.fst (hσ.injective he) :)).mono inter_subset_left inter_subset_left
  -- straighten one crossing after another
  have hall : ∀ S ⊆ Z, ∃ Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, (∀ x, (∀ z ∈ S, x ∉ U z) → Φ x = x) ∧
      (∀ z ∈ Z, Φ (σ (z, 0)) = σ (z, 0)) ∧ (∀ z, ∃ z', Φ.symm (σ (z, 0)) = σ (z', 0)) ∧
      ∀ z ∈ S, ∀ᶠ q in 𝓝 (z, (0 : ℂ)), (h (Φ.symm (σ q)) = 0 ↔ q.1 = z) := by
    intro S hS
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨Diffeomorph.refl (𝓡 3) M ∞, fun _ _ => rfl, fun _ _ => rfl, fun z => ⟨z, rfl⟩,
        by simp⟩
    | @insert a S haS ih =>
      obtain ⟨haZ, hSZ⟩ := Finset.insert_subset_iff.1 hS
      obtain ⟨Φ, hout, hfix, hsymm, hgood⟩ := ih hSZ
      obtain ⟨Φa, houta, hfixa, hsymma, hgooda⟩ := exists_diffeomorph_straighten_crossing hσd
        hσ.injective (hU a) (hzU a haZ) (h := h) ((hht t₀).mono inter_subset_right)
        ((hQh _).1 ((hZ a).1 haZ)).2 (hreg a (hZf.mem_toFinset.1 haZ))
      refine ⟨Φ.trans Φa, fun x hx => ?_, fun z hz => ?_, fun z => ?_, fun z hz => ?_⟩
      · show Φa (Φ x) = x
        rw [hout x fun z hz => hx z (Finset.mem_insert_of_mem hz),
          houta x (hx a (Finset.mem_insert_self a S))]
      · show Φa (Φ (σ (z, 0))) = σ (z, 0)
        rw [hfix z hz]
        rcases eq_or_ne z a with rfl | hne
        · exact hfixa
        · exact houta _ (disjoint_left.1 (hUd z hz a haZ hne) (hzU z hz))
      · obtain ⟨z₁, hz₁⟩ := hsymma z
        obtain ⟨z₂, hz₂⟩ := hsymm z₁
        exact ⟨z₂, by show Φ.symm (Φa.symm _) = _; rw [hz₁, hz₂]⟩
      · show ∀ᶠ q in 𝓝 (z, (0 : ℂ)), (h (Φ.symm (Φa.symm (σ q))) = 0 ↔ q.1 = z)
        rcases Finset.mem_insert.1 hz with rfl | hzS
        · have hT : Tendsto (fun q => Φa.symm (σ q)) (𝓝 (z, (0 : ℂ))) (𝓝 (σ (z, 0))) :=
            (Φa.symm.continuous.comp hσ.continuous).tendsto' _ _
              (by show Φa.symm (σ (z, 0)) = _; conv_lhs => rw [← hfixa, Φa.symm_apply_apply])
          filter_upwards [hgooda, hT.eventually ((hU z).mem_nhds (hzU z haZ))] with q hq hqU
          have hfix' : Φ (Φa.symm (σ q)) = Φa.symm (σ q) := hout _ fun z' hz' =>
            disjoint_left.1 (hUd z haZ z' (hSZ hz') fun he => haS (he ▸ hz')) hqU
          rwa [show Φ.symm (Φa.symm (σ q)) = Φa.symm (σ q) by
            conv_lhs => rw [← hfix', Φ.symm_apply_apply]]
        · filter_upwards [hgood z hzS, hσ.continuous.continuousAt.eventually_mem
            ((hU z).mem_nhds (hzU z (hSZ hzS)))] with q hq hqU
          have hfix' : Φa (σ q) = σ q := houta _
            (disjoint_left.1 (hUd z (hSZ hzS) a haZ fun he => haS (he ▸ hzS)) hqU)
          rwa [show Φa.symm (σ q) = σ q by conv_lhs => rw [← hfix', Φa.symm_apply_apply]]
  obtain ⟨Φ, -, hfix, hsymm, hgood⟩ := hall Z Finset.Subset.rfl
  set c' := Φ ∘ c₁
  have hQ' : range (fun u => c' (u, 0)) = Φ.toHomeomorph '' Q := by rw [← range_comp]; rfl
  have hmem : ∀ x, x ∈ range (fun u => c' (u, 0)) ↔ Φ.symm x ∈ Q := fun x => by
    rw [hQ', Homeomorph.image_eq_preimage_symm]; rfl
  have hev : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ z ∈ (univ : Set Circle),
      (σ (z, w) ∈ range (fun u => c' (u, 0)) ↔ z ∈ Z) := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun z₀ _ => ?_
    simp only [hmem]
    have hT : Tendsto (fun q : ℂ × Circle => (q.2, q.1)) (𝓝 (0, z₀)) (𝓝 (z₀, 0)) :=
      continuous_swap.tendsto' _ _ rfl
    have h2 : ∀ᶠ q : ℂ × Circle in 𝓝 (0, z₀), q.2 ∉ (Z.erase z₀ : Set Circle) :=
      ((Z.erase z₀).finite_toSet.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds
        (Finset.notMem_erase z₀ Z)
    by_cases hz : z₀ ∈ Z
    · have hc0 : Φ.symm (σ (z₀, 0)) ∈ range c := by
        conv in Φ.symm _ => rw [← hfix z₀ hz, Φ.symm_apply_apply]
        exact (hzU z₀ hz).2
      filter_upwards [hT.eventually (hgood z₀ hz),
        hT.eventually ((Φ.symm.continuous.comp hσ.continuous).continuousAt.eventually_mem
          (hc.isOpen_range.mem_nhds hc0)), h2] with q hq hqc hq2
      rw [hQh]
      refine ⟨fun h1 => by rwa [hq.1 h1.2], fun h1 => ⟨hqc, hq.2 ?_⟩⟩
      exact by_contra fun hne => hq2 (Finset.mem_erase.2 ⟨hne, h1⟩)
    · have hnQ : Φ.symm (σ (z₀, 0)) ∉ Q := fun hQ0 => by
        obtain ⟨z', hz'⟩ := hsymm z₀
        have hz'Z : z' ∈ Z := (hZ z').2 (hz' ▸ hQ0)
        have := congrArg Φ hz'
        rw [Φ.apply_symm_apply, hfix z' hz'Z] at this
        exact hz ((show z₀ = z' from congrArg Prod.fst (hσ.injective this)) ▸ hz'Z)
      filter_upwards
        [hT.eventually ((Φ.symm.continuous.comp hσ.continuous).continuousAt.eventually_mem
          (hQ.isOpen_compl.mem_nhds hnQ)), h2] with q hq hq2
      refine iff_of_false hq fun h1 => hz ?_
      rwa [show q.2 = z₀ from by_contra fun hne => hq2 (Finset.mem_erase.2 ⟨hne, h1⟩)] at h1
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨c', Z, ε, Φ.toHomeomorph.isOpenEmbedding.comp hc₁,
    fun p => (hc₁d p).comp _ _ (Φ.isLocalDiffeomorph _), fun hB => hb₁ ?_, hε,
    fun z w hw => hball (by rwa [dist_zero_right]) z (mem_univ z)⟩
  have := hB.image Φ.toHomeomorph.symm
  rwa [hQ', Homeomorph.image_symm, Homeomorph.preimage_image] at this

end Canon
