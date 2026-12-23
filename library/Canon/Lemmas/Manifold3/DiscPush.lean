/-
Pushing part of an immersed planar domain across a disc of a surface of three-space.
-/
import Canon.Lemmas.Manifold3.LevelCirclePush
import Canon.Lemmas.Schoenflies.Smooth.Presented
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Pushing across a disc of a surface

Let an embedded planar domain in three-space meet a subset `S` in circles, transversally at the
one bounding the smooth planar disc `β`, and let a smooth disc `α` of `S` with the same boundary
meet the domain there only.  Coordinates `Φ (z, t)` near `α` are chosen which on the circle
restrict to the domain itself; the part of the domain within a slightly larger disc is replaced by
the image of a profile surface at positive height `t`, so it no longer meets `S`.

## Main results

* `Manifold3.DiscPush.exists_profile`: the profile surface.
* `Manifold3.DiscPush.exists_coordinates`: the coordinates near the disc.
* `Manifold3.exists_push_across_disc`: the new domain.
-/

open Set Metric Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

namespace DiscPush

open CirclePush (dot cross)

/-- The profile surface: a map of the plane into the product of the closed disc with the line that
is the disc at positive height near the origin, is the unit circle moved up by `‖w‖ - 1` beyond
radius `1 + η`, stays above height `0`, and is an immersion, injective on a ball. -/
theorem exists_profile {η : ℝ} (hη : 0 < η) :
    ∃ P : ℂ → ℂ × ℝ, ContDiff ℝ ∞ P ∧ Injective P ∧
      (∀ w, Injective (fderiv ℝ P w)) ∧ (∀ w, 0 < (P w).2) ∧
      (∀ w, ‖w‖ ≤ 1 + η → ‖(P w).1‖ ≤ 1 ∧ (P w).2 ≤ η) ∧
      ∀ w, 1 + η / 2 ≤ ‖w‖ → P w = ((‖w‖⁻¹ : ℝ) • w, ‖w‖ - 1) := by
  set μ : ℝ → ℝ := fun r => Real.smoothTransition ((r - (1 + η / 4)) / (η / 4)) with hμdef
  have hμs : ContDiff ℝ ∞ μ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hμ0 : ∀ r, r ≤ 1 + η / 4 → μ r = 0 := fun r hr =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hμ1 : ∀ r, 1 + η / 2 ≤ r → μ r = 1 := fun r hr =>
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hμn : ∀ r, 0 ≤ μ r := fun r => Real.smoothTransition.nonneg _
  have hμl : ∀ r, μ r ≤ 1 := fun r => Real.smoothTransition.le_one _
  have hμm : Monotone μ := fun r s hrs =>
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by linarith))
  have hμpos : ∀ r, 0 < μ r → 1 + η / 4 < r := fun r hr => by
    by_contra h
    rw [hμ0 r (not_lt.1 h)] at hr
    exact lt_irrefl 0 hr
  set c : ℝ := (1 + η)⁻¹
  have hc : 0 < c := inv_pos.2 (by linarith)
  set k : ℝ → ℝ := fun r => (1 - μ r) * c + μ r * r⁻¹ with hkdef
  set τ : ℝ → ℝ := fun r => (1 - μ r) * (η / 8) + μ r * (r - 1) with hτdef
  have hτpos : ∀ r, 0 < τ r := fun r => by
    rcases (hμn r).eq_or_lt with h | h
    · simp only [τ, ← h]
      linarith
    · have h1 := hμpos r h
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 (hμl r)) (by linarith))
        (mul_pos h (by linarith))
  have hkpos : ∀ r, 0 < k r := fun r => by
    rcases (hμn r).eq_or_lt with h | h
    · simp only [k, ← h]
      linarith
    · have h1 := hμpos r h
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 (hμl r)) hc.le)
        (mul_pos h (inv_pos.2 (by linarith)))
  set P : ℂ → ℂ × ℝ := fun w => (k ‖w‖ • w, τ ‖w‖) with hPdef
  have hlin : ∀ w : ℂ, ‖w‖ < 1 + η / 4 → P =ᶠ[𝓝 w] fun v => (c • v, η / 8) := fun w hw => by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hw] with v hv
    simp [P, k, τ, hμ0 _ (le_of_lt (show ‖v‖ < 1 + η / 4 from hv))]
  have hks : ∀ r : ℝ, r ≠ 0 → ContDiffAt ℝ ∞ k r := fun r hr =>
    (((contDiff_const.sub hμs).mul contDiff_const).contDiffAt).add
      (hμs.contDiffAt.mul (contDiffAt_id.inv hr))
  have hτs : ContDiff ℝ ∞ τ :=
    ((contDiff_const.sub hμs).mul contDiff_const).add (hμs.mul (contDiff_id.sub contDiff_const))
  have hPs : ∀ w, ContDiffAt ℝ ∞ P w := fun w => by
    rcases eq_or_ne w 0 with rfl | hw
    · exact ((contDiff_const_smul c).contDiffAt.prodMk contDiffAt_const).congr_of_eventuallyEq
        (hlin 0 (by rw [norm_zero]; linarith))
    · exact (((hks _ (norm_ne_zero_iff.2 hw)).comp w (contDiffAt_norm ℝ hw)).smul
        contDiffAt_id).prodMk (hτs.contDiffAt.comp w (contDiffAt_norm ℝ hw))
  have hR : ∀ w : ℂ, ‖(P w).1‖ = k ‖w‖ * ‖w‖ := fun w => by
    simp [P, abs_of_pos (hkpos ‖w‖)]
  refine ⟨P, contDiff_iff_contDiffAt.2 hPs, ?_, fun w => ?_, fun w => hτpos _,
    fun w hw => ⟨?_, ?_⟩, fun w hw => ?_⟩
  · intro v w hvw
    have h1 : k ‖v‖ * ‖v‖ = k ‖w‖ * ‖w‖ := by rw [← hR, ← hR, hvw]
    have h2 : τ ‖v‖ = τ ‖w‖ := congrArg Prod.snd hvw
    suffices hr : ‖v‖ = ‖w‖ by
      have h3 : k ‖v‖ • v = k ‖v‖ • w := by
        have := congrArg Prod.fst hvw
        simpa [P, hr] using this
      exact smul_right_injective ℂ (hkpos _).ne' h3
    clear hvw
    wlog hle : ‖v‖ ≤ ‖w‖ generalizing v w
    · exact (this h1.symm h2.symm (le_of_not_ge hle)).symm
    rcases (hμn ‖w‖).eq_or_lt with hw | hw
    · have hv : μ ‖v‖ = 0 := le_antisymm (hw ▸ hμm hle) (hμn _)
      simp only [k, hv, ← hw] at h1
      simpa [hc.ne'] using h1
    · by_contra hne
      have hlt : ‖v‖ < ‖w‖ := hle.lt_of_ne hne
      have hw1 := hμpos _ hw
      have hmm := hμm hle
      rcases (hμn ‖v‖).eq_or_lt with hv | hv
      · simp only [τ, ← hv] at h2
        nlinarith [mul_pos hw (show 0 < ‖w‖ - 1 - η / 8 by linarith)]
      · simp only [τ] at h2
        nlinarith [mul_pos hv (sub_pos.2 hlt),
          mul_nonneg (sub_nonneg.2 hmm) (show 0 ≤ ‖w‖ - 1 - η / 8 by linarith)]
  · by_cases hw : ‖w‖ < 1 + η / 4
    · have hd : HasFDerivAt (fun v : ℂ => (c • v, η / 8))
          ((c • ContinuousLinearMap.id ℝ ℂ).prod (0 : ℂ →L[ℝ] ℝ)) w :=
        ((hasFDerivAt_id w).const_smul c).prodMk (hasFDerivAt_const _ w)
      rw [(hlin w hw).fderiv_eq, hd.fderiv]
      intro a b hab
      have := congrArg Prod.fst hab
      exact smul_right_injective ℂ hc.ne' (by simpa using this)
    · have hw0 : w ≠ 0 := fun h => hw (by rw [h, norm_zero]; linarith)
      set r := ‖w‖
      have hr : 0 < r := norm_pos_iff.2 hw0
      have hkd := ((hks r hr.ne').differentiableAt (by simp)).hasDerivAt
      have hτd := ((hτs.differentiable (by simp)) r).hasDerivAt
      have hnd := ((contDiffAt_norm (n := 1) ℝ hw0).differentiableAt (by simp)).hasFDerivAt
      set N := fderiv ℝ (fun v : ℂ => ‖v‖) w
      have hk1 : HasFDerivAt (fun v : ℂ => k ‖v‖) (deriv k r • N) w :=
        HasDerivAt.comp_hasFDerivAt (h₂ := k) (f := fun v : ℂ => ‖v‖) w hkd hnd
      have hτ1 : HasFDerivAt (fun v : ℂ => τ ‖v‖) (deriv τ r • N) w :=
        HasDerivAt.comp_hasFDerivAt (h₂ := τ) (f := fun v : ℂ => ‖v‖) w hτd hnd
      have hd : HasFDerivAt P
          ((k r • ContinuousLinearMap.id ℝ ℂ + (deriv k r • N).smulRight w).prod (deriv τ r • N)) w :=
        (hk1.smul (hasFDerivAt_id w)).prodMk hτ1
      rw [hd.fderiv, injective_iff_map_eq_zero]
      intro v hv
      have e1 : k r • v + (deriv k r * N v) • w = 0 := by simpa using congrArg Prod.fst hv
      have e2 : deriv τ r * N v = 0 := by simpa using congrArg Prod.snd hv
      suffices h0 : deriv k r * N v = 0 by
        rw [h0, zero_smul, add_zero] at e1
        exact (smul_eq_zero.1 e1).resolve_left (hkpos r).ne'
      rcases mul_eq_zero.1 e2 with h | h
      swap
      · rw [h, mul_zero]
      -- where the height is stationary the profile is linear
      have hμd := ((hμs.differentiable (by simp)) r).hasDerivAt
      have hτ' : deriv τ r = deriv μ r * (r - 1 - η / 8) + μ r := by
        refine ((((hasDerivAt_const r (1 : ℝ)).sub hμd).mul_const (η / 8)).add
          (hμd.mul ((hasDerivAt_id r).sub_const 1))).deriv.trans ?_
        simp
        ring
      have hμ' : 0 ≤ deriv μ r := hμm.deriv_nonneg
      have hr4 : 1 + η / 4 ≤ r := not_lt.1 hw
      rw [hτ'] at h
      have h1 : μ r = 0 :=
        le_antisymm (by nlinarith [mul_nonneg hμ' (show 0 ≤ r - 1 - η / 8 by linarith)]) (hμn r)
      have h2 : deriv μ r = 0 := by
        rw [h1, add_zero] at h
        exact (mul_eq_zero.1 h).resolve_right (by intro h'; linarith)
      have hk' : deriv k r = 0 := by
        refine ((((hasDerivAt_const r (1 : ℝ)).sub hμd).mul_const c).add
          (hμd.mul (hasDerivAt_inv hr.ne'))).deriv.trans ?_
        simp [h1, h2]
      rw [hk', zero_mul]
  · rw [hR]
    have h1 : ‖w‖ * c ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by linarith)]
      exact hw
    rcases (hμn ‖w‖).eq_or_lt with h | h
    · simp only [k, ← h]
      linarith
    · have h2 := hμpos _ h
      have h3 : ‖w‖⁻¹ * ‖w‖ = 1 := inv_mul_cancel₀ (by linarith)
      simp only [k]
      nlinarith [hμl ‖w‖, mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 (hμl ‖w‖))]
  · show τ ‖w‖ ≤ η
    simp only [τ]
    nlinarith [hμl ‖w‖, hμn ‖w‖,
      mul_nonneg (hμn ‖w‖) (show 0 ≤ η - (‖w‖ - 1) by linarith)]
  · simp [P, k, τ, hμ1 _ hw]

/-- Coordinates near a disc of a subset of space which on the rim follow a given collar crossing
the subset: their zero height is the disc and nearby only zero heights lie in the subset. -/
theorem exists_coordinates {S : Set (EuclideanSpace ℝ (Fin 3))}
    {α g : ℂ → EuclideanSpace ℝ (Fin 3)} {Oα Og : Set ℂ} (hOα : IsOpen Oα)
    (hα : closedBall 0 1 ⊆ Oα) (hαs : ContDiffOn ℝ ∞ α Oα) (hαi : InjOn α Oα)
    (hαd : ∀ z ∈ Oα, Injective (fderiv ℝ α z))
    (hαo : ∀ W ⊆ Oα, IsOpen W → ∃ V, IsOpen V ∧ α '' W = V ∩ S)
    (hOg : IsOpen Og) (hg : sphere 0 1 ⊆ Og) (hgs : ContDiffOn ℝ ∞ g Og)
    (heq : ∀ u ∈ sphere (0 : ℂ) 1, α u = g u)
    (htr : ∀ u ∈ sphere (0 : ℂ) 1, fderiv ℝ g u u ∉ range (fderiv ℝ α u)) :
    ∃ (Φ : ℂ × ℝ → EuclideanSpace ℝ (Fin 3)) (N : Set (ℂ × ℝ)), IsOpen N ∧
      closedBall 0 1 ×ˢ ({0} : Set ℝ) ⊆ N ∧ ContDiffOn ℝ ∞ Φ N ∧ InjOn Φ N ∧
      (∀ p ∈ N, Injective (fderiv ℝ Φ p)) ∧ (∀ p ∈ N, Φ p ∈ S → p.2 = 0) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) = α z) ∧
      ∀ u ∈ sphere (0 : ℂ) 1, ∀ t, Φ (u, t) = g ((1 + t) • u) := by
  set n : ℂ → EuclideanSpace ℝ (Fin 3) := fun z =>
    cross (fderiv ℝ α z 1) (fderiv ℝ α z Complex.I)
  have hdα : ContDiffOn ℝ ∞ (fderiv ℝ α) Oα := hαs.fderiv_of_isOpen hOα le_rfl
  have hns : ContDiffOn ℝ ∞ n Oα := by
    have h : ∀ v : ℂ, ∀ i : Fin 3, ContDiffOn ℝ ∞ (fun z => fderiv ℝ α z v i) Oα := fun v i =>
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp_contDiffOn
        (hdα.clm_apply contDiffOn_const)
    rw [contDiffOn_euclidean]
    intro i
    fin_cases i <;> simp [n, cross]
    · exact ((h 1 1).mul (h Complex.I 2)).sub ((h 1 2).mul (h Complex.I 1))
    · exact ((h 1 2).mul (h Complex.I 0)).sub ((h 1 0).mul (h Complex.I 2))
    · exact ((h 1 0).mul (h Complex.I 1)).sub ((h 1 1).mul (h Complex.I 0))
  have hsplit : ∀ z v, fderiv ℝ α z v =
      v.re • fderiv ℝ α z 1 + v.im • fderiv ℝ α z Complex.I := fun z v => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    simp [Complex.real_smul]
  have hndot : ∀ z v, dot (n z) (fderiv ℝ α z v) = 0 := fun z v => by
    rw [hsplit z v]
    simp [n, dot, cross]
    ring
  -- a vector orthogonal to the normal is tangent
  have htan : ∀ z ∈ Oα, ∀ p, dot (n z) p = 0 → p ∈ range (fderiv ℝ α z) := by
    intro z hz p hp
    set A := (fderiv ℝ α z).toLinearMap
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ, ∀ q, ℓ q = dot (n z) q :=
      ⟨(n z 0) • (EuclideanSpace.proj (0 : Fin 3) : _ →L[ℝ] ℝ).toLinearMap +
        (n z 1) • (EuclideanSpace.proj (1 : Fin 3) : _ →L[ℝ] ℝ).toLinearMap +
        (n z 2) • (EuclideanSpace.proj (2 : Fin 3) : _ →L[ℝ] ℝ).toLinearMap, fun q => by
          simp [dot]⟩
    by_contra hp'
    have hn : n z ≠ 0 := by
      intro h0
      have hc := hαd z hz
      set a := fderiv ℝ α z 1
      set b := fderiv ℝ α z Complex.I
      have hab : ∀ i, (cross a b) i = 0 := fun i => by
        have := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q i) h0
        simpa [n] using this
      have e0 := hab 0; have e1 := hab 1; have e2 := hab 2
      simp [cross] at e0 e1 e2
      have ha : a ≠ 0 := fun h => one_ne_zero (hc (h.trans (map_zero _).symm))
      obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
        by_contra! h
        exact ha (by ext i; simpa using h i)
      have hcomb : a i • b = b i • a := by
        ext j
        fin_cases i <;> fin_cases j <;> simp <;> linarith
      have h2 : fderiv ℝ α z (a i • Complex.I - b i • (1 : ℂ)) = 0 := by
        rw [map_sub, map_smul, map_smul]
        exact sub_eq_zero.2 hcomb
      have h3 := congrArg Complex.im (hc (h2.trans (map_zero _).symm))
      simp at h3
      exact hi h3
    have hle : LinearMap.range A ⊔ Submodule.span ℝ {p} ≤ LinearMap.ker ℓ := by
      refine sup_le ?_ ((Submodule.span_singleton_le_iff_mem _ _).2 (by simpa [hℓ] using hp))
      rintro _ ⟨v, rfl⟩
      simpa [hℓ, A] using hndot z v
    have h2 : Module.finrank ℝ (LinearMap.range A) = 2 := by
      rw [LinearMap.finrank_range_of_inj (hαd z hz), Complex.finrank_real_complex]
    have h3 : LinearMap.range A < LinearMap.range A ⊔ Submodule.span ℝ {p} :=
      lt_of_le_of_ne le_sup_left fun h => hp' (by
        have := Submodule.mem_sup_right (S := LinearMap.range A)
          (Submodule.mem_span_singleton_self (R := ℝ) p)
        rw [← h] at this
        exact this)
    have h4 := Submodule.finrank_lt_finrank_of_lt h3
    have h5 := Submodule.finrank_mono hle
    have h6 := Submodule.finrank_le (LinearMap.ker ℓ)
    rw [finrank_euclideanSpace_fin] at h6
    have h7 : LinearMap.ker ℓ ≠ ⊤ := fun h => hn (by
      have : ℓ (n z) = 0 := LinearMap.mem_ker.1 (h ▸ Submodule.mem_top)
      rw [hℓ] at this
      ext i
      simp [dot] at this
      have := mul_self_nonneg (n z 0)
      have := mul_self_nonneg (n z 1)
      have := mul_self_nonneg (n z 2)
      fin_cases i <;> simp <;> nlinarith)
    have h8 : Module.finrank ℝ (LinearMap.ker ℓ) < 3 := by
      simpa using Submodule.finrank_lt h7
    omega
  have hnn : ∀ z ∈ Oα, 0 < dot (n z) (n z) := fun z hz => by
    have h0 : 0 ≤ dot (n z) (n z) := by
      simp only [dot]
      nlinarith [mul_self_nonneg (n z 0), mul_self_nonneg (n z 1), mul_self_nonneg (n z 2)]
    refine h0.lt_of_ne fun h => ?_
    obtain ⟨v, hv⟩ := htan z hz (n z) h.symm
    have hn0 : n z = 0 := by
      ext i
      simp [dot] at h
      fin_cases i <;> simp <;>
        nlinarith [mul_self_nonneg (n z 0), mul_self_nonneg (n z 1), mul_self_nonneg (n z 2)]
    have hall : ∀ p, p ∈ range (fderiv ℝ α z) := fun p => htan z hz p (by simp [hn0, dot])
    have := LinearMap.finrank_range_le (fderiv ℝ α z).toLinearMap
    rw [show LinearMap.range (fderiv ℝ α z).toLinearMap = ⊤ from eq_top_iff.2 fun p _ => hall p,
      finrank_top, finrank_euclideanSpace_fin, Complex.finrank_real_complex] at this
    omega
  -- the side of the collar
  set s : ℂ → ℝ := fun z => dot (n z) (fderiv ℝ g ((‖z‖⁻¹ : ℝ) • z) ((‖z‖⁻¹ : ℝ) • z))
  set A : Set ℂ := (Oα ∩ {0}ᶜ) ∩ (fun z : ℂ => (‖z‖⁻¹ : ℝ) • z) ⁻¹' Og
  have hnormed : ContinuousOn (fun z : ℂ => (‖z‖⁻¹ : ℝ) • z) {0}ᶜ :=
    (continuous_norm.continuousOn.inv₀ fun z hz => norm_ne_zero_iff.2 hz).smul continuousOn_id
  have hA : IsOpen A :=
    (hnormed.mono inter_subset_right).isOpen_inter_preimage (hOα.inter isOpen_compl_singleton) hOg
  have hsA : ContinuousOn s A := by
    have hd : Continuous fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
        dot q.1 q.2 := by unfold dot; fun_prop
    have hu := hnormed.mono (show A ⊆ {0}ᶜ from fun z hz => hz.1.2)
    exact hd.comp_continuousOn ((hns.continuousOn.mono fun z hz => hz.1.1).prodMk
      (((hgs.continuousOn_fderiv_of_isOpen hOg (by simp)).comp hu fun z hz => hz.2).clm_apply hu))
  have hnorm1 : ∀ u ∈ sphere (0 : ℂ) 1, (‖u‖⁻¹ : ℝ) • u = u := fun u hu => by
    rw [mem_sphere_zero_iff_norm.1 hu, inv_one, one_smul]
  have hsA' : sphere 0 1 ⊆ A := fun u hu => ⟨⟨hα (sphere_subset_closedBall hu),
    fun h => by simp [show u = 0 from h] at hu⟩, by
      show (‖u‖⁻¹ : ℝ) • u ∈ Og
      rw [hnorm1 u hu]; exact hg hu⟩
  have hs0 : ∀ u ∈ sphere (0 : ℂ) 1, s u ≠ 0 := fun u hu h => htr u hu (by
    refine htan u (hα (sphere_subset_closedBall hu)) _ ?_
    rw [← h]
    simp only [s, hnorm1 u hu])
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, ∀ u ∈ sphere (0 : ℂ) 1, 0 < σ * s u := by
    by_cases hp : ∀ u ∈ sphere (0 : ℂ) 1, 0 < s u
    · exact ⟨1, fun u hu => by rw [one_mul]; exact hp u hu⟩
    push Not at hp
    obtain ⟨u₀, hu₀, hle⟩ := hp
    refine ⟨-1, fun u hu => ?_⟩
    by_contra h
    have hpre := ((isPreconnected_sphere (by simp [Complex.rank_real_complex]) (0 : ℂ) 1).image s
      (hsA.mono hsA')).ordConnected
    obtain ⟨v, hv, hv0⟩ := hpre.out (mem_image_of_mem s hu₀) (mem_image_of_mem s hu)
      (show (0 : ℝ) ∈ Icc (s u₀) (s u) from ⟨hle, by linarith⟩)
    exact hs0 v hv hv0
  obtain ⟨δ, hδ, hδA⟩ := (isCompact_sphere (0 : ℂ) 1).exists_cthickening_subset_open
    ((continuousOn_const.mul hsA).isOpen_inter_preimage hA isOpen_Ioi)
    fun u hu => ⟨hsA' hu, show 0 < σ * s u from hσ u hu⟩
  -- the cut-off
  set ρ := min δ (1 / 2)
  have hρ : 0 < ρ := lt_min hδ (by norm_num)
  let χ : ContDiffBump (1 : ℝ) := ⟨ρ / 2, ρ, half_pos hρ, half_lt_self hρ⟩
  set b : ℂ → ℝ := fun z => χ ‖z‖
  have hb0 : ∀ z : ℂ, ρ ≤ |‖z‖ - 1| → b z = 0 := fun z hz =>
    χ.zero_of_le_dist (by rwa [Real.dist_eq])
  have hbA : ∀ z : ℂ, |‖z‖ - 1| ≤ ρ → z ∈ A ∧ 0 < σ * s z := fun z hz => by
    have hz0 : z ≠ 0 := by
      rintro rfl
      have : ρ ≤ 1 / 2 := min_le_right _ _
      simp at hz
      linarith
    have hzs : (‖z‖⁻¹ : ℝ) • z ∈ sphere (0 : ℂ) 1 :=
      mem_sphere_zero_iff_norm.2 (by simp [hz0])
    refine hδA (mem_cthickening_of_dist_le z _ δ _ hzs ?_)
    rw [dist_eq_norm, show z - (‖z‖⁻¹ : ℝ) • z = (1 - ‖z‖⁻¹ : ℝ) • z by rw [sub_smul, one_smul],
      norm_smul, Real.norm_eq_abs, ← abs_of_nonneg (norm_nonneg z), ← abs_mul, abs_norm, sub_mul,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hz0), one_mul]
    exact hz.trans (min_le_left _ _)
  obtain ⟨δg, hδg, hδgO⟩ := (isCompact_sphere (0 : ℂ) 1).exists_cthickening_subset_open hOg hg
  set Φ : ℂ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p => α p.1 +
    b p.1 • (g ((1 + p.2) • ((‖p.1‖⁻¹ : ℝ) • p.1)) - g ((‖p.1‖⁻¹ : ℝ) • p.1)) +
    ((1 - b p.1) * σ * p.2) • n p.1 with hΦdef
  set D : Set (ℂ × ℝ) := Oα ×ˢ Ioo (-δg) δg
  have hD : IsOpen D := hOα.prod isOpen_Ioo
  have hgmem : ∀ (u : ℂ) (t : ℝ), u ∈ sphere (0 : ℂ) 1 → |t| < δg → (1 + t) • u ∈ Og :=
    fun u t hu ht => hδgO (mem_cthickening_of_dist_le _ u δg _ hu (by
      rw [dist_eq_norm, add_smul, one_smul, add_sub_cancel_left, norm_smul,
        mem_sphere_zero_iff_norm.1 hu, mul_one, Real.norm_eq_abs]
      exact ht.le))
  have hΦs : ContDiffOn ℝ ∞ Φ D := by
    rintro ⟨z, t⟩ ⟨hz, ht⟩
    refine ContDiffAt.contDiffWithinAt ?_
    have hbs : ∀ w : ℂ, w ≠ 0 → ContDiffAt ℝ ∞ b w := fun w hw =>
      χ.contDiff.contDiffAt.comp w (contDiffAt_norm ℝ hw)
    have h1 : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => α p.1) (z, t) :=
      (hαs.contDiffAt (hOα.mem_nhds hz)).comp _ contDiffAt_fst
    have h3 : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => n p.1) (z, t) :=
      (hns.contDiffAt (hOα.mem_nhds hz)).comp _ contDiffAt_fst
    by_cases hzρ : z = 0
    · subst hzρ
      have hev : ∀ᶠ p : ℂ × ℝ in 𝓝 (0, t), b p.1 = 0 := by
        filter_upwards [(continuous_fst.tendsto ((0 : ℂ), t)).eventually
          (ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 2 by norm_num))] with p hp
        refine hb0 _ ?_
        have hp' : ‖p.1‖ < 1 / 2 := mem_ball_zero_iff.1 hp
        have hle : ρ ≤ 1 / 2 := min_le_right _ _
        rw [abs_sub_comm]
        exact hle.trans (by linarith [le_abs_self (1 - ‖p.1‖)])
      refine ((h1.add (((contDiffAt_const (c := σ)).mul contDiffAt_snd).smul h3))
        ).congr_of_eventuallyEq ?_
      filter_upwards [hev] with p hp
      simp [Φ, hp, mul_comm]
    · have hn1 : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => (‖p.1‖⁻¹ : ℝ) • p.1) (z, t) :=
        (((contDiffAt_norm ℝ hzρ).comp (z, t) contDiffAt_fst).inv
          (norm_ne_zero_iff.2 hzρ)).smul contDiffAt_fst
      have hzs : (‖z‖⁻¹ : ℝ) • z ∈ sphere (0 : ℂ) 1 :=
        mem_sphere_zero_iff_norm.2 (by simp [hzρ])
      have hb := (hbs z hzρ).comp (z, t) contDiffAt_fst
      exact (h1.add (hb.smul (((hgs.contDiffAt (hOg.mem_nhds (hgmem _ t hzs (abs_lt.2 ht)))).comp
        (z, t) ((contDiffAt_const.add contDiffAt_snd).smul hn1)).sub
          ((hgs.contDiffAt (hOg.mem_nhds (hg hzs))).comp (z, t) hn1)))).add
            ((((contDiffAt_const.sub hb).mul contDiffAt_const).mul contDiffAt_snd).smul h3)
  have hΦ0 : ∀ z, Φ (z, 0) = α z := fun z => by simp [Φ]
  have hΦu : ∀ u ∈ sphere (0 : ℂ) 1, ∀ t, Φ (u, t) = g ((1 + t) • u) := fun u hu t => by
    have hb1 : b u = 1 := χ.one_of_mem_closedBall (by
      rw [mem_sphere_zero_iff_norm.1 hu]
      exact mem_closedBall_self (half_pos hρ).le)
    simp only [Φ, hb1, hnorm1 u hu, heq u hu]
    simp
  -- the differential at height zero
  have hzero : ∀ z ∈ closedBall (0 : ℂ) 1, ((z, 0) : ℂ × ℝ) ∈ D := fun z hz =>
    ⟨hα hz, neg_lt_zero.2 hδg, hδg⟩
  have hinj0 : ∀ z ∈ closedBall (0 : ℂ) 1, Injective (fderiv ℝ Φ (z, 0)) := by
    intro z hz
    have hd := ((hΦs.contDiffAt (hD.mem_nhds (hzero z hz))).differentiableAt (by simp)).hasFDerivAt
    set L := fderiv ℝ Φ (z, 0)
    set v' := (‖z‖⁻¹ : ℝ) • z
    set X := b z • fderiv ℝ g v' v' + ((1 - b z) * σ) • n z
    have hL1 : L.comp (ContinuousLinearMap.inl ℝ ℂ ℝ) = fderiv ℝ α z := by
      refine (hd.comp z (hasFDerivAt_prodMk_left z 0)).unique ?_
      exact ((hαs.contDiffAt (hOα.mem_nhds (hα hz))).differentiableAt (by simp)).hasFDerivAt
        |>.congr_of_eventuallyEq (Eventually.of_forall fun w => hΦ0 w)
    have hX : 0 < σ * dot (n z) X ∧ HasDerivAt (fun t : ℝ => Φ (z, t)) X 0 := by
      have hlin : HasDerivAt (fun t : ℝ => ((1 - b z) * σ * t) • n z) (((1 - b z) * σ) • n z) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul ((1 - b z) * σ)).smul_const (n z)
      have hσ0 : σ ≠ 0 := fun h => by
        have := hσ 1 (by simp)
        rw [h, zero_mul] at this
        exact lt_irrefl 0 this
      have hdotX : σ * dot (n z) X = b z * (σ * s z) + (1 - b z) * (σ ^ 2 * dot (n z) (n z)) := by
        simp [X, s, dot, v']
        ring
      by_cases hb : b z = 0
      · refine ⟨?_, ?_⟩
        · rw [hdotX, hb]
          have := hnn z (hα hz)
          simp
          positivity
        · simpa [Φ, X, hb] using hlin.const_add (α z)
      · obtain ⟨⟨⟨-, hz0⟩, -⟩, hsz⟩ := hbA z (le_of_lt (not_le.1 fun h => hb (hb0 z h)))
        have hzs : v' ∈ sphere (0 : ℂ) 1 :=
          mem_sphere_zero_iff_norm.2 (by simp [v', show z ≠ 0 from hz0])
        refine ⟨?_, ?_⟩
        · rw [hdotX]
          have h1 : 0 < b z := lt_of_le_of_ne χ.nonneg (Ne.symm hb)
          have h2 : b z ≤ 1 := χ.le_one
          nlinarith [hnn z (hα hz), mul_pos h1 hsz, sq_nonneg σ,
            mul_nonneg (sub_nonneg.2 h2) (mul_nonneg (sq_nonneg σ) (hnn z (hα hz)).le)]
        · have hl : HasDerivAt (fun t : ℝ => (1 + t) • v') v' 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const v'
          have hgd : HasFDerivAt g (fderiv ℝ g v') ((1 + (0 : ℝ)) • v') := by
            rw [add_zero, one_smul]
            exact ((hgs.contDiffAt (hOg.mem_nhds (hg hzs))).differentiableAt (by simp)).hasFDerivAt
          exact ((((hgd.comp_hasDerivAt 0 hl).sub_const (g v')).const_smul (b z)).const_add
            (α z)).add hlin
    have hL2 : L (0, 1) = X :=
      (hd.comp_hasDerivAt 0 ((hasDerivAt_const 0 z).prodMk (hasDerivAt_id 0))).unique hX.2
    rw [injective_iff_map_eq_zero]
    rintro ⟨v, r⟩ h0
    have hsum : fderiv ℝ α z v + r • X = 0 := by
      rw [← hL1, ← hL2, ← map_smul, ContinuousLinearMap.comp_apply, ← map_add]
      simpa using h0
    have hr : r = 0 := by
      have h1 := congrArg (fun q => dot (n z) q) hsum
      have h2 := hndot z v
      simp [dot] at h1 h2
      have h3 : r * dot (n z) X = 0 := by
        simp only [dot]
        linear_combination h1 - h2
      rcases mul_eq_zero.1 h3 with h | h
      · exact h
      · rw [h, mul_zero] at hX
        exact absurd hX.1 (lt_irrefl 0)
    subst hr
    rw [zero_smul, add_zero] at hsum
    have hv : v = 0 := hαd z (hα hz) (hsum.trans (map_zero _).symm)
    simp [hv]
  -- a good neighbourhood
  set D' : Set (ℂ × ℝ) := D ∩ fderiv ℝ Φ ⁻¹' {L | Injective L}
  have hD' : IsOpen D' := by
    refine (hΦs.continuousOn_fderiv_of_isOpen hD (by simp)).isOpen_inter_preimage hD ?_
    simpa [LinearMap.ker_eq_bot] using
      (ContinuousLinearMap.isOpen_injective (𝕜 := ℝ) (E := ℂ × ℝ) (F := EuclideanSpace ℝ (Fin 3)))
  have hK : closedBall (0 : ℂ) 1 ×ˢ ({0} : Set ℝ) ⊆ D' := by
    rintro ⟨z, t⟩ ⟨hz, rfl⟩
    exact ⟨hzero z hz, hinj0 z hz⟩
  obtain ⟨U₀, hU₀, hU₀i⟩ := InjOn.exists_mem_nhdsSet (f := Φ)
    (s := closedBall (0 : ℂ) 1 ×ˢ ({0} : Set ℝ))
    (by
      rintro ⟨z, t⟩ ⟨hz, rfl⟩ ⟨z', t'⟩ ⟨hz', rfl⟩ h
      rw [hΦ0, hΦ0] at h
      exact Prod.ext (hαi (hα hz) (hα hz') h) rfl)
    ((isCompact_closedBall _ _).prod isCompact_singleton)
    (fun p hp => (hΦs.contDiffAt (hD.mem_nhds (hK hp).1)).continuousAt)
    fun p hp => by
      obtain ⟨hpD, hpi⟩ := hK hp
      have hfin : Module.finrank ℝ (ℂ × ℝ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
        simp [Complex.finrank_real_complex]
      let E := (LinearEquiv.ofBijective (fderiv ℝ Φ p).toLinearMap ⟨hpi,
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1 hpi⟩
        ).toContinuousLinearEquiv
      have hs : HasStrictFDerivAt Φ (E : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) p := by
        rw [show (E : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) = fderiv ℝ Φ p from
          ContinuousLinearMap.ext fun v => rfl]
        exact (hΦs.contDiffAt (hD.mem_nhds hpD)).hasStrictFDerivAt (by simp)
      refine ⟨_, (hs.toOpenPartialHomeomorph Φ).open_source.mem_nhds
        hs.mem_toOpenPartialHomeomorph_source, ?_⟩
      have := (hs.toOpenPartialHomeomorph Φ).injOn
      rwa [hs.toOpenPartialHomeomorph_coe] at this
  obtain ⟨U₁, hU₁, hKU, hU₁s⟩ := mem_nhdsSet_iff_exists.1 hU₀
  set N₀ := U₁ ∩ D'
  have hN₀ : IsOpen N₀ := hU₁.inter hD'
  -- there the subset is at height zero
  set W : Set ℂ := Oα ∩ (fun z : ℂ => (z, (0 : ℝ))) ⁻¹' N₀
  obtain ⟨V, hV, hVW⟩ := hαo W inter_subset_left
    (hOα.inter (hN₀.preimage (continuous_id.prodMk continuous_const)))
  refine ⟨Φ, N₀ ∩ Φ ⁻¹' V, (hΦs.continuousOn.mono fun p hp => hp.2.1).isOpen_inter_preimage hN₀ hV,
    fun p hp => ⟨⟨hKU hp, hK hp⟩, ?_⟩, hΦs.mono fun p hp => hp.1.2.1,
    hU₀i.mono fun p hp => hU₁s hp.1.1, fun p hp => hp.1.2.2, fun p hp hpS => ?_,
    fun z _ => hΦ0 z, hΦu⟩
  · obtain ⟨z, t⟩ := p
    obtain ⟨hz, rfl : t = 0⟩ := id hp
    show Φ (z, 0) ∈ V
    rw [hΦ0]
    exact (hVW.subset (mem_image_of_mem α (show z ∈ W from ⟨hα hz, hKU hp, hK hp⟩))).1
  · obtain ⟨w, hw, hwp⟩ := hVW.superset ⟨hp.2, hpS⟩
    rw [← hΦ0] at hwp
    exact (congrArg Prod.snd (hU₀i (hU₁s hw.2.1) (hU₁s hp.1.1) hwp)).symm

end DiscPush

open DiscPush

/-- **Pushing across a disc.**  An embedded planar domain `f` on `F` crosses `S` along the rim of
the planar disc `β`, the rim of the disc `α` of `S` which it meets nowhere else.  Then another one
agrees with it away from the disc `β` and meets `S` where it does, the disc `β` left out. -/
theorem exists_push_across_disc {S : Set (EuclideanSpace ℝ (Fin 3))}
    {α : ℂ → EuclideanSpace ℝ (Fin 3)} {Oα : Set ℂ} (hOα : IsOpen Oα)
    (hα : closedBall 0 1 ⊆ Oα) (hαs : ContDiffOn ℝ ∞ α Oα) (hαi : InjOn α Oα)
    (hαd : ∀ z ∈ Oα, Injective (fderiv ℝ α z))
    (hαo : ∀ W ⊆ Oα, IsOpen W → ∃ V, IsOpen V ∧ α '' W = V ∩ S)
    {f : ℂ → EuclideanSpace ℝ (Fin 3)} {F O : Set ℂ} (hF : IsCompact F) (hO : IsOpen O)
    (hFO : F ⊆ O) (hf : ContDiffOn ℝ ∞ f O) (hfi : InjOn f F)
    (hfd : ∀ x ∈ F, Injective (fderiv ℝ f x))
    {β : ℂ → ℂ} {Oβ : Set ℂ} (hβ : ContDiff ℝ ∞ β) (hOβ : IsOpen Oβ)
    (hβO : closedBall 0 1 ⊆ Oβ) (hβi : InjOn β Oβ) (hβd : ∀ z ∈ Oβ, Injective (fderiv ℝ β z))
    (hβF : β '' closedBall 0 1 ⊆ interior F)
    (hrim : ∀ u ∈ sphere (0 : ℂ) 1, α u = f (β u))
    (htr : ∀ u ∈ sphere (0 : ℂ) 1, fderiv ℝ (f ∘ β) u u ∉ range (fderiv ℝ α u))
    (hclean : α '' closedBall 0 1 ∩ f '' F ⊆ α '' sphere 0 1) :
    ∃ f' : ℂ → EuclideanSpace ℝ (Fin 3), ContDiffOn ℝ ∞ f' O ∧ InjOn f' F ∧
      (∀ x ∈ F, Injective (fderiv ℝ f' x)) ∧
      (∀ x ∈ F, (f' x ∈ S ↔ f x ∈ S ∧ x ∉ β '' closedBall 0 1)) ∧
      ∀ x ∈ F, f' x ∈ S → f' =ᶠ[𝓝 x] f := by
  classical
  set Og := Oβ ∩ β ⁻¹' interior F
  have hOg : IsOpen Og := hOβ.inter (isOpen_interior.preimage hβ.continuous)
  have hBOg : closedBall (0 : ℂ) 1 ⊆ Og := fun z hz => ⟨hβO hz, hβF (mem_image_of_mem β hz)⟩
  have hgF : ∀ z ∈ Og, β z ∈ F := fun z hz => interior_subset hz.2
  obtain ⟨Φ, N, hN, hBN, hΦs, hΦi, hΦd, hΦS, hΦ0, hΦu⟩ := exists_coordinates hOα hα hαs hαi hαd hαo
    hOg (sphere_subset_closedBall.trans hBOg)
    (hf.comp hβ.contDiffOn fun z hz => hFO (hgF z hz)) hrim htr
  -- the radius
  obtain ⟨δ₀, hδ₀, hδ₀O⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open hOg hBOg
  obtain ⟨δ₁, hδ₁, hδ₁N⟩ := ((isCompact_closedBall (0 : ℂ) 1).prod
    (isCompact_singleton (x := (0 : ℝ)))).exists_cthickening_subset_open hN hBN
  have hbox : ∀ (z : ℂ) (t : ℝ), ‖z‖ ≤ 1 → |t| ≤ δ₁ → (z, t) ∈ N := fun z t hz ht =>
    hδ₁N (mem_cthickening_of_dist_le _ (z, (0 : ℝ)) δ₁ _
      ⟨mem_closedBall_zero_iff.2 hz, rfl⟩ (by simpa [dist_prod_same_left, Real.dist_eq] using ht))
  set η₀ := min δ₀ δ₁ / 2
  have hη₀ : 0 < η₀ := half_pos (lt_min hδ₀ hδ₁)
  have hη₀δ : η₀ ≤ δ₁ := by
    have h1 : min δ₀ δ₁ ≤ δ₁ := min_le_right _ _
    simp only [η₀]
    linarith
  have hsub : closedBall (0 : ℂ) (1 + η₀) ⊆ Og := by
    refine Subset.trans ?_ hδ₀O
    rw [cthickening_closedBall hδ₀.le zero_le_one]
    refine closedBall_subset_closedBall ?_
    have : min δ₀ δ₁ ≤ δ₀ := min_le_left _ _
    simp only [η₀]
    linarith
  set A := β '' ball 0 (1 + η₀)
  have hdet : ∀ z ∈ Oβ, (fderiv ℝ β z).det ≠ 0 := fun z hz h => by
    have h' : LinearMap.det (fderiv ℝ β z).toLinearMap = 0 := h
    rw [LinearMap.det_eq_zero_iff_ker_ne_bot] at h'
    exact h' (LinearMap.ker_eq_bot.2 (hβd z hz))
  obtain ⟨e, hes, hec, he, he'⟩ := Schoenflies.exists_openPartialHomeomorph_of_contDiffOn hOβ
    hβ.contDiffOn hβi hdet
  have hAball : ∀ {z}, z ∈ ball (0 : ℂ) (1 + η₀) → z ∈ Og := fun hz =>
    hsub (ball_subset_closedBall hz)
  have hAsub : ball (0 : ℂ) (1 + η₀) ⊆ e.source := hes ▸ fun z hz => (hAball hz).1
  have hAo : IsOpen A := by
    rw [show A = e '' ball 0 (1 + η₀) by rw [hec]]
    exact e.isOpen_image_of_subset_source isOpen_ball hAsub
  -- what stays clear of the disc
  set rest := f '' (F \ A)
  have hrest : IsCompact rest :=
    (IsCompact.diff hF hAo).image_of_continuousOn (hf.continuousOn.mono (sdiff_subset.trans hFO))
  have hmiss : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) ∉ rest := by
    rintro z hz ⟨x, ⟨hxF, hxA⟩, hx⟩
    rw [hΦ0 z hz] at hx
    obtain ⟨u, hu, hu'⟩ := hclean ⟨mem_image_of_mem α hz, x, hxF, hx⟩
    have hxu : x = β u := hfi hxF (hgF u (hBOg (sphere_subset_closedBall hu)))
      (by rw [hx, ← hu', hrim u hu])
    exact hxA ⟨u, mem_ball_zero_iff.2 (by rw [mem_sphere_zero_iff_norm.1 hu]; linarith), hxu.symm⟩
  obtain ⟨δ₂, hδ₂, hδ₂O⟩ := ((isCompact_closedBall (0 : ℂ) 1).prod
    (isCompact_singleton (x := (0 : ℝ)))).exists_cthickening_subset_open
    (hΦs.continuousOn.isOpen_inter_preimage hN hrest.isClosed.isOpen_compl)
    (fun p hp => ⟨hBN hp, by
      obtain ⟨hz, ht⟩ := hp
      show Φ p ∈ restᶜ
      rw [show p = (p.1, 0) from Prod.ext rfl ht]
      exact hmiss _ hz⟩)
  set η := min η₀ δ₂ / 2
  have hη : 0 < η := half_pos (lt_min hη₀ hδ₂)
  have hηη₀ : η < η₀ := by
    have : min η₀ δ₂ ≤ η₀ := min_le_left _ _
    simp only [η]
    linarith
  have hηδ₂ : η ≤ δ₂ := by
    have : min η₀ δ₂ ≤ δ₂ := min_le_right _ _
    simp only [η]
    linarith
  obtain ⟨P, hP, hPi, hPd, hPpos, hPin, hPout⟩ := exists_profile hη
  have hPN : ∀ w ∈ ball (0 : ℂ) (1 + η₀), P w ∈ N := fun w hw => by
    rw [mem_ball_zero_iff] at hw
    by_cases hwη : ‖w‖ ≤ 1 + η
    · obtain ⟨h1, h2⟩ := hPin w hwη
      exact hbox _ _ h1 ((abs_of_pos (hPpos w)).le.trans (h2.trans (by linarith)))
    · rw [hPout w (by linarith)]
      refine hbox _ _ ?_ ?_
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)]
      · rw [abs_of_nonneg (by linarith)]
        linarith
  -- on the outer ring nothing changes
  have hring : ∀ w ∈ ball (0 : ℂ) (1 + η₀), 1 + η / 2 ≤ ‖w‖ → Φ (P w) = f (β w) := fun w _ hr => by
    have hw0 : w ≠ 0 := fun h => by rw [h, norm_zero] at hr; linarith
    rw [hPout w hr, hΦu _ (mem_sphere_zero_iff_norm.2 (by simp [hw0])), add_sub_cancel,
      smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hw0), one_smul]
    rfl
  set f' : ℂ → EuclideanSpace ℝ (Fin 3) := fun x => if x ∈ A then Φ (P (e.symm x)) else f x
  have hinA : ∀ x ∈ A, e.symm x ∈ ball (0 : ℂ) (1 + η₀) ∧ β (e.symm x) = x := by
    rintro _ ⟨w, hw, rfl⟩
    rw [← hec, e.left_inv (hAsub hw)]
    exact ⟨hw, rfl⟩
  set K := β '' closedBall 0 (1 + η / 2)
  have hKc : IsClosed K := ((isCompact_closedBall _ _).image hβ.continuous).isClosed
  have hKA : K ⊆ A := image_mono (closedBall_subset_ball (by linarith))
  have hoff : ∀ x ∈ Kᶜ, f' x = f x := fun x hx => by
    by_cases hxA : x ∈ A
    · obtain ⟨hw, hwx⟩ := hinA x hxA
      simp only [f', if_pos hxA]
      rw [hring _ hw, hwx]
      by_contra h
      exact hx ⟨_, mem_closedBall_zero_iff.2 (not_le.1 h).le, hwx⟩
    · exact if_neg hxA
  have hoff' : ∀ x ∈ Kᶜ, f' =ᶠ[𝓝 x] f := fun x hx =>
    eventually_of_mem (hKc.isOpen_compl.mem_nhds hx) hoff
  have hon : ∀ x ∈ A, f' =ᶠ[𝓝 x] Φ ∘ P ∘ e.symm := fun x hx =>
    eventually_of_mem (hAo.mem_nhds hx) fun y hy => if_pos hy
  have htgt : ∀ x ∈ A, x ∈ e.target := by
    rintro _ ⟨w, hw, rfl⟩
    rw [← hec]
    exact e.map_source (hAsub hw)
  have hmem : ∀ x ∈ A, f' x ∉ S := fun x hx hS => by
    simp only [f', if_pos hx] at hS
    exact (hPpos (e.symm x)).ne' (hΦS _ (hPN _ (hinA x hx).1) hS)
  have hsmA : ∀ x ∈ A, ContDiffAt ℝ ∞ (Φ ∘ P ∘ e.symm) x := fun x hx =>
    (hΦs.contDiffAt (hN.mem_nhds (hPN _ (hinA x hx).1))).comp x
      (hP.contDiffAt.comp x (he' x (htgt x hx)))
  refine ⟨f', fun x hx => ?_, ?_, fun x hx => ?_, fun x hx => ?_, fun x hx hS => ?_⟩
  · by_cases hxA : x ∈ A
    · exact ((hsmA x hxA).congr_of_eventuallyEq (hon x hxA)).contDiffWithinAt
    · exact ((hf.contDiffAt (hO.mem_nhds hx)).congr_of_eventuallyEq
        (hoff' x fun h => hxA (hKA h))).contDiffWithinAt
  · have hclear : ∀ x ∈ A, ∀ y ∈ F, y ∉ A → f' x ≠ f' y := by
      intro x hx y hy hyA h
      obtain ⟨hw, hwx⟩ := hinA x hx
      rw [hoff y fun h' => hyA (hKA h')] at h
      simp only [f', if_pos hx] at h
      by_cases hr : ‖e.symm x‖ ≤ 1 + η
      · obtain ⟨h1, h2⟩ := hPin _ hr
        have h3 := (hδ₂O (mem_cthickening_of_dist_le (P (e.symm x)) ((P (e.symm x)).1, (0 : ℝ)) δ₂ _
          ⟨mem_closedBall_zero_iff.2 h1, rfl⟩ (by
            rw [Prod.dist_eq]
            simp [abs_of_pos (hPpos (e.symm x)), h2.trans hηδ₂, hδ₂.le]))).2
        exact h3 (h ▸ mem_image_of_mem f ⟨hy, hyA⟩)
      · rw [hring _ hw (by linarith [not_le.1 hr]), hwx] at h
        exact hyA (hfi (hwx ▸ hgF _ (hAball hw)) hy h ▸ hx)
    intro x hx y hy h
    by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A
    · simp only [f', if_pos hxA, if_pos hyA] at h
      have h' := hPi (hΦi (hPN _ (hinA x hxA).1) (hPN _ (hinA y hyA).1) h)
      rw [← (hinA x hxA).2, h', (hinA y hyA).2]
    · exact absurd h (hclear x hxA y hy hyA)
    · exact absurd h.symm (hclear y hyA x hx hxA)
    · rw [hoff x fun h' => hxA (hKA h'), hoff y fun h' => hyA (hKA h')] at h
      exact hfi hx hy h
  · by_cases hxA : x ∈ A
    · have hd := ((hΦs.contDiffAt (hN.mem_nhds (hPN _ (hinA x hxA).1))).differentiableAt
        (by simp)).hasFDerivAt
      have hd2 := ((hP.differentiable (by simp)) (e.symm x)).hasFDerivAt
      have hd3 := ((he' x (htgt x hxA)).differentiableAt (by simp)).hasFDerivAt
      rw [(hon x hxA).fderiv_eq, show Φ ∘ P ∘ e.symm = (Φ ∘ P) ∘ e.symm from rfl,
        ((hd.comp _ hd2).comp x hd3).fderiv]
      refine ((hΦd _ (hPN _ (hinA x hxA).1)).comp (hPd _)).comp ?_
      intro a b hab
      have hβd' := ((hβ.differentiable (by simp)) (e.symm x)).hasFDerivAt
      have h1 := (hβd'.comp x hd3).unique ((hasFDerivAt_id x).congr_of_eventuallyEq
        (eventually_of_mem (e.open_target.mem_nhds (htgt x hxA)) fun y hy => by
          show β (e.symm y) = y
          rw [← hec]
          exact e.right_inv hy))
      exact (DFunLike.congr_fun h1 a).symm.trans
        ((congrArg (fderiv ℝ β (e.symm x)) hab).trans (DFunLike.congr_fun h1 b))
    · rw [(hoff' x fun h => hxA (hKA h)).fderiv_eq]
      exact hfd x hx
  · by_cases hxA : x ∈ A
    · refine iff_of_false (hmem x hxA) ?_
      rintro ⟨hS, hxc⟩
      obtain ⟨hw, hwx⟩ := hinA x hxA
      have hw1 : 1 < ‖e.symm x‖ := not_le.1 fun h =>
        hxc ⟨_, mem_closedBall_zero_iff.2 h, hwx⟩
      have hw2 : ‖e.symm x‖ < 1 + η₀ := mem_ball_zero_iff.1 hw
      set u := (‖e.symm x‖⁻¹ : ℝ) • e.symm x
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)]
      have h1 := hΦu u (mem_sphere_zero_iff_norm.2 hu) (‖e.symm x‖ - 1)
      rw [add_sub_cancel, smul_smul, mul_inv_cancel₀ (by linarith), one_smul] at h1
      have h2 := hΦS (u, ‖e.symm x‖ - 1)
        (hbox _ _ hu.le (by rw [abs_of_nonneg (by linarith)]; linarith))
        (by rw [h1, comp_apply, hwx]; exact hS)
      simp only at h2
      linarith
    · rw [hoff x fun h => hxA (hKA h)]
      exact (and_iff_left fun h =>
        hxA (image_mono (closedBall_subset_ball (by linarith)) h)).symm
  · exact hoff' x fun h => hmem x (hKA h) hS

end Manifold3
