/-
Functions of a tube about an arc.
-/
import Canon.Lemmas.Manifold.DomainFunction
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.Manifold3.ArcStabilisation

/-!
# Functions of a tube

A tube about an arc that leaves the domain `H₁` and returns to it has two functions on the whole
manifold: a function `u` of the domain, which in the tube is `t (1 - t)` for the length `t`, and a
function `q` which in the tube is the square of the distance from the axis.

## Main definitions

* `Manifold3.ArcStabilisation.IsTubeFunctions H₁ n Q u q`: the functions `u` and `q` belong to the
  tube `n` about an arc outside `H₁`.

## Main results

* `Manifold3.ArcStabilisation.exists_isTubeFunctions`: such functions exist.
-/

open Set Filter Function Metric Topology
open Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.ArcStabilisation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The functions `u` and `q` belong to the tube `n` about an arc outside the domain `H₁`: near the
points of `Q` they are `t (1 - t)` and the square of the distance from the axis. -/
structure IsTubeFunctions (H₁ : Set M) (n : ℝ × ℂ → M) (Q : Set (ℝ × ℂ)) (u q : M → ℝ) : Prop where
  /-- The function of the domain is smooth. -/
  contMDiff_fst : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u
  /-- The function of the distance is smooth. -/
  contMDiff_snd : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q
  /-- The zeros of the function of the domain are regular. -/
  mfderiv_ne_zero : ∀ x, u x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x ≠ 0
  /-- The function of the domain cuts out the domain. -/
  nonpos_iff : ∀ x, u x ≤ 0 ↔ x ∈ H₁
  /-- Both functions in the tube. -/
  eventually_eq : ∀ p ∈ Q, ∀ᶠ z in 𝓝 p, u (n z) = z.1 * (1 - z.1) ∧ q (n z) = ‖z.2‖ ^ 2
  /-- The set contains the closed tube. -/
  subset : tubeCylinder ⊆ Q
  /-- Outside the domain the distance is small in the closed tube only. -/
  mem_image : ∀ x, 0 ≤ u x → q x ≤ 1 → x ∈ n '' tubeCylinder

variable {H₁ A : Set M} {O Q : Set (ℝ × ℂ)} {n : ℝ × ℂ → M} {u q : M → ℝ} {p : ℝ × ℂ}

/-- The rate of the function of the domain along a velocity of the tube. -/
theorem IsTubeFunctions.rate_fst (h : IsTubeFunctions H₁ n Q u q) (hp : p ∈ Q)
    (hn : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) n p) (e : ℝ × ℂ) :
    rate (𝓡 3) u (n p) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) n p e) = (1 - 2 * p.1) * e.1 := by
  have h1 : HasFDerivAt (u ∘ n) (p.1 • (-ContinuousLinearMap.fst ℝ ℝ ℂ) +
      (1 - p.1) • ContinuousLinearMap.fst ℝ ℝ ℂ) p :=
    (hasFDerivAt_fst.mul (hasFDerivAt_fst.const_sub 1)).congr_of_eventuallyEq
      ((h.eventually_eq p hp).mono fun z hz => hz.1)
  rw [rate_mfderiv (h.contMDiff_fst.mdifferentiableAt (by simp)) hn, h1.fderiv]
  simp
  ring

/-- The rate of the function of the distance along a velocity of the tube. -/
theorem IsTubeFunctions.rate_snd (h : IsTubeFunctions H₁ n Q u q) (hp : p ∈ Q)
    (hn : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) n p) (e : ℝ × ℂ) :
    rate (𝓡 3) q (n p) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) n p e) = 2 * inner ℝ p.2 e.2 := by
  have h1 : HasFDerivAt (q ∘ n) _ p :=
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℂ) (p := p)).norm_sq.congr_of_eventuallyEq
      ((h.eventually_eq p hp).mono fun z hz => hz.2)
  rw [rate_mfderiv (h.contMDiff_snd.mdifferentiableAt (by simp)) hn, h1.fderiv]
  simp
  ring

variable [IsManifold (𝓡 3) ∞ M] [T2Space M]

/-- **Functions of a tube exist.** -/
theorem exists_isTubeFunctions {f : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hf0 : ∀ x, f x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0) (hH : ∀ x, f x ≤ 0 ↔ x ∈ H₁)
    (hn : IsArcTube H₁ A O n) (hQ : IsCompact Q) (hQO : Q ⊆ O)
    (hsub : tubeCylinder ⊆ Q) : ∃ u q, IsTubeFunctions H₁ n Q u q := by
  obtain ⟨e, hes, het, rfl, he, he'⟩ :=
    exists_openPartialHomeomorph_of_injOn hn.isOpen hn.injOn hn.isLocalDiffeomorphAt
  have hU : IsOpen (e '' O) := het ▸ e.open_target
  have hK : IsCompact (e '' Q) := hQ.image_of_continuousOn (he.continuousOn.mono (hes ▸ hQO))
  rw [het] at he'
  have hg : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun x => (e.symm x).1 * (1 - (e.symm x).1)) (e '' O) :=
    (contDiff_fst.mul (contDiff_const.sub contDiff_fst)).contMDiff.comp_contMDiffOn he'
  have hq : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun x => ‖(e.symm x).2‖ ^ 2) (e '' O) :=
    (contDiff_snd.norm_sq ℝ).contMDiff.comp_contMDiffOn he'
  set g : M → ℝ := fun x => (e.symm x).1 * (1 - (e.symm x).1)
  have hge : ∀ p ∈ O, g (e p) = p.1 * (1 - p.1) := fun p hp => by
    simp only [g, e.left_inv (hes ▸ hp)]
  have hsign : ∀ x ∈ e '' O, f x ≤ 0 ↔ g x ≤ 0 := by
    rintro _ ⟨p, hp, rfl⟩
    rw [hH, hn.mem_iff p hp, hge p hp]
    constructor
    · rintro (h | h) <;> nlinarith
    · intro h
      by_contra! h1
      exact (mul_pos h1.1 (sub_pos.2 h1.2)).not_ge h
  have hg0 : ∀ x ∈ e '' O, g x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0 := by
    rintro _ ⟨p, hp, rfl⟩ h0
    refine mfderiv_ne_zero_iff.2 ⟨mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) e p ((1, 0) : ℝ × ℂ), ?_⟩
    rw [rate_mfderiv ((hg.contMDiffAt (hU.mem_nhds ⟨p, hp, rfl⟩)).mdifferentiableAt (by simp))
      ((hn.isLocalDiffeomorphAt p hp).contMDiffAt.mdifferentiableAt (by simp))]
    have h1 : HasFDerivAt (g ∘ e) (p.1 • (-ContinuousLinearMap.fst ℝ ℝ ℂ) +
        (1 - p.1) • ContinuousLinearMap.fst ℝ ℝ ℂ) p :=
      (hasFDerivAt_fst.mul (hasFDerivAt_fst.const_sub 1)).congr_of_eventuallyEq
        ((hn.isOpen.eventually_mem hp).mono hge)
    rw [h1.fderiv]
    rw [hge p hp] at h0
    rcases mul_eq_zero.1 h0 with h2 | h2
    · simp [h2]
    · simp [(sub_eq_zero.1 h2).symm]
  obtain ⟨u, hu, hu0, huf, huK⟩ :=
    exists_domainFunction_eq_nhdsSet hf hf0 hU hg hg0 hsign hK (image_mono hQO)
  obtain ⟨q, χ, hqs, -, hχI, hχ0, hqχ, hqK⟩ :=
    exists_contMDiff_eq_nhdsSet (contMDiff_const (c := (2 : ℝ))) hU hq hK (image_mono hQO)
  refine ⟨u, q, hu, hqs, hu0, fun x => (huf x).trans (hH x), fun p hp => ?_, hsub,
    fun x hx hqx => ?_⟩
  · have hpO := hQO hp
    have h1 := (mem_nhdsSet_iff_forall.1 (huK.and hqK)) (e p) ⟨p, hp, rfl⟩
    filter_upwards [(hn.isLocalDiffeomorphAt p hpO).contMDiffAt.continuousAt.eventually h1,
      hn.isOpen.mem_nhds hpO] with z hz hzO
    exact ⟨hz.1.trans (hge z hzO), hz.2.trans (by rw [e.left_inv (hes ▸ hzO)])⟩
  · by_cases hxU : x ∈ e '' O
    · have h0 : 0 ≤ g x := by
        by_contra! h1
        have h2 : u x = 0 := le_antisymm ((huf x).2 ((hsign x hxU).2 h1.le)) hx
        exact h1.ne (eq_zero_of_sign_eq (hu.mdifferentiableAt (by simp))
          (hg.contMDiffAt (hU.mem_nhds hxU)).continuousAt h2 (hu0 x h2)
          ((hU.eventually_mem hxU).mono fun y hy => (huf y).trans (hsign y hy)))
      obtain ⟨p, hp, rfl⟩ := hxU
      rw [hge p hp] at h0
      refine ⟨p, ⟨⟨?_, ?_⟩, mem_closedBall_zero_iff.2 ?_⟩, rfl⟩
      · by_contra! h1
        nlinarith
      · by_contra! h1
        nlinarith
      · by_contra! h1
        rw [hqχ, e.left_inv (hes ▸ hp)] at hqx
        have h2 : 0 < ‖p.2‖ ^ 2 - 1 := by nlinarith
        rcases (hχI (e p)).2.eq_or_lt with h3 | h3
        · rw [h3] at hqx
          linarith
        · linarith [mul_nonneg (hχI (e p)).1 h2.le]
    · rw [hqχ, (hχ0 x hxU).self_of_nhds] at hqx
      norm_num at hqx

end Manifold3.ArcStabilisation
