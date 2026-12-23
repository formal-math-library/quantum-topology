import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Blending two thickenings of a plane across a strip

Two local diffeomorphisms of the plane times the line into a three-manifold that agree, up to a
change of coordinates of the plane, on a horizontal strip of the plane at height zero are blended
into one: the first below the strip and the second, possibly with the line reversed, above it.

## Main results

* `Canon.exists_stripBlend`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N]

/-- Two thickenings of the plane that agree on a strip blend across it. -/
theorem exists_stripBlend {A B : ℂ × ℝ → N} {W₀ : Set (ℂ × ℝ)} (hW₀ : IsOpen W₀)
    (hBi : InjOn B W₀) (hBd : ∀ q ∈ W₀, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, F) ∞ B q)
    {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v) {a b : ℝ} (hab : a < b)
    (hvd : ∀ z : ℂ, a < z.im → Injective (fderiv ℝ v z))
    (hA : ∀ z : ℂ, z.im < b → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, F) ∞ A (z, 0))
    (hAB : ∀ z : ℂ, z.im ∈ Ioo a b → (v z, (0 : ℝ)) ∈ W₀ ∧ A (z, 0) = B (v z, 0)) :
    ∃ Ψ : ℂ × ℝ → N, (∀ z : ℂ, z.im ≤ a → Ψ =ᶠ[𝓝 (z, (0 : ℝ))] A) ∧
      (∀ z : ℂ, z.im < b → Ψ (z, 0) = A (z, 0)) ∧
      ∀ z : ℂ, a < z.im → (v z, (0 : ℝ)) ∈ W₀ →
        Ψ (z, 0) = B (v z, 0) ∧ IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, F) ∞ Ψ (z, 0) := by
  classical
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hBs : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, F) ∞ B W₀ :=
    fun q hq => (hBd q hq).contMDiffAt.contMDiffWithinAt
  have hBinv : ∀ q ∈ W₀, map B (𝓝 q) = 𝓝 (B q) ∧
      ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℂ × ℝ) ∞ (invFunOn B W₀) (B q) := fun q hq =>
    map_nhds_and_contMDiffAt_invFunOn hW₀ hBs hBi hq
      ((hBd q hq).mfderivToContinuousLinearEquiv hn).bijective
  have hBopen : IsOpen (B '' W₀) := isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨q, hq, rfl⟩
    rw [← (hBinv q hq).1]
    exact image_mem_map (hW₀.mem_nhds hq)
  set Q : ℂ × ℝ → ℂ × ℝ := invFunOn B W₀ ∘ A
  set O : Set (ℂ × ℝ) := interior {q | q.1.im ∈ Ioo a b ∧ A q ∈ B '' W₀ ∧
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, F) ∞ A q}
  have hstrip : ∀ z : ℂ, z.im ∈ Ioo a b → (z, (0 : ℝ)) ∈ O := fun z hz => by
    obtain ⟨h1, h2⟩ := hAB z hz
    refine mem_interior_iff_mem_nhds.2 ?_
    obtain ⟨Φ, hΦ, heq⟩ := hA z hz.2
    filter_upwards [(Complex.continuous_im.comp continuous_fst).continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds hz),
      (hA z hz.2).contMDiffAt.continuousAt.preimage_mem_nhds
        (hBopen.mem_nhds ⟨_, h1, h2.symm⟩),
      Φ.open_source.mem_nhds hΦ] with q hq₁ hq₂ hq₃
    exact ⟨hq₁, hq₂, Φ, hq₃, heq⟩
  have hOA : ∀ q ∈ O, q.1.im ∈ Ioo a b ∧ A q ∈ B '' W₀ ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, F) ∞ A q := fun q hq =>
    (interior_subset hq : q ∈ {q : ℂ × ℝ | q.1.im ∈ Ioo a b ∧ A q ∈ B '' W₀ ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, F) ∞ A q})
  have hQW : ∀ q ∈ O, Q q ∈ W₀ ∧ B (Q q) = A q := fun q hq =>
    ⟨invFunOn_mem (hOA q hq).2.1, invFunOn_eq (hOA q hq).2.1⟩
  have hQ : ContDiffOn ℝ ∞ Q O := fun q hq => by
    obtain ⟨h1, h2⟩ := hQW q hq
    refine ((contMDiffAt_iff_contDiffAt.1 ?_)).contDiffWithinAt
    exact (h2 ▸ (hBinv _ h1).2 : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℂ × ℝ) ∞ (invFunOn B W₀) (A q)).comp q
      (hOA q hq).2.2.contMDiffAt
  have hQ0 : ∀ z : ℂ, z.im ∈ Ioo a b → Q (z, 0) = (v z, 0) := fun z hz => by
    show invFunOn B W₀ (A (z, 0)) = _
    rw [(hAB z hz).2]
    exact hBi (invFunOn_mem (mem_image_of_mem B (hAB z hz).1)) (hAB z hz).1
      (invFunOn_eq (mem_image_of_mem B (hAB z hz).1))
  have hQd : ∀ z : ℂ, z.im ∈ Ioo a b →
      HasFDerivAt Q (fderiv ℝ Q (z, 0)) (z, 0) ∧ Injective (fderiv ℝ Q (z, 0)) := fun z hz => by
    have ho := isOpen_interior.mem_nhds (hstrip z hz)
    have hd : HasFDerivAt Q (fderiv ℝ Q (z, 0)) (z, 0) :=
      ((hQ.contDiffAt ho).differentiableAt hn).hasFDerivAt
    refine ⟨hd, fun x y hxy => ?_⟩
    have hc : mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, F) A (z, 0) =
        (mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, F) B (Q (z, 0))).comp (fderiv ℝ Q (z, 0)) := by
      rw [← (show B ∘ Q =ᶠ[𝓝 (z, (0 : ℝ))] A from
        eventually_of_mem ho fun q hq => (hQW q hq).2).mfderiv_eq,
        mfderiv_comp _ ((hBd _ (hQW _ (hstrip z hz)).1).mdifferentiableAt hn)
          hd.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv]
      rfl
    exact ((hA z hz.2).mfderivToContinuousLinearEquiv hn).injective
      ((congrArg (fun L => L x) hc).trans ((congrArg
        (mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, F) B (Q (z, 0))) hxy).trans (congrArg (fun L => L y) hc).symm))
  have hQh : ∀ z : ℂ, z.im ∈ Ioo a b → ∀ h : ℂ,
      fderiv ℝ Q (z, 0) (h, 0) = (fderiv ℝ v z h, 0) := fun z hz h => by
    have h1 := HasFDerivAt.comp (f := fun w : ℂ => (w, (0 : ℝ))) z (hQd z hz).1
      ((hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const (0 : ℝ) z))
    have h2 : HasFDerivAt (fun w => Q (w, 0)) ((fderiv ℝ v z).prod 0) z :=
      ((hv.differentiable hn z).hasFDerivAt.prodMk
        (hasFDerivAt_const (0 : ℝ) z)).congr_of_eventuallyEq
        (eventually_of_mem ((isOpen_Ioo.preimage Complex.continuous_im).mem_nhds hz) hQ0)
    simpa using congrArg (fun L : ℂ →L[ℝ] ℂ × ℝ => L h) (h1.unique h2)
  -- the sign of the crossing
  set τ : ℂ → ℝ := fun z => (fderiv ℝ Q (z, 0) (0, 1)).2
  set S : Set ℂ := {z | z.im ∈ Ioo a b}
  have hτc : ContinuousOn τ S :=
    continuous_snd.comp_continuousOn (((hQ.continuousOn_fderiv_of_isOpen isOpen_interior (by simp)
      ).comp (by fun_prop : Continuous fun z : ℂ => (z, (0 : ℝ))).continuousOn
        fun z hz => hstrip z hz).clm_apply continuousOn_const)
  have hτ : ∀ z ∈ S, τ z ≠ 0 := fun z hz h0 => by
    obtain ⟨h, hh⟩ := (fderiv ℝ v z).toLinearMap.injective_iff_surjective.1 (hvd z hz.1)
      (fderiv ℝ Q (z, 0) (0, 1)).1
    have h1 : fderiv ℝ Q (z, 0) (0, 1) = fderiv ℝ Q (z, 0) (h, 0) := by
      rw [hQh z hz]
      exact Prod.ext hh.symm h0
    simpa using congrArg Prod.snd ((hQd z hz).2 h1)
  have hS : IsPreconnected S :=
    ((convex_halfSpace_im_gt a).inter (convex_halfSpace_im_lt b)).isPreconnected
  obtain ⟨o, ho, hoτ⟩ : ∃ o : ℝ, o ≠ 0 ∧ ∀ z ∈ S, 0 < o * τ z := by
    by_cases hp : ∃ z ∈ S, 0 < τ z
    · obtain ⟨z₀, hz₀, h0⟩ := hp
      refine ⟨1, one_ne_zero, fun z hz => ?_⟩
      rw [one_mul]
      by_contra hle
      obtain ⟨x, hx, hx0⟩ := hS.intermediate_value hz hz₀ hτc ⟨not_lt.1 hle, h0.le⟩
      exact hτ x hx hx0
    · push Not at hp
      exact ⟨-1, by norm_num, fun z hz => by linarith [(hp z hz).lt_of_ne (hτ z hz)]⟩
  -- the blend
  set a₁ := (2 * a + b) / 3
  set b₁ := (a + 2 * b) / 3
  have ha₁ : a < a₁ := by simp only [a₁]; linarith
  have hab₁ : a₁ < b₁ := by simp only [a₁, b₁]; linarith
  have hb₁ : b₁ < b := by simp only [b₁]; linarith
  set χ : ℝ → ℝ := fun y => Real.smoothTransition ((y - a₁) / (b₁ - a₁))
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hχ0 : ∀ y ≤ a₁, χ y = 0 := fun y hy => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hy) (sub_pos.2 hab₁).le)
  have hχ1 : ∀ y, b₁ ≤ y → χ y = 1 := fun y hy => Real.smoothTransition.one_of_one_le
    ((one_le_div (sub_pos.2 hab₁)).2 (by linarith))
  set plain : ℂ × ℝ → ℂ × ℝ := fun q => (v q.1, o * q.2)
  have hplain : ContDiff ℝ ∞ plain :=
    (hv.comp contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)
  set C : ℂ × ℝ → ℂ × ℝ := fun q => (1 - χ q.1.im) • Q q + χ q.1.im • plain q
  have hχq : ContDiff ℝ ∞ fun q : ℂ × ℝ => χ q.1.im :=
    hχ.comp (Complex.imCLM.contDiff.comp contDiff_fst)
  have hC : ContDiffOn ℝ ∞ C O :=
    ((contDiff_const.sub hχq).contDiffOn.smul hQ).add (hχq.smul hplain).contDiffOn
  have hC0 : ∀ z : ℂ, z.im ∈ Ioo a b → C (z, 0) = (v z, 0) := fun z hz => by
    simp only [C, plain, hQ0 z hz, mul_zero, ← add_smul, sub_add_cancel, one_smul]
  set Ψ : ℂ × ℝ → N := fun q =>
    if q.1.im < a₁ then A q else if q.1.im < b₁ then B (C q) else B (plain q)
  have hplaind : ∀ z : ℂ, a < z.im →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ plain (z, 0) := fun z hz => by
    refine isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ hplain.contMDiff.contMDiffOn
      (mem_univ _) ?_
    rw [mfderiv_eq_fderiv]
    have hi : Injective (fderiv ℝ plain (z, 0)) := fun x y hxy => by
      have h : HasFDerivAt plain (((fderiv ℝ v z).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).prod
          (o • ContinuousLinearMap.snd ℝ ℂ ℝ)) (z, 0) :=
        ((hv.differentiable hn z).hasFDerivAt.comp (z, (0 : ℝ))
          (hasFDerivAt_fst (p := (z, (0 : ℝ))))).prodMk (hasFDerivAt_snd.const_mul o)
      rw [h.fderiv] at hxy
      simp [Prod.ext_iff] at hxy
      exact Prod.ext (hvd z hz hxy.1) (hxy.2.resolve_right ho)
    exact ⟨hi, (fderiv ℝ plain (z, 0)).toLinearMap.injective_iff_surjective.1 hi⟩
  have hCd : ∀ z : ℂ, z.im ∈ Ioo a b →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ C (z, 0) := fun z hz => by
    refine isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_interior hC.contMDiffOn
      (hstrip z hz) ?_
    rw [mfderiv_eq_fderiv]
    have hd : HasFDerivAt C (fderiv ℝ C (z, 0)) (z, 0) :=
      ((hC.contDiffAt (isOpen_interior.mem_nhds (hstrip z hz))).differentiableAt hn).hasFDerivAt
    have hh : ∀ h : ℂ, fderiv ℝ C (z, 0) (h, 0) = (fderiv ℝ v z h, 0) := fun h => by
      have h1 := HasFDerivAt.comp (f := fun w : ℂ => (w, (0 : ℝ))) z hd
        ((hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const (0 : ℝ) z))
      have h2 : HasFDerivAt (fun w => C (w, 0)) ((fderiv ℝ v z).prod 0) z :=
        ((hv.differentiable hn z).hasFDerivAt.prodMk
          (hasFDerivAt_const (0 : ℝ) z)).congr_of_eventuallyEq
          (eventually_of_mem ((isOpen_Ioo.preimage Complex.continuous_im).mem_nhds hz) hC0)
      simpa using congrArg (fun L : ℂ →L[ℝ] ℂ × ℝ => L h) (h1.unique h2)
    have hs : (fderiv ℝ C (z, 0) (0, 1)).2 = (1 - χ z.im) * τ z + χ z.im * o := by
      have hl : HasDerivAt (fun s : ℝ => (z, s)) ((0 : ℂ), (1 : ℝ)) 0 :=
        (hasDerivAt_const (0 : ℝ) z).prodMk (hasDerivAt_id (0 : ℝ))
      have h1 := (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (hd.comp_hasDerivAt (0 : ℝ) hl)
      have h2 : HasDerivAt (fun s : ℝ => (C (z, s)).2)
          ((1 - χ z.im) * τ z + χ z.im * (o * 1)) 0 :=
        ((((ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          ((hQd z hz).1.comp_hasDerivAt (0 : ℝ) hl)).const_mul (1 - χ z.im)).add
          (((hasDerivAt_id (0 : ℝ)).const_mul o).const_mul (χ z.im))).congr_of_eventuallyEq
          (Eventually.of_forall fun s => by simp [C, plain])
      simpa using h1.unique h2
    have hne : (1 - χ z.im) * τ z + χ z.im * o ≠ 0 := fun h0 => by
      have h1 : 0 ≤ χ z.im := Real.smoothTransition.nonneg _
      have h2 : χ z.im ≤ 1 := Real.smoothTransition.le_one _
      have h3 := hoτ z hz
      have h4 : (1 - χ z.im) * (o * τ z) + χ z.im * (o * o) = 0 := by linear_combination o * h0
      rcases h1.eq_or_lt with h5 | h5
      · rw [← h5] at h4; linarith
      · nlinarith [mul_pos h5 (mul_self_pos.2 ho), mul_nonneg (sub_nonneg.2 h2) h3.le]
    have hi : Injective (fderiv ℝ C (z, 0)) := by
      refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
      have hdec : x = (x.1, 0) + x.2 • ((0 : ℂ), (1 : ℝ)) := by ext <;> simp
      rw [hdec, map_add, map_smul, hh] at hx
      have hx2 : x.2 = 0 := by simpa [hs, hne] using congrArg Prod.snd hx
      rw [hx2, zero_smul, add_zero] at hx
      exact Prod.ext ((hvd z hz.1) ((congrArg Prod.fst hx).trans (map_zero _).symm)) hx2
    exact ⟨hi, (fderiv ℝ C (z, 0)).toLinearMap.injective_iff_surjective.1 hi⟩
  have hlow : ∀ z : ℂ, z.im < a₁ → Ψ =ᶠ[𝓝 (z, (0 : ℝ))] A := fun z hz =>
    eventually_of_mem ((isOpen_lt (Complex.continuous_im.comp continuous_fst)
      continuous_const).mem_nhds hz) fun q hq => if_pos hq
  have hhigh : ∀ z : ℂ, b₁ < z.im → Ψ =ᶠ[𝓝 (z, (0 : ℝ))] B ∘ plain := fun z hz =>
    eventually_of_mem ((isOpen_lt continuous_const
      (Complex.continuous_im.comp continuous_fst)).mem_nhds hz) fun q (hq : b₁ < q.1.im) => by
        simp only [Ψ, if_neg (not_lt.2 (hab₁.trans hq).le), if_neg (not_lt.2 hq.le), comp_apply]
  have hmid : ∀ z : ℂ, z.im ∈ Ioo a b → Ψ =ᶠ[𝓝 (z, (0 : ℝ))] B ∘ C := fun z hz =>
    eventually_of_mem (isOpen_interior.mem_nhds (hstrip z hz)) fun q hq => by
      show Ψ q = B (C q)
      simp only [Ψ]
      split_ifs with h1 h2
      · simp only [C, hχ0 _ h1.le, sub_zero, one_smul, zero_smul, add_zero]
        exact (hQW q hq).2.symm
      · rfl
      · simp only [C, hχ1 _ (not_lt.1 h2), sub_self, zero_smul, one_smul, zero_add]
  refine ⟨Ψ, fun z hz => hlow z (hz.trans_lt ha₁), fun z hz => ?_, fun z hz hzW => ?_⟩
  · rcases lt_or_ge z.im a₁ with h | h
    · exact (hlow z h).self_of_nhds
    · rw [(hmid z ⟨ha₁.trans_le h, hz⟩).self_of_nhds, comp_apply, hC0 z ⟨ha₁.trans_le h, hz⟩,
        (hAB z ⟨ha₁.trans_le h, hz⟩).2]
  rcases lt_or_ge z.im b with h | h
  · refine ⟨by rw [(hmid z ⟨hz, h⟩).self_of_nhds, comp_apply, hC0 z ⟨hz, h⟩], ?_⟩
    exact IsLocalDiffeomorphAt.congr_of_eventuallyEq
      ((hCd z ⟨hz, h⟩).comp _ _ ((hC0 z ⟨hz, h⟩).symm ▸ hBd _ hzW)) (hmid z ⟨hz, h⟩)
  · have hb : b₁ < z.im := hb₁.trans_le h
    refine ⟨by simp [(hhigh z hb).self_of_nhds, plain], ?_⟩
    exact IsLocalDiffeomorphAt.congr_of_eventuallyEq ((hplaind z hz).comp _ _
      ((show plain (z, 0) = (v z, 0) by simp [plain]).symm ▸ hBd _ hzW)) (hhigh z hb)

end Canon

end
