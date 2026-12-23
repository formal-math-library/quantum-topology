/-
Operators with a smooth kernel on pairs of points.
-/
import Canon.Lemmas.Manifold.DifferentialForm.FunctionWedge
import Canon.Lemmas.Manifold.ProductForm.FibreIntegral
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.Smooth
import Canon.Lemmas.QuantisationTheory.BVBFV.OneFieldState
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularPrimitive.PairKernel

/-!
# Smooth kernels

A smooth form on the square of a closed oriented manifold, read on pairs of distinct points, has
logarithmic corners, and its operator is the integral along the second factor.  So its pairings
are integrals over the square, and there Stokes' theorem moves the derivative between the kernel
and the two forms.

## Main definitions

* `QuantisationTheory.BVBFV.RegularPrimitive.pairValue`: the pairing of a form with the value of
  the operator on another.

## Main results

* `QuantisationTheory.BVBFV.RegularPrimitive.isSmoothOnCompactification_pairReading`
* `QuantisationTheory.BVBFV.RegularPrimitive.kernelValue_pairReading`: the operator is the fibre
  integral.
* `QuantisationTheory.BVBFV.RegularPrimitive.pairValue_pairReading`: an integral over the square.
* `QuantisationTheory.BVBFV.RegularPrimitive.pairValue_pairReading_stokes`: **Stokes' theorem.**

This file contains lemmas and auxiliary definitions only.
-/

open Module Set Function MeasureTheory Filter Manifold
open FieldTheoryResults.BVBFV
open scoped Manifold ContDiff Topology
open _root_.BVBFV (HomForm PowerVector wedgeForm wedgeForm_apply)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.RegularPrimitive

variable {n d p q r : ℕ} {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]

/-- The coordinates of a pair of vectors. -/
def pairTangent (n : ℕ) :
    PowerVector n 2 →L[ℝ] EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  (ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.proj 1)

/-- The reading of a form on pairs, on vectors. -/
theorem pairReading_apply
    (η : (x : N × N) → TangentSpace ((𝓡 n).prod (𝓡 n)) x [⋀^Fin d]→L[ℝ] ℝ) (y : Fin 2 → N)
    (w : Fin d → PowerVector n 2) :
    pairReading η y w = η (y 0, y 1) (fun i => pairTangent n (w i)) := rfl

/-- Reading on pairs commutes with the product. -/
theorem pairReading_wedgeForms
    (a : (x : N × N) → TangentSpace ((𝓡 n).prod (𝓡 n)) x [⋀^Fin p]→L[ℝ] ℝ)
    (b : (x : N × N) → TangentSpace ((𝓡 n).prod (𝓡 n)) x [⋀^Fin q]→L[ℝ] ℝ) (y : Fin 2 → N) :
    pairReading (Manifold.wedgeForms a b) y =
      Manifold.wedgeAt (pairReading a y) (pairReading b y) :=
  (WedgeAlgebra.wedgeAt_compContinuousLinearMap
    (show (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) [⋀^Fin p]→L[ℝ] ℝ from a (y 0, y 1))
    (show (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) [⋀^Fin q]→L[ℝ] ℝ from b (y 0, y 1))
    (pairTangent n)).symm

/-- The pull-back of a form along the second projection, read on pairs. -/
theorem pairReading_pullback_snd (α : (z : N) → TangentSpace (𝓡 n) z [⋀^Fin p]→L[ℝ] ℝ)
    (y : Fin 2 → N) :
    pairReading (pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.snd α) y = pointForm (1 : Fin 2) α y := by
  refine ContinuousAlternatingMap.ext fun w => ?_
  refine (pairReading_apply _ y w).trans ?_
  refine (pullback_apply (I := (𝓡 n).prod (𝓡 n)) (I' := 𝓡 n) Prod.snd α (y 0, y 1) _).trans ?_
  rw [mfderiv_snd]
  rfl

variable [IsManifold (𝓡 n) ∞ N]

omit [IsManifold (𝓡 n) ∞ N] in
/-- The product with a form at the second point, as a product of two forms. -/
theorem kernelProduct_apply (γ : (Fin 2 → N) → PowerVector n 2 [⋀^Fin d]→L[ℝ] ℝ)
    (α : (z : N) → TangentSpace (𝓡 n) z [⋀^Fin p]→L[ℝ] ℝ) (h : d + p = r + n) (y : Fin 2 → N)
    (w : Fin (r + n) → PowerVector n 2) :
    kernelProduct γ α r y w =
      Manifold.wedgeAt (γ y) (pointForm (1 : Fin 2) α y) (w ∘ Fin.cast h) := by
  rw [kernelProduct, wedgeForm_apply, _root_.BVBFV.wedgeValue_pair _ _ h]

variable [T2Space N] [CompactSpace N]

/-- **A smooth form on the square, read on pairs, is smooth on the compactified pairs.** -/
theorem isSmoothOnCompactification_pairReading
    {Θ : (x : N × N) → TangentSpace ((𝓡 n).prod (𝓡 n)) x [⋀^Fin d]→L[ℝ] ℝ}
    (hΘ : IsSmoothForm ((𝓡 n).prod (𝓡 n)) Θ) : IsSmoothOnCompactification (pairReading Θ) := by
  intro D ε hε hemb hinj
  rcases isEmpty_or_nonempty N with hN | hN
  · exact ⟨0, contDiff_const, fun y => (hN.false (y 0)).elim⟩
  obtain ⟨U, ρ, hU, hρ, hmem, hinv⟩ :=
    Manifold.exists_smooth_retraction_of_embedding hε hemb.injective hinj
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (n := (⊤ : ℕ∞)) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) hU.isClosed_compl
    (isCompact_range hε.continuous).isClosed
    (disjoint_compl_left_iff_subset.2 (range_subset_iff.2 hmem))
  let V := EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D)
  let R : V → N × N := fun x => (ρ x.1, ρ x.2)
  have hR : ∀ x ∈ U ×ˢ U, ContMDiffAt 𝓘(ℝ, V) ((𝓡 n).prod (𝓡 n)) ∞ R x := fun x hx =>
    (((hρ x.1 hx.1).contMDiffAt (hU.mem_nhds hx.1)).comp x contDiffAt_fst.contMDiffAt).prodMk
      (((hρ x.2 hx.2).contMDiffAt (hU.mem_nhds hx.2)).comp x contDiffAt_snd.contMDiffAt)
  let Θ₀ : V → V [⋀^Fin d]→L[ℝ] ℝ := fun x =>
    (χ x.1 * χ x.2) • (show V [⋀^Fin d]→L[ℝ] ℝ from
      Manifold.pullback 𝓘(ℝ, V) ((𝓡 n).prod (𝓡 n)) R Θ x)
  have hχs : ContDiff ℝ ∞ fun x : V => χ x.1 * χ x.2 :=
    (χ.contMDiff.contDiff.comp contDiff_fst).mul (χ.contMDiff.contDiff.comp contDiff_snd)
  have hΘ₀ : ContDiff ℝ ∞ Θ₀ := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ U ×ˢ U
    · have h1 := Manifold.contDiffWithinAt_formInChart_pullback (I := 𝓘(ℝ, V))
        (f := R) (x := x) (((hU.prod hU).eventually_mem hx).mono fun z hz => hR z hz)
        ((hΘ (R x)).contDiffAt ((isOpen_extChartAt_target _).mem_nhds
          (mem_extChartAt_target _))).contDiffWithinAt
      rw [Manifold.formInChart_modelSpace] at h1
      simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id,
        modelWithCornersSelf_coe, range_id] at h1
      exact hχs.contDiffAt.smul h1
    · have hz : ∀ᶠ z : V in 𝓝 x, χ z.1 * χ z.2 = 0 := by
        rcases not_and_or.1 hx with h | h
        · exact ((continuous_fst.tendsto x).eventually (hχ0.filter_mono
            (nhds_le_nhdsSet h))).mono fun z hz => mul_eq_zero_of_left hz _
        · exact ((continuous_snd.tendsto x).eventually (hχ0.filter_mono
            (nhds_le_nhdsSet h))).mono fun z hz => mul_eq_zero_of_right _ hz
      exact (contDiffAt_const (c := (0 : V [⋀^Fin d]→L[ℝ] ℝ))).congr_of_eventuallyEq
        (hz.mono fun z hz => ContinuousAlternatingMap.ext fun v => mul_eq_zero_of_left hz _)
  let L : BlowupSpace D 2 →L[ℝ] V :=
    ((ContinuousLinearMap.proj (0 : Fin 2)).prod (ContinuousLinearMap.proj (1 : Fin 2))).comp
      (ContinuousLinearMap.fst ℝ _ _)
  refine ⟨fun z => (Θ₀ (L z)).compContinuousLinearMap L, ?_, fun y hy w => ?_⟩
  · exact (ContinuousAlternatingMap.compContinuousLinearMapCLM L :
      (V [⋀^Fin d]→L[ℝ] ℝ) →L[ℝ] _).contDiff.comp (hΘ₀.comp L.contDiff)
  have hL : ∀ v : Fin 2 → EuclideanSpace ℝ (Fin D),
      L (fderiv ℝ blowupMap (ε ∘ y) v) = (v 0, v 1) := fun v => by
    have h1 := (L.hasFDerivAt.comp (ε ∘ y) ((contDiffAt_blowupMap
      (hemb.injective.comp hy)).differentiableAt (by simp)).hasFDerivAt).unique
      ((hasFDerivAt_apply (0 : Fin 2) (ε ∘ y)).prodMk (hasFDerivAt_apply (1 : Fin 2) (ε ∘ y)))
    exact congrArg (fun T => T v) h1
  have hone : ∀ i, χ (ε (y i)) = 1 := fun i =>
    (hχ1.filter_mono (nhds_le_nhdsSet (mem_range_self (y i)))).self_of_nhds
  let T : N → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin D)) := fun z =>
    mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε z
  let S : N → (EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin n)) := fun z =>
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) (𝓡 n) ρ (ε z)
  have hρd : ∀ z, MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) (𝓡 n) ρ (ε z) := fun z =>
    ((hρ _ (hmem z)).contMDiffAt (hU.mem_nhds (hmem z))).mdifferentiableAt (by simp)
  have hST : ∀ z v, S z (T z v) = v := fun z v => by
    have h := mfderiv_comp z (hρd z) (hε.mdifferentiableAt (by simp))
    rw [show ρ ∘ ε = id from funext hinv, mfderiv_id] at h
    exact (congrArg (fun F => F v) h).symm
  have hder : ∀ a b, mfderiv 𝓘(ℝ, V) ((𝓡 n).prod (𝓡 n)) R (ε (y 0), ε (y 1)) (a, b) =
      ((S (y 0) a, S (y 1) b) : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) := by
    intro a b
    let x : V := (ε (y 0), ε (y 1))
    have h := (((hρd (y 0)).hasMFDerivAt.comp x
      (hasFDerivAt_fst (𝕜 := ℝ) (p := x)).hasMFDerivAt).prodMk
        ((hρd (y 1)).hasMFDerivAt.comp x
          (hasFDerivAt_snd (𝕜 := ℝ) (p := x)).hasMFDerivAt)).mfderiv
    exact congrArg (fun F => F (a, b)) h
  show Θ (y 0, y 1) (fun a => pairTangent n (w a)) = Θ₀ (L (blowupMap (ε ∘ y))) fun a =>
    L (fderiv ℝ blowupMap (ε ∘ y) fun i => T (y i) (w a i))
  simp only [hL]
  show _ = χ (ε (y 0)) * χ (ε (y 1)) * Θ (ρ (ε (y 0)), ρ (ε (y 1))) fun a =>
    mfderiv 𝓘(ℝ, V) ((𝓡 n).prod (𝓡 n)) R (ε (y 0), ε (y 1)) (T (y 0) (w a 0), T (y 1) (w a 1))
  simp only [hder, hST]
  rw [hone, hone, one_mul, one_mul, hinv, hinv]
  rfl

/-- **A smooth form on the square, read on pairs, has logarithmic corners.** -/
theorem isLogForm_pairReading
    {Θ : (x : N × N) → TangentSpace ((𝓡 n).prod (𝓡 n)) x [⋀^Fin d]→L[ℝ] ℝ}
    (hΘ : IsSmoothForm ((𝓡 n).prod (𝓡 n)) Θ) : IsLogForm (pairReading Θ) := by
  have hc : (formTerm (pairReading Θ)).HasLogarithmicCorners :=
    hasLogarithmicCorners_of_isSmoothOnCompactification (isSmoothOnCompactification_pairReading hΘ)
  exact ⟨isSmooth_of_hasLogarithmicCorners hc, hc⟩

/-- A smooth function of the two points times a form with logarithmic corners has them. -/
theorem isLogForm_pairFun_smul {γ : (Fin 2 → N) → PowerVector n 2 [⋀^Fin d]→L[ℝ] ℝ}
    (hγ : IsLogForm γ) {a : N × N → ℝ}
    (ha : ContMDiff ((𝓡 n).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ a) :
    IsLogForm fun y => a (y 0, y 1) • γ y := by
  have h := isLogForm_wedgeForm [⟨0, pairReading (functionForm ((𝓡 n).prod (𝓡 n)) a)⟩, ⟨d, γ⟩]
    (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      exacts [isLogForm_pairReading (isSmoothForm_functionForm ha), hγ]) d
  convert h using 1
  funext y
  refine ContinuousAlternatingMap.ext fun v => ?_
  simp only [List.map_cons, List.map_nil, wedgeForm_apply]
  rw [_root_.BVBFV.wedgeValue_pair _ _ (Nat.zero_add d), LocalCohomology.wedgeAt_degree_zero]
  rfl

variable (oN : Manifold.Orientation (𝓡 n) N)

/-- The pairing of `β` with the value of the operator of `γ` on `α`, in the one degree in which
it can be non-zero. -/
def pairValue (γ : (Fin 2 → N) → PowerVector n 2 [⋀^Fin d]→L[ℝ] ℝ)
    (β : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ)
    (α : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ) : ℝ :=
  formPairing oN β (kernelValue oN γ (d + q - n) α)

/-- **The operator of a smooth kernel on vectors** is the integral of the slice. -/
theorem kernelValue_pairReading_apply (hn : n ≠ 0)
    {K : (x : N × N) → TangentSpace ((𝓡 n).prod (𝓡 n)) x [⋀^Fin d]→L[ℝ] ℝ}
    (hK : IsSmoothForm ((𝓡 n).prod (𝓡 n)) K)
    {α : (z : N) → TangentSpace (𝓡 n) z [⋀^Fin p]→L[ℝ] ℝ} (hα : IsSmoothForm (𝓡 n) α)
    (h : r + finrank ℝ (EuclideanSpace ℝ (Fin n)) = d + p) (y : N)
    (v : Fin r → TangentSpace (𝓡 n) y) :
    kernelValue oN (pairReading K) r α y v = Manifold.integral (𝓡 n) oN
      (sliceRight (Manifold.wedgeForms K (pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.snd α))
        h y v) := by
  classical
  set β := sliceRight (Manifold.wedgeForms K (pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.snd α)) h y v
  set b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (EuclideanSpace ℝ (Fin n)) :=
    ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis).reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm) with hb
  have hbv : ∀ a, b a = EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) (1 : ℝ) :=
    fun a => by simp [b]
  have hvol : b.addHaar = volume :=
    (Basis.addHaar_reindex _ _).trans (EuclideanSpace.basisFun (Fin n) ℝ).addHaar_eq_volume
  have hRHS : Manifold.integral (𝓡 n) oN β = ∑ᶠ c, chartIntegral (𝓡 n) volume
      (formDensity (𝓡 n) oN β rfl b) c ((chartPartition (𝓡 n) N).1 c) := by
    rw [Manifold.integral, dif_pos rfl, ← hvol]
    exact (chartSum_basis (𝓡 n) oN β rfl b (finBasis ℝ _)
      (fun c => ⇑((chartPartition (𝓡 n) N).1 c)) id).trans
        (chartSum_eq_finsum_chartIntegral (𝓡 n) oN β rfl b b.addHaar _ id)
  set γ := kernelProduct (pairReading K) α r
  have hγ : IsLogForm γ := isLogForm_kernelProduct (isLogForm_pairReading hK) hα r
  have h' : d + p = r + n := h.symm.trans (congrArg (r + ·) finrank_euclideanSpace_fin)
  set Y : Fin 1 → N := fun _ => y
  set V : Fin r → PowerVector n 1 := fun a _ => v a
  have hden : ∀ x, x ≠ y →
      lastPointDensity oN γ Y x V = formDensity (𝓡 n) oN β rfl b x := fun x hx => by
    rw [lastPointDensity, if_neg (by rintro ⟨i, hi⟩; exact hx hi.symm), formDensity]
    simp only [hbv, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    refine congrArg₂ (· * ·) rfl ?_
    rw [lastSlot_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      kernelProduct_apply _ _ h']
    refine Eq.trans ?_ (sliceRight_apply h y x v _).symm
    rw [← pairReading_pullback_snd, ← pairReading_wedgeForms, pairReading_apply]
    refine congrArg _ (funext fun i => ?_)
    simp only [comp_apply, elimVectors, appendLast_apply]
    obtain ⟨j, rfl⟩ := (ContinuousAlternatingMap.appendSlots (a := r)
      (q := finrank ℝ (EuclideanSpace ℝ (Fin n))) h).surjective i
    rw [Equiv.symm_apply_apply]
    rcases j with a | a
    · rw [show (Fin.cast h'
          (ContinuousAlternatingMap.appendSlots h (Sum.inl a))) = Fin.castAdd n a from Fin.ext rfl,
        Fin.append_left]
      exact Prod.ext rfl rfl
    · rw [show (Fin.cast h'
          (ContinuousAlternatingMap.appendSlots h (Sum.inr a))) =
            Fin.natAdd r (Fin.cast finrank_euclideanSpace_fin a) from
            Fin.ext rfl, Fin.append_right]
      exact Prod.ext rfl rfl
  rw [hRHS]
  show lastPointIntegral oN γ Y V = _
  have hfin := (chartPartition (𝓡 n) N).1.locallyFinite.finite_nonempty_of_compact
  have hsub : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (δ : N → W),
      (∑ᶠ c, chartIntegral (𝓡 n) volume δ c ((chartPartition (𝓡 n) N).1 c)) =
        ∑ c ∈ hfin.toFinset, chartIntegral (𝓡 n) volume δ c ((chartPartition (𝓡 n) N).1 c) :=
    fun δ => finsum_eq_sum_of_support_subset _ fun c hc => by
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      refine Set.nonempty_iff_ne_empty.2 fun h0 => hc ?_
      exact chartIntegral_eq_zero (𝓡 n) volume _ c _ fun x =>
        Or.inl (notMem_support.1 (h0 ▸ notMem_empty x))
  rw [lastPointIntegral, hsub, hsub, ContinuousAlternatingMap.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [chartIntegral, chartIntegral, ← ContinuousAlternatingMap.apply_apply,
    ← (ContinuousAlternatingMap.apply ℝ (PowerVector n 1) ℝ V).integral_comp_comm
      (integrableOn_lastPointDensity oN hγ (injective_of_subsingleton Y) c)]
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  refine setIntegral_congr_ae (measurableSet_extChartAt_target (𝓡 n) c) ?_
  filter_upwards [(countable_singleton (extChartAt (𝓡 n) c y)).ae_notMem volume] with z hz hzt
  have hne : (extChartAt (𝓡 n) c).symm z ≠ y := fun he =>
    hz (show z = _ by rw [← he, (extChartAt (𝓡 n) c).right_inv hzt])
  simp only [ContinuousAlternatingMap.apply_apply, ContinuousAlternatingMap.smul_apply]
  rw [hden _ hne]

/-- **The operator of a smooth kernel is the fibre integral.** -/
theorem kernelValue_pairReading (hn : n ≠ 0)
    {K : (x : N × N) → TangentSpace ((𝓡 n).prod (𝓡 n)) x [⋀^Fin d]→L[ℝ] ℝ}
    (hK : IsSmoothForm ((𝓡 n).prod (𝓡 n)) K)
    {α : (z : N) → TangentSpace (𝓡 n) z [⋀^Fin p]→L[ℝ] ℝ} (hα : IsSmoothForm (𝓡 n) α)
    (h : r + finrank ℝ (EuclideanSpace ℝ (Fin n)) = d + p) :
    kernelValue oN (pairReading K) r α = fibreIntegral oN
      (Manifold.wedgeForms K (pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.snd α)) h :=
  funext fun y => ContinuousAlternatingMap.ext fun v =>
    (kernelValue_pairReading_apply oN hn hK hα h y v).trans (fibreIntegral_apply
      (WedgeAlgebra.isSmoothForm_wedgeForms hK (hα.pullback contMDiff_snd)) oN h y v).symm

omit [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] in
/-- A form of degree above the dimension vanishes. -/
theorem form_eq_zero_of_gt (h : n < p)
    (β : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ) : β = 0 :=
  funext fun y => ContinuousAlternatingMap.eq_zero_of_finrank_lt
    (E := EuclideanSpace ℝ (Fin n)) (by rwa [finrank_euclideanSpace_fin]) _

/-- The pairing with the zero form. -/
theorem formPairing_zero_left (α : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ) :
    formPairing oN (0 : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ) α = 0 := by
  by_cases h : p + q = n
  · rw [formPairing, LocalCohomology.wedgeForms_zero_left, ← zero_smul ℝ
      (0 : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin (p + q)]→L[ℝ] ℝ),
      LocalCohomology.integral_smul_form oN _ _ (h.trans finrank_euclideanSpace_fin.symm),
      zero_mul]
  · exact formPairing_of_degree_ne oN h _ _

/-- **The pairing through a smooth kernel is an integral over the square.** -/
theorem pairValue_pairReading (hn : n ≠ 0)
    {K : (x : N × N) → TangentSpace ((𝓡 n).prod (𝓡 n)) x [⋀^Fin d]→L[ℝ] ℝ}
    (hK : IsSmoothForm ((𝓡 n).prod (𝓡 n)) K)
    {β : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ} (hβ : IsSmoothForm (𝓡 n) β)
    {α : (z : N) → TangentSpace (𝓡 n) z [⋀^Fin q]→L[ℝ] ℝ} (hα : IsSmoothForm (𝓡 n) α)
    (hdeg : p + (d + q) = n + n) :
    pairValue oN (pairReading K) β α = Manifold.integral ((𝓡 n).prod (𝓡 n)) (oN.prod oN)
      (Manifold.wedgeForms (pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.fst β)
        (Manifold.wedgeForms K (pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.snd α))) := by
  rcases lt_or_ge (d + q) n with hlt | hge
  · obtain rfl := form_eq_zero_of_gt (show n < p by omega) β
    rw [pairValue, formPairing_zero_left, pullback_zero, LocalCohomology.wedgeForms_zero_left,
      ← zero_smul ℝ (0 : (x : N × N) → TangentSpace ((𝓡 n).prod (𝓡 n)) x
        [⋀^Fin (p + (d + q))]→L[ℝ] ℝ),
      LocalCohomology.integral_smul_form _ _ _
        (by rw [hdeg, finrank_prod, finrank_euclideanSpace_fin]), zero_mul]
  · have h : d + q - n + finrank ℝ (EuclideanSpace ℝ (Fin n)) = d + q := by
      rw [finrank_euclideanSpace_fin]; omega
    rw [pairValue, kernelValue_pairReading oN hn hK hα h, formPairing,
      integral_fst_wedge_eq_fibreIntegral oN oN (by rw [finrank_euclideanSpace_fin]; omega) h
        (WedgeAlgebra.isSmoothForm_wedgeForms hK (hα.pullback contMDiff_snd)) hβ]

/-- **Stokes' theorem for a smooth kernel.** -/
theorem pairValue_pairReading_stokes (hn : n ≠ 0)
    {K : (x : N × N) → TangentSpace ((𝓡 n).prod (𝓡 n)) x [⋀^Fin d]→L[ℝ] ℝ}
    (hK : IsSmoothForm ((𝓡 n).prod (𝓡 n)) K)
    {β : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ} (hβ : IsSmoothForm (𝓡 n) β)
    {α : (z : N) → TangentSpace (𝓡 n) z [⋀^Fin q]→L[ℝ] ℝ} (hα : IsSmoothForm (𝓡 n) α)
    (hdeg : p + (d + q) + 1 = n + n) :
    pairValue oN (pairReading K) (Manifold.extDeriv (𝓡 n) β) α +
      (-1 : ℝ) ^ p * pairValue oN (pairReading (Manifold.extDeriv ((𝓡 n).prod (𝓡 n)) K)) β α +
      (-1 : ℝ) ^ (p + d) * pairValue oN (pairReading K) β (Manifold.extDeriv (𝓡 n) α) = 0 := by
  set A : (x : N × N) → TangentSpace ((𝓡 n).prod (𝓡 n)) x [⋀^Fin p]→L[ℝ] ℝ :=
    pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.fst β
  set C : (x : N × N) → TangentSpace ((𝓡 n).prod (𝓡 n)) x [⋀^Fin q]→L[ℝ] ℝ :=
    pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.snd α
  have hA : IsSmoothForm ((𝓡 n).prod (𝓡 n)) A := hβ.pullback contMDiff_fst
  have hC : IsSmoothForm ((𝓡 n).prod (𝓡 n)) C := hα.pullback contMDiff_snd
  have hKC := WedgeAlgebra.isSmoothForm_wedgeForms hK hC
  have hfr : finrank ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) = n + n := by
    rw [finrank_prod, finrank_euclideanSpace_fin]
  have hd : p + (d + q) + 1 = finrank ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    hdeg.trans hfr.symm
  have h1 := integral_extDeriv_wedgeForms (oN.prod oN) hd hA hKC
  rw [integral_extDeriv_eq_zero (oN.prod oN) hd (WedgeAlgebra.isSmoothForm_wedgeForms hA hKC),
    show Manifold.extDeriv ((𝓡 n).prod (𝓡 n)) A = pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.fst
      (Manifold.extDeriv (𝓡 n) β) from extDeriv_pullback hβ contMDiff_fst] at h1
  have hKs : IsSmoothForm ((𝓡 n).prod (𝓡 n)) (Manifold.extDeriv ((𝓡 n).prod (𝓡 n)) K) :=
    hK.extDeriv
  rw [pairValue_pairReading oN hn hK hβ.extDeriv hα (by omega),
    pairValue_pairReading oN hn hKs hβ hα (by omega),
    pairValue_pairReading oN hn hK hβ hα.extDeriv (by omega)]
  have h2 : Manifold.extDeriv ((𝓡 n).prod (𝓡 n)) (Manifold.wedgeForms K C) =
      LocalCohomology.castForm (Nat.add_right_comm d 1 q)
          (Manifold.wedgeForms (Manifold.extDeriv ((𝓡 n).prod (𝓡 n)) K) C) +
        (-1 : ℝ) ^ d • Manifold.wedgeForms K (pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.snd
          (Manifold.extDeriv (𝓡 n) α)) := by
    funext z
    refine ContinuousAlternatingMap.ext fun v => ?_
    refine (WedgeAlgebra.extDeriv_wedgeForms_apply hK hC z v).trans ?_
    rw [show Manifold.extDeriv ((𝓡 n).prod (𝓡 n)) C = pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.snd
      (Manifold.extDeriv (𝓡 n) α) from extDeriv_pullback hα contMDiff_snd]
    show _ = LocalCohomology.castForm _ _ z v + _
    rw [LocalCohomology.castForm_apply]
    rfl
  set B₁ := Manifold.wedgeForms (Manifold.extDeriv ((𝓡 n).prod (𝓡 n)) K) C
  set B₂ := Manifold.wedgeForms K (pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.snd
    (Manifold.extDeriv (𝓡 n) α))
  have hs₁ : IsSmoothForm ((𝓡 n).prod (𝓡 n)) (Manifold.wedgeForms A B₁) :=
    WedgeAlgebra.isSmoothForm_wedgeForms hA (WedgeAlgebra.isSmoothForm_wedgeForms hKs hC)
  have hs₂ : IsSmoothForm ((𝓡 n).prod (𝓡 n)) (Manifold.wedgeForms A B₂) :=
    WedgeAlgebra.isSmoothForm_wedgeForms hA
      (WedgeAlgebra.isSmoothForm_wedgeForms hK (hα.extDeriv.pullback contMDiff_snd))
  have hcast : ∀ {k l : ℕ} (hk : k = l)
      {T : (x : N × N) → TangentSpace ((𝓡 n).prod (𝓡 n)) x [⋀^Fin k]→L[ℝ] ℝ},
      IsSmoothForm ((𝓡 n).prod (𝓡 n)) T →
        IsSmoothForm ((𝓡 n).prod (𝓡 n)) (LocalCohomology.castForm hk T) := fun hk _ hT => by
    subst hk
    exact hT
  have hs₁' := hcast (congrArg (p + ·) (Nat.add_right_comm d 1 q)) hs₁
  have e : Manifold.wedgeForms A (Manifold.extDeriv ((𝓡 n).prod (𝓡 n))
      (Manifold.wedgeForms K C)) =
        fun z => LocalCohomology.castForm (congrArg (p + ·) (Nat.add_right_comm d 1 q))
          (Manifold.wedgeForms A B₁) z + ((-1 : ℝ) ^ d • Manifold.wedgeForms A B₂) z := by
    rw [h2]
    exact funext fun z => (WedgeAlgebra.wedgeAt_add_right _ _ _).trans (congrArg₂ (· + ·)
      (congrFun (LocalCohomology.wedgeForms_castForm_right (Nat.add_right_comm d 1 q) A B₁) z)
      (congrFun (LocalCohomology.wedgeForms_smul_right _ A B₂) z))
  rw [e, integral_add_of_continuousInCharts _ _ hs₁'.continuousInCharts
      (hs₂.const_smul _).continuousInCharts (by omega), LocalCohomology.integral_castForm,
    LocalCohomology.integral_smul_form _ _ _ (by omega)] at h1
  rw [pow_add, mul_assoc]
  linear_combination -h1

end QuantisationTheory.BVBFV.RegularPrimitive

end
