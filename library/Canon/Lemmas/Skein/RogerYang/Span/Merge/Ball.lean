/-
Puncture balls in a chart centred at a puncture.
-/
import Canon.Skein.RogerYang
import Canon.Lemmas.Skein.RogerYang.Span.StraightenArc
import Canon.Lemmas.Skein.BallExistence
import Canon.Lemmas.Skein.BallCompress
import Canon.Lemmas.Skein.SideBubble

/-!
# Puncture balls in a chart

In a smooth chart centred at a puncture, small boxes times intervals of heights are puncture balls
once the first coordinate of the chart is given the sign which fits the orientation.

## Main statement

* `Skein.RogerYang.Merge.exists_isPunctureBall`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.RogerYang.Merge

open Straighten

theorem compressLine_neg (ε t : ℝ) : compressLine ε (-t) = -compressLine ε t := by
  simp only [compressLine, neg_neg]
  ring

theorem compressLine_injective {ε : ℝ} (hε : 0 < ε) : Function.Injective (compressLine ε) :=
  (strictMono_of_deriv_pos (deriv_compressLine_pos hε)).injective

/-- The coordinates of a box of the plane of half-side less than `4` times the heights. -/
def boxCoords (r σ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℂ × ℝ :=
  (⟨r * σ * compressLine 1 (p 0), r * compressLine 1 (p 1)⟩, p 2)

theorem contDiff_boxCoords (r σ : ℝ) : ContDiff ℝ ∞ (boxCoords r σ) := by
  have hc : ∀ k : Fin 3, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => compressLine 1 (p k) :=
    fun k => (contDiff_compressLine 1).comp (contDiff_euclidean.1 contDiff_id k)
  refine ContDiff.prodMk ?_ (contDiff_euclidean.1 contDiff_id 2)
  exact Complex.equivRealProdCLM.symm.contDiff.comp
    ((contDiff_const.mul (hc 0)).prodMk (contDiff_const.mul (hc 1)))

theorem injective_fderiv_boxCoords {r σ : ℝ} (hr : 0 < r) (hσ : |σ| = 1)
    (p : EuclideanSpace ℝ (Fin 3)) : Function.Injective (fderiv ℝ (boxCoords r σ) p) := by
  have hd : HasFDerivAt (boxCoords r σ) (fderiv ℝ (boxCoords r σ) p) p :=
    ((contDiff_boxCoords r σ).differentiable (by simp) p).hasFDerivAt
  have hp : ∀ k : Fin 3, HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => q k)
      (EuclideanSpace.proj (𝕜 := ℝ) k) p := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
  have hc : ∀ k : Fin 3, HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => compressLine 1 (q k))
      (deriv (compressLine 1) (p k) • EuclideanSpace.proj (𝕜 := ℝ) k) p := fun k =>
    ((contDiff_compressLine 1).differentiable (by simp) (p k)).hasDerivAt.comp_hasFDerivAt
      (f := fun q : EuclideanSpace ℝ (Fin 3) => q k) p (hp k)
  have e0 : (Complex.reCLM.comp ((ContinuousLinearMap.fst ℝ ℂ ℝ).comp
      (fderiv ℝ (boxCoords r σ) p))) = (r * σ) • deriv (compressLine 1) (p 0) •
      EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) :=
    (Complex.reCLM.hasFDerivAt.comp p ((ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.comp p hd)).unique
      ((hc 0).const_mul (r * σ))
  have e1 : (Complex.imCLM.comp ((ContinuousLinearMap.fst ℝ ℂ ℝ).comp
      (fderiv ℝ (boxCoords r σ) p))) = r • deriv (compressLine 1) (p 1) •
      EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) :=
    (Complex.imCLM.hasFDerivAt.comp p ((ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.comp p hd)).unique
      ((hc 1).const_mul r)
  have e2 : (ContinuousLinearMap.snd ℝ ℂ ℝ).comp (fderiv ℝ (boxCoords r σ) p) =
      EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) :=
    ((ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp p hd).unique (hp 2)
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  have hσ' : σ ≠ 0 := fun h => by simp [h] at hσ
  have hc' := fun t => (deriv_compressLine_pos (ε := 1) one_pos t).ne'
  have h0 := DFunLike.congr_fun e0 w
  have h1 := DFunLike.congr_fun e1 w
  have h2 := DFunLike.congr_fun e2 w
  simp only [ContinuousLinearMap.comp_apply, hw, map_zero] at h0 h1 h2
  simp [hr.ne', hσ', hc'] at h0 h1 h2
  ext k
  fin_cases k
  exacts [h0, h1, h2.symm]

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] {V : Set Sbar} {v : Sbar} {χ : OpenPartialHomeomorph Sbar ℂ}

/-- **Puncture balls in a chart.**  For one sign `σ` every small enough box of the chart times an
interval of heights is a puncture ball. -/
theorem exists_isPunctureBall (o : Manifold.Orientation (𝓡 2) Sbar) (hχ : IsEndChart V χ v)
    (hv : v ∈ V) :
    ∃ σ r₀ : ℝ, |σ| = 1 ∧ 0 < r₀ ∧ ∀ r ∈ Ioc 0 r₀, ∀ h : ℝ → ℝ, ContDiff ℝ ∞ h →
      (∀ t, 0 < deriv h t) → ∃ φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ,
        IsPunctureBall o V v φ ∧ (∀ p, (φ p).2 = h (p 2)) ∧
        ∀ p ∈ standardBall, (⟨r * σ * p 0, r * p 1⟩ : ℂ) ∈ χ.target ∧
          φ p = (χ.symm ⟨r * σ * p 0, r * p 1⟩, h (p 2)) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 χ.open_target 0
    (hχ.map_self ▸ χ.map_source hχ.mem_source)
  set R := ε / 10 with hR
  have hRpos : 0 < R := by positivity
  have htgt : ∀ σ : ℝ, |σ| = 1 → ∀ p, (boxCoords R σ p).1 ∈ χ.target := fun σ hσ p => by
    refine hball (Metric.mem_ball.2 ?_)
    have h0 := abs_compressLine_lt (ε := 1) one_pos (p 0)
    have h1 := abs_compressLine_lt (ε := 1) one_pos (p 1)
    rw [dist_zero_right]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    simp only [boxCoords, abs_mul, hσ, abs_of_pos hRpos, mul_one]
    nlinarith
  -- the maps of space into the thickened chart
  set φ₁ : ℝ → EuclideanSpace ℝ (Fin 3) → Sbar × ℝ := fun σ p =>
    Prod.map χ.symm (id : ℝ → ℝ) (boxCoords R σ p) with hφ₁
  have hsm : ∀ σ : ℝ, |σ| = 1 →
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (φ₁ σ) := fun σ hσ =>
    hχ.contMDiffOn_prodMap_symm.comp_contMDiff (contDiff_boxCoords R σ).contMDiff
      fun p => ⟨htgt σ hσ p, mem_univ _⟩
  have hinj : ∀ σ : ℝ, |σ| = 1 → Function.Injective (φ₁ σ) := fun σ hσ p q e => by
    have e1 : boxCoords R σ p = boxCoords R σ q := Prod.ext
      (χ.symm.injOn (htgt σ hσ p) (htgt σ hσ q) (congrArg Prod.fst e)) (congrArg Prod.snd e :)
    have hσ' : σ ≠ 0 := fun h => by simp [h] at hσ
    simp only [boxCoords, Prod.mk.injEq, Complex.mk.injEq, mul_eq_mul_left_iff, hRpos.ne', hσ',
      mul_eq_zero, or_false] at e1
    ext k
    fin_cases k
    exacts [compressLine_injective one_pos e1.1.1, compressLine_injective one_pos e1.1.2, e1.2]
  -- one of the two signs preserves the orientations
  have hpres : ∃ σ : ℝ, |σ| = 1 ∧
      (Manifold.Orientation.euclidean 3).Preserves (thickenedOrientation o) (φ₁ σ) := by
    have h1 : |(1 : ℝ)| = 1 := abs_one
    have hbij : ∀ p, Function.Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        ((𝓡 2).prod 𝓘(ℝ, ℝ)) (φ₁ 1) p) := fun p => by
      have hi : Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          ((𝓡 2).prod 𝓘(ℝ, ℝ)) (φ₁ 1) p) := by
        change Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
          (Prod.map χ.symm (id : ℝ → ℝ) ∘ boxCoords R 1) p)
        rw [mfderiv_comp p ((hχ.contMDiffOn_prodMap_symm.mdifferentiableOn
          (by simp)).mdifferentiableAt ((χ.open_target.prod isOpen_univ).mem_nhds
            ⟨htgt 1 h1 p, mem_univ _⟩))
          ((contDiff_boxCoords R 1).contMDiff.mdifferentiable (by simp) p), mfderiv_eq_fderiv]
        exact (hχ.injective_mfderiv_prodMap_symm (htgt 1 h1 p)).comp
          (injective_fderiv_boxCoords hRpos h1 p)
      refine ⟨hi, ?_⟩
      have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) =
          Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) := by simp
      let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (φ₁ 1) p
      exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := L.toLinearMap) hfin).1 hi
    have hφ1 := ((hsm 1 h1).of_le (m := 1) (by simp)).contMDiffOn (s := univ)
    rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.euclidean 3)
      (thickenedOrientation o) (hbij 0) with h0 | h0
    · exact ⟨1, h1, fun p => Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected
        isOpen_univ isPreconnected_univ hφ1 (fun q _ => hbij q) (mem_univ 0) h0 (mem_univ p)⟩
    · have hrev : (Manifold.Orientation.euclidean 3).Preserves (-thickenedOrientation o) (φ₁ 1) :=
        fun p => Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected isOpen_univ
          isPreconnected_univ hφ1 (fun q _ => hbij q) (mem_univ 0) h0 (mem_univ p)
      have hb : IsOrientedBall (thickenedOrientation o) (φ₁ 1 ∘ crossingMirror) :=
        IsOrientedBall.comp_crossingMirror ⟨hsm 1 h1, hrev, (hinj 1 h1).injOn⟩
      have he : φ₁ 1 ∘ crossingMirror = φ₁ (-1) := funext fun p => by
        simp [hφ₁, boxCoords, crossingMirror_apply, compressLine_neg]
      exact ⟨-1, by simp, he ▸ hb.2.1⟩
  obtain ⟨σ, hσ, hpres⟩ := hpres
  refine ⟨σ, R / 2, hσ, by positivity, fun r hr h hh hd => ?_⟩
  set k := r / R with hk
  have hk0 : 0 < k := div_pos hr.1 hRpos
  have hk1 : k ≤ 1 / 2 := by
    rw [hk, div_le_iff₀ hRpos]
    linarith [hr.2]
  -- the rescaling of space
  set G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun p =>
    !₂[k * compressLine 1 (p 0), k * compressLine 1 (p 1), h (p 2)] with hG
  have hGd : ContDiff ℝ ∞ G := by
    refine (contDiff_piLp 2).2 fun i => ?_
    have hc : ∀ j : Fin 3, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) =>
        k * compressLine 1 (p j) := fun j =>
      contDiff_const.mul ((contDiff_compressLine 1).comp (contDiff_euclidean.1 contDiff_id j))
    fin_cases i
    · simpa [hG] using hc 0
    · simpa [hG] using hc 1
    · simpa [hG, Function.comp_def] using hh.comp (contDiff_euclidean.1 contDiff_id 2)
  have hGinj : Function.Injective G := fun p q e => by
    have hp : ∀ i, G p i = G q i := fun i => by rw [e]
    ext i
    fin_cases i
    · exact compressLine_injective one_pos (mul_left_cancel₀ hk0.ne' (by simpa [hG] using hp 0))
    · exact compressLine_injective one_pos (mul_left_cancel₀ hk0.ne' (by simpa [hG] using hp 1))
    · exact (strictMono_of_deriv_pos hd).injective (by simpa [hG] using hp 2)
  have hGf : ∀ p w, fderiv ℝ G p w 0 = k * (deriv (compressLine 1) (p 0) * w 0) ∧
      fderiv ℝ G p w 1 = k * (deriv (compressLine 1) (p 1) * w 1) ∧
      fderiv ℝ G p w 2 = deriv h (p 2) * w 2 := fun p w => by
    have hp : ∀ i : Fin 3, HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => q i)
        (EuclideanSpace.proj (𝕜 := ℝ) i) p := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
    have hGp : ∀ i, HasFDerivAt (fun q => G q i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ G p)) p := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp p
        (hGd.differentiable (by simp) p).hasFDerivAt
    have hc : ∀ j : Fin 3, HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) =>
        k * compressLine 1 (q j))
        (k • deriv (compressLine 1) (p j) • EuclideanSpace.proj (𝕜 := ℝ) j) p := fun j =>
      (((contDiff_compressLine 1).differentiable (by simp) (p j)).hasDerivAt.comp_hasFDerivAt
        (f := fun q : EuclideanSpace ℝ (Fin 3) => q j) p (hp j)).const_mul k
    have g0 := (hGp 0).unique ((show (fun q => G q 0) =
        fun q : EuclideanSpace ℝ (Fin 3) => k * compressLine 1 (q 0) from
      funext fun q => by simp [hG]) ▸ hc 0)
    have g1 := (hGp 1).unique ((show (fun q => G q 1) =
        fun q : EuclideanSpace ℝ (Fin 3) => k * compressLine 1 (q 1) from
      funext fun q => by simp [hG]) ▸ hc 1)
    have g2 := (hGp 2).unique (((hh.differentiable (by simp) (p 2)).hasDerivAt.comp_hasFDerivAt
      (f := fun q : EuclideanSpace ℝ (Fin 3) => q 2) p (hp 2)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q => by simp [hG]))
    exact ⟨by simpa using DFunLike.congr_fun g0 w, by simpa using DFunLike.congr_fun g1 w,
      by simpa using DFunLike.congr_fun g2 w⟩
  have hGo : (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) G := by
    intro p
    rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, Module.Basis.det_apply,
      Matrix.det_fin_three]
    simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, (hGf p _).1, (hGf p _).2.1, (hGf p _).2.2]
    simp
    have := mul_pos (mul_pos (mul_pos hk0 (deriv_compressLine_pos (ε := 1) one_pos (p 0)))
      (mul_pos hk0 (deriv_compressLine_pos (ε := 1) one_pos (p 1)))) (hd (p 2))
    linarith
  have hφd : MDifferentiable 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (φ₁ σ) :=
    (hsm σ hσ).mdifferentiable (by simp)
  have hval : ∀ p : EuclideanSpace ℝ (Fin 3), φ₁ σ (G p) =
      (χ.symm ⟨r * σ * compressLine 1 (p 0), r * compressLine 1 (p 1)⟩, h (p 2)) := by
    intro p
    have hb : ∀ t, |k * compressLine 1 t| ≤ 3 := fun t => by
      rw [abs_mul, abs_of_pos hk0]
      nlinarith [abs_compressLine_lt (ε := 1) one_pos t, abs_nonneg (compressLine 1 t)]
    have hkR : R * k = r := mul_div_cancel₀ r hRpos.ne'
    simp only [hφ₁, boxCoords, hG, Prod.map, id]
    simp [compressLine_of_abs_le one_pos (hb _), ← hkR]
    congr 1
    apply Complex.ext <;> simp <;> ring
  have hmain : ∀ p ∈ standardBall, (⟨r * σ * p 0, r * p 1⟩ : ℂ) ∈ χ.target ∧
      φ₁ σ (G p) = (χ.symm ⟨r * σ * p 0, r * p 1⟩, h (p 2)) := fun p hp => by
    rw [hval p, compressLine_of_abs_le one_pos (hp 0), compressLine_of_abs_le one_pos (hp 1)]
    refine ⟨hball (Metric.mem_ball.2 ?_), rfl⟩
    rw [dist_zero_right]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    simp only [abs_mul, hσ, abs_of_pos hr.1, mul_one]
    nlinarith [hp 0, hp 1, hr.1, hr.2]
  refine ⟨φ₁ σ ∘ G, ⟨⟨(hsm σ hσ).comp hGd.contMDiff,
    fun p => (hpres (G p)).comp (hGo p) (hφd (G p))
      (hGd.contMDiff.mdifferentiable (by simp) p),
    ((hinj σ hσ).comp hGinj).injOn⟩,
    fun q => χ.symm ⟨r * σ * compressLine 1 q.1, r * compressLine 1 q.2⟩, h,
    strictMono_of_deriv_pos hd, ?_, hval, fun p hp => ?_⟩, fun p => congrArg Prod.snd (hval p),
    hmain⟩
  · have h0 : compressLine 1 0 = 0 := compressLine_of_abs_le one_pos (by norm_num)
    simp only [h0, mul_zero]
    rw [show (⟨0, 0⟩ : ℂ) = 0 from rfl, ← hχ.map_self]
    exact χ.left_inv hχ.mem_source
  · obtain ⟨ht, he⟩ := hmain p hp
    have hσ' : σ ≠ 0 := fun h => by simp [h] at hσ
    rw [Function.comp_apply, he]
    constructor
    · intro hV
      have h1 := hχ.inter_subset ⟨χ.map_target ht, hV⟩
      have h2 := χ.right_inv ht
      rw [mem_singleton_iff.1 h1, hχ.map_self] at h2
      simpa [Complex.ext_iff, hr.1.ne, hr.1.ne', hσ', eq_comm] using h2
    · rintro ⟨h0, h1⟩
      rw [h0, h1, mul_zero, mul_zero]
      change χ.symm (⟨0, 0⟩ : ℂ) ∈ V
      rw [show (⟨0, 0⟩ : ℂ) = 0 from rfl, ← hχ.map_self, χ.left_inv hχ.mem_source]
      exact hv

end Skein.RogerYang.Merge
