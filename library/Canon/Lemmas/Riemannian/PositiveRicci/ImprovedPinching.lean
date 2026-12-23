/-
Improved pinching of the traceless Ricci tensor along a Ricci flow.
-/
import Canon.Lemmas.Riemannian.PositiveRicci.GlobalScalars
import Canon.Lemmas.Riemannian.ThreeDim.TracelessEvolution
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Improved pinching

* `Riemannian.Coord.quotient_rpow_rate_nonpos`: the rate of `p / r ^ s` at a spatial maximum.
* `Riemannian.Global.tfSq_le_mul_rpow`: Hamilton's improved pinching, the preserved bound
  `|Ric°|² ≤ C R ^ (2 - δ)` for a flow on a closed three-manifold with `Ric ≥ ε R g`.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter Matrix
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace Riemannian

namespace Coord

variable {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {y : Space n}
  {p r : Space n → ℝ}

/-- **The rate of `p / r ^ s` at a spatial maximum**, for `1 ≤ s ≤ 2`: the reaction terms
decide its sign, as the gradient terms are absorbed by `D` through `|dp|² ≤ 4 p D`. -/
theorem quotient_rpow_rate_nonpos (hg : IsMetricOn g U) (hy : y ∈ U) (hp : ContDiffOn ℝ ∞ p U)
    (hr : ContDiffOn ℝ ∞ r U) (hpos : 0 < r y) (hp0 : 0 ≤ p y) {s D Q N p' r' : ℝ}
    (hs : 1 ≤ s) (hs' : s ≤ 2) (hD : 0 ≤ D) (hkato : gradInner g p p y ≤ 4 * p y * D)
    (hd0 : ∀ i, pd i (fun z => p z * r z ^ (-s)) y = 0)
    (hlap : lap g (fun z => p z * r z ^ (-s)) y ≤ 0)
    (hp' : p' - lap g p y ≤ -2 * D + Q) (hr' : r' - lap g r y = N)
    (hQ : r y * Q ≤ s * N * p y) :
    p' * r y ^ (-s) + p y * (-s * r y ^ (-s - 1) * r') ≤ 0 := by
  set V := U ∩ r ⁻¹' Ioi 0 with hV
  have hVo : IsOpen V := hr.continuousOn.isOpen_inter_preimage hg.isOpen isOpen_Ioi
  have hgV : IsMetricOn g V :=
    ⟨hVo, hg.contDiffOn.mono inter_subset_left, hg.symm, fun z hz => hg.pos z hz.1⟩
  have hyV : y ∈ V := ⟨hy, hpos⟩
  have hpV := hp.mono (inter_subset_left : V ⊆ U)
  have hrV := hr.mono (inter_subset_left : V ⊆ U)
  have hφ : ∀ z, 0 < z → HasDerivAt (fun a : ℝ => a ^ (-s)) (-s * z ^ (-s - 1)) z :=
    fun z hz => Real.hasDerivAt_rpow_const (Or.inl hz.ne')
  have hφ' := (Real.hasDerivAt_rpow_const (p := -s - 1) (Or.inl hpos.ne')).const_mul (-s)
  set P : Space n → ℝ := (fun a : ℝ => a ^ (-s)) ∘ r with hP
  have hPs : ContDiffOn ℝ ∞ P V := hrV.rpow_const_of_ne fun z hz => (show 0 < r z from hz.2).ne'
  have hdr := differentiableAt_of_contDiffOn hVo hrV hyV
  have hdp := differentiableAt_of_contDiffOn hVo hpV hyV
  have hdP := differentiableAt_of_contDiffOn hVo hPs hyV
  have hu : (fun z => p z * r z ^ (-s)) = p * P := rfl
  have e1 : r y ^ (-s - 1) = r y ^ (-s) / r y := Real.rpow_sub_one hpos.ne' _
  have e2 : r y ^ (-s - 1 - 1) = r y ^ (-s) / r y / r y := by
    rw [Real.rpow_sub_one hpos.ne', e1]
  set c := r y ^ (-s) with hc
  have hcpos : 0 < c := Real.rpow_pos_of_pos hpos _
  have hd : ∀ i, pd i p y = s * p y / r y * pd i r y := fun i => by
    have h := hd0 i
    rw [hu, pd_pi_mul hdp hdP, pd_comp_hasDerivAt hdr (hφ _ hpos), e1] at h
    simp only [hP, Function.comp_apply, ← hc] at h
    field_simp at h ⊢
    linarith [mul_left_cancel₀ hcpos.ne' (show c * (pd i p y * r y) = c * (s * p y * pd i r y) by
      linarith)]
  set X := gradInner g r r y with hX
  have hX0 : 0 ≤ X := by
    have := compSq_nonneg hg hy (fun a : Fin 1 → Fin n => pd (a 0) r)
    rwa [compSq, compInner_pd] at this
  have hpr : gradInner g p r y = s * p y / r y * X := by
    simp only [hX, gradInner, hd, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hpp : gradInner g p p y = (s * p y / r y) ^ 2 * X := by
    simp only [hX, gradInner, hd, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hu, lap_mul hgV hpV hPs hyV, lap_comp (φ' := fun a => -s * a ^ (-s - 1)) hVo hrV hyV
    (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hpos) fun a ha => hφ a ha) hφ', hP,
    gradInner_comp_right hdr (hφ _ hpos), hpr, e1, e2] at hlap
  simp only [Function.comp_apply, ← hc, ← hX] at hlap
  rw [e1]
  have hgrad : s * (s - 1) * p y * X / r y ^ 2 ≤ 2 * D := by
    rw [hpp] at hkato
    rcases hp0.eq_or_lt with h | h
    · simp [← h, mul_nonneg two_pos.le hD]
    · rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hkato
      rw [div_le_iff₀ (by positivity)]
      have h1 : s ^ 2 * p y * X ≤ 4 * D * r y ^ 2 := le_of_mul_le_mul_left (a := p y)
        (by linarith) h
      have h2 : s * (s * (s - 1) * p y * X) ≤ s * (2 * D * r y ^ 2) := by
        have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ s - 1)
        nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ 2 - s) hD) (sq_nonneg (r y))]
      exact le_of_mul_le_mul_left h2 (by linarith)
  have hQ' : Q - s * N * p y / r y ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ hpos]
    linarith
  have key : p' - s * p y / r y * r' ≤ 0 := by
    have hlap' : lap g p y - s * p y / r y * lap g r y +
        (s * (s + 1) - 2 * s ^ 2) * p y * X / r y ^ 2 ≤ 0 := by
      refine nonpos_of_mul_nonpos_right ?_ hcpos
      refine le_of_eq_of_le ?_ hlap
      field_simp
      ring
    subst hr'
    have : (s * (s + 1) - 2 * s ^ 2) * p y * X / r y ^ 2 =
        -(s * (s - 1) * p y * X / r y ^ 2) := by ring
    have : s * (r' - lap g r y) * p y / r y =
        s * p y / r y * r' - s * p y / r y * lap g r y := by ring
    linarith
  calc _ = c * (p' - s * p y / r y * r') := by field_simp; ring
    _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hcpos.le key



/-- A lower bound of the Ricci tensor, as a positive semidefinite matrix. -/
theorem posSemidef_ricMatrix_sub (hg : IsMetricOn g U) (hy : y ∈ U) {c : ℝ}
    (h : ∀ v, c * g y v v ≤ ricci g y v v) :
    (ricMatrix g y - c • gram g y).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial,
      (isSymm_ricMatrix hg hy).eq] using
      congrArg (c • ·) (Matrix.ext fun a b => gram_symm hg y b a : (gram g y)ᵀ = gram g y)
  · have := h (WithLp.toLp 2 x)
    rw [ricci_eq_sum_ric hg hy, apply_eq_sum_gram] at this
    simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Pi.star_apply, star_trivial, Finset.mul_sum, ricMatrix, Matrix.of_apply, sub_mul, mul_sub,
      Finset.sum_sub_distrib] at this ⊢
    rw [sub_nonneg]
    simp only [mul_comm, mul_left_comm, mul_assoc] at this ⊢
    exact this

end Coord

namespace Global

variable {M : Type*} [TopologicalSpace M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)} {T ε δ C t : ℝ}

/-- **Improved pinching**: along a Ricci flow on a closed three-manifold whose scalar curvature
is positive and whose Ricci tensor is at least `ε R g`, a bound `|Ric°|² ≤ C R ^ (2 - δ)` with
`0 ≤ δ ≤ min 1 (3 ε²)` is preserved. -/
theorem tfSq_le_mul_rpow
    (hg : IsRicciFlowOn g (Ico 0 T)) (hpos : ∀ t ∈ Ico 0 T, ∀ x, 0 < scal (g t) x)
    (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hδ : δ ≤ 3 * ε ^ 2)
    (hpinch : ∀ t ∈ Ico 0 T, ∀ (x : M) (v : TangentSpace (𝓡 3) x),
      ε * scal (g t) x * (g t).inner x v v ≤ ricciTensor (g t) x v v)
    (h0 : ∀ x, tfSq (g 0) x ≤ C * scal (g 0) x ^ (2 - δ))
    (ht : t ∈ Ico 0 T) (x : M) : tfSq (g t) x ≤ C * scal (g t) x ^ (2 - δ) := by
  have hscal : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, ∀ s ∈ Ico 0 T, ∀ y ∈ e.target,
      0 < Coord.scal (chartMetric (g s).inner e) y := fun e he s hs y hy => by
    have := hpos s hs (e.symm y)
    rwa [scal_eq _ he (e.map_target hy), e.right_inv hy] at this
  suffices h : tfSq (g t) x * scal (g t) x ^ (-(2 - δ)) ≤ C + 0 * t by
    have hR := hpos t ht x
    rwa [zero_mul, add_zero, Real.rpow_neg hR.le, ← div_eq_mul_inv,
      div_le_iff₀ (Real.rpow_pos_of_pos hR _)] at h
  have h00 : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, ht.1.trans_lt ht.2⟩
  refine le_add_mul_of_chart (g := g) (u := fun s z => tfSq (g s) z * scal (g s) z ^ (-(2 - δ)))
    (fun e s y => Coord.tfSq (chartMetric (g s).inner e) y *
      Coord.scal (chartMetric (g s).inner e) y ^ (-(2 - δ))) ?_ ?_ ?_ (fun z => ?_) ht x
  · intro e he
    have hm := hg.isMetricFamilyOn_chart he
    exact hm.contDiffOn_tfSq.mul (hm.contDiffOn_scal.rpow_const_of_ne
      fun p hp => (hscal e he p.1 hp.1 p.2 hp.2).ne')
  · intro e he s _ z hz
    simp only [tfSq_eq _ he hz, scal_eq _ he hz]
  · intro e he s hs y hy d hd hd0 hlap
    set G := fun r => chartMetric (g r).inner e with hGdef
    have hf : Coord.IsFlowOn G (Ico 0 T) e.target := hg.isFlowOn_chart he
    have hs' : s ∈ Ico 0 T := ⟨hs.1.le, hs.2⟩
    have hm := hf.isMetricOn s
    have hR := hscal e he s hs' y hy
    have hP' := ThreeDim.hasDerivWithinAt_tfSq hf hg.ordConnected hg.nontrivial hs' hy
    have hRd := hf.hasDerivWithinAt_scal hg.ordConnected hg.nontrivial hs' hy
    have hd' := hP'.mul (hRd.rpow_const (p := -(2 - δ)) (Or.inl hR.ne'))
    refine ((uniqueDiffOn_Ico 0 T s hs').eq_deriv _ hd hd').le.trans ?_
    have hgA : ∀ v, ε * Coord.scal (G s) y * G s y v v ≤ ricci (G s) y v v := fun v => by
      let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
        mfderiv (𝓡 3) (𝓡 3) e.symm y
      have hA : (mfderiv (𝓡 3) (𝓡 3) e (e.symm y)) (A v) = v :=
        congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => L v)
          ((mdifferentiable_of_mem_atlas (I := 𝓡 3) he).comp_symm_deriv hy)
      have h := (hpinch s hs' (e.symm y) (A v)).trans_eq
        (ricciTensor_eq_ricci (g s) he (e.map_target hy) _ _)
      rw [hA, scal_eq _ he (e.map_target hy), e.right_inv hy] at h
      exact h
    set A := (Coord.gram (G s) y)⁻¹ * Coord.ricMatrix (G s) y
    have hRA : Coord.scal (G s) y = A.trace := Coord.scal_eq_trace hm hy
    have hreact := ThreeDim.traceless_reaction (Coord.posDef_gram hm hy)
      (Coord.isSymm_ricMatrix hm hy) hε (hRA ▸ hR.le)
      (by have := Coord.posSemidef_ricMatrix_sub hm hy hgA; rwa [hRA] at this) hδ
    have h := Coord.quotient_rpow_rate_nonpos hm hy (Coord.contDiffOn_tfSq hm)
      (Coord.contDiffOn_scal hm) hR (Coord.compSq_nonneg hm hy _) (s := 2 - δ)
      (N := 2 * (A ^ 2).trace) (by linarith) (by linarith)
      (Coord.compSq_nonneg hm hy _) (Coord.gradInner_tfSq_le hm hy) hd0 hlap
      (Q := 26 / 3 * A.trace * (A ^ 2).trace - 8 * (A ^ 3).trace - 2 * A.trace ^ 3)
      (p' := Coord.lap (G s) (Coord.tfSq (G s)) y -
        2 * Coord.compSq (G s) (Coord.cov (G s) (Coord.tfRic (G s))) y +
        (26 / 3 * A.trace * (A ^ 2).trace - 8 * (A ^ 3).trace - 2 * A.trace ^ 3))
      (le_of_eq (by ring)) (add_sub_cancel_left _ _)
      (by rw [hRA, ThreeDim.tfSq_eq_trace hm hy]; exact hreact)
    refine le_of_eq_of_le ?_ h
    rw [← Coord.compInner_two]
    change _ + _ * ((_ + 2 * Coord.compSq (G s) (Coord.ricComp (G s)) y) * _ * _) = _
    rw [Coord.compSq_ricComp_eq_trace hm hy]
    simp only [A]
    ring
  · have hR := hpos 0 h00 z
    rw [Real.rpow_neg hR.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hR _)]
    exact h0 z

end Global

end Riemannian
