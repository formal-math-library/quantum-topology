import Canon.Other.Proofs.Lemmas.Manifold.Flow
import Canon.Other.Proofs.Lemmas.Manifold.FlowSpeed
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Position.Nudge
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A family of diffeomorphisms raising a function

On a compact manifold a small function supported in a compact set of regular points of a function
is added to it by the end of a smooth family of diffeomorphisms which starts at the identity and
fixes the zeros of the small function. The inverses form a smooth family as well.

## Main results

* `Canon.exists_diffeomorph_family`
* `Canon.exists_raise_family`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Moving points along a flow for the times `s` times a small function gives, for `s` from zero
to one, a smooth family of diffeomorphisms with smooth inverses. -/
theorem exists_diffeomorph_family {v : (x : M) → TangentSpace 𝓘(ℝ, E) x} {Φ : ℝ → M → M}
    (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fun p : ℝ × M => Φ p.1 p.2)
    (h0 : ∀ x, Φ 0 x = x) (hadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x))
    (hint : ∀ x, IsMIntegralCurve (fun t => Φ t x) v) {d : M → ℝ}
    (hd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ d) {B : ℝ} (hB : ∀ x, |d x| ≤ B)
    (hv : ∀ x, |fieldDeriv d v x| < 1) :
    ∃ Θ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M,
      ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : ℝ × M => (Θ p.1).symm p.2) ∧
      ∀ s x, Θ s x = Φ (Real.smoothTransition s * d x) x := by
  set κ := Real.smoothTransition
  let δ : ℝ × M → ℝ := fun p => κ p.1 * d p.2
  have hδ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ δ :=
    (Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).mul (hd.comp contMDiff_snd)
  let v' : (p : ℝ × M) → TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, E)) p := fun p =>
    ((0 : ℝ), (show E from v p.2))
  let Φ' : ℝ → ℝ × M → ℝ × M := fun t p => (p.1, Φ t p.2)
  have hΦ' : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod 𝓘(ℝ, E))) (𝓘(ℝ).prod 𝓘(ℝ, E)) ∞
      fun p : ℝ × ℝ × M => Φ' p.1 p.2 :=
    (contMDiff_fst.comp contMDiff_snd).prodMk
      (hΦ.comp (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd)))
  have hint' : ∀ p, IsMIntegralCurve (fun t => Φ' t p) v' := fun p t => by
    refine ((hasMFDerivAt_const (I := 𝓘(ℝ)) (I' := 𝓘(ℝ)) p.1 t).prodMk
      (hint p.2 t)).congr_mfderiv ?_
    exact ContinuousLinearMap.ext_ring (Prod.ext (smul_zero (1 : ℝ)).symm rfl)
  have hδ' : ∀ p : ℝ × M, fieldDeriv δ v' p = κ p.1 * fieldDeriv d v p.2 := fun p => by
    have h1 := hasDerivAt_comp_flow_neg hint' hδ p 0
    have h2 : HasDerivAt (fun t => δ (Φ' (-t) p)) (κ p.1 * -fieldDeriv d v (Φ (-0) p.2)) 0 :=
      (hasDerivAt_comp_flow_neg hint hd p.2 0).const_mul (κ p.1)
    have h := h1.unique h2
    rw [neg_zero, show Φ' 0 p = p from Prod.ext rfl (h0 _), h0, mul_neg] at h
    exact neg_injective h
  obtain ⟨Ψ, hΨ⟩ := exists_diffeomorph_nudge hΦ' (fun p => Prod.ext rfl (h0 _))
    (fun s t p => Prod.ext rfl (hadd s t _)) hint' hδ (B := B)
    (fun p => by
      rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans (hB _))
    fun p => by
      rw [hδ', abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans_lt (hv _)
  have hfst : ∀ p, (Ψ.symm p).1 = p.1 := fun p => by
    have h := congrArg Prod.fst ((hΨ (Ψ.symm p)).symm.trans (Ψ.apply_symm_apply p))
    exact h
  have hsnd : ∀ q : ℝ × M, (Ψ q).2 = Φ (κ q.1 * d q.2) q.2 := fun q => by rw [hΨ]
  let Θ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M := fun s =>
    { toFun := fun x => (Ψ (s, x)).2
      invFun := fun y => (Ψ.symm (s, y)).2
      left_inv := fun x => by
        show (Ψ.symm (s, (Ψ (s, x)).2)).2 = x
        rw [show ((s, (Ψ (s, x)).2) : ℝ × M) = Ψ (s, x) from
          Prod.ext (by rw [hΨ]) rfl, Ψ.symm_apply_apply]
      right_inv := fun y => by
        show (Ψ (s, (Ψ.symm (s, y)).2)).2 = y
        rw [show ((s, (Ψ.symm (s, y)).2) : ℝ × M) = Ψ.symm (s, y) from
          Prod.ext (hfst (s, y)).symm rfl, Ψ.apply_symm_apply]
      contMDiff_toFun :=
        contMDiff_snd.comp (Ψ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))
      contMDiff_invFun :=
        contMDiff_snd.comp (Ψ.symm.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)) }
  exact ⟨Θ, contMDiff_snd.comp Ψ.symm.contMDiff, fun s x => hsnd (s, x)⟩

/-- A small function supported in a compact set of regular points of `H` is added to `H` by a
family of diffeomorphisms from the identity, fixing the zeros of the small function. -/
theorem exists_raise_family [T2Space M] [CompactSpace M] {H : M → ℝ}
    (hH : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ H) {C : Set M} (hC : IsCompact C)
    (hreg : ∀ x ∈ C, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H x ≠ 0) :
    ∃ v : (x : M) → TangentSpace 𝓘(ℝ, E) x,
      CMDiff ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle 𝓘(ℝ, E) M)) ∧
      ∃ η > 0, ∀ d : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ d → (∀ x ∉ C, d x = 0) →
        (∀ x, |d x| < η ∧ |fieldDeriv d v x| < η) →
        ∃ Θ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M,
          ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : ℝ × M => (Θ p.1).symm p.2) ∧
          (∀ x, Θ 0 x = x) ∧ (∀ s x, d x = 0 → Θ s x = x) ∧
          ∀ x, H (Θ 1 x) = H x + d x := by
  obtain ⟨v, -, V, hv, -, -, hV, hCV, -, hV1⟩ :=
    exists_field_mfderiv_eq_one isOpen_univ hH.contMDiffOn hC (subset_univ C) hreg
  obtain ⟨ψ, hψ, hψ0, hψadd, hψint⟩ := exists_flow hv
  obtain ⟨η₀, hη₀, hηV⟩ : ∃ η > 0, ∀ t : ℝ, |t| < η → ∀ p ∈ C, ψ t p ∈ V := by
    obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.1 (hC.eventually_forall_of_forall_eventually
      (P := fun t p => ψ t p ∈ V) (x₀ := (0 : ℝ)) fun p hp =>
        hψ.continuous.continuousAt.preimage_mem_nhds (hV.mem_nhds (by
          show ψ 0 p ∈ V
          rw [hψ0]; exact hCV hp)))
    exact ⟨η, hη, fun t ht p hp => h (by rwa [Real.dist_eq, sub_zero]) p hp⟩
  refine ⟨v, hv, min η₀ 1, lt_min hη₀ one_pos, fun d hd hdC hdη => ?_⟩
  obtain ⟨Θ, hΘs, hΘ⟩ := exists_diffeomorph_family hψ hψ0 hψadd hψint hd (B := η₀)
    (fun x => ((hdη x).1.trans_le (min_le_left _ _)).le)
    fun x => (hdη x).2.trans_le (min_le_right _ _)
  refine ⟨Θ, hΘs, fun x => ?_, fun s x hx => ?_, fun x => ?_⟩
  · rw [hΘ, Real.smoothTransition.zero, zero_mul, hψ0]
  · rw [hΘ, hx, mul_zero, hψ0]
  rw [hΘ, Real.smoothTransition.one, one_mul]
  by_cases hdx : d x = 0
  · rw [hdx, hψ0, add_zero]
  have hx : x ∈ C := by_contra fun h => hdx (hdC x h)
  have hder : ∀ t ∈ Ioo (-η₀) η₀, HasDerivAt (fun s => H (ψ s x) - s) 0 t := fun t ht => by
    have h := (hasDerivAt_map_curve (G := H) (hψint x) (t := t) ((hH _).mdifferentiableAt (by simp))
      (hV1 _ (hηV t (abs_lt.2 ht) x hx))).sub (hasDerivAt_id t)
    rwa [sub_self] at h
  have h := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t ht => (hder t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hder t ht).deriv)
    (abs_lt.1 ((hdη x).1.trans_le (min_le_left _ _))) (⟨by linarith, hη₀⟩ : (0 : ℝ) ∈ Ioo (-η₀) η₀)
  simp only [hψ0, sub_zero] at h
  linarith

end Canon

end
