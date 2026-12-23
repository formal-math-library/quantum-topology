/-
Convergent coordinates along holomorphic curves.
-/
import Canon.Lemmas.Analysis.EquicontinuousDerivative
import Canon.Lemmas.EmbeddedContact.WeightedCurve.PiecesInBoxes
import Canon.Lemmas.SeibergWitten.VortexPosition.AxisChart
import Canon.Lemmas.SeibergWitten.VortexPosition.BoxTrace

/-!
# Convergent coordinates

If coordinates along holomorphic curves tend to coordinates along another one at each point, and
their derivatives are bounded, then the changes of coordinates tend to the identity, with their
first derivatives, and the almost complex structures converge.

## Main results

* `SeibergWitten.VortexPosition.exists_tendsto_change`: changes of coordinates.
* `SeibergWitten.VortexPosition.tendsto_axisStructure`: the almost complex structures.
* `SeibergWitten.VortexPosition.tendsto_invFunOn_axisChart`: the inverse coordinates.
* `SeibergWitten.VortexPosition.eventually_norm_axisChart_sub_le`: functions are nearly linear.
-/

open Complex EmbeddedContact Filter Function Manifold Metric FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexPosition

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : ℕ → ℝ → Y → Fin 3 → ℝ}
  {v' : ℝ → Y → Fin 3 → ℝ} {K : ℝ} {Φ Φ' : ℂ × ℂ → ℝ × Y} {p : ℂ × ℂ}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The chain rule for coordinates that agree near a point. -/
theorem boxDeriv_eq_comp {Θ : ℂ × ℂ → ℂ × ℂ} (h : Φ =ᶠ[𝓝 p] fun q => Φ' (Θ q))
    (hΦ' : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ' (Θ p))
    (hΘ : DifferentiableAt ℝ Θ p) : boxDeriv Φ p = boxDeriv Φ' (Θ p) ∘L fderiv ℝ Θ p :=
  (congrArg₂ ContinuousLinearMap.prod (h.fun_comp Prod.fst).fderiv_eq
    (h.fun_comp Prod.snd).mfderiv_eq).trans (boxDeriv_comp (hΦ'.of_le (by simp)) hΘ)

/-- The chain rule for the differential as a quaternion. -/
theorem boxQuaternion_eq_comp {Θ : ℂ × ℂ → ℂ × ℂ} (h : Φ =ᶠ[𝓝 p] fun q => Φ' (Θ q))
    (hΦ' : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ' (Θ p))
    (hΘ : DifferentiableAt ℝ Θ p) :
    boxQuaternion he Φ p = boxQuaternion he Φ' (Θ p) ∘L fderiv ℝ Θ p := by
  have h1 := boxDeriv_eq_comp h hΦ' hΘ
  have h2 : ∀ y y' : Y, y = y' → ∀ w : EuclideanSpace ℝ (Fin 3),
      (he.toBasisAt (mem_univ y)).equivFun w = (he.toBasisAt (mem_univ y')).equivFun w := by
    rintro y _ rfl w
    rfl
  have h3 (i : Option (Fin 3)) :
      boxComponent he Φ p i = boxComponent he Φ' (Θ p) i ∘L fderiv ℝ Θ p := by
    refine ContinuousLinearMap.ext fun x => ?_
    have h4 := DFunLike.congr_fun h1 x
    rcases i with _ | k
    · exact congrArg Prod.fst h4
    · refine (congrFun (h2 _ _ (congrArg Prod.snd h.self_of_nhds) _) k).trans ?_
      exact congrArg (fun w => (he.toBasisAt (mem_univ (Φ' (Θ p)).2)).equivFun w.2 k) h4
  refine ContinuousLinearMap.ext fun x => ?_
  simp only [boxQuaternion, h3, _root_.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply]

/-- The derivative of a function on `ℝ × Y` in coordinates. -/
theorem norm_fderiv_comp_box_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → Y → V} (hf : IsSmoothFunctionFamily f) {C : ℝ}
    (hC : ∀ i t y, ‖pathDeriv e i f t y‖ ≤ C)
    (hΦ : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) Φ p) :
    ‖fderiv ℝ (fun q => f (Φ q).1 (Φ q).2) p‖ ≤ 4 * C * ‖boxQuaternion he Φ p‖ := by
  rw [(hasFDerivAt_comp_box he hf hΦ).fderiv]
  refine (norm_sum_le _ _).trans ?_
  have h1 (i : Option (Fin 3)) : ‖(boxComponent he Φ p i).smulRight
      (pathDeriv e i f (Φ p).1 (Φ p).2)‖ ≤ C * ‖boxQuaternion he Φ p‖ := by
    rw [ContinuousLinearMap.norm_smulRight_apply, mul_comm]
    refine mul_le_mul (hC i _ _) (ContinuousLinearMap.opNorm_le_bound _
      (boxQuaternion he Φ p).opNorm_nonneg fun x => ?_) (norm_nonneg _)
        ((norm_nonneg _).trans (hC i (Φ p).1 (Φ p).2))
    rw [← inner_boxQuaternion]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [norm_pathUnit, mul_one]
    exact (boxQuaternion he Φ p).le_opNorm x
  refine (Finset.sum_le_sum fun i _ => h1 i).trans_eq ?_
  simp [Fintype.card_option]
  ring

variable {Z : ℕ → Set (ℝ × Y)} {Z' : Set (ℝ × Y)} {Ψ : ℕ → ℂ × ℂ → ℝ × Y} {Ψ' : ℂ × ℂ → ℝ × Y}
  {J : ℕ → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {J' : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}

section Limit

variable [CompactSpace Y] [T2Space Y]
  (h : ∀ᶠ n in atTop, MovingPath.IsAxisChart he (v n) K (Z n) (Ψ n) (J n))
  (hlim : ∀ p ∈ ball (0 : ℂ × ℂ) 2, Tendsto (fun n => Ψ n p) atTop (𝓝 (Ψ' p)))
  (hp : p ∈ ball (0 : ℂ × ℂ) 2)

include h hlim hp

/-- **Convergent coordinates** converge uniformly near each point. -/
theorem tendsto_axisChart :
    Tendsto (fun x : ℕ × (ℂ × ℂ) => Ψ x.1 x.2) (atTop ×ˢ 𝓝 p) (𝓝 (Ψ' p)) := by
  obtain ⟨N, ι, hι, hιe, -⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 3) (M := Y)
  have h1 {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ → Y → V}
      (hf : IsSmoothFunctionFamily f) (hC : ∃ C, ∀ i t y, ‖pathDeriv e i f t y‖ ≤ C) :
      Tendsto (fun x : ℕ × (ℂ × ℂ) => f (Ψ x.1 x.2).1 (Ψ x.1 x.2).2) (atTop ×ˢ 𝓝 p)
        (𝓝 (f (Ψ' p).1 (Ψ' p).2)) := by
    obtain ⟨C, hC⟩ := hC
    have h2 := tendsto_sub_of_norm_fderiv_le (f := fun n q => f (Ψ n q).1 (Ψ n q).2) (p := p)
      (l := atTop) (C := 4 * C * K) (convex_ball (0 : ℂ × ℂ) 2) (isOpen_ball.mem_nhds hp) (by
        filter_upwards [h] with n hn q hq
        have h3 := hn.isBox.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds hq)
        have h4 := h3.mdifferentiableAt (by simp)
        refine ⟨(hasFDerivAt_comp_box he hf h4).differentiableAt,
          (norm_fderiv_comp_box_le (he := he) hf hC h4).trans ?_⟩
        have h5 := hn.norm_iteratedFDeriv_le q hq 0 (by simp)
        rw [norm_iteratedFDeriv_zero] at h5
        have h6 := (norm_nonneg _).trans (hC none (Ψ n q).1 (Ψ n q).2)
        gcongr)
    have h3 := (hf.continuous.tendsto (Ψ' p)).comp ((hlim p hp).comp (tendsto_fst (g := 𝓝 p)))
    simpa using h2.add h3
  have h2 : IsSmoothFunctionFamily fun (_ : ℝ) y => ι y := hι.comp contMDiff_snd
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (f := fun y (k : Fin 3) => frameDeriv e k ι y) (continuous_pi fun k =>
      (h2.frameDeriv he k).continuous.comp (continuous_const (y := (0 : ℝ)).prodMk
        continuous_id)).continuousOn
  refine Tendsto.prodMk_nhds (x := (Ψ' p).1) (y := (Ψ' p).2) (h1 (f := fun t _ => t)
    contMDiff_fst ⟨1, fun i t y => ?_⟩)
      (hιe.isInducing.tendsto_nhds_iff.2 (h1 h2 ⟨C, fun i t y => ?_⟩))
  · rcases i with _ | k
    · simp [pathDeriv]
    · simp only [pathDeriv, frameDeriv, mfderiv_const]
      exact norm_zero.trans_le zero_le_one
  · rcases i with _ | k
    · simpa [pathDeriv] using (norm_nonneg _).trans (hC y trivial)
    · exact (norm_le_pi_norm _ k).trans (hC y trivial)

end Limit

section Change

variable [CompactSpace Y] [T2Space Y] (h' : MovingPath.IsAxisChart he v' K Z' Ψ' J')
  (h : ∀ᶠ n in atTop, MovingPath.IsAxisChart he (v n) K (Z n) (Ψ n) (J n))
  (hlim : ∀ p ∈ ball (0 : ℂ × ℂ) 2, Tendsto (fun n => Ψ n p) atTop (𝓝 (Ψ' p)))

include h' h hlim

/-- **Changes of coordinates** tend to the identity, with their derivatives. -/
theorem exists_tendsto_change : ∃ T : ℕ → ℂ × ℂ → ℂ × ℂ, ∀ p ∈ ball (0 : ℂ × ℂ) 2,
    (∀ᶠ x : ℕ × (ℂ × ℂ) in atTop ×ˢ 𝓝 p, ContDiffAt ℝ ∞ (T x.1) x.2 ∧ T x.1 x.2 ∈ ball 0 2 ∧
      Ψ' (T x.1 x.2) = Ψ x.1 x.2) ∧
    Tendsto (fun x : ℕ × (ℂ × ℂ) => T x.1 x.2) (atTop ×ˢ 𝓝 p) (𝓝 p) ∧
    Tendsto (fun x : ℕ × (ℂ × ℂ) => fderiv ℝ (T x.1) x.2) (atTop ×ˢ 𝓝 p)
      (𝓝 (ContinuousLinearMap.id ℝ (ℂ × ℂ))) := by
  let T (n : ℕ) (q : ℂ × ℂ) : ℂ × ℂ := invFunOn Ψ' (ball 0 2) (Ψ n q)
  have hb {q : ℂ × ℂ} (hq : q ∈ ball (0 : ℂ × ℂ) 2) : Ψ' '' ball 0 2 ∈ 𝓝 (Ψ' q) :=
    (h'.isBox.isOpen_image isOpen_ball isOpen_ball subset_rfl).mem_nhds (mem_image_of_mem Ψ' hq)
  have h0 {q : ℂ × ℂ} (hq : q ∈ ball (0 : ℂ × ℂ) 2) :
      Tendsto (fun x : ℕ × (ℂ × ℂ) => T x.1 x.2) (atTop ×ˢ 𝓝 q) (𝓝 q) := by
    have h1 := (h'.isBox.contMDiffAt_invFunOn isOpen_ball
      (mem_image_of_mem Ψ' hq)).continuousAt.tendsto.comp (tendsto_axisChart h hlim hq)
    rwa [h'.isBox.injOn.leftInvOn_invFunOn hq] at h1
  -- the chain rule
  have h1 {q : ℂ × ℂ} (hq : q ∈ ball (0 : ℂ × ℂ) 2) : ∀ᶠ x : ℕ × (ℂ × ℂ) in atTop ×ˢ 𝓝 q,
      ContDiffAt ℝ ∞ (T x.1) x.2 ∧ T x.1 x.2 ∈ ball 0 2 ∧ Ψ' (T x.1 x.2) = Ψ x.1 x.2 ∧
        boxQuaternion he (Ψ x.1) x.2 = boxQuaternion he Ψ' (T x.1 x.2) ∘L fderiv ℝ (T x.1) x.2 := by
    filter_upwards [tendsto_axisChart h hlim hq (hb hq), h.prod_mk (isOpen_ball.mem_nhds hq)]
      with x hx hx'
    have h2 := hx'.1.isBox.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds hx'.2)
    have h3 : ContDiffAt ℝ ∞ (T x.1) x.2 :=
      ((h'.isBox.contMDiffAt_invFunOn isOpen_ball hx).comp x.2 h2).contDiffAt
    have h4 : T x.1 x.2 ∈ ball 0 2 := invFunOn_mem hx
    refine ⟨h3, h4, invFunOn_eq hx, boxQuaternion_eq_comp ?_
      (h'.isBox.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds h4)) (h3.differentiableAt (by simp))⟩
    filter_upwards [h2.continuousAt ((h'.isBox.isOpen_image isOpen_ball isOpen_ball
      subset_rfl).mem_nhds hx)] with q hq using (invFunOn_eq hq).symm
  refine ⟨T, fun p hp => ⟨(h1 hp).mono fun x hx => ⟨hx.1, hx.2.1, hx.2.2.1⟩, h0 hp, ?_⟩⟩
  rw [← fderiv_fun_id (𝕜 := ℝ) (x := p)]
  refine tendsto_fderiv_of_tendsto_sub ((h1 hp).mono fun x hx => hx.1.differentiableAt (by simp)) ?_
    differentiableAt_fun_id ?_
  · let A (q : ℂ × ℂ) : ℍ[ℝ] →L[ℝ] ℂ × ℂ := (boxQuaternion he Ψ' q).inverse
    have hi {q : ℂ × ℂ} (hq : q ∈ ball (0 : ℂ × ℂ) 2) : (boxQuaternion he Ψ' q).IsInvertible :=
      isInvertible_boxQuaternion he (h'.isBox.injective_boxDeriv q hq)
    have hA : Tendsto A (𝓝 p) (𝓝 (A p)) :=
      ((hi hp).contDiffAt_map_inverse (n := 0)).continuousAt.comp
        ((h'.contDiffOn_boxQuaternion isOpen_ball).continuousOn.continuousAt
          (isOpen_ball.mem_nhds hp))
    have hp' : Tendsto (fun x : ℕ × (ℂ × ℂ) => (x.1, p)) (atTop ×ˢ 𝓝 p) (atTop ×ˢ 𝓝 p) :=
      tendsto_fst.prodMk tendsto_const_nhds
    have h2 := tendsto_sub_of_norm_fderiv_le (f := fun n => boxQuaternion he (Ψ n)) (p := p)
      (l := atTop) (C := K) (convex_ball (0 : ℂ × ℂ) 2) (isOpen_ball.mem_nhds hp) (by
        filter_upwards [h] with n hn q hq
        refine ⟨((hn.contDiffOn_boxQuaternion isOpen_ball).contDiffAt
          (isOpen_ball.mem_nhds hq)).differentiableAt (by simp), ?_⟩
        rw [← norm_iteratedFDeriv_one]
        exact hn.norm_iteratedFDeriv_le q hq 1 (by simp))
    have h3 := hA.comp (h0 hp)
    refine (tendsto_comp_sub_comp h3 (h3.comp hp') (K := K) ?_ h2).congr' ?_
    · filter_upwards [h.prod_mk (isOpen_ball.mem_nhds hp)] with x hx
      rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ)]
      exact hx.1.norm_iteratedFDeriv_le _ hx.2 0 (by simp)
    · filter_upwards [h1 hp, hp'.eventually (h1 hp)] with x hx hx'
      simp only [comp_apply, A]
      rw [hx.2.2.2, hx'.2.2.2, ← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc,
        (hi hx.2.1).inverse_comp_self, (hi hx'.2.1).inverse_comp_self, ContinuousLinearMap.id_comp,
        ContinuousLinearMap.id_comp]
  · filter_upwards [isOpen_ball.mem_nhds hp] with q hq
    exact (h0 hq).comp (tendsto_id.prodMk tendsto_const_nhds)

/-- **The almost complex structures** converge, with their first derivatives. -/
theorem tendsto_axisStructure (hv : ∀ p ∈ Ψ' '' ball 0 2,
      Tendsto (fun x : ℕ × (ℝ × Y) => v x.1 x.2.1 x.2.2) (atTop ×ˢ 𝓝 p) (𝓝 (v' p.1 p.2)))
    (hp : p ∈ ball (0 : ℂ × ℂ) 2) :
    Tendsto (fun x : ℕ × (ℂ × ℂ) => J x.1 x.2) (atTop ×ˢ 𝓝 p) (𝓝 (J' p)) ∧
      Tendsto (fun x : ℕ × (ℂ × ℂ) => fderiv ℝ (J x.1) x.2) (atTop ×ˢ 𝓝 p)
        (𝓝 (fderiv ℝ J' p)) := by
  obtain ⟨T, hT⟩ := exists_tendsto_change h' h hlim
  have hJ' {q : ℂ × ℂ} (hq : q ∈ ball (0 : ℂ × ℂ) 2) : ContDiffAt ℝ ∞ J' q :=
    h'.isAlongAxis.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hq)
  let B (q : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℍ[ℝ] := boxQuaternion he Ψ' q
  have hi {q : ℂ × ℂ} (hq : q ∈ ball (0 : ℂ × ℂ) 2) : (B q).IsInvertible :=
    isInvertible_boxQuaternion he (h'.isBox.injective_boxDeriv q hq)
  have hB {q : ℂ × ℂ} (hq : q ∈ ball (0 : ℂ × ℂ) 2) : ContinuousAt B q :=
    (h'.contDiffOn_boxQuaternion isOpen_ball).continuousOn.continuousAt (isOpen_ball.mem_nhds hq)
  -- the structure in terms of the field
  let L (ν : Fin 3 → ℝ) (q : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
    (B q).inverse ∘L ContinuousLinearMap.mul ℝ ℍ[ℝ] (imQ ν) ∘L B q
  have hL {q : ℂ × ℂ} (hq : q ∈ ball (0 : ℂ × ℂ) 2) : L (v' (Ψ' q).1 (Ψ' q).2) q = J' q := by
    refine ContinuousLinearMap.ext fun w => ?_
    have h1 := h'.boxQuaternion_apply q hq w
    simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', B, ← h1]
    exact (hi hq).inverse_apply_self _
  have h1 {q : ℂ × ℂ} (hq : q ∈ ball (0 : ℂ × ℂ) 2) :
      Tendsto (fun x : ℕ × (ℂ × ℂ) => J x.1 x.2) (atTop ×ˢ 𝓝 q) (𝓝 (J' q)) := by
    obtain ⟨h2, h3, h4⟩ := hT q hq
    have h5 : ∀ᶠ x : ℕ × (ℂ × ℂ) in atTop ×ˢ 𝓝 q, ‖J x.1 x.2‖ ≤ 2 := by
      filter_upwards [h.prod_mk (isOpen_ball.mem_nhds hq)] with x hx
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun w => ?_
      have h6 := hx.1.isAlongAxis.isNearlyStandard.norm_sub_smul_le _ hx.2 w
      have h7 := norm_sub_norm_le (J x.1 x.2 w) (I • w)
      rw [norm_smul, norm_I, one_mul] at h7
      linarith [norm_nonneg w]
    have h6 := tendsto_comp_sub_comp (b := fun x : ℕ × (ℂ × ℂ) => J x.1 x.2)
      (b' := fun x => J x.1 x.2) (tendsto_const_nhds (x := .id ℝ (ℂ × ℂ))) h4 h5 (by simp)
    have h7 : Tendsto (fun x : ℕ × (ℂ × ℂ) => v x.1 (Ψ x.1 x.2).1 (Ψ x.1 x.2).2) (atTop ×ˢ 𝓝 q)
        (𝓝 (v' (Ψ' q).1 (Ψ' q).2)) :=
      (hv (Ψ' q) (mem_image_of_mem _ hq)).comp (tendsto_fst.prodMk (tendsto_axisChart h hlim hq))
    have h8 : ContinuousAt (fun y : (Fin 3 → ℝ) × (ℂ × ℂ) × (ℂ × ℂ →L[ℝ] ℂ × ℂ) =>
        L y.1 y.2.1 ∘L y.2.2) (v' (Ψ' q).1 (Ψ' q).2, q, .id ℝ (ℂ × ℂ)) := by
      have h9 : ContinuousAt (fun q => (B q).inverse) q :=
        ((hi hq).contDiffAt_map_inverse (n := 0)).continuousAt.comp (hB hq)
      exact (ContinuousAt.clm_comp (h9.comp_of_eq continuousAt_snd.fst rfl) (.clm_comp
        ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).continuous.comp (continuous_imQ.comp
          continuous_fst)).continuousAt ((hB hq).comp_of_eq continuousAt_snd.fst rfl))).clm_comp
            continuousAt_snd.snd
    have h9 := h6.add (h8.tendsto.comp (h7.prodMk_nhds (h3.prodMk_nhds h4)))
    rw [ContinuousLinearMap.comp_id, hL hq] at h9
    rw [zero_add] at h9
    refine h9.congr' ?_
    filter_upwards [h2, eventually_prod_eventually_nhds h2, h.prod_mk (isOpen_ball.mem_nhds hq)]
      with x ⟨a1, a2, a3⟩ hx ⟨b1, b2⟩
    have h8 := boxQuaternion_eq_comp (he := he) (hx.mono fun y hy => hy.2.2.symm)
      (h'.isBox.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds a2)) (a1.differentiableAt (by simp))
    refine (congrArg _ (ContinuousLinearMap.ext fun w => ?_)).trans (sub_add_cancel _ _)
    have h10 := b1.boxQuaternion_apply _ b2 w
    rw [h8] at h10
    exact (congrArg (B (T x.1 x.2)).inverse h10.symm).trans ((hi a2).inverse_apply_self _)
  have h2 := tendsto_sub_of_norm_fderiv_le (f := fun n => fderiv ℝ (J n)) (p := p) (l := atTop)
    (C := K) (convex_ball (0 : ℂ × ℂ) 2) (isOpen_ball.mem_nhds hp) (by
      filter_upwards [h] with n hn q hq
      refine ⟨((hn.isAlongAxis.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hq)).fderiv_right
        (m := ∞) (by simp)).differentiableAt (by simp), ?_⟩
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      exact hn.isAlongAxis.norm_iteratedFDeriv_le q hq)
  refine ⟨h1 hp, tendsto_fderiv_of_tendsto_sub ?_ h2 ((hJ' hp).differentiableAt (by simp)) ?_⟩
  · filter_upwards [h.prod_mk (isOpen_ball.mem_nhds hp)] with x hx
    exact (hx.1.isAlongAxis.contDiffOn.contDiffAt
      (isOpen_ball.mem_nhds hx.2)).differentiableAt (by simp)
  · filter_upwards [isOpen_ball.mem_nhds hp] with q hq
    exact (h1 hq).comp (tendsto_id.prodMk tendsto_const_nhds)

/-- **The inverse coordinates** converge. -/
theorem tendsto_invFunOn_axisChart (hp : p ∈ ball (0 : ℂ × ℂ) 2) :
    (∀ᶠ y : ℕ × (ℝ × Y) in atTop ×ˢ 𝓝 (Ψ' p), y.2 ∈ Ψ y.1 '' ball 0 2) ∧
      Tendsto (fun y : ℕ × (ℝ × Y) => invFunOn (Ψ y.1) (ball 0 2) y.2) (atTop ×ˢ 𝓝 (Ψ' p))
        (𝓝 p) := by
  obtain ⟨T, hT⟩ := exists_tendsto_change h' h hlim
  obtain ⟨h1, h2, h3⟩ := hT p hp
  have h4 : ∀ U ∈ 𝓝 p, ∀ᶠ y : ℕ × (ℝ × Y) in atTop ×ˢ 𝓝 (Ψ' p),
      ∃ x ∈ U, x ∈ ball 0 2 ∧ Ψ y.1 x = y.2 := by
    intro U hU
    obtain ⟨P, hP, Q, hQ, h5⟩ := eventually_prod_iff.1 h1
    have h6 := eventually_exists_apply_eq (h1.mono fun x hx => hx.1.differentiableAt (by simp)) h3
      (h2.comp (tendsto_id.prodMk tendsto_const_nhds))
      (inter_mem hU (inter_mem hQ (isOpen_ball.mem_nhds hp)))
    have h7 : Tendsto (invFunOn Ψ' (ball 0 2)) (𝓝 (Ψ' p)) (𝓝 p) := by
      have h8 := (h'.isBox.contMDiffAt_invFunOn isOpen_ball
        (mem_image_of_mem Ψ' hp)).continuousAt.tendsto
      rwa [h'.isBox.injOn.leftInvOn_invFunOn hp] at h8
    filter_upwards [(tendsto_fst.prodMk (h7.comp tendsto_snd)).eventually h6, hP.prod_mk
      ((h'.isBox.isOpen_image isOpen_ball isOpen_ball subset_rfl).mem_nhds
        (mem_image_of_mem Ψ' hp))] with y ⟨x, ⟨a1, a2, a3⟩, a4⟩ ⟨b1, b2⟩
    refine ⟨x, a1, a3, (h5 b1 a2).2.2.symm.trans ?_⟩
    dsimp only at a4 ⊢
    rw [a4]
    exact invFunOn_eq b2
  refine ⟨(h4 univ univ_mem).mono fun y ⟨x, _, hx, hxy⟩ => ⟨x, hx, hxy⟩, fun U hU => ?_⟩
  rw [mem_map]
  filter_upwards [h4 U hU, tendsto_fst.eventually h] with y ⟨x, hxU, hx, hxy⟩ hy
  rw [mem_preimage, ← hxy, hy.isBox.injOn.leftInvOn_invFunOn hx]
  exact hxU

/-- **Functions in convergent coordinates** are nearly linear. -/
theorem eventually_norm_axisChart_sub_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ × Y → V} (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞ f)
    (hp : p ∈ ball (0 : ℂ × ℂ) 2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w : ℕ × (ℂ × ℂ) × ℂ × ℂ in atTop ×ˢ 𝓝 (p, p),
      ‖f (Ψ w.1 w.2.1) - f (Ψ w.1 w.2.2) - fderiv ℝ (fun q => f (Ψ' q)) p (w.2.1 - w.2.2)‖ ≤
        ε * ‖w.2.1 - w.2.2‖ := by
  obtain ⟨T, hT⟩ := exists_tendsto_change h' h hlim
  obtain ⟨h1, h2, h3⟩ := hT p hp
  have h4 {q : ℂ × ℂ} (hq : q ∈ ball (0 : ℂ × ℂ) 2) : ContDiffAt ℝ ∞ (fun q => f (Ψ' q)) q :=
    (hf.contMDiffAt.comp q (h'.isBox.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds hq))).contDiffAt
  have h5 := ((isBoundedBilinearMap_comp (𝕜 := ℝ)).continuous.tendsto
    (fderiv ℝ (fun q => f (Ψ' q)) p, .id ℝ (ℂ × ℂ))).comp (((((h4 hp).fderiv_right (m := ∞)
      (by simp)).continuousAt.tendsto.comp h2)).prodMk_nhds h3)
  rw [ContinuousLinearMap.comp_id] at h5
  have h6 : ∀ᶠ x : ℕ × (ℂ × ℂ) in atTop ×ˢ 𝓝 p, HasFDerivAt (fun q => f (Ψ x.1 q))
      (fderiv ℝ (fun q => f (Ψ' q)) (T x.1 x.2) ∘L fderiv ℝ (T x.1) x.2) x.2 := by
    filter_upwards [h1, eventually_prod_eventually_nhds h1] with x hx hx'
    refine (((h4 hx.2.1).differentiableAt (by simp)).hasFDerivAt.comp x.2
      (hx.1.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq ?_
    exact hx'.mono fun q hq => congrArg f hq.2.2.symm
  exact eventually_norm_sub_sub_le (f := fun n q => f (Ψ n q))
    (h6.mono fun x hx => hx.differentiableAt) (h5.congr' (h6.mono fun x hx => hx.fderiv.symm)) hε

end Change

end SeibergWitten.VortexPosition
