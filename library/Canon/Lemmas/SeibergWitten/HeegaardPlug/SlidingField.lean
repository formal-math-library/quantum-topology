/-
Exact fields for all speeds of a line that slides.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CarriedLine
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MovingForm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlidingSmooth
import Canon.Lemmas.SeibergWitten.VortexSurface.LineCorrection

/-!
# Exact fields for all speeds of a line that slides

An isotopy moves a line of an exact field. For each place on the way and each speed we change the
moved one-form near the line, so that the field of the new one has length one along the line, to
second order, and the surface of the line that moves with this speed is holomorphic.

## Main result

* `SeibergWitten.HeegaardPlug.IsSlidingLine.exists_isSpeedFamily`
-/

open Filter Manifold Matrix Metric Set Topology
open FurtherProofs.MonopoleKnot (IsSmoothFunctionFamily)
open SeibergWitten.VortexSurface (curlField_eq_of_extDeriv_apply exists_correction formField
  gradientIn isSmoothFunctionFamily_gradientIn)
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

section Coordinates

/-- Closed boxes about the part `a ≤ t ≤ b` of the line `z = 0`. -/
private def closedBox (a b r : ℝ) : Set (ℂ × ℝ) := closedBall 0 r ×ˢ Icc (a - r) (b + r)

private theorem isCompact_closedBox (a b r : ℝ) : IsCompact (closedBox a b r) :=
  (isCompact_closedBall 0 r).prod isCompact_Icc

private theorem closedBox_subset {a b r r' : ℝ} (h : r < r') : closedBox a b r ⊆ lineBox a b r' :=
  prod_mono (closedBall_subset_ball h) (Icc_subset_Ioo (by linarith) (by linarith))

private theorem isOpen_lineBox (a b r : ℝ) : IsOpen (lineBox a b r) := isOpen_ball.prod isOpen_Ioo

private theorem exists_cutoff {a b r r' : ℝ} (h : r < r') : ∃ κ : ℂ × ℝ → ℝ, ContDiff ℝ ∞ κ ∧
    (∀ᶠ p in 𝓝ˢ (closedBox a b r), κ p = 1) ∧ ∀ p ∉ closedBox a b r', κ p = 0 := by
  obtain ⟨κ, h1, h2, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤)
    𝓘(ℝ, ℂ × ℝ) (isCompact_closedBox a b r).isClosed (t := closedBox a b r')
    ((closedBox_subset h).trans (interior_maximal (prod_mono ball_subset_closedBall
      Ioo_subset_Icc_self) (isOpen_lineBox a b r')))
  exact ⟨κ, κ.contMDiff.contDiff, h1, h2⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- **Coordinates and cut-offs** near a line. -/
private theorem exists_coordinates [T2Space M] {n : ℂ × ℝ → M} {a b η : ℝ} (hη : 0 < η)
    (hn : ∀ p ∈ lineBox a b η, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ n p)
    (hn' : InjOn n (lineBox a b η)) : ∃ (x : Fin 3 → M → ℝ) (χ ψ : M → ℝ),
      (∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (x i)) ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ψ ∧
      (∀ t, ((0 : ℂ), t) ∈ lineBox a b η → x 0 (n (0, t)) = 0 ∧ x 1 (n (0, t)) = 0) ∧
      (∀ y, ψ y ≠ 0 → ∃ p ∈ lineBox a b η, n p = y ∧ ∀ᶠ q in 𝓝 p,
        x 0 (n q) = q.1.re ∧ x 1 (n q) = q.1.im ∧ x 2 (n q) = q.2) ∧
      (∀ y ∈ n '' closedBox a b (η / 2), ψ y = 1) ∧ (∀ y ∉ n '' closedBox a b (η / 2), χ y = 0) ∧
      ∀ t ∈ Icc a b, χ (n (0, t)) = 1 := by
  obtain ⟨κ₁, h1, h1', h1''⟩ := exists_cutoff (a := a) (b := b) (half_pos hη)
  obtain ⟨κ₂, h2, h2', h2''⟩ := exists_cutoff (a := a) (b := b) (r := η / 2) (r' := 3 * η / 4)
    (by linarith)
  obtain ⟨κ₃, h3, h3', h3''⟩ := exists_cutoff (a := a) (b := b) (r := 3 * η / 4) (r' := 7 * η / 8)
    (by linarith)
  have hC : closedBox a b (7 * η / 8) ⊆ lineBox a b η := closedBox_subset (by linarith)
  have hm {r r' : ℝ} (h : r ≤ r') : closedBox a b r ⊆ closedBox a b r' :=
    prod_mono (closedBall_subset_closedBall h) (Icc_subset_Icc (by linarith) (by linarith))
  have hnc : ContinuousOn n (closedBox a b (7 * η / 8)) := fun p hp =>
    (hn p (hC hp)).contMDiffAt.continuousAt.continuousWithinAt
  obtain ⟨G, hG, hGn, hG0⟩ := exists_contMDiff_comp_eq (J := Unit) (D := fun _ => lineBox a b η)
    (C := fun _ => closedBox a b (7 * η / 8)) (n := fun _ => n) (fun _ => hn)
    (fun _ => isOpen_lineBox a b η) (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun _ => hC) (fun _ => (isCompact_closedBox _ _ _).image_of_continuousOn hnc)
    (g := fun _ q => (κ₃ q.2 • q.2, κ₂ q.2, κ₁ q.2))
    (fun _ => (((h3.comp contDiff_snd).smul contDiff_snd).prodMk
      ((h2.comp contDiff_snd).prodMk (h1.comp contDiff_snd))).contDiffOn)
    (fun _ s p hp => by
      rw [h3'' p hp.2, h2'' p fun h => hp.2 (hm (by linarith) h),
        h1'' p fun h => hp.2 (hm (by linarith) h), zero_smul]
      rfl)
    (fun _ s p hp q hq h => by rw [hn' hp hq h])
  have hv (p : ℂ × ℝ) (hp : p ∈ lineBox a b η) : G 0 (n p) = (κ₃ p • p, κ₂ p, κ₁ p) := hGn () 0 p hp
  have h0 (y : M) (hy : y ∉ n '' closedBox a b (7 * η / 8)) : G 0 y = 0 :=
    hG0 0 y fun h => hy (mem_iUnion.1 h).choose_spec
  have hψ (p : ℂ × ℝ) (hp : p ∈ lineBox a b η) : (G 0 (n p)).2 = (κ₂ p, κ₁ p) := by rw [hv p hp]
  have hG' : ContMDiff (𝓡 3) 𝓘(ℝ, (ℂ × ℝ) × ℝ × ℝ) ∞ (G 0) :=
    hG.comp (contMDiff_const.prodMk contMDiff_id)
  have hL {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (L : (ℂ × ℝ) × ℝ × ℝ →L[ℝ] V) :
      ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ fun y => L (G 0 y) := L.contMDiff.comp hG'
  refine ⟨![fun y => (G 0 y).1.1.re, fun y => (G 0 y).1.1.im, fun y => (G 0 y).1.2],
    fun y => (G 0 y).2.2, fun y => (G 0 y).2.1, fun i => ?_, ?_, ?_, fun t ht => ?_, fun y hy => ?_,
    ?_, fun y hy => ?_, fun t ht => ?_⟩
  · fin_cases i
    · exact hL (Complex.reCLM.comp ((ContinuousLinearMap.fst ℝ ℂ ℝ).comp (.fst ℝ _ _)))
    · exact hL (Complex.imCLM.comp ((ContinuousLinearMap.fst ℝ ℂ ℝ).comp (.fst ℝ _ _)))
    · exact hL ((ContinuousLinearMap.snd ℝ ℂ ℝ).comp (.fst ℝ _ _))
  · exact hL ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (.snd ℝ _ _))
  · exact hL ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (.snd ℝ _ _))
  · simp [hv _ ht]
  · by_cases h : y ∈ n '' closedBox a b (7 * η / 8)
    · obtain ⟨p, hp, rfl⟩ := h
      have h4 : p ∈ closedBox a b (3 * η / 4) := by_contra fun h =>
        hy ((congrArg Prod.fst (hψ p (hC hp))).trans (h2'' p h))
      refine ⟨p, hC hp, rfl, ?_⟩
      filter_upwards [h3'.filter_mono (nhds_le_nhdsSet h4),
        (isOpen_lineBox a b η).eventually_mem (hC hp)] with q hq hq'
      simp [hv q hq', hq]
    · exact (hy (congrArg (fun v => v.2.1) (h0 y h))).elim
  · rintro y ⟨p, hp, rfl⟩
    exact (congrArg Prod.fst (hψ p (hC (hm (by linarith) hp)))).trans (h2'.self_of_nhdsSet p hp)
  · by_cases h : y ∈ n '' closedBox a b (7 * η / 8)
    · obtain ⟨p, hp, rfl⟩ := h
      exact (congrArg Prod.snd (hψ p (hC hp))).trans (h1'' p fun h => hy ⟨p, h, rfl⟩)
    · exact congrArg (fun v => v.2.2) (h0 y h)
  · have h4 : ((0 : ℂ), t) ∈ closedBox a b 0 := ⟨by simp, by simpa using ht⟩
    exact (congrArg Prod.snd (hψ _ (hC (hm (by linarith) h4)))).trans (h1'.self_of_nhdsSet _ h4)

/-- The gradients of coordinates are independent. -/
private theorem dotProduct_cross_ne_zero {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {m : ℂ × ℝ → M} {p : ℂ × ℝ}
    (hm : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ m p) {x : Fin 3 → M → ℝ}
    (hx : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (x i))
    (h : ∀ᶠ q in 𝓝 p, x 0 (m q) = q.1.re ∧ x 1 (m q) = q.1.im ∧ x 2 (m q) = q.2) :
    gradientIn e (x 0) (m p) ⬝ᵥ (gradientIn e (x 1) (m p) ⨯₃ gradientIn e (x 2) (m p)) ≠ 0 := by
  intro h0
  rw [triple_product_eq_det] at h0
  obtain ⟨w, hw, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  let T : TangentSpace (𝓡 3) (m p) := ∑ k, w k • e k (m p)
  obtain ⟨v, hv⟩ := (hm.mfderivToContinuousLinearEquiv (by simp)).surjective T
  have h1 (i : Fin 3) : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (x i) (m p) T = 0 := by
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (x i) (m p)
    have h2 : ∑ k, w k * L (e k (m p)) = 0 := by
      have h3 (j : Fin 3) : w ⬝ᵥ gradientIn e (x j) (m p) = 0 := by
        have h4 := congrFun hw0 j
        rw [dotProduct_comm]
        fin_cases j <;> exact h4
      exact h3 i
    exact ((map_sum L _ _).trans (Finset.sum_congr rfl fun k _ => map_smul L _ _)).trans h2
  have h2 (i : Fin 3) : mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℝ) (x i ∘ m) p v = 0 := by
    rw [mfderiv_comp p ((hx i).mdifferentiableAt (by simp)) (hm.mdifferentiableAt (by simp))]
    exact (congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (x i) (m p)) hv).trans (h1 i)
  have h3 (i : Fin 3) (L : ℂ × ℝ →L[ℝ] ℝ) (hL : ∀ᶠ q in 𝓝 p, x i (m q) = L q) : L v = 0 := by
    have h4 : x i ∘ m =ᶠ[𝓝 p] L := hL
    have h5 := h2 i
    rw [h4.mfderiv_eq, mfderiv_eq_fderiv, L.fderiv] at h5
    exact h5
  have h4 : v = (0 : ℂ × ℝ) := by
    have e0 := h3 0 (Complex.reCLM.comp (.fst ℝ ℂ ℝ)) (h.mono fun q hq => hq.1)
    have e1 := h3 1 (Complex.imCLM.comp (.fst ℝ ℂ ℝ)) (h.mono fun q hq => hq.2.1)
    have e2 := h3 2 (.snd ℝ ℂ ℝ) (h.mono fun q hq => hq.2.2)
    exact Prod.ext (Complex.ext e0 e1) e2
  have h5 : ∑ k, w k • e k (m p) = 0 := by
    refine hv.symm.trans ?_
    rw [h4]
    exact map_zero (hm.mfderivToContinuousLinearEquiv (by simp))
  exact hw (funext (Fintype.linearIndependent_iff.1 (he.linearIndependent (mem_univ (m p))) w h5))

end Coordinates

omit [IsManifold (𝓡 3) ∞ M] in
/-- Numbers that are inverse to `Δ` where `ψ` is one. -/
private theorem exists_inverse {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {Δ ψ : W → M → ℝ} (hΔ : IsSmoothFunctionFamily Δ) (hψ : IsSmoothFunctionFamily ψ)
    (h : ∀ p y, ψ p y ≠ 0 → Δ p y ≠ 0) :
    ∃ R : W → M → ℝ, IsSmoothFunctionFamily R ∧ ∀ p y, ψ p y = 1 → R p y * Δ p y = 1 := by
  have h1 (p : W) (y : M) : Δ p y * Δ p y + (1 - ψ p y) * (1 - ψ p y) ≠ 0 := fun h0 => by
    obtain ⟨h2, h3⟩ := (add_eq_zero_iff_of_nonneg (mul_self_nonneg _) (mul_self_nonneg _)).1 h0
    refine h p y (fun h4 => ?_) (mul_self_eq_zero.1 h2)
    rw [h4, sub_zero, mul_one] at h3
    exact one_ne_zero h3
  refine ⟨fun p y => Δ p y / (Δ p y * Δ p y + (1 - ψ p y) * (1 - ψ p y)), ?_, fun p y hp => ?_⟩
  · exact ContMDiff.div₀ hΔ ((ContMDiff.mul hΔ hΔ).add (ContMDiff.mul (contMDiff_const.sub hψ)
      (contMDiff_const.sub hψ))) fun q => h1 q.1 q.2
  · have h2 : Δ p y ≠ 0 := h p y (by rw [hp]; exact one_ne_zero)
    change Δ p y / (Δ p y * Δ p y + (1 - ψ p y) * (1 - ψ p y)) * Δ p y = 1
    rw [hp, sub_self, mul_zero, add_zero]
    field_simp

/-- The field for the speed `r`, as it is along the line. -/
private def speedField (K : ℝ → ExactField o) (Z : ℝ → M → Fin 3 → ℝ) (p : ℝ × ℝ) (y : M) :
    Fin 3 → ℝ :=
  let x := p.2 • (Z p.1 y ⨯₃ (K p.1).field y)
  (√(1 + x ⬝ᵥ x))⁻¹ • ((K p.1).field y + x)

section SpeedField

variable {K : ℝ → ExactField o} {Z : ℝ → M → Fin 3 → ℝ}

private theorem contMDiff_speedField (hK : IsSmoothFunctionFamily fun s => (K s).field)
    (hZ : IsSmoothFunctionFamily Z) : IsSmoothFunctionFamily (speedField K Z) ∧
      IsSmoothFunctionFamily fun (p : ℝ × ℝ) y =>
        √(1 + (p.2 • (Z p.1 y ⨯₃ (K p.1).field y)) ⬝ᵥ (p.2 • (Z p.1 y ⨯₃ (K p.1).field y))) := by
  have hv : IsSmoothFunctionFamily fun (p : ℝ × ℝ) => (K p.1).field := hK.comp_left contDiff_fst
  have hx : IsSmoothFunctionFamily fun (p : ℝ × ℝ) y => p.2 • (Z p.1 y ⨯₃ (K p.1).field y) :=
    ContMDiff.smul (contDiff_snd.contMDiff.comp contMDiff_fst)
      (contMDiff_cross (hZ.comp_left contDiff_fst) hv)
  have h1 (x : Fin 3 → ℝ) : 0 < 1 + x ⬝ᵥ x := add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  have h2 : IsSmoothFunctionFamily fun (p : ℝ × ℝ) y =>
      √(1 + (p.2 • (Z p.1 y ⨯₃ (K p.1).field y)) ⬝ᵥ (p.2 • (Z p.1 y ⨯₃ (K p.1).field y))) :=
    fun q => ContMDiffAt.comp q (Real.contDiffAt_sqrt (h1 _).ne').contMDiffAt
      ((contMDiff_const.add (contMDiff_dotProduct hx hx)) q)
  exact ⟨ContMDiff.smul (ContMDiff.inv₀ h2 fun q => (Real.sqrt_pos.2 (h1 _)).ne')
    (ContMDiff.add hv hx), h2⟩

/-- The field for the speed `r` where the field has length one. -/
private theorem speedField_eq {s r : ℝ} {y : M} (h : (K s).field y ⬝ᵥ (K s).field y = 1) :
    let x := r • (Z s y ⨯₃ (K s).field y)
    √(1 + x ⬝ᵥ x) • speedField K Z (s, r) y = (K s).field y + x ∧
      √(1 + x ⬝ᵥ x) * (speedField K Z (s, r) y ⬝ᵥ (K s).field y) = 1 ∧
      speedField K Z (s, r) y ⬝ᵥ speedField K Z (s, r) y = 1 := by
  intro x
  have h1 : 0 < 1 + x ⬝ᵥ x := add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  have h2 := Real.sqrt_pos.2 h1
  have h3 : x ⬝ᵥ (K s).field y = 0 := by
    rw [smul_dotProduct, dotProduct_comm, dot_cross_self, smul_zero]
  have h4 : √(1 + x ⬝ᵥ x) • speedField K Z (s, r) y = (K s).field y + x := by
    refine (smul_smul _ _ _).trans ?_
    rw [mul_inv_cancel₀ h2.ne', one_smul]
  refine ⟨h4, ?_, ?_⟩
  · rw [← smul_eq_mul, ← smul_dotProduct, h4, add_dotProduct, h, h3, add_zero]
  · have h5 : (√(1 + x ⬝ᵥ x) * √(1 + x ⬝ᵥ x)) *
        (speedField K Z (s, r) y ⬝ᵥ speedField K Z (s, r) y) = 1 + x ⬝ᵥ x := by
      rw [mul_assoc, ← smul_eq_mul (b := _ ⬝ᵥ _), ← dotProduct_smul, ← smul_eq_mul,
        ← smul_dotProduct, h4, add_dotProduct, dotProduct_add, dotProduct_add, h, h3,
        dotProduct_comm, h3]
      ring
    rw [Real.mul_self_sqrt h1.le] at h5
    exact mul_left_cancel₀ h1.ne' (h5.trans (mul_one _).symm)

private theorem speedField_eq_self {s r : ℝ} {y : M} (h : r • (Z s y ⨯₃ (K s).field y) = 0) :
    speedField K Z (s, r) y = (K s).field y := by
  change (√(1 + (r • (Z s y ⨯₃ (K s).field y)) ⬝ᵥ (r • (Z s y ⨯₃ (K s).field y))))⁻¹ •
    ((K s).field y + r • (Z s y ⨯₃ (K s).field y)) = _
  rw [h]
  simp

end SpeedField

section Existence

variable [T2Space M] {K : ℝ → ExactField o} {Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
  {Z : ℝ → M → Fin 3 → ℝ} {n : ℂ × ℝ → M} {a b η : ℝ} (h : IsSlidingLine K Θ Z n a b η)
include h

/-- The moved line belongs to the moved field. -/
private theorem IsSlidingLine.exists_smul_mfderiv_eq {s t : ℝ} (ht : t ∈ Ioo (a - η) (b + η))
    (hη : 0 < η) : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t => Θ s (n (0, t))) t ∧
      ∃ k : ℝ, (K s).vector ((K s).field (Θ s (n (0, t)))) (Θ s (n (0, t))) =
        k • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => Θ s (n (0, t))) t (1 : ℝ) := by
  have hp : ((0 : ℂ), t) ∈ lineBox a b η := ⟨mem_ball_self hη, ht⟩
  have hn := (h.isLocalDiffeomorphAt _ hp).mdifferentiableAt (by simp)
  have hl : HasFDerivAt (fun t : ℝ => ((0 : ℂ), t)) (ContinuousLinearMap.inr ℝ ℂ ℝ) t :=
    (ContinuousLinearMap.inr ℝ ℂ ℝ).hasFDerivAt
  have hc := (((Θ s).contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.comp t
    (hn.hasMFDerivAt.comp t hl.hasMFDerivAt))
  refine ⟨hc.mdifferentiableAt, ?_⟩
  obtain ⟨k, hk⟩ := h.exists_smul_eq t ht
  obtain ⟨c, hc0, hc'⟩ := ExactField.exists_mfderiv_vector_eq (E := K 0) (G := K s) (Φ := Θ s)
    (Orientation.preserves_of_diffeomorph_family o Θ h.isIsotopy.1 h.isIsotopy.2.1 s)
    (h.pullback_form s) (n (0, t))
  refine ⟨c⁻¹ * k, ?_⟩
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡 3) (𝓡 3) (Θ s) (n (0, t))
  let w : EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n (0, t) ((0 : ℂ), (1 : ℝ))
  have h1 : (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => Θ s (n (0, t))) t (1 : ℝ)) = L w :=
    congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => A 1) hc.mfderiv
  let V : EuclideanSpace ℝ (Fin 3) := (K s).vector ((K s).field (Θ s (n (0, t)))) (Θ s (n (0, t)))
  have h2 : k • L w = c • V := ((map_smul L k w).symm.trans (congrArg L hk.symm)).trans hc'
  have h3 : V = (c⁻¹ * k) • L w := by rw [mul_smul, h2, inv_smul_smul₀ hc0.ne']
  exact h3.trans (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => (c⁻¹ * k) • v) h1.symm)

/-- The fields without the bounds. -/
private theorem IsSlidingLine.exists_fields (hη : 0 < η) : ∃ G : ℝ → ℝ → ExactField o,
    (∀ s r, (G s r).frame = (K 0).frame) ∧ (∀ s, G s 0 = K s) ∧
    (IsSmoothFunctionFamily fun p : ℝ × ℝ => formField (K 0).frame (G p.1 p.2).form) ∧
    (∀ s r, ∀ y ∉ n '' (closedBall 0 (η / 2) ×ˢ Icc (a - η / 2) (b + η / 2)),
      (G s r).form (Θ s y) = (K s).form (Θ s y)) ∧
    ∀ s r, ∀ t ∈ Ioo (a - η) (b + η), let y := Θ s (n (0, t))
      let x := r • (Z s y ⨯₃ (K s).field y)
      √(1 + x ⬝ᵥ x) • (G s r).field y = (K s).field y + x ∧
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (G s r).field y ⬝ᵥ (G s r).field y) y = 0 := by
  obtain ⟨X, χ, ψ, hX, hχ, hψ, h0, hψ0, hψ1, hχ0, hχ1⟩ :=
    exists_coordinates hη h.isLocalDiffeomorphAt h.injOn
  have he := (K 0).isFrame
  have hK := h.isSmoothFamily_field
  obtain ⟨hw, hσ⟩ := contMDiff_speedField hK h.isSmoothFamily_velocity
  have hY {f : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
      IsSmoothFunctionFamily fun (p : ℝ × ℝ) y => f ((Θ p.1).symm y) :=
    hf.comp (h.contMDiff_symm.comp
      ((contDiff_fst.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
  let x (p : ℝ × ℝ) (i : Fin 3) (y : M) : ℝ := X i ((Θ p.1).symm y)
  have hx (i : Fin 3) : IsSmoothFunctionFamily fun p => x p i := hY (hX i)
  let A (i : Fin 3) (p : ℝ × ℝ) : M → Fin 3 → ℝ := gradientIn (K 0).frame (x p i)
  have hA (i : Fin 3) : IsSmoothFunctionFamily (A i) := isSmoothFunctionFamily_gradientIn he (hx i)
  obtain ⟨R, hR, hR1⟩ := exists_inverse (Δ := fun p y => A 0 p y ⬝ᵥ (A 1 p y ⨯₃ A 2 p y))
    (contMDiff_dotProduct (hA 0) (contMDiff_cross (hA 1) (hA 2))) (hY hψ) fun p y hy => by
      obtain ⟨q, hq, hqy, hqx⟩ := hψ0 _ hy
      have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (Θ p.1 ∘ n) q :=
        IsLocalDiffeomorphAt.comp _ _ (h.isLocalDiffeomorphAt q hq) ((Θ p.1).isLocalDiffeomorph _)
      have h2 := dotProduct_cross_ne_zero he h1 (x := x p) (fun i => (hx i).contMDiff p)
        (hqx.mono fun q' hq' => by simpa [x] using hq')
      have h3 : (Θ p.1 ∘ n) q = y := (congrArg (Θ p.1) hqy).trans ((Θ p.1).apply_symm_apply y)
      rwa [h3] at h2
  have hB : IsClosed (n '' closedBox a b (η / 2)) :=
    ((isCompact_closedBox a b _).image_of_continuousOn fun p hp => (h.isLocalDiffeomorphAt p
      (closedBox_subset (by linarith) hp)).contMDiffAt.continuousAt.continuousWithinAt).isClosed
  let u (p : ℝ × ℝ) (y : M) : Fin 3 → ℝ :=
    χ ((Θ p.1).symm y) • (speedField K Z p y - (K p.1).field y)
  have hu : IsSmoothFunctionFamily u := (hY hχ).smul (hw.sub (hK.comp_left contDiff_fst))
  have hu0 (p : ℝ × ℝ) (y : M) (hy : (Θ p.1).symm y ∉ n '' closedBox a b (η / 2)) :
      ∀ᶠ z in 𝓝 y, u p z = 0 := by
    filter_upwards [(Θ p.1).symm.continuous.continuousAt.eventually
      (hB.isOpen_compl.eventually_mem hy)] with z hz
    change χ _ • _ = 0
    rw [hχ0 _ hz, zero_smul]
  obtain ⟨β, hβ, hβs, hβ0, hβu, hβ2⟩ := exists_correction he hx hR hσ (hK.comp_left contDiff_fst) hu
    fun p y => (em ((Θ p.1).symm y ∈ n '' closedBox a b (η / 2))).imp
      (fun hy => hR1 p y (hψ1 _ hy)) (hu0 p y)
  choose G hGe hGf using fun p : ℝ × ℝ =>
    exists_exactField (K 0).isPositiveFrame ((K p.1).isSmoothForm.add (hβ p))
  refine ⟨fun s r => G (s, r), fun s r => hGe _, fun s => ?_, ?_, fun s r y hy => ?_,
    fun s r t ht => ?_⟩
  · refine ExactField.eq_of_form_eq ((hGe _).trans (h.frame_eq s).symm) ((hGf _).trans ?_)
    have h1 : β (s, 0) = 0 := funext fun y => hβ0 (s, 0) y (.of_forall fun z => by
      change χ _ • (speedField K Z (s, 0) z - (K s).field z) = 0
      rw [speedField_eq_self (zero_smul ℝ _), sub_self, smul_zero])
    rw [h1, add_zero]
  · refine (ContMDiff.add (h.isSmoothFamily_form.comp_left contDiff_fst) hβs).congr fun q => ?_
    change formField _ (G q.1).form q.2 = _
    rw [hGf]
    rfl
  · rw [hGf]
    refine (congrArg ((K s).form (Θ s y) + ·) (hβ0 (s, r) (Θ s y) (hu0 _ _ ?_))).trans (add_zero _)
    rwa [(Θ s).symm_apply_apply]
  · intro y x'
    have hfield : (G (s, r)).field = fun y => (K s).field y +
        VortexSurface.curlField (K 0).frame (β (s, r)) y := by
      have e1 := curlField_eq_of_extDeriv_apply (hGe (s, r) ▸ (G (s, r)).extDeriv_apply)
      have e2 := curlField_eq_of_extDeriv_apply (h.frame_eq s ▸ (K s).extDeriv_apply)
      rw [← e1, ← e2, hGf]
      funext z k
      exact congrArg (fun η => η z ![(K 0).frame (k + 1) z, (K 0).frame (k + 2) z])
        (extDeriv_add (K s).isSmoothForm (hβ (s, r)))
    have hline (τ : ℝ) (hτ : τ ∈ Ioo (a - η) (b + η)) : x (s, r) 0 (Θ s (n (0, τ))) = 0 ∧
        x (s, r) 1 (Θ s (n (0, τ))) = 0 ∧ (K s).field (Θ s (n (0, τ))) + u (s, r) (Θ s (n (0, τ))) =
          speedField K Z (s, r) (Θ s (n (0, τ))) := by
      have h1 (f : M → ℝ) : f ((Θ s).symm (Θ s (n (0, τ)))) = f (n (0, τ)) :=
        congrArg f ((Θ s).symm_apply_apply _)
      have h2 := h0 τ ⟨mem_ball_self hη, hτ⟩
      refine ⟨(h1 (X 0)).trans h2.1, (h1 (X 1)).trans h2.2, ?_⟩
      change _ + χ ((Θ s).symm _) • (speedField K Z (s, r) _ - (K s).field _) = _
      rw [h1 χ]
      by_cases hab : τ ∈ Icc a b
      · rw [hχ1 τ hab, one_smul, add_sub_cancel]
      · rw [speedField_eq_self
          ((congrArg (r • ·) (h.cross_eq_zero s τ hτ hab)).trans (smul_zero r)), sub_self,
          smul_zero, add_zero]
    obtain ⟨hx0, hx1, hvu⟩ := hline t ht
    obtain ⟨hw1, hw2, hw3⟩ := speedField_eq (Z := Z) (r := r) (h.dotProduct_self s t ht).1
    refine ⟨?_, ?_⟩
    · rw [hfield]
      exact (congrArg _ ((congrArg ((K s).field y + ·) (hβu (s, r) y hx0 hx1)).trans hvu)).trans hw1
    · obtain ⟨hc, k, hk⟩ := h.exists_smul_mfderiv_eq (s := s) ht hη
      have hk' : ∑ i, (K s).field y i • (K 0).frame i y =
          k • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => Θ s (n (0, t))) t (1 : ℝ) := by
        rw [← h.frame_eq s]
        exact hk
      have h1 := hβ2 (s, r) (fun t => Θ s (n (0, t))) t k hc (by
        filter_upwards [isOpen_Ioo.eventually_mem ht] with τ hτ
        obtain ⟨h1, h2, h3⟩ := hline τ hτ
        refine ⟨h1, h2, ?_⟩
        rw [h3, (speedField_eq (Z := Z) (r := r) (h.dotProduct_self s τ hτ).1).2.2]
        exact (h.dotProduct_self s τ hτ).1.symm) hk' (by
          rw [hvu]
          exact hw2)
      rw [hfield]
      have h2 (i : Fin 3) :
          frameDeriv (K 0).frame i (fun y => (K s).field y ⬝ᵥ (K s).field y) y = 0 :=
        congrArg (fun L : TangentSpace (𝓡 3) y →L[ℝ] ℝ => L ((K 0).frame i y))
          (h.dotProduct_self s t ht).2
      exact ContinuousLinearMap.coe_injective (LinearMap.ext_on_range
        (top_le_iff.1 (he.generating (mem_univ y))) fun i => (h1 i).trans (h2 i))

/-- **Fields for all speeds** of a line that slides. -/
theorem IsSlidingLine.exists_isSpeedFamily [CompactSpace M] (hη : 0 < η) :
    ∃ G, IsSpeedFamily K Θ Z n a b η G := by
  obtain ⟨G, h1, h2, h3, h4, h5⟩ := h.exists_fields hη
  exact ⟨G, h1, h2, h3, h4, h5, h.exists_norm_le hη h1 h2 h3 fun s r t ht => (h5 s r t ht).1⟩

end Existence

end SeibergWitten.HeegaardPlug
