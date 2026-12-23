/-
Approximate solutions of the linearised Seiberg-Witten equations on the product.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Coulomb
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.CylinderNorm
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.ApproximateSolution
import Canon.Lemmas.SeibergWitten.VortexSurface.HessianSquare
import Canon.Lemmas.SeibergWitten.VortexSurface.MassiveEstimate
import Canon.Lemmas.SeibergWitten.VortexSurface.Norms

/-!
# Approximate solutions of the linearised equations

If the formal adjoint of the linearised Seiberg-Witten equations on the product bounds the pairing
with a test field `F`, then there are test fields that satisfy the equations with the right side `F`
up to a small error, and they have the same bound. The same is true for the equations with a further
term of order zero and with further unknowns and equations. If a multiple of the norm is added to
the bound, this multiple is the size of the error.

## Main results

* `SeibergWitten.VortexSurface.exists_isTestField_of_forall_le`: approximate solutions with bounds.
* `SeibergWitten.VortexSurface.exists_isTestField_of_forall_le_max`: approximate solutions of the
  equations with further terms, unknowns and equations.
* `SeibergWitten.VortexSurface.exists_isTestField_of_forall_le_add`: solutions up to a larger error.
-/

open Manifold MeasureTheory FurtherProofs FurtherProofs.PropertyP SeibergWitten.LargeField
open FarTopology.InstantonClosed (systemApply)
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)
open FurtherProofs.MonopoleKnot (SpinorPair sliceSymbol isCliffordSystem_sliceSymbol)
open scoped ContDiff Manifold Matrix ENNReal Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The symbol of the linearised equations. -/
private def productSymbol (s : ℝ) : Fin 4 → SpinorPair →L[ℝ] SpinorPair :=
  Fin.cons (s • .id ℝ SpinorPair) sliceSymbol

/-- It is of Dirac type. -/
private theorem isDiracSymbol_productSymbol {s : ℝ} (hs : s * s = 1) :
    IsDiracSymbol (productSymbol s) := by
  have h := isCliffordSystem_sliceSymbol
  have h1 (i j : Fin 4) (p q : SpinorPair) :
      ⟪productSymbol s i p, productSymbol s j q⟫ + ⟪productSymbol s j p, productSymbol s i q⟫ =
        if i = j then 2 * ⟪p, q⟫ else 0 := by
    refine Fin.cases (Fin.cases ?_ (fun j => ?_) j) (fun i => Fin.cases ?_ (fun j => ?_) j) i
    · simp [productSymbol, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, hs, two_mul]
    · simp [productSymbol, real_inner_smul_left, real_inner_smul_right, h.skew j p q,
        (Fin.succ_ne_zero j).symm, -WithLp.prod_inner_apply]
    · simp [productSymbol, real_inner_smul_left, real_inner_smul_right, h.skew i p q,
        -WithLp.prod_inner_apply]
    · simp only [productSymbol, Fin.cons_succ, Fin.succ_inj]
      rw [h.skew, h.skew j, ← neg_add, ← inner_add_right, h.clifford, real_inner_smul_right]
      split_ifs <;> simp
  refine ⟨h1, fun i => LinearMap.surjective_of_injective (f := (productSymbol s i).toLinearMap)
    ((injective_iff_map_eq_zero _).2 fun v hv => ?_)⟩
  have h2 := h1 i i v v
  rw [show productSymbol s i v = 0 from hv] at h2
  simpa using h2

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
  (u : (y : Y) → TangentSpace (𝓡 3) y) (s : ℝ) (A φ : ℝ → Y → ℍ[ℝ])

/-- The part of order zero of the linearised equations. -/
private def orderZero (p : ℝ × Y) : SpinorPair →L[ℝ] SpinorPair :=
  MonopoleKnot.sliceTerm u 0 he p.2 + LinearMap.toContinuousLinearMap
    (fieldMap s (direction he u p.2) (A p.1 p.2) (φ p.1 p.2))

variable {he u s A φ}

/-- The linearised equations as an operator of Dirac type. -/
private theorem pathHessian_eq_sum {V : ℝ → Y → SpinorPair} {p : ℝ × Y}
    (hV : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) (fun p : ℝ × Y => V p.1 p.2) p) :
    pathHessian he u s A φ V p.1 p.2 =
      ∑ k, productSymbol s k (frameDeriv (cylinderFrame e) k (fun p => V p.1 p.2) p) +
        orderZero he u s A φ p (V p.1 p.2) := by
  have h1 (k : Fin 3) : frameDeriv (cylinderFrame e) k.succ (fun p : ℝ × Y => V p.1 p.2) p =
      frameDeriv e k (V p.1) p.2 := frameDeriv_cylinderFrame_succ hV k
  rw [pathHessian_eq, Fin.sum_univ_succ, frameDeriv_cylinderFrame_zero hV]
  simp only [h1, productSymbol, Fin.cons_zero, Fin.cons_succ, systemApply, orderZero]
  simp [fieldMap_apply]
  abel

/-- The product has an exhaustion with bounded derivatives. -/
private theorem exists_isExhaustion {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) :
    ∃ τ : ℝ × Y → ℝ, IsExhaustion (I := 𝓘(ℝ, ℝ).prod (𝓡 3)) (cylinderFrame e) τ := by
  have h1 : ContDiff ℝ ∞ fun t : ℝ => √(1 + t ^ 2) :=
    (contDiff_const.add (contDiff_id.pow 2)).sqrt fun t => by positivity
  have h2 := MonopoleKnot.contMDiff_comp_time (I := 𝓡 3) (Y := Y) h1
  refine ⟨fun p => √(1 + p.1 ^ 2), h2, fun R => ?_, 1, fun p i => ?_⟩
  · refine ((isCompact_Icc (a := -R) (b := R)).prod isCompact_univ).of_isClosed_subset
      (isClosed_le h2.continuous continuous_const) fun p hp => ⟨abs_le.1 ?_, trivial⟩
    exact (Real.abs_le_sqrt (by linarith)).trans hp
  · have h3 : HasDerivAt (fun t : ℝ => √(1 + t ^ 2)) (2 * p.1 / (2 * √(1 + p.1 ^ 2))) p.1 :=
      HasDerivAt.sqrt (by simpa using ((hasDerivAt_id p.1).pow 2).const_add 1) (by positivity)
    rw [MonopoleKnot.frameDeriv_comp_time h1, h3.deriv]
    split_ifs
    · rw [mul_div_mul_left _ _ two_ne_zero, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact div_le_one_of_le₀ (Real.abs_le_sqrt (by linarith)) (Real.sqrt_nonneg _)
    · simp

omit [IsManifold (𝓡 3) ∞ Y] in
/-- A term of order zero. -/
theorem IsTestField.clm_apply {R : ℝ → Y → SpinorPair →L[ℝ] SpinorPair}
    (hR : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞
      fun p : ℝ × Y => R p.1 p.2) {V : ℝ → Y → SpinorPair} (hV : IsTestField Set.univ V) :
    IsTestField Set.univ fun t y => R t y (V t y) :=
  ⟨hR.clm_apply hV.1, hV.2.1.mono fun p hp h0 => hp (by simp [h0]), Set.subset_univ _⟩

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
  (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
  [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] {C : ℝ}
  (hC : ∀ t y, ‖A t y‖ ≤ C ∧ ‖φ t y‖ ≤ C)

include hu hu0 hA hφ hC

set_option maxSynthPendingDepth 3 in
/-- The part of order zero is bounded. -/
private theorem memLp_orderZero (s : ℝ) (μ : Measure (ℝ × Y)) :
    MemLp (orderZero he u s A φ) ∞ μ := by
  have h1 : Continuous fun q : (Fin 3 → ℝ) × ℍ[ℝ] × ℍ[ℝ] =>
      LinearMap.toContinuousLinearMap (fieldMap s q.1 q.2.1 q.2.2) :=
    continuous_clm_apply.2 fun V => (contDiff_fieldTerm s).continuous.comp
      (f := fun q : (Fin 3 → ℝ) × ℍ[ℝ] × ℍ[ℝ] => (q.1, q.2.1, q.2.2, V)) (by fun_prop)
  have h2 := (MonopoleKnot.contMDiff_sliceTerm (he := he) hu hu0
    (x := 0) ⟨contMDiff_const, contMDiff_const⟩).continuous
  have h3 := (contMDiff_direction he u hu hu0).continuous
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn
    (f := MonopoleKnot.sliceTerm u 0 he) h2.continuousOn
  obtain ⟨L, hL⟩ := ((isCompact_range h3).prod ((ProperSpace.isCompact_closedBall (0 : ℍ[ℝ]) C).prod
    (ProperSpace.isCompact_closedBall (0 : ℍ[ℝ]) C))).exists_bound_of_continuousOn
      h1.continuousOn
  have h4 : Continuous fun p : ℝ × Y => (direction he u p.2, A p.1 p.2, φ p.1 p.2) :=
    (h3.comp continuous_snd).prodMk (hA.continuous.prodMk hφ.continuous)
  have h5 := memLp_top_of_bound (μ := μ) (h2.comp continuous_snd).aestronglyMeasurable K
    (ae_of_all _ fun p => hK _ trivial)
  have h6 := memLp_top_of_bound (μ := μ) (h1.comp h4).aestronglyMeasurable L
    (ae_of_all _ fun p => hL _ ⟨⟨p.2, rfl⟩, mem_closedBall_zero_iff.2 (hC _ _).1,
      mem_closedBall_zero_iff.2 (hC _ _).2⟩)
  exact (h5.add h6).ae_eq (ae_of_all _ fun p => rfl)

section

variable {R : ℝ → Y → SpinorPair →L[ℝ] SpinorPair}
  (hR : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞
    fun p : ℝ × Y => R p.1 p.2) {C' : ℝ}

include hR

set_option maxSynthPendingDepth 3 in
/-- The part of order zero with a further term is bounded. -/
private theorem memLp_orderZero_add (hRC : ∀ t y V, ‖R t y V‖ ≤ C' * ‖V‖) (s : ℝ)
    (μ : Measure (ℝ × Y)) : MemLp (fun p => orderZero he u s A φ p + R p.1 p.2) ∞ μ :=
  (memLp_orderZero hu hu0 hA hφ hC s μ).add (memLp_top_of_bound hR.continuous.aestronglyMeasurable
    |C'| (ae_of_all _ fun p => ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun V =>
      (hRC p.1 p.2 V).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))))

omit hC in
/-- The formal adjoint with a further term. -/
private theorem integral_inner_add [T2Space Y] (hRs : ∀ t y V W, ⟪R t y V, W⟫ = ⟪V, R t y W⟫)
    {V W : ℝ → Y → SpinorPair} (hV : IsTestField Set.univ V) (hW : IsTestField Set.univ W) (s : ℝ) :
    ∫ p : ℝ × Y, ⟪pathHessian he u s A φ V p.1 p.2 + R p.1 p.2 (V p.1 p.2), W p.1 p.2⟫
        ∂(volume.prod (frameVolume e)) =
      ∫ p : ℝ × Y, ⟪V p.1 p.2, pathHessian he u (-s) A φ W p.1 p.2 + R p.1 p.2 (W p.1 p.2)⟫
        ∂(volume.prod (frameVolume e)) := by
  have hI {V W : ℝ → Y → SpinorPair} (hV : IsTestField Set.univ V) (hW : IsTestField Set.univ W) :=
    hV.isCompactPath.integrable_inner he hW.isCompactPath
  simp only [inner_add_left, inner_add_right, hRs]
  refine (integral_add (hI (hV.pathHessian hu hu0 hA hφ s) hW) (hI hV (hW.clm_apply hR))).trans
    ((congrArg (· + _) (integral_inner_pathHessian hu hu0 hA hφ hV hW s)).trans ?_)
  exact (integral_add (hI hV (hW.pathHessian hu hu0 hA hφ (-s))) (hI hV (hW.clm_apply hR))).symm

variable [T2Space Y] (hRC : ∀ t y V, ‖R t y V‖ ≤ C' * ‖V‖)
  (hRs : ∀ t y V W, ⟪R t y V, W⟫ = ⟪V, R t y W⟫) {m n : ℕ} {β : Fin m → ℝ → Y → SpinorPair}
  (hβ : ∀ i, IsTestField Set.univ (β i)) {η : Fin n → ℝ → Y → SpinorPair}
  (hη : ∀ k, IsTestField Set.univ (η k)) (X : Matrix (Fin n) (Fin m) ℝ) {F : ℝ → Y → SpinorPair}
  (hF : IsTestField Set.univ F) {c : Fin n → ℝ} {K L : ℝ} (hK : 0 ≤ K)

include hRC hRs hβ hη hF hK

/-- Approximate solutions of the equations with further terms, up to a multiple of the norm. -/
private theorem exists_isTestField_of_forall_le_max_add {s : ℝ} (hs : s * s = 1) (hL : 0 ≤ L)
    (h : ∀ U, IsTestField Set.univ U → ∀ r,
      |∫ p : ℝ × Y, ⟪F p.1 p.2, U p.1 p.2⟫ ∂(volume.prod (frameVolume e)) + c ⬝ᵥ r| ≤ K * max
        (pathMean e fun t y =>
          pathHessian he u (-s) A φ U t y + R t y (U t y) + ∑ k, r k • η k t y)
        ‖(fun i => ∫ p : ℝ × Y, ⟪β i p.1 p.2, U p.1 p.2⟫ ∂(volume.prod (frameVolume e))) +
          r ᵥ* X‖ + L * pathMean e U) {ε : ℝ} (hε : 0 < ε) :
    ∃ V a, IsTestField Set.univ V ∧ pathMean e V ≤ K + ε ∧ ‖a‖ ≤ K ∧
      pathMean e (fun t y => pathHessian he u s A φ V t y + R t y (V t y) + ∑ i, a i • β i t y -
        F t y) ≤ L + ε ∧
      ‖(fun k => ∫ p : ℝ × Y, ⟪η k p.1 p.2, V p.1 p.2⟫ ∂(volume.prod (frameVolume e))) +
        X *ᵥ a - c‖ ≤ ε := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  have hμ : frameVolume (cylinderFrame e) = volume.prod (frameVolume e) :=
    MonopoleKnot.frameVolume_cylinderFrame he
  obtain ⟨τ, hτ⟩ := exists_isExhaustion e
  obtain ⟨N, hN⟩ := MonopoleKnot.exists_bound_structureFunction_cylinder he
  have hcurry {W : ℝ × Y → SpinorPair} (hW : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ W)
      (hWc : HasCompactSupport W) : IsTestField Set.univ fun t y => W (t, y) :=
    ⟨hW, hWc, Set.subset_univ _⟩
  have hH {W : ℝ × Y → SpinorPair} (hW : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ W)
      (p : ℝ × Y) : ∑ k, productSymbol (-s) k (frameDeriv (cylinderFrame e) k W p) +
        (orderZero he u (-s) A φ p + R p.1 p.2) (W p) =
          pathHessian he u (-s) A φ (fun t y => W (t, y)) p.1 p.2 + R p.1 p.2 (W p) := by
    have h1 := pathHessian_eq_sum (he := he) (u := u) (s := -s) (A := A) (φ := φ)
      (V := fun t y => W (t, y)) (p := p) (hW.mdifferentiableAt (by simp))
    rw [h1, add_assoc]
    rfl
  have hB := memLp_orderZero_add (he := he) hu hu0 hA hφ hC hR hRC (-s)
    (frameVolume (cylinderFrame e))
  obtain ⟨w, a, ⟨h1, h2⟩, h3, h4, h5, h6⟩ := exists_contMDiff_of_forall_le
    (I := 𝓘(ℝ, ℝ).prod (𝓡 3)) (he := isLocalFrameOn_cylinderFrame he)
    (F := fun p : ℝ × Y => F p.1 p.2) (β := fun i (p : ℝ × Y) => β i p.1 p.2)
    (η := fun k (p : ℝ × Y) => η k p.1 p.2) (c := c)
    (D := fun W p => pathHessian he u s A φ (fun t y => W (t, y)) p.1 p.2 + R p.1 p.2 (W p)) hτ
    (isDiracSymbol_productSymbol (s := -s) (by rw [neg_mul_neg, hs])) hN hB (fun W hW hWc => by
      have h1 := (hcurry hW hWc).pathHessian (he := he) hu hu0 hA hφ s
      have h2 := (hcurry hW hWc).clm_apply hR
      exact ⟨h1.1.add h2.1, h1.2.1.add h2.2.1⟩) (fun V W hV hVc hW hWc => by
      have h1 := integral_inner_add (he := he) hu hu0 hA hφ hR hRs (hcurry hV hVc) (hcurry hW hWc)
        (-s)
      simp only [hH hV]
      rw [hμ]
      rw [neg_neg] at h1
      exact h1)
    (fun i => ⟨(hβ i).1, (hβ i).2.1⟩) (fun k => ⟨(hη k).1, (hη k).2.1⟩) X hF.1 hF.2.1 hK hL hε
    fun V hV hVc r => by
      have h5 := h _ (hcurry hV hVc) r
      simp only [hH hV]
      rw [hμ]
      exact h5
  rw [hμ] at h3 h5
  simp only [hμ] at h6
  exact ⟨fun t y => w (t, y), a, hcurry h1 h2, h3, h4, h5, h6⟩

/-- **Approximate solutions with bounds** of the linearised equations with a further symmetric term
`R` of order zero, with unknowns for the fields `β` and equations for the fields `η`. -/
theorem exists_isTestField_of_forall_le_max
    (h : ∀ U, IsTestField Set.univ U → ∀ r,
      |∫ p : ℝ × Y, ⟪F p.1 p.2, U p.1 p.2⟫ ∂(volume.prod (frameVolume e)) + c ⬝ᵥ r| ≤ K * max
        (pathMean e fun t y =>
          pathHessian he u (-1) A φ U t y + R t y (U t y) + ∑ k, r k • η k t y)
        ‖(fun i => ∫ p : ℝ × Y, ⟪β i p.1 p.2, U p.1 p.2⟫ ∂(volume.prod (frameVolume e))) +
          r ᵥ* X‖) {ε : ℝ} (hε : 0 < ε) :
    ∃ V s, IsTestField Set.univ V ∧ pathMean e V ≤ K + ε ∧ ‖s‖ ≤ K ∧
      pathMean e (fun t y => pathHessian he u 1 A φ V t y + R t y (V t y) + ∑ i, s i • β i t y -
        F t y) ≤ ε ∧
      ‖(fun k => ∫ p : ℝ × Y, ⟪η k p.1 p.2, V p.1 p.2⟫ ∂(volume.prod (frameVolume e))) +
        X *ᵥ s - c‖ ≤ ε := by
  have h1 := exists_isTestField_of_forall_le_max_add (he := he) hu hu0 hA hφ hC hR hRC hRs hβ hη X
    hF hK (one_mul 1) le_rfl (fun U hU r => by simpa only [zero_mul, add_zero] using h U hU r) hε
  rwa [zero_add] at h1

end

/-- If the adjoint bounds the pairing with `F` up to the multiple `L` of the norm, then there is a
test field that satisfies the linearised equations up to an error of this size. -/
theorem exists_isTestField_of_forall_le_add [T2Space Y] {s : ℝ} (hs : s * s = 1)
    {F : ℝ → Y → SpinorPair} (hF : IsTestField Set.univ F) {K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L)
    (h : ∀ U, IsTestField Set.univ U →
      |∫ p : ℝ × Y, ⟪F p.1 p.2, U p.1 p.2⟫ ∂(volume.prod (frameVolume e))| ≤
        K * pathMean e (pathHessian he u (-s) A φ U) + L * pathMean e U) {ε : ℝ} (hε : 0 < ε) :
    ∃ V, IsTestField Set.univ V ∧ pathMean e V ≤ K + ε ∧
      pathMean e (fun t y => pathHessian he u s A φ V t y - F t y) ≤ L + ε := by
  obtain ⟨V, a, hV, h1, -, h2, -⟩ := exists_isTestField_of_forall_le_max_add (he := he) hu hu0 hA hφ
    hC (R := fun _ _ => 0) contMDiff_const (C' := 0) (by simp) (by simp) (β := Fin.elim0)
    (fun i => i.elim0) (η := Fin.elim0) (fun i => i.elim0) 0 hF (c := 0) hK hs hL (fun U hU r => by
      rw [norm_of_subsingleton, max_eq_left (pathMean_nonneg _)]
      simpa [-WithLp.prod_inner_apply] using h U hU) hε
  exact ⟨V, hV, h1, by simpa using h2⟩

/-- **Approximate solutions with bounds** of the linearised equations. -/
theorem exists_isTestField_of_forall_le [T2Space Y] {F : ℝ → Y → SpinorPair}
    (hF : IsTestField Set.univ F) {K : ℝ} (hK : 0 ≤ K) (h : ∀ U, IsTestField Set.univ U →
      |∫ p : ℝ × Y, ⟪F p.1 p.2, U p.1 p.2⟫ ∂(volume.prod (frameVolume e))| ≤
        K * pathMean e (pathHessian he u (-1) A φ U)) {ε : ℝ} (hε : 0 < ε) :
    ∃ V, IsTestField Set.univ V ∧ pathMean e V ≤ K + ε ∧
      pathMean e (fun t y => pathHessian he u 1 A φ V t y - F t y) ≤ ε := by
  simpa using exists_isTestField_of_forall_le_add (he := he) hu hu0 hA hφ hC (one_mul 1) hF hK
    le_rfl (by simpa using h) hε

end SeibergWitten.VortexSurface
