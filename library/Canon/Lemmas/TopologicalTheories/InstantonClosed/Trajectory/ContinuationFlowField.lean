/-
Interpolating data as a field of a flow equation in a fixed frame.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.HomotopyGauge
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.HomotopyBochner
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.SingularTimeGauge
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The flow equation of interpolating data in a fixed frame

In the components of the first frame the equation of interpolating data reads `B' = N t (*F_B +
grad_t B)` with matrices `N t`, so time independent gauge transformations act on its solutions as
they do on flow lines.  The extra coefficients are smooth in time for the norm of the first space,
as a derivative is at most the integral of the absolute value of the next; so the field is one of
`IsFlowField` and its solutions continue across a time.

* `FarTopology.InstantonClosed.continuationField`: the field.
* `FarTopology.InstantonClosed.isFlowField_continuationField`: it is a field of a flow equation.
* `FarTopology.InstantonClosed.formVelocity_fixedComponents_eq_iff`: the two forms of the
  equation.
* `FarTopology.InstantonClosed.exists_homotopy_continuation`: continuation across a time.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Filter MeasureTheory InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M]
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (H : Homotopy P π P' π')

/-- The field of the equation of interpolating data in the components of the first frame. -/
def continuationField (t : ℝ) (B : Form M) : Form M :=
  matForm (symmMatrix e H.frame t)
    (matForm (cofactorField e (H.frame t)) (starCurvature e B + H.baseGradient t B))

/-- A bound `K` in all times of the weighted sum of the derivatives of order `j + 1` of the extra
coefficients bounds those of the order `j` in all times by a sequence of weighted sum at most
`3 K`. -/
theorem exists_bound_iteratedDeriv_coeff_of_le (j : ℕ) {K : ℝ}
    (hK : ∀ t, Summable (fun i => P.weight i * |iteratedDeriv (j + 1) (H.coeff · i) t|) ∧
      ∑' i, P.weight i * |iteratedDeriv (j + 1) (H.coeff · i) t| ≤ K) :
    ∃ B : ℕ → ℝ, Summable (fun i => P.weight i * B i) ∧ ∑' i, P.weight i * B i ≤ 3 * K ∧
      ∀ i t, |iteratedDeriv j (H.coeff · i) t| ≤ B i := by
  have hc : ∀ i, Continuous fun s => |iteratedDeriv (j + 1) (H.coeff · i) s| := fun i =>
    ((H.smooth_coeff i).continuous_iteratedDeriv _ (by exact_mod_cast le_top)).abs
  set B : ℕ → ℝ := fun i => ∫ s in Icc (-1 : ℝ) 2, |iteratedDeriv (j + 1) (H.coeff · i) s|
  have hB0 : ∀ i, 0 ≤ P.weight i * B i := fun i =>
    mul_nonneg (P.weight_pos i).le (integral_nonneg fun s => abs_nonneg _)
  have hF : ∀ F : Finset ℕ, ∑ i ∈ F, P.weight i * B i ≤ 3 * K := fun F => by
    simp only [B, ← integral_const_mul]
    rw [← integral_finsetSum F fun i _ => ((hc i).const_mul _).integrableOn_Icc]
    refine (setIntegral_mono_on ((continuous_finsetSum F fun i _ =>
      (hc i).const_mul (P.weight i)).integrableOn_Icc) (continuous_const (y := K)).integrableOn_Icc
      measurableSet_Icc fun s _ => ((hK s).1.sum_le_tsum F fun i _ =>
        mul_nonneg (P.weight_pos i).le (abs_nonneg _)).trans (hK s).2).trans_eq ?_
    rw [setIntegral_const, Real.volume_real_Icc, smul_eq_mul]
    norm_num
  refine ⟨B, summable_of_sum_le hB0 hF, Real.tsum_le_of_sum_le hB0 hF, fun i t => ?_⟩
  · have h0 : ∀ s, s < 0 ∨ 1 < s → iteratedDeriv j (H.coeff · i) s = 0 := fun s hs => by
      have hopen : IsOpen {r : ℝ | r < 0 ∨ 1 < r} := isOpen_Iio.union isOpen_Ioi
      have hev : (H.coeff · i) =ᶠ[𝓝 s] fun _ => 0 :=
        mem_of_superset (hopen.mem_nhds hs) fun r hr =>
          congrFun (H.coeff_support r fun h => hr.elim h.1.not_gt h.2.not_gt) i
      rw [hev.iteratedDeriv_eq]
      simp
    rcases lt_or_ge t (-1) with h | h
    · rw [h0 t (Or.inl (by linarith)), abs_zero]
      exact integral_nonneg fun s => abs_nonneg _
    rcases lt_or_ge 2 t with h' | h'
    · rw [h0 t (Or.inr (by linarith)), abs_zero]
      exact integral_nonneg fun s => abs_nonneg _
    have hd : ∀ s, HasDerivAt (iteratedDeriv j (H.coeff · i))
        (iteratedDeriv (j + 1) (H.coeff · i) s) s := fun s => by
      rw [iteratedDeriv_succ]
      exact (((H.smooth_coeff i).differentiable_iteratedDeriv j
        (by exact_mod_cast WithTop.coe_lt_top j)) s).hasDerivAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      (((H.smooth_coeff i).continuous_iteratedDeriv (j + 1)
        (by exact_mod_cast le_top)).intervalIntegrable (-1) t)
    rw [h0 (-1) (Or.inl (by norm_num)), sub_zero] at hftc
    rw [← hftc]
    refine (intervalIntegral.abs_integral_le_integral_abs h).trans ?_
    rw [intervalIntegral.integral_of_le h, ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_mono_set (hc i).integrableOn_Icc (.of_forall fun s => abs_nonneg _)
      (Icc_subset_Icc_right h').eventuallyLE

/-- The derivatives of the extra coefficients have bounds in all times with a summable weighted
sum. -/
theorem exists_bound_iteratedDeriv_coeff (j : ℕ) : ∃ B : ℕ → ℝ,
    Summable (fun i => P.weight i * B i) ∧ ∀ i t, |iteratedDeriv j (H.coeff · i) t| ≤ B i := by
  obtain ⟨K, hK⟩ := H.coeff_bound (j + 1)
  obtain ⟨B, hBs, -, hB⟩ := exists_bound_iteratedDeriv_coeff_of_le H j hK
  exact ⟨B, hBs, hB⟩

variable [CompactSpace M]

/-- The extra gradient is smooth along smooth paths in affine families. -/
theorem contDiff_coeff_gradient_family {n : ℕ} {A : Form M} {b : Fin n → Form M}
    (hA : IsConnection A) (hb : ∀ k, IsConnection (b k)) {u : ℝ → Fin n → ℝ}
    (hu : ContDiff ℝ ∞ u) (c : Fin 3) (x : M) :
    ContDiff ℝ ∞ fun s => ∑' i, H.coeff s i • P.grad i (A + ∑ k, u s k • b k) c x := by
  obtain ⟨hF, hbd⟩ := exists_norm_iteratedFDeriv_grad_family_le P hA hb c x
  choose C hC using hbd
  choose B hB hBle using exists_bound_iteratedDeriv_coeff H
  set F : ℕ → (Fin n → ℝ) → ℍ[ℝ] := fun i s => P.grad i (A + ∑ k, s k • b k) c x
  set L := ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ)
  set L' := ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ)
  suffices h : ContDiff ℝ ∞ fun p : ℝ × (Fin n → ℝ) => ∑' i, H.coeff p.1 i • F i p.2 from
    h.comp (contDiff_id.prodMk hu)
  refine contDiff_tsum (v := fun m i =>
      ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * C (m - j) * (P.weight i * B j i))
    (fun i => ((H.smooth_coeff i).comp contDiff_fst).smul ((hF i).comp contDiff_snd))
    (fun m _ => summable_sum fun j _ => (hB j).mul_left _) fun m i p _ => ?_
  refine (norm_iteratedFDeriv_smul_le ((H.smooth_coeff i).comp contDiff_fst)
    ((hF i).comp contDiff_snd) p (by exact_mod_cast le_top)).trans
      (Finset.sum_le_sum fun j _ => ?_)
  have h1 : ‖iteratedFDeriv ℝ j ((H.coeff · i) ∘ L) p‖ ≤ B j i := by
    rw [L.iteratedFDeriv_comp_right (H.smooth_coeff i) p (i := j) (by exact_mod_cast le_top)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _)
      (ContinuousLinearMap.norm_fst_le ℝ ℝ (Fin n → ℝ)))).trans (hBle j i _)
  have h2 : ‖iteratedFDeriv ℝ (m - j) (F i ∘ L') p‖ ≤ C (m - j) * P.weight i := by
    rw [L'.iteratedFDeriv_comp_right (hF i) p (i := m - j) (WithTop.coe_le_coe.2 le_top)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
      (ContinuousLinearMap.norm_snd_le ℝ ℝ (Fin n → ℝ)))).trans (hC (m - j) i _)
  exact (mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) ((abs_nonneg _).trans (hBle j i 0)))).trans_eq (by ring)

/-- The gradients of interpolating data are smooth along smooth paths in affine families. -/
theorem contDiff_baseGradient_family {n : ℕ} {A : Form M} {b : Fin n → Form M}
    (hA : IsConnection A) (hb : ∀ k, IsConnection (b k)) {u : ℝ → Fin n → ℝ}
    (hu : ContDiff ℝ ∞ u) (c : Fin 3) (x : M) :
    ContDiff ℝ ∞ fun s => H.baseGradient s (A + ∑ k, u s k • b k) c x := by
  have hsplit : ∀ σ : Fin n → ℝ, matForm (e.transition e') (A + ∑ k, σ k • b k) =
      matForm (e.transition e') A + ∑ k, σ k • matForm (e.transition e') (b k) := fun σ => by
    funext a y
    simp only [matForm, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_add,
      Finset.sum_add_distrib, Finset.smul_sum]
    rw [Finset.sum_comm]
    simp only [smul_comm (σ _)]
  have hτ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  simp only [Homotopy.baseGradient, Pi.add_apply, Pi.smul_apply, matForm, hsplit]
  exact (((contDiff_const.sub hτ).smul ((contDiff_gradient_family P π hA hb c x).comp hu)).add
    (hτ.smul (ContDiff.sum fun a _ => ((contDiff_gradient_family P' π'
      (isConnection_matForm e e' hA) (fun k => isConnection_matForm e e' (hb k)) a x).comp
        hu).const_smul _))).add (contDiff_coeff_gradient_family H hA hb hu c x)

omit [CompactSpace M] in
/-- The matrices of the field are smooth in time. -/
theorem contDiff_matrices (x : M) (a b : Fin 3) :
    (ContDiff ℝ ∞ fun s => symmMatrix e H.frame s x a b) ∧
      ContDiff ℝ ∞ fun s => cofactorField e (H.frame s) x a b :=
  ⟨contDiff_time ((isSmoothFramePath_homotopy H).smooth_symm a b) x,
    contDiff_time ((isSmoothFramePath_homotopy H).smooth_cofactor a b) x⟩

variable [T2Space M]

/-- **The field of interpolating data is a field of a flow equation.** -/
theorem isFlowField_continuationField : IsFlowField e (continuationField H) where
  smooth_taylor N L hL t₀ i x := by
    set φ : ℕ → ℝ → ℝ := fun k s => (s - t₀) ^ k / k.factorial
    have hφ : ∀ k, ContDiff ℝ ∞ (φ k) := fun k =>
      ((contDiff_id.sub contDiff_const).pow k).div_const _
    set p : ℝ → Form M := fun s => ∑ k ∈ Finset.range N, φ k s • L k with hp'
    have hp : IsSmoothPath p := fun a => by
      simp only [p, Finset.sum_apply, Pi.smul_apply]
      refine (ContMDiff.sum (t := Finset.range N) fun k _ =>
        ((hφ k).contMDiff.comp (contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3) (N := M))).smul
          ((hL k a).1.comp contMDiff_snd)).congr fun q => ?_
      simp
    have hsum : ∀ c, ContDiff ℝ ∞ fun s => starCurvature e (p s) c x +
        H.baseGradient s (p s) c x := fun c => by
      have hpe : p = fun s => 0 + ∑ k : Fin N, φ k s • L k := funext fun s => by
        rw [zero_add, hp', Fin.sum_univ_eq_sum_range (fun k => φ k s • L k)]
      refine (contDiff_time (isSmoothPath_starCurvature e hp c) x).add ?_
      rw [hpe]
      exact contDiff_baseGradient_family H (A := 0)
        (fun a => ⟨contMDiff_const, fun _ => Quaternion.re_zero⟩) (fun k : Fin N => hL k)
        (contDiff_pi.2 fun k : Fin N => hφ k) c x
    simp only [continuationField, matForm, Pi.add_apply]
    exact ContDiff.sum fun a _ => ((contDiff_matrices H x i a).1).smul
      (ContDiff.sum fun c _ => ((contDiff_matrices H x a c).2).smul (hsum c))
  lipschitz t₀ ρ i x R := by
    obtain ⟨L, hL0, hL⟩ := exists_isBoundedGradient H
    choose K hK using fun c => exists_norm_vectorField_sub_le (P := P) (π := P.zero) c x R
    have hI : IsCompact (Icc (t₀ - ρ) (t₀ + ρ)) := isCompact_Icc
    choose D hD using fun a b =>
      hI.exists_bound_of_continuousOn ((contDiff_matrices H x a b).1.continuous.continuousOn)
    choose D' hD' using fun a b =>
      hI.exists_bound_of_continuousOn ((contDiff_matrices H x a b).2.continuous.continuousOn)
    refine ⟨∑ a, |D i a| * ∑ c, |D' a c| * (|K c| + L), fun t A B ε ht hA hB hε h0 h1 hRA hRB => ?_⟩
    have htI : t ∈ Icc (t₀ - ρ) (t₀ + ρ) := by
      obtain ⟨l, r⟩ := abs_le.1 ht
      exact ⟨by linarith, by linarith⟩
    have hg : ∀ c, ‖starCurvature e A c x + H.baseGradient t A c x -
        (starCurvature e B c x + H.baseGradient t B c x)‖ ≤ (|K c| + L) * ε := fun c => by
      have hk := hK c A B ε hA hB hε h0 h1 hRA hRB
      simp only [vectorField, gradient_zero_element, add_zero] at hk
      have hl := hL.lipschitz t t B (A + (-1 : ℝ) • B) ε hB (hA.add (hB.smul _)) hε
        (fun a y => by simpa [← sub_eq_add_neg] using h0 a y) c x
      rw [show B + (A + (-1 : ℝ) • B) = A by module, sub_self, abs_zero, zero_add] at hl
      rw [add_sub_add_comm, add_mul]
      exact (norm_add_le _ _).trans
        (add_le_add (hk.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hε.le)) hl)
    simp only [continuationField, matForm, Pi.add_apply, ← Finset.sum_sub_distrib, ← smul_sub]
    rw [Finset.sum_mul]
    refine norm_sum_le_of_le _ fun a _ => ?_
    rw [norm_smul, mul_assoc, Finset.sum_mul]
    refine mul_le_mul ((hD i a t htI).trans (le_abs_self _)) (norm_sum_le_of_le _ fun c _ => ?_)
      (norm_nonneg _) (abs_nonneg _)
    rw [norm_smul, mul_assoc]
    exact mul_le_mul ((hD' a c t htI).trans (le_abs_self _)) (hg c) (norm_nonneg _) (abs_nonneg _)
  covariant t A g hA hg := by
    have h : starCurvature e (gaugeTransform e g A) + H.baseGradient t (gaugeTransform e g A) =
        fun a x => star (g x) * (starCurvature e A + H.baseGradient t A) a x * g x :=
      funext fun a => funext fun x => by
        simp only [Pi.add_apply, starCurvature_gaugeTransform e hg hA,
          baseGradient_gaugeTransform H hg t hA, mul_add, add_mul]
    rw [continuationField, h, matForm_conj, matForm_conj]
    rfl

omit [T2Space M] [CompactSpace M] in
/-- The field in the components of the moving frame. -/
theorem movingField_eq {A : Form M} (hA : IsConnection A) (t : ℝ) :
    matForm (H.frameVelocity t) A + starCurvature (H.frame t) A + H.gradient t A =
      matForm (H.frameVelocity t) A + matForm (pathMatrix e H.frame t)
        (continuationField H t (matForm (symmMatrix e H.frame t) A)) := by
  have h1 := starCurvature_matForm_transition e (H.frame t)
    (isConnection_matForm (H.frame t) e hA)
  rw [matForm_transition_symm] at h1
  rw [continuationField, matForm_transition_symm, add_assoc, h1, Homotopy.gradient,
    show (fun x => (H.matrix t x)⁻¹) = symmMatrix e H.frame t from inv_transition e (H.frame t),
    matForm_add]
  rfl

omit [T2Space M] [CompactSpace M] in
/-- The velocity of a path from that of its components in the first frame. -/
theorem formVelocity_eq_of_components {A : ℝ → Form M} (hA : IsSmoothPath A) (t : ℝ) :
    formVelocity A t = matForm (H.frameVelocity t) (A t) +
      matForm (pathMatrix e H.frame t) (formVelocity (fixedComponents e H.frame A) t) := by
  set B := fixedComponents e H.frame A
  have hAB : ∀ s, A s = matForm (e.transition (H.frame s)) (B s) := fun s =>
    (matForm_transition_symm (H.frame s) e (A s)).symm
  have hV : ∀ x, H.frameVelocity t x * H.matrix t x =
      Matrix.of fun a b => deriv (fun s => H.matrix s x a b) t := fun x => by
    rw [Homotopy.frameVelocity, Matrix.mul_assoc, Homotopy.matrix, Matrix.nonsing_inv_mul _
      (det_transition_pos e (H.frame t) x).ne'.isUnit, Matrix.mul_one]
  funext a x
  have hd := hasDerivAt_matForm (isSmoothFramePath_homotopy H).smooth
    (isSmoothPath_fixedComponents (isSmoothFramePath_homotopy H) hA) t a x
  rw [show formVelocity A t a x = _ from
    (hd.congr_of_eventuallyEq (f₁ := fun s => A s a x)
      (.of_forall fun s => congrFun (congrFun (hAB s) a) x)).deriv]
  rw [Pi.add_apply, Pi.add_apply, hAB t, matForm_matForm]
  congr 1
  exact congrArg (fun T => matForm T (B t) a x) (funext fun y => (hV y).symm)

omit [T2Space M] [CompactSpace M] in
/-- **The equation in the moving frame is that of the field in the first frame.** -/
theorem formVelocity_fixedComponents_eq_iff {S : Set ℝ} (hS : IsOpen S) {A : ℝ → Form M}
    (hA : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × M => A p.1 i p.2)
      (S ×ˢ univ))
    (hA' : ∀ s ∈ S, IsConnection (A s)) {t : ℝ} (ht : t ∈ S) :
    formVelocity (fixedComponents e H.frame A) t =
        continuationField H t (fixedComponents e H.frame A t) ↔
      formVelocity A t =
        matForm (H.frameVelocity t) (A t) + starCurvature (H.frame t) (A t) +
          H.gradient t (A t) := by
  obtain ⟨Ã, hÃ, -, heq⟩ := exists_smooth_model hS ht hA hA'
  have hfix : ∀ᶠ s in 𝓝 t, fixedComponents e H.frame Ã s = fixedComponents e H.frame A s :=
    heq.mono fun s hs => by simp only [fixedComponents, hs]
  have h := formVelocity_eq_of_components H hÃ t
  rw [show formVelocity Ã t = formVelocity A t from
      (eventually_formVelocity_iterate_eq heq 1).self_of_nhds,
    show formVelocity (fixedComponents e H.frame Ã) t = formVelocity (fixedComponents e H.frame A) t
      from (eventually_formVelocity_iterate_eq hfix 1).self_of_nhds, heq.self_of_nhds] at h
  rw [movingField_eq H (hA' t ht) t, h, add_right_inj]
  exact ⟨congrArg _, fun hm => by
    have := congrArg (matForm (symmMatrix e H.frame t)) hm
    rwa [matForm_transition_symm, matForm_transition_symm] at this⟩

omit [T2Space M] [CompactSpace M] in
/-- The components in the first frame of a gauge transformed path are transformed by the same
gauge transformation. -/
theorem fixedComponents_gaugeTransform (A : ℝ → Form M) (g : M → ℍ[ℝ]) :
    fixedComponents e H.frame (fun s => gaugeTransform (H.frame s) g (A s)) =
      fun s => gaugeTransform e g (fixedComponents e H.frame A s) :=
  funext fun s => (gaugeTransform_matForm (H.frame s) e g (A s)).symm

omit [T2Space M] [CompactSpace M] in
/-- The components of a smooth path in the first frame, and back, are smooth. -/
theorem contMDiffOn_components {S : Set ℝ} {A : ℝ → Form M}
    (hA : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × M => A p.1 i p.2)
      (S ×ˢ univ)) (i : Fin 3) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
        (fun p : ℝ × M => fixedComponents e H.frame A p.1 i p.2) (S ×ˢ univ) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
        (fun p : ℝ × M => matForm (pathMatrix e H.frame p.1) (A p.1) i p.2) (S ×ˢ univ) :=
  ⟨(contMDiffOn_finsetSum (t := Finset.univ) fun b _ =>
      ((isSmoothFramePath_homotopy H).smooth_symm i b).contMDiffOn.smul (hA b)).congr
        fun _ _ => rfl,
    (contMDiffOn_finsetSum (t := Finset.univ) fun b _ =>
      ((isSmoothFramePath_homotopy H).smooth i b).contMDiffOn.smul (hA b)).congr fun _ _ => rfl⟩

variable [ConnectedSpace M]

/-- **Continuation of a solution of interpolating data across a time.**  The derivatives of the
components in the first frame are bounded on each side in a gauge of that side, and there is one
limit from both sides. -/
theorem exists_homotopy_continuation {A : ℝ → Form M} {a t₀ b : ℝ} (ha : a < t₀) (hb : t₀ < b)
    {β : Form M}
    (hA : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × M => A p.1 i p.2)
      ((Ioo a b \ {t₀}) ×ˢ univ))
    (hA' : ∀ t ∈ Ioo a b \ {t₀}, IsConnection (A t))
    (hflow : ∀ t ∈ Ioo a b \ {t₀}, formVelocity A t =
      matForm (H.frameVelocity t) (A t) + starCurvature (H.frame t) (A t) + H.gradient t (A t))
    {g h : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) (hh : h ∈ gaugeGroup M)
    (hleft : ∀ k w, ∃ C, ∀ t ∈ Ioo a t₀, ∀ i x, ‖e.iteratedDeriv w (formVelocity^[k]
      (fun s => gaugeTransform e g (fixedComponents e H.frame A s)) t i) x‖ ≤ C)
    (hright : ∀ k w, ∃ C, ∀ t ∈ Ioo t₀ b, ∀ i x, ‖e.iteratedDeriv w (formVelocity^[k]
      (fun s => gaugeTransform e h (fixedComponents e H.frame A s)) t i) x‖ ≤ C)
    (hlim : ∀ i x, Tendsto (fun t => A t i x) (𝓝[≠] t₀) (𝓝 (β i x))) :
    IsConnection β ∧
      (∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
        (fun p : ℝ × M => Function.update A t₀ β p.1 i p.2) (Ioo a b ×ˢ univ)) ∧
      ∀ t ∈ Ioo a b, formVelocity (Function.update A t₀ β) t =
        matForm (H.frameVelocity t) (Function.update A t₀ β t) +
          starCurvature (H.frame t) (Function.update A t₀ β t) +
            H.gradient t (Function.update A t₀ β t) := by
  set U := Ioo a b \ {t₀}
  have hU : IsOpen U := isOpen_Ioo.sdiff isClosed_singleton
  set β₀ := matForm (symmMatrix e H.frame t₀) β
  have hlim₀ : ∀ i x, Tendsto (fun t => fixedComponents e H.frame A t i x) (𝓝[≠] t₀)
      (𝓝 (β₀ i x)) := fun i x => tendsto_finsetSum _ fun c _ =>
    (((contDiff_matrices H x i c).1.continuous.tendsto t₀).mono_left nhdsWithin_le_nhds).smul
      (hlim c x)
  obtain ⟨hβ₀, hsm, hfl⟩ := exists_smooth_continuation_of_gauges_field
    (isFlowField_continuationField H) ha hb (fun i => (contMDiffOn_components H hA i).1)
    (fun t ht => isConnection_matForm (H.frame t) e (hA' t ht))
    (fun t ht => (formVelocity_fixedComponents_eq_iff H hU hA hA' ht).2 (hflow t ht))
    hg hh hleft hright hlim₀
  set B := Function.update A t₀ β
  have hup : Function.update (fixedComponents e H.frame A) t₀ β₀ =
      fixedComponents e H.frame B := funext fun t => by
    rcases eq_or_ne t t₀ with rfl | hne
    · simp [fixedComponents, B, β₀]
    · simp [fixedComponents, B, Function.update_of_ne hne]
  have hβ : IsConnection β := by
    have := isConnection_matForm e (H.frame t₀) hβ₀
    rwa [matForm_transition_symm] at this
  rw [hup] at hsm hfl
  have hBsm : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun p : ℝ × M => B p.1 i p.2) (Ioo a b ×ˢ univ) := fun i =>
    (contMDiffOn_components H hsm i).2.congr fun p _ => by
      simp only [fixedComponents_symm]
  refine ⟨hβ, hBsm, fun t ht => ?_⟩
  refine (formVelocity_fixedComponents_eq_iff H isOpen_Ioo hBsm (fun s hs => ?_) ht).1 (hfl t ht)
  rcases eq_or_ne s t₀ with rfl | hne
  · simpa [B] using hβ
  · simpa [B, Function.update_of_ne hne] using hA' s ⟨hs, hne⟩

end FarTopology.InstantonClosed

end
