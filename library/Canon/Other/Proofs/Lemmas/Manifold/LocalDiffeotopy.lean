import Canon.Other.Proofs.Lemmas.Analysis.SmallDisplacement
import Canon.Other.Proofs.Lemmas.Topology.MatrixPath
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Germs of orientation preserving diffeomorphisms are ends of supported diffeotopies

On a Euclidean space every linear map of positive determinant, and every smooth germ at the origin
of positive Jacobian once it is rescaled, agrees on a given ball with the end of a smooth family of
injective immersions which starts at the identity and is fixed outside a compact set. Transported
along a chart this is the disc theorem: charts about a point differ by an isotopy.
-/

noncomputable section

open Set Filter Function Metric
open scoped ContDiff Topology NNReal

namespace Canon

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- `G` is the end of a smooth family of injective immersions of `V` which starts at the identity
and is fixed outside a compact set. -/
def IsSupportedDiffeotopic (G : V → V) : Prop :=
  ∃ (g : ℝ → V → V) (C : Set V), IsCompact C ∧ ContDiff ℝ ∞ (fun p : ℝ × V => g p.1 p.2) ∧
    (∀ s q, q ∉ C → g s q = q) ∧ (∀ q, g 0 q = q) ∧ g 1 = G ∧ (∀ s, Injective (g s)) ∧
    ∀ s q, Injective (fderiv ℝ (g s) q)

/-- The identity is the end of the constant family. -/
lemma isSupportedDiffeotopic_id : IsSupportedDiffeotopic (id : V → V) :=
  ⟨fun _ => id, ∅, isCompact_empty, contDiff_snd, fun _ _ _ => rfl, fun _ => rfl, rfl,
    fun _ => injective_id, fun _ q => by rw [fderiv_id]; exact injective_id⟩

/-- Ends of supported diffeotopies compose. -/
lemma IsSupportedDiffeotopic.comp {G H : V → V} (hG : IsSupportedDiffeotopic G)
    (hH : IsSupportedDiffeotopic H) : IsSupportedDiffeotopic (G ∘ H) := by
  obtain ⟨g, C, hC, hg, hgC, hg0, rfl, hgi, hgd⟩ := hG
  obtain ⟨h, D, hD, hh, hhD, hh0, rfl, hhi, hhd⟩ := hH
  refine ⟨fun s => g s ∘ h s, C ∪ D, hC.union hD, hg.comp (contDiff_fst.prodMk hh),
    fun s q hq => ?_, fun q => ?_, rfl, fun s => (hgi s).comp (hhi s), fun s q => ?_⟩
  · simp only [mem_union, not_or] at hq
    show g s (h s q) = q
    rw [hhD s q hq.2, hgC s q hq.1]
  · show g 0 (h 0 q) = q
    rw [hh0, hg0]
  · show Injective (fderiv ℝ (g s ∘ h s) q)
    have dg : Differentiable ℝ (g s) :=
      (hg.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    have dh : Differentiable ℝ (h s) :=
      (hh.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    rw [fderiv_comp q (dg _) (dh _)]
    exact (hgd s _).comp (hhd s q)

variable [FiniteDimensional ℝ V]

/-- A compactly supported displacement with small derivative is the end of a supported
diffeotopy. -/
lemma isSupportedDiffeotopic_add {X : V → V} (hX : ContDiff ℝ ∞ X)
    (hsmall : ∀ x, ‖fderiv ℝ X x‖₊ ≤ 1 / 2) (hsupp : HasCompactSupport X) :
    IsSupportedDiffeotopic fun x => x + X x := by
  obtain ⟨T, U, hT, hU, hUT, -, h0, h1, hfix⟩ := exists_isotopy_of_small hX hsmall
  refine ⟨T, tsupport X, hsupp, hT, fun s q hq => hfix s q (image_eq_zero_of_notMem_tsupport hq),
    h0, funext h1, fun s => LeftInverse.injective (hUT s), fun s q => ?_⟩
  have hTs : Differentiable ℝ (T s) :=
    (hT.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hUs : Differentiable ℝ (U s) :=
    (hU.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have e : fderiv ℝ (U s) (T s q) ∘L fderiv ℝ (T s) q = ContinuousLinearMap.id ℝ V := by
    rw [← fderiv_comp q (hUs _) (hTs q), show U s ∘ T s = id from funext (hUT s), fderiv_id]
  exact LeftInverse.injective fun v => DFunLike.congr_fun e v

namespace LocalDiffeotopy

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- A map close to zero in the first derivative, vanishing at the origin, is on a ball a
displacement of small derivative that is everywhere a multiple of it by a number in `[0, 1]` and
vanishes outside the double ball: there is a bound on the derivative on the double ball, depending
only on the space, that suffices. -/
theorem exists_bound_exists_small_displacement :
    ∃ η : ℝ, 0 < η ∧ ∀ (R : ℝ), 0 < R → ∀ h : W → W, ContDiffOn ℝ ∞ h (ball 0 (3 * R)) → h 0 = 0 →
      (∀ x ∈ closedBall (0 : W) (2 * R), ‖fderiv ℝ h x‖ ≤ η) →
      ∃ X : W → W, ContDiff ℝ ∞ X ∧ (∀ x, ‖fderiv ℝ X x‖₊ ≤ 1 / 2) ∧
        (∀ x ∉ closedBall (0 : W) (2 * R), X x = 0) ∧
        (∀ x, ∃ c ∈ Icc (0 : ℝ) 1, X x = c • h x) ∧
        ∀ x ∈ closedBall (0 : W) R, X x = h x := by
  let χ : ContDiffBump (0 : W) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨M, hM⟩ := ((χ.contDiff (n := ⊤)).continuous_fderiv (by simp)
    ).bounded_above_of_compact_support (χ.hasCompactSupport.fderiv ℝ)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨1 / (2 * (2 * M + 1)), by positivity, fun R hR h hh h0 hb => ?_⟩
  set η := 1 / (2 * (2 * M + 1))
  set X : W → W := fun x => χ (R⁻¹ • x) • h x with hXdef
  have hball : closedBall (0 : W) (2 * R) ⊆ ball 0 (3 * R) := closedBall_subset_ball (by linarith)
  have hzero : ∀ x ∉ closedBall (0 : W) (2 * R), X x = 0 := fun x hx => by
    rw [mem_closedBall_zero_iff, not_le] at hx
    have : (2 : ℝ) ≤ dist (R⁻¹ • x) 0 := by
      rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hR.le, inv_mul_eq_div,
        le_div_iff₀ hR]
      exact hx.le
    simp [hXdef, χ.zero_of_le_dist this]
  have hχ : ContDiff ℝ ∞ fun x : W => χ (R⁻¹ • x) := χ.contDiff.comp (contDiff_id.const_smul R⁻¹)
  have hXs : ContDiff ℝ ∞ X := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ ball (0 : W) (3 * R)
    · exact hχ.contDiffAt.smul (hh.contDiffAt (isOpen_ball.mem_nhds hx))
    · exact (contDiffAt_const (c := (0 : W))).congr_of_eventuallyEq
        (eventually_of_mem (isClosed_closedBall.isOpen_compl.mem_nhds fun h' => hx (hball h'))
          fun y hy => hzero y hy)
  have hsmall : ∀ x, ‖fderiv ℝ X x‖₊ ≤ 1 / 2 := fun x => by
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    push_cast
    by_cases hx : x ∈ closedBall (0 : W) (2 * R)
    · have hd : DifferentiableAt ℝ h x :=
        (hh.contDiffAt (isOpen_ball.mem_nhds (hball hx))).differentiableAt (by simp)
      have hf : HasFDerivAt X (χ (R⁻¹ • x) • fderiv ℝ h x +
          ((fderiv ℝ χ (R⁻¹ • x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ W)).smulRight (h x)) x :=
        ((((χ.contDiff (n := ⊤)).differentiable (by simp) _).hasFDerivAt).comp x
          ((hasFDerivAt_id x).const_smul R⁻¹)).smul hd.hasFDerivAt
      rw [hf.fderiv]
      have h1 : ‖h x‖ ≤ η * (2 * R) := by
        have := (convex_closedBall (0 : W) (2 * R)).norm_image_sub_le_of_norm_fderiv_le
          (fun y hy => (hh.contDiffAt (isOpen_ball.mem_nhds (hball hy))).differentiableAt (by simp))
          hb (mem_closedBall_self (by linarith)) hx
        rw [h0, sub_zero, sub_zero] at this
        exact this.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hx) (by positivity))
      have h2 : ‖χ (R⁻¹ • x) • fderiv ℝ h x‖ ≤ η := by
        rw [norm_smul, Real.norm_of_nonneg χ.nonneg]
        exact (mul_le_mul χ.le_one (hb x hx) (norm_nonneg _) zero_le_one).trans_eq (one_mul η)
      have h3 : ‖((fderiv ℝ χ (R⁻¹ • x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ W)).smulRight (h x)‖ ≤
          M * R⁻¹ * (η * (2 * R)) := by
        rw [ContinuousLinearMap.norm_smulRight_apply]
        refine mul_le_mul ?_ h1 (norm_nonneg _) (by positivity)
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (hM _) ?_ (norm_nonneg _) hM0)
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hR.le]
        exact (mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le)
      calc _ ≤ η + M * R⁻¹ * (η * (2 * R)) := (norm_add_le _ _).trans (add_le_add h2 h3)
        _ = η * (2 * M + 1) := by field_simp; ring
        _ = 1 / 2 := by simp only [η]; field_simp
    · have he : X =ᶠ[𝓝 x] fun _ => 0 :=
        eventually_of_mem (isClosed_closedBall.isOpen_compl.mem_nhds hx) hzero
      rw [he.fderiv_eq, fderiv_fun_const]
      simp
  refine ⟨X, hXs, hsmall, hzero, fun x => ⟨_, ⟨χ.nonneg, χ.le_one⟩, rfl⟩, fun x hx => ?_⟩
  · have : R⁻¹ • x ∈ closedBall (0 : W) χ.rIn := by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hR.le,
        inv_mul_le_iff₀ hR]
      simpa [χ] using hx
    simp [hXdef, χ.one_of_mem_closedBall this]

/-- A map close to zero in the first derivative, vanishing at the origin, is added to the identity
on a ball by a supported diffeotopy: there is a bound on the derivative on the double ball,
depending only on the space, that suffices. -/
theorem exists_bound_isSupportedDiffeotopic_add :
    ∃ η : ℝ, 0 < η ∧ ∀ (R : ℝ), 0 < R → ∀ h : W → W, ContDiffOn ℝ ∞ h (ball 0 (3 * R)) → h 0 = 0 →
      (∀ x ∈ closedBall (0 : W) (2 * R), ‖fderiv ℝ h x‖ ≤ η) →
      ∃ G, IsSupportedDiffeotopic G ∧ ∀ x ∈ closedBall (0 : W) R, G x = x + h x := by
  obtain ⟨η, hη, hbound⟩ := exists_bound_exists_small_displacement (W := W)
  refine ⟨η, hη, fun R hR h hh h0 hb => ?_⟩
  obtain ⟨X, hX, hsmall, hzero, -, hXh⟩ := hbound R hR h hh h0 hb
  exact ⟨_, isSupportedDiffeotopic_add hX hsmall
    (HasCompactSupport.intro (isCompact_closedBall _ _) hzero), fun x hx => by rw [hXh x hx]⟩

/-- The linear maps that agree on every ball with the end of a supported diffeotopy. -/
def extendableMaps (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] : Set (W →L[ℝ] W) :=
  {A | ∀ R : ℝ, ∃ G, IsSupportedDiffeotopic G ∧ ∀ x ∈ closedBall (0 : W) R, G x = A x}

omit [FiniteDimensional ℝ W] in
/-- The extendable linear maps are closed under composition. -/
lemma mul_mem_extendableMaps {A B : W →L[ℝ] W} (hA : A ∈ extendableMaps W)
    (hB : B ∈ extendableMaps W) : A * B ∈ extendableMaps W := fun R => by
  obtain ⟨G, hG, hGe⟩ := hB R
  obtain ⟨H, hH, hHe⟩ := hA (‖B‖ * R)
  refine ⟨H ∘ G, hH.comp hG, fun x hx => ?_⟩
  rw [comp_apply, hGe x hx, hHe]
  · rfl
  · exact mem_closedBall_zero_iff.2 (B.le_opNorm_of_le (mem_closedBall_zero_iff.1 hx))

/-- Linear maps close to the identity are extendable. -/
lemma extendableMaps_mem_nhds_one : extendableMaps W ∈ 𝓝 (1 : W →L[ℝ] W) := by
  obtain ⟨η, hη, h⟩ := exists_bound_isSupportedDiffeotopic_add (W := W)
  refine mem_of_superset (closedBall_mem_nhds _ hη) fun A hA R => ?_
  obtain ⟨G, hG, hGe⟩ := h (max R 1) (by positivity) (fun x => A x - x)
    (A.contDiff.sub contDiff_id).contDiffOn (by simp) fun x _ => by
      rw [show fderiv ℝ (fun x => A x - x) x = A - 1 from
        (A.hasFDerivAt.sub (hasFDerivAt_id x)).fderiv]
      exact (dist_eq_norm A 1).symm.trans_le hA
  refine ⟨G, hG, fun x hx => ?_⟩
  rw [hGe x (closedBall_subset_closedBall (le_max_left _ _) hx)]
  exact add_sub_cancel x (A x)

/-- Along a continuous path of invertible maps extendability does not change. -/
lemma mem_extendableMaps_of_path {γ : C(unitInterval, (W →L[ℝ] W)ˣ)}
    (h0 : (γ 0 : W →L[ℝ] W) ∈ extendableMaps W) : (γ 1 : W →L[ℝ] W) ∈ extendableMaps W := by
  let S : Set unitInterval := {t | (γ t : W →L[ℝ] W) ∈ extendableMaps W}
  have hev : ∀ t, ∀ᶠ s in 𝓝 t, (γ s * (γ t)⁻¹ : (W →L[ℝ] W)ˣ).val ∈ extendableMaps W ∧
      (γ t * (γ s)⁻¹ : (W →L[ℝ] W)ˣ).val ∈ extendableMaps W := fun t => by
    have c1 : Continuous fun s => (γ s * (γ t)⁻¹ : (W →L[ℝ] W)ˣ).val :=
      Units.continuous_val.comp (γ.continuous.mul continuous_const)
    have c2 : Continuous fun s => (γ t * (γ s)⁻¹ : (W →L[ℝ] W)ˣ).val :=
      Units.continuous_val.comp (continuous_const.mul γ.continuous.inv)
    exact ((c1.tendsto' t 1 (by simp)).eventually_mem extendableMaps_mem_nhds_one).and
      ((c2.tendsto' t 1 (by simp)).eventually_mem extendableMaps_mem_nhds_one)
  have hS : IsClopen S := by
    refine ⟨⟨isOpen_iff_mem_nhds.2 fun t (ht : t ∈ Sᶜ) =>
        (hev t).mono fun s hs (hmem : s ∈ S) => ht ?_⟩,
      isOpen_iff_mem_nhds.2 fun t (ht : t ∈ S) => (hev t).mono fun s hs => ?_⟩
    · have := mul_mem_extendableMaps hs.2 hmem
      show ((γ t : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) ∈ extendableMaps W
      simpa only [← Units.val_mul, inv_mul_cancel_right] using this
    · have := mul_mem_extendableMaps hs.1 ht
      show ((γ s : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) ∈ extendableMaps W
      simpa only [← Units.val_mul, inv_mul_cancel_right] using this
  exact (hS.eq_univ ⟨0, h0⟩).ge (mem_univ (1 : unitInterval))

variable {n : ℕ}

/-- A linear map of positive determinant agrees on every ball with the end of a supported
diffeotopy. -/
theorem mem_extendableMaps_of_det_pos
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hA : 0 < LinearMap.det A.toLinearMap) : A ∈ extendableMaps (EuclideanSpace ℝ (Fin n)) := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let Φ : Matrix (Fin n) (Fin n) ℝ →ₐ[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    (Module.End.toContinuousLinearMap (EuclideanSpace ℝ (Fin n))).toAlgHom.comp
      (Matrix.toLinAlgEquiv b).toAlgHom
  have hΦ : Continuous Φ := LinearMap.continuous_of_finiteDimensional Φ.toLinearMap
  set M := LinearMap.toMatrixAlgEquiv b A.toLinearMap
  have hM : 0 < M.det := by
    simpa [M, LinearMap.toMatrixAlgEquiv, LinearMap.det_toMatrix] using hA
  obtain ⟨γ, hγ⟩ := (joinedIn_det_ne_zero_one hM).symm
  have hu : ∀ t, IsUnit (Φ (γ t)) := fun t =>
    (((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (hγ t))).map Φ)
  let δ : C(unitInterval, (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))ˣ) :=
    ⟨fun t => (hu t).unit, continuous_iff_continuousAt.2 fun t => by
      refine (Units.isOpenEmbedding_val.isInducing.continuousAt_iff).2 ?_
      exact (hΦ.comp γ.continuous).continuousAt⟩
  have h1 : ((δ 1 : (_ →L[ℝ] _)ˣ) : _ →L[ℝ] _) = A := by
    show Φ (γ 1) = A
    rw [γ.target]
    ext v : 1
    simp [Φ, M]
    rfl
  rw [← h1]
  refine mem_extendableMaps_of_path fun R => ⟨id, isSupportedDiffeotopic_id, fun x _ => ?_⟩
  show x = Φ (γ 0) x
  rw [γ.source, map_one]
  rfl

/-- The disc theorem at a point: a germ at the origin of positive Jacobian, scaled down enough,
agrees on a given ball with the end of a supported diffeotopy. -/
theorem exists_isSupportedDiffeotopic_germ
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (h0U : (0 : EuclideanSpace ℝ (Fin n)) ∈ U)
    (hf : ContDiffOn ℝ ∞ f U) (h0 : f 0 = 0) (hdet : 0 < LinearMap.det (fderiv ℝ f 0).toLinearMap)
    {R : ℝ} (hR : 0 < R) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ G, IsSupportedDiffeotopic G ∧
      ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R, G x = f (δ • x) := by
  obtain ⟨η, hη, hadd⟩ := exists_bound_isSupportedDiffeotopic_add (W := EuclideanSpace ℝ (Fin n))
  set A := fderiv ℝ f 0 with hAdef
  obtain ⟨B, hBA⟩ : ∃ B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
      (∀ v, A (B v) = v) ∧ ∀ v, B (A v) = v := by
    let e := (LinearMap.equivOfDetNeZero A.toLinearMap hdet.ne').toContinuousLinearEquiv
    exact ⟨e.symm.toContinuousLinearMap, e.apply_symm_apply, e.symm_apply_apply⟩
  have hcont : ContinuousAt (fun y => ‖B.comp (fderiv ℝ f y) - 1‖) 0 := by
    have := (hf.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt (hU.mem_nhds h0U)
    exact (((ContinuousLinearMap.compL ℝ _ _ _ B).continuous.continuousAt.comp this).sub
      continuousAt_const).norm
  have hz : ‖B.comp (fderiv ℝ f 0) - 1‖ < η := by
    rw [show B.comp (fderiv ℝ f 0) = 1 from ContinuousLinearMap.ext hBA.2, sub_self, norm_zero]
    exact hη
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.eventually_nhds_iff_ball.1
    ((hcont.eventually_lt continuousAt_const hz).and (hU.eventually_mem h0U))
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 0 < ρ / (3 * R) by positivity))]
    with δ (hδ0 : 0 < δ) (hδ : δ < ρ / (3 * R))
  have hmem : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (3 * R), δ • x ∈ ball 0 ρ := fun x hx => by
    rw [mem_ball_zero_iff] at hx ⊢
    rw [norm_smul, Real.norm_of_nonneg hδ0.le]
    calc δ * ‖x‖ ≤ δ * (3 * R) := mul_le_mul_of_nonneg_left hx.le hδ0.le
      _ < ρ := (lt_div_iff₀ (by positivity)).1 hδ
  set h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x => δ⁻¹ • B (f (δ • x)) - x with hdef
  have hsm : ContDiffOn ℝ ∞ h (ball 0 (3 * R)) :=
    ((B.contDiff.comp_contDiffOn (hf.comp (contDiff_id.const_smul δ).contDiffOn
      fun x hx => (hρsub _ (hmem x hx)).2)).const_smul δ⁻¹).sub contDiffOn_id
  have hd : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * R), ‖fderiv ℝ h x‖ ≤ η := by
    intro x hx
    have hy := hρsub _ (hmem x (closedBall_subset_ball (by linarith) hx))
    have hfd : HasFDerivAt f (fderiv ℝ f (δ • x)) (δ • x) :=
      ((hf.contDiffAt (hU.mem_nhds hy.2)).differentiableAt (by simp)).hasFDerivAt
    have : HasFDerivAt h (B.comp (fderiv ℝ f (δ • x)) - 1) x := by
      refine (((B.hasFDerivAt.comp x (hfd.comp x ((hasFDerivAt_id x).const_smul δ))).const_smul
        δ⁻¹).sub (hasFDerivAt_id x)).congr_fderiv ?_
      ext v : 1
      simp [smul_smul, inv_mul_cancel₀ hδ0.ne']
    rw [this.fderiv]
    exact hy.1.le
  obtain ⟨G, hG, hGe⟩ := hadd R hR h hsm (by simp [hdef, h0]) hd
  have hδA : δ • A ∈ extendableMaps (EuclideanSpace ℝ (Fin n)) := by
    refine mem_extendableMaps_of_det_pos ?_
    rw [show (δ • A).toLinearMap = δ • A.toLinearMap from rfl, LinearMap.det_smul]
    exact mul_pos (pow_pos hδ0 _) hdet
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R
    ).exists_bound_of_continuousOn (f := fun x => x + h x)
    (continuousOn_id.add (hsm.continuousOn.mono (closedBall_subset_ball (by linarith))))
  obtain ⟨H, hH, hHe⟩ := hδA C
  refine ⟨H ∘ G, hH.comp hG, fun x hx => ?_⟩
  rw [comp_apply, hGe x hx, hHe _ (mem_closedBall_zero_iff.2 (hC x hx))]
  simp [hdef, smul_smul, hBA.1, inv_mul_cancel₀ hδ0.ne']

end LocalDiffeotopy

end Canon
