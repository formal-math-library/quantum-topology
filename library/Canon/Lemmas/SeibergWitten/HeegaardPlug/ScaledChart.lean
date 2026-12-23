/-
Small handles at the zeros of a field of the plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SmallHandleForm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SpaceFrames
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ZeroChart
import Canon.Lemmas.SeibergWitten.Reduction.Main

/-!
# Small handles at the zeros

A field of the plug is linear in flat coordinates about each of its zeros. There a handle can be put
in its place, scaled by a small number: it changes the one-form by a small amount.

## Main result

* `SeibergWitten.HeegaardPlug.PlugField.eventually_exists_scaledChart`: the coordinates and the
  one-form of a small handle.
-/

open Complex Filter Manifold Metric Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The matrix between two positive frames has positive determinant. -/
theorem IsPositiveFrame.det_frameMatrix_pos {e e' : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : IsPositiveFrame o e) (he' : IsPositiveFrame o e') (x : M) :
    0 < (frameMatrix he.isFrame e' x).det :=
  det_frameMatrix_pos_of_orientation_eq he.isFrame he'.isFrame _ x
    ((he.orientation x).trans (he'.orientation x).symm)

/-- Vectors that are positive in one positive frame are positive in every other one. -/
theorem IsPositiveFrame.det_frameMatrix_pos_of_pos {e e' v : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : IsPositiveFrame o e) (he' : IsPositiveFrame o e') {x : M}
    (h : 0 < (frameMatrix he'.isFrame v x).det) : 0 < (frameMatrix he.isFrame v x).det := by
  have h1 : frameMatrix he.isFrame v x =
      frameMatrix he'.isFrame v x * frameMatrix he.isFrame e' x := by
    refine frameMatrix_eq_of_forall_eq_sum_smul he.isFrame fun i => ?_
    refine (sum_frameMatrix_smul he'.isFrame v i x).symm.trans
      ((sum_smul_eq he.isFrame _).trans (Finset.sum_congr rfl fun j _ => ?_))
    simp [Matrix.mulVec, Matrix.mul_apply, dotProduct, mul_comm]
  rw [h1, Matrix.det_mul]
  exact mul_pos h (he.det_frameMatrix_pos he' x)

end

/-- A positive frame of three-space, scaled. -/
theorem IsPositiveFrame.comp_smul
    {e : Fin 3 → (x : EuclideanSpace ℝ (Fin 3)) → TangentSpace (𝓡 3) x}
    (he : IsPositiveFrame (Manifold.Orientation.euclidean 3) e) (c : ℝ) :
    IsPositiveFrame (Manifold.Orientation.euclidean 3) fun k x => e k (c • x) := by
  let f (k : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := e k x
  have h1 (k : Fin 3) : ContDiff ℝ ∞ (f k) :=
    contMDiff_vectorSpace_iff_contDiff.1 (contMDiffOn_univ.1 (he.isFrame.contMDiffOn k))
  have h2 (x : EuclideanSpace ℝ (Fin 3)) :
      frameMatrix isPositiveFrame_single.isFrame e x = Matrix.of fun i j => f i x j :=
    frameMatrix_eq_of_forall_eq_sum_smul isPositiveFrame_single.isFrame fun i =>
      (sum_smul_single (f i x)).symm
  have h3 := isPositiveFrame_single.sum_smul
    (R := fun x => Matrix.of fun i j => f i (c • x) j) (fun i j => ?_) fun x => ?_
  · have h4 : (fun k x => ∑ j, f k (c • x) j • EuclideanSpace.single j (1 : ℝ)) =
        fun k x => f k (c • x) := funext₂ fun k x => sum_smul_single _
    exact h4 ▸ h3
  · exact ((contDiff_piLp_apply 2).comp ((h1 i).comp (contDiff_const_smul c))).contMDiff
  · exact (isPositiveFrame_single.det_frameMatrix_pos he (c • x)).trans_eq (congrArg _ (h2 _))

/-- Numbers with `ρ² l³ = μ²` are small if `μ` is. -/
theorem eventually_forall_of_scale {ρ : ℝ} (hρ : 0 < ρ) {P : ℝ → Prop}
    (hP : ∀ᶠ l in 𝓝[>] (0 : ℝ), P l) :
    ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∀ l > 0, ρ ^ 2 * l ^ 3 = μ ^ 2 → P l := by
  obtain ⟨l₀, h0, h1⟩ := (mem_nhdsGT_iff_exists_Ioo_subset (a := (0 : ℝ))).1 hP
  have h2 : ∀ᶠ μ : ℝ in 𝓝 0, μ ^ 2 < ρ ^ 2 * l₀ ^ 3 :=
    (continuous_pow 2).continuousAt.eventually_lt continuousAt_const
      (by rw [zero_pow two_ne_zero]; exact mul_pos (pow_pos hρ 2) (pow_pos h0 3))
  filter_upwards [h2.filter_mono nhdsWithin_le_nhds] with μ hμ l hl h
  exact h1 ⟨hl, lt_of_pow_lt_pow_left₀ 3 (le_of_lt h0)
    (lt_of_mul_lt_mul_left (h ▸ hμ) (sq_nonneg ρ))⟩

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ}

/-- **Small handles at the zeros**: coordinates on a small ball, and the one-form. -/
theorem PlugField.eventually_exists_scaledChart [T2Space M] {thin : Set (S × ℝ)}
    (F : PlugField o ι a b c thin T L) {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : IsPositiveFrame o e) {w d : ℝ} (H : Handle w d) (j : Fin g ⊕ Fin g) {N : Set M}
    (hN : N ∈ 𝓝 (Sum.elim F.lower F.upper j 0)) (B : ℝ) :
    ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∀ l > 0, F.scale ^ 2 * l ^ 3 = μ ^ 2 →
      ∃ (φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) M)
        (γ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ), IsSmoothChart (𝓡 3) (𝓡 3) φ ∧
        φ.source = ball 0 B ∧ φ.target ⊆ N ∧
        (∀ p : ℂ × ℝ, φ (spacePoint p) = Sum.elim F.lower F.upper j (l * p.1, l * p.2)) ∧
        (∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) B, ∀ k, mfderiv (𝓡 3) (𝓡 3) φ p
          (EuclideanSpace.single k (1 : ℝ)) = (l * F.scale) • F.frame k (φ p)) ∧
        (∀ x ∈ φ.target, 0 < (frameMatrix he.isFrame (pushedFrame (𝓡 3) (𝓡 3) φ H.frame) x).det) ∧
        (∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) B, F.vector (F.field (φ p)) (φ p) =
          (zeroSign j / (2 * F.scale)) • mfderiv (𝓡 3) (𝓡 3) φ p !₂[p 0, p 1, -2 * p 2]) ∧
        IsSmoothForm (𝓡 3) γ ∧ (∀ x ∉ φ '' closedBall 0 H.core, γ x = 0) ∧
        (∀ x, ∀ u : Fin 3 → ℝ, u ⬝ᵥ u ≤ 1 → |γ x fun _ => ∑ k, u k • e k x| ≤ μ) ∧
        ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) B, ∀ v v' : EuclideanSpace ℝ (Fin 3),
          extDeriv (𝓡 3) (F.form + γ) (φ p)
            ![mfderiv (𝓡 3) (𝓡 3) φ p v, mfderiv (𝓡 3) (𝓡 3) φ p v'] =
              zeroSign j * μ ^ 2 * extDeriv (𝓡 3) H.form p ![v, v'] := by
  obtain ⟨φ₁, hφ₁, h1, hφ, hφe, hC, hv, hdet⟩ := F.exists_zeroChart j
  obtain ⟨K, hK⟩ := H.exists_form he F.isSmoothForm hφ₁ h1 hC
  have hs : 0 < F.scale := F.scale_pos
  have h0 : φ₁ 0 = Sum.elim F.lower F.upper j 0 := by
    have h2 : spacePoint 0 = 0 := by
      ext i
      fin_cases i <;> simp [spacePoint]
    rw [← h2, hφ]
  have hφ0 : ∀ᶠ p in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)), φ₁ p ∈ N :=
    (φ₁.continuousAt (h1 ▸ mem_ball_self one_pos)).eventually_mem (h0 ▸ hN)
  obtain ⟨r, hr, hrN⟩ := Metric.eventually_nhds_iff_ball.1 hφ0
  have hl : ∀ᶠ l in 𝓝[>] (0 : ℝ), l * B < 1 ∧ l * H.core < 1 / 2 ∧ l * B < r ∧
      K ^ 2 * l < F.scale ^ 2 := by
    have h2 (x : ℝ) {y : ℝ} (hy : 0 < y) : ∀ᶠ l in 𝓝[>] (0 : ℝ), l * x < y :=
      ((continuous_mul_const x).tendsto' 0 0 (zero_mul x)).eventually_lt_const hy
        |>.filter_mono nhdsWithin_le_nhds
    filter_upwards [h2 B one_pos, h2 H.core one_half_pos, h2 B hr, h2 (K ^ 2) (pow_pos hs 2)]
      with l h3 h4 h5 h6 using ⟨h3, h4, h5, mul_comm l _ ▸ h6⟩
  have hμ0 : ∀ᶠ μ in 𝓝[>] (0 : ℝ), 0 < μ := self_mem_nhdsWithin
  filter_upwards [eventually_forall_of_scale hs hl, hμ0] with μ hμ hμ0 l hl0 hlμ
  obtain ⟨hl1, hl2, hlr, hlK⟩ := hμ l hl0 hlμ
  obtain ⟨γ, hγ, hγ0, hγμ, hγd⟩ := hK l hl0 hl2.le
  let s : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
    (Homeomorph.smulOfNeZero l hl0.ne').toOpenPartialHomeomorph.restrOpen (ball 0 B) isOpen_ball
  have hss : IsSmoothChart (𝓡 3) (𝓡 3) s :=
    ⟨(contDiff_const_smul l).contMDiff.contMDiffOn, (contDiff_const_smul l⁻¹).contMDiff.contMDiffOn⟩
  let φ := s.trans φ₁
  have hlB (p : EuclideanSpace ℝ (Fin 3)) (hp : p ∈ ball 0 B) : ‖l • p‖ < l * B := by
    rw [norm_smul, Real.norm_of_nonneg hl0.le]
    exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hp) hl0
  have hl1' (p : EuclideanSpace ℝ (Fin 3)) (hp : p ∈ ball 0 B) : l • p ∈ ball 0 1 :=
    mem_ball_zero_iff.2 ((hlB p hp).trans hl1)
  have hφs : φ.source = ball 0 B :=
    Set.ext fun p => ⟨fun h => h.1.2, fun h => ⟨⟨trivial, h⟩, h1 ▸ hl1' p h⟩⟩
  have hd (p : EuclideanSpace ℝ (Fin 3)) (hp : p ∈ ball 0 B) (v : EuclideanSpace ℝ (Fin 3)) :
      mfderiv (𝓡 3) (𝓡 3) φ p v = l • mfderiv (𝓡 3) (𝓡 3) φ₁ (l • p) v := by
    have h2 : HasMFDerivAt (𝓡 3) (𝓡 3) (fun p : EuclideanSpace ℝ (Fin 3) => l • p) p
        (l • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) :=
      ((hasFDerivAt_id p).const_smul l).hasMFDerivAt
    have h3 := (hφ₁.mdifferentiable.mdifferentiableAt (h1 ▸ hl1' p hp)).hasMFDerivAt.comp p h2
    exact (congrArg (· v) h3.mfderiv).trans (map_smul (mfderiv (𝓡 3) (𝓡 3) φ₁ (l • p)) l v)
  refine ⟨φ, γ, hss.trans hφ₁, hφs, ?_, fun p => ?_, fun p hp k => ?_, fun x hx => ?_,
    fun p hp => ?_, hγ, fun x hx => ?_, fun x u hu => ?_, fun p hp v v' => ?_⟩
  · rw [← φ.image_source_eq_target, hφs]
    rintro _ ⟨p, hp, rfl⟩
    exact hrN _ (mem_ball_zero_iff.2 ((hlB p hp).trans hlr))
  · have h2 : l • spacePoint p = spacePoint (l * p.1, l * p.2) := by
      ext i
      fin_cases i <;> simp [spacePoint]
    exact (congrArg φ₁ h2).trans (hφ _)
  · rw [hd p hp, mul_smul]
    exact congrArg (l • ·) (hφe _ (hl1' p hp) k)
  · have hx1 : x ∈ φ₁.target := hx.1
    refine he.det_frameMatrix_pos_of_pos F.isPositiveFrame ?_
    have h2 := hdet _ (H.isPositiveFrame.comp_smul l⁻¹) x hx1
    have h3 : frameMatrix F.isFrame (pushedFrame (𝓡 3) (𝓡 3) φ H.frame) x =
        l • frameMatrix F.isFrame
          (pushedFrame (𝓡 3) (𝓡 3) φ₁ fun k x => H.frame k (l⁻¹ • x)) x := by
      ext i k
      have h4 : φ.symm x ∈ ball 0 B := hφs ▸ φ.map_target hx
      have h5 := hd _ h4 (H.frame i (φ.symm x))
      rw [show l • φ.symm x = φ₁.symm x from smul_inv_smul₀ hl0.ne' _] at h5
      exact (congrArg (F.isFrame.coeff k x) h5).trans (map_smul _ l _)
    rw [h3, Matrix.det_smul]
    exact mul_pos (pow_pos hl0 _) h2
  · have h2 : !₂[(l • p) 0, (l • p) 1, -2 * (l • p) 2] = l • !₂[p 0, p 1, -2 * p 2] := by
      ext k
      fin_cases k <;> simp [mul_left_comm]
    refine (hv _ (hl1' p hp)).trans (congrArg _ ?_)
    rw [hd p hp]
    exact (congrArg (mfderiv (𝓡 3) (𝓡 3) φ₁ (l • p)) h2).trans (map_smul _ l _)
  · refine hγ0 x fun ⟨q, hq, hqx⟩ => hx ⟨l⁻¹ • q, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hl0.le,
        inv_mul_le_iff₀ hl0]
      exact mem_closedBall_zero_iff.1 hq
    · exact (congrArg φ₁ (smul_inv_smul₀ hl0.ne' q)).trans hqx
  · refine (hγμ x u hu).trans (abs_le_of_sq_le_sq' ?_ hμ0.le).2
    calc (K * l ^ 2) ^ 2 = K ^ 2 * l * l ^ 3 := by ring
      _ ≤ F.scale ^ 2 * l ^ 3 := by gcongr
      _ = μ ^ 2 := hlμ
  · have h2 (β : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
        β ![l • x, l • y] = l ^ 2 * β ![x, y] := by
      refine Eq.trans (congrArg β ?_) ((β.toMultilinearMap.map_smul_univ (fun _ => l) ![x, y]).trans
        (by simp))
      ext1 i
      fin_cases i <;> rfl
    rw [hd p hp, hd p hp]
    refine (h2 _ _ _).trans ((congrArg (l ^ 2 * ·) (hγd p (hl1' p hp) v v')).trans ?_)
    rw [← hlμ]
    ring

end SeibergWitten.HeegaardPlug
