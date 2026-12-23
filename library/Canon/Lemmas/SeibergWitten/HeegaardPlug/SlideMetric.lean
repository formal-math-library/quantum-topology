/-
The metrics between that of an aligned field and that of a turned one.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FrameMetric
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LinePlane
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Slide
import Canon.Lemmas.SeibergWitten.RestrictedPerturbationsOrientation

/-!
# The metric of a slide

The neck of an aligned field is flat, and a diffeomorphism that turns the neck shears this metric.
The metrics between the two are those of slides.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.dotProduct_self_eq_of_mfderiv_neck`: the neck is flat.
* `SeibergWitten.HeegaardPlug.AlignedField.hasNeckMetric_of_mul_self_eq`: **the metrics between.**
-/

open Complex Filter HeegaardFloer Manifold Matrix Metric Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

section Lengths

variable {e f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {x : M}

/-- **Lengths in a metric between two**, if one of them is flat in the coordinates `L`, and the
other one is flat after the shear `σ`. -/
theorem dotProduct_self_eq_of_mul_self_eq
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {μ σ l : ℝ} (hμ : 0 < μ)
    {L : ℂ × ℝ →ₗ[ℝ] TangentSpace (𝓡 3) x}
    (h₁ : ∀ q a, L q = ∑ i, a i • e i x →
      a ⬝ᵥ a = μ ^ 2 * (q.1.re ^ 2 + q.1.im ^ 2 + q.2 ^ 2))
    (h₂ : ∀ q a, L q = ∑ i, a i • f i x →
      a ⬝ᵥ a = μ ^ 2 * ((q.1.re + σ * q.2) ^ 2 + q.1.im ^ 2 + q.2 ^ 2))
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q.PosDef)
    (hQ' : Q * Q = 1 + l • ((frameMatrix he f x)ᵀ * frameMatrix he f x - 1)) {q : ℂ × ℝ}
    {u : Fin 3 → ℝ} (hu : L q = ∑ i, u i • ∑ j, Q i j • e j x) :
    u ⬝ᵥ u = μ ^ 2 * (((q.1.re + l * σ * q.2) / √(1 + l * (1 - l) * σ ^ 2)) ^ 2 + q.1.im ^ 2 +
      q.2 ^ 2) := by
  have hdet (A : Matrix (Fin 3) (Fin 3) ℝ) (h : ∀ v, v ᵥ* A = 0 → v ⬝ᵥ v = 0) : A.det ≠ 0 :=
    fun h0 => by
      obtain ⟨v, hv, h'⟩ := exists_vecMul_eq_zero_iff.2 h0
      exact hv (dotProduct_self_eq_zero.1 (h v h'))
  let D (c : Fin 3 → ℝ) : ℂ × ℝ := (⟨c 0, c 1⟩, c 2)
  let p (i : Fin 3) : TangentSpace (𝓡 3) x := μ⁻¹ • L (D (Pi.single i 1))
  let P : Matrix (Fin 3) (Fin 3) ℝ := frameMatrix he (fun i _ => p i) x
  -- the coordinates of `L`
  have hD (c a : Fin 3 → ℝ) (h : Pᵀ *ᵥ c = a) : L (D (μ⁻¹ • c)) = ∑ i, a i • e i x := by
    refine Eq.trans ?_ ((sum_smul_eq he (f := fun i _ => p i) c).trans (h ▸ rfl))
    have h : D (μ⁻¹ • c) = ∑ i, (μ⁻¹ * c i) • D (Pi.single i 1) := by
      refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [D, Fin.sum_univ_three]
    rw [h, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, mul_comm, mul_smul]
  have hP0 : P.det ≠ 0 := hdet P fun v h => by
    have h' := h₁ _ 0 (hD v 0 (by rw [mulVec_transpose, h]))
    simp only [D, dotProduct_zero, Pi.smul_apply, smul_eq_mul] at h'
    simp only [dotProduct, Fin.sum_univ_three]
    field_simp at h'
    linarith
  have hP1 : Pᵀ * P = 1 := by
    have h := (forall_dotProduct_self_iff hP0 (B := 1) (by simp)).1 fun a b hab => by
      rw [transpose_one, one_mulVec] at hab
      rw [h₁ _ b (hD a b hab)]
      simp only [D, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
      field_simp
    rw [h, transpose_one, one_mul]
  -- the second metric
  let R : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0; -σ, 0, 1]
  have hR : (R * P)ᵀ * (R * P) = (frameMatrix he f x)ᵀ * frameMatrix he f x := by
    refine (forall_dotProduct_self_iff ?_ (hdet _ fun v h => ?_)).1 fun a b hab => ?_
    · rw [det_mul]
      exact mul_ne_zero (by simp [R, det_fin_three]) hP0
    · rw [h₂ 0 v]
      · simp
      · rw [sum_smul_eq he, mulVec_transpose, h]
        simp
    · rw [transpose_mul, ← mulVec_mulVec] at hab
      rw [h₂ _ b ((hD _ _ hab).trans (sum_smul_eq he b).symm)]
      simp [D, R, dotProduct, mulVec, Fin.sum_univ_three]
      field_simp
      ring
  -- the metric between
  have hk : 0 < 1 + l * (1 - l) * σ ^ 2 := by
    have h : Q * Q = Pᵀ * (1 + l • (Rᵀ * R - 1)) * P := by
      rw [hQ', ← hR, transpose_mul]
      simp only [add_mul, sub_mul, smul_mul_assoc, mul_add, mul_sub, mul_smul_comm, mul_one, hP1,
        Matrix.mul_assoc]
    have h' := congrArg det h
    rw [det_mul, det_mul_right_comm, det_mul, hP1, det_one, one_mul] at h'
    have h'' : (1 + l • (Rᵀ * R - 1)).det = 1 + l * (1 - l) * σ ^ 2 := by
      simp [R, det_fin_three, mul_apply, Fin.sum_univ_three, one_apply]
      ring
    rw [← h'', ← h']
    exact mul_pos hQ.det_pos hQ.det_pos
  set k := √(1 + l * (1 - l) * σ ^ 2)
  have hk' : k ^ 2 = 1 + l * (1 - l) * σ ^ 2 := Real.sq_sqrt hk.le
  let T : Matrix (Fin 3) (Fin 3) ℝ := !![k, 0, 0; 0, 1, 0; -(l * σ), 0, 1]
  have hT : Tᵀ * T = 1 + l • (Rᵀ * R - 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [T, R, mul_apply, Fin.sum_univ_three, one_apply]
    linear_combination hk'
  have hTP : (T * P)ᵀ * (T * P) = Qᵀ * Q := by
    rw [show Qᵀ = Q by simpa using hQ.isHermitian.eq, hQ', ← hR, transpose_mul, transpose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc Tᵀ, hT, Matrix.mul_assoc Pᵀ Rᵀ, ← Matrix.mul_assoc Rᵀ]
    simp only [add_mul, sub_mul, smul_mul_assoc, mul_add, mul_sub, mul_smul_comm, one_mul, hP1]
  let a : Fin 3 → ℝ := μ • ![(q.1.re + l * σ * q.2) / k, q.1.im, q.2]
  have hk0 : k ≠ 0 := (Real.sqrt_pos.2 hk).ne'
  have ha : (T * P)ᵀ *ᵥ a = Qᵀ *ᵥ u := by
    have h₃ : D (μ⁻¹ • (Tᵀ *ᵥ a)) = q := by
      refine Prod.ext (Complex.ext ?_ ?_) ?_
      · simp [D, T, a, mulVec, dotProduct, Fin.sum_univ_three]
        field_simp
        ring
      · simp [D, T, a, mulVec, dotProduct, Fin.sum_univ_three, hμ.ne']
      · simp [D, T, a, mulVec, dotProduct, Fin.sum_univ_three, hμ.ne']
    have h₄ : frameMatrix he (fun i x => ∑ j, Q i j • e j x) x = Q :=
      frameMatrix_eq_of_forall_eq_sum_smul he fun _ => rfl
    have h₅ := (hD _ _ rfl).symm.trans ((congrArg L h₃).trans (hu.trans (sum_smul_eq he
      (f := fun i x => ∑ j, Q i j • e j x) u)))
    rw [h₄] at h₅
    have h₆ (c : Fin 3 → ℝ) := (he.toBasisAt (mem_univ x)).repr_sum_self c
    simp only [IsLocalFrameOn.toBasisAt_coe] at h₆
    rw [transpose_mul, ← mulVec_mulVec, ← h₆ (Pᵀ *ᵥ _), h₅, h₆]
  rw [← (forall_dotProduct_self_iff (by
    rw [det_mul]
    exact mul_ne_zero (by simp [T, det_fin_three, hk0]) hP0) hQ.det_pos.ne').2 hTP a u ha]
  simp [a, dotProduct, Fin.sum_univ_three]
  ring

end Lengths

variable [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M}
  {ι : S → M} {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)}
  {T L w d : ℝ} {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

namespace AlignedField

variable (N : AlignedField F A H P ν ε δ μ B) {j : Fin g ⊕ Fin g}

/-- The derivative of the coordinates of a neck. -/
private theorem hasMFDerivAt_neck {p : ℂ × ℝ} (hp : |p.1.im| ≤ 1) (ht : p.2 ∈ Ioc 0 d)
    (hB : ‖neckPoint w H.radius p‖ < B) : HasMFDerivAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.neck j) p
      ((mfderiv (𝓡 3) (𝓡 3) (N.handle j) (neckPoint w H.radius p)).comp
        (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (neckPoint w H.radius) p)) := by
  have h1 := H.isLineMap p.1 p.2 ht.1 (by rwa [H.stretch_eq_one _ ht.2, one_pow])
  have h2 := (N.isScaled j).isSmoothChart.contMDiffOn.contMDiffAt
    ((N.handle j).open_source.mem_nhds ((N.isScaled j).source_eq ▸ mem_ball_zero_iff.2 hB))
  exact HasMFDerivAt.comp p (h2.mdifferentiableAt (by simp)).hasMFDerivAt
    (h1.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt

/-- **The neck of an aligned field is flat.** -/
theorem dotProduct_self_eq_of_mfderiv_neck {p : ℂ × ℝ} (hp : |p.1.im| ≤ 1) (ht : p.2 ∈ Ioc 0 d)
    (hB : ‖neckPoint w H.radius p‖ < B) {q : ℂ × ℝ} {u : Fin 3 → ℝ}
    (h : mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.neck j) p q = N.vector u (N.neck j p)) :
    u ⬝ᵥ u = μ ^ 2 * (q.1.re ^ 2 + q.1.im ^ 2 + q.2 ^ 2) := by
  have hB' := mem_ball_zero_iff.2 hB
  have h1 := H.stretch_eq_one _ ht.2
  have h2 := H.isLineMap p.1 p.2 ht.1 (by rwa [h1, one_pow])
  set v := H.coord (neckPoint w H.radius p)
    (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (neckPoint w H.radius) p q)
  have h3 : v ⬝ᵥ v = q.1.re ^ 2 + q.1.im ^ 2 + q.2 ^ 2 := by
    rw [h2.dotProduct_coord (.inl rfl) (by simp [h1]) q]
    simp [turnSq, quarterTurn, h1]
    ring
  have h4 : u = μ • v := by
    refine (N.coord_vector _ _).symm.trans ((congrArg (N.coord _) (h.symm.trans ?_)).trans
      (N.coord_vector _ _))
    rw [(N.hasMFDerivAt_neck hp ht hB).mfderiv]
    refine (congrArg (mfderiv (𝓡 3) (𝓡 3) (N.handle j) (neckPoint w H.radius p))
      (H.vector_coord _ _).symm).trans ?_
    simp only [ExactField.vector, map_sum, map_smul, (N.isScaled j).mfderiv_frame _ hB',
      Pi.smul_apply, smul_eq_mul, mul_comm μ, mul_smul]
    rfl
  rw [h4, smul_dotProduct, dotProduct_smul, h3]
  simp only [smul_eq_mul]
  ring

/-- **Metrics between that of the aligned field and a turned one** are those of slides. -/
theorem hasNeckMetric_of_mul_self_eq {κ : ℝ} (hμ : 0 < μ)
    (hB : ∀ p : ℂ × ℝ, |p.1.im| ≤ 1 → p.2 ∈ Icc 0 d → ‖neckPoint w H.radius p‖ < B)
    (hκ : κ ∈ Ioc 0 1) {W : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hW : ∀ (z : ℂ) (t : ℝ), t ∈ Ioo 0 d → |z.im| ≤ κ →
      W (N.neck j (z, t)) = N.neck j (z + (w * (1 - χ t) : ℝ), t))
    {f : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    (hf : ∀ y k, mfderiv (𝓡 3) (𝓡 3) W y (f k y) = N.frame k (W y)) {θ : ℝ × ℝ → ℝ}
    {Q : M → Matrix (Fin 3) (Fin 3) ℝ} {G : ExactField o}
    (hGQ : ∀ i y, G.frame i y = ∑ l, Q y i l • N.frame l y)
    (hQ : ∀ (z : ℂ) (t : ℝ), t ∈ Ioo 0 d → |z.im| ≤ κ → let y := N.neck j (z, t)
      (Q y).PosDef ∧ Q y * Q y = 1 + θ (z.re, t) •
        ((frameMatrix N.isFrame f y)ᵀ * frameMatrix N.isFrame f y - 1)) {E : Slide}
    (hE : ∀ x t, let l := θ (x, t); let s := -(w * deriv χ t)
      E.shear (x, t) = l * s ∧ E.width (x, t) = √(1 + l * (1 - l) * s ^ 2)) :
    N.HasNeckMetric j E κ G := by
  intro z t ht hz q u hu
  obtain ⟨hQ1, hQ2⟩ := hQ z t ht hz.le
  set y := N.neck j (z, t)
  have hzt : |z.im| ≤ 1 := hz.le.trans hκ.2
  rw [(hE _ _).1, (hE _ _).2]
  refine dotProduct_self_eq_of_mul_self_eq N.isFrame (f := f) (x := y) hμ
    (L := (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.neck j) (z, t)).toLinearMap) (fun q a h =>
      N.dotProduct_self_eq_of_mfderiv_neck (p := (z, t)) hzt ⟨ht.1, ht.2.le⟩
        (hB _ hzt ⟨ht.1.le, ht.2.le⟩) h) (fun q a h => ?_) hQ1 hQ2 ?_
  · let Φ (p : ℂ × ℝ) : ℂ × ℝ := (p.1 + (w * (1 - χ p.2) : ℝ), p.2)
    let D : ℂ × ℝ →L[ℝ] ℂ × ℝ :=
      (.fst ℝ ℂ ℝ + ofRealCLM.comp (-(w * deriv χ t) • .snd ℝ ℂ ℝ)).prod (.snd ℝ ℂ ℝ)
    have hΦ : HasFDerivAt Φ D (z, t) := by
      have h1 : HasFDerivAt (fun p : ℂ × ℝ => w * (1 - χ p.2)) (-(w * deriv χ t) • .snd ℝ ℂ ℝ)
          (z, t) := by
        have h1 := ((hχ.differentiable (by simp) t).hasDerivAt.const_sub 1).const_mul w
        rw [mul_neg] at h1
        have h2 := h1.comp_hasFDerivAt (z, t) (hasFDerivAt_snd (𝕜 := ℝ) (p := (z, t)))
        exact h2
      exact (hasFDerivAt_fst.add (ofRealCLM.hasFDerivAt.comp _ h1)).prodMk hasFDerivAt_snd
    have ht' : t ∈ Ioc 0 d := ⟨ht.1, ht.2.le⟩
    have hΦz : |(Φ (z, t)).1.im| ≤ 1 := by simpa [Φ] using hzt
    have hΦB := hB (Φ (z, t)) hΦz ⟨ht.1.le, ht.2.le⟩
    have h1 : HasMFDerivAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.neck j ∘ Φ) (z, t)
        ((mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.neck j) (Φ (z, t))).comp D) :=
      HasMFDerivAt.comp (z, t)
        (N.hasMFDerivAt_neck hΦz ht' hΦB).mdifferentiableAt.hasMFDerivAt hΦ.hasMFDerivAt
    have h2 : HasMFDerivAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (W ∘ N.neck j) (z, t)
        ((mfderiv (𝓡 3) (𝓡 3) W y).comp (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.neck j) (z, t))) :=
      HasMFDerivAt.comp (z, t) (W.contMDiff.mdifferentiable (by simp) y).hasMFDerivAt
        (N.hasMFDerivAt_neck (p := (z, t)) hzt ht'
          (hB _ hzt ⟨ht.1.le, ht.2.le⟩)).mdifferentiableAt.hasMFDerivAt
    have h3 : W ∘ N.neck j =ᶠ[𝓝 (z, t)] N.neck j ∘ Φ := by
      have h3 : {p : ℂ × ℝ | |p.1.im| < κ} ∩ {p | p.2 ∈ Ioo 0 d} ∈ 𝓝 (z, t) :=
        ((isOpen_lt (by fun_prop) continuous_const).inter
          (isOpen_Ioo.preimage continuous_snd)).mem_nhds ⟨hz, ht⟩
      filter_upwards [h3] with p hp
      exact hW p.1 p.2 hp.2 hp.1.le
    have h4 := congrArg (fun B : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => B q)
      (hasMFDerivAt_unique h2 (h1.congr_of_eventuallyEq h3))
    rw [N.dotProduct_self_eq_of_mfderiv_neck hΦz ht' hΦB (q := D q) (u := a)]
    · simp [D]
    · refine h4.symm.trans ((congrArg (mfderiv (𝓡 3) (𝓡 3) W y) h).trans ?_)
      rw [map_sum]
      refine (Finset.sum_congr rfl fun i _ => (map_smul _ _ _).trans
        (congrArg (a i • ·) (hf y i))).trans ?_
      exact congrArg (fun x => (N.vector a x : EuclideanSpace ℝ (Fin 3))) (hW z t ht hz.le)
  · exact hu.trans (Finset.sum_congr rfl fun i _ => by rw [hGQ])

end AlignedField

end SeibergWitten.HeegaardPlug
