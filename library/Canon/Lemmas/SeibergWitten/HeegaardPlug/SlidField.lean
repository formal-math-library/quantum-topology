/-
The field of a still form that a diffeomorphism moves, in the neck of a handle.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckForm

/-!
# Moved still fields

The coordinates of the neck of a handle are orthogonal. In these coordinates we move the lines of a
still field to the side and stretch the heights. The field of the moved form depends on the volume
of the metric only, so we find it in the metric of a slide.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsStill.vector_eq`: **the moved still field.**
-/

open Complex Filter HeegaardFloer Manifold Matrix Metric Set Topology
open scoped ComplexConjugate ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B η : ℝ}

/-- The volume of a metric in coordinates in which it is sheared. -/
private theorem det_frameMatrix_eq (N G : ExactField o) (hμ : 0 < μ)
    {R : Matrix (Fin 3) (Fin 3) ℝ} {y : M} (hR1 : R.det = 1)
    {D : ℂ × ℝ → TangentSpace (𝓡 3) y}
    (hD : ∀ u, N.coord y (D u) = μ • Rᵀ *ᵥ ![u.1.re, u.1.im, u.2]) {k β : ℝ} (hk : 0 < k)
    (hG : ∀ (q : ℂ × ℝ) (u : Fin 3 → ℝ), D q = G.vector u y →
      u ⬝ᵥ u = μ ^ 2 * (((q.1.re + β * q.2) / k) ^ 2 + q.1.im ^ 2 + q.2 ^ 2)) :
    (frameMatrix N.isFrame G.frame y).det = k := by
  set Φ := frameMatrix N.isFrame G.frame y
  set B : Matrix (Fin 3) (Fin 3) ℝ := !![k, 0, 0; 0, 1, 0; -β, 0, 1] * R with hB
  have h1 : 0 < Φ.det := det_frameMatrix_pos_of_orientation_eq N.isFrame G.isFrame
    (finCongr finrank_euclideanSpace_fin.symm) y ((N.isPositiveFrame.orientation y).trans
      (G.isPositiveFrame.orientation y).symm)
  have h2 : B.det = k := by
    rw [hB, det_mul, hR1, det_fin_three]
    simp
  have h3 : Φᵀ * Φ = Bᵀ * B := by
    refine (forall_dotProduct_self_iff h1.ne' (h2 ▸ hk.ne')).1 fun u b hu => ?_
    let q : ℂ × ℝ := (⟨μ⁻¹ * (k * b 0 - β * b 2), μ⁻¹ * b 1⟩, μ⁻¹ * b 2)
    have h3 : D q = G.vector u y := by
      refine (N.coord y).injective ?_
      rw [hD, ExactField.vector, sum_smul_eq N.isFrame]
      refine Eq.trans ?_ (N.coord_vector y _).symm
      rw [hu, hB, transpose_mul, ← mulVec_mulVec, ← mulVec_smul]
      congr 1
      ext i
      fin_cases i <;> simp [q, mulVec, dotProduct, Fin.sum_univ_three, hμ.ne']
      ring
    rw [hG q u h3]
    simp [q, dotProduct, Fin.sum_univ_three]
    field_simp
    ring
  have h4 := congrArg det h3
  rw [det_mul, det_mul, det_transpose, det_transpose, h2] at h4
  exact (mul_self_inj h1.le hk.le).1 h4

/-- The two-form of a field in the frame of another one. -/
private theorem extDeriv_eq_dotProduct (N G : ExactField o) (y : M) (u v : TangentSpace (𝓡 3) y) :
    extDeriv (𝓡 3) G.form y ![u, v] =
      (fun k => extDeriv (𝓡 3) G.form y ![N.frame (k + 1) y, N.frame (k + 2) y]) ⬝ᵥ
        (N.coord y u ⨯₃ N.coord y v) := by
  have h1 := twoForm_sum_smul (E := EuclideanSpace ℝ (Fin 3)) (extDeriv (𝓡 3) G.form y)
    (fun k => N.frame k y) (N.coord y u) (N.coord y v)
  refine Eq.trans ?_ h1
  exact congrArg₂ (fun u v => extDeriv (𝓡 3) G.form y ![u, v]) (N.vector_coord y u).symm
    (N.vector_coord y v).symm

/-- The components of a field in the frame `Q`. -/
private theorem mulVec_field (N G : ExactField o) {y : M} {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : ∀ i, G.frame i y = ∑ l, Q i l • N.frame l y) : Qᵀ *ᵥ G.field y =
      Q.det • fun k => extDeriv (𝓡 3) G.form y ![N.frame (k + 1) y, N.frame (k + 2) y] := by
  set F : Fin 3 → ℝ := fun k => extDeriv (𝓡 3) G.form y ![N.frame (k + 1) y, N.frame (k + 2) y]
  have h1 (k : Fin 3) : G.field y k = F ⬝ᵥ (Q (k + 1) ⨯₃ Q (k + 2)) := by
    rw [G.field_apply, hQ, hQ]
    exact twoForm_sum_smul (E := EuclideanSpace ℝ (Fin 3)) (extDeriv (𝓡 3) G.form y)
      (fun k => N.frame k y) _ _
  ext j
  simp only [mulVec, dotProduct, h1, Fin.sum_univ_three, det_fin_three, cross_apply,
    transpose_apply, Pi.smul_apply, smul_eq_mul, cons_val_zero, cons_val_one, cons_val,
    Fin.isValue, Fin.reduceAdd, zero_add]
  fin_cases j <;> simp <;> ring

/-- The field of a two-form in orthogonal coordinates. -/
private theorem vector_field_eq (N G : ExactField o) (hμ : 0 < μ) {R : Matrix (Fin 3) (Fin 3) ℝ}
    {y : M} (hR : R * Rᵀ = 1) (hc : ∀ i, R (i + 1) ⨯₃ R (i + 2) = R i)
    {D : ℂ × ℝ → TangentSpace (𝓡 3) y}
    (hD : ∀ u, N.coord y (D u) = μ • Rᵀ *ᵥ ![u.1.re, u.1.im, u.2]) {k β : ℝ} (hk : 0 < k)
    (hGk : ∀ (q : ℂ × ℝ) (u : Fin 3 → ℝ), D q = G.vector u y →
      u ⬝ᵥ u = μ ^ 2 * (((q.1.re + β * q.2) / k) ^ 2 + q.1.im ^ 2 + q.2 ^ 2)) {σ ζ K u v : ℝ}
    {E : ℂ × ℝ → ℂ} (hG : ∀ u v, extDeriv (𝓡 3) G.form y ![D u, D v] =
      σ * μ ^ 2 * (conj (E u) * E v).im)
    (h0 : E (1, 0) = ⟨1, u⟩) (h1 : E (I, 0) = ⟨0, K⟩) (h2 : E (0, 1) = ⟨-ζ, v⟩) :
    G.vector (G.field y) y = (σ / μ) • D (k • (⟨ζ * K, -(v + ζ * u)⟩, K)) := by
  set F' : Fin 3 → ℝ := fun k => extDeriv (𝓡 3) G.form y ![N.frame (k + 1) y, N.frame (k + 2) y]
    with hF'
  set Φ := frameMatrix N.isFrame G.frame y
  have hR1 : R.det = 1 := by
    have h3 : R 0 ⬝ᵥ R 0 = 1 := (congrFun₂ hR 0 0).trans (one_apply_eq 0)
    have h4 : R = ![R 0, R 1, R 2] := by
      ext i j
      fin_cases i <;> rfl
    exact (congrArg det h4).trans ((triple_product_eq_det (R 0) (R 1) (R 2)).symm.trans
      ((congrArg (R 0 ⬝ᵥ ·) (hc 0)).trans h3))
  have h3 : Φᵀ *ᵥ G.field y = k • F' := by
    rw [← det_frameMatrix_eq N G hμ hR1 hD hk hGk]
    exact mulVec_field N G fun i => (sum_frameMatrix_smul N.isFrame G.frame i y).symm
  have h4 (i : Fin 3) (u v : ℂ × ℝ) (hu : N.coord y (D u) = μ • R (i + 1))
      (hv : N.coord y (D v) = μ • R (i + 2)) : (R *ᵥ F') i = σ * (conj (E u) * E v).im := by
    have h5 (a b : Fin 3 → ℝ) : (μ • a) ⨯₃ (μ • b) = μ ^ 2 • (a ⨯₃ b) := by simp [smul_smul, sq]
    have h6 := hG u v
    rw [extDeriv_eq_dotProduct N G, hu, hv, h5, hc, dotProduct_smul, dotProduct_comm,
      smul_eq_mul] at h6
    exact mul_left_cancel₀ (pow_pos hμ 2).ne' (h6.trans (by ring))
  have h5 (i : Fin 3) {u : ℂ × ℝ} (hu : ![u.1.re, u.1.im, u.2] = Pi.single i 1) :
      N.coord y (D u) = μ • R i := by
    rw [hD, hu, mulVec_single_one]
    rfl
  have h6 := h5 0 (u := (1, 0)) (by ext i; fin_cases i <;> simp)
  have h7 := h5 1 (u := (I, 0)) (by ext i; fin_cases i <;> simp)
  have h8 := h5 2 (u := (0, 1)) (by ext i; fin_cases i <;> simp)
  have h9 : R *ᵥ F' = σ • ![ζ * K, -(v + ζ * u), K] := by
    ext i
    fin_cases i
    · refine (h4 0 _ _ h7 h8).trans ?_
      simp [h1, h2, mul_comm]
    · refine (h4 1 _ _ h8 h6).trans ?_
      simp [h0, h2]
    · refine (h4 2 _ _ h6 h7).trans ?_
      simp [h0, h1]
  refine (N.coord y).injective ?_
  rw [map_smul, hD]
  rw [ExactField.vector, sum_smul_eq N.isFrame]
  refine (N.coord_vector y _).trans (h3.trans ?_)
  have h10 : F' = Rᵀ *ᵥ (R *ᵥ F') := by rw [mulVec_mulVec, mul_eq_one_comm.1 hR, one_mulVec]
  rw [h10, h9, mulVec_smul, smul_smul, smul_smul, div_mul_cancel₀ _ hμ.ne', mul_comm, ← smul_smul,
    ← mulVec_smul]
  congr 2
  ext i
  fin_cases i <;> simp

/-- The two-form depends on the field only. -/
private theorem extDeriv_eq_of_frame_eq {G G' : ExactField o} (hf : G'.frame = G.frame)
    (h : G'.field = G.field) (y : M) : extDeriv (𝓡 3) G'.form y = extDeriv (𝓡 3) G.form y := by
  ext v
  have h1 := G'.extDeriv_apply y (G.coord y (v 0)) (G.coord y (v 1))
  rw [hf, h, ← G.extDeriv_apply] at h1
  have h2 : ![∑ k, G.coord y (v 0) k • G.frame k y, ∑ k, G.coord y (v 1) k • G.frame k y] = v :=
    funext fun i => by
      fin_cases i
      · exact G.vector_coord y (v 0)
      · exact G.vector_coord y (v 1)
  rwa [h2] at h1

/-- **The moved still field** in the metric of a slide. -/
theorem AlignedField.IsStill.vector_eq (N : AlignedField F A H P ν ε δ μ B) {η κ m : ℝ}
    (hμ : 0 < μ) (hη : η ∈ Ioc 0 1)
    (hB : ∀ p : ℂ × ℝ, |p.1.im| ≤ 1 → p.2 ∈ Icc 0 d → ‖neckPoint w H.radius p‖ < B)
    (hN : ∀ j, ∀ p ∈ N.strip η j, p ∈ lineDomain δ μ (-δ) (N.delay j)) {x : Fin g ⊕ Fin g → ℝ}
    {G₁ G' G : ExactField o} (hG₁ : N.IsStill η x G₁)
    (hG' : G'.frame = G₁.frame ∧ G'.field = G₁.field) {j : Fin g ⊕ Fin g} {E : Slide}
    (hm : m ∈ Ioc 0 1) (hE : E.IsFlat w d) (hGE : N.HasNeckMetric j E κ G) {Θ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    {e : ℝ → ℝ} (he : ContDiff ℝ ∞ e) {k : ℝ × ℝ → ℝ} (hk : ContDiff ℝ ∞ k) (hk0 : ∀ p, m ≤ k p)
    (hΘ : ∀ (z : ℂ) (t : ℝ), t ∈ Ioo 0 d → |z.im| ≤ κ →
      Θ (N.neck j (z, t)) = N.neck j (⟨z.re + e t, k (z.re, t) * z.im⟩, t))
    (hG : pullback (𝓡 3) (𝓡 3) Θ G.form = G'.form) {s : ℝ}
    (hs : ∀ t, E.curve (s, t) = Real.smoothTransition ((t - 1) / (d - 2)) * x j + e t) {z : ℂ}
    {t : ℝ} (ht : t ∈ Ioo 0 d) (hz : |z.im| < m * min κ (η / 2))
    (h : ∀ᶠ p : ℝ × ℝ in 𝓝 (z.re - e t, t), k p * E.density s (p.1 + e p.2) p.2 *
      √(1 + deriv (fun t => Real.smoothTransition ((t - 1) / (d - 2)) * x j) p.2 ^ 2) = 1) :
    G.vector (G.field (N.neck j (z, t))) (N.neck j (z, t)) = (zeroSign j / μ) •
      mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.neck j) (z, t) (E.vector s (z, t)) := by
  let c : ℝ → ℝ := neckCurve d (x j)
  have hc : ContDiff ℝ ∞ c := contDiff_neckCurve d (x j)
  have hk1 (p : ℝ × ℝ) : 0 < k p := hm.1.trans_le (hk0 p)
  -- the lines of the moved field
  let r (q : ℂ × ℝ) : ℝ × ℝ := (q.1.re - e q.2, q.2)
  let ϑ (q : ℂ × ℝ) : ℂ × ℝ := (⟨q.1.re - e q.2, q.1.im / k (r q)⟩, q.2)
  have hr : ContDiff ℝ ∞ r := ((reCLM.contDiff.comp contDiff_fst).sub
    (he.comp contDiff_snd)).prodMk contDiff_snd
  have hϑ : ContDiff ℝ ∞ ϑ := (equivRealProdCLM.symm.contDiff.comp (((reCLM.contDiff.comp
    contDiff_fst).sub (he.comp contDiff_snd)).prodMk ((imCLM.contDiff.comp contDiff_fst).div
      (hk.comp hr) fun q => (hk1 _).ne'))).prodMk contDiff_snd
  set q₀ : ℂ × ℝ := (z, t) with hq₀
  have h0 : 0 < min κ (η / 2) := (pos_iff_pos_of_mul_pos ((abs_nonneg _).trans_lt hz)).1 hm.1
  have h1 : |(ϑ q₀).1.im| < min κ (η / 2) := by
    change |z.im / k (r q₀)| < _
    rw [abs_div, abs_of_pos (hk1 _), div_lt_iff₀' (hk1 _)]
    exact hz.trans_le (mul_le_mul_of_nonneg_right (hk0 _) h0.le)
  have h2 : |z.im| < min κ (η / 2) := hz.trans_le (mul_le_of_le_one_left h0.le hm.2)
  have hzi : |z.im| ≤ 1 := by linarith [h2.trans_le (min_le_right _ _), hη.2]
  have hUB {p : ℂ × ℝ} (hp : |p.1.im| ≤ 1) (ht : p.2 ∈ Ioo 0 d) :
      neckPoint w H.radius p ∈ ball 0 B :=
    mem_ball_zero_iff.2 (hB p hp ⟨ht.1.le, ht.2.le⟩)
  obtain ⟨R, h3, h4, h5⟩ := N.exists_coord_neck j (q := q₀) ⟨ht.1, ht.2.le⟩ hzi (hUB hzi ht)
  -- the density
  let K (p : ℝ × ℝ) : ℝ := (√(1 + deriv c p.2 ^ 2))⁻¹ / k (p.1 - e p.2, p.2)
  have hK : ContDiff ℝ ∞ K :=
    ((((contDiff_const.add ((contDiff_deriv_neckCurve d (x j)).pow 2)).sqrt
      fun t => by positivity).inv fun t => by positivity).comp contDiff_snd).div
        (hk.comp ((contDiff_fst.sub (he.comp contDiff_snd)).prodMk contDiff_snd))
          fun p => (hk1 _).ne'
  set D := fderiv ℝ K (z.re, t) with hD
  have hKD : HasFDerivAt K D (z.re, t) := (hK.differentiable (by simp) _).hasFDerivAt
  have h6 : (fun p : ℝ × ℝ => E.density s p.1 p.2) =ᶠ[𝓝 (z.re, t)] K := by
    have h6 : Continuous fun p : ℝ × ℝ => (p.1 - e p.2, p.2) :=
      (continuous_fst.sub (he.continuous.comp continuous_snd)).prodMk continuous_snd
    filter_upwards [(h6.tendsto (z.re, t)).eventually h] with p hp
    rw [sub_add_cancel] at hp
    have h7 : k (p.1 - e p.2, p.2) * E.density s p.1 p.2 * √(1 + deriv c p.2 ^ 2) = 1 := hp
    simp only [K]
    rw [eq_div_iff (hk1 _).ne']
    exact eq_inv_of_mul_eq_one_left ((congrArg (· * _) (mul_comm _ _)).trans h7)
  have h7 : deriv (fun t => E.density s z.re t) t = D (0, 1) := by
    have h7 : HasDerivAt (fun t => K (z.re, t)) (D (0, 1)) t :=
      hKD.comp_hasDerivAt t ((hasDerivAt_const t z.re).prodMk (hasDerivAt_id t))
    refine (h7.congr_of_eventuallyEq ?_).deriv
    exact (Continuous.prodMk_right z.re).continuousAt.eventually h6
  have h8 : deriv (fun x => E.density s x t) z.re = D (1, 0) := by
    have h8 : HasDerivAt (fun x => K (x, t)) (D (1, 0)) z.re :=
      HasFDerivAt.comp_hasDerivAt (f := fun x => (x, t)) z.re hKD
        ((hasDerivAt_id z.re).prodMk (hasDerivAt_const z.re t))
    refine (h8.congr_of_eventuallyEq ?_).deriv
    exact (Continuous.prodMk_left t).continuousAt.eventually h6
  have h9 : E.slope s t = deriv c t + deriv e t := by
    rw [Slide.slope, funext hs]
    exact deriv_fun_add (hc.differentiable (by simp) t) (he.differentiable (by simp) t)
  -- the two-form
  have hre : HasFDerivAt (fun q : ℂ × ℝ => q.1.re) (reCLM.comp (.fst ℝ ℂ ℝ)) q₀ :=
    reCLM.hasFDerivAt.comp q₀ hasFDerivAt_fst
  have him : HasFDerivAt (fun q : ℂ × ℝ => q.1.im) (imCLM.comp (.fst ℝ ℂ ℝ)) q₀ :=
    imCLM.hasFDerivAt.comp q₀ hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun q : ℂ × ℝ => q.2) (.snd ℝ ℂ ℝ) q₀ := hasFDerivAt_snd
  have h10 := (equivRealProdCLM.symm.hasFDerivAt.comp q₀
    (((hre.sub ((he.differentiable (by simp) t).hasDerivAt.comp_hasFDerivAt q₀ hsnd)).sub
      ((hc.differentiable (by simp) t).hasDerivAt.comp_hasFDerivAt q₀ hsnd)).prodMk
        ((hKD.comp q₀ (hre.prodMk hsnd)).mul him))).congr_of_eventuallyEq
          (f₁ := fun q => lineNumber d (x j) (ϑ q)) (.of_forall fun q => Complex.ext
            (by simp [lineNumber, ϑ, c]) (by
              simp only [lineNumber, ϑ, K, r, c, Function.comp_apply]
              simp
              ring))
  have h11 : ∀ᶠ q in 𝓝 q₀, Θ (N.neck j (ϑ q)) = N.neck j q := by
    have h11 : Continuous fun q => |(ϑ q).1.im| :=
      continuous_abs.comp (continuous_im.comp hϑ.continuous.fst)
    filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds ht,
      h11.continuousAt.eventually_lt continuousAt_const (h1.trans_le (min_le_left _ _))]
      with q hq h12
    exact (hΘ (ϑ q).1 (ϑ q).2 hq h12.le).trans (congrArg (N.neck j) (Prod.ext (Complex.ext
      (by simp [ϑ]) (mul_div_cancel₀ _ (hk1 _).ne')) rfl))
  have h12 := hG₁.extDeriv_moved (G := G) (Θ := Θ) hμ hη hN (fun y u => by
    rw [← extDeriv_eq_of_frame_eq hG'.1 hG'.2 y, ← hG,
      extDeriv_pullback_apply (.of_forall fun y => Θ.contMDiff y)
        (G.isSmoothForm.differentiableWithinAt (Θ y))]
    rfl)
    (hϑ.differentiable (by simp) q₀) ht (h1.trans_le (min_le_right _ _))
      (hUB (by linarith [h1.trans_le (min_le_right _ _), hη.2]) ht) h11 h10
  refine (vector_field_eq N.toExactField G hμ h3 h4 h5 (k := E.width (z.re, t))
    (by linarith [abs_le.1 (hE.abs_width_sub_le z.re t)])
      (hGE z t ht (h2.trans_le (min_le_left _ _))) h12 (K := K (z.re, t))
        (ζ := deriv c t + deriv e t) (u := z.im * D (1, 0)) (v := z.im * D (0, 1))
          ?_ ?_ ?_).trans ?_
  · exact Complex.ext (by simp) (by simp [hq₀])
  · exact Complex.ext (by simp) (by simpa [hq₀] using .inr (map_zero D))
  · refine Complex.ext ?_ ?_ <;> simp [hq₀]
    ring
  · refine congrArg (fun v => (zeroSign j / μ) • mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.neck j) q₀ v) ?_
    simp only [Slide.vector, hq₀, h7, h8, h9]
    rw [← h6.self_of_nhds]
    congr 3
    ring

end SeibergWitten.HeegaardPlug
