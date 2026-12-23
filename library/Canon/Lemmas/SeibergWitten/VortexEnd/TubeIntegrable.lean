/-
The planes along the sheets of a holomorphic curve near an end are nearly integrable.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.TubePlane
import Canon.Lemmas.SeibergWitten.VortexSurface.PlaneDerivative
import Canon.Lemmas.SeibergWitten.VortexSurface.VectorDerivative

/-!
# The planes along the sheets are nearly integrable

The slope of the planes along the sheets of a holomorphic curve is nearly a holomorphic function on
them, up to the distance from the sheets. So the commutators of derivatives along the planes are
derivatives along the planes, up to terms of this size.

## Main results

* `SeibergWitten.VortexEnd.fderiv_along_sub`: commutators along a field of complex lines.
* `SeibergWitten.VortexEnd.IsSheets.exists_isNearlyIntegrable`: the planes along the sheets.
-/

open Complex Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField SeibergWitten.VortexLine SeibergWitten.VortexSurface Topology
open scoped ComplexConjugate ContDiff Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexEnd

/-- The derivative of the derivative along a field of planes. -/
theorem hasFDerivAt_along {F : ℂ × ℂ → ℝ} {σ b : ℂ × ℂ → ℂ} {c : ℂ × ℂ} (hF : ContDiffAt ℝ 2 F c)
    (hσ : DifferentiableAt ℝ σ c) (hb : DifferentiableAt ℝ b c) :
    DifferentiableAt ℝ (fun x => fderiv ℝ F x (b x, b x * σ x)) c ∧ ∀ x,
      fderiv ℝ (fun x => fderiv ℝ F x (b x, b x * σ x)) c x =
        fderiv ℝ (fderiv ℝ F) c x (b c, b c * σ c) +
          fderiv ℝ F c (fderiv ℝ b c x, fderiv ℝ b c x * σ c + b c * fderiv ℝ σ c x) := by
  have h1 := ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt
    one_ne_zero).hasFDerivAt.clm_apply
      (hb.hasFDerivAt.prodMk (hb.hasFDerivAt.fun_mul hσ.hasFDerivAt))
  refine ⟨h1.differentiableAt, fun x => ?_⟩
  rw [h1.fderiv]
  simp [add_comm, mul_comm]

/-- The commutator of two derivatives along a field of complex lines. -/
theorem fderiv_along_sub {F : ℂ × ℂ → ℝ} {σ b₁ b₂ : ℂ × ℂ → ℂ} {c : ℂ × ℂ}
    (hF : ContDiffAt ℝ 2 F c) (hσ : DifferentiableAt ℝ σ c) (h₁ : DifferentiableAt ℝ b₁ c)
    (h₂ : DifferentiableAt ℝ b₂ c) {γ : ℂ} (hγ : γ = fderiv ℝ b₂ c (b₁ c, b₁ c * σ c) -
      fderiv ℝ b₁ c (b₂ c, b₂ c * σ c)) :
    fderiv ℝ (fun x => fderiv ℝ F x (b₂ x, b₂ x * σ x)) c (b₁ c, b₁ c * σ c) -
      fderiv ℝ (fun x => fderiv ℝ F x (b₁ x, b₁ x * σ x)) c (b₂ c, b₂ c * σ c) =
        fderiv ℝ F c (γ, γ * σ c) + fderiv ℝ F c (0, (b₂ c * conj (b₁ c) - b₁ c * conj (b₂ c)) / 2 *
          (fderiv ℝ σ c (1, σ c) + I * fderiv ℝ σ c (I, I * σ c))) := by
  have h1 : fderiv ℝ (fderiv ℝ F) c (b₁ c, b₁ c * σ c) (b₂ c, b₂ c * σ c) =
      fderiv ℝ (fderiv ℝ F) c (b₂ c, b₂ c * σ c) (b₁ c, b₁ c * σ c) :=
    hF.isSymmSndFDerivAt (by simp) _ _
  have h2 (β : ℂ) : fderiv ℝ σ c (β, β * σ c) = β.re * fderiv ℝ σ c (1, σ c) +
      β.im * fderiv ℝ σ c (I, I * σ c) := by
    have h3 : (β, β * σ c) = β.re • ((1 : ℂ), σ c) + β.im • (I, I * σ c) := by
      refine Prod.ext ?_ ?_
      · simp
      · simp only [Prod.snd_add, Prod.smul_snd, real_smul]
        conv_lhs => rw [← re_add_im β]
        ring
    rw [h3, map_add, map_smul, map_smul, real_smul, real_smul]
  rw [(hasFDerivAt_along hF hσ h₁).2, (hasFDerivAt_along hF hσ h₂).2, h1, add_sub_add_left_eq_sub,
    ← map_sub, ← map_add]
  congr 1
  refine Prod.ext (by simp [hγ]) ?_
  simp only [Prod.snd_sub, Prod.snd_add, hγ, h2 (b₁ c), h2 (b₂ c)]
  have h3 (z : ℂ) : (z.re : ℂ) = (z + conj z) / 2 ∧ (z.im : ℂ) = -(I * (z - conj z) / 2) := by
    refine ⟨re_eq_add_conj z, ?_⟩
    rw [sub_conj, ofReal_mul, ofReal_ofNat]
    linear_combination (z.im : ℂ) * I_mul_I
  rw [(h3 (b₁ c)).1, (h3 (b₁ c)).2, (h3 (b₂ c)).1, (h3 (b₂ c)).2]
  ring

/-- Tangent vectors with given components in the flat coordinates. -/
theorem exists_endVector_eq {ς : ℝ} (hς : ς = 1 ∨ ς = -1) (ν t : ℝ) (x : ℂ × ℂ) :
    ∃ h : ℍ[ℝ], endVector ν ς t h = x ∧ ‖h‖ ≤ ‖x.1‖ + ‖x.2‖ := by
  obtain ⟨z, hz⟩ : ∃ z, z = exp (ν * t * I) * x.2 := ⟨_, rfl⟩
  have h1 : ‖exp (ν * t * I)‖ = 1 := by rw [← ofReal_mul, norm_exp_ofReal_mul_I]
  have h2 : ‖z‖ = ‖x.2‖ := by rw [hz, norm_mul, h1, one_mul]
  have h3 : (ς : ℂ) * (ς * x.1) = x.1 := by rcases hς with rfl | rfl <;> simp
  have h4 : ‖(ς * x.1 : ℂ)‖ = ‖x.1‖ := by rcases hς with rfl | rfl <;> simp
  obtain ⟨h, h5, h6, h7, h8⟩ : ∃ h : ℍ[ℝ], h.re = (ς * x.1 : ℂ).re ∧ h.imI = (ς * x.1 : ℂ).im ∧
      h.imJ = z.re ∧ h.imK = z.im := ⟨⟨(ς * x.1 : ℂ).re, (ς * x.1 : ℂ).im, z.re, z.im⟩,
        rfl, rfl, rfl, rfl⟩
  refine ⟨h, Prod.ext ?_ ?_, ?_⟩
  · rw [endVector, h5, h6]
    exact h3
  · rw [endVector, h7, h8]
    refine (congrArg (fun w : ℂ => exp (-(ν * t * I)) * w) (eta z)).trans ?_
    rw [hz, ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
  · refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have h9 (w : ℂ) : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
      rw [← normSq_eq_norm_sq, normSq_apply]
      ring
    have h10 := h9 (ς * x.1)
    have h11 := h9 z
    rw [h4, ← h5, ← h6] at h10
    rw [h2, ← h7, ← h8] at h11
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    nlinarith [mul_nonneg (norm_nonneg x.1) (norm_nonneg x.2)]

/-- The vectors of a complex line are in its plane. -/
theorem imQ_mul_eq_of_slope {w : ℂ} {h : ℍ[ℝ]}
    (hh : (⟨h.imJ, h.imK⟩ : ℂ) = w * ⟨h.re, h.imI⟩) :
    imQ ![1, 0, 0] * h = -(h * imQ (slopePlane w)) := by
  have h1 : 1 + ‖w‖ ^ 2 ≠ 0 := by positivity
  have h2 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by rw [← normSq_eq_norm_sq, normSq_apply]; ring
  have h3 := congrArg Complex.re hh
  have h4 := congrArg Complex.im hh
  simp only [mul_re, mul_im] at h3 h4
  rw [h2] at h1
  ext <;> simp [slopePlane, imQ_re, imQ_imI, imQ_imJ, imQ_imK, h3, h4, h2] <;> field_simp <;> ring

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {T : LinearTube e}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {ν ς t : ℝ} {p : ℝ × ℂ}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Functions on the product in the flat coordinates of a tube. -/
theorem exists_eq_comp_endPoint {f : ℝ → Y → W}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun p : ℝ × Y => f p.1 p.2)
    (hς : ς = 1 ∨ ς = -1) (ν t : ℝ) (hp : ‖p.2‖ < T.radius) : ∃ F : ℂ × ℂ → W,
      ContDiffAt ℝ ∞ F (endPoint ν ς t p) ∧
        ∀ q : ℝ × ℝ × ℂ, f q.1 (T q.2) = F (endPoint ν ς q.1 q.2) := by
  obtain ⟨j, hj⟩ : ∃ j : ℂ × ℂ → ℝ × ℝ × ℂ, j = fun c =>
    (ς * c.1.re, ς * c.1.im, exp ((ν * (ς * c.1.im) : ℝ) * I) * c.2) := ⟨_, rfl⟩
  have h1 (q : ℝ × ℝ × ℂ) : j (endPoint ν ς q.1 q.2) = q := by
    have h2 : ς * (ς * q.1) = q.1 ∧ ς * (ς * q.2.1) = q.2.1 := by rcases hς with rfl | rfl <;> simp
    have h3 : (ς * (⟨q.1, q.2.1⟩ : ℂ)).re = ς * q.1 ∧ (ς * (⟨q.1, q.2.1⟩ : ℂ)).im = ς * q.2.1 := by
      simp
    rw [hj, endPoint]
    simp only [h3, h2, ofReal_mul]
    rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  have h2 : ContDiff ℝ ∞ j := by
    have h3 : ContDiff ℝ ∞ fun c : ℂ × ℂ => c.1.re := reCLM.contDiff.comp contDiff_fst
    have h4 : ContDiff ℝ ∞ fun c : ℂ × ℂ => c.1.im := imCLM.contDiff.comp contDiff_fst
    rw [hj]
    exact (contDiff_const.mul h3).prodMk ((contDiff_const.mul h4).prodMk
      (((ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_const.mul h4))).mul
        contDiff_const).cexp.mul contDiff_snd))
  refine ⟨fun c => f (j c).1 (T (j c).2), ?_, fun q => by simp only [h1]⟩
  have h3 : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ T (j (endPoint ν ς t p)).2 := by
    rw [h1 (t, p)]
    exact T.contMDiffOn.contMDiffAt ((isOpen_lt continuous_snd.norm continuous_const).mem_nhds hp)
  have h4 : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (fun c => ((j c).1, T (j c).2))
      (endPoint ν ς t p) :=
    ((contDiff_fst.comp h2).contMDiff.contMDiffAt).prodMk
      (h3.comp (endPoint ν ς t p) (contDiff_snd.comp h2).contMDiff.contMDiffAt)
  exact (hf.contMDiffAt.comp (endPoint ν ς t p) h4).contDiffAt

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b₀ : Y → Fin 3 → ℝ} {τ θ S₀ : ℝ} {m : ℕ}
  {a : Fin m → ℂ → ℂ}

/-- **The planes along the sheets** are nearly integrable. -/
theorem IsSheets.exists_isNearlyIntegrable (ha : IsSheets τ θ S₀ a) (hτ : 0 < τ)
    (hT : T.IsAdapted he u v b₀) (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0)
    (hς : ς = 1 ∨ ς = -1) : ∃ K S₁ : ℝ, 0 ≤ K ∧ S₀ ≤ S₁ ∧ ∀ {ρ : ℝ} {n : ℝ → Y → Fin 3 → ℝ}
      {w : ℝ → Y → ℝ} {Ω : Set (ℝ × Y)}, 1 ≤ ρ → (∀ t y, (t, y) ∈ Ω → ∃ p, T p = y ∧
        ‖p.2‖ < T.radius ∧ S₁ < ς * t ∧ (∀ᶠ q in 𝓝 (t, p),
          n q.1 (T q.2) = tubePlane ρ (fun i b => a i (ς * b)) ν q.1 q.2) ∧
        w t (T p) = sheetDistance ρ a (endPoint ν ς t p).1 (endPoint ν ς t p).2) →
      IsNearlyIntegrable e (fun _ => v) n Ω K w := by
  have hς1 : |ς| = 1 := by rcases hς with rfl | rfl <;> simp
  obtain ⟨B₁, S₁, hS₁, h1⟩ := ha.exists_norm_sheetSlope_le hτ
  obtain ⟨B₂, S₂, hB₂, hS₂, h2⟩ := ha.exists_norm_fderiv_plane_le hτ ν hς1
  refine ⟨4 * B₂ + |B₁|, max S₁ S₂, by positivity, hS₁.trans (le_max_left _ _),
    fun {ρ n w Ω} hρ hΩ f hf t y hp j k => ?_⟩
  obtain ⟨p, rfl, hp1, hp2, hn, hw⟩ := hΩ t y hp
  rw [max_lt_iff] at hp2
  obtain ⟨c, hc⟩ : ∃ c, c = endPoint ν ς t p := ⟨_, rfl⟩
  have hre : c.1.re = ς * t := by simp [hc, endPoint]
  obtain ⟨σ, hσ⟩ : ∃ σ : ℂ × ℂ → ℂ, σ = fun q => sheetSlope ρ a q.1 q.2 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℂ × ℂ → Fin 3 → ℝ, N = fun c =>
    slopePlane (exp ((ν * (ς * c.1.im) : ℝ) * I) * (ς * sheetSlope ρ a c.1 c.2)) := ⟨_, rfl⟩
  obtain ⟨s1, -, -, -, s2, -⟩ := h1 ρ c σ hρ (by rw [hre]; exact hp2.1) hσ
  obtain ⟨n1, n2⟩ : ContDiffAt ℝ 2 N c ∧ ‖fderiv ℝ N c‖ ≤ B₂ := by
    have h3 := h2 ρ c hρ (by rw [hre]; exact hp2.2)
    rw [hN]
    exact ⟨h3.1, h3.2.1⟩
  have s3 : DifferentiableAt ℝ σ c := by
    rw [hσ]
    refine ((ha.contDiffOn_sheetSlope (by positivity)).contDiffAt ((isOpen_end S₀).mem_nhds
      ?_)).differentiableAt (by simp)
    show S₀ < c.1.re
    rw [hre]
    exact hS₁.trans_lt hp2.1
  -- the components of the units in the planes
  have ha1 : ![1, 0, 0] ⬝ᵥ ![1, 0, 0] = (1 : ℝ) := by simp [dotProduct, Fin.sum_univ_three]
  have hN1 (c : ℂ × ℂ) : N c ⬝ᵥ N c = 1 := by
    rw [hN]
    exact slopePlane_dotProduct_self _
  obtain ⟨b, hb⟩ : ∃ b : Fin 4 → ℂ × ℂ → ℂ, b = fun k c =>
    (endVector ν ς 0 (betaPart ![1, 0, 0] (N c) (unit k))).1 := ⟨_, rfl⟩
  have hb1 (k : Fin 4) : ‖b k c‖ ≤ 1 := by
    rw [hb]
    exact (norm_endVector_le hς1 _).1.trans
      ((VortexSurface.norm_betaPart_le ha1 (hN1 c) _).trans_eq (norm_unit k))
  have hb2 (k : Fin 4) : DifferentiableAt ℝ (b k) c ∧ ∀ x, ‖fderiv ℝ (b k) c x‖ ≤ B₂ * ‖x‖ := by
    obtain ⟨P, hP⟩ : ∃ P : ℍ[ℝ] →L[ℝ] ℂ, ∀ h, P h = (endVector ν ς 0 h).1 :=
      ⟨LinearMap.toContinuousLinearMap
        { toFun := fun h => (endVector ν ς 0 h).1
          map_add' := fun x y => by
            simp only [endVector, ← mul_add]
            rfl
          map_smul' := fun r x => by
            simp only [endVector, RingHom.id_apply, real_smul]
            rw [mul_left_comm]
            congr 1
            apply Complex.ext <;> simp }, fun h => rfl⟩
    have h4 := P.hasFDerivAt.comp c (((hasFDerivAt_const (unit k) c).add
      (((ContinuousLinearMap.mul ℝ ℍ[ℝ] (imQ ![1, 0, 0] * unit k)).comp imQCLM).hasFDerivAt.comp c
        (n1.differentiableAt (by simp)).hasFDerivAt)).const_smul (1 / 2 : ℝ))
    have h5 : b k = P ∘ fun c => (1 / 2 : ℝ) • (unit k + imQ ![1, 0, 0] * unit k * imQ (N c)) := by
      rw [hb]
      exact funext fun c => (hP _).symm
    have h6 := h4.congr_of_eventuallyEq (.of_forall fun c => congrFun h5 c)
    refine ⟨h6.differentiableAt, fun x => ?_⟩
    have h7 : ‖imQ (fderiv ℝ N c x)‖ ≤ 2 * (B₂ * ‖x‖) :=
      (norm_imQ_le_of_abs_le fun k => norm_le_pi_norm (fderiv ℝ N c x) k).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_of_opNorm_le _ n2 x) zero_le_two)
    have h8 : fderiv ℝ (b k) c x = P ((1 / 2 : ℝ) • (imQ ![1, 0, 0] * unit k *
        imQ (fderiv ℝ N c x))) := by
      rw [h6.fderiv]
      simp [imQCLM_apply]
    rw [h8, hP]
    refine (norm_endVector_le hς1 _).1.trans ?_
    rw [norm_smul, norm_mul, norm_mul, norm_imQ ha1, norm_unit, Real.norm_of_nonneg (by norm_num)]
    linarith
  have h3 {t' : ℝ} {p' : ℝ × ℂ} (hp' : ‖p'.2‖ < T.radius)
      (hn' : n t' (T p') = tubePlane ρ (fun i b => a i (ς * b)) ν t' p') {g : ℝ → Y → ℝ}
      {G : ℂ × ℂ → ℝ} (hg : ∀ᶠ q in 𝓝 (t', p'), g q.1 (T q.2) = G (endPoint ν ς q.1 q.2))
      (hG : DifferentiableAt ℝ G (endPoint ν ς t' p')) (k : Fin 4) :
      planeDeriv e (fun _ => v) n g k t' (T p') = fderiv ℝ G (endPoint ν ς t' p')
        (b k (endPoint ν ς t' p'), b k (endPoint ν ς t' p') * σ (endPoint ν ς t' p')) := by
    have h4 : N (endPoint ν ς t' p') = tubePlane ρ (fun i b => a i (ς * b)) ν t' p' := by
      rw [hN, tubePlane_eq hς]
    rw [planeDeriv, pathDeriv_tube_eq he hν hp' hg hG, hT.field_eq _ hp', hn',
      endVector_eq_of_tubePlane (imQ_mul_betaPart ha1 (h4 ▸ hN1 _)), hb, hσ, ← h4]
    rfl
  obtain ⟨F, hF1, hF2⟩ := exists_eq_comp_endPoint hf hς ν t hp1
  rw [← hc] at hF1
  have hF3 : ContDiffAt ℝ 2 F c := contDiffAt_infty.1 hF1 2
  have h4 (h : ℍ[ℝ]) : VortexSurface.pathDeriv e f t (T p) h =
      fderiv ℝ F c (endVector ν ς p.1 h) := by
    rw [pathDeriv_tube_eq he hν hp1 (.of_forall hF2) (by
      rw [← hc]
      exact hF1.differentiableAt (by simp)), hc]
  have h5 (k : Fin 4) : ∀ᶠ q in 𝓝 (t, p), planeDeriv e (fun _ => v) n f k q.1 (T q.2) =
      (fun x => fderiv ℝ F x (b k x, b k x * σ x)) (endPoint ν ς q.1 q.2) := by
    have h6 : ∀ᶠ x in 𝓝 (endPoint ν ς t p), DifferentiableAt ℝ F x := by
      rw [← hc]
      exact (hF3.eventually (by simp)).mono fun x hx => hx.differentiableAt (by simp)
    filter_upwards [hn, (fderiv_comp_endPoint (N := id)
      differentiableAt_id).1.continuousAt.eventually h6, (isOpen_lt
        (continuous_snd.snd.norm (E := ℂ)) continuous_const).mem_nhds hp1] with q q1 q2 q3
    exact h3 q3 q1 (.of_forall hF2) q2 k
  have h6 (j k : Fin 4) := h3 hp1 hn.self_of_nhds (h5 k)
    (hc ▸ (hasFDerivAt_along hF3 s3 (hb2 k).1).1) j
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = fderiv ℝ (b k) c (b j c, b j c * σ c) -
    fderiv ℝ (b j) c (b k c, b k c * σ c) := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = (b k c * conj (b j c) - b j c * conj (b k c)) / 2 *
    (fderiv ℝ σ c (1, σ c) + I * fderiv ℝ σ c (I, I * σ c)) := ⟨_, rfl⟩
  rw [h6, h6, ← hc, fderiv_along_sub hF3 s3 (hb2 j).1 (hb2 k).1 hγ, ← hz]
  have h7 (j k : Fin 4) : ‖fderiv ℝ (b k) c (b j c, b j c * σ c)‖ ≤ B₂ := by
    refine ((hb2 k).2 _).trans (mul_le_of_le_one_right hB₂ (max_le (hb1 j) ?_))
    rw [norm_mul]
    exact mul_le_one₀ (hb1 j) (norm_nonneg _) s1
  have h8 : ‖γ‖ ≤ 2 * B₂ := by
    rw [hγ]
    exact (norm_sub_le _ _).trans ((add_le_add (h7 _ _) (h7 _ _)).trans_eq (by ring))
  have h9 : ‖z‖ ≤ |B₁| * |w t (T p)| := by
    have h10 (j k : Fin 4) : ‖b k c * conj (b j c)‖ ≤ 1 := by
      rw [norm_mul, norm_conj]
      exact mul_le_one₀ (hb1 k) (norm_nonneg _) (hb1 j)
    have h11 : ‖(b k c * conj (b j c) - b j c * conj (b k c)) / 2‖ ≤ 1 := by
      rw [norm_div, Complex.norm_two, div_le_one two_pos]
      exact (norm_sub_le _ _).trans ((add_le_add (h10 _ _) (h10 _ _)).trans_eq (by norm_num))
    rw [hz, norm_mul, hw, ← hc, ← abs_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h11).trans (s2.trans (le_abs_self _))
  have h10 (q : ℍ[ℝ]) (x : Fin 4 → ℝ) : |∑ l, ⟪unit l, q⟫ * x l| ≤ ‖q‖ * ∑ l, |x l| := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ((abs_real_inner_le_norm _ _).trans_eq
      (by rw [norm_unit, one_mul])) (abs_nonneg _)
  obtain ⟨h, hh1, hh2⟩ := exists_endVector_eq hς ν p.1 (γ, γ * σ c)
  obtain ⟨h', hh3, hh4⟩ := exists_endVector_eq hς ν p.1 (0, z)
  rw [← hh1, ← hh3, ← h4, ← h4]
  have h11 : betaPart (v (T p)) (n t (T p)) h = h := by
    obtain ⟨i1, i2⟩ := Prod.ext_iff.1 hh1
    have i3 : (⟨h.imJ, h.imK⟩ : ℂ) = exp ((ν * (ς * c.1.im) : ℝ) * I) * (ς * σ c) *
        ⟨h.re, h.imI⟩ := by
      have i4 : ς * c.1.im = p.1 := by rcases hς with rfl | rfl <;> simp [hc, endPoint]
      have i5 := congrArg (fun x => exp (ν * p.1 * I) * x) i2
      simp only [endVector] at i1 i5
      rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul, ← i1] at i5
      rw [i5, i4, ofReal_mul]
      ring
    have i6 := imQ_mul_eq_of_slope i3
    have i7 : n t (T p) = slopePlane (exp ((ν * (ς * c.1.im) : ℝ) * I) * (ς * σ c)) := by
      rw [hn.self_of_nhds, tubePlane_eq hς, ← hc, hσ]
    rw [hT.field_eq _ hp1, i7, betaPart, i6, neg_mul, mul_assoc,
      imQ_mul_self_of_dotProduct_self (slopePlane_dotProduct_self _), mul_neg_one, neg_neg,
      ← two_smul ℝ h, smul_smul]
    norm_num
  have h12 := pathDeriv_betaPart_eq_sum (e := e) f (fun _ => v) n t (T p) h
  simp only [h11] at h12
  have h13 : ‖(γ * σ c : ℂ)‖ ≤ 2 * B₂ := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) s1).trans h8
  have hS1 : 0 ≤ ∑ l, |planeDeriv e (fun _ => v) n f l t (T p)| := by positivity
  have hS2 : 0 ≤ |w t (T p)| * ∑ l, |VortexSurface.pathDeriv e f t (T p) (unit l)| := by positivity
  rw [h12, pathDeriv_eq_sum f t (T p) h', Finset.sum_add_distrib, mul_add]
  simp only [abs_mul, ← Finset.mul_sum]
  refine (abs_add_le _ _).trans (add_le_add ((h10 h _).trans ?_) ((h10 h' _).trans ?_))
  · refine mul_le_mul_of_nonneg_right ?_ hS1
    simp only at hh2
    linarith [abs_nonneg B₁]
  · simp only [norm_zero, zero_add] at hh4
    refine (mul_le_mul_of_nonneg_right (hh4.trans h9) (by positivity)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hS2

end SeibergWitten.VortexEnd
