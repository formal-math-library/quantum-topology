/-
The surface of a line that slides with a given speed.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CarriedLine
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlidingSmooth

/-!
# The surface of a line that slides

A line of an exact field slides, and the field is changed as its speed demands. Then the surface of
the moving line is a holomorphic curve for the moving field, and the field has length one along it,
to second order.

## Main results

* `SeibergWitten.HeegaardPlug.IsSpeedFamily.isCurveAt`: the surface is holomorphic.
* `SeibergWitten.HeegaardPlug.IsSpeedFamily.dotProduct_self_eq_one`: the length of the field.
-/

open Complex Filter Manifold Metric Set SeibergWitten.VortexSurface Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The almost complex structure on the tangent plane of the surface of a line with the direction
`v`, which moves with the velocity `r • Z`. -/
private theorem exists_smul_add_cross_eq {v Z F : Fin 3 → ℝ} {σ : ℝ} (hσ : σ ≠ 0) (r : ℝ)
    (hF : σ • F = v + r • (Z ⨯₃ v)) (p q : ℝ) : ∃ l : ℝ, p • F + F ⨯₃ (p • r • Z + q • v) =
      (-(F ⬝ᵥ (p • r • Z + q • v))) • r • Z + l • v := by
  obtain rfl : F = σ⁻¹ • (v + r • (Z ⨯₃ v)) := by rw [← hF, inv_smul_smul₀ hσ]
  refine ⟨σ⁻¹ * (p * (1 + r ^ 2 * (Z ⬝ᵥ Z)) + q * r * (Z ⬝ᵥ v)), ?_⟩
  ext i
  fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three, Matrix.vecHead,
    Matrix.vecTail] <;> ring

variable {K : ℝ → ExactField o} {Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {Z : ℝ → M → Fin 3 → ℝ}
  {n : ℂ × ℝ → M} {a b η : ℝ} {G : ℝ → ℝ → ExactField o} {c : ℝ → ℝ}

/-- Vectors in the frames of the fields. -/
theorem IsSlidingLine.vector_eq (hK : IsSlidingLine K Θ Z n a b η) (s : ℝ) :
    (K s).vector = (K 0).vector := by
  funext u x
  simp only [ExactField.vector, hK.frame_eq s]

/-- The moved line is a line of the moved field. -/
theorem IsSlidingLine.exists_mfderiv_eq [T2Space M] (hK : IsSlidingLine K Θ Z n a b η) (s : ℝ)
    {τ : ℝ} (hτ : τ ∈ Ioo (a - η) (b + η)) : ∃ k : ℝ, k ≠ 0 ∧ mfderiv (𝓡 3) (𝓡 3) (Θ s) (n (0, τ))
      (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n (0, τ) ((0 : ℂ), (1 : ℝ))) =
        k • (K s).vector ((K s).field (Θ s (n (0, τ)))) (Θ s (n (0, τ))) := by
  obtain ⟨l, hl⟩ := hK.exists_smul_eq τ hτ
  obtain ⟨m, hm, hm'⟩ := ExactField.exists_mfderiv_vector_eq (E := K 0) (G := K s)
    (o.preserves_of_diffeomorph_family Θ hK.isIsotopy.1 hK.isIsotopy.2.1 s) (hK.pullback_form s)
    (n (0, τ))
  have h1 := (hK.dotProduct_self 0 τ hτ).1
  rw [hK.isIsotopy.2.1] at h1
  have hl0 : l ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hl
    have h2 := (K 0).coord_vector (n (0, τ)) ((K 0).field (n (0, τ)))
    rw [hl, map_zero] at h2
    refine zero_ne_one (α := ℝ) (Eq.trans ?_ h1)
    change 0 = (K 0).field (n (0, τ)) ⬝ᵥ (K 0).field (n (0, τ))
    rw [← h2, dotProduct_zero]
  refine ⟨l⁻¹ * m, mul_ne_zero (inv_ne_zero hl0) hm.ne', ?_⟩
  rw [hl, map_smul] at hm'
  rw [mul_smul, ← hm', inv_smul_smul₀ hl0]

/-- The tangent vectors of the surface of the moving line. -/
private theorem IsSlidingLine.exists_mfderiv_surface_eq [T2Space M]
    (hK : IsSlidingLine K Θ Z n a b η) (hη : 0 < η) (hc : ContDiff ℝ ∞ c) {q : ℝ × ℝ}
    (hq : q.2 ∈ Ioo (a - η) (b + η)) : let y := Θ (c q.1) (n (0, q.2))
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (fun q : ℝ × ℝ => Θ (c q.1) (n (0, q.2))) q ∧
      ∃ k : ℝ, k ≠ 0 ∧ ∀ u : ℝ × ℝ,
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (fun q : ℝ × ℝ => Θ (c q.1) (n (0, q.2))) q u =
          (K 0).vector (u.1 • deriv c q.1 • Z (c q.1) y + (u.2 * k) • (K (c q.1)).field y) y := by
  intro y
  let m (q : ℝ × ℝ) : ℝ × M := (c q.1, n (0, q.2))
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ n (0, q.2) :=
    (hK.isLocalDiffeomorphAt (0, q.2) ⟨mem_ball_self hη, hq⟩).contMDiffAt
  have h2 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (fun q : ℝ × ℝ => n (0, q.2)) q :=
    ContMDiffAt.comp (g := n) (f := fun q : ℝ × ℝ => ((0 : ℂ), q.2)) q h1
      (contDiff_const.prodMk contDiff_snd).contMDiff.contMDiffAt
  have h3 := hK.isIsotopy.1.mdifferentiableAt (x := m q) (by simp)
  obtain ⟨k, hk, e1⟩ := hK.exists_mfderiv_eq (c q.1) hq
  refine ⟨hK.isIsotopy.1.contMDiffAt.comp q
    ((hc.comp contDiff_fst).contMDiff.contMDiffAt.prodMk h2), k, hk, fun u => ?_⟩
  have h4 : HasFDerivAt (fun q : ℝ × ℝ => c q.1) (deriv c q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    ((hc.differentiable (by simp)).differentiableAt.hasDerivAt).comp_hasFDerivAt q hasFDerivAt_fst
  have h5 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 3)) m q _ :=
    h4.hasMFDerivAt.prodMk ((h1.mdifferentiableAt (by simp)).hasMFDerivAt.comp q
      ((hasFDerivAt_const (0 : ℂ) q).prodMk hasFDerivAt_snd).hasMFDerivAt)
  let D : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) (fun q : ℝ × M => Θ q.1 q.2) (m q)
  let D₁ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => Θ s (m q).2) (m q).1
  let D₂ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡 3) (𝓡 3) (Θ (m q).1) (m q).2
  let E : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n (0, q.2)
  let v (u : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 3) := (K 0).vector u y
  have h6 (t : ℝ) (u : EuclideanSpace ℝ (Fin 3)) : D (t, u) = D₁ t + D₂ u :=
    mfderiv_prod_eq_add_apply h3
  have h7 : D₁ 1 = v (Z (c q.1) y) := hK.velocity_eq _ _
  have h8 : D₂ (E (0, 1)) = k • v ((K (c q.1)).field y) := e1.trans <|
    congrArg (fun V => k • V ((K (c q.1)).field y) y) (hK.vector_eq (c q.1))
  have h9 (a b : ℝ) (u u' : Fin 3 → ℝ) : v (a • u + b • u') = a • v u + b • v u' := by
    simp only [v, ← ExactField.coord_symm_apply, map_add, map_smul]
    rfl
  have h10 : (deriv c q.1 * u.1 : ℝ) = (u.1 * deriv c q.1) • (1 : ℝ) := by
    rw [smul_eq_mul, mul_one, mul_comm]
  have h11 : E (0, u.2) = u.2 • E (0, 1) := by
    rw [← map_smul, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
  refine (congrArg (fun A => A u) (h3.hasMFDerivAt.comp q h5).mfderiv :
    _ = D (deriv c q.1 * u.1, E (0, u.2))).trans ?_
  change _ = v _
  rw [h6, h10, h11, map_smul, map_smul, h7, h8, smul_smul, smul_smul, h9]

namespace IsSpeedFamily

variable (hG : IsSpeedFamily K Θ Z n a b η G) (hK : IsSlidingLine K Θ Z n a b η)
  (hc : ContDiff ℝ ∞ c) {t₀ τ₀ : ℝ} (hτ₀ : τ₀ ∈ Ioo (a - η) (b + η))
include hG hK hc hτ₀

/-- **The surface of a line that slides** is a holomorphic curve. -/
theorem isCurveAt [T2Space M] (hη : 0 < η) {L : Set M} {r : ℝ} (hr : 0 < r)
    (hL : ∀ s > 0, s ≤ r → ∀ᶠ y in 𝓝 (n (0, τ₀)), y ∈ L ↔ ∃ τ, |τ - τ₀| < s ∧ n (0, τ) = y) :
    IsCurveAt (fun t => G (c t) (deriv c t)) {p | p.2 ∈ Θ (c p.1) '' L}
      (t₀, Θ (c t₀) (n (0, τ₀))) := by
  let y (z : ℂ) : ℝ × ℝ := (t₀ + z.re, τ₀ + z.im)
  let f (z : ℂ) : ℝ × M := ((y z).1, Θ (c (y z).1) (n (0, (y z).2)))
  have hy0 : y 0 = (t₀, τ₀) := by simp [y]
  have hyc : ContDiff ℝ ∞ y :=
    (contDiff_const.add reCLM.contDiff).prodMk (contDiff_const.add imCLM.contDiff)
  have hf0 : f 0 = (t₀, Θ (c t₀) (n (0, τ₀))) := by simp [f, hy0]
  have h0 : ∀ᶠ z in 𝓝 (0 : ℂ), (y z).2 ∈ Ioo (a - η) (b + η) :=
    hyc.continuous.snd.continuousAt.eventually (isOpen_Ioo.mem_nhds (by simpa [hy0] using hτ₀))
  -- the tangent vectors
  have h1 (z : ℂ) (hz : (y z).2 ∈ Ioo (a - η) (b + η)) : ∃ k : ℝ, k ≠ 0 ∧ ∀ w : ℂ,
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) f z w =
        ((w.re, (K 0).vector (w.re • deriv c (y z).1 • Z (c (y z).1) (f z).2 +
          (w.im * k) • (K (c (y z).1)).field (f z).2) (f z).2) : ℝ × EuclideanSpace ℝ (Fin 3)) := by
    obtain ⟨h2, k, hk, h3⟩ := hK.exists_mfderiv_surface_eq hη hc hz
    refine ⟨k, hk, fun w => ?_⟩
    have h4 : HasFDerivAt y (reCLM.prod imCLM) z :=
      (reCLM.hasFDerivAt.const_add t₀).prodMk (imCLM.hasFDerivAt.const_add τ₀)
    have h5 : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) f z _ :=
      (reCLM.hasFDerivAt.const_add t₀).hasMFDerivAt.prodMk
        ((h2.mdifferentiableAt (by simp)).hasMFDerivAt.comp z h4.hasMFDerivAt)
    let D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (fun q : ℝ × ℝ => Θ (c q.1) (n (0, q.2))) (y z)
    exact (congrArg (fun A => A w) h5.mfderiv : _ = (w.re, D (w.re, w.im))).trans
      (Prod.ext rfl (h3 (w.re, w.im)))
  rw [← hf0]
  refine isCurveAt_of_le hr ?_ ?_ ?_ fun s hs hsr => ?_
  · filter_upwards [h0] with z hz
    exact hyc.fst.contDiffAt.contMDiffAt.prodMk (ContMDiffAt.comp z
      (hK.exists_mfderiv_surface_eq hη hc hz).1 hyc.contMDiff.contMDiffAt)
  · obtain ⟨k, hk, e1⟩ := h1 0 h0.self_of_nhds
    refine (injective_iff_map_eq_zero _).2 fun (w : ℂ) hw => ?_
    have h2 := (e1 w).symm.trans hw
    have h3 : w.re = 0 := congrArg Prod.fst h2
    set v := (K (c (y 0).1)).field (f 0).2
    have h4 : (K 0).vector (w.re • deriv c (y 0).1 • Z (c (y 0).1) (f 0).2 + (w.im * k) • v)
        (f 0).2 = 0 := congrArg Prod.snd h2
    rw [← ExactField.coord_symm_apply, LinearEquiv.map_eq_zero_iff, h3, zero_smul, zero_add] at h4
    refine Complex.ext h3 ((mul_eq_zero.1 ((smul_eq_zero.1 h4).resolve_right
      fun h5 => ?_)).resolve_right hk)
    have h6 : v ⬝ᵥ v = 1 := (hK.dotProduct_self _ _ h0.self_of_nhds).1
    simp [h5] at h6
  · filter_upwards [h0] with z hz w
    obtain ⟨k, hk, e1⟩ := h1 z hz
    set N := G (c (f z).1) (deriv c (f z).1) with hN
    set v := (K (c (y z).1)).field (f z).2
    set X := Z (c (y z).1) (f z).2
    set r := deriv c (y z).1
    set u := w.re • r • X + (w.im * k) • v
    have h2 : (K 0).vector = N.vector := by
      funext u x
      simp only [ExactField.vector, hN, hG.frame_eq]
    have h3 : √(1 + (r • (X ⨯₃ v)) ⬝ᵥ (r • (X ⨯₃ v))) • N.field (f z).2 = v + r • (X ⨯₃ v) :=
      (hG.field_eq (c (y z).1) r (y z).2 hz).1
    obtain ⟨l, hl⟩ := exists_smul_add_cross_eq (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg one_pos
      (Finset.sum_nonneg fun k _ => mul_self_nonneg _))).ne' r h3 w.re (w.im * k)
    refine ⟨⟨-(N.field (f z).2 ⬝ᵥ u), l / k⟩, (e1 _).trans (Eq.trans ?_
      (congrArg (leftMul N.isFrame N.field (f z).2) (e1 w)).symm)⟩
    rw [h2]
    refine Eq.trans (Prod.ext ?_ ?_) (N.leftMul_eq _ _).symm
    · exact congrArg (fun u => -(N.field (f z).2 ⬝ᵥ u)) (N.coord_vector _ u).symm
    · refine congrArg (fun u => N.vector u (f z).2) (Eq.trans ?_ (hl.symm.trans
        (congrArg (w.re • N.field (f z).2 + N.field (f z).2 ⨯₃ ·) (N.coord_vector _ u).symm)))
      rw [div_mul_cancel₀ _ hk]
  · have h3 : Tendsto (fun q : ℝ × M => (Θ (c q.1)).symm q.2) (𝓝 (t₀, Θ (c t₀) (n (0, τ₀))))
        (𝓝 (n (0, τ₀))) := (hK.contMDiff_symm.continuous.comp
      ((hc.continuous.comp continuous_fst).prodMk continuous_snd)).tendsto' _ _ (by simp)
    have h4 : ∀ᶠ q : ℝ × M in 𝓝 (t₀, Θ (c t₀) (n (0, τ₀))), |q.1 - t₀| < s / 2 :=
      (((continuous_fst.sub continuous_const).abs).tendsto' _ 0 (by simp)).eventually
        (eventually_lt_nhds (half_pos hs))
    rw [hf0]
    filter_upwards [h3.eventually (hL s hs hsr), h3.eventually (hL (s / 2) (half_pos hs)
      (by linarith)), h4] with q h5 h6 h7
    refine (mem_image_iff_of_inverse (Θ (c q.1)).symm_apply_apply
      (Θ (c q.1)).apply_symm_apply).trans ⟨fun hq => ?_, fun ⟨z, hz, hzq⟩ => h5.2
        ⟨τ₀ + z.im, ?_, ?_⟩⟩
    · obtain ⟨t, ht, htq⟩ := h6.1 hq
      refine ⟨⟨q.1 - t₀, t - τ₀⟩, ?_, Prod.ext (by simp [f, y]) (by simp [f, y, htq])⟩
      exact (norm_le_abs_re_add_abs_im _).trans_lt ((add_lt_add h7 ht).trans_eq (add_halves s))
    · simpa using (abs_im_le_norm z).trans_lt hz
    · rw [← hzq]
      exact ((Θ _).symm_apply_apply _).symm

/-- **Along a line that slides the field has length one**, to second order. -/
theorem dotProduct_self_eq_one : let p := (t₀, Θ (c t₀) (n (0, τ₀)))
    (G (c t₀) (deriv c t₀)).field p.2 ⬝ᵥ (G (c t₀) (deriv c t₀)).field p.2 = 1 ∧
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) (fun q : ℝ × M =>
        (G (c q.1) (deriv c q.1)).field q.2 ⬝ᵥ (G (c q.1) (deriv c q.1)).field q.2) p = 0 := by
  intro p
  let h (q : ℝ × M) : ℝ :=
    (G (c q.1) (deriv c q.1)).field q.2 ⬝ᵥ (G (c q.1) (deriv c q.1)).field q.2
  let f (t : ℝ) : ℝ × M := (t, Θ (c t) (n (0, τ₀)))
  have h1 (t : ℝ) : h (f t) = 1 := by
    obtain ⟨h2, -⟩ := hG.field_eq (c t) (deriv c t) τ₀ hτ₀
    have h3 := (hK.dotProduct_self (c t) τ₀ hτ₀).1
    set v := (K (c t)).field (Θ (c t) (n (0, τ₀)))
    set x := deriv c t • (Z (c t) (Θ (c t) (n (0, τ₀))) ⨯₃ v)
    have h4 : v ⬝ᵥ x = 0 := by rw [dotProduct_smul, dot_cross_self, smul_zero]
    have h5 : 0 < 1 + x ⬝ᵥ x :=
      add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun k _ => mul_self_nonneg _)
    have h6 := congrArg (fun u => u ⬝ᵥ u) h2
    simp only [smul_dotProduct, dotProduct_smul, add_dotProduct, dotProduct_add, h3, h4,
      dotProduct_comm x v, smul_eq_mul, ← mul_assoc, Real.mul_self_sqrt h5.le] at h6
    exact mul_left_cancel₀ h5.ne' (h6.trans (by ring))
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ h := by
    have h3 := contMDiff_pi_space.1 (isSmoothFamily_field (F := fun t => G (c t) (deriv c t))
      (fun t => hG.frame_eq _ _) (hG.contMDiff_form.comp
        ((((hc.prodMk (contDiff_infty_iff_deriv.1 hc).2).contMDiff).comp contMDiff_fst).prodMk
          contMDiff_snd)))
    exact contMDiff_finsetSum fun k _ => (h3 k).mul (h3 k)
  refine ⟨h1 t₀, ?_⟩
  have h3 := (hK.isIsotopy.1.comp (hc.contMDiff.prodMk
    (contMDiff_const (c := n (0, τ₀))))).mdifferentiableAt (x := t₀) (by simp)
  have h4 := h2.mdifferentiableAt (x := p) (by simp)
  let D₁ : ℝ →L[ℝ] ℝ := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t => h (t, p.2)) t₀
  have h5 (v : ℝ × EuclideanSpace ℝ (Fin 3)) :
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) h p v = D₁ v.1 := by
    refine (mfderiv_prod_eq_add_apply h4).trans ((congrArg (D₁ v.1 + ·) ?_).trans (add_zero _))
    exact congrArg (fun A => A v.2) (hG.field_eq (c t₀) (deriv c t₀) τ₀ hτ₀).2
  have h6 : D₁ 1 = 0 := by
    have h7 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (h ∘ f) t₀ _ :=
      h4.hasMFDerivAt.comp t₀ ((hasMFDerivAt_id t₀).prodMk h3.hasMFDerivAt)
    have h8 : h ∘ f = fun _ => 1 := funext h1
    rw [h8] at h7
    exact (h5 _).symm.trans (congrArg (fun A => A (1 : ℝ))
      (h7.mfderiv.symm.trans (mfderiv_const (c := (1 : ℝ)))))
  refine ContinuousLinearMap.ext fun v => (h5 v).trans ?_
  rw [← mul_one v.1, ← smul_eq_mul, map_smul, h6, smul_zero]
  rfl

end IsSpeedFamily

end SeibergWitten.HeegaardPlug
