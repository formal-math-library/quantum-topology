/-
The covariant derivative and the curvature of a complex line of spinors in coordinates.
-/
import Canon.Lemmas.SeibergWitten.LargeField.BoxComponents
import Canon.Lemmas.SeibergWitten.LargeField.Curvature
import Canon.Lemmas.SeibergWitten.LargeField.Holomorphic
import Canon.Lemmas.SeibergWitten.LargeField.LineConnection

/-!
# Covariant derivative and curvature of a complex line of spinors

Let `v` be a unit field on a three-manifold `Y`. The spinors `α` with `v α = α n` form a complex
line bundle over `ℝ × Y`. A path of forms gives a connection there. In coordinates `Φ` and for a
unit section `q` it is `d + i A` with a one-form `A`.

## Main definition

* `SeibergWitten.LargeField.boxCovariant he u a Φ q`: the covariant derivative of a field of spinors
  in coordinates.

## Main results

* `SeibergWitten.LargeField.covariantDeriv_spinorInner`: the covariant derivative of a section.
* `SeibergWitten.LargeField.connectionCurvature_lineConnection`: the curvature.
-/

open scoped Manifold ContDiff Topology Matrix Quaternion RealInnerProductSpace
open Set Manifold FurtherProofs.MonopoleKnot EmbeddedContact

noncomputable section

namespace SeibergWitten.LargeField

section Algebra

variable {v n : Fin 3 → ℝ} {q ψ : ℍ[ℝ]}

/-- The Hermitian product in terms of the real one. -/
theorem spinorInner_eq (n : Fin 3 → ℝ) (ψ q : ℍ[ℝ]) :
    spinorInner n ψ q = ⟨⟪ψ, q⟫, ⟪ψ * imQ n, q⟫⟩ := by
  refine Complex.ext (Quaternion.inner_def _ _).symm ?_
  rw [inner_mul_imQ, ← inner_neg_right]
  simp [spinorInner, Quaternion.inner_def, spinorSMul]

/-- An element of a complex line in terms of a unit vector. -/
theorem eq_inner_smul_sub (hn : n ⬝ᵥ n = 1) (hq1 : ‖q‖ = 1) (hq : imQ v * q = q * imQ n)
    (hψ : imQ v * ψ = ψ * imQ n) : ψ = ⟪ψ, q⟫ • q - ⟪ψ * imQ n, q⟫ • (q * imQ n) := by
  have h1 := spinorSMul_spinorQuotient hn hq hψ hq1
  rw [← spinorInner_eq_spinorQuotient, spinorInner_eq] at h1
  simpa [spinorSMul, mul_sub, Quaternion.mul_coe_eq_smul] using h1.symm

/-- An operator that is skew for the scalar product. -/
theorem inner_mul_add_mul {l r : ℍ[ℝ]} (hl : l.re = 0) (hr : r.re = 0) (φ ψ : ℍ[ℝ]) :
    ⟪l * φ + φ * r, ψ⟫ = -⟪φ, l * ψ + ψ * r⟫ := by
  simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
    Quaternion.imK_add, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star, hl, hr]
  ring

end Algebra

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x)

/-- The covariant derivative of a field of spinors along a map to `ℝ × Y`. -/
def boxCovariant (a : ℝ → Y → Fin 3 → ℝ) (Φ : ℂ × ℂ → ℝ × Y) (q : ℂ × ℂ → ℍ[ℝ]) (p : ℂ × ℂ) :
    ℂ × ℂ →L[ℝ] ℍ[ℝ] :=
  fderiv ℝ q p + ∑ k, (boxComponent he Φ p (some k)).smulRight
    (leftForm he (some k) (Φ p).2 * q p + q p * rightForm he u (a (Φ p).1) (some k) (Φ p).2)

theorem lineConnection_eq_inner (a : ℝ → Y → Fin 3 → ℝ) (Φ : ℂ × ℂ → ℝ × Y) (q : ℂ × ℂ → ℍ[ℝ])
    (p x : ℂ × ℂ) : lineConnection he u a Φ q p x =
      -⟪q p * imQ (direction he u (Φ p).2), boxCovariant he u a Φ q p x⟫ := by
  rw [← inner_neg_left]
  rfl

variable {he u} {v : Y → Fin 3 → ℝ} {a : ℝ → Y → Fin 3 → ℝ} {f : ℝ → Y → ℍ[ℝ]} {Φ : ℂ × ℂ → ℝ × Y}
  {q : ℂ × ℂ → ℍ[ℝ]} {p : ℂ × ℂ}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hdir hn in
/-- **The connection is metric.** -/
theorem fderiv_inner_box (hf : IsSmoothFunctionFamily f)
    (hΦ : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) Φ p) (hq : DifferentiableAt ℝ q p)
    (x : ℂ × ℂ) : fderiv ℝ (fun q' => ⟪f (Φ q').1 (Φ q').2, q q'⟫) p x =
      ⟪∑ i, boxComponent he Φ p i x • covariantPath he u a i f (Φ p).1 (Φ p).2, q p⟫ +
        ⟪f (Φ p).1 (Φ p).2, boxCovariant he u a Φ q p x⟫ := by
  have h1 := (hasFDerivAt_comp_box he hf hΦ).inner ℝ hq.hasFDerivAt
  have h2 (k : Fin 3) := inner_mul_add_mul (leftForm_re (he := he) (some k) (Φ p).2)
    (rightForm_re hdir hn (a (Φ p).1) (some k) (Φ p).2) (f (Φ p).1 (Φ p).2) (q p)
  have h3 : ∑ i, boxComponent he Φ p i x • covariantPath he u a i f (Φ p).1 (Φ p).2 =
      ∑ i, boxComponent he Φ p i x • pathDeriv e i f (Φ p).1 (Φ p).2 +
        ∑ k, boxComponent he Φ p (some k) x • (leftForm he (some k) (Φ p).2 * f (Φ p).1 (Φ p).2 +
          f (Φ p).1 (Φ p).2 * rightForm he u (a (Φ p).1) (some k) (Φ p).2) := by
    simp only [Fintype.sum_option, covariantPath, add_assoc, smul_add _ (pathDeriv _ _ _ _ _),
      Finset.sum_add_distrib]
    simp [leftForm, rightForm]
  have h4 : ⟪∑ k, boxComponent he Φ p (some k) x •
        (leftForm he (some k) (Φ p).2 * f (Φ p).1 (Φ p).2 +
          f (Φ p).1 (Φ p).2 * rightForm he u (a (Φ p).1) (some k) (Φ p).2), q p⟫ +
      ⟪f (Φ p).1 (Φ p).2, ∑ k, boxComponent he Φ p (some k) x •
        (leftForm he (some k) (Φ p).2 * q p +
          q p * rightForm he u (a (Φ p).1) (some k) (Φ p).2)⟫ = 0 := by
    rw [sum_inner, inner_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right, h2]
    ring
  have h5 : boxCovariant he u a Φ q p x = fderiv ℝ q p x + ∑ k, boxComponent he Φ p (some k) x •
      (leftForm he (some k) (Φ p).2 * q p +
        q p * rightForm he u (a (Φ p).1) (some k) (Φ p).2) := by
    simp [boxCovariant]
  have h6 : fderiv ℝ (fun q' => ⟪f (Φ q').1 (Φ q').2, q q'⟫) p x =
      ⟪f (Φ p).1 (Φ p).2, fderiv ℝ q p x⟫ +
        ⟪∑ i, boxComponent he Φ p i x • pathDeriv e i f (Φ p).1 (Φ p).2, q p⟫ := by
    rw [h1.fderiv]
    simp
  rw [h6, h3, h5, inner_add_left, inner_add_right]
  linarith

include hdir hn in
/-- The derivative of a unit field of spinors is orthogonal to it. -/
theorem inner_boxCovariant_self (hq : DifferentiableAt ℝ q p) (hq1 : ∀ᶠ q' in 𝓝 p, ‖q q'‖ = 1)
    (x : ℂ × ℂ) : ⟪q p, boxCovariant he u a Φ q p x⟫ = 0 := by
  have h1 : ⟪q p, fderiv ℝ q p x⟫ = 0 := by
    have h2 : (fun q' => ⟪q q', q q'⟫) =ᶠ[𝓝 p] fun _ => (1 : ℝ) := by
      filter_upwards [hq1] with q' hq'
      rw [real_inner_self_eq_norm_sq, hq', one_pow]
    have h3 := DFunLike.congr_fun (h2.fderiv_eq (𝕜 := ℝ)) x
    rw [(hq.hasFDerivAt.inner ℝ hq.hasFDerivAt).fderiv] at h3
    simp [real_inner_comm] at h3
    linarith
  have h2 (k : Fin 3) : ⟪q p, leftForm he (some k) (Φ p).2 * q p +
      q p * rightForm he u (a (Φ p).1) (some k) (Φ p).2⟫ = 0 := by
    have h3 := inner_mul_add_mul (leftForm_re (he := he) (some k) (Φ p).2)
      (rightForm_re hdir hn (a (Φ p).1) (some k) (Φ p).2) (q p) (q p)
    rw [real_inner_comm] at h3
    linarith
  simp [boxCovariant, inner_add_right, inner_sum, real_inner_smul_right, h1, h2, -smul_add]

include hdir hn in
/-- **The covariant derivative** of a section of the complex line bundle, for a unit section `q`. -/
theorem covariantDeriv_spinorInner (hf : IsSmoothFunctionFamily f)
    (hfv : imQ (v (Φ p).2) * f (Φ p).1 (Φ p).2 = f (Φ p).1 (Φ p).2 * imQ (direction he u (Φ p).2))
    (hΦ : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) Φ p) (hq : DifferentiableAt ℝ q p)
    (hq1 : ∀ᶠ q' in 𝓝 p, ‖q q'‖ = 1)
    (hqv : imQ (v (Φ p).2) * q p = q p * imQ (direction he u (Φ p).2)) (x : ℂ × ℂ) :
    covariantDeriv (lineConnection he u a Φ q)
        (fun p => spinorInner (direction he u (Φ p).2) (f (Φ p).1 (Φ p).2) (q p)) p x =
      spinorInner (direction he u (Φ p).2)
        (∑ i, boxComponent he Φ p i x • covariantPath he u a i f (Φ p).1 (Φ p).2) (q p) := by
  have hfn : IsSmoothFunctionFamily fun t y => f t y * imQ (direction he u y) :=
    isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hf
      (isSmoothFunctionFamily_const (imQCLM.contMDiff.comp hdir))
  have h1 := fderiv_inner_box (a := a) hdir hn hf hΦ hq x
  have h2 := fderiv_inner_box (a := a) hdir hn hfn hΦ hq x
  simp only [covariantPath_mul_direction hdir hn _ hf, ← smul_mul_assoc, ← Finset.sum_mul] at h2
  have h3 : fderiv ℝ (fun p => spinorInner (direction he u (Φ p).2) (f (Φ p).1 (Φ p).2) (q p)) p x =
      ⟨fderiv ℝ (fun q' => ⟪f (Φ q').1 (Φ q').2, q q'⟫) p x,
        fderiv ℝ (fun q' => ⟪f (Φ q').1 (Φ q').2 * imQ (direction he u (Φ q').2), q q'⟫) p x⟩ := by
    have d1 := ((hasFDerivAt_comp_box he hf hΦ).inner ℝ hq.hasFDerivAt).differentiableAt
    have d2 := ((hasFDerivAt_comp_box he hfn hΦ).inner ℝ hq.hasFDerivAt).differentiableAt
    have d3 := Complex.equivRealProdCLM.symm.hasFDerivAt.comp p
      (d1.hasFDerivAt.prodMk d2.hasFDerivAt)
    simp only [spinorInner_eq]
    exact DFunLike.congr_fun d3.fderiv x
  have h4 := eq_inner_smul_sub (hn (Φ p).2) hq1.self_of_nhds hqv hfv
  have h5 := inner_boxCovariant_self (a := a) (Φ := Φ) hdir hn hq hq1 x
  have h6 := lineConnection_eq_inner he u a Φ q p x
  have h7 : imQ (direction he u (Φ p).2) * imQ (direction he u (Φ p).2) = -1 :=
    imQ_mul_self_of_dotProduct_self (hn _)
  set F := f (Φ p).1 (Φ p).2
  set N := imQ (direction he u (Φ p).2)
  set B := boxCovariant he u a Φ q p x
  have h8 : ⟪F, B⟫ = ⟪F * N, q p⟫ * lineConnection he u a Φ q p x := by
    conv_lhs => rw [h4]
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, h5, h6]
    ring
  have h9 : ⟪F * N, B⟫ = -(⟪F, q p⟫ * lineConnection he u a Φ q p x) := by
    conv_lhs => rw [h4]
    rw [sub_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc, h7, inner_sub_left,
      real_inner_smul_left, real_inner_smul_left, mul_neg_one, inner_neg_left, h5, h6]
    ring
  rw [covariantDeriv, h3, h1, h2, h8, h9, spinorInner_eq, spinorInner_eq]
  apply Complex.ext <;> simp <;> ring

variable {W : Set (ℂ × ℂ)}

include hn in
/-- The dependence of the connection on the path of forms. -/
theorem lineConnection_eq_add (hq1 : ‖q p‖ = 1) :
    lineConnection he u a Φ q p = lineConnection he u 0 Φ q p +
      ∑ k, (a (Φ p).1 (Φ p).2 k / 2) • boxComponent he Φ p (some k) := by
  refine ContinuousLinearMap.ext fun x => ?_
  have h1 : boxCovariant he u a Φ q p x = boxCovariant he u 0 Φ q p x -
      (∑ k, a (Φ p).1 (Φ p).2 k / 2 * boxComponent he Φ p (some k) x) •
        (q p * imQ (direction he u (Φ p).2)) := by
    simp only [boxCovariant, _root_.add_apply, _root_.sum_apply, rightForm,
      ContinuousLinearMap.smulRight_apply, Finset.sum_smul, add_sub_assoc, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [mul_sub, mul_smul_comm, Pi.zero_apply, zero_div, zero_smul, mul_zero]
    module
  have h2 : ‖q p * imQ (direction he u (Φ p).2)‖ = 1 := by
    rw [norm_mul, hq1, norm_imQ (hn _), mul_one]
  rw [_root_.add_apply, lineConnection_eq_inner, lineConnection_eq_inner, h1, inner_sub_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, h2]
  simp
  ring

include hdir hn in
/-- **The curvature of the connection in coordinates.** It is half the curvature of the path of
forms, up to a term that does not depend on the path. -/
theorem connectionCurvature_lineConnection [CompactSpace Y] [T2Space Y]
    (ha : IsSmoothFunctionFamily a) (hW : IsOpen W)
    (hΦ : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ W) (hq : ContDiffOn ℝ ∞ q W)
    (hq1 : ∀ p ∈ W, ‖q p‖ = 1) (hp : p ∈ W) (x y : ℂ × ℂ) :
    connectionCurvature (lineConnection he u a Φ q) p x y =
      connectionCurvature (lineConnection he u 0 Φ q) p x y +
        (∑ i, ∑ j, boxComponent he Φ p i x * boxComponent he Φ p j y *
          (pathCurvature he u a i j (Φ p).1 (Φ p).2 -
            pathCurvature he u 0 i j (Φ p).1 (Φ p).2)) / 2 := by
  have hΦ' : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) Φ p :=
    (hΦ.contMDiffAt (hW.mem_nhds hp)).mdifferentiableAt (by simp)
  have hak (k : Fin 3) : IsSmoothFunctionFamily fun t y => a t y k :=
    ha.clm_comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k)
  have h0 : DifferentiableAt ℝ (lineConnection he u 0 Φ q) p :=
    ((contDiffOn_lineConnection (a := 0) hdir hW hΦ hq contMDiff_const).contDiffAt
      (hW.mem_nhds hp)).differentiableAt (by simp)
  have hX (k : Fin 3) : DifferentiableAt ℝ (fun q => boxComponent he Φ q (some k)) p :=
    ((contDiffOn_boxComponent he hW hΦ (some k)).contDiffAt (hW.mem_nhds hp)).differentiableAt
      (by simp)
  have h1 (x y : ℂ × ℂ) : fderiv ℝ (lineConnection he u a Φ q) p x y =
      fderiv ℝ (lineConnection he u 0 Φ q) p x y +
        ∑ k, (a (Φ p).1 (Φ p).2 k / 2 * fderiv ℝ (fun q => boxComponent he Φ q (some k)) p x y +
          (∑ i, boxComponent he Φ p i x * pathDeriv e i (fun t y => a t y k) (Φ p).1 (Φ p).2) / 2 *
            boxComponent he Φ p (some k) y) := by
    have h2 : lineConnection he u a Φ q =ᶠ[𝓝 p] fun p => lineConnection he u 0 Φ q p +
        ∑ k, (a (Φ p).1 (Φ p).2 k * 2⁻¹) • boxComponent he Φ p (some k) :=
      Filter.eventually_of_mem (hW.mem_nhds hp) fun p hp => lineConnection_eq_add hn (hq1 p hp)
    have h3 := h0.hasFDerivAt.add (HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) =>
      ((hasFDerivAt_comp_box he (hak k) hΦ').mul_const (2⁻¹)).smul (hX k).hasFDerivAt)
    rw [(h3.congr_of_eventuallyEq h2).fderiv]
    simp [div_eq_mul_inv, mul_comm, mul_add]
  have h2 (k : Fin 3) := fderiv_boxComponent_sub he hW hΦ hp k x y
  have h3 (i : Fin 3) (y : Y) : frameDeriv e i (fun _ => (0 : ℝ)) y = 0 :=
    frameDeriv_fun_const e i 0 y
  rw [connectionCurvature, connectionCurvature, h1, h1]
  simp only [Fin.sum_univ_three, Fintype.sum_option, pathCurvature, SeibergWitten.curvature,
    pathDeriv] at h2 ⊢
  have h20 := h2 0
  have h21 := h2 1
  have h22 := h2 2
  simp [h3] at h20 h21 h22 ⊢
  linear_combination (a (Φ p).1 (Φ p).2 0 / 2) * h20 + (a (Φ p).1 (Φ p).2 1 / 2) * h21 +
    (a (Φ p).1 (Φ p).2 2 / 2) * h22

end SeibergWitten.LargeField
