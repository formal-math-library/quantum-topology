/-
The complex line bundle of a path of spinors in coordinates.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.SectionChange
import Canon.Lemmas.EmbeddedContact.WeightedCurve.BoxDeriv
import Canon.Lemmas.SeibergWitten.LargeField.Phase
import Canon.Lemmas.SeibergWitten.LargeField.SmoothNorm
import Canon.Lemmas.SeibergWitten.LargeField.WindingForm

/-!
# The line bundle of a path of spinors in coordinates

Let `v` be a unit field on a three-manifold `Y`. The spinors `α` with `v α = α n` are a complex line
bundle with a connection over `ℝ × Y`. In coordinates and for a unit section `q` the part `α` of a
path is a smooth complex function, and the connection is a smooth one-form. They are natural, and
the two-form of the zeros does not depend on `q`.

## Main results

* `SeibergWitten.LargeField.contDiffOn_lineCoordinate`,
  `SeibergWitten.LargeField.contDiffOn_lineConnection`: smoothness.
* `SeibergWitten.LargeField.lineConnection_comp`: other coordinates.
* `SeibergWitten.LargeField.windingForm_line_eq`: another unit section.
-/

open scoped ContDiff Manifold Quaternion RealInnerProductSpace ComplexConjugate Topology
open Set Manifold FurtherProofs.MonopoleKnot EmbeddedContact

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v : Y → Fin 3 → ℝ} {z : ℝ → MonopoleFloer.Field Y}
  {a : ℝ → Y → Fin 3 → ℝ} {Φ : ℂ × ℂ → ℝ × Y} {q : ℂ × ℂ → ℍ[ℝ]} {W : Set (ℂ × ℂ)} {p : ℂ × ℂ}

/-- The connection in terms of the frame. -/
theorem lineConnection_apply (x : ℂ × ℂ) : lineConnection he u a Φ q p x =
    ⟪-(q p * imQ (direction he u (Φ p).2)), fderiv ℝ q p x +
      ((∑ k, (he.toBasisAt (mem_univ (Φ p).2)).equivFun (boxDeriv Φ p x).2 k •
        leftForm he (some k) (Φ p).2) * q p +
      q p * ∑ k, (he.toBasisAt (mem_univ (Φ p).2)).equivFun (boxDeriv Φ p x).2 k •
        rightForm he u (a (Φ p).1) (some k) (Φ p).2)⟫ := by
  refine congrArg (inner ℝ _) ((add_apply _ _ _).trans (congrArg (fderiv ℝ q p x + ·) ?_))
  simp only [sum_apply, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    ← Finset.sum_add_distrib, ← smul_add]
  rfl

/-- The connection in other coordinates. -/
theorem lineConnection_comp {Ψ : ℂ × ℂ → ℂ × ℂ}
    (hΦ : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) 1 Φ (Ψ p)) (hΨ : DifferentiableAt ℝ Ψ p)
    (hq : DifferentiableAt ℝ q (Ψ p)) :
    lineConnection he u a (fun p => Φ (Ψ p)) (fun p => q (Ψ p)) p =
      (lineConnection he u a Φ q (Ψ p)).comp (fderiv ℝ Ψ p) := by
  have h1 : fderiv ℝ (fun p => q (Ψ p)) p = (fderiv ℝ q (Ψ p)).comp (fderiv ℝ Ψ p) :=
    fderiv_comp p hq hΨ
  refine ContinuousLinearMap.ext fun x => ?_
  rw [lineConnection_apply, h1, boxDeriv_comp hΦ hΨ]
  exact (lineConnection_apply (fderiv ℝ Ψ p x)).symm

omit [IsManifold (𝓡 3) ∞ Y] in
/-- A smooth family in smooth coordinates. -/
theorem contDiffOn_family {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ → Y → V}
    (hf : IsSmoothFunctionFamily f) (hΦ : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ W) :
    ContDiffOn ℝ ∞ (fun p => f (Φ p).1 (Φ p).2) W :=
  contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn hΦ)

variable (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hW : IsOpen W)
  (hΦ : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ W) (hq : ContDiffOn ℝ ∞ q W)

include hdir hΦ in
theorem contDiffOn_imQ_direction : ContDiffOn ℝ ∞ (fun p => imQ (direction he u (Φ p).2)) W :=
  contDiffOn_family (f := fun _ y => imQ (direction he u y))
    (isSmoothFunctionFamily_const (imQCLM.contMDiff.comp hdir)) hΦ

include hdir hW hΦ hq in
/-- The connection is smooth. -/
theorem contDiffOn_lineConnection (ha : IsSmoothFunctionFamily a) :
    ContDiffOn ℝ ∞ (lineConnection he u a Φ q) W := by
  refine contDiffOn_clm_apply.2 fun x => ?_
  have h1 (k : Fin 3) := contDiffOn_pi.1
    (contDiffOn_frame_coeff he hW (contMDiff_snd.comp_contMDiffOn hΦ) x) k
  have h2 (k : Fin 3) : ContDiffOn ℝ ∞ (fun p => leftForm he (some k) (Φ p).2) W :=
    contDiffOn_family (f := fun _ => leftForm he (some k))
      (isSmoothFunctionFamily_const (contMDiff_leftForm (he := he) (some k))) hΦ
  have h3 (k : Fin 3) : ContDiffOn ℝ ∞ (fun p => rightForm he u (a (Φ p).1) (some k) (Φ p).2) W :=
    contDiffOn_family (f := fun t => rightForm he u (a t) (some k))
      (isSmoothFunctionFamily_rightForm hdir ha (some k)) hΦ
  have h4 : ContDiffOn ℝ ∞ (fun p => fderiv ℝ q p x) W :=
    (hq.fderiv_of_isOpen (m := ∞) hW (by simp)).clm_apply contDiffOn_const
  have h5 := contDiffOn_imQ_direction hdir hΦ
  exact (((hq.mul h5).neg).inner ℝ (h4.add (((ContDiffOn.sum fun k _ => (h1 k).smul (h2 k)).mul
    hq).add (hq.mul (ContDiffOn.sum fun k _ => (h1 k).smul (h3 k)))))).congr fun p _ =>
      lineConnection_apply x

section Algebra

variable {n : Fin 3 → ℝ}

/-- The Hermitian product with a spinor is the quotient. -/
theorem spinorInner_eq_spinorQuotient (n : Fin 3 → ℝ) (φ ψ : ℍ[ℝ]) :
    spinorInner n ψ φ = spinorQuotient n φ ψ := by
  refine Complex.ext ?_ ?_
  · exact (Quaternion.inner_def _ _).symm.trans (real_inner_comm _ _)
  · refine (Quaternion.inner_def _ _).symm.trans ?_
    rw [real_inner_comm]
    simp [spinorSMul, spinorQuotient]

/-- The quotient by a spinor is complex linear. -/
theorem spinorQuotient_spinorSMul (hn : n ⬝ᵥ n = 1) (c : ℂ) (φ ψ : ℍ[ℝ]) :
    spinorQuotient n φ (spinorSMul n c ψ) = c * spinorQuotient n φ ψ := by
  have h1 := inner_mul_imQ n φ ψ
  have h2 := inner_mul_imQ n φ (ψ * imQ n)
  rw [mul_assoc, imQ_mul_self_of_dotProduct_self hn, mul_neg_one, inner_neg_right, neg_neg] at h2
  refine Complex.ext ?_ ?_ <;>
  simp [spinorQuotient, spinorSMul, mul_sub, inner_sub_right, real_inner_smul_right,
    Quaternion.mul_coe_eq_smul, h1, h2]
  ring

/-- The connection of a multiple of a unit section. -/
private theorem inner_multiple (hn : n ⬝ᵥ n = 1) {q G : ℍ[ℝ]} (hq : ‖q‖ = 1) {a b : ℝ}
    (hab : a * a + b * b = 1) (a' b' : ℝ) :
    ⟪-((a • q - b • (q * imQ n)) * imQ n),
        a' • q - b' • (q * imQ n) + a • G - b • (G * imQ n)⟫ =
      ⟪-(q * imQ n), G⟫ + (a * b' - b * a') := by
  have h0 (φ : ℍ[ℝ]) : φ * imQ n * imQ n = -φ := by
    rw [mul_assoc, imQ_mul_self_of_dotProduct_self hn, mul_neg_one]
  have h1 := inner_mul_imQ n q q
  have h2 := inner_mul_imQ n q (q * imQ n)
  have h3 := inner_mul_imQ n q G
  have h4 := inner_mul_imQ n q (G * imQ n)
  have h5 := real_inner_comm q (q * imQ n)
  rw [h0, inner_neg_right, neg_neg] at h2 h4
  have h6 : ⟪q, q⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hq, one_pow]
  rw [sub_mul, smul_mul_assoc, smul_mul_assoc, h0]
  simp only [inner_neg_left, inner_sub_left, inner_add_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, h2, h3, h4, h6, h1, inner_neg_left]
  have h7 : ⟪q, q * imQ n⟫ = 0 := by linarith
  rw [h7]
  linear_combination ⟪q, G * imQ n⟫ * hab

/-- A vector that acts on a unit spinor as a unit vector does from the right is a unit vector. -/
theorem dotProduct_self_eq_one_of_mul_eq (hn : n ⬝ᵥ n = 1) {v : Fin 3 → ℝ} {s : ℍ[ℝ]}
    (h1 : ‖s‖ = 1) (hs : imQ v * s = s * imQ n) : v ⬝ᵥ v = 1 := by
  have h2 := congrArg norm hs
  rw [norm_mul, norm_mul, h1, mul_one, one_mul, norm_imQ hn] at h2
  rw [← norm_imQ_sq, h2, one_pow]

end Algebra

variable (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hdir hn in
/-- The derivatives of the direction are commutators with the connection. -/
theorem frameDeriv_imQ_direction (a : Y → Fin 3 → ℝ) (k : Fin 3) (y : Y) :
    frameDeriv e k (fun y => imQ (direction he u y)) y =
      rightForm he u a (some k) y * imQ (direction he u y) -
        imQ (direction he u y) * rightForm he u a (some k) y := by
  obtain ⟨h1, h2⟩ := direction_relations hdir
    (fun y => by simpa [dotProduct, Fin.sum_univ_three, sq] using hn y) y
  replace h2 := (h2 k).1
  simp only [rightForm, baseConnection]
  generalize imQ (direction he u y) = N at *
  generalize frameDeriv e k (fun y => imQ (direction he u y)) y = D at *
  have h3 : N * (D * N) = D := by rw [h2, mul_neg, ← mul_assoc, h1, neg_one_mul, neg_neg]
  have h4 : D * N * N = -D := by rw [mul_assoc, h1, mul_neg_one]
  rw [sub_mul, mul_sub, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm, h1, h3, h4]
  module

variable {q' : ℂ × ℂ → ℍ[ℝ]} (hq' : ContDiffOn ℝ ∞ q' W)
  (hq1 : ∀ p ∈ W, ‖q p‖ = 1 ∧ imQ (v (Φ p).2) * q p = q p * imQ (direction he u (Φ p).2))
  (hq1' : ∀ p ∈ W, ‖q' p‖ = 1 ∧ imQ (v (Φ p).2) * q' p = q' p * imQ (direction he u (Φ p).2))

include hdir hΦ hq hq' in
theorem contDiffOn_spinorQuotient :
    ContDiffOn ℝ ∞ (fun p => spinorQuotient (direction he u (Φ p).2) (q p) (q' p)) W :=
  Complex.equivRealProdCLM.symm.contDiff.comp_contDiffOn ((hq.inner ℝ hq').prodMk
    ((hq.mul (contDiffOn_imQ_direction hdir hΦ)).inner ℝ hq').neg)

include hdir hn hW hΦ hq hq' hq1 hq1' in
/-- The connection for another unit section. -/
theorem lineConnection_change (hp : p ∈ W) (x : ℂ × ℂ) :
    lineConnection he u a Φ q' p x = lineConnection he u a Φ q p x -
      (conj (spinorQuotient (direction he u (Φ p).2) (q' p) (q p)) *
        fderiv ℝ (fun p => spinorQuotient (direction he u (Φ p).2) (q' p) (q p)) p x).im := by
  set N : ℂ × ℂ → ℍ[ℝ] := fun p => imQ (direction he u (Φ p).2) with hN
  set c : ℂ × ℂ → ℂ := fun p => spinorQuotient (direction he u (Φ p).2) (q' p) (q p) with hc
  have hWp := hW.mem_nhds hp
  have hcd := (((contDiffOn_spinorQuotient hdir hΦ hq' hq).contDiffAt hWp).differentiableAt
    (by simp)).hasFDerivAt
  have hqd := ((hq'.contDiffAt hWp).differentiableAt (by simp)).hasFDerivAt
  have hNd := (((contDiffOn_imQ_direction hdir hΦ).contDiffAt hWp).differentiableAt
    (by simp)).hasFDerivAt
  have h1 : ∀ r ∈ W, q r = (c r).re • q' r - (c r).im • (q' r * N r) := fun r hr => by
    rw [← spinorSMul_spinorQuotient (hn (Φ r).2) (hq1' r hr).2 (hq1 r hr).2 (hq1' r hr).1]
    simp [spinorSMul, mul_sub, Quaternion.mul_coe_eq_smul, hc, hN]
  have h2 := ((Complex.reCLM.hasFDerivAt.comp p hcd).smul hqd).sub
    ((Complex.imCLM.hasFDerivAt.comp p hcd).smul (hqd.mul' hNd))
  have h3 := congrArg (fun L => L x) (h2.congr_of_eventuallyEq
    (by filter_upwards [hWp] with r hr using h1 r hr)).fderiv
  set ρ : ℍ[ℝ] := ∑ k, (he.toBasisAt (mem_univ (Φ p).2)).equivFun (boxDeriv Φ p x).2 k •
    rightForm he u (a (Φ p).1) (some k) (Φ p).2
  have h4 : fderiv ℝ N p x = ρ * N p - N p * ρ := by
    have hY : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓡 3) (fun q => (Φ q).2) p :=
      ((contMDiff_snd.comp_contMDiffOn hΦ).contMDiffAt hWp).mdifferentiableAt (by simp)
    refine (fderiv_comp_snd he ((imQCLM.contMDiff.comp hdir).mdifferentiableAt (by simp)) hY
      x).trans ?_
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
    exact congrArg _ (frameDeriv_imQ_direction hdir hn (a (Φ p).1) k (Φ p).2)
  have h5 : (c p).re * (c p).re + (c p).im * (c p).im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hc, norm_spinorQuotient (hn _)
      (hq1' p hp).2 (hq1 p hp).2 (hq1' p hp).1, (hq1 p hp).1, one_pow]
  rw [lineConnection_apply, lineConnection_apply]
  set ℓ : ℍ[ℝ] := ∑ k, (he.toBasisAt (mem_univ (Φ p).2)).equivFun (boxDeriv Φ p x).2 k •
    leftForm he (some k) (Φ p).2
  have h6 := inner_multiple (hn (Φ p).2) (hq1' p hp).1 (G := fderiv ℝ q' p x +
    (ℓ * q' p + q' p * ρ)) h5 (fderiv ℝ c p x).re (fderiv ℝ c p x).im
  have h7 : fderiv ℝ q p x = (c p).re • fderiv ℝ q' p x + (fderiv ℝ c p x).re • q' p -
      ((c p).im • (q' p * fderiv ℝ N p x + fderiv ℝ q' p x * N p) +
        (fderiv ℝ c p x).im • (q' p * N p)) := h3
  rw [eq_sub_iff_add_eq, show (conj (c p) * fderiv ℝ c p x).im =
    (c p).re * (fderiv ℝ c p x).im - (c p).im * (fderiv ℝ c p x).re by simp; ring]
  refine h6.symm.trans (congrArg₂ (inner ℝ) (by rw [h1 p hp]) ?_)
  rw [h7, h4, h1 p hp]
  simp only [add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc]
  module

variable (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hz : MonopoleFloer.IsSmoothFamily z)

include hdir hΦ hq hv hz in
/-- The coordinate of the part `α` is smooth. -/
theorem contDiffOn_lineCoordinate : ContDiffOn ℝ ∞ (lineCoordinate he u v z Φ q) W :=
  (contDiffOn_spinorQuotient hdir hΦ hq (contDiffOn_family
    (isSmoothFunctionFamily_alphaPath hdir hv hz) hΦ)).congr fun _ _ =>
      spinorInner_eq_spinorQuotient _ _ _

include hdir hn hW hΦ hq hq' hq1 hq1' hv hz in
/-- **The two-form of the zeros** does not depend on the unit section. -/
theorem windingForm_line_eq (hp : p ∈ W) :
    windingForm (lineCoordinate he u v z Φ q') (lineConnection he u (fun t => (z t).1) Φ q') p =
      windingForm (lineCoordinate he u v z Φ q) (lineConnection he u (fun t => (z t).1) Φ q) p := by
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.1
  rw [← windingForm_mul hW (contDiffOn_lineCoordinate hdir hΦ hq hv hz)
    (contDiffOn_lineConnection hdir hW hΦ hq ha) (contDiffOn_spinorQuotient hdir hΦ hq' hq)
    (fun p hp => by rw [norm_spinorQuotient (hn _) (hq1' p hp).2 (hq1 p hp).2 (hq1' p hp).1,
      (hq1 p hp).1]) (fun p hp x => lineConnection_change hdir hW hΦ hq hn hq' hq1 hq1' hp x) hp]
  refine windingForm_congr ?_ .rfl
  filter_upwards [hW.mem_nhds hp] with p hp
  have h1 : imQ (v (Φ p).2) * alphaPath he u v z (Φ p).1 (Φ p).2 =
      alphaPath he u v z (Φ p).1 (Φ p).2 * imQ (direction he u (Φ p).2) :=
    imQ_mul_alphaPart (dotProduct_self_eq_one_of_mul_eq (hn _) (hq1 p hp).1 (hq1 p hp).2) (hn _)
  rw [lineCoordinate, lineCoordinate, spinorInner_eq_spinorQuotient, spinorInner_eq_spinorQuotient]
  conv_lhs => rw [← spinorSMul_spinorQuotient (hn (Φ p).2) (hq1 p hp).2 h1 (hq1 p hp).1]
  rw [spinorQuotient_spinorSMul (hn _), mul_comm]

end SeibergWitten.LargeField
