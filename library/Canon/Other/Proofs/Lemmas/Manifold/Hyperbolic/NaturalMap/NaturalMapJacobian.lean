import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.IdealSphereAction
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.JacobianBound
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.NaturalMap
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.OrthonormalFrame
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.VisualMeasure
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.VolumeDegree

/-!
# The Jacobian of the natural map

A linear map of forms that solves the differentiated equation of the barycentres has determinant of
absolute value one at most, by the inequality of Cauchy and Schwarz and the determinant inequality
of Besson, Courtois and Gallot. If the bound is attained at one point, the coupling lies on the
graph of a linear map of forms, and then the homomorphism is injective.

## Main results

* `Canon.UpperHalfSpace3.IsBoundaryCoupling.exists_naturalMap`
* `Canon.UpperHalfSpace3.IsBoundaryCoupling.det_linearised_le`
* `Canon.UpperHalfSpace3.IsBoundaryCoupling.injective_of_ae_eq`
-/

noncomputable section

open MeasureTheory Set Filter Topology Matrix

namespace Canon.UpperHalfSpace3

variable {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
  {φ : Γ →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {P : Measure (IdealSphere × IdealSphere)}

/-- The product of a form with an ideal point over that of the form of a point. -/
def formRatio (p : UpperHalfSpace3) (a : Fin 4 → ℝ) (θ : IdealSphere) : ℝ :=
  formInner a θ.1 / formInner (lorentzPoint p) θ.1

/-- The ratio is continuous in the ideal point. -/
@[fun_prop]
theorem continuous_formRatio (p : UpperHalfSpace3) (a : Fin 4 → ℝ) :
    Continuous (formRatio p a) := by
  unfold formRatio
  fun_prop (disch := exact fun θ => (θ.formInner_pos p).ne')

/-- A solution of the differentiated equation of the barycentres has determinant of absolute
value one at most, and one with absolute value one keeps the product of forms and carries the
ratios of one sphere to those of the other almost surely. -/
theorem IsBoundaryCoupling.det_linearised_le (hP : IsBoundaryCoupling φ P) {x y : UpperHalfSpace3}
    [IsProbabilityMeasure (targetMeasure P x)] [NullSingletonClass (targetMeasure P x)]
    {L : (Fin 4 → ℝ) →L[ℝ] Fin 4 → ℝ} (hX : L (lorentzPoint x) = lorentzPoint y)
    (hL : ∀ a, formInner (lorentzPoint x) a = 0 → formInner (lorentzPoint y) (L a) = 0 ∧
      ∀ w, formInner (lorentzPoint y) w = 0 →
        -formInner (L a) w - (∫ η, formInner (L a) η.1 * formInner w η.1 /
          formInner (lorentzPoint y) η.1 ^ 2 ∂targetMeasure P x) =
        2 * ∫ z, poisson x z.1 * (formInner a z.1.1 / formInner (lorentzPoint x) z.1.1 *
          (formInner w z.2.1 / formInner (lorentzPoint y) z.2.1)) ∂P) :
    |L.det| ≤ 1 ∧ (|L.det| = 1 → (∀ a b, formInner (L a) (L b) = formInner a b) ∧
      ∀ᵐ z ∂P, ∀ a, formInner (lorentzPoint x) a = 0 →
        formRatio y (L a) z.2 = formRatio x a z.1) := by
  have := hP.isProbabilityMeasure
  set σ := targetMeasure P x
  obtain ⟨u, hu⟩ := exists_isFrame x
  obtain ⟨v, hv⟩ := exists_isFrame y
  set D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => -formInner (v i) (L (u j)) with hD
  set H : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j => ∫ η, formRatio y (v i) η * formRatio y (v j) η ∂σ with hH
  have hint : ∀ {f : IdealSphere → ℝ}, Continuous f → Integrable f σ := fun hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hintP : ∀ {f : IdealSphere × IdealSphere → ℝ}, Continuous f → Integrable f P := fun hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hLu : ∀ j, L (u j) = ∑ i, D i j • v i := fun j => by
    conv_lhs => rw [hv.expand (L (u j)), (hL _ (hu.orthogonal j)).1, zero_smul, zero_sub]
    simp [hD, ← Finset.sum_neg_distrib]
  -- the bilinear form of `H`
  have hform : ∀ a b : Fin 3 → ℝ, a ⬝ᵥ H *ᵥ b =
      ∫ η, formRatio y (∑ i, a i • v i) η * formRatio y (∑ i, b i • v i) η ∂σ := fun a b => by
    have e : ∀ η, formRatio y (∑ i, a i • v i) η * formRatio y (∑ i, b i • v i) η =
        ∑ i, ∑ j, a i * b j * (formRatio y (v i) η * formRatio y (v j) η) := fun η => by
      simp only [formRatio, ← formBilin_apply, map_sum, _root_.map_smul, LinearMap.sum_apply,
        LinearMap.smul_apply, smul_eq_mul, Finset.sum_div, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp only [e]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint (by fun_prop)]
    simp only [dotProduct, mulVec, hH, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hint (by fun_prop)]
    exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul]; ring
  have hsymm : H.IsHermitian := Matrix.IsHermitian.ext fun i j => by
    simp only [hH, Matrix.of_apply, star_trivial, mul_comm]
  have hpsd : H.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun a => by
    rw [star_trivial, hform]
    exact integral_nonneg fun η => mul_self_nonneg _
  have htr : H.trace = 1 := by
    simp only [Matrix.trace, Matrix.diag, hH, Matrix.of_apply]
    rw [← integral_finsetSum _ fun i _ => hint (by fun_prop)]
    have e : ∀ η : IdealSphere, ∑ i, formRatio y (v i) η * formRatio y (v i) η = 1 := fun η => by
      have h := hv.parseval η.1 η.1
      rw [η.2.1] at h
      have := (η.formInner_pos y).ne'
      simp only [formRatio, div_mul_div_comm, ← Finset.sum_div]
      rw [div_eq_one_iff_eq (mul_ne_zero this this)]
      linarith
    simp only [e, integral_const, probReal_univ, one_smul]
  have hlt : (1 - H).PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos
      (isHermitian_one.sub hsymm) fun a ha => by
    have hne : (∑ i, a i • v i) ≠ 0 := fun h => ha <| by
      have := hv.formInner_sum_self a
      rw [h] at this
      simpa [formInner] using this
    have := integral_formInner_sq_div_lt (σ := σ) y (hv.formInner_sum a) hne
    rw [hv.formInner_sum_self, neg_neg] at this
    rw [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub, hform, sub_pos]
    refine lt_of_eq_of_lt (integral_congr_ae (Eventually.of_forall fun η => ?_)) this
    simp only [formRatio]
    ring
  -- the equation in the frames
  have heq : ∀ a w : Fin 3 → ℝ, ((1 - H) * D) *ᵥ a ⬝ᵥ w = 2 * ∫ z, poisson x z.1 *
      (formRatio x (∑ i, a i • u i) z.1 * formRatio y (∑ i, w i • v i) z.2) ∂P := fun a w => by
    have hLa : L (∑ j, a j • u j) = ∑ i, (D *ᵥ a) i • v i := by
      simp only [map_sum, _root_.map_smul, hLu, Finset.smul_sum, smul_smul, mulVec, dotProduct,
        Finset.sum_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
    refine Eq.trans ?_ ((hL _ (hu.formInner_sum a)).2 _ (hv.formInner_sum w))
    rw [← mulVec_mulVec, sub_mulVec, one_mulVec, sub_dotProduct, dotProduct_comm (H *ᵥ _), hform,
      hLa]
    congr 1
    · simp only [← formBilin_apply, map_sum, _root_.map_smul, LinearMap.sum_apply,
        LinearMap.smul_apply]
      simp only [formBilin_apply]
      simp [hv.gram, dotProduct, mul_comm]
    · refine integral_congr_ae (Eventually.of_forall fun η => ?_)
      simp only [formRatio]
      ring
  -- the two squares
  have hsrc : ∀ a : Fin 3 → ℝ,
      ∫ z, poisson x z.1 * formRatio x (∑ i, a i • u i) z.1 ^ 2 ∂P = (a ⬝ᵥ a) / 3 := fun a => by
    have h := integral_map (μ := P) measurable_fst.aemeasurable
      (f := fun θ => poisson x θ * formRatio x (∑ i, a i • u i) θ ^ 2)
      (by fun_prop : Continuous _).stronglyMeasurable.aestronglyMeasurable
    rw [hP.map_fst] at h
    rw [← h]
    exact (integral_formInner_sq x (hu.formInner_sum a)).trans
      (by rw [hu.formInner_sum_self, neg_neg])
  have htgt : ∀ w : Fin 3 → ℝ,
      ∫ z, poisson x z.1 * formRatio y (∑ i, w i • v i) z.2 ^ 2 ∂P = w ⬝ᵥ H *ᵥ w := fun w => by
    rw [hform, integral_targetMeasure x (by fun_prop)]
    simp only [smul_eq_mul, sq]
  -- the two bounds, as one square
  have hsquare : ∀ (a w : Fin 3 → ℝ) (s : ℝ), ∫ z, poisson x z.1 *
      (formRatio y (∑ i, w i • v i) z.2 - s * formRatio x (∑ i, a i • u i) z.1) ^ 2 ∂P =
      w ⬝ᵥ H *ᵥ w - s * (((1 - H) * D) *ᵥ a ⬝ᵥ w) + s ^ 2 * ((a ⬝ᵥ a) / 3) := fun a w s => by
    rw [← htgt, ← hsrc, heq, ← mul_assoc s 2, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (hintP (by fun_prop)) (hintP (by fun_prop)),
      ← integral_add (hintP (by fun_prop)) (hintP (by fun_prop))]
    exact integral_congr_ae (Eventually.of_forall fun z => by ring)
  have hb : ∀ a w : Fin 3 → ℝ,
      (((1 - H) * D) *ᵥ a ⬝ᵥ w) ^ 2 ≤ 4 / 3 * (a ⬝ᵥ a) * (w ⬝ᵥ H *ᵥ w) := fun a w => by
    have h := discrim_le_zero (a := (a ⬝ᵥ a) / 3) (b := -(((1 - H) * D) *ᵥ a ⬝ᵥ w))
      (c := w ⬝ᵥ H *ᵥ w) fun s => by
        have := hsquare a w s
        have h0 : (0 : ℝ) ≤ ∫ z, poisson x z.1 * (formRatio y (∑ i, w i • v i) z.2 -
            s * formRatio x (∑ i, a i • u i) z.1) ^ 2 ∂P :=
          integral_nonneg fun z => mul_nonneg (poisson_pos _ _).le (sq_nonneg _)
        linarith
    rw [discrim] at h
    linarith
  obtain ⟨hle, heq1⟩ := abs_det_le_one hpsd htr hlt hb
  have hdet := abs_det_eq_of_frames hu hv hX hLu
  refine ⟨hdet ▸ hle, fun h1 => ?_⟩
  obtain ⟨hH3, hDD⟩ := heq1 (hdet ▸ h1)
  have hz : ∀ j, ∀ᵐ z ∂P, formRatio y (L (u j)) z.2 = formRatio x (u j) z.1 := fun j => by
    have h := hsquare (Pi.single j 1) (fun i => D i j) 1
    have es : ∑ i, (Pi.single j 1 : Fin 3 → ℝ) i • u i = u j := by simp [Pi.single_apply]
    have hn : (fun i => D i j) ⬝ᵥ (fun i => D i j) = 1 := by
      simpa [Matrix.mul_apply, dotProduct] using congrFun (congrFun hDD j) j
    have e1 : ((1 - H) * D) *ᵥ Pi.single j 1 ⬝ᵥ (fun i => D i j) = 2 / 3 := by
      rw [← mulVec_mulVec, mulVec_single_one, hH3, sub_mulVec, one_mulVec, smul_mulVec, one_mulVec,
        sub_dotProduct, smul_dotProduct, show D.col j = fun i => D i j from rfl, hn, smul_eq_mul]
      norm_num
    have e2 : (fun i => D i j) ⬝ᵥ H *ᵥ (fun i => D i j) = 1 / 3 := by
      rw [hH3, smul_mulVec, one_mulVec, dotProduct_smul, hn, smul_eq_mul]
      norm_num
    have e3 : (Pi.single j 1 : Fin 3 → ℝ) ⬝ᵥ Pi.single j 1 = 1 := by simp
    rw [es, ← hLu, e1, e2, e3] at h
    norm_num at h
    have hc : Continuous fun z : IdealSphere × IdealSphere =>
        poisson x z.1 * (formRatio y (L (u j)) z.2 - formRatio x (u j) z.1) ^ 2 := by fun_prop
    filter_upwards [(integral_eq_zero_iff_of_nonneg
      (fun z => mul_nonneg (poisson_pos _ _).le (sq_nonneg _)) (hintP hc)).1 h] with z hz
    simpa [(poisson_pos x z.1).ne', sub_eq_zero] using hz
  refine ⟨fun a b => ?_, ?_⟩
  · have hLL : ∀ i j, formInner (L (u i)) (L (u j)) = formInner (u i) (u j) := fun i j => by
      have h0 : ∀ i, formInner (lorentzPoint y) (L (u i)) = 0 := fun i => (hL _ (hu.orthogonal i)).1
      have hk : ∀ k i, formInner (v k) (L (u i)) = -D k i := fun k i => by simp [hD]
      rw [hv.parseval, h0, h0, zero_mul, zero_sub, hu.gram]
      simp only [hk, neg_mul_neg]
      have hone := congrFun (congrFun hDD i) j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hone
      rw [hone]
      split_ifs <;> norm_num
    have hY : ∀ i, formBilin (lorentzPoint y) (L (u i)) = 0 := fun i =>
      (hL _ (hu.orthogonal i)).1
    have hY' : ∀ i, formBilin (L (u i)) (lorentzPoint y) = 0 := fun i =>
      (formInner_comm _ _).trans (hY i)
    have hL' : ∀ i j, formBilin (L (u i)) (L (u j)) = if i = j then -1 else 0 := fun i j =>
      (hLL i j).trans (hu.gram i j)
    have hyy : formBilin (lorentzPoint y) (lorentzPoint y) = 1 := formInner_lorentzPoint_self y
    have e : ∀ a, L a = formInner (lorentzPoint x) a • lorentzPoint y -
        ∑ i, formInner (u i) a • L (u i) := fun a => by
      conv_lhs => rw [hu.expand a, map_sub, map_sum, _root_.map_smul, hX]
      simp only [_root_.map_smul]
    rw [e a, e b, hu.parseval a b]
    simp only [← formBilin_apply]
    simp only [map_sub, map_sum, _root_.map_smul, LinearMap.sub_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, hY, hY', hL', hyy]
    simp [mul_comm, sub_eq_add_neg]
  filter_upwards [ae_all_iff.2 hz] with z hz a ha
  have ea : a = -∑ i, formInner (u i) a • u i := by
    conv_lhs => rw [hu.expand a, ha, zero_smul, zero_sub]
  rw [ea]
  simp only [formRatio, map_neg, map_sum, _root_.map_smul, ← formBilin_apply, LinearMap.sum_apply,
    LinearMap.neg_apply, LinearMap.smul_apply, neg_div, Finset.sum_div, smul_eq_mul, mul_div_assoc]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ => congrArg (_ * ·) (hz i))

/-- When the coupling lies on the graph of such a map of forms the homomorphism is injective. -/
theorem IsBoundaryCoupling.injective_of_ae_eq (hP : IsBoundaryCoupling φ P) {x y : UpperHalfSpace3}
    {L : (Fin 4 → ℝ) →L[ℝ] Fin 4 → ℝ}
    (h : ∀ᵐ z ∂P, ∀ a, formInner (lorentzPoint x) a = 0 →
      formRatio y (L a) z.2 = formRatio x a z.1) : Function.Injective φ := by
  refine (injective_iff_map_eq_one φ).2 fun γ hγ => ?_
  obtain ⟨u, hu⟩ := exists_isFrame x
  set S : Set (IdealSphere × IdealSphere) :=
    {z | ∀ i, formRatio y (L (u i)) z.2 = formRatio x (u i) z.1}
  have hS : MeasurableSet S := (isClosed_iInter (f := fun i => {z : IdealSphere × IdealSphere |
      formRatio y (L (u i)) z.2 = formRatio x (u i) z.1}) fun i =>
    isClosed_eq (by fun_prop) (by fun_prop)).measurableSet.congr (by simp [S, ofPred_forall])
  have hm : Continuous fun z : IdealSphere × IdealSphere => (γ.1 • z.1, φ γ • z.2) := by fun_prop
  have h1 : ∀ᵐ z ∂P, z ∈ S := h.mono fun z hz i => hz _ (hu.orthogonal i)
  have h2 : ∀ᵐ z ∂P.map (fun z => (γ.1 • z.1, φ γ • z.2)), z ∈ S := by
    rw [hP.map_smul]
    exact (withDensity_absolutelyContinuous P _).ae_le h1
  rw [ae_map_iff (p := (· ∈ S)) hm.measurable.aemeasurable hS] at h2
  have h3 : ∀ᵐ z ∂P, γ.1 • z.1 = z.1 := by
    filter_upwards [h1, h2] with z h1 h2
    simp only [S, hγ, one_smul, mem_ofPred_eq] at h1 h2
    -- the ratios in a frame determine the point
    set θ := γ.1 • z.1
    set c := formInner (lorentzPoint x) z.1.1
    set c' := formInner (lorentzPoint x) θ.1
    have hc := z.1.formInner_pos x
    have hc' := θ.formInner_pos x
    have hi : ∀ i, formInner (u i) θ.1 = c' / c * formInner (u i) z.1.1 := fun i => by
      have := (h2 i).symm.trans (h1 i)
      simp only [formRatio, θ] at this ⊢
      rw [div_eq_iff hc'.ne'] at this
      rw [this]
      ring
    have hs : θ.1 = (c' / c) • z.1.1 := by
      rw [hu.expand θ.1, hu.expand z.1.1, smul_sub, Finset.smul_sum]
      simp only [hi, smul_smul, c, c', div_mul_cancel₀ _ hc.ne']
    have ht := congrArg formTrace hs
    rw [_root_.map_smul, θ.2.2, z.1.2.2, smul_eq_mul] at ht
    rw [show c' / c = 1 by linarith, one_smul] at hs
    exact Subtype.ext hs
  have h4 : ∀ᵐ θ ∂visualMeasure, γ.1 • θ = θ := by
    rw [← hP.map_fst, ae_map_iff (p := fun θ => γ.1 • θ = θ) measurable_fst.aemeasurable
      (isClosed_eq (continuous_const_smul _) continuous_id).measurableSet]
    exact h3
  refine Subtype.ext (IdealSphere.eq_one_of_forall_smul_eq fun θ => ?_)
  exact congrFun (Continuous.ae_eq_iff_eq visualMeasure (continuous_const_smul γ.1) continuous_id
    |>.1 h4) θ

/-- The natural map of a coupling without atoms: it is equivariant, its lift is continuously
differentiable, and its Jacobian has absolute value one at most, and less than one when the
homomorphism is not injective. -/
theorem IsBoundaryCoupling.exists_naturalMap (hP : IsBoundaryCoupling φ P)
    (hat : ∀ x, NullSingletonClass (targetMeasure P x)) :
    ∃ F : UpperHalfSpace3 → UpperHalfSpace3, (∀ x, IsBarycentre (targetMeasure P x) (F x)) ∧
      (∀ (γ : Γ) x, F (γ.1 x) = φ γ (F x)) ∧ ContDiffOn ℝ 1 (coneLift F) timelike ∧
      (∀ x, |liftJacobian F x| ≤ 1) ∧
      (¬Function.Injective φ → ∀ x, |liftJacobian F x| < 1) := by
  obtain ⟨F, hF, hFe⟩ := hP.exists_barycentreMap hat
  have key : ∀ x, |liftJacobian F x| ≤ 1 ∧ (|liftJacobian F x| = 1 → Function.Injective φ) :=
    fun x => by
    have := hP.isProbabilityMeasure_targetMeasure x
    have := hat x
    obtain ⟨hX, hL⟩ := hP.fderiv_coneLift_spec hat hF x
    obtain ⟨hle, heq⟩ := hP.det_linearised_le hX hL
    exact ⟨hle, fun h => hP.injective_of_ae_eq (heq h).2⟩
  exact ⟨F, hF, hFe, hP.contDiffOn_coneLift hat hF, fun x => (key x).1,
    fun hn x => (key x).1.lt_of_ne fun h => hn ((key x).2 h)⟩

end Canon.UpperHalfSpace3

end
