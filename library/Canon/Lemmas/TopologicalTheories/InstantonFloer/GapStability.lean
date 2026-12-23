/-
A lower bound of the Hessian persists near a connection.
-/
import Canon.Lemmas.TopologicalTheories.InstantonFloer.GradientDerivLipschitz

/-!
# Stability of the gap of the Hessian

Moving the connection by a one-form of supremum `R` changes the extended Hessian by brackets with
that form and the derivative of the gradient by a map of norm `O(R)` in square mean.  So a lower
bound of the Hessian in square mean at a connection persists for all connections near it in the
supremum, with four times the constant.  Only pairs with vanishing function part are asked to
obey the bound, so that the connections with a stabiliser are not excluded.

## Main results

* `FarTopology.InstantonClosed.extendedHessian_add_left`: the change of the extended Hessian.
* `FarTopology.InstantonClosed.exists_sqMean_hessian_sub_le`: the bound for the change.
* `FarTopology.InstantonClosed.exists_gap_near`: stability of the lower bound.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set MeasureTheory

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- The change of the extended Hessian with the connection is a bracket. -/
theorem extendedHessian_add_left (e : OrientedFrame o) (A a : Form M) (u : Pair M) :
    extendedHessian e (A + a) u - extendedHessian e A u =
      (fun x => -∑ i, ⁅a i x, u.2 i x⁆, fun i x => ⁅a i x, u.1 x⁆ +
        (⁅a (i + 1) x, u.2 (i + 2) x⁆ - ⁅a (i + 2) x, u.2 (i + 1) x⁆)) := by
  refine Prod.ext (funext fun x => ?_) (funext fun i => funext fun x => ?_)
  · simp only [extendedHessian, covAdjoint, Prod.fst_sub, Pi.sub_apply, Pi.add_apply,
      Ring.lie_def, add_mul, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib, neg_add]
    abel
  · simp only [extendedHessian, covDeriv, starCovCurl, Prod.snd_sub, Pi.sub_apply, Pi.add_apply,
      Ring.lie_def, add_mul, mul_add]
    abel

/-- The squared length of the change of the extended Hessian. -/
theorem pairInner_extendedHessian_sub_le (e : OrientedFrame o) {A a : Form M} {R : ℝ}
    (haR : ∀ i x, ‖a i x‖ ≤ R) (u : Pair M) (x : M) :
    pairInner (extendedHessian e (A + a) u - extendedHessian e A u)
      (extendedHessian e (A + a) u - extendedHessian e A u) x ≤ 144 * R ^ 2 * pairInner u u x := by
  rw [extendedHessian_add_left]
  simp only [pairInner, real_inner_self_eq_norm_sq, norm_neg]
  have hR : 0 ≤ R := (norm_nonneg _).trans (haR 0 x)
  set g := ‖u.1 x‖
  set b := fun i => ‖u.2 i x‖
  have hl : ∀ i (q : ℍ[ℝ]), ‖⁅a i x, q⁆‖ ≤ 2 * R * ‖q‖ := fun i q =>
    (norm_lie_le _ _).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (haR i x) (norm_nonneg q))
        zero_le_two)
  have h1 : ‖∑ i, ⁅a i x, u.2 i x⁆‖ ≤ 2 * R * (b 0 + b 1 + b 2) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hl i (u.2 i x)).trans_eq ?_)
    simp only [Fin.sum_univ_three, b]; ring
  have h2 : ∀ i : Fin 3, ‖⁅a i x, u.1 x⁆ + (⁅a (i + 1) x, u.2 (i + 2) x⁆ -
      ⁅a (i + 2) x, u.2 (i + 1) x⁆)‖ ≤ 2 * R * (g + b (i + 2) + b (i + 1)) := fun i => by
    refine (norm_add_le _ _).trans ((add_le_add (hl i _) ((norm_sub_le _ _).trans
      (add_le_add (hl (i + 1) _) (hl (i + 2) _)))).trans_eq ?_)
    simp only [b, g]; ring
  have hsq : ∀ {p : ℝ} {q : ℍ[ℝ]}, ‖q‖ ≤ 2 * R * p → ‖q‖ ^ 2 ≤ 4 * R ^ 2 * p ^ 2 := fun {p q} h =>
    (pow_le_pow_left₀ (norm_nonneg q) h 2).trans_eq (by ring)
  have k0 := hsq (h2 0)
  have k1 := hsq (h2 1)
  have k2 := hsq (h2 2)
  simp only [Fin.sum_univ_three] at h1 ⊢
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at k0 k1 k2 ⊢
  have cs : ∀ p q r : ℝ, (p + q + r) ^ 2 ≤ 3 * (p ^ 2 + q ^ 2 + r ^ 2) := fun p q r => by
    nlinarith [sq_nonneg (p - q), sq_nonneg (q - r), sq_nonneg (r - p)]
  have h4 : 0 ≤ 4 * R ^ 2 := by positivity
  nlinarith [hsq h1, mul_le_mul_of_nonneg_left (cs (b 0) (b 1) (b 2)) h4,
    mul_le_mul_of_nonneg_left (cs g (b 2) (b 1)) h4,
    mul_le_mul_of_nonneg_left (cs g (b 0) (b 2)) h4,
    mul_le_mul_of_nonneg_left (cs g (b 1) (b 0)) h4,
    mul_nonneg h4 (sq_nonneg g), mul_nonneg h4 (sq_nonneg (b 0)), mul_nonneg h4 (sq_nonneg (b 1)),
    mul_nonneg h4 (sq_nonneg (b 2))]

variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  (P : PerturbationFamily e)

omit [T2Space M] in
/-- The squared length of a smooth pair is integrable. -/
theorem integrable_pairInner_self {u : Pair M} (hu : IsSmoothPair u) :
    Integrable (fun x => pairInner u u x) (Manifold.frameVolume e.toFun) := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  exact ((hu.1.continuous.inner hu.1.continuous).add (continuous_finsetSum _ fun a _ =>
    (hu.2.2 a).1.continuous.inner (hu.2.2 a).1.continuous)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- The squared length of a sum of pairs. -/
theorem pairInner_add_self_le (u v : Pair M) (x : M) :
    pairInner (u + v) (u + v) x ≤ 2 * pairInner u u x + 2 * pairInner v v x := by
  have key : ∀ p q : ℍ[ℝ], ⟪p + q, p + q⟫ ≤ 2 * ⟪p, p⟫ + 2 * ⟪q, q⟫ := fun p q => by
    have h := real_inner_self_nonneg (x := p - q)
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right] at h ⊢
    linarith
  simp only [pairInner, Prod.fst_add, Prod.snd_add, Pi.add_apply, Fin.sum_univ_three]
  linarith [key (u.1 x) (v.1 x), key (u.2 0 x) (v.2 0 x), key (u.2 1 x) (v.2 1 x),
    key (u.2 2 x) (v.2 2 x)]

omit [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- The difference of two smooth pairs is smooth. -/
theorem isSmoothPair_sub {u v : Pair M} (hu : IsSmoothPair u) (hv : IsSmoothPair v) :
    IsSmoothPair (u - v) := by
  simpa [sub_eq_add_neg] using hu.add (hv.smul (-1))

/-- **The Hessian is Lipschitz in the connection**, in square mean on smooth pairs. -/
theorem exists_sqMean_hessian_sub_le : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (π : P.Element) A a (u : Pair M) (R : ℝ), IsConnection A → IsConnection a → IsSmoothPair u →
      0 < R → (∀ i x, ‖a i x‖ ≤ R) →
        ∫ x, pairInner (hessian P π (A + a) u - hessian P π A u)
            (hessian P π (A + a) u - hessian P π A u) x ∂Manifold.frameVolume e.toFun ≤
          K * (1 + P.norm π ^ 2) * R ^ 2 *
            ∫ x, pairInner u u x ∂Manifold.frameVolume e.toFun := by
  obtain ⟨K, hK0, hK⟩ := exists_sqMean_gradientDeriv_sub_le P
  refine ⟨288 + 2 * K ^ 2, by positivity, fun π A a u R hA ha hu hR haR => ?_⟩
  set X := extendedHessian e (A + a) u - extendedHessian e A u
  set G := P.gradientDeriv π (A + a) u.2 - P.gradientDeriv π A u.2
  have hdec : hessian P π (A + a) u - hessian P π A u = X + ((0 : M → ℍ[ℝ]), G) := by
    simp only [hessian, X, G]
    refine Prod.ext (by simp) ?_
    simp
    abel
  have hX : IsSmoothPair X :=
    isSmoothPair_sub (isSmoothPair_extendedHessian e (hA.add ha) hu)
      (isSmoothPair_extendedHessian e hA hu)
  have hGc : IsConnection G := by
    simpa [G, sub_eq_add_neg] using (isConnection_gradientDeriv P π (hA.add ha) hu.2.2).add
      ((isConnection_gradientDeriv P π hA hu.2.2).smul (-1))
  have hG : IsSmoothPair ((0 : M → ℍ[ℝ]), G) := ⟨contMDiff_const, fun _ => by simp, hGc⟩
  have iu := integrable_pairInner_self (e := e) hu
  have hpt : ∀ x, pairInner (X + ((0 : M → ℍ[ℝ]), G)) (X + ((0 : M → ℍ[ℝ]), G)) x ≤
      288 * R ^ 2 * pairInner u u x + 2 * pairInner ((0 : M → ℍ[ℝ]), G) (0, G) x := fun x =>
    (pairInner_add_self_le _ _ x).trans
      (by linarith [pairInner_extendedHessian_sub_le e (A := A) haR u x])
  have hGint : ∫ x, pairInner ((0 : M → ℍ[ℝ]), G) (0, G) x ∂Manifold.frameVolume e.toFun ≤
      (K * P.norm π * R) ^ 2 * ∫ x, pairInner u u x ∂Manifold.frameVolume e.toFun := by
    have h0 : ∫ x, pairInner ((0 : M → ℍ[ℝ]), G) (0, G) x ∂Manifold.frameVolume e.toFun =
        l2Inner e G G := by simp [pairInner, l2Inner]
    rw [h0]
    refine (hK π A a u.2 R hA ha hu.2.2 hR haR).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    exact integral_mono (integrable_inner_forms e (fun i => (hu.2.2 i).1.continuous)
      fun i => (hu.2.2 i).1.continuous) iu fun x => le_add_of_nonneg_left real_inner_self_nonneg
  rw [hdec]
  refine (integral_mono (integrable_pairInner_self (e := e) (hX.add hG))
    ((iu.const_mul _).add ((integrable_pairInner_self (e := e) hG).const_mul 2)) hpt).trans ?_
  rw [Pi.add_def, integral_add (iu.const_mul _)
    ((integrable_pairInner_self (e := e) hG).const_mul 2), integral_const_mul, integral_const_mul]
  have hI : 0 ≤ ∫ x, pairInner u u x ∂Manifold.frameVolume e.toFun :=
    integral_nonneg fun x => add_nonneg real_inner_self_nonneg
      (Finset.sum_nonneg fun _ _ => real_inner_self_nonneg)
  nlinarith [hGint, mul_nonneg (mul_nonneg (sq_nonneg (P.norm π)) (sq_nonneg R)) hI,
    mul_nonneg (mul_nonneg (sq_nonneg K) (sq_nonneg R)) hI]

/-- **A gap of the Hessian persists near the connection.** -/
theorem exists_gap_near {π : P.Element} {A : Form M} {C : ℝ} (hA : IsConnection A) (hC : 0 ≤ C)
    (hgap : ∀ u, IsSmoothPair u → u.1 = 0 → ∫ x, pairInner u u x ∂Manifold.frameVolume e.toFun ≤
      C * ∫ x, pairInner (hessian P π A u) (hessian P π A u) x ∂Manifold.frameVolume e.toFun) :
    ∃ R > 0, ∀ a, IsConnection a → (∀ i x, ‖a i x‖ ≤ R) → ∀ u, IsSmoothPair u → u.1 = 0 →
      ∫ x, pairInner u u x ∂Manifold.frameVolume e.toFun ≤
        4 * C * ∫ x, pairInner (hessian P π (A + a) u) (hessian P π (A + a) u) x
          ∂Manifold.frameVolume e.toFun := by
  obtain ⟨K, hK0, hK⟩ := exists_sqMean_hessian_sub_le P
  set L := C * (K * (1 + P.norm π ^ 2)) with hL
  have hL0 : 0 ≤ L := by positivity
  refine ⟨min 1 (4 * L + 1)⁻¹, lt_min one_pos (by positivity), fun a ha haR u hu hu0 => ?_⟩
  set R := min (1 : ℝ) (4 * L + 1)⁻¹
  have hR : 0 < R := lt_min one_pos (by positivity)
  set w := hessian P π (A + a) u
  set d := hessian P π (A + a) u - hessian P π A u with hd
  have hsm := isSmoothPair_hessian P π (hA.add ha) hu
  have hdm : IsSmoothPair d := isSmoothPair_sub hsm (isSmoothPair_hessian P π hA hu)
  have hw : hessian P π A u = w + (-1 : ℝ) • d := by simp only [w, d]; module
  have hpt : ∀ x, pairInner (hessian P π A u) (hessian P π A u) x ≤
      2 * pairInner w w x + 2 * pairInner d d x := fun x => by
    rw [hw]
    refine (pairInner_add_self_le _ _ x).trans (le_of_eq ?_)
    simp [pairInner]
  set I := ∫ x, pairInner u u x ∂Manifold.frameVolume e.toFun
  have hI : 0 ≤ I := integral_nonneg fun x => add_nonneg real_inner_self_nonneg
    (Finset.sum_nonneg fun _ _ => real_inner_self_nonneg)
  have h1 := integral_mono (integrable_pairInner_self (e := e) (isSmoothPair_hessian P π hA hu))
    (((integrable_pairInner_self (e := e) hsm).const_mul 2).add
      ((integrable_pairInner_self (e := e) hdm).const_mul 2)) hpt
  rw [Pi.add_def, integral_add ((integrable_pairInner_self (e := e) hsm).const_mul 2)
    ((integrable_pairInner_self (e := e) hdm).const_mul 2), integral_const_mul,
    integral_const_mul] at h1
  have h2 := hK π A a u R hA ha hu hR haR
  have h3 := (hgap u hu hu0).trans (mul_le_mul_of_nonneg_left (h1.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 zero_le_two))) hC)
  have hR1 : 2 * (L * R ^ 2) ≤ 1 / 2 := by
    have hb : R * (4 * L + 1) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) (4 * L + 1)⁻¹)
        (by linarith : (0 : ℝ) ≤ 4 * L + 1)
      rwa [inv_mul_cancel₀ (by linarith : (4 * L + 1 : ℝ) ≠ 0)] at this
    nlinarith [mul_le_mul_of_nonneg_left (min_le_left (1 : ℝ) (4 * L + 1)⁻¹ : R ≤ 1)
      (mul_nonneg hL0 hR.le)]
  nlinarith [mul_le_mul_of_nonneg_right hR1 hI, h3]

end FarTopology.InstantonClosed
