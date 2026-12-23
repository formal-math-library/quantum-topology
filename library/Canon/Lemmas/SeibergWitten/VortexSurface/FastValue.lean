/-
The linearised Seiberg-Witten equations on fast fields.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.PlaneDerivative

/-!
# The linearised equations on fast variations

The fast values of the linearised Seiberg-Witten equations on fast variations contain only
derivatives along the planes. So their products with a field contain only such derivatives of the
field.

## Main result

* `SeibergWitten.VortexSurface.IsSlowAlong.exists_abs_integral_fast_le`: the products.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

section Algebra

variable {v m n : Fin 3 → ℝ}

/-- Fast variations anticommute with the planes. -/
theorem imQ_mul_of_slowPart_eq_zero (hm : m ⬝ᵥ m = 1) (hv : v ⬝ᵥ v = 1) {V : SpinorPair}
    (h : slowPart v m n V = 0) :
    imQ m * V.fst = -(V.fst * imQ v) ∧ imQ v * V.snd = -(V.snd * imQ n) := by
  have key {a b : Fin 3 → ℝ} (ha : a ⬝ᵥ a = 1) {q : ℍ[ℝ]} (h : alphaPart a b q = 0) :
      imQ a * q = -(q * imQ b) := by
    have h1 : q = imQ a * q * imQ b :=
      sub_eq_zero.1 ((smul_eq_zero.1 h).resolve_left (by norm_num))
    have h2 := congrArg (imQ a * ·) h1
    simpa only [← mul_assoc, imQ_mul_self_of_dotProduct_self ha, neg_mul, one_mul] using h2
  exact ⟨key hm (congrArg (fun W : SpinorPair => W.fst) h),
    key hv (congrArg (fun W : SpinorPair => W.snd) h)⟩

/-- The fast value of the symbol on a fast variation. -/
theorem pathSymbol_sub_slowValue {V : SpinorPair}
    (hV : imQ m * V.fst = -(V.fst * imQ v) ∧ imQ v * V.snd = -(V.snd * imQ n)) (h : ℍ[ℝ]) :
    pathSymbol 1 h V - slowValue v m n (pathSymbol 1 h V) = pathSymbol 1 (betaPart v m h) V := by
  have h1 (c : ℍ[ℝ]) : c.im + ((1 : ℝ) * c.re : ℝ) = c ∧ ((1 : ℝ) * c.re : ℝ) - c.im = star c := by
    constructor <;> ext <;> simp
  have h2 (w : Fin 3 → ℝ) : star (imQ w) = -imQ w := by
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  have h3 : V.fst * imQ v = -(imQ m * V.fst) := by rw [hV.1, neg_neg]
  have h4 : V.snd * imQ n = -(imQ v * V.snd) := by rw [hV.2, neg_neg]
  refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
  · change (h.im + ((1 : ℝ) * h.re : ℝ)) * V.fst - betaPart v v ((h.im + ((1 : ℝ) * h.re : ℝ)) *
      V.fst) = ((betaPart v m h).im + ((1 : ℝ) * (betaPart v m h).re : ℝ)) * V.fst
    rw [(h1 _).1, (h1 _).1]
    simp only [betaPart, mul_assoc, h3, add_mul, smul_mul_assoc, mul_neg]
    module
  · change (((1 : ℝ) * h.re : ℝ) - h.im) * V.snd - betaPart m n ((((1 : ℝ) * h.re : ℝ) - h.im) *
      V.snd) = (((1 : ℝ) * (betaPart v m h).re : ℝ) - (betaPart v m h).im) * V.snd
    rw [(h1 _).2, (h1 _).2]
    simp only [betaPart, mul_assoc, h2, h4, add_mul, smul_mul_assoc, mul_neg, neg_mul, star_add,
      star_mul, Quaternion.star_smul, neg_neg]
    module

/-- The fields in the linearised equations, on a fast variation. -/
theorem fieldTerm_sub_slowValue (hn : n ⬝ᵥ n = 1) {V : SpinorPair}
    (hV : imQ m * V.fst = -(V.fst * imQ v) ∧ imQ v * V.snd = -(V.snd * imQ n)) (a φ : ℍ[ℝ]) :
    fieldTerm 1 n a φ V - slowValue v m n (fieldTerm 1 n a φ V) =
      fieldTerm 1 n (betaPart v m a) (betaPart v n φ) V := by
  have h0 (w : Fin 3 → ℝ) : star (imQ w) = -imQ w := by
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  have h1 (b : ℍ[ℝ]) : b.im - (1 * b.re : ℝ) = -star b := by
    ext <;> simp
  have h2 (q : ℍ[ℝ]) : imQ n * (imQ n * q) = -q := by
    rw [← mul_assoc, imQ_mul_self_of_dotProduct_self hn, neg_one_mul]
  have h3 (q : ℍ[ℝ]) : imQ m * (V.fst * q) = -(V.fst * (imQ v * q)) := by
    rw [← mul_assoc, hV.1, neg_mul, mul_assoc]
  have h4 (q : ℍ[ℝ]) : imQ v * (V.snd * q) = -(V.snd * (imQ n * q)) := by
    rw [← mul_assoc, hV.2, neg_mul, mul_assoc]
  have h5 : imQ n * imQ n = -1 := imQ_mul_self_of_dotProduct_self hn
  refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
  · change V.snd * star (φ * imQ n) + 0 - betaPart v v (V.snd * star (φ * imQ n) + 0) =
      V.snd * star (betaPart v n φ * imQ n) + 0
    simp only [betaPart, add_zero, star_mul, star_add, Quaternion.star_smul, h0, h2, h4, mul_assoc,
      neg_mul, mul_neg, mul_add, mul_smul_comm, neg_neg]
    module
  · change V.fst * (φ * imQ n) + (1 / 2 : ℝ) • ((a.im - (1 * a.re : ℝ)) * V.snd * imQ n) -
      betaPart m n (V.fst * (φ * imQ n) +
        (1 / 2 : ℝ) • ((a.im - (1 * a.re : ℝ)) * V.snd * imQ n)) =
      V.fst * (betaPart v n φ * imQ n) + (1 / 2 : ℝ) • (((betaPart v m a).im -
        (1 * (betaPart v m a).re : ℝ)) * V.snd * imQ n)
    simp only [h1, betaPart, star_mul, star_add, Quaternion.star_smul, h0, h3, h4, h5, mul_assoc,
      neg_mul, mul_neg, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, neg_neg, smul_neg,
      smul_add, mul_one]
    module

/-- The fast value of the symbol on variations that are nearly fast. -/
theorem norm_sum_pathSymbol_sub_le (hv : v ⬝ᵥ v = 1) (hm : m ⬝ᵥ m = 1) (hn : n ⬝ᵥ n = 1)
    {D : Fin 4 → SpinorPair} {c : ℝ} (hD : ∀ k, ‖slowPart v m n (D k)‖ ≤ c) :
    ‖∑ k, pathSymbol 1 (unit k) (D k) - slowValue v m n (∑ k, pathSymbol 1 (unit k) (D k)) -
      ∑ k, pathSymbol 1 (betaPart v m (unit k)) (D k)‖ ≤ 12 * c := by
  obtain ⟨P, hP⟩ : ∃ P : SpinorPair →ₗ[ℝ] SpinorPair, ∀ V, P V = slowValue v m n V :=
    ⟨(isLinearMap_slowValue v m n).mk', fun _ => rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : SpinorPair →ₗ[ℝ] SpinorPair, ∀ V, Q V = slowPart v m n V :=
    ⟨(isLinearMap_slowPart v m n).mk', fun _ => rfl⟩
  have hQQ (V : SpinorPair) : Q (Q V) = Q V := by
    have h := slowHalf_slowHalf hv hm hn 1 V
    rwa [slowHalf, slowHalf, if_pos one_pos, if_pos one_pos, ← hQ, ← hQ] at h
  have h1 (k : Fin 4) : ‖pathSymbol 1 (unit k) (D k) - P (pathSymbol 1 (unit k) (D k)) -
      pathSymbol 1 (betaPart v m (unit k)) (D k)‖ ≤ 3 * c := by
    have h2 := pathSymbol_sub_slowValue (imQ_mul_of_slowPart_eq_zero hm hv (V := D k - Q (D k)) (by
      rw [← hQ, map_sub, hQQ, sub_self])) (unit k)
    rw [← hP] at h2
    simp only [← symbolBilin_apply, map_sub] at h2 ⊢
    have h3 : symbolBilin 1 (unit k) (D k) - P (symbolBilin 1 (unit k) (D k)) -
        symbolBilin 1 (betaPart v m (unit k)) (D k) = symbolBilin 1 (unit k) (Q (D k)) -
          P (symbolBilin 1 (unit k) (Q (D k))) -
            symbolBilin 1 (betaPart v m (unit k)) (Q (D k)) := by
      linear_combination (norm := module) h2
    have h4 := norm_slowValue_le hv hm hn (pathSymbol 1 (unit k) (Q (D k)))
    have h5 := mul_le_mul_of_nonneg_right (norm_betaPart_le hv hm (unit k)) (norm_nonneg (Q (D k)))
    rw [norm_pathSymbol (Or.inl rfl), norm_unit, one_mul] at h4
    rw [norm_unit, one_mul] at h5
    rw [h3]
    refine (norm_sub_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
    rw [symbolBilin_apply, symbolBilin_apply, norm_pathSymbol (Or.inl rfl), norm_unit, one_mul,
      norm_pathSymbol (Or.inl rfl), hP]
    have h6 := hD k
    rw [← hQ] at h6
    linarith
  rw [← hP, map_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact (norm_sum_le_of_le _ fun k _ => h1 k).trans_eq (by simp; ring)

end Algebra

section Manifold

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The derivatives of fast fields are nearly fast. -/
theorem norm_alphaPart_pathDeriv_le {a b : ℝ → Y → Fin 3 → ℝ} {q : ℝ → Y → ℍ[ℝ]}
    (ha : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => a p.1 p.2)
    (hb : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => b p.1 p.2)
    (hq : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => q p.1 p.2)
    (h : ∀ t y, imQ (a t y) * q t y = -(q t y * imQ (b t y))) {t : ℝ} {y : Y}
    (hb1 : b t y ⬝ᵥ b t y = 1) (k : ℍ[ℝ]) :
    ‖alphaPart (a t y) (b t y) (pathDeriv e q t y k)‖ ≤
      (‖pathDeriv e a t y k‖ + ‖pathDeriv e b t y k‖) * ‖q t y‖ := by
  have hc {c : ℝ → Y → Fin 3 → ℝ}
      (hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => c p.1 p.2) :
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => imQ (c p.1 p.2)) ∧
        pathDeriv e (fun t y => imQ (c t y)) t y k = imQ (pathDeriv e c t y k) := by
    refine ⟨imQCLM.contMDiff.comp hc, ?_⟩
    have h1 := pathDeriv_comp (e := e) (t := t) (y := y) (g := imQCLM)
      (hc.mdifferentiableAt (by simp)) (ContinuousLinearMap.differentiableAt _) k
    rwa [ContinuousLinearMap.fderiv] at h1
  have h1 := pathDeriv_bilin (e := e) (t := t) (y := y) (.mul ℝ ℍ[ℝ]) (f := fun t y => imQ (a t y))
    ((hc ha).1.mdifferentiableAt (by simp)) (hq.mdifferentiableAt (by simp)) k
  have h2 := pathDeriv_bilin (e := e) (t := t) (y := y) (-.mul ℝ ℍ[ℝ])
    (g := fun t y => imQ (b t y)) (hq.mdifferentiableAt (by simp))
    ((hc hb).1.mdifferentiableAt (by simp)) k
  simp only [ContinuousLinearMap.mul_apply', neg_apply, (hc ha).2, (hc hb).2, h] at h1 h2
  have h3 := congrArg (· * imQ (b t y)) (h1.symm.trans h2)
  simp only [add_mul, neg_mul, mul_assoc, imQ_mul_self_of_dotProduct_self hb1, mul_neg, mul_one,
    neg_neg] at h3
  have h4 : alphaPart (a t y) (b t y) (pathDeriv e q t y k) = (1 / 2 : ℝ) •
      ((imQ (pathDeriv e a t y k) * q t y + q t y * imQ (pathDeriv e b t y k)) * imQ (b t y)) := by
    rw [alphaPart, add_mul]
    simp only [mul_assoc]
    rw [eq_sub_of_add_eq' h3]
    module
  have h5 (c : Fin 3 → ℝ) : ‖imQ c‖ ≤ 2 * ‖c‖ := norm_imQ_le_of_abs_le fun k => norm_le_pi_norm c k
  rw [h4, norm_smul, norm_mul, norm_imQ hb1, mul_one, Real.norm_of_nonneg (by norm_num)]
  have h6 := norm_add_le (imQ (pathDeriv e a t y k) * q t y) (q t y * imQ (pathDeriv e b t y k))
  rw [norm_mul, norm_mul] at h6
  nlinarith [mul_le_mul_of_nonneg_right (h5 (pathDeriv e a t y k)) (norm_nonneg (q t y)),
    mul_le_mul_of_nonneg_right (h5 (pathDeriv e b t y k)) (norm_nonneg (q t y))]

variable [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ}

variable [CompactSpace Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)

include hu hu0 hv hvl hv1

/-- The fast value of the linearised equations on a fast variation is the symbol on the derivatives
along the planes, up to terms without derivatives. -/
theorem IsSlowAlong.exists_norm_sub_slowValue_le : ∃ C, 0 ≤ C ∧ ∀ (K ρ : ℝ) (Ω : Set (ℝ × Y))
    (m : ℝ → Y → Fin 3 → ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (W : ℝ → Y → SpinorPair), 1 ≤ K →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun p : ℝ × Y => m p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      IsSlowAlong he u v m Ω K ρ A φ → IsTestField Ω W →
      (∀ t y, slowPart (v t y) (m t y) (direction he u y) (W t y) = 0) → ∀ t y,
      ‖pathHessian he u 1 A φ W t y - slowValue (v t y) (m t y) (direction he u y)
          (pathHessian he u 1 A φ W t y) -
        ∑ k, pathSymbol 1 (unit k) (planeDeriv e v m W k t y)‖ ≤ C * K * ‖W t y‖ := by
  have hn := contMDiff_direction he u hu hu0
  choose B₁ h1 using hvl
  obtain ⟨B₂, hB₂, h2⟩ := exists_norm_pathDeriv_le he hn
  have hZ : Continuous (sliceTerm u 0 he) := (contMDiff_sliceTerm_of_direction hn (x := 0)
    ⟨contMDiff_const, contMDiff_const⟩).continuous
  obtain ⟨B, hB⟩ := (isCompact_range (hZ.norm (E := SpinorPair →L[ℝ] SpinorPair))).bddAbove
  refine ⟨12 * (1 + 2 * ∑ k : Fin 4, |B₁ [k]| + B₂) + 2 * |B| + 2, by positivity,
    fun K ρ Ω m A φ W hK hm hA hφ hsl hW hs t y => ?_⟩
  obtain ⟨P, hP⟩ : ∃ P : SpinorPair →ₗ[ℝ] SpinorPair, ∀ V, P V =
      slowValue (v t y) (m t y) (direction he u y) V :=
    ⟨(isLinearMap_slowValue _ _ _).mk', fun _ => rfl⟩
  by_cases hp : (t, y) ∈ Ω
  swap
  · rw [hW.apply_eq_zero hp, (hW.pathHessian (he := he) hu hu0 hA hφ 1).apply_eq_zero hp, ← hP,
      Finset.sum_eq_zero fun k _ => by
        rw [(hW.planeDeriv he hv hm k).apply_eq_zero hp, ← symbolBilin_apply, map_zero]]
    simp
  have hn1 := dotProduct_direction_self he u (hu0 y)
  have hm1 := hsl.dotProduct_plane t y hp
  have hs1 (t : ℝ) (y : Y) : imQ (m t y) * (W t y).fst = -((W t y).fst * imQ (v t y)) ∧
      imQ (v t y) * (W t y).snd = -((W t y).snd * imQ (direction he u y)) := by
    by_cases hp : (t, y) ∈ Ω
    · exact imQ_mul_of_slowPart_eq_zero (hsl.dotProduct_plane t y hp) (hv1 t y) (hs t y)
    · simp [hW.apply_eq_zero hp]
  have h3 (L : SpinorPair →L[ℝ] ℍ[ℝ]) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun p : ℝ × Y => L (W p.1 p.2)) ∧ ∀ k,
        L (pathDeriv e W t y k) = pathDeriv e (fun t y => L (W t y)) t y k := by
    refine ⟨L.contMDiff.comp hW.1, fun k => ?_⟩
    have h4 := pathDeriv_comp (e := e) (t := t) (y := y) (g := L)
      (hW.1.mdifferentiableAt (by simp)) (ContinuousLinearMap.differentiableAt _) k
    rw [h4, ContinuousLinearMap.fderiv]
  obtain ⟨h4, h5⟩ := h3 (WithLp.fstL 2 ℝ ℍ[ℝ] ℍ[ℝ])
  obtain ⟨h6, h7⟩ := h3 (WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ])
  have hB1 (k : Fin 4) : ‖pathDeriv e v t y (unit k)‖ ≤ ∑ k : Fin 4, |B₁ [k]| :=
    ((h1 [k] t y).trans (le_abs_self _)).trans (Finset.single_le_sum (f := fun k => |B₁ [k]|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ k))
  have h8 (k : Fin 4) : ‖slowPart (v t y) (m t y) (direction he u y) (pathDeriv e W t y (unit k))‖ ≤
      (1 + 2 * ∑ k : Fin 4, |B₁ [k]| + B₂) * K * ‖W t y‖ := by
    have i1 := (congrArg (fun q => ‖alphaPart (m t y) (v t y) q‖) (h5 (unit k))).trans_le
      (norm_alphaPart_pathDeriv_le (e := e) hm hv h4 (fun t y => (hs1 t y).1) (hv1 t y) (unit k))
    have i2 := (congrArg (fun q => ‖alphaPart (v t y) (direction he u y) q‖) (h7 (unit k))).trans_le
      (norm_alphaPart_pathDeriv_le (e := e) (t := t) hv (b := fun _ => direction he u)
        (hn.comp contMDiff_snd) h6 (fun t y => (hs1 t y).2) hn1 (unit k))
    have i3 : ‖slowPart (v t y) (m t y) (direction he u y) (pathDeriv e W t y (unit k))‖ ≤
        ‖alphaPart (m t y) (v t y) (pathDeriv e W t y (unit k)).fst‖ +
          ‖alphaPart (v t y) (direction he u y) (pathDeriv e W t y (unit k)).snd‖ := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [WithLp.prod_norm_sq_eq_of_L2, add_sq]
      exact add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl
    have i4 := (hsl.norm_plane_le t y k k hp).1
    have i5 : (‖pathDeriv e m t y (unit k)‖ + ‖pathDeriv e v t y (unit k)‖) * ‖(W t y).fst‖ ≤
        (K + ∑ k : Fin 4, |B₁ [k]|) * ‖W t y‖ :=
      mul_le_mul (add_le_add i4 (hB1 k)) (WithLp.norm_fst_le _ _) (norm_nonneg _) (by positivity)
    have i6 : (‖pathDeriv e v t y (unit k)‖ +
        ‖pathDeriv e (fun _ => direction he u) t y (unit k)‖) * ‖(W t y).snd‖ ≤
          (∑ k : Fin 4, |B₁ [k]| + B₂) * ‖W t y‖ :=
      mul_le_mul (add_le_add (hB1 k) (h2 k t y)) (WithLp.norm_snd_le _ _) (norm_nonneg _)
        (by positivity)
    refine (i3.trans (add_le_add (i1.trans i5) (i2.trans i6))).trans ?_
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have i7 : 0 ≤ ∑ k : Fin 4, |B₁ [k]| := by positivity
    nlinarith
  have h9 := norm_sum_pathSymbol_sub_le (hv1 t y) hm1 hn1 h8
  have h10 := fieldTerm_sub_slowValue hn1 (hs1 t y) (A t y) (φ t y)
  have h11 := norm_fieldTerm_le (Or.inl rfl) hn1 (betaPart (v t y) (m t y) (A t y))
    (betaPart (v t y) (direction he u y) (φ t y)) (W t y)
  have h12 := norm_slowValue_le (hv1 t y) hm1 hn1 (sliceTerm u 0 he y (W t y))
  have h13 := ((sliceTerm u 0 he y).le_opNorm (W t y)).trans
    (mul_le_mul_of_nonneg_right ((hB ⟨y, rfl⟩).trans (le_abs_self _)) (norm_nonneg _))
  have h14 := mul_le_mul_of_nonneg_right (add_le_add (hsl.norm_betaPart_le t y 0 hp).1
    (hsl.norm_betaPart_form_le (by positivity) (hv1 t y) hp)) (norm_nonneg (W t y))
  rw [← hP] at h9 h10 h12
  rw [sum_pathSymbol_planeDeriv, ← hP, pathHessian, map_add, map_add]
  generalize sliceTerm u 0 he y (W t y) = Z at *
  generalize fieldTerm 1 (direction he u y) (A t y) (φ t y) (W t y) = F at *
  generalize fieldTerm 1 (direction he u y) (betaPart (v t y) (m t y) (A t y))
    (betaPart (v t y) (direction he u y) (φ t y)) (W t y) = F' at *
  generalize ∑ k, pathSymbol 1 (unit k) (pathDeriv e W t y (unit k)) = S at *
  generalize ∑ k, pathSymbol 1 (betaPart (v t y) (m t y) (unit k)) (pathDeriv e W t y (unit k)) =
    S' at *
  have h15 : S + Z + F - (P S + P Z + P F) - S' = (S - P S - S') + (Z - P Z) + F' := by
    rw [← h10]
    abel
  rw [h15]
  have h16 := norm_add₃_le (a := S - P S - S') (b := Z - P Z) (c := F')
  have h17 := norm_sub_le Z (P Z)
  have h18 : |B| * ‖W t y‖ ≤ K * (|B| * ‖W t y‖) := le_mul_of_one_le_left (by positivity) hK
  linarith

variable [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **The fast values on fast variations**: their products with a field contain only derivatives of
the field along the planes. -/
theorem IsSlowAlong.exists_abs_integral_fast_le : ∃ C, 0 ≤ C ∧ ∀ (K ρ : ℝ) (Ω : Set (ℝ × Y))
    (m : ℝ → Y → Fin 3 → ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (W q : ℝ → Y → SpinorPair), 1 ≤ K →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun p : ℝ × Y => m p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      IsSlowAlong he u v m Ω K ρ A φ → IsTestField Ω W → IsTestField Ω q →
      (∀ t y, slowPart (v t y) (m t y) (direction he u y) (W t y) = 0) →
      |∫ p : ℝ × Y, ⟪pathHessian he u 1 A φ W p.1 p.2 - slowValue (v p.1 p.2) (m p.1 p.2)
          (direction he u p.2) (pathHessian he u 1 A φ W p.1 p.2), q p.1 p.2⟫
        ∂(volume.prod (frameVolume e))| ≤
        C * K * (pathMean e W * (pathMean e q + ∑ k, pathMean e (planeDeriv e v m q k))) := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_norm_sub_slowValue_le (he := he) hu hu0 hv hvl hv1
  obtain ⟨C₂, hC₂, h2⟩ := exists_abs_integral_planeDeriv_le he hv hvl hv1
  refine ⟨C₁ + 4 * C₂ + 1, by positivity, fun K ρ Ω m A φ W q hK hm hA hφ hsl hW hq hs => ?_⟩
  have hn := contMDiff_direction he u hu hu0
  have hL := hW.pathHessian (he := he) hu hu0 hA hφ 1
  obtain ⟨X, hX⟩ : ∃ X : ℝ → Y → SpinorPair, X = fun t y => pathHessian he u 1 A φ W t y -
    slowValue (v t y) (m t y) (direction he u y) (pathHessian he u 1 A φ W t y) := ⟨_, rfl⟩
  have hXt : IsTestField Ω X := by
    have h3 := hL.slowHalf hv hm hn (-1)
    simp only [slowHalf, if_neg (by norm_num : ¬(0 : ℝ) < -1)] at h3
    rw [hX]
    exact ⟨hL.1.sub h3.1, hL.2.1.sub h3.2.1,
      (tsupport_sub _ _).trans (Set.union_subset hL.2.2 h3.2.2)⟩
  obtain ⟨B, hB⟩ : ∃ B : Fin 4 → SpinorPair →L[ℝ] SpinorPair →L[ℝ] ℝ,
      ∀ k V W, B k V W = ⟪pathSymbol 1 (unit k) V, W⟫ :=
    ⟨fun k => (innerSL ℝ (E := SpinorPair)).comp (symbolBilin 1 (unit k)), fun _ _ _ => rfl⟩
  have hBb (k : Fin 4) (V W : SpinorPair) : |B k V W| ≤ ‖V‖ * ‖W‖ := by
    have h3 := abs_real_inner_le_norm (pathSymbol 1 (unit k) V) W
    rwa [norm_pathSymbol (Or.inl rfl), norm_unit, one_mul, ← hB] at h3
  obtain ⟨f, hf⟩ : ∃ f : Fin 4 → ℝ → Y → ℝ, f = fun k t y => B k (W t y) (q t y) := ⟨_, rfl⟩
  have hft (k : Fin 4) : IsTestField Ω (f k) := by
    rw [hf]
    exact hW.bilin (B k) hq.1
  have hfd (k : Fin 4) (t : ℝ) (y : Y) : planeDeriv e v m (f k) k t y =
      B k (planeDeriv e v m W k t y) (q t y) + B k (W t y) (planeDeriv e v m q k t y) := by
    rw [hf]
    exact pathDeriv_bilin (B k) (hW.1.mdifferentiableAt (by simp))
      (hq.1.mdifferentiableAt (by simp)) _
  have h3 (t : ℝ) (y : Y) : |⟪X t y, q t y⟫ - ∑ k, planeDeriv e v m (f k) k t y| ≤
      C₁ * K * (‖W t y‖ * ‖q t y‖) + ∑ k, ‖W t y‖ * ‖planeDeriv e v m q k t y‖ := by
    have h4 := h1 K ρ Ω m A φ W hK hm hA hφ hsl hW hs t y
    have h5 : ⟪X t y, q t y⟫ - ∑ k, planeDeriv e v m (f k) k t y =
        ⟪X t y - ∑ k, pathSymbol 1 (unit k) (planeDeriv e v m W k t y), q t y⟫ -
          ∑ k, B k (W t y) (planeDeriv e v m q k t y) := by
      simp only [hfd, Finset.sum_add_distrib, inner_sub_left, sum_inner, hB]
      ring
    rw [h5]
    refine (abs_sub _ _).trans (add_le_add ((abs_real_inner_le_norm _ _).trans ?_)
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => hBb k _ _)))
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [hX]
    exact h4
  suffices h4 : |∫ p : ℝ × Y, ⟪X p.1 p.2, q p.1 p.2⟫ ∂(volume.prod (frameVolume e))| ≤
      (C₁ + 4 * C₂ + 1) * K * (pathMean e W * (pathMean e q +
        ∑ k, pathMean e (planeDeriv e v m q k))) by rwa [hX] at h4
  have hqt (k : Fin 4) := hq.planeDeriv he hv hm k
  have i1 : Integrable (fun p : ℝ × Y => ⟪X p.1 p.2, q p.1 p.2⟫) (volume.prod (frameVolume e)) :=
    (hXt.bilin (innerSL ℝ (E := SpinorPair)) hq.1).integrable he
  have i2 (k : Fin 4) := ((hft k).planeDeriv he hv hm k).integrable he
  have i3 := hW.integrable_norm_mul_norm he hq.1.continuous
  have i4 (k : Fin 4) := hW.integrable_norm_mul_norm he (hqt k).1.continuous
  have i5 := integrable_finsetSum Finset.univ fun k _ => i2 k
  have i6 := integrable_finsetSum Finset.univ fun k _ => i4 k
  have h4 : ∫ p : ℝ × Y, ⟪X p.1 p.2, q p.1 p.2⟫ ∂(volume.prod (frameVolume e)) =
      (∫ p : ℝ × Y, (⟪X p.1 p.2, q p.1 p.2⟫ - ∑ k, planeDeriv e v m (f k) k p.1 p.2)
        ∂(volume.prod (frameVolume e))) +
          ∑ k, ∫ p : ℝ × Y, planeDeriv e v m (f k) k p.1 p.2 ∂(volume.prod (frameVolume e)) := by
    rw [integral_sub i1 i5, integral_finsetSum _ fun k _ => i2 k, sub_add_cancel]
  have h5 : |∫ p : ℝ × Y, (⟪X p.1 p.2, q p.1 p.2⟫ - ∑ k, planeDeriv e v m (f k) k p.1 p.2)
      ∂(volume.prod (frameVolume e))| ≤ C₁ * K * (pathMean e W * pathMean e q) +
        ∑ k, pathMean e W * pathMean e (planeDeriv e v m q k) := by
    refine abs_integral_le_integral_abs.trans ((integral_mono (i1.sub' i5).abs
      ((i3.const_mul (C₁ * K)).add i6) fun p => h3 p.1 p.2).trans ?_)
    simp only [Pi.add_apply]
    rw [integral_add (i3.const_mul _) i6, integral_const_mul, integral_finsetSum _ fun k _ => i4 k]
    exact add_le_add (mul_le_mul_of_nonneg_left (hW.integral_norm_mul_norm_le he hq)
      (by positivity)) (Finset.sum_le_sum fun k _ => hW.integral_norm_mul_norm_le he (hqt k))
  have h6 (k : Fin 4) : |∫ p : ℝ × Y, planeDeriv e v m (f k) k p.1 p.2
      ∂(volume.prod (frameVolume e))| ≤ C₂ * K * (pathMean e W * pathMean e q) := by
    refine (h2 K Ω m (f k) k hK hm (fun t y hp => ⟨hsl.dotProduct_plane t y hp, fun i =>
      (hsl.norm_plane_le t y i i hp).1⟩) (hft k)).trans (mul_le_mul_of_nonneg_left
        ((integral_mono ((hft k).integrable he).abs i3 fun p => ?_).trans
          (hW.integral_norm_mul_norm_le he hq)) (by positivity))
    rw [hf]
    exact hBb k _ _
  have h7 := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans (Finset.sum_le_sum fun k _ => h6 k)
  rw [h4]
  refine (abs_add_le _ _).trans ((add_le_add h5 h7).trans ?_)
  have hw0 := pathMean_nonneg (e := e) W
  have hq0 := pathMean_nonneg (e := e) q
  have hx0 : 0 ≤ ∑ k, pathMean e (planeDeriv e v m q k) :=
    Finset.sum_nonneg fun k _ => pathMean_nonneg _
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  generalize pathMean e W = a at *
  generalize pathMean e q = b at *
  generalize ∑ k, pathMean e (planeDeriv e v m q k) = x at *
  have h8 : a * x ≤ K * (a * x) := le_mul_of_one_le_left (by positivity) hK
  have h9 : 0 ≤ K * (a * b) := by positivity
  have h10 : 0 ≤ (C₁ + 4 * C₂) * (K * (a * x)) := by positivity
  push_cast
  linarith

end Manifold

end SeibergWitten.VortexSurface
