/-
Two-forms on a three-manifold in holomorphic coordinates of the product with the line.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.InverseBox
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CrossForm

/-!
# Two-forms without a part along the time

On the product of the line and a three-manifold we look at two-forms that vanish in the direction of
the line. Their products with one-forms on the three-manifold are densities. We write them in
holomorphic coordinates whose first coordinate contains the time.

## Main results

* `EmbeddedContact.integral_eq_setIntegral`: integrals in coordinates.
* `SeibergWitten.HeegaardPlug.ExactField.abs_det_boxMatrix_mul_dotProduct`: the products in
  coordinates.
-/

open Complex EmbeddedContact Manifold MeasureTheory Set SeibergWitten.VortexSurface
open scoped ContDiff Matrix

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

/-- **Integrals in coordinates** of functions that vanish elsewhere. -/
theorem integral_eq_setIntegral (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {X : M → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3)}
    {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {Φ : ℂ × ℂ → ℝ × M} {V : Set (ℂ × ℂ)} (hV : IsOpen V)
    (hΦ : IsBox X V Φ J) {k : ℝ × M → ℝ} {ψ : ℂ × ℂ → ℝ} (hψ : ContinuousOn ψ V)
    (hk : ∀ p ∈ V, |(boxMatrix he Φ p).det| * k (Φ p) = ψ p) (h0 : ∀ x ∉ Φ '' V, k x = 0) :
    ∫ x, k x ∂(MeasureTheory.volume : Measure ℝ).prod (frameVolume e) = ∫ p in V, ψ p := by
  have hsc : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  set f := (hΦ.chart hV).symm
  have hne (p) (hp : p ∈ V) : |(boxMatrix he Φ p).det| ≠ 0 :=
    abs_ne_zero.2 (isUnit_det_boxMatrix he (hΦ.injective_boxDeriv p hp)).ne_zero
  have hc : ContinuousOn k (Φ '' V) := by
    refine ((hψ.div (continuousOn_det_boxMatrix he hV hΦ.contMDiffOn).abs hne).comp
      f.continuousOn_symm fun x hx => f.map_target hx).congr fun x hx => ?_
    obtain ⟨p, hp, rfl⟩ := hx
    have h1 : f.symm (Φ p) = p := f.left_inv hp
    rw [Function.comp_apply, h1, Pi.div_apply, ← hk p hp, mul_div_cancel_left₀ _ (hne p hp)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0, setIntegral_image_eq he hV
    hΦ.contMDiffOn hV.measurableSet subset_rfl hΦ.injOn hΦ.injective_boxDeriv
    (hc.aestronglyMeasurable f.open_target.measurableSet)]
  exact setIntegral_congr_fun hV.measurableSet hk

end EmbeddedContact

namespace SeibergWitten.HeegaardPlug.ExactField

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (E : ExactField o)
  (τ : ℝ × M → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ)

/-- The determinant of holomorphic coordinates, for the derivative `(a, X)` of the second one. -/
private theorem det_eq (v X : Fin 3 → ℝ) (a b : ℝ) : (Matrix.of ![![0, 1, a, b],
    ![(-v) 0, 0, X 0, (a • v + v ⨯₃ X) 0], ![(-v) 1, 0, X 1, (a • v + v ⨯₃ X) 1],
      ![(-v) 2, 0, X 2, (a • v + v ⨯₃ X) 2]]).det = (v ⨯₃ X) ⬝ᵥ (v ⨯₃ X) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Matrix.det_fin_three]
  simp [cross_apply, dotProduct, Fin.sum_univ_three, Fin.succAbove]
  ring

/-- The product in the same coordinates. -/
private theorem cross_mul_dotProduct (v X B η : Fin 3 → ℝ) (a : ℝ) :
    (v ⨯₃ X) ⬝ᵥ (v ⨯₃ X) * (η ⬝ᵥ B) = (η ⬝ᵥ v) * (B ⬝ᵥ (X ⨯₃ (a • v + v ⨯₃ X))) +
      (η ⬝ᵥ X) * (B ⬝ᵥ ((-v) ⨯₃ (a • v + v ⨯₃ X))) -
        (η ⬝ᵥ (a • v + v ⨯₃ X)) * (B ⬝ᵥ ((-v) ⨯₃ X)) := by
  simp only [cross_apply, dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, Pi.neg_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- **The product** of a one-form and a two-form that vanishes in the direction of the time, in
holomorphic coordinates. -/
theorem abs_det_boxMatrix_mul_dotProduct {Φ : ℂ × ℂ → ℝ × M} {p : ℂ × ℂ}
    (hΦ : ∀ u, boxDeriv Φ p (I • u) = leftMul E.isFrame E.field (Φ p).2 (boxDeriv Φ p u))
    (ht : boxDeriv Φ p (I, 0) = (1, 0)) (hτ : ∀ w, τ (Φ p) ![(1, 0), w] = 0) (η : Fin 3 → ℝ) :
    |(boxMatrix E.isFrame Φ p).det| * (η ⬝ᵥ fun k => τ (Φ p)
      ![(0, E.frame (k + 1) (Φ p).2), (0, E.frame (k + 2) (Φ p).2)]) =
        (η ⬝ᵥ E.field (Φ p).2) * boxForm Φ τ p ![(0, 1), (0, I)] +
          (η ⬝ᵥ E.coord (Φ p).2 (boxDeriv Φ p (0, 1)).2) * boxForm Φ τ p ![(1, 0), (0, I)] -
            (η ⬝ᵥ E.coord (Φ p).2 (boxDeriv Φ p (0, I)).2) * boxForm Φ τ p ![(1, 0), (0, 1)] := by
  set y := (Φ p).2
  set v := E.field y
  set X := E.coord y (boxDeriv Φ p (0, 1)).2
  set a := (boxDeriv Φ p (0, 1)).1
  set B : Fin 3 → ℝ := fun k => τ (Φ p) ![(0, E.frame (k + 1) y), (0, E.frame (k + 2) y)]
  let u (s : ℝ) (c : Fin 3 → ℝ) : ℝ × EuclideanSpace ℝ (Fin 3) := (s, E.vector c y)
  have h1 : boxDeriv Φ p (1, 0) = u 0 (-v) := by
    have h2 : ((1, 0) : ℂ × ℂ) = -(I • (I, 0)) := by simp
    have h3 : E.vector (-v) y = -E.vector v y := by
      rw [← E.coord_symm_apply, ← E.coord_symm_apply, map_neg]
    have h4 : E.coord y (0 : EuclideanSpace ℝ (Fin 3)) = 0 := map_zero (E.coord y)
    rw [h2, map_neg, hΦ, ht, E.leftMul_eq, h4]
    refine Prod.ext ?_ ?_
    · change -(-(v ⬝ᵥ 0)) = 0
      simp
    · change -E.vector ((1 : ℝ) • v + v ⨯₃ 0) y = E.vector (-v) y
      rw [map_zero, add_zero, one_smul, h3]
  have h2 : boxDeriv Φ p (0, I) = u (-(v ⬝ᵥ X)) (a • v + v ⨯₃ X) := by
    have h3 : ((0, I) : ℂ × ℂ) = I • (0, 1) := by simp
    rw [h3, hΦ]
    exact E.leftMul_eq y _
  have h3 : boxDeriv Φ p (0, 1) = u a X := Prod.ext rfl (E.vector_coord y _).symm
  have h4 (s : ℝ) (c : Fin 3 → ℝ) : E.coord y (u s c).2 = c := E.coord_vector y c
  have h5 (s t : ℝ) (c d : Fin 3 → ℝ) : τ (Φ p) ![u s c, u t d] = B ⬝ᵥ (c ⨯₃ d) := by
    have h6 (s : ℝ) (c : Fin 3 → ℝ) : u s c = s • ((1, 0) : ℝ × EuclideanSpace ℝ (Fin 3)) +
        ∑ k, c k • ((0, E.frame k y) : ℝ × EuclideanSpace ℝ (Fin 3)) := by
      refine Prod.ext (by simp [u, Prod.fst_sum]) ?_
      simp only [Prod.snd_add, Prod.smul_mk, smul_zero, Prod.snd_sum, zero_add]
      rfl
    obtain ⟨b, hb⟩ := exists_pairing (E := ℝ × EuclideanSpace ℝ (Fin 3))
    have h7 (w) : b (τ (Φ p)) w (1, 0) = 0 := by rw [hb, form_swap, hτ, neg_zero]
    refine Eq.trans ?_ (twoForm_sum_smul (τ (Φ p))
      (fun k => ((0, E.frame k y) : ℝ × EuclideanSpace ℝ (Fin 3))) c d)
    rw [h6, h6, ← hb, ← hb]
    simp only [map_add, map_smul, add_apply, smul_apply, h7, hb _ (1, 0), hτ, smul_zero, zero_add]
  have hm : boxMatrix E.isFrame Φ p = Matrix.of ![![0, 1, a, -(v ⬝ᵥ X)],
      ![(-v) 0, 0, X 0, (a • v + v ⨯₃ X) 0], ![(-v) 1, 0, X 1, (a • v + v ⨯₃ X) 1],
      ![(-v) 2, 0, X 2, (a • v + v ⨯₃ X) 2]] := by
    have h6 (w : ℂ × ℂ) (k : Fin 3) :
        boxForms E.isFrame Φ p k.succ w = E.coord y (boxDeriv Φ p w).2 k := rfl
    have h7 (w : ℂ × ℂ) : boxForms E.isFrame Φ p 0 w = (boxDeriv Φ p w).1 := rfl
    have h8 : E.coord y (0 : EuclideanSpace ℝ (Fin 3)) = 0 := map_zero (E.coord y)
    ext i j
    rw [boxMatrix, Matrix.of_apply, Matrix.of_apply, coe_boxBasis]
    refine Fin.cases ?_ (fun k => ?_) i
    · rw [h7]
      fin_cases j
      · exact congrArg Prod.fst h1
      · exact congrArg Prod.fst ht
      · rfl
      · exact congrArg Prod.fst h2
    · rw [h6]
      fin_cases j
      · change E.coord y (boxDeriv Φ p (1, 0)).2 k = _
        rw [h1, h4]
        fin_cases k <;> rfl
      · change E.coord y (boxDeriv Φ p (I, 0)).2 k = _
        rw [ht, h8]
        fin_cases k <;> rfl
      · fin_cases k <;> rfl
      · change E.coord y (boxDeriv Φ p (0, I)).2 k = _
        rw [h2, h4]
        fin_cases k <;> rfl
  rw [hm, det_eq, abs_of_nonneg (Finset.sum_nonneg fun k _ => mul_self_nonneg _),
    cross_mul_dotProduct v X B η a]
  simp only [boxForm, comp_apply_pair, h1, h2, h3, h4, h5]

end SeibergWitten.HeegaardPlug.ExactField
