/-
Nearly parallel unit quaternions in comparable frames.
-/
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.CellCover
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.ChangeOfFrame
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.NearlyParallel

/-!
# Nearly parallel unit quaternions in comparable frames

The nearly parallel unit quaternions exist with one constant for all frames which are bounded in
terms of a given one, and whose inverses are: the components of forms and of derivatives change by
the matrices between the frames.

## Main result

* `SeibergWitten.FlowAsymptotics.exists_nearlyParallel_of_isComparable`
-/

open scoped Manifold ContDiff Quaternion Matrix
open Set Manifold MonopoleFloer

noncomputable section

namespace SeibergWitten.FlowAsymptotics

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e e' : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)

/-- The zero field has the direction zero. -/
private theorem direction_zero : direction he 0 = 0 :=
  funext fun x => funext fun i => by simp [direction]

/-- The curvature of a connection in another frame. -/
theorem abs_starCurvature_mulVec_le {u u' : (x : Y) → TangentSpace (𝓡 3) x}
    (h : direction he' u' = direction he u) {K R : ℝ} {y : Y}
    (hM : ∀ i j, |frameMatrix he e' y i j| ≤ K) {a : Y → Fin 3 → ℝ}
    (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) (hR : ∀ k, |starCurvature he u a y k| ≤ R)
    (k : Fin 3) :
    |starCurvature he' u' (fun y => frameMatrix he e' y *ᵥ a y) y k| ≤ 9 * K ^ 2 * R := by
  set β : Fin 3 → Fin 3 → ℝ := curvature he u y (a y) fun i j => frameDeriv e i (fun z => a z j) y
  have h2 (i l : Fin 3) : β l i = -β i l := curvature_swap ..
  have h3 (i l : Fin 3) : |β i l| ≤ R := by
    have h4 (i : Fin 3) : β i i = 0 := by linarith [h2 i i]
    have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR 0)
    obtain h | ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ :
        i = l ∨ ∃ k : Fin 3, (i = k + 1 ∧ l = k + 2) ∨ i = k + 2 ∧ l = k + 1 := by
      revert i l
      decide
    · rwa [h, h4, abs_zero]
    · exact hR k
    · rw [h2, abs_neg]
      exact hR k
  rw [starCurvature_mulVec he he' h ha y k]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (3 * (K ^ 2 * R))
    fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (K ^ 2 * R)
      fun l _ => ?_).trans_eq (by simp))).trans_eq (by simp; ring))
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hM 0 0)
  rw [abs_mul, abs_mul, sq]
  exact mul_le_mul (mul_le_mul (hM ..) (hM ..) (abs_nonneg _) hK0) (h3 i l) (abs_nonneg _)
    (by positivity)

/-- The exterior derivative of a one-form in another frame. -/
theorem abs_frameCurl_mulVec_le {K R : ℝ} {y : Y} (hM : ∀ i j, |frameMatrix he e' y i j| ≤ K)
    {a : Y → Fin 3 → ℝ} (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a)
    (hR : ∀ k, |frameCurl he (fun k y => a y k) k y| ≤ R) (k : Fin 3) :
    |frameCurl he' (fun k y => (frameMatrix he e' y *ᵥ a y) k) k y| ≤ 9 * K ^ 2 * R := by
  have h {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (a : Y → Fin 3 → ℝ)
      (k : Fin 3) : starCurvature he 0 a y k = frameCurl he (fun k y => a y k) k y := by
    simp [starCurvature, curvature, frameCurl, direction_zero]
  rw [← h he']
  exact abs_starCurvature_mulVec_le he he' ((direction_zero he').trans (direction_zero he).symm) hM
    ha (fun k => (h he a k).symm ▸ hR k) k

/-- The twisted derivative in another frame. -/
theorem norm_twistedDeriv_mulVec_le {K R : ℝ} {n σ : Y → ℍ[ℝ]} {a : Y → Fin 3 → ℝ} {y : Y}
    (hM : ∀ i j, |frameMatrix he e' y i j| ≤ K)
    (hR : ∀ k, ‖twistedDeriv e n (fun k y => a y k) k σ y‖ ≤ R) (k : Fin 3) :
    ‖twistedDeriv e' n (fun k y => (frameMatrix he e' y *ᵥ a y) k) k σ y‖ ≤ 3 * (K * R) := by
  have h1 : twistedDeriv e' n (fun k y => (frameMatrix he e' y *ᵥ a y) k) k σ y =
      ∑ j, frameMatrix he e' y k j • twistedDeriv e n (fun k y => a y k) j σ y := by
    simp only [twistedDeriv, frameDeriv_eq_sum_frameMatrix_smul he e', Matrix.mulVec, dotProduct,
      smul_sub, Finset.sum_sub_distrib, Finset.sum_smul, smul_smul]
  rw [h1]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (K * R) fun j _ => ?_).trans_eq
    (by simp))
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (hM k j) (hR j) (norm_nonneg _) ((abs_nonneg _).trans (hM k j))

variable [T2Space Y] [CompactSpace Y]

/-- **Nearly parallel unit quaternions that extend a given function**, with one constant for
comparable frames. -/
theorem exists_nearlyParallel_of_isComparable {n : Y → ℍ[ℝ]}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ n) (hn1 : ∀ y, n y * n y = -1) (K : ℝ) :
    ∃ C : ℝ, ∀ {e'} (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ),
      IsComparable he he' K → ∀ r ≥ 1, ∀ a : Fin 3 → Y → ℝ,
        (∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (a k)) → (∀ k y, |frameCurl he' a k y| ≤ K * r ^ 2) →
        ∀ σ : Y → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ σ → (∀ y, ‖σ y‖ ≤ K) →
          (∀ k y, ‖twistedDeriv e' n a k σ y‖ ≤ K * r) →
          ∃ h ∈ InstantonFloer.Closed.gaugeGroup Y,
            (∀ k y, ‖twistedDeriv e' n a k h y‖ ≤ C * r) ∧
              ∀ y, 1 / 2 < ‖σ y‖ → h y = ‖σ y‖⁻¹ • σ y := by
  obtain ⟨C, hC⟩ := exists_nearlyParallel_of_norm_le he hn hn1
    (max K (max (9 * K ^ 2 * K) (3 * (K * K))))
  refine ⟨3 * (K * C), fun {e'} he' hK r hr a ha hcurl σ hσ hσK hσd => ?_⟩
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  set b : Y → Fin 3 → ℝ := fun y => frameMatrix he' e y *ᵥ fun k => a k y with hb
  have hb1 (k : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => b y k := by
    simp only [hb, Matrix.mulVec, dotProduct]
    exact contMDiff_finsetSum fun j _ => (contMDiff_frameMatrix he' he k j).mul (ha j)
  have hab : a = fun k y => (frameMatrix he e' y *ᵥ b y) k := by
    funext k y
    have h1 : frameMatrix he e' y * frameMatrix he' e y = 1 := by
      ext i l
      rw [Matrix.mul_apply, frameMatrix_mul_frameMatrix he' he, Matrix.one_apply]
    rw [hb, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  have h1 (k : Fin 3) (y : Y) : |frameCurl he (fun k y => b y k) k y| ≤
      max K (max (9 * K ^ 2 * K) (3 * (K * K))) * r ^ 2 := by
    refine (abs_frameCurl_mulVec_le he' he (hK.matrix_symm_le y) (contMDiff_pi_space.2 ha)
      (hcurl · y) k).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (sq_nonneg r)
  have h2 (k : Fin 3) (y : Y) : ‖twistedDeriv e n (fun k y => b y k) k σ y‖ ≤
      max K (max (9 * K ^ 2 * K) (3 * (K * K))) * r := by
    refine (norm_twistedDeriv_mulVec_le he' (hK.matrix_symm_le y) (hσd · y) k).trans ?_
    rw [← mul_assoc, ← mul_assoc, mul_assoc 3]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hr0
  obtain ⟨h, hh, hhd, hhσ⟩ := hC r hr (fun k y => b y k) hb1 h1 σ hσ
    (fun y => (hσK y).trans (le_max_left _ _)) h2
  refine ⟨h, hh, fun k y => ?_, hhσ⟩
  rw [hab]
  exact (norm_twistedDeriv_mulVec_le he (hK.matrix_le y) (hhd · y) k).trans_eq (by ring)

end SeibergWitten.FlowAsymptotics
