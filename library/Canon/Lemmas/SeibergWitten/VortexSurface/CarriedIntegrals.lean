/-
Integrals over holomorphic curves that isometries carry to each other.
-/
import Canon.Lemmas.Manifold.CoordinateMapVolume
import Canon.Lemmas.SeibergWitten.VortexSurface.WideLift

/-!
# Integrals over carried curves

An isometry carries the zeros of a section to those of another one. If the lengths of the sections
and the feet correspond to each other, then so do the integrals over the curves. So functions on a
wide strip are fields along one curve if they are along the other one.

## Main results

* `SeibergWitten.VortexSurface.measurePreserving_of_abs_det_eq_one`: the volumes correspond.
* `SeibergWitten.VortexSurface.curveIntegral_comp`: the integrals over the curves are the same.
* `SeibergWitten.VortexSurface.IsWideLift.carried`: functions on a wide strip.
-/

open Filter Manifold MeasureTheory Set
open SeibergWitten.DiscSurface SeibergWitten.LargeField
open scoped BoundedContinuousFunction ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y Y' : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [TopologicalSpace Y'] [CompactSpace Y']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y'] [MeasurableSpace Y']
  [BorelSpace Y'] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {e' : Fin 3 → (y : Y') → TangentSpace (𝓡 3) y} {j : Y' ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
  {R : Y' → Matrix (Fin 3) (Fin 3) ℝ}

/-- A diffeomorphism that carries one frame to the other one, up to matrices of determinant one in
absolute value, carries the volume of the first frame to the one of the second. -/
theorem measurePreserving_of_abs_det_eq_one
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hR : ∀ y, |(R y).det| = 1)
    (hj : ∀ y i, mfderiv (𝓡 3) (𝓡 3) j y (e' i y) = ∑ k, R y i k • e k (j y)) :
    MeasurePreserving j (frameVolume e') (frameVolume e) := by
  rw [← frameVolume_matrix_smul_of_abs_det_eq_one he fun x => hR (j.symm x)]
  exact measurePreserving_of_diffeomorph fun y i => by
    rw [hj]
    simp only [j.symm_apply_apply]

variable {σ : ℝ → Y → ℍ[ℝ]} {σ' : ℝ → Y' → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y}
  {foot' : ℝ × Y' → ℝ × Y'}

/-- **Integrals over carried curves** are the ones over the curve. -/
theorem curveIntegral_comp (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ) (hR : ∀ y, |(R y).det| = 1)
    (hj : ∀ y i, mfderiv (𝓡 3) (𝓡 3) j y (e' i y) = ∑ k, R y i k • e k (j y))
    (hσ : ∀ t y, ‖σ' t y‖ = ‖σ t (j y)‖)
    (hf : ∀ p, Prod.map id j (foot' p) = foot (Prod.map id j p)) (f : ℝ → Y → ℝ) :
    curveIntegral e' σ' foot' (fun t y => f t (j y)) = curveIntegral e σ foot f := by
  have := j.toHomeomorph.compactSpace
  have := isFiniteMeasure_frameVolume he
  have := isFiniteMeasure_frameVolume he'
  have h1 : MeasurePreserving (Prod.map id j) (volume.prod (frameVolume e'))
      (volume.prod (frameVolume e)) :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod (measurePreserving_of_abs_det_eq_one he hR hj)
  have h2 : MeasurableEmbedding (Prod.map id j : ℝ × Y' → ℝ × Y) :=
    ((Homeomorph.refl ℝ).prodCongr j.toHomeomorph).measurableEmbedding
  have h3 (p : ℝ × Y') : f (foot' p).1 (j (foot' p).2) =
      f (foot (Prod.map id j p)).1 (foot (Prod.map id j p)).2 := by
    rw [← hf]
    rfl
  unfold curveIntegral
  refine congrArg (limUnder (𝓝[>] 0)) (funext fun r => congrArg _ ?_)
  simp only [h3, hσ]
  exact h1.setIntegral_preimage_emb h2 (fun p => f (foot p).1 (foot p).2) {p | ‖σ p.1 p.2‖ < r}

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ} {g : ℕ} {r ℓ K K' d : ℝ}
  {Z : Set ℂ} {p q : Fin g → Bool → ℝ} {u : (y : Y) → TangentSpace (𝓡 3) y}
  {u' : (y : Y') → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {v' : ℝ → Y' → Fin 3 → ℝ}
  {Ω : Set (ℝ × Y)} {Ω' : Set (ℝ × Y')} {P B : ℝ → Y → ℍ[ℝ]} {P' B' : ℝ → Y' → ℍ[ℝ]}
  {π : ℝ × Y → ℂ} {L L' : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
  {L₁ L₁' : ℝ × Y' → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
  {S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
  {m c : Fin g → ℝ × ℝ →ᵇ ℝ}
  {A C : ℂ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}

/-- The integrals of the carried fields of functions on a strip are bounded by those of the
functions. -/
theorem IsStripLift.curveIntegral_comp_le {W : Fin g → Set ℂ}
    {A' : ℂ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
    (h : IsStripLift he u v Ω σ P B d foot K W π L L' A A' C)
    (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ) (hR : ∀ y, |(R y).det| = 1)
    (hj : ∀ y i, mfderiv (𝓡 3) (𝓡 3) j y (e' i y) = ∑ k, R y i k • e k (j y))
    (hσ : ∀ t y, ‖σ' t y‖ = ‖σ t (j y)‖)
    (hf : ∀ p, Prod.map id j (foot' p) = foot (Prod.map id j p)) {M : Y' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hM : Continuous fun p : Y' × ℍ[ℝ] => (M p.1).symm p.2)
    (hL : ∀ t y b, L₁ (t, y) b = M y (L (t, j y) b) ∧ L₁' (t, y) b = M y (L' (t, j y) b))
    {φ : ℝ → Y' → ℍ[ℝ]} (hφ : Continuous fun p : ℝ × Y' => φ p.1 p.2)
    {a : ℂ → EuclideanSpace ℂ (Fin g)} (ha : ∀ i, IsPlaneTest (W i) fun z => a z i)
    (h0 : (∀ t y, σ' t y = 0 → φ t y = L₁ (t, y) (a (π (t, j y)))) ∨
      ∀ t y, σ' t y = 0 → φ t y = L₁' (t, y) (a (π (t, j y)))) :
    curveIntegral e' σ' foot' (fun t y => ‖φ t y‖ ^ 2) ≤ K * ∫ z, ‖a z‖ ^ 2 := by
  have h1 := h.curveIntegral_le (fun t y => (M (j.symm y)).symm (φ t (j.symm y)))
    (hM.comp ((j.symm.continuous.comp continuous_snd).prodMk
      (hφ.comp (continuous_fst.prodMk (j.symm.continuous.comp continuous_snd))))) a ha
    (h0.imp (fun h0 t y hy => ?_) fun h0 t y hy => ?_)
  · rw [← curveIntegral_comp he he' hR hj hσ hf] at h1
    simpa only [LinearIsometryEquiv.norm_map, j.symm_apply_apply] using h1
  all_goals
    have h2 : σ' t (j.symm y) = 0 := by
      rw [← norm_eq_zero, hσ, j.apply_symm_apply, hy, norm_zero]
    rw [h0 t _ h2]
    simp only [hL, LinearIsometryEquiv.symm_apply_apply, j.apply_symm_apply]

/-- **Functions on a wide strip** are fields along a carried curve as along the curve itself. -/
theorem IsWideLift.carried (h : IsWideLift r ℓ Z p q he u v Ω σ P B d foot K π L L' S m c A C)
    (hR : ∀ y, |(R y).det| = 1)
    (hj : ∀ y i, mfderiv (𝓡 3) (𝓡 3) j y (e' i y) = ∑ k, R y i k • e k (j y))
    (hσ : ∀ t y, ‖σ' t y‖ = ‖σ t (j y)‖)
    (hf : ∀ p, Prod.map id j (foot' p) = foot (Prod.map id j p)) {M : Y' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hL : ∀ t y b, L₁ (t, y) b = M y (L (t, j y) b) ∧ L₁' (t, y) b = M y (L' (t, j y) b))
    (h' : IsStripLift he' u' v' Ω' σ' P' B' d foot' K' (stripPart r Z q)
      (π ∘ Prod.map id j) L₁ L₁' (fun _ => -(Complex.I • .id ℝ (EuclideanSpace ℂ (Fin g)))) A C) :
    IsWideLift r ℓ Z p q he' u' v' Ω' σ' P' B' d foot' K (π ∘ Prod.map id j) L₁ L₁' S m c A C := by
  have h1 := curveIntegral_comp he he' hR hj hσ hf
  have h2 (a : ℂ → EuclideanSpace ℂ (Fin g)) : curveIntegral e' σ' foot'
      (fun t y => ‖L₁ (t, y) (a ((π ∘ Prod.map id j) (t, y)))‖ ^ 2) =
        curveIntegral e σ foot fun t y => ‖L (t, y) (a (π (t, y)))‖ ^ 2 := by
    rw [← h1]
    simp only [hL, LinearIsometryEquiv.norm_map]
    rfl
  have h3 (a : ℂ → EuclideanSpace ℂ (Fin g)) : curveIntegral e' σ' foot'
      (fun t y => ‖L₁' (t, y) (a ((π ∘ Prod.map id j) (t, y)))‖ ^ 2) =
        curveIntegral e σ foot fun t y => ‖L' (t, y) (a (π (t, y)))‖ ^ 2 := by
    rw [← h1]
    simp only [hL, LinearIsometryEquiv.norm_map]
    rfl
  refine ⟨⟨K', h'⟩, fun ha hac hs => (h2 _).symm ▸ h.integral_le ha hac hs,
    fun ha hac hs => (h3 _).symm ▸ h.curveIntegral_value_le ha hac hs,
    fun ha hac hs h0 => (h2 _).symm ▸ h.curveIntegral_edge_le ha hac hs h0, h.continuousOn,
    h.eq_page, h.norm_layer_le, fun {t y} h0 i hi hi' => ?_⟩
  have h4 : σ t (j y) = 0 := norm_eq_zero.1 ((hσ t y).symm.trans (norm_eq_zero.2 h0))
  obtain ⟨k, hk, h5⟩ := h.exists_eq h4 hi hi'
  exact ⟨k, hk, fun a b hab => by simp only [hL, h5 a b hab, and_self]⟩

end SeibergWitten.VortexSurface
