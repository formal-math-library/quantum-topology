/-
Modes along holomorphic curves in common coordinates.
-/
import Canon.Lemmas.Manifold.FrameIdentification
import Canon.Lemmas.SeibergWitten.VortexSurface.StripOperators
import Canon.Lemmas.SeibergWitten.VortexSurface.WideCurve

/-!
# Modes in common coordinates

The modes of a holomorphic curve at a point depend only on the curve near this point. If open sets
of two manifolds are identified such that the frames and the curves there agree, then the modes
agree, too.

## Main results

* `SeibergWitten.VortexSurface.pathDeriv_eq_of_isFrameIdentification`: derivatives of paths.
* `SeibergWitten.VortexSurface.unitMode_eq_of_isFrameIdentification`: modes of both types.
* `SeibergWitten.VortexSurface.WideCurve.sum_mode_eq`: modes of both types of functions on a wide
  strip.
-/

open Filter Manifold SeibergWitten.VortexLine
open scoped ContDiff Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y Y' : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
  [IsManifold (𝓡 3) ∞ Y'] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {e' : Fin 3 → (y : Y') → TangentSpace (𝓡 3) y} {j : OpenPartialHomeomorph Y' Y} {t : ℝ} {y : Y'}

omit [IsManifold (𝓡 3) ∞ Y] [IsManifold (𝓡 3) ∞ Y'] in
/-- **The derivatives of paths** in common coordinates. -/
theorem pathDeriv_eq_of_isFrameIdentification {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : ℝ → Y → W} {f' : ℝ → Y' → W} (hj : IsFrameIdentification e' e j) (hy : y ∈ j.source)
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, W) (f t) (j y))
    (h : ∀ᶠ p : ℝ × Y' in 𝓝 (t, y), f' p.1 p.2 = f p.1 (j p.2)) :
    pathDeriv e' f' t y = pathDeriv e f t (j y) := by
  rw [pathDeriv_congr (g := fun s z => f s (j z)) h]
  funext w
  have h1 (i : Fin 3) : frameDeriv e' i (fun z => f t (j z)) y = frameDeriv e i (f t) (j y) :=
    hj.frameDeriv_comp hy i hf
  simp only [pathDeriv, h1]

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {u' : (y : Y') → TangentSpace (𝓡 3) y}
  {v : ℝ → Y → Fin 3 → ℝ} {v' : ℝ → Y' → Fin 3 → ℝ} {κ d d' ρ : ℝ} {f : ℂ → ℝ}
  {σ η : ℝ → Y → ℍ[ℝ]} {σ' η' : ℝ → Y' → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y} {foot' : ℝ × Y' → ℝ × Y'}

/-- **The modes of both types** in common coordinates. -/
theorem unitMode_eq_of_isFrameIdentification (hj : IsFrameIdentification e' e j)
    (hy : y ∈ j.source) (hu : direction he' u' y = direction he u (j y))
    (hσ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (σ t) (j y))
    (h : ∀ᶠ p : ℝ × Y' in 𝓝 (t, y), σ' p.1 p.2 = σ p.1 (j p.2))
    (hη : spread σ' d' foot' η' t y = spread σ d foot η t (j y)) :
    (v' t y = v t (j y) → unitMode he' u' v' κ f σ' d' foot' η' ρ t y =
      unitMode he u v κ f σ d foot η ρ t (j y)) ∧
    unitComode he' u' κ f σ' d' foot' η' ρ t y = unitComode he u κ f σ d foot η ρ t (j y) := by
  have h1 : σ' t y = σ t (j y) := h.self_of_nhds
  have h2 := pathDeriv_eq_of_isFrameIdentification hj hy hσ h
  refine ⟨fun hv => ?_, ?_⟩
  · rw [unitMode, unitMode, mode, mode, normalField, normalField, normalVector, normalVector, h1,
      h2, hη, hu, hv]
  · rw [unitComode, unitComode, comode, comode, h1, h2, hη, hu]

namespace WideCurve

variable {g : ℕ} {X : WideCurve Y g} {X' : WideCurve Y' g} {a a' : ℂ → EuclideanSpace ℂ (Fin g)}
  {E : Type*} [TopologicalSpace E]

/-- **The modes of both types of functions on a wide strip** in common coordinates, near the curve.
The component `i` of the functions on the strip of `X` is mixed from those of the functions on the
strip of `X'`. -/
theorem sum_mode_eq {H : OpenPartialHomeomorph E Y} {H' : Fin g → OpenPartialHomeomorph E Y'}
    {i : Fin g} {B : Fin g → ℝ} {x : E} (hB : ∃ j, B j ≠ 0) (hx : x ∈ H.source)
    (hj : ∀ j, B j ≠ 0 → x ∈ (H' j).source ∧
      IsFrameIdentification e' e ((H' j).symm.trans H) ∧
      direction he' u' (H' j x) = direction he u (H x) ∧ X'.v t (H' j x) = X.v t (H x) ∧
      (∀ᶠ p : ℝ × E in 𝓝 (t, x), X'.σ p.1 (H' j p.2) = X.σ p.1 (H p.2)) ∧
      X'.π (X'.foot (t, H' j x)) = X.π (X.foot (t, H x)) ∧
      ∀ b b' : EuclideanSpace ℂ (Fin g), b i = b' j →
        X'.L (X'.foot (t, H' j x)) b' = X.L (X.foot (t, H x)) b ∧
        X'.L' (X'.foot (t, H' j x)) b' = X.L' (X.foot (t, H x)) b)
    (hd : 0 < X.d) (hd' : 0 < X'.d) (h0 : ‖X.σ t (H x)‖ ≤ X.d / 3)
    (h0' : ‖X.σ t (H x)‖ ≤ X'.d / 3) (hσ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (X.σ t) (H x))
    (ha : a (X.π (X.foot (t, H x))) i = ∑ j, B j * a' (X.π (X.foot (t, H x))) j) :
    ∑ j, B j • X'.mode he' u' κ f ρ a' t (H' j x) = X.mode he u κ f ρ a t (H x) ∧
    ∑ j, B j • X'.comode he' u' κ f ρ a' t (H' j x) = X.comode he u κ f ρ a t (H x) := by
  classical
  obtain ⟨T, T', hT⟩ := exists_linearMap_modes he u X.v κ f X.σ X.d X.foot ρ t (H x)
  have hS (Λ : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]) (c : ℂ → EuclideanSpace ℂ (Fin g)) :
      spread X.σ X.d X.foot (fun s y => Λ (s, y) (c (X.π (s, y)))) t (H x) =
        Λ (X.foot (t, H x)) (c (X.π (X.foot (t, H x)))) := by
    rw [spread, tubeCutoff_eq_one hd h0, one_smul]
  -- the modes of one component
  have h1 {Λ : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
      {Λ' : ℝ × Y' → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]} {j : Fin g} (hj0 : B j ≠ 0)
      (h : ∀ b b' : EuclideanSpace ℂ (Fin g), b i = b' j →
        Λ' (X'.foot (t, H' j x)) b' = Λ (X.foot (t, H x)) b) :
      unitMode he' u' X'.v κ f X'.σ X'.d X'.foot (fun s y => Λ' (s, y) (a' (X'.π (s, y)))) ρ t
        (H' j x) = T (Λ (X.foot (t, H x)) (.single i (a' (X.π (X.foot (t, H x))) j))) ∧
      unitComode he' u' κ f X'.σ X'.d X'.foot (fun s y => Λ' (s, y) (a' (X'.π (s, y)))) ρ t
        (H' j x) = T' (Λ (X.foot (t, H x)) (.single i (a' (X.π (X.foot (t, H x))) j))) := by
    obtain ⟨h1, h2, h3, hv, h4, h5, -⟩ := hj j hj0
    have h6 : (H' j).symm.trans H (H' j x) = H x := by simp [h1]
    have h7 : H' j x ∈ ((H' j).symm.trans H).source := by simp [h1, hx]
    have h8 : Tendsto (fun p : ℝ × Y' => (p.1, (H' j).symm p.2)) (𝓝 (t, H' j x)) (𝓝 (t, x)) := by
      have h9 := (H' j).continuousAt_symm ((H' j).map_source h1)
      rw [ContinuousAt, (H' j).left_inv h1] at h9
      rw [nhds_prod_eq, nhds_prod_eq]
      exact tendsto_id.prodMap h9
    have h9 := unitMode_eq_of_isFrameIdentification (he := he) (he' := he') (u := u) (u' := u')
      (t := t) (v := X.v) (v' := X'.v) (κ := κ) (d := X.d) (d' := X'.d) (ρ := ρ) (f := f)
      (σ := X.σ) (σ' := X'.σ) (foot := X.foot) (foot' := X'.foot)
      (η := fun s y => Λ (s, y) (.single i (a' (X.π (s, y)) j)))
      (η' := fun s y => Λ' (s, y) (a' (X'.π (s, y)))) h2 h7 (by rw [h6, h3]) (by rwa [h6]) ?_ ?_
    · rw [h6] at h9
      rw [h9.1 hv, h9.2, (hT _).1, (hT _).2, hS Λ fun z => .single i (a' z j)]
      exact ⟨rfl, rfl⟩
    · filter_upwards [h8.eventually h4, continuousAt_snd.eventually
        ((H' j).open_target.mem_nhds ((H' j).map_source h1))] with p hp hp'
      rwa [(H' j).right_inv hp'] at hp
    · have h10 : X'.σ t (H' j x) = X.σ t (H x) := h4.self_of_nhds
      rw [h6, hS Λ fun z => .single i (a' z j), spread, tubeCutoff_eq_one hd' (by rwa [h10]),
        one_smul, Prod.mk.eta, h5]
      exact h _ _ (by simp)
  -- the sums of the components
  obtain ⟨j₀, hj₀⟩ := hB
  have h2 {Λ : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
      {Λ' : ℝ × Y' → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
      (h : ∀ b b' : EuclideanSpace ℂ (Fin g), b i = b' j₀ →
        Λ' (X'.foot (t, H' j₀ x)) b' = Λ (X.foot (t, H x)) b) :
      ∑ j, B j • Λ (X.foot (t, H x)) (.single i (a' (X.π (X.foot (t, H x))) j)) =
        Λ (X.foot (t, H x)) (a (X.π (X.foot (t, H x)))) := by
    simp only [← map_smul, ← map_sum]
    exact (h _ (.single j₀ (a (X.π (X.foot (t, H x))) i)) (by simp [ha])).symm.trans
      (h (a (X.π (X.foot (t, H x)))) _ (by simp))
  constructor
  · refine Eq.trans ?_ (hT fun s y => X.L (s, y) (a (X.π (s, y)))).1.symm
    rw [hS, ← h2 fun b b' hb => ((hj j₀ hj₀).2.2.2.2.2.2 b b' hb).1, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj0 : B j = 0
    · rw [hj0, zero_smul, zero_smul, map_zero]
    · rw [map_smul, mode, (h1 hj0 fun b b' hb => ((hj j hj0).2.2.2.2.2.2 b b' hb).1).1]
  · refine Eq.trans ?_ (hT fun s y => X.L' (s, y) (a (X.π (s, y)))).2.symm
    rw [hS, ← h2 fun b b' hb => ((hj j₀ hj₀).2.2.2.2.2.2 b b' hb).2, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj0 : B j = 0
    · rw [hj0, zero_smul, zero_smul, map_zero]
    · rw [map_smul, comode, (h1 hj0 fun b b' hb => ((hj j hj0).2.2.2.2.2.2 b b' hb).2).2]

end WideCurve

end SeibergWitten.VortexSurface
