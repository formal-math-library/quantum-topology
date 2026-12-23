/-
The frame charts of tangles in local coordinates.
-/
import Canon.Lemmas.Links5.Proofs.HeightFraming.Coordinates
import Canon.Published5.BordFramedFunction
import Canon.TangleGeneral.Higher.Proofs.Charts.Marked

/-!
# Frame charts of tangles in local coordinates

The proofs read a critical point of the height of a tangle in charts whose differential is a frame.
In the local coordinates of the official version such a chart is a change of coordinates, so its
data are those of the height in these coordinates.

## Main results

* `Links5.HeightFraming.exists_coordinates`: a frame chart in local coordinates.
-/

open Set Filter Topology Module Function CobordismGeneral Manifold
open Canon.Bordism (prependTimesEquiv)
open TangleGeneral.Continuous (toEuclid ofEuclid)
open TangleGeneral.Higher
open scoped Manifold ContDiff

noncomputable section

namespace Links5.HeightFraming

variable {k n : ℕ}

/-- The vector of the Euclidean space with given coordinates. -/
def toVector (N : ℕ) : (Fin N → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 0 ⊕ Fin N) :=
  (toEuclid N).comp (ContinuousLinearMap.inr ℝ (ℕ → ℝ) (Fin N → ℝ))

/-- The coordinates of the vector. -/
theorem toVector_inr {N : ℕ} (y : Fin N → ℝ) (i : Fin N) : toVector N y (Sum.inr i) = y i :=
  rfl

/-- The vector of a point is that of its coordinates. -/
theorem toEuclid_eq_toVector {N : ℕ} (e : Canon.Bordism.Ambient N) :
    toEuclid N e = toVector N e.2 := by
  ext i
  rcases i with i | i
  · exact i.elim0
  · rfl

/-- Vectors with the same coordinates are equal. -/
theorem injective_toVector (N : ℕ) : Injective (toVector N) := fun _ _ h =>
  funext fun i => congrArg (fun v : EuclideanSpace ℝ (Fin 0 ⊕ Fin N) => v (Sum.inr i)) h

variable {S : Set (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))))}
  {U : Set (Canon.Bordism.Ambient (k + (n + 1)))} {e : Canon.Bordism.Ambient (k + (n + 1))}
  {φ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))}
  {g : InnerProduct (k + (n + 1))} {f : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)}
  {c : (Fin (n + 1) → ℝ) → Canon.Bordism.Ambient (n + 1)}

/-- **A frame chart in local coordinates** is a change of coordinates. -/
theorem exists_coordinates (hU : ∀ e ∈ U, toEuclid _ e ∈ S)
    (hφ : IsSmoothEmbedding (𝓡 (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))) ∞ φ)
    (hφ0 : φ 0 = toEuclid _ e) (hS : ∀ᶠ u in 𝓝 (φ 0), u ∈ S ↔ u ∈ range φ)
    (hf : IsOrthoFrame g f)
    (hc : IsFrameChart (prependTimesEquiv k (n + 1) '' U) (prependTimesEquiv k (n + 1) e) f c) :
    ∃ (ψ : (Fin (n + 1) → ℝ) → EuclideanSpace ℝ (Fin (n + 1)))
      (L : (Fin (n + 1) → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1))),
      ContDiffAt ℝ ∞ ψ 0 ∧ ψ 0 = 0 ∧
        HasFDerivAt ψ (L : (Fin (n + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) 0 ∧
        (fun ξ => (c ξ).2 (Fin.last n)) =ᶠ[𝓝 0]
          (fun x => φ x (Sum.inr (Fin.last (k + n)))) ∘ ψ ∧
        ∀ w, fderiv ℝ φ 0 (L w) = toVector _ (∑ i, w i • coordVector (f i)) := by
  obtain ⟨hpos, hd⟩ := hasFDerivAt_position (k := k) hc
  let γ : (Fin (n + 1) → ℝ) → EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))) := fun ξ =>
    toVector _ (coordVector (c ξ))
  have hγ : ContDiffAt ℝ ∞ γ 0 := (toVector _).contDiff.contDiffAt.comp 0 hpos
  have hγd : ∀ w, fderiv ℝ γ 0 w = toVector _ (∑ i, w i • coordVector (f i)) := fun w => by
    have h1 : HasFDerivAt γ _ 0 := (toVector _).hasFDerivAt.comp 0 hd
    rw [h1.fderiv]
    simp
  have hγ0 : γ 0 = φ 0 := by
    rw [hφ0, toEuclid_eq_toVector]
    change toVector _ (coordVector (c 0)) = _
    rw [hc.apply_zero, coordVector, ContinuousLinearEquiv.symm_apply_apply]
  have hr : ∀ᶠ ξ in 𝓝 0, γ ξ ∈ range φ := by
    have h1 : Tendsto γ (𝓝 0) (𝓝 (φ 0)) := hγ0 ▸ hγ.continuousAt
    filter_upwards [h1.eventually hS, hc.eventually_mem] with ξ hξ ⟨e', he', hec⟩
    refine hξ.1 ?_
    have h2 : γ ξ = toEuclid _ e' := by
      rw [toEuclid_eq_toVector]
      change toVector _ (coordVector (c ξ)) = _
      rw [← hec, coordVector, ContinuousLinearEquiv.symm_apply_apply]
    rw [h2]
    exact hU e' he'
  have hinj : Injective (fderiv ℝ γ 0) := by
    refine (injective_iff_map_eq_zero _).2 fun w hw => funext fun i => ?_
    rw [hγd] at hw
    have h1 : ∑ i, w i • coordVector (k := k) (f i) = 0 :=
      injective_toVector _ (hw.trans (map_zero _).symm)
    have h2 : weightedDot g (∑ i, w i • coordVector (f i)) (coordVector (f i)) = w i := by
      rw [weightedDot_sum_left]
      simp [hf.weightedDot_eq]
    rw [← h2, h1]
    simp [weightedDot]
  obtain ⟨ψ, L, hψ, hψ0, hL, hev, hLd⟩ :=
    exists_comp_eq hφ hγ hγ0 hr hinj (Module.finrank_fin_fun ℝ)
  refine ⟨ψ, L, hψ, hψ0, hL, ?_, fun w => (hLd w).trans (hγd w)⟩
  filter_upwards [hev] with ξ hξ
  rw [comp_apply, ← comp_apply (f := φ), ← hξ]
  change (c ξ).2 (Fin.last n) = coordVector (c ξ) (Fin.last (k + n))
  rw [coordVector_eq_append, ← Fin.natAdd_last, Fin.append_right]

end Links5.HeightFraming
