/-
Fields whose values are means of those of a moving field.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StoppedBounds
import Mathlib.Analysis.Convex.Topology

/-!
# Means of the values of a moving field

We consider moving fields whose values at each point are limits of means of the values of a given
moving field there. Examples are the stopped fields.

## Main definition

* `SeibergWitten.HeegaardPlug.IsMeanField`

## Main result

* `SeibergWitten.HeegaardPlug.IsMovingField.exists_isMeanField`: stopped fields.
-/

open Manifold FurtherProofs.MonopoleKnot SeibergWitten.MovingPath SeibergWitten.VortexSurface Set
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- Means of vectors have at least the component of the vectors in a direction. -/
theorem le_dotProduct_of_mem {ι : Type*} {f : ι → Fin 3 → ℝ} {u v : Fin 3 → ℝ} {k : ℝ}
    (h : ∀ i, k ≤ u ⬝ᵥ f i) (hv : v ∈ closedConvexHull ℝ (range f)) : k ≤ u ⬝ᵥ v :=
  closedConvexHull_min (t := {y | k ≤ u ⬝ᵥ y}) (range_subset_iff.2 h)
    (convex_halfSpace_ge ⟨dotProduct_add u, fun c y => dotProduct_smul c u y⟩ k)
    (isClosed_le continuous_const (continuous_const.dotProduct continuous_id)) hv

/-- Means of vectors near `n` are near `n`. -/
theorem dotProduct_sub_le_of_mem {ι : Type*} {f : ι → Fin 3 → ℝ} {n v : Fin 3 → ℝ} {k : ℝ}
    (h : ∀ i, (f i - n) ⬝ᵥ (f i - n) ≤ k) (hv : v ∈ closedConvexHull ℝ (range f)) :
    (v - n) ⬝ᵥ (v - n) ≤ k := by
  have h1 := le_dotProduct_of_mem (u := n - v)
    (k := (n - v) ⬝ᵥ n - ((v - n) ⬝ᵥ (v - n) + k) / 2) (fun i => ?_) hv
  · have h2 : (n - v) ⬝ᵥ v = (n - v) ⬝ᵥ n - (v - n) ⬝ᵥ (v - n) := by
      rw [← neg_sub v n, neg_dotProduct, neg_dotProduct, dotProduct_sub]
      ring
    linarith
  · have h2 : 0 ≤ ((f i - n) - (v - n)) ⬝ᵥ ((f i - n) - (v - n)) := Finset.sum_nonneg fun _ _ =>
      mul_self_nonneg _
    have h3 : (n - v) ⬝ᵥ f i = (n - v) ⬝ᵥ n - (v - n) ⬝ᵥ (f i - n) := by
      rw [← neg_sub v n, neg_dotProduct, neg_dotProduct, dotProduct_sub]
      ring
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub (v - n) (f i - n),
      dotProduct_comm (f i - n) (v - n)] at h2
    linarith [h i]

/-- Means of one vector are equal to it. -/
theorem eq_of_mem {ι : Type*} {f : ι → Fin 3 → ℝ} {u v : Fin 3 → ℝ} (h : ∀ i, f i = u)
    (hv : v ∈ closedConvexHull ℝ (range f)) : v = u :=
  closedConvexHull_min (t := {u}) (range_subset_iff.2 h) (convex_singleton u) isClosed_singleton hv

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {D : ℝ} {G : ℝ → ExactField o}
  {v : ℝ → M → Fin 3 → ℝ}

/-- The fields `G s` have the frame `e`, and the values of the moving field `v` are limits of means
of theirs. The derivatives of `v` of order at most three, for this frame, have the bound `D`. -/
structure IsMeanField (e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x) (D : ℝ) (G : ℝ → ExactField o)
    (v : ℝ → M → Fin 3 → ℝ) : Prop where
  isSmoothFunctionFamily : IsSmoothFunctionFamily v
  derivSize_le (t : ℝ) (x : M) : derivSize e 3 v t x ≤ D
  mem_closedConvexHull (t : ℝ) (x : M) : v t x ∈ closedConvexHull ℝ (range fun s => (G s).field x)
  frame_eq (s : ℝ) : (G s).frame = e

namespace IsMeanField

/-- Linear inequalities for all fields hold for the means. -/
theorem le_dotProduct (h : IsMeanField e D G v) {x : M} {w : Fin 3 → ℝ} {k : ℝ}
    (hk : ∀ s, k ≤ w ⬝ᵥ (G s).field x) (t : ℝ) : k ≤ w ⬝ᵥ v t x :=
  le_dotProduct_of_mem hk (h.mem_closedConvexHull t x)

/-- If all fields have the same value then so has the mean. -/
theorem eq_of_forall (h : IsMeanField e D G v) {x : M} {w : Fin 3 → ℝ}
    (hw : ∀ s, (G s).field x = w) (t : ℝ) : v t x = w :=
  eq_of_mem hw (h.mem_closedConvexHull t x)

/-- **Mixtures** of two such fields. -/
theorem mix (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hv : IsMeanField e D G v) {D' : ℝ} {w : ℝ → M → Fin 3 → ℝ} (hw : IsMeanField e D' G w) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) : IsMeanField e (D + D') G fun t => (1 - θ) • v t + θ • w t := by
  have hθ' : 1 - θ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have key {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) {D : ℝ} {f : ℝ → M → Fin 3 → ℝ}
      (hf : IsMeanField e D G f) (t : ℝ) (x : M) : derivSize e 3 (fun t => c • f t) t x ≤ D := by
    refine (derivSize_clm_le he (c • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) 3
      hf.isSmoothFunctionFamily t x).trans (.trans (mul_le_of_le_one_left (derivSize_nonneg _ _ _ _)
        (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_)) (hf.derivSize_le t x))
    simpa [norm_smul, abs_of_nonneg hc.1] using mul_le_of_le_one_left (norm_nonneg v) hc.2
  have hv' := hv.isSmoothFunctionFamily.const_smul (1 - θ)
  have hw' := hw.isSmoothFunctionFamily.const_smul θ
  exact ⟨hv'.add hw', fun t x => (derivSize_add_le he 3 hv' hw' t x).trans
    (add_le_add (key hθ' hv t x) (key hθ hw t x)), fun t x => convex_closedConvexHull
      (hv.mem_closedConvexHull t x) (hw.mem_closedConvexHull t x) hθ'.1 hθ.1 (sub_add_cancel _ _),
    hv.frame_eq⟩

end IsMeanField

/-- A stopped field rests at early and late times. -/
theorem stoppedField_max_min (F : ℝ → ExactField o) (G G' : ExactField o) {R : ℝ} (hR : 0 ≤ R)
    (t : ℝ) : stoppedField F G G' R (max (-(R + 1)) (min (R + 1) t)) = stoppedField F G G' R t := by
  rcases le_total t (-(R + 1)) with ht | ht
  · rw [min_eq_right (by linarith), max_eq_left ht, (stoppedField_of_le hR le_rfl).1, ← neg_neg t,
      (stoppedField_of_le hR (by linarith)).1]
  · rcases le_total t (R + 1) with ht' | ht'
    · rw [min_eq_right ht', max_eq_right ht]
    · rw [min_eq_left ht', max_eq_right (by linarith), (stoppedField_of_le hR le_rfl).2,
        (stoppedField_of_le hR ht').2]

namespace IsMovingField

variable [T2Space M] [CompactSpace M] {A : Set M} {G₁ G₂ : ExactField o}
  (hG : IsMovingField G A G₁ G₂) (he : (G 0).frame = e)

include hG he

/-- **Stopped fields** are means of the moving field, with bounds that do not depend on the time
after which they stop. -/
theorem exists_isMeanField : ∃ D, ∀ R ≥ 0, IsMeanField e D G (stoppedField G G₁ G₂ R) := by
  obtain ⟨D, hD⟩ := hG.exists_derivSize_stoppedField_le 3
  obtain rfl : G₁.frame = e := (hG.frame_eq 0).symm.trans he
  exact ⟨D, fun R hR => ⟨(hD R).1, (hD R).2, fun t _ => hG.stoppedField_mem convex_closedConvexHull
    isClosed_closedConvexHull (fun s => subset_closedConvexHull (mem_range_self s)) hR t,
      hG.frame_eq⟩⟩

/-- A moving field and its early end are means of the moving field. -/
theorem exists_isMeanField_self : ∃ D, IsMeanField e D G (fun t => (G t).field) ∧
    IsMeanField e D G fun _ => G₁.field := by
  obtain rfl : G₁.frame = e := (hG.frame_eq 0).symm.trans he
  have h1 := (IsSteady.const G₁.isFrame G₁.contMDiff).toHasBoundedDerivs
  have h0 := hG.isSteady.1.toHasBoundedDerivs
  obtain ⟨D₀, hD₀⟩ := h0.exists_derivSize_le G₁.isFrame 3
  obtain ⟨D₁, hD₁⟩ := h1.exists_derivSize_le G₁.isFrame 3
  have hmem {x : M} (t : ℝ) : (G t).field x ∈ closedConvexHull ℝ (range fun s => (G s).field x) :=
    subset_closedConvexHull (mem_range_self t)
  exact ⟨max D₀ D₁,
    ⟨h0.contMDiff, fun t x => (hD₀ t x).trans (le_max_left _ _), fun t x => hmem t, hG.frame_eq⟩,
    ⟨h1.contMDiff, fun t x => (hD₁ t x).trans (le_max_right _ _), fun t x =>
      isClosed_closedConvexHull.mem_of_tendsto (hG.isSteady.2 x).1 (.of_forall hmem), hG.frame_eq⟩⟩

end IsMovingField

end SeibergWitten.HeegaardPlug
