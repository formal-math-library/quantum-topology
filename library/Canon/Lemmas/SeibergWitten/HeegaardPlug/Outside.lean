/-
The lines of the ellipsoid outside a Heegaard plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Back
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Time

/-!
# Lines outside the plug

We find the parts of the lines of the ellipsoid that lie outside the box in which the plug is put.

## Main results

* `SeibergWitten.HeegaardPlug.Plug.line_mem_source_diff`: the lines outside the plug.
* `SeibergWitten.HeegaardPlug.Plug.line_notMem_interior_core`: the lines on its side.
-/

open Complex Filter HeegaardFloer Manifold Metric Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M X S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X] [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) X} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ}
  {μ : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 1]→L[ℝ] ℝ} {β : OpenPartialHomeomorph (ℂ × ℝ) X}
  {T s : ℝ} {E : Ellipsoid o' T}

/-- The part of a line outside a set in the box. -/
theorem Ellipsoid.IsBox.line_notMem (hβ : E.IsBox s β) (hs : 0 < s) {D : Set (ℂ × ℝ)}
    (hD : D ⊆ β.source) {q : ℂ × ℝ} (h : ∀ p ∈ D, |p.2 - q.2| < T) (hq : q ∉ D) :
    E.line (1 / 2 + s * q.1, q.2) ∉ β '' D := by
  rintro ⟨p, hp, hpq⟩
  rw [hβ.apply p (hD hp)] at hpq
  exact hq (E.eq_of_scale_eq hs hpq.symm (h p hp) ▸ hp)

/-- The lines outside the plug. -/
theorem Plug.line_mem_source_diff (P : Plug o ι a b c μ β) (hT : 6 < T) (hs : 0 < s)
    (hs1 : s < 1 / 8) (hβ : E.IsBox s β) {q : ℂ × ℝ} (hq : q.2 ∈ Ioo (1 / 2) (T + 1 / 2))
    (hq' : q.2 ≤ 5 / 2 → 1 ≤ ‖q.1‖) : E.line (1 / 2 + s * q.1, q.2) ∈
      P.outer.source \ β '' cylinder (2 / 3) (2 / 3) (7 / 3) := by
  refine ⟨P.line_mem_source hs hs1 hβ (by linarith [hq.1]) hq.2 fun h => by linarith [hq' h],
    hβ.line_notMem hs (Subset.trans ?_ (hβ.cylinder_subset hs hs1)) (fun p hp => ?_) fun h => ?_⟩
  · exact prod_mono (closedBall_subset_closedBall (by norm_num)) (Icc_subset_Icc (by norm_num)
      (by norm_num))
  · have h2 := hp.2
    rw [abs_lt]
    constructor <;> linarith [hq.1, hq.2, h2.1, h2.2]
  · have h2 := hq' (h.2.2.trans (by norm_num))
    have h3 := mem_closedBall_zero_iff.1 h.1
    linarith

/-- The lines on the side of the plug. -/
theorem Plug.line_notMem_interior_core (P : Plug o ι a b c μ β) (hT : 6 < T) (hs : 0 < s)
    (hs1 : s < 1 / 8) (hβ : E.IsBox s β) {q : ℂ × ℝ} (hq : q.2 ∈ Ioo (1 / 2) (5 / 2))
    (hq' : 1 ≤ ‖q.1‖) : P.outer (E.line (1 / 2 + s * q.1, q.2)) ∉ interior (core β P.outer) := by
  intro h
  have h1 : Tendsto (fun r : ℝ => P.outer (E.line (1 / 2 + s * (r * q.1), q.2))) (𝓝[>] 1)
      (𝓝 (P.outer (E.line (1 / 2 + s * q.1, q.2)))) := by
    have h2 : Continuous fun r : ℝ => E.line (1 / 2 + s * (r * q.1), q.2) :=
      E.contMDiff_line.continuous.comp (by fun_prop)
    have h3 := h2.tendsto 1
    rw [ofReal_one, one_mul] at h3
    exact ((P.outer.continuousAt (P.line_mem_source_diff hT hs hs1 hβ
      ⟨hq.1, hq.2.trans (by linarith)⟩ fun _ => hq').1).tendsto.comp h3).mono_left
        nhdsWithin_le_nhds
  obtain ⟨r, hr, hr1⟩ := ((h1.eventually (isOpen_interior.mem_nhds h)).and
    (self_mem_nhdsWithin : Ioi (1 : ℝ) ∈ 𝓝[>] 1)).exists
  refine P.apply_notMem_core ?_ (interior_subset hr)
  refine hβ.line_notMem hs (q := (r * q.1, q.2)) (hβ.cylinder_subset hs hs1) (fun p hp => ?_)
    fun h => ?_
  · have h2 := hp.2
    rw [abs_lt]
    constructor <;> linarith [hq.1, hq.2, h2.1, h2.2]
  · have h3 := mem_closedBall_zero_iff.1 h.1
    rw [norm_mul, norm_real, Real.norm_of_nonneg (zero_le_one.trans hr1.le)] at h3
    nlinarith

end SeibergWitten.HeegaardPlug
