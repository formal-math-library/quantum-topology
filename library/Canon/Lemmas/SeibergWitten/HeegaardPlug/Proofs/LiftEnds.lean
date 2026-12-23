/-
The static ends of the lifts of a turn.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.BoundedLifts
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FirstLabel
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.ReferenceCurves
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SegmentClusters

/-!
# The static ends of a turn

The lifts at both ends of a turn about a handle have still fields. Their static ends have reference
curves, with one bound that is chosen before the barriers.

## Main result

* `SeibergWitten.HeegaardPlug.exists_holdsWithScale_liftEnd`
-/

open Filter HeegaardFloer Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open SymmetricProductSpace
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- **The static ends of the lifts** at both ends of finitely many turns, and their curves. -/
theorem exists_holdsWithScale_liftEnd {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
    [ConnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y}
    {s : Manifold.VectorFieldClass (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
    {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ} {thin : ℕ → Set (E.Surface × ℝ)}
    {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} {w : ℝ} {A : ℕ → Set Y}
    {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
    {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
    (hE : IsGenericDiagram E) (hD : IsPlugDiagram E.upper E.lower c T)
    (hz : c.symm 0 = E.basepoint) (hF : IsThinning F) (ht : (F 0).HasTime)
    (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody)
    (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
    (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) (hw : 0 < w)
    (hA : IsAligning F w A P ν ε δ δ₀) (Ω : StripSigns E or P ν δ₀) (hLT : L ≤ T) {a : ℝ}
    (haL : a < L) {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
    {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
    {I : Type*} [Finite I] (l : I → E.spinGenerators s × ℕ)
    (x : I → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ)
    (hxl : ∀ i j, P j (x i j) ∈ points (l i).1.1.1)
    (j : I → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)) :
    ∃ n₁ : ℕ, ∀ n₀ ≥ n₁, ∃ k : ℕ → ∀ {d : ℝ}, FineScale w d → ℕ,
      (∀ (n : ℕ) {d : ℝ} (s : FineScale w d) (K : ℝ), k n { s with bound := K } = k n s) ∧
      HoldsWithScale F w A P ν ε δ fun {n _ _ _ _} σ η N => k n σ ≤ σ.bound ∧
        ∀ G G₀ Q, N.IsStar η x' G G₀ Q → Q.direction = m →
          (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) →
          ∀ i, (F n).action (l i).1.1.1 + (l i).2 ≤ a →
            ∀ u Z, u = x i ∨ u = Function.update (x i) (j i) (x i (j i) + w) → N.IsStill η u Z →
              IsEndLabel P n₀ (l i).1.1 (u, (l i).2) ∧ N.stillField η u = Z ∧
                N.IsEndCurve Ω σ (k n σ) m (Z, (l i).1.1, (l i).2)
                  (N.endCurve Ω σ m (Z, (l i).1.1, (l i).2)) := by
  obtain ⟨n₁, h1⟩ := hA.exists_forall_isEndLabel (fun i => ((l i).1.1, (l i).2)) hxl j
  refine ⟨n₁, fun n₀ hn₀ => ?_⟩
  obtain ⟨k, hk, h2⟩ := exists_holds_isEndCurve_endCurve hE hD hz hF hcl ht hv hwind hm hm1 hw hA Ω
    n₀
  refine ⟨k, hk, (h2.and (hA.holds_stillField_eq hw).holdsWithScale).mono ?_⟩
  rintro n d H μ B σ η N ⟨⟨hk, h2⟩, h3⟩
  refine ⟨hk, fun G G₀ Q hG hm hs i hi u Z hu hZ => ?_⟩
  have h4 : IsEndLabel P n₀ (l i).1.1 (u, (l i).2) := by
    rcases hu with rfl | rfl
    exacts [(h1 n₀ hn₀ i).1, (h1 n₀ hn₀ i).2]
  have h0 : 0 ≤ (F n).action (l i).1.1.1 := by
    obtain ⟨k, hk⟩ := hv.exists
    rw [hF.action_eq n, ← hF.action_eq k]
    refine PlugField.action_nonneg hk.hasMildZeros fun hp => ?_
    obtain ⟨h, hh⟩ := mem_iUnion.1 (mem_circleSet_of_mem_points (b := E.lower)
      ⟨(l i).1.1.2.2, (l i).1.1.2.1⟩ hp).1
    exact disjoint_left.1 (hD.disjoint_lower h) hh ⟨0, by simp, rfl⟩
  have h5 := h2 G₀ Q s hG.frame_eq hG.form_eq hG.isFieldPath hG.isFitting hm hs (l i).1.1
    (l i).1.2 (u, (l i).2) h4 (by linarith)
  simp only [AlignedField.liftEnd, h3 u Z hZ, hm] at h5
  exact ⟨h4, h3 u Z hZ, h5⟩

end SeibergWitten.HeegaardPlug
