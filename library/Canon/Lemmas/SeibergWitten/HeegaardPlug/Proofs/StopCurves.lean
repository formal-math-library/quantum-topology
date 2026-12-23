/-
The reference curves of the stops of turns.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.LiftEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.SlideEndCurves
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.TurnRests

/-!
# The reference curves of the stops of turns

A turn leads from the still field of one lift to that of another one. Its static ends at all stops,
but for the stop in the middle of the copies, have reference curves. One bound serves all of them,
and it is chosen before the barriers.

## Main result

* `SeibergWitten.HeegaardPlug.exists_holdsWithScale_isEndCurve_stops`
-/

open Filter HeegaardFloer Set SymmetricProductSpace
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- **The stops of turns have reference curves**, but for the stop in the middle of the copies, with
one bound that is chosen before the barriers. So have the fields of the slides between them. -/
theorem exists_holdsWithScale_isEndCurve_stops {Y : Type} [TopologicalSpace Y]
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
    ∃ k : ℕ → ∀ {d : ℝ}, FineScale w d → ℕ,
      (∀ (n : ℕ) {d : ℝ} (s : FineScale w d) (K : ℝ), k n { s with bound := K } = k n s) ∧
      HoldsWithScale F w A P ν ε δ fun {n _ _ _ _} σ η N => k n σ ≤ σ.bound ∧
        ∀ G G₀ Q, N.IsStar η x' G G₀ Q → Q.direction = m →
        (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) → ∀ (ζ : ℝ) (Z₀ Z₁ : I → ExactField (-o))
        (K K' : I → ℝ × ℝ → ExactField (-o)),
        (∀ i, N.IsStill η (x i) (Z₀ i) ∧
          N.IsStill η (Function.update (x i) (j i) (x i (j i) + w)) (Z₁ i) ∧
          ∃ Θ, N.IsTurnWay (l i).1.1.1 (x i) (j i) ζ G₀ (Z₀ i) (Z₁ i) Θ (K i) (K' i)) →
        ∀ i, (F n).action (l i).1.1.1 + (l i).2 ≤ a → ∀ D : ExactField (-o),
          (D = Z₀ i ∨ D = Z₁ i ∨ ∃ t ∈ Icc (1 : ℝ) 2 ∪ Icc 4 6, D = K i (t, 0)) →
            N.IsEndCurve Ω σ (k n σ) m (D, (l i).1.1, (l i).2)
              (N.endCurve Ω σ m (D, (l i).1.1, (l i).2)) := by
  obtain ⟨n₁, h1⟩ := exists_holdsWithScale_liftEnd (x' := x') hE hD hz hF ht hcl hwind hv hw hA Ω
    hLT haL hm hm1 l x hxl j
  obtain ⟨k₁, hk₁, h1⟩ := h1 n₁ le_rfl
  obtain ⟨k₂, hk₂, h2⟩ := exists_holdsWithScale_isEndCurve_turn (x' := x') hD hz hF hcl hv hwind hm
    hm1 hw hA Ω hLT haL l x hxl j
  refine ⟨fun n _ σ => max (k₁ n σ) (k₂ n σ), fun n d s K => by simp only [hk₁, hk₂],
    (h1.and h2).mono ?_⟩
  rintro n d H μ B σ η N ⟨⟨hk₁, h1⟩, hk₂, h2⟩
  refine ⟨by simpa using ⟨hk₁, hk₂⟩, fun G G₀ Q hG hm hs ζ Z₀ Z₁ K K' hK i hi D hD => ?_⟩
  have h3 (u : Fin 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      let e : StopEnd E := (K i (![1, 4] u + t, 0), (l i).1.1, (l i).2)
      N.IsEndCurve Ω σ (max (k₁ n σ) (k₂ n σ)) m e (N.endCurve Ω σ m e) := by
    obtain ⟨X, hX⟩ := h2 G G₀ Q hG hm hs ζ Z₀ Z₁ K K' hK i hi u t ht
    exact (hX.mono (le_max_right (k₁ n σ) _)).isEndCurve_endCurve
  obtain ⟨hZ₀, hZ₁, Θ, hΘ⟩ := hK i
  obtain rfl | rfl | ⟨t, ht | ht, rfl⟩ := hD
  · exact (h1 G G₀ Q hG hm hs i hi _ _ (.inl rfl) hZ₀).2.2.mono (le_max_left ..)
  · exact (h1 G G₀ Q hG hm hs i hi _ _ (.inr rfl) hZ₁).2.2.mono (le_max_left ..)
  · simpa using h3 0 (t := t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain h4 | h4 := le_total t 5
  · simpa using h3 1 (t := t - 4) ⟨by linarith [ht.1], by linarith⟩
  · rw [hΘ.isCopyWay.eq_last h4]
    convert h3 1 ⟨zero_le_one, le_rfl⟩ using 3 <;> norm_num

end SeibergWitten.HeegaardPlug
