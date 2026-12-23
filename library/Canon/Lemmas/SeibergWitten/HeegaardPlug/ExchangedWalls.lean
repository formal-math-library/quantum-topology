/-
The walls of the wide strips in the exchange of two lines.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangeScale
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RayCurves

/-!
# Exchanged walls

Over the rays of the handles the wide strips of all holomorphic curves in a plug have the same
walls. So the walls are the same where the strips of two lines are exchanged.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsRayCurve.wall_eq_wall`
-/

open Manifold SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {w d : ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}
  {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
  {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B} {s : FineScale w d} {Z : StripSize g}
  {e e' : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u u' : (y : M) → TangentSpace (𝓡 3) y} {X X' : WideCurve M g}

/-- **The walls of two curves are the same** where their strips are exchanged. -/
theorem AlignedField.IsRayCurve.wall_eq_wall (h : N.IsRayCurve s Z he u X)
    (h' : N.IsRayCurve s Z he' u' X') (hN : N.IsExchangeScale s Z) {x : ℝ}
    (hx : Real.cos (s.stripAngle ((1 - 2 * ε) / μ) (N.barrierPlace s) x) ≠ 0) (i j : Fin g)
    (t : ℝ) : X'.m j (x, t) = X.m i (x, t) ∧ X'.c j (x, t) = X.c i (x, t) := by
  have hk : 0 < (1 - 2 * ε) / μ := div_pos (by linarith [hN.ε_mem.2]) hN.μ_pos
  have key (e : Bool) {y : ℝ} (hy : s.exchangePart (s.right + (1 - 2 * ε) / μ *
      (y - N.barrierPlace s)) ≠ 0) : let x' := if e then 1 - y else y
      X'.m j (x', t) = X.m i (x', t) ∧ X'.c j (x', t) = X.c i (x', t) := by
    have h1 (j : Fin g ⊕ Fin g) : y ≤ N.rayPlace s (s.right + s.room) j := by
      rw [hN.rayPlace_eq j le_rfl, add_sub_cancel_left, ← sub_le_iff_le_add', le_div_iff₀ hk]
      have h1 := lt_of_not_ge (mt s.exchangePart_eq_zero hy)
      linarith [s.nine_le_room]
    obtain ⟨h2, h3⟩ := h.wall_eq i e (h1 _) t
    obtain ⟨h4, h5⟩ := h'.wall_eq j e (h1 _) t
    have h6 (j : Fin g ⊕ Fin g) := hN.rayPlace_eq j (show s.right ≤ s.right + s.room by
      linarith [s.nine_le_room])
    refine ⟨h4.trans (Eq.trans ?_ h2.symm), h5.trans h3.symm⟩
    rw [h6, h6]
    cases e <;> rfl
  by_cases h1 : s.exchangePart (s.right + (1 - 2 * ε) / μ * (x - N.barrierPlace s)) = 0
  · have h2 := key true (y := 1 - x) fun h2 => hx (by
      rw [FineScale.stripAngle, h1, h2, sub_zero, sub_zero, mul_one, Real.cos_pi_div_two])
    simpa using h2
  · simpa using key false h1

end SeibergWitten.HeegaardPlug
