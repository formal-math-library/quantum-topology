/-
The ends of currents of index one have sheets at comparable distances.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.AddedCore
import Canon.Lemmas.SeibergWitten.VortexEnd.FlatValues
import Canon.Lemmas.SeibergWitten.VortexEnd.PolynomialSheets
import Canon.Lemmas.SeibergWitten.VortexEnd.Start
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebFrame

/-!
# The sheets of a current of index one

Near a closed orbit without shear the ends of a current are the zeros of holomorphic functions, the
sheets. If the index of the current is one, the sheets wind about each other as often as possible,
so that the distances of different sheets are comparable to their size.

## Main results

* `SeibergWitten.VortexSurface.IsPolynomialEnd.exists_isSheets`: these sheets.
* `SeibergWitten.VortexSurface.IsPolynomialEnd.exists_hasSheets`: they and the cylinders are the
  roots of the polynomials of the end.
-/

open Complex EmbeddedContact.Ends Filter Function Set
open SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b₀ : Y → Fin 3 → ℝ} {ι : Type*} {T : ι → LinearTube e}
  {k m : ι → ℕ} {Z : Set (ℝ × Y)} {c : (i : ι) → Fin (m i) → ℝ × ℝ → ℂ} {i : ι} {ν : ℝ}

variable {ς : ℤˣ} (hc : IsPolynomialEnd he u v T k Z (ς : ℤ) c) (hT : (T i).IsAdapted he u v b₀)
  (hν : ∀ t, (T i).rotation t = ν ∧ (T i).shear t = 0)
  (hk : ∀ p ∈ Z, ∀ i t, k i ≠ 0 → p.2 ≠ T i (t, 0)) (hm : ∀ᶠ s : ℝ in atTop, ∀ t,
    {z | ‖z‖ < (T i).radius / 2 ∧ ((ς : ℤ) * s, T i (t, z)) ∈ Z}.ncard + k i = m i)
  {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  (h : HasTurningSheets α (leftMul he v) ς (T i).orbit Z)
  {K' : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {Φ' : ℝ × ℝ × ℂ → ℝ × Y} {r : ℝ}
  (hr : 0 < r) (hr' : r < (T i).radius)
  (hΦ' : IsFibredChart α (leftMul he v) ς (T i).orbit K' Φ')
  (hΦT : ∀ (s t : ℝ) (z : ℂ), ‖z‖ < 1 → Φ' (s, t, z) =
    ((ς : ℤ) * (T i).period * s, T i ((ς : ℤ) * (T i).period * t, r * z)))
  (hθ' : HasRotation K' ((ς : ℤ) * ν * (T i).period / (2 * Real.pi)))
include hc hT hν hk hm h hr hr' hΦ' hΦT hθ'

/-- **The ends of a current of index one** have different sheets that turn round each other as often
as possible. -/
theorem _root_.SeibergWitten.VortexSurface.IsPolynomialEnd.exists_isSheets :
    k i ≤ m i ∧ ∃ (S : ℝ) (a : Fin (m i - k i) → ℂ → ℂ) (W : ℤ),
      IsSheets (T i).period ((ς : ℤ) * ν * (T i).period) S a ∧
      (∀ b : ℂ, S < b.re → Injective (a · b) ∧ (k i ≠ 0 → ∀ j, a j b ≠ 0) ∧
        flatPolynomial ν (ς : ℤ) (c i) b = Polynomial.X ^ k i *
          ∏ j, (Polynomial.X - Polynomial.C (a j b))) ∧
      (∀ (s t : ℝ) (z : ℂ), S < s → ‖z‖ < (T i).radius / 2 →
        (((ς : ℤ) * s, T i (t, z)) ∈ Z ↔ ∃ j, exp (-(ν * t * I)) * z = a j ⟨s, (ς : ℤ) * t⟩)) ∧
      (∀ᶠ s : ℝ in atTop, HasWinding (fun t => pairProduct fun l =>
        exp (((ς : ℤ) * ν * (T i).period : ℝ) * t * I) * a l (s + (T i).period * t * I)) 1 W) ∧
      ∀ (l : ℕ) (b : Fin l → ℕ), (∀ i, 0 < b i) → ∑ j, b j = m i - k i →
        writheBound ((ς : ℤ) * ν * (T i).period / (2 * Real.pi)) b ≤ W := by
  have hς : ((ς : ℤ) : ℝ) = 1 ∨ ((ς : ℤ) : ℝ) = -1 := by
    rcases Int.units_eq_one_or ς with rfl | rfl <;> simp
  obtain ⟨hkm, S, a, ha, hp, h0, hi, hZ⟩ := hc.exists_holomorphic_sheets hT hν hk hς hm
  obtain ⟨W, hW, hb⟩ := exists_hasWinding_of_hasTurningSheets hr hr' hΦ' hΦT hθ' h0
    (fun b hb => (hi b hb).1) hZ h
  obtain ⟨c₀, S', hc₀, hS, hle⟩ := exists_le_norm_sub (T i).period_pos ha hp h0
    (fun b hb => (hi b hb).1) hW hb
  exact ⟨hkm, S', a, W, ⟨fun j => (ha j).mono fun b hb => hS.trans_lt hb, hp.imp fun σ hσ j b hb =>
    hσ j b (hS.trans_lt hb), h0, c₀, hc₀, hle⟩, fun b hb => hi b (hS.trans_lt hb),
    fun s t z hs => hZ s t z (hS.trans_lt hs), hW, hb⟩

/-- **The ends of a current of index one** have sheets whose distances are comparable to their
size. -/
theorem _root_.SeibergWitten.VortexSurface.IsPolynomialEnd.exists_hasSheets :
    ∃ S a, HasSheets (T i) ν (ς : ℤ) S (c i) a := by
  have hς : ((ς : ℤ) : ℝ) = 1 ∨ ((ς : ℤ) : ℝ) = -1 := by
    rcases Int.units_eq_one_or ς with rfl | rfl <;> simp
  obtain ⟨hkm, S, a, -, ha, hi, -⟩ := hc.exists_isSheets hT hν hk hm h hr hr' hΦ' hΦT hθ'
  -- the cylinders are sheets as well
  obtain ⟨a', ha', hp, -⟩ := ha.exists_core (Nat.add_sub_cancel' hkm)
  refine ⟨S, a', ha', fun s t z hs => ?_⟩
  rw [← eval_flatPolynomial hς s t z, hp]
  exact congrArg _ (hi ⟨s, ς * t⟩ hs).2.2.symm

end SeibergWitten.VortexEnd
