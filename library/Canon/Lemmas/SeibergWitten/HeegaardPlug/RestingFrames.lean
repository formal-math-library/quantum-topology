/-
The frames of normal planes on the axes of the handles.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RestingCurve

/-!
# Frames on the axes of the handles

On the axes of the handles the wide curves of all discs have the same frames of their normal planes.
If there is a wide curve at rest, then these frames are not degenerate.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsRestingCurve.injective_frame`
-/

open Complex SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- **The frames on the axes** are not degenerate. -/
theorem AlignedField.IsRestingCurve.injective_frame {M S : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
    [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {g : ℕ}
    {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
    {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
    {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
    {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
    {s : FineScale w d} {u : (y : M) → TangentSpace (𝓡 3) y} {G : ExactField o}
    {x : SymmetricProductSpace S g} {x' : Fin g ⊕ Fin g → ℝ}
    {W : ℝ → (Fin g → ℂ) → TangentSpace 𝓘(ℝ, Fin g → ℂ) x} {X : WideCurve M g}
    (h : N.IsRestingCurve s u G x x' W X) (j : Fin g ⊕ Fin g) {z : ℝ}
    (hz : z ∈ Ioc (N.rayPlace s s.strip j - 4 * μ) (N.axisPlace 0 j)) :
    Function.Injective ((s.axis o ι a b c T L j).frame H ((N.delay j + (1 - 2 * ε) * z) / μ)) := by
  obtain ⟨-, K, κ, ℓ, t, K₁, D, p, _, R, G', hP, -, -, ⟨rfl, rfl, rfl, rfl, hN⟩, -, -, -, -, -, -,
    h⟩ := h
  obtain rfl := eq_of_heq hN
  obtain ⟨r, E, π, N, N', F₁, E', k, n₁, n₂, S₀, B, m, c', -, -, -, -, hS, -⟩ := h.exists_isAtlas
  have hμ := D.pos
  have hc : 0 < 1 - 2 * ε := by linarith [hP.mem_Ioc.2]
  have h0 := D.field.delay_pos hμ (by linarith [hP.two_lt]) j
  have hz0 : D.field.axisPlace 0 j < 0 := by
    rw [AlignedField.axisPlace, Pi.zero_apply, mul_zero, zero_sub]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos h0) hc
  have hσ : (zeroSign j : ℝ) ^ 2 = 1 := by rcases zeroSign_eq j with h | h <;> simp [h]
  set ζ := edgeCoord (zeroSign j) z
  have hζ : (edgeCoord (zeroSign j) ζ).re = z := by rw [edgeCoord_edgeCoord hσ, ofReal_re]
  refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
  have h1 := ((hS j).norm_le ζ (by
    rw [edgePart, mem_ofPred_eq, hζ]
    exact ⟨by linarith [hz.1], by linarith [hz.2, hP.edge_mem_Ioc.1]⟩) (D.μ * y)).1
  obtain ⟨-, -, -, -, h2⟩ := (hS j).axis ζ (by
    rw [hζ]
    refine ⟨by linarith [hz.1], ?_⟩
    simpa only [AlignedField.axisPlace, Pi.zero_apply, mul_zero, zero_sub] using hz.2)
  have h3 : (D.μ⁻¹ : ℝ) * (D.μ * y) = y := by
    rw [ofReal_inv, inv_mul_cancel_left₀ (ofReal_ne_zero.2 hμ.ne')]
  have h4 := (h2 (D.μ * y)).2
  have h5 := (h2 0).2
  rw [hζ] at h4 h5
  simp only [h3, hy, mul_zero, map_zero] at h4 h5
  rw [injective_tangentVector D.field.isFrame (h4.trans h5.symm), map_zero, norm_zero, mul_zero,
    norm_le_zero_iff] at h1
  exact (mul_eq_zero.1 h1).resolve_left (ofReal_ne_zero.2 hμ.ne')

end SeibergWitten.HeegaardPlug
