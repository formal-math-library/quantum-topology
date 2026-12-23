/-
The place of the barriers on the wide strip.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangeSides
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RayPlaces

/-!
# The place of the barriers

On the wide strip the barriers of all handles end at the same place.

## Main result

* `SeibergWitten.HeegaardPlug.IsAligning.barrierPlace_spec`: **this place** is far from the edges.
-/

open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L w d : ℝ} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}

/-- **The barriers of all handles end at the same place of the strip**, far from the edges. -/
theorem IsAligning.barrierPlace_spec {thin : ℕ → Set (S × ℝ)}
    {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
    (hA : IsAligning F w A P ν ε δ δ₀) {n : ℕ} {μ B : ℝ} {H : Handle w d}
    (N : AlignedField (F n) (A n) H P ν (ε n) (δ n) μ B) (s : FineScale w d) (h : 156 ≤ s.room)
    (hw : 0 < w) (hd : 2 < d) (hε : ε n < 1 / 2) (hμ : 0 < μ) :
    (∀ j, N.rayPlace s s.right j = N.barrierPlace s) ∧
      μ * s.room ≤ -((1 - 2 * ε n) * N.barrierPlace s) := by
  refine Classical.epsilon_spec (p := fun x => (∀ j, N.rayPlace s s.right j = x) ∧
    μ * s.room ≤ -((1 - 2 * ε n) * x)) ?_
  have h1 : 0 < 1 - 2 * ε n := by linarith
  obtain h0 | ⟨⟨i⟩⟩ := isEmpty_or_nonempty (Fin g ⊕ Fin g)
  · refine ⟨-(μ * s.room / (1 - 2 * ε n)), fun j => h0.elim j, le_of_eq ?_⟩
    field_simp
  · refine ⟨N.rayPlace s s.right i, fun j => hA.rayPlace_eq s h hw hd N hμ _ j i, ?_⟩
    have h2 := s.hasLongRay.add_le_tubeLength
    have h3 := N.rayPlace_eq_add s h hw hd (r := s.right) (r' := s.handle.tubeLength - 1 / 2)
      (by linarith) le_rfl i
    have h4 := (s.point_invFun (o := o) (ι := ι) (a := a) (b := b) (c := c) (T := T) (L := L) h hw
      hd le_rfl i).2
    have h5 := N.lt_delay i
    have h6 : (1 - 2 * ε n) * N.rayPlace s (s.handle.tubeLength - 1 / 2) i ≤ 0 := by
      rw [AlignedField.rayPlace, AlignedField.axisPlace, mul_div_cancel₀ _ h1.ne']
      nlinarith
    have h7 : (1 - 2 * ε n) * ((s.right - (s.handle.tubeLength - 1 / 2)) / ((1 - 2 * ε n) / μ)) =
        μ * (s.right - (s.handle.tubeLength - 1 / 2)) := by field_simp
    rw [h3, mul_add, h7]
    nlinarith

end SeibergWitten.HeegaardPlug
