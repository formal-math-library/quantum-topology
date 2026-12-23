/-
The fine fields in a plug are standard near the short orbit.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineFields

/-!
# Fine fields near the short orbit

## Main result

* `SeibergWitten.HeegaardPlug.IsAligning.eventually_disjoint_short`: near the short orbit the fine
  fields are those of the plug.
-/

open Filter Manifold Set
open scoped ContDiff Manifold

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)} {T L w δ₀ : ℝ}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}

/-- **The set where late fine fields differ from the field of the plug** does not meet the tube
about the short orbit. -/
theorem IsAligning.eventually_disjoint_short (hA : IsAligning F w A P ν ε δ δ₀) (hF : IsThinning F)
    (hshort : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2) :
    ∀ᶠ n in atTop, Disjoint (A n) ((F n).short.image (F n).short.radius) := by
  filter_upwards [hA.eventually_time (1 / 8) (by norm_num)] with n h
  refine disjoint_left.2 fun y hy hy' => ?_
  obtain ⟨t, -, h1⟩ := h y hy
  have h2 : y ∈ (F 0).short.image (F 0).short.radius := by
    rw [(hF.short_eq n).1] at hy'
    obtain ⟨p, hp, rfl⟩ := hy'
    exact ⟨p, hp, ((hF.short_eq n).2 p).symm⟩
  have h3 := hshort y h2
  rw [h1, Complex.norm_exp] at h3
  norm_num [← Complex.ofReal_mul, ← Complex.ofReal_div] at h3

end SeibergWitten.HeegaardPlug
