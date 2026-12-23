import Mathlib.Topology.Homotopy.Product
import Canon.Models.Winding

namespace Winding

/-- Two loops at one point of the torus `Circle × Circle` whose coordinate loops have the same
winding numbers are homotopic. -/
theorem homotopic_of_wind_eq_torus {y : Circle × Circle} {γ δ : Path y y}
    (h₁ : wind (γ.map continuous_fst) = wind (δ.map continuous_fst))
    (h₂ : wind (γ.map continuous_snd) = wind (δ.map continuous_snd)) :
    γ.Homotopic δ := by
  obtain ⟨F₁⟩ := homotopic_of_wind_eq h₁
  obtain ⟨F₂⟩ := homotopic_of_wind_eq h₂
  have H := Path.Homotopic.prodHomotopy F₁ F₂
  have e₁ : (γ.map continuous_fst).prod (γ.map continuous_snd) = γ := by
    ext t <;> rfl
  have e₂ : (δ.map continuous_fst).prod (δ.map continuous_snd) = δ := by
    ext t <;> rfl
  rw [e₁, e₂] at H
  exact ⟨H⟩

end Winding
