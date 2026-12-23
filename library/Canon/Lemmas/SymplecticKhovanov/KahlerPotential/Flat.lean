/-
The notions for a Kähler potential in the flat case.
-/
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.Basic

/-!
# The flat potential

For the potential `‖y‖² / 4` the notions for a potential are those of `EmbeddedKahler`.  Isotopic
maps are related by one isotopy of the whole submanifold.

## Main results

* `KahlerPotential.isCompactExactLagrangian_flat`, `KahlerPotential.areHamiltonianIsotopic_flat`
* `KahlerPotential.isExactSymplectomorphism_flat`, `KahlerPotential.areHamiltonianIsotopicMaps_flat`
-/

open EmbeddedKahler

namespace KahlerPotential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {Y L L' : Set E} {f f' : E → E}
  {H : ℝ → E → ℝ} {Θ : ℝ → E → E}

theorem isSymplecticSubmanifold_flat :
    KahlerPotential.IsSymplecticSubmanifold (fun y => ‖y‖ ^ 2 / 4) Y ↔
      EmbeddedKahler.IsSymplecticSubmanifold Y := by
  constructor
  · rintro ⟨h₁, -, h₂, h₃⟩
    exact ⟨h₁, h₂, by simpa only [kahlerForm_flat] using h₃⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨h₁, isKahlerPotential_flat.contDiff, h₂, by simpa only [kahlerForm_flat] using h₃⟩

theorem isExactHamiltonianIsotopy_flat :
    KahlerPotential.IsExactHamiltonianIsotopy (fun y => ‖y‖ ^ 2 / 4) Y H Θ ↔
      EmbeddedKahler.IsExactHamiltonianIsotopy Y H Θ := by
  constructor <;> rintro ⟨h₁, h₂, h₃, h₄, h₅⟩ <;>
    exact ⟨by simpa only [isSymplecticSubmanifold_flat] using h₁, h₂, h₃, h₄, by
      simpa only [kahlerForm_flat] using h₅⟩

theorem isHamiltonianFlow_flat :
    KahlerPotential.IsHamiltonianFlow (fun y => ‖y‖ ^ 2 / 4) Y H Θ ↔
      EmbeddedKahler.IsHamiltonianFlow Y H Θ :=
  (and_congr_left fun _ => isExactHamiltonianIsotopy_flat).trans
    ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

theorem areHamiltonianIsotopic_flat :
    KahlerPotential.AreHamiltonianIsotopic (fun y => ‖y‖ ^ 2 / 4) Y L L' ↔
      EmbeddedKahler.AreHamiltonianIsotopic Y L L' :=
  and_congr_right fun _ => exists₂_congr fun _ _ => and_congr_left fun _ => isHamiltonianFlow_flat

theorem isCompactExactLagrangian_flat :
    KahlerPotential.IsCompactExactLagrangian (fun y => ‖y‖ ^ 2 / 4) Y L ↔
      EmbeddedKahler.IsCompactExactLagrangian Y L := by
  constructor <;> rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ <;>
    exact ⟨by simpa only [isSymplecticSubmanifold_flat] using h₁, h₂, h₃, h₄, by
      simpa only [kahlerForm_flat] using h₅, by simpa only [liouvilleForm_flat] using h₆⟩

theorem isExactSymplectomorphism_flat :
    KahlerPotential.IsExactSymplectomorphism (fun y => ‖y‖ ^ 2 / 4) Y f ↔
      EmbeddedKahler.IsExactSymplectomorphism Y f := by
  constructor <;> rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ <;>
    exact ⟨by simpa only [isSymplecticSubmanifold_flat] using h₁, h₂, h₃, by
      simpa only [kahlerForm_flat] using h₄, by simpa only [liouvilleForm_flat] using h₅, h₆⟩

theorem areHamiltonianIsotopicMaps_flat :
    KahlerPotential.AreHamiltonianIsotopicMaps (fun y => ‖y‖ ^ 2 / 4) Y f f' ↔
      EmbeddedKahler.IsExactSymplectomorphism Y f ∧ ∃ (H : ℝ → E → ℝ) (Θ : ℝ → E → E),
        EmbeddedKahler.IsExactHamiltonianIsotopy Y H Θ ∧ ∀ y ∈ Y, Θ 1 (f y) = f' y :=
  and_congr isExactSymplectomorphism_flat <| exists₂_congr fun _ _ =>
    and_congr_left fun _ => isExactHamiltonianIsotopy_flat

end KahlerPotential
