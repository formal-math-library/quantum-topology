import Canon.Lemmas.Supplements.SymmetricBicategory.SkeletalValues

/-!
# Hexagonators and syllepses of skeletal monoidal bicategories

The components of a braiding of `Skeletal G H A` can have any degrees `χ a b` in `H`. It has
hexagonators exactly if `χ` is additive in both variables with values on which the form `ω` vanishes
(`nonempty_hexagonators_iff`), and a syllepsis exactly if `χ b a = -χ a b`
(`nonempty_syllepsis_iff`). Their labels can then be chosen freely (`hexagonators`, `syllepsis`).
-/

open CategoryTheory Bicategory

namespace Supplements.Skeletal

variable {G H A : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup A] (ω : H →+ H →+ A)
  (hω : ∀ x y, ω x y = -ω y x) (u : G → G → G → A) (χ : G → G → H) (v : G → G → A)

/-- The hexagonators with the labels `r` and `s`. -/
def hexagonators (h₁ : ∀ a b c, χ a (b + c) = χ a b + χ a c)
    (h₂ : ∀ a b c, χ (a + b) c = χ a c + χ b c) (h₀ : ∀ a b x, ω (χ a b) x = 0)
    (r s : G → G → G → A) : Hexagonators (braiding ω hω u χ v) where
  hexR a b c := isoOf (r a.pt b.pt c.pt) (by simp [h₁])
  hexR_naturality f g h := hom_ext (by
    simp [eq_of_hom f, eq_of_hom g, eq_of_hom h, h₀, hω _ (χ _ _)]
    abel)
  hexS a b c := isoOf (s a.pt b.pt c.pt) (by simp [h₂, add_comm])
  hexS_naturality f g h := hom_ext (by
    simp [eq_of_hom f, eq_of_hom g, eq_of_hom h, h₀, hω _ (χ _ _)]
    abel)

/-- The syllepsis with the labels `s`. -/
def syllepsis (h : ∀ a b, χ b a = -χ a b) (s : G → G → A) : Syllepsis (braiding ω hω u χ v) where
  app a b := isoOf (s a.pt b.pt) (h b.pt a.pt)
  naturality f g := by
    obtain rfl := eq_of_hom f
    obtain rfl := eq_of_hom g
    exact hom_ext ((add_comm _ _).trans (congrArg (· + _) (hω _ _).symm))

section Labels

variable {χ} (a b c : Skeletal G H A)

@[simp]
theorem lbl_hexR (h₁ h₂ h₀) (r s : G → G → G → A) :
    lbl ((hexagonators ω hω u χ v h₁ h₂ h₀ r s).hexR a b c).hom = r a.pt b.pt c.pt := rfl

@[simp]
theorem lbl_hexS (h₁ h₂ h₀) (r s : G → G → G → A) :
    lbl ((hexagonators ω hω u χ v h₁ h₂ h₀ r s).hexS a b c).hom = s a.pt b.pt c.pt := rfl

@[simp]
theorem lbl_syllepsis_app (h) (s : G → G → A) :
    lbl ((syllepsis ω hω u χ v h s).app a b).hom = s a.pt b.pt := rfl

end Labels

/-- A braiding has hexagonators exactly if its degrees are additive in both variables and the form
`ω` vanishes on them. -/
theorem nonempty_hexagonators_iff : Nonempty (Hexagonators (braiding ω hω u χ v)) ↔
    (∀ a b c, χ a (b + c) = χ a b + χ a c) ∧ (∀ a b c, χ (a + b) c = χ a c + χ b c) ∧
      ∀ a b x, ω (χ a b) x = 0 := by
  refine ⟨fun ⟨K⟩ => ⟨fun a b c => ?_, fun a b c => ?_, fun a b x => ?_⟩, fun ⟨h₁, h₂, h₀⟩ =>
    ⟨hexagonators ω hω u χ v h₁ h₂ h₀ 0 0⟩⟩
  · simpa using deg_eq (K.hexR ⟨a⟩ ⟨b⟩ ⟨c⟩).hom
  · simpa [add_comm] using deg_eq (K.hexS ⟨a⟩ ⟨b⟩ ⟨c⟩).hom
  · simpa [hω _ (χ _ _)] using congrArg lbl (K.hexR_naturality (𝟙 (⟨a⟩ : Skeletal G H A))
      (𝟙 (⟨b⟩ : Skeletal G H A)) (arrow x (rfl : (⟨b⟩ : Skeletal G H A) = ⟨b⟩)))

/-- A braiding has a syllepsis exactly if its degrees are antisymmetric. -/
theorem nonempty_syllepsis_iff :
    Nonempty (Syllepsis (braiding ω hω u χ v)) ↔ ∀ a b, χ b a = -χ a b :=
  ⟨fun ⟨σ⟩ a b => deg_eq (σ.app ⟨b⟩ ⟨a⟩).hom, fun h => ⟨syllepsis ω hω u χ v h 0⟩⟩

end Supplements.Skeletal
