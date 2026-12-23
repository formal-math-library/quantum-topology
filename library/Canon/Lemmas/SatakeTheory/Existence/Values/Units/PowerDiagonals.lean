import Canon.ClassicalLanglands.Curve
import Canon.ClassicalLanglands.DModule.InverseImage
import Canon.DerivedGeometry.SmoothVarieties
import Canon.Lemmas.ClassicalLanglands.DModule.PureDimension
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.TupleDimension

/-!
# The diagonals of the powers of a curve

The locus of a power of a curve where two coordinates agree is the power with one label less, and
its codimension is one.

## Main definitions and results

* `SatakeTheory.powerDiagonal`: the diagonal of two labels.
* `SatakeTheory.isClosedImmersion_powerDiagonal`: it is closed.
* `SatakeTheory.dimensionLocus_power_eq_top`: its codimension is one.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry
open AlgebraicGeometry.BeilinsonDrinfeld

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {I : Type u} [Finite I]
  {i j : I} (hij : i ≠ j)

open Classical in
/-- The label `j` moved to `i`, and the others kept. -/
def mergeLabel (l : I) : {l // l ≠ j} :=
  if h : l = j then ⟨i, hij⟩ else ⟨l, h⟩

omit [Finite I] in
theorem mergeLabel_left : mergeLabel hij i = ⟨i, hij⟩ :=
  dif_neg hij

omit [Finite I] in
theorem mergeLabel_right : mergeLabel hij j = ⟨i, hij⟩ :=
  dif_pos rfl

omit [Finite I] in
theorem mergeLabel_comp_val : mergeLabel hij ∘ Subtype.val = id :=
  funext fun l => dif_neg l.2

variable (X) in
/-- **The diagonal of two labels** in the power of a scheme. -/
def powerDiagonal : power X {l // l ≠ j} ⟶ power X I :=
  powerMap X (mergeLabel hij)

theorem powerDiagonal_comp_powerMap : powerDiagonal X hij ≫ powerMap X Subtype.val = 𝟙 _ := by
  rw [powerDiagonal, powerMap_comp, mergeLabel_comp_val]
  exact power_hom_ext fun _ => by simp [powerMap]

/-- The two coordinates agree on the diagonal. -/
theorem coord_comp_powerDiagonal {T : Over (Spec (CommRingCat.of k))}
    (x : T ⟶ power X {l // l ≠ j}) :
    coord (x ≫ powerDiagonal X hij) i = coord (x ≫ powerDiagonal X hij) j := by
  rw [powerDiagonal, coord_comp_powerMap, coord_comp_powerMap, mergeLabel_left, mergeLabel_right]

/-- Points with two equal coordinates lie on the diagonal. -/
theorem comp_powerMap_comp_powerDiagonal {T : Over (Spec (CommRingCat.of k))} {x : T ⟶ power X I}
    (h : coord x i = coord x j) : (x ≫ powerMap X Subtype.val) ≫ powerDiagonal X hij = x := by
  refine power_hom_ext fun l => ?_
  rw [powerDiagonal, coord_comp_powerMap, coord_comp_powerMap]
  by_cases hl : l = j
  · subst hl
    rw [mergeLabel_right, h]
  · rw [show mergeLabel hij l = ⟨l, hl⟩ from dif_neg hl]

/-- **The diagonal is closed.** -/
instance isClosedImmersion_powerDiagonal [IsSeparated X.hom] :
    IsClosedImmersion (powerDiagonal X hij).left := by
  have : IsSeparated (power X I).hom := property_power_hom @IsSeparated inferInstance I
  let p : power X I ⟶ power X {l // l ≠ j} := powerMap X Subtype.val
  have : IsSeparated (p.left ≫ (power X {l // l ≠ j}).hom) := (Over.w p).symm ▸ this
  have : IsSeparated p.left := IsSeparated.of_comp p.left (power X {l // l ≠ j}).hom
  have h : (powerDiagonal X hij).left ≫ p.left = 𝟙 _ :=
    congrArg CommaMorphism.left (powerDiagonal_comp_powerMap hij)
  have : IsClosedImmersion ((powerDiagonal X hij).left ≫ p.left) := h ▸ inferInstance
  exact IsClosedImmersion.of_comp _ p.left

/-- **The powers of a curve** have the number of their labels as dimension. -/
theorem dimensionLocus_power [SmoothOfRelativeDimension 1 X.hom] :
    dimensionLocus (power X I) (Nat.card I) = ⊤ :=
  have := smoothOfRelativeDimension_power (X := X) I
  dimensionLocus_eq_top_of_smoothOfRelativeDimension (Nat.card I)

/-- **The codimension of the diagonal is one.** -/
theorem dimensionLocus_power_eq_top [SmoothOfRelativeDimension 1 X.hom] (j : I) :
    dimensionLocus (power X I) (Nat.card {l // l ≠ j} + 1) = ⊤ := by
  classical
  rw [← dimensionLocus_power, ← Nat.card_congr (Equiv.optionSubtypeNe j), Finite.card_option]

end SatakeTheory

end
