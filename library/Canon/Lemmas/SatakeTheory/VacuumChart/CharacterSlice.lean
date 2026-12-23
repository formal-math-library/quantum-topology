import Canon.LanglandsStatement.ExtensionCharacter
import Canon.LanglandsStatement.RootSection
import Canon.Lemmas.LanglandsStatement.Whittaker.TransitionAtlas
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Basic
import Canon.Lemmas.SatakeTheory.VacuumChart.DualFrame

/-!
# Charts for coefficients

The coefficient of a crystal along the bundles with a fixed torus bundle, twisted by a character, is
computed on a chart of the gerbe of square roots around an atlas of these bundles.

## Main definitions

* `DerivedGeometry.ClassicalPrestack.SliceChart.Isolates`: a covector with the values of a linear
  form on the affine space is at the origin.
* `SatakeTheory.MainEquivalence.CharacterSlice`: charts on which a character is a linear form.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement ClassicalLanglands
open DerivedGeometry DerivedGeometry.ClassicalPrestack BunUnipotent

/-- A covector on a chart around an affine space that has the values of a linear form there and
vanishes on some coordinates is at the origin, and is zero in all weights that are not positive. -/
def DerivedGeometry.ClassicalPrestack.SliceChart.Isolates {k : Type u} [Field k]
    {Y : ClassicalPrestack k} {a : Y.obj} {n : ℕ} (S : SliceChart Y a n) (c : Fin n → k)
    (I : Finset (Fin n)) {x : Y.obj} (ξ : Covector x) : Prop :=
  ∀ g : S.point ⟶ x, (∀ l, S.weight l ≤ 0 → (Y.p.map g).hom (S.coordinates.coord l) = 0) →
    (∀ l, 0 < S.weight l → ξ.coordinates S.coordinates g l = algebraMap k _ (c l)) →
    (∀ l ∈ I, S.weight l ≤ 0 → ξ.coordinates S.coordinates g l = 0) → ∀ l,
      (Y.p.map g).hom (S.coordinates.coord l) = 0 ∧
        (S.weight l ≤ 0 → ξ.coordinates S.coordinates g l = 0)

namespace SatakeTheory.MainEquivalence

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {X : Over (Spec (CommRingCat.of k))} {F : SchemeTorsor P.torusGroup X}
  {L : StackLine (bunStack X (hopfGroup k H))} {V : ModuleCat.{u} k} [Module.Invertible k V]
  (i : StackLine.Iso ((StackLine.constant (bunUnipotentStack P X F) V).tensor
    (StackLine.constant (bunUnipotentStack P X F) V)) (L.pullback (bunUnipotentToBunGroup P X F)))
  (ψ : (bunUnipotentStack P X F).toBasedCategory ⥤ᵇ (affineLine k).toBasedCategory)

/-- A chart of the gerbe of square roots around an atlas of the bundles with fixed torus bundle on
which a character is a linear form in the coordinates of weight one, with a dual frame of as many
fields as the fibres of the atlas have dimensions. -/
structure CharacterSlice where
  /-- The dimension of the chart. -/
  dim : ℕ
  /-- The dimension of the fibres of the atlas. -/
  fibreDim : ℕ
  /-- The atlas. -/
  atlas : BunUnipotentPoint P X F
  exists_coproduct : ∀ a : BunUnipotentPoint P X F,
    ∃ (b : BunUnipotentPoint P X F) (m₁ : a ⟶ b) (m₀ : atlas ⟶ b)
      (x : Fin fibreDim → b.borel.algebra), IsFreeExtension m₁.borel.map x ∧
        ∀ {y : BunUnipotentPoint P X F} (f₁ : a ⟶ y) (f₀ : atlas ⟶ y),
          ∃! t : b ⟶ y, m₁ ≫ t = f₁ ∧ m₀ ≫ t = f₀
  /-- The chart. -/
  chart : SliceChart (squareRootGerbe L)
    ((rootSection (bunUnipotentToBunGroup P X F) i).obj atlas) dim
  /-- The coefficients of the character, up to the sign. -/
  value : Fin dim → k
  value_eq_zero : ∀ j, chart.weight j ≠ 1 → value j = 0
  lineValue_eq : lineValue ψ atlas =
    -∑ j, value j • ((squareRootGerbe L).p.map chart.slice).hom (chart.coordinates.coord j)
  /-- The coordinates to which the frame is dual. -/
  index : Finset (Fin dim)
  /-- The frame. -/
  field : Fin dim → Derivation k ((squareRootGerbe L).p.obj chart.point)
    ((squareRootGerbe L).p.obj chart.point)
  isDualFrame : chart.IsDualFrame value index field
  weight_le : ∀ j ∈ index, chart.weight j ≤ 0
  card_index : index.card = fibreDim

end SatakeTheory.MainEquivalence

end
