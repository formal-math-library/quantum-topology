/-
An object of the sylleptic centre from trivialised double half-braidings.
-/
import Canon.CategoryTheory.Bicategory.TwoCore
import Canon.Lemmas.TopologicalTheories.Fusion.Descent.Factors
import Canon.Lemmas.TopologicalTheories.Fusion.Descent.Lifting
import Canon.Lemmas.TopologicalTheories.Fusion.Descent.Natural
import Canon.Lemmas.TopologicalTheories.Fusion.FixedPoints.ImageSquares

/-!
# Trivialised double braidings descend

Let `K : Z ⟶ C` be a central homomorphism whose lift to the Drinfeld centre is fully faithful on
2-morphisms, and `x` an object of `Z`. Invertible 2-morphisms of the centre that trivialise the
double half-braidings of `K x` with every `K y`, commute with the naturality squares and respect
tensor products come from an object of the sylleptic centre of `Z` over `x`.

## Main results

* `FarTopology.Fusion.Descent.exists_syllepticCentre`.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod
open HigherFusion
open CategoryTheory.Bicategory.MonoidalHomomorphismData

noncomputable section

namespace FarTopology.Fusion.Descent

/-- A cell over a cell extended by squares whose composite is carried to a unit square. -/
theorem overCell_pasteNat_unit {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂}
    [Bicategory.{w₂, v₂} D] {F : A ⥤ᵖ D} {z₀ z₁ w₀ w₁ : D} {X₀ X₁ : A} {c₀ : z₀ ⟶ w₀}
    {c₁ : z₁ ⟶ w₁} {e₀ : w₀ ⟶ F.obj X₀} {e₁ : w₁ ⟶ F.obj X₁} {u₁ : z₀ ⟶ z₁} {u₂ : z₁ ⟶ z₀}
    {v₁ : w₀ ⟶ w₁} {v₂ : w₁ ⟶ w₀} {p₁ : X₀ ⟶ X₁} {p₂ : X₁ ⟶ X₀}
    {n₁ : u₁ ≫ c₁ ≅ c₀ ≫ v₁} {n₂ : u₂ ≫ c₀ ≅ c₁ ≫ v₂}
    {m₁ : v₁ ≫ e₁ ≅ e₀ ≫ F.map p₁} {m₂ : v₂ ≫ e₀ ≅ e₁ ≫ F.map p₂}
    {T : u₁ ≫ u₂ ⟶ 𝟙 z₀} {t : v₁ ≫ v₂ ⟶ 𝟙 w₀} {s : p₁ ≫ p₂ ⟶ 𝟙 X₀}
    (h : LegsComm (Bicategory.sqVPaste n₁ n₂) (Bicategory.unitSquare c₀) T t)
    (ht : F.OverCell (F.compOver m₁ m₂) (F.idOver e₀) t s) :
    F.OverCell (F.compOver (pasteNat n₁ m₁) (pasteNat n₂ m₂)) (F.idOver (c₀ ≫ e₀)) T s := by
  have h' : LegsComm (pasteNat (Bicategory.sqVPaste n₁ n₂) (F.compOver m₁ m₂))
      (pasteNat (Bicategory.unitSquare c₀) (F.idOver e₀)) T (F.map₂ s) := h.pasteNat ht
  have e₁ : pasteNat (Bicategory.sqVPaste n₁ n₂) (F.compOver m₁ m₂) =
      F.compOver (pasteNat n₁ m₁) (pasteNat n₂ m₂) := by
    unfold Pseudofunctor.compOver
    rw [← pasteNat_sqVPaste]
    ext
    simp [pasteNat]
  have e₂ : pasteNat (Bicategory.unitSquare c₀) (F.idOver e₀) = F.idOver (c₀ ≫ e₀) := by
    ext
    simp [pasteNat, Pseudofunctor.idOver, Bicategory.unitSquare]
  rw [e₁, e₂] at h'
  exact h'

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {M : Type u₂} [Bicategory.{w₂, v₂} M]
  {MZ : MonoidalBicategory Z} {C : MonoidalBicategory M}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}
  (K : CentralHomomorphism Br C)

/-- The end of the squares over a triple product is an equivalence. -/
theorem isEquivalence_χLeft (x y z : Z) : Bicategory.IsEquivalence ((hom K).χLeft x y z) :=
  Bicategory.IsEquivalence.comp
    (SymBicatGeneral.isEquivalence_tensorHom C.toTensorAssociator (isEquivalence_χ K x y)
      ⟨𝟙 _, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩)
    (isEquivalence_χ K (MZ.tensorObj x y) z)

/-- A trivialised double half-braiding at a product, read through the comparison, lies over the
trivialisation at the product. -/
theorem overCell_outer {x y z : Z}
    {T : (K.halfBraiding x).app (C.tensorObj (K.obj y) (K.obj z)) ≫
      tensorFamily (K.halfBraiding y).app (K.halfBraiding z).app (K.obj x) ≅ 𝟙 _}
    {t : (K.halfBraiding x).app (K.obj (MZ.tensorObj y z)) ≫
      (K.halfBraiding (MZ.tensorObj y z)).app (K.obj x) ≅ 𝟙 _}
    {τ : Br.braiding.bApp x (MZ.tensorObj y z) ≫ Br.braiding.bApp (MZ.tensorObj y z) x ≅ 𝟙 _}
    (h : LegsComm (Bicategory.sqVPaste ((K.halfBraiding x).squares ((hom K).χApp y z)).symm
      (K.tensorLift y z (K.obj x)).symm) (Bicategory.unitSquare _) T.hom t.hom)
    (ht : (hom K).toPseudofunctor.OverCell
      ((hom K).toPseudofunctor.compOver (K.u x (MZ.tensorObj y z)) (K.u (MZ.tensorObj y z) x))
      ((hom K).toPseudofunctor.idOver ((hom K).χApp x (MZ.tensorObj y z))) t.hom τ.hom) :
    (hom K).toPseudofunctor.OverCell
      ((hom K).toPseudofunctor.compOver (outerRight K x y z) (outerLeft K y z x))
      ((hom K).toPseudofunctor.idOver ((hom K).χRight x y z)) T.hom τ.hom :=
  overCell_pasteNat_unit h ht

/-- Trivialisations of the double half-braidings of `K x` lie over trivialisations of its double
braidings. -/
theorem exists_trivialisation [∀ b b', (K.lift b b').Full] [∀ b b', (K.lift b b').Faithful]
    (x y : Z) (t : (K.halfBraiding x).app (K.obj y) ≫ (K.halfBraiding y).app (K.obj x) ≅ 𝟙 _)
    (ht : CellCompatible
      (compCell (braidingCell (K.halfBraiding x).squares (K.halfBraiding x).monoidality
          (K.halfBraiding y).app)
        (braidingCell (K.halfBraiding y).squares (K.halfBraiding y).monoidality
          (K.halfBraiding x).app))
      (idCell (tensorFamily (K.halfBraiding x).app (K.halfBraiding y).app)) t.hom) :
    ∃ τ : Br.braiding.bApp x y ≫ Br.braiding.bApp y x ≅ 𝟙 _,
      (hom K).toPseudofunctor.OverCell
        ((hom K).toPseudofunctor.compOver (K.u x y) (K.u y x))
        ((hom K).toPseudofunctor.idOver ((hom K).χApp x y)) t.hom τ.hom :=
  exists_iso_overCell K (K.tensorLift x y) (K.tensorLift x y) (isEquivalence_χ K x y)
    (cellCompatible_compOver K (K.tensorLift x y) (K.tensorLift y x) (K.u_comm x y)
      (K.u_comm y x))
    (cellCompatible_idOver K (K.tensorLift x y)) ht

/-- **Trivialised double half-braidings descend.** When the lift to the centre is full and
faithful, invertible 2-morphisms of the centre trivialising the double half-braidings of `K x`
naturally and compatibly with tensor products give an object of the sylleptic centre over `x`. -/
theorem exists_syllepticCentre [∀ b b', (K.lift b b').Full] [∀ b b', (K.lift b b').Faithful]
    (x : Z)
    (t : ∀ y, (K.halfBraiding x).app (K.obj y) ≫ (K.halfBraiding y).app (K.obj x) ≅ 𝟙 _)
    (ht : ∀ y, CellCompatible
      (compCell (braidingCell (K.halfBraiding x).squares (K.halfBraiding x).monoidality
          (K.halfBraiding y).app)
        (braidingCell (K.halfBraiding y).squares (K.halfBraiding y).monoidality
          (K.halfBraiding x).app))
      (idCell (tensorFamily (K.halfBraiding x).app (K.halfBraiding y).app)) (t y).hom)
    (hnat : ∀ {y y' : Z} (g : y ⟶ y'),
      (pasteNat ((K.halfBraiding x).squares (K.map g)) (K.cell g (K.obj x))).hom ≫
          (t y).hom ▷ C.tensorHom (𝟙 (K.obj x)) (K.map g) ≫ (λ_ _).hom =
        C.tensorHom (𝟙 (K.obj x)) (K.map g) ◁ (t y').hom ≫ (ρ_ _).hom)
    (htensor : ∀ y z, ∃ T : (K.halfBraiding x).app (C.tensorObj (K.obj y) (K.obj z)) ≫
        tensorFamily (K.halfBraiding y).app (K.halfBraiding z).app (K.obj x) ≅ 𝟙 _,
      LegsComm (Bicategory.sqVPaste ((K.halfBraiding x).squares ((hom K).χApp y z)).symm
          (K.tensorLift y z (K.obj x)).symm) (Bicategory.unitSquare _) T.hom
          (t (MZ.tensorObj y z)).hom ∧
        tensorCell C.toTensorAssociator (K.obj x) (K.obj y) (K.obj z) T =
          factorsCell ((K.halfBraiding x).monoidality (K.obj y) (K.obj z))
            (hexagonCell (K.halfBraiding y).app (K.halfBraiding z).app (K.obj x)) (t y) (t z)) :
    ∃ a : SyllepticCentre Br, a.obj = x := by
  choose τ hτ using fun y => exists_trivialisation K x y (t y) (ht y)
  refine ⟨⟨x, τ, fun {y y'} g => ?_, fun y z => ?_⟩, rfl⟩
  · have h := overCell_natural K (x := x) (g := g) (hτ y) (hτ y')
    exact overCell_unique K (isEquivalence_χ K x y) h.1 (hnat g ▸ h.2)
  · obtain ⟨T, hT, hTt⟩ := htensor y z
    have h₁ := overCell_tensorCell (H := hom K) (x := x) (y := y) (z := z) _ _
      (overCell_outer K hT (hτ (MZ.tensorObj y z)))
    have h₂ := overCell_factorsCell (H := hom K) (x := x) (y := y) (z := z) (outerRight K x y z)
      (outerLeft K y z x) (overCell_hexR K x y z) (overCell_hexS K y z x) (hτ y) (hτ z)
    rw [trivialiseTensor_eq, trivialiseFactors_eq]
    exact overCell_unique K (isEquivalence_χLeft K x y z) h₁ (hTt ▸ h₂)

end FarTopology.Fusion.Descent
