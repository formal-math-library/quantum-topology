import Canon.Lemmas.MainEquivalence.Deformations.Proofs.ProductOperators

/-!
# Products on the spread prestack

The products of crystals on tuples of points and of representations at the labels live on the spread
prestack.  A new point moves past such a product: a map with coefficients at the new point, for each
representation at one other point, gives a map for each product, by the Leibniz rule.

## Main definitions

* `SatakeTheory.MainEquivalence.atLabel`, `SatakeTheory.MainEquivalence.afterLabel`,
  `SatakeTheory.MainEquivalence.atPair`: pullbacks of sheaves along maps of labels.
* `SatakeTheory.MainEquivalence.ColourProduct.spreadColour`: the sheaves of products.
* `SatakeTheory.MainEquivalence.ColourProduct.commutator`: the maps with coefficients.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry LanglandsStatement LanglandsSpectral
  AlgebraicGeometry SatakeTheory.Tori DerivedGeometry.Prestack
open Functor.LaxMonoidal Functor.OplaxMonoidal
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {A : Type*} [Category* A]
  {X : Over (Spec (CommRingCat.of k))} {W : Prestack k} {m : ℕ}

/-- Sheaves for one label, at a label. -/
abbrev atLabel {ι : Type u} (i : ι) : sheafColours (spreadPrestack X W (Labels.{u} 0)) ⥤
    sheafColours (spreadPrestack X W ι) :=
  colourPullback (spreadDiagonal X W fun _ => i)

variable (X W m) in
/-- Sheaves for some labels, after a new label. -/
abbrev afterLabel : sheafColours (spreadPrestack X W (Labels.{u} m)) ⥤
    sheafColours (spreadPrestack X W (Labels.{u} (m + 1))) :=
  colourPullback (spreadDiagonal X W fun i => ⟨i.down.succ⟩)

/-- Sheaves for two labels, at the new label and another one. -/
abbrev atPair (i : Labels.{u} m) : sheafColours (spreadPrestack X W (Labels.{u} 1)) ⥤
    sheafColours (spreadPrestack X W (Labels.{u} (m + 1))) :=
  colourPullback (spreadDiagonal X W fun j => ⟨![0, i.down.succ] j.down⟩)

variable (B : sheafColours (spreadPrestack X W (Labels.{u} 0))) (i : Labels.{u} m)

theorem afterLabel_atLabel : (afterLabel X W m).obj ((atLabel i).obj B) =
    (atLabel (⟨i.down.succ⟩ : Labels.{u} (m + 1))).obj B :=
  colourPullback_obj_comp (spreadDiagonal_comp X W _ _).symm B

theorem atPair_atLabel_one : (atPair i).obj ((atLabel (⟨1⟩ : Labels.{u} 1)).obj B) =
    (atLabel (⟨i.down.succ⟩ : Labels.{u} (m + 1))).obj B :=
  colourPullback_obj_comp (spreadDiagonal_comp X W _ _).symm B

theorem atPair_atLabel_zero : (atPair i).obj ((atLabel (⟨0⟩ : Labels.{u} 1)).obj B) =
    (atLabel (⟨0⟩ : Labels.{u} (m + 1))).obj B :=
  colourPullback_obj_comp (spreadDiagonal_comp X W _ _).symm B

namespace ColourProduct

variable (V : A ⥤ sheafColours (spreadPrestack X W (Labels.{u} 0)))

/-- The sheaf of a product on the spread prestack. -/
def spreadColour : ColourProduct A X (Labels.{u} m) →
    sheafColours (spreadPrestack X W (Labels.{u} m))
  | crystal P => (colourPullback (spreadProj X W _)).obj P
  | value i U => (atLabel i).obj (V.obj U)
  | tensor M N => spreadColour M ⊗ spreadColour N

attribute [local instance] additiveColours

variable {V} {C : sheafColours (spreadPrestack X W (Labels.{u} 0))}
  (θ : ∀ U : A, (atLabel (⟨1⟩ : Labels.{u} 1)).obj (V.obj U) ⟶
    (atLabel (⟨1⟩ : Labels.{u} 1)).obj (V.obj U) ⊗ (atLabel (⟨0⟩ : Labels.{u} 1)).obj C)

/-- **The Leibniz rule** for a new label: the map with coefficients there on a product that comes
from such maps on the representations at one label, and from zero on crystals. -/
def commutator : ∀ M : ColourProduct A X (Labels.{u} m),
    (afterLabel X W m).obj (M.spreadColour V) ⟶ (afterLabel X W m).obj (M.spreadColour V) ⊗
      (atLabel (⟨0⟩ : Labels.{u} (m + 1))).obj C
  | crystal _ => 0
  | value i U =>
    have h := (afterLabel_atLabel (V.obj U) i).trans (atPair_atLabel_one (V.obj U) i).symm
    eqToHom h ≫ withCoefficients (atPair i) (θ U) (eqToHom (atPair_atLabel_zero C i)) ≫
      eqToHom h.symm ▷ _
  | tensor M N => δ _ _ _ ≫ leibniz (𝟙 _) (commutator M) (𝟙 _) (commutator N) ≫ μ _ _ _ ▷ _

end ColourProduct

end SatakeTheory.MainEquivalence
