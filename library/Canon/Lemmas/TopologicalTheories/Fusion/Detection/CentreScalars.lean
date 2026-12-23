/-
The cells of braidings and associators of the centre at a point that moves no summand.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.CentreNormalForm

/-!
# Scalars of braiding and associator cells

The cell of the braiding of two half-braided objects of `2Vect_G^ω` scales by the
antisymmetrised function `C` of the first and ratios of its scalars at summands. At a central
degree that moves no summand the cell of an associator scales by the inverse twist.

## Main results

* `FarTopology.Fusion.Detection.scalesBy_braidingCell`, `scalesBy_braidingCell_fixed`,
  `scalesBy_associatorCell`.
-/

universe u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans Classical

noncomputable section

namespace FarTopology.Fusion.Detection

open HigherFusion HigherFusion.GradedTwoVect

variable {k : Type u} [Field k] {G : Type} [Group G] {ω : (Fin 4 → G) → kˣ}
  {hω : IsNormalizedCocycle ω} {a b c : GradedTwoVect k G}
  (h : TwoHalfBraiding (monoidal ω hω) a) (m : TwoHalfBraiding (monoidal ω hω) b)
  (l : TwoHalfBraiding (monoidal ω hω) c)

/-- A component moves summands by the action of its half-braiding. -/
theorem moves_appHom (y : GradedTwoVect k G) :
    Moves (TwistedCentre.appHom h y) fun p => (p.2, TwistedCentre.perm h (y.deg p.2) p.1) :=
  TwistedCentre.moves_app h y rfl

variable {x : G}

/-- The cell of a braiding at any object. -/
theorem scalesBy_braidingCell (X : GradedTwoVect k G) :
    ScalesBy (braidingCell (S := tensorAssociator k G) (h := TwistedCentre.appHom h)
      (fun g => TwistedCentre.appSquare h g) (TwistedCentre.appMon h)
      (TwistedCentre.appHom l) X).hom fun p =>
      TwistedCentre.coeff h (X.deg p.2) (c.deg (TwistedCentre.perm l (X.deg p.2) p.1.2)) p.1.1 /
          TwistedCentre.coeff h (c.deg p.1.2) (X.deg p.2) p.1.1 *
        (TwistedCentre.summandScalar h c p.1.1 p.1.2 /
          TwistedCentre.summandScalar h c (TwistedCentre.perm h (X.deg p.2) p.1.1)
            (TwistedCentre.perm l (X.deg p.2) p.1.2)) *
        (TwistedCentre.summandScalar h X (TwistedCentre.perm h (c.deg p.1.2) p.1.1) p.2 /
          TwistedCentre.summandScalar h X p.1.1 p.2) := by
  simp only [braidingCell, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  unfold tensorFamily
  apply ScalesBy.congr
  repeat' with_reducible first
    | exact ScalesBy.inv (TwistedCentre.scalesBy_mon h _ _)
    | exact ScalesBy.inv (TwistedCentre.scalesBy_square h (moves_appHom l _))
    | apply ScalesBy.comp
    | apply ScalesBy.whiskerRight
    | apply ScalesBy.whiskerLeft
    | apply ScalesBy.of_isPlain
  repeat' with_reducible first
    | apply moves_assocApp
    | apply moves_assocInvApp
    | exact moves_id _
    | apply Moves.tensorHom
    | apply Moves.comp
  any_goals exact moves_appHom _ _
  any_goals exact TwistedCentre.scalesBy_mon h _ _
  all_goals first | exact rfl | skip
  rintro ⟨⟨i, j⟩, z⟩
  simp only [one_mul, mul_one]
  change (TwistedCentre.monScalar h c X ((i, j), z))⁻¹ *
      ((TwistedCentre.summandScalar h ((tensorAssociator k G).tensorObj X c) i
          (z, TwistedCentre.perm l (X.deg z) j) /
        TwistedCentre.summandScalar h ((tensorAssociator k G).tensorObj c X) i (j, z))⁻¹ *
        TwistedCentre.monScalar h X c ((i, z), TwistedCentre.perm l (X.deg z) j)) =
    TwistedCentre.coeff h (X.deg z) (c.deg (TwistedCentre.perm l (X.deg z) j)) i /
        TwistedCentre.coeff h (c.deg j) (X.deg z) i *
      (TwistedCentre.summandScalar h c i j /
        TwistedCentre.summandScalar h c (TwistedCentre.perm h (X.deg z) i)
          (TwistedCentre.perm l (X.deg z) j)) *
      (TwistedCentre.summandScalar h X (TwistedCentre.perm h (c.deg j) i) z /
        TwistedCentre.summandScalar h X i z)
  rw [TwistedCentre.monScalar_eq h (x := c) (y := X) i j z,
    TwistedCentre.monScalar_eq h (x := X) (y := c) i z (TwistedCentre.perm l (X.deg z) j)]
  have := TwistedCentre.summandScalar_ne_zero h c (TwistedCentre.perm h (X.deg z) i)
    (TwistedCentre.perm l (X.deg z) j)
  have := TwistedCentre.summandScalar_ne_zero h ((tensorAssociator k G).tensorObj X c) i
    (z, TwistedCentre.perm l (X.deg z) j)
  have := TwistedCentre.summandScalar_ne_zero h ((tensorAssociator k G).tensorObj c X) i (j, z)
  have := TwistedCentre.summandScalar_ne_zero h X i z
  have := TwistedCentre.coeff_ne_zero' h (c.deg j) (X.deg z) i
  field_simp

/-- The cell of a braiding at a degree that moves no summand. -/
theorem scalesBy_braidingCell_fixed (hp : ∀ i, TwistedCentre.perm h x i = i)
    (hq : ∀ j, TwistedCentre.perm l x j = j) :
    ScalesBy (braidingCell (S := tensorAssociator k G) (h := TwistedCentre.appHom h)
      (fun g => TwistedCentre.appSquare h g) (TwistedCentre.appMon h)
      (TwistedCentre.appHom l) (point x)).hom fun p =>
      TwistedCentre.coeff h x (c.deg p.1.2) p.1.1 / TwistedCentre.coeff h (c.deg p.1.2) x p.1.1 :=
  (scalesBy_braidingCell h l (point x)).congr fun p => by
    obtain ⟨q, u⟩ := p
    obtain rfl : u = () := rfl
    rw [TwistedCentre.summandScalar_point, TwistedCentre.summandScalar_point, div_one, mul_one]
    change TwistedCentre.coeff h x (c.deg (TwistedCentre.perm l x q.2)) q.1 /
        TwistedCentre.coeff h (c.deg q.2) x q.1 *
      (TwistedCentre.summandScalar h c q.1 q.2 /
        TwistedCentre.summandScalar h c (TwistedCentre.perm h x q.1)
          (TwistedCentre.perm l x q.2)) = _
    rw [hp, hq, div_self (TwistedCentre.summandScalar_ne_zero h c q.1 q.2), mul_one]

/-- The cell of an associator at a central degree that moves no summand. -/
theorem scalesBy_associatorCell (hx : ∀ g, Commute x g) (hp : ∀ i, TwistedCentre.perm h x i = i)
    (hm : ∀ i, TwistedCentre.perm m x i = i) (hq : ∀ j, TwistedCentre.perm l x j = j) :
    ScalesBy (associatorCell (S := tensorAssociator k G) (pentagonator (k := k) ω)
      (TwistedCentre.appHom h) (TwistedCentre.appHom m)
      (TwistedCentre.appHom l) (point x)).hom fun p =>
      (TwistedCentre.twist ω x (a.deg p.1.1.1) (b.deg p.1.1.2) (c.deg p.1.2))⁻¹ := by
  simp only [associatorCell, HigherFusion.leftComp_eq, HigherFusion.rightComp_eq, tensorHomIso_hom,
    pentagonLeftIso, pentagonRightIso, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv,
    Iso.refl_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
  unfold tensorFamily
  apply ScalesBy.congr
  repeat' with_reducible first
    | exact ScalesBy.inv (TwistedCentre.scalesBy_pentagonator _ _ _ _)
    | exact TwistedCentre.scalesBy_pentagonator _ _ _ _
    | apply ScalesBy.comp
    | apply ScalesBy.whiskerRight
    | apply ScalesBy.whiskerLeft
    | apply ScalesBy.of_isPlain
  repeat' with_reducible first
    | apply moves_assocApp
    | apply moves_assocInvApp
    | exact moves_id _
    | apply Moves.tensorHom
    | apply Moves.comp
  any_goals exact moves_appHom _ _
  all_goals first | exact rfl | skip
  rintro ⟨⟨⟨i, j⟩, r⟩, u⟩
  simp only [one_mul, mul_one]
  change (ω ![a.deg i, b.deg j, c.deg r, x] : k) *
      ((ω ![a.deg i, b.deg j, x, c.deg (TwistedCentre.perm l x r)] : k)⁻¹ *
        ((ω ![a.deg i, x, b.deg (TwistedCentre.perm m x j),
              c.deg (TwistedCentre.perm l x r)] : k) *
          (ω ![x, a.deg (TwistedCentre.perm h x i), b.deg (TwistedCentre.perm m x j),
              c.deg (TwistedCentre.perm l x r)] : k)⁻¹)) = _
  rw [hp, hm, hq, TwistedCentre.twist]
  have hd : ∀ g : G, g⁻¹ * x * g = x := fun g => by
    rw [mul_assoc, (hx g).eq, inv_mul_cancel_left]
  rw [hd, hd, hd]
  simp only [inv_div]
  field_simp

end FarTopology.Fusion.Detection

end
