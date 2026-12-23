import Canon.Other.Proofs.Lemmas.Category.Bicategory.Over

/-!
# Squares of 1-morphisms over an object

A square whose four sides lie over the target lies over it when its pastings do. Composites of
squares and inverted squares over the target are over it, and a square lying over the target is
natural to the squares of its sides.

## Main results

* `BicatOver.isOver_invert`, `BicatOver.isOver_comp`: inverted and composite squares.
* `BicatOver.IsOver.isNatural_comp`: naturality from a square over the target.
-/

universe w v u

namespace Canon.BicatOver

open CategoryTheory Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b c d a'' b'' t : B} {P : a ⟶ t} {Q : b ⟶ t}
  {R : c ⟶ t} {S : d ⟶ t}

/-- An inverse over the target is determined by the counit being over it. -/
theorem eq_inv_of_isOver_counit {f : a ⟶ b} {g : b ⟶ a} (i : WeakInverse f g) {r : f ≫ Q ≅ P}
    {r' : g ≫ P ≅ Q} (h : IsOver i.counit.hom (comp r' r) (λ_ Q)) : r' = inv i r := by
  ext
  simp only [IsOver, Iso.trans_hom, whiskerLeftIso_hom] at h
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  rw [h]
  simp

/-- The target moved past an inverse. -/
theorem postComp_inv {t' : B} {f : a ⟶ b} {g : b ⟶ a} (i : WeakInverse f g) (r : f ≫ Q ≅ P)
    (K : t ⟶ t') : postComp (inv i r) K = inv i (postComp r K) := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerRightIso_inv]
  bicategory

variable {a' b' : B} {P' : a' ⟶ t} {Q' : b' ⟶ t}

/-- A composite of squares over the target lies over it. -/
theorem isOver_comp {u : a ⟶ b} {v : a' ⟶ b'} {w : a'' ⟶ b''} {f : a ⟶ a'} {g : b ⟶ b'}
    {f' : a' ⟶ a''} {g' : b' ⟶ b''} {P'' : a'' ⟶ t} {Q'' : b'' ⟶ t}
    {s : BicatSquare u v f g} {s' : BicatSquare v w f' g'} {rf : f ≫ P' ≅ P}
    {rv : v ≫ Q' ≅ P'} {ru : u ≫ Q ≅ P} {rg : g ≫ Q' ≅ Q} {rf' : f' ≫ P'' ≅ P'}
    {rw' : w ≫ Q'' ≅ P''} {rg' : g' ≫ Q'' ≅ Q'}
    (hs : IsOver s.hom (comp rf rv) (comp ru rg))
    (ht : IsOver s'.hom (comp rf' rw') (comp rv rg')) :
    IsOver (BicatSquare.comp s s').hom (comp (comp rf rf') rw') (comp ru (comp rg rg')) := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  exact (isOver_associator rf rf' rw').trans ((ht.whiskerLeft rf).trans
    ((isOver_associator rf rv rg').inv_cells.trans
      ((hs.whiskerRight rg').trans (isOver_associator ru rg rg'))))

/-- An inverted square over the target lies over it. -/
theorem isOver_invert {u : a ⟶ b} {v : a' ⟶ b'} {f : a ⟶ a'} {g : b ⟶ b'} {f' : a' ⟶ a}
    {g' : b' ⟶ b} (s : BicatSquare u v f g) (i : WeakInverse f f') (j : WeakInverse g g')
    (hj : j.unit.inv ▷ g ≫ (λ_ g).hom = (α_ g g' g).hom ≫ g ◁ j.counit.hom ≫ (ρ_ g).hom)
    {rf : f ≫ P' ≅ P} {rv : v ≫ Q' ≅ P'}
    {ru : u ≫ Q ≅ P} {rg : g ≫ Q' ≅ Q} (h : IsOver s.hom (comp rf rv) (comp ru rg)) :
    IsOver (BicatSquare.invert s i j).hom (comp (inv i rf) ru) (comp rv (inv j rg)) := by
  have h₁ := ((isOver_associator (inv i rf) ru rg).trans
    ((h.inv_cells.whiskerLeft (inv i rf)).trans
      ((isOver_associator (inv i rf) rf rv).inv_cells.trans
        (((isOver_counit i rf).whiskerRight rv).trans (isOver_leftUnitor rv))))).whiskerRight
    (inv j rg)
  have h₂ := (isOver_rightUnitor (comp (inv i rf) ru)).inv_cells.trans
    (((IsOver.inv_cells (η := j.unit.symm) (isOver_unit j rg hj)).whiskerLeft
        (comp (inv i rf) ru)).trans
      ((isOver_associator (comp (inv i rf) ru) rg (inv j rg)).inv_cells.trans h₁))
  convert h₂ using 1
  simp [BicatSquare.invert]

/-- A square over the target is natural to the squares by which its sides lie over it. -/
theorem IsOver.isNatural_comp {p q p' q' x x' : B} {αp : p ⟶ p'} {αq : q ⟶ q'} {αx : x ⟶ x'}
    {Fh : p ⟶ q} {Gh : p' ⟶ q'} {FX : q ⟶ x} {GX : q' ⟶ x'} {FY : p ⟶ x} {GY : p' ⟶ x'}
    {S₀ : BicatSquare αp αq Fh Gh} {T : BicatSquare αq αx FX GX} {W : BicatSquare αp αx FY GY}
    {mF : Fh ≫ FX ≅ FY} {mG : Gh ≫ GX ≅ GY}
    (h : IsOver S₀.hom (comp (BicatOver.postComp mF αx) T.symm) (comp W.symm mG)) :
    BicatSquare.IsNatural (BicatSquare.comp S₀ T) W mF.hom mG.hom := by
  simp only [IsOver, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom] at h
  simp only [BicatSquare.IsNatural, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom, Category.assoc]
  have h' : S₀.hom ▷ GX ≫ (α_ αp Gh GX).hom ≫ αp ◁ mG.hom =
      ((α_ Fh αq GX).hom ≫ Fh ◁ T.inv ≫ (α_ Fh FX αx).inv ≫ mF.hom ▷ αx) ≫ W.hom := by
    simp [← h]
  rw [h']
  simp

end Canon.BicatOver
