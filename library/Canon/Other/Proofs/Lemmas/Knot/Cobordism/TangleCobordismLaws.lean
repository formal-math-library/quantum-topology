import Canon.Other.Proofs.Knot.Cobordism.TangleCobordism
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.CollarRest
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.StackAssoc
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Supported.Equivalence
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Supported.Retime
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Supported.TangleTransplant

/-!
# The laws of cobordisms between tangle diagrams

Isotopy is an equivalence; up to it the product is a unit for stacking and stacking is
associative. Degrees add under stacking and the product has degree zero.

## Main results

* `TangleCobordism.isIsotopic_equivalence`;
* `TangleCobordism.stack_product_left`, `TangleCobordism.stack_product_right`,
  `TangleCobordism.stack_assoc`;
* `TangleCobordism.degree_product`, `TangleCobordism.degree_stack`.
-/

noncomputable section

open Set

namespace Canon.TangleCobordism

variable {X Y Y' Y'' : DrawnDiagram} {c : ℝ × ℝ} {r : ℝ} {b : ℕ}
  {W W' W'' W''' : DrawnTangle b}

/-- The disc of a cobordism between tangle diagrams has positive radius. -/
theorem radius_pos (C : TangleCobordism X Y c r W W') : 0 < r :=
  C.isOver.isPiece.proper.radius_pos

/-- Isotopy of cobordisms between tangle diagrams is an equivalence. -/
theorem isIsotopic_equivalence :
    Equivalence (IsIsotopic (X := X) (Y := Y) (c := c) (r := r) (W := W) (W' := W')) :=
  ⟨fun C => LinkCobordism.IsIsotopicOver.refl C.toLinkCobordism C.radius_pos,
    fun h => LinkCobordism.IsIsotopicOver.symm h,
    fun h h' => LinkCobordism.IsIsotopicOver.trans h h'⟩

/-- The product below is a unit up to isotopy. -/
theorem stack_product_left (C : TangleCobordism X Y c r W W') :
    ((product X W C.isOver).stack C).IsIsotopic C :=
  let ⟨h, H⟩ := LinkCobordism.exists_retime_stack_product_left C.isCollared
  LinkCobordism.isIsotopicOver_retime ((product X W C.isOver).stack C).isSupported C.isSupported h H

/-- The product above is a unit up to isotopy. -/
theorem stack_product_right (C : TangleCobordism X Y c r W W') :
    (C.stack (product Y W' C.isOver')).IsIsotopic C :=
  let ⟨h, H⟩ := LinkCobordism.exists_retime_stack_product_right C.isCollared
  LinkCobordism.isIsotopicOver_retime (C.stack (product Y W' C.isOver')).isSupported C.isSupported
    h H

/-- Stacking is associative up to isotopy. -/
theorem stack_assoc (C : TangleCobordism X Y c r W W') (C' : TangleCobordism Y Y' c r W' W'')
    (C'' : TangleCobordism Y' Y'' c r W'' W''') :
    ((C.stack C').stack C'').IsIsotopic (C.stack (C'.stack C'')) :=
  let ⟨h, H⟩ := LinkCobordism.exists_retime_stack_assoc C.isCollared C'.isCollared C''.isCollared
  LinkCobordism.isIsotopicOver_retime ((C.stack C').stack C'').isSupported
    (C.stack (C'.stack C'')).isSupported h H

/-- Isotopic cobordisms between tangle diagrams have the same degree. -/
theorem degree_eq_of_isIsotopic {C C' : TangleCobordism X Y c r W W'} (h : C.IsIsotopic C') :
    C.degree = C'.degree := by
  have hC := LinkCobordism.IsIsotopicRelCollars.hasEulerChar
    ((LinkCobordism.IsIsotopicOver.isIsotopicRelBoundary h).isIsotopicRelCollars C.isCollared
      C'.isCollared) C.hasEulerChar
  exact (C'.hasEulerChar.unique hC).symm

/-- The product has degree zero. -/
theorem degree_product (hW : W.IsOver X.link c r) : (product X W hW).degree = 0 := by
  have h : HasEulerChar ↥(X.link.image ×ˢ Icc (0 : ℝ) 1) 0 := X.link.hasEulerChar_image.prod_Icc
  exact h.eulerCharacteristic_eq

/-- Degrees add under stacking. -/
theorem degree_stack (C : TangleCobordism X Y c r W W') (C' : TangleCobordism Y Y' c r W' W'') :
    (C.stack C').degree = C.degree + C'.degree := by
  obtain ⟨T, hTc, hT, ⟨J⟩⟩ := LinkCobordism.exists_isotopic_collared_movie C'.isCollared
    Y.drawing Y'.drawing
  have h := hT.symm
  have h' := h.hasEulerChar (T.below_one ▸
    (J.hasEulerChar_below le_rfl T.hasEulerChar_below_zero).2 le_rfl)
  have hsum := (LinkCobordism.IsIsotopicRelCollars.stack_right h C.isCollared hTc
    C'.isCollared).hasEulerChar
      (LinkCobordism.hasEulerChar_stack_of_movie C.isCollared hTc J C.hasEulerChar)
  rw [C'.hasEulerChar.unique h', zero_add]
  exact hsum.eulerCharacteristic_eq

end Canon.TangleCobordism

end
