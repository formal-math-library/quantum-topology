import Canon.Lemmas.Supergeometry.Line.SpinorChains
import Canon.Lemmas.Supergeometry.PointSystem

/-!
# Spinors in the twist of Fock spaces

## Main definitions

* `Supermanifold.LineObject.fockSpinor`: the spinors on an object over a point as elements of its
  algebra in the twist of Fock spaces of degree `-1`.
-/

open TopologicalSpace Set Module
open scoped Manifold

noncomputable section

namespace Fock.Iso

open Pieces

attribute [local instance] sumNeg

variable {A B C : Pieces} (U : Iso (A.sum B) C)

theorem union_ι_one (v : Chain A.Piece) :
    U.union (A.toSpace (ExteriorAlgebra.ι ℝ v)) (B.toSpace 1) =
      C.toSpace (ExteriorAlgebra.ι ℝ (Chain.map U.left U.left_neg v)) := by
  rw [union_toSpace, _root_.map_one, mul_one, ExteriorAlgebra.map_apply_ι]

theorem union_one_ι (v : Chain B.Piece) :
    U.union (A.toSpace 1) (B.toSpace (ExteriorAlgebra.ι ℝ v)) =
      C.toSpace (ExteriorAlgebra.ι ℝ (Chain.map U.right U.right_neg v)) := by
  rw [union_toSpace, _root_.map_one, one_mul, ExteriorAlgebra.map_apply_ι]

end Fock.Iso

namespace Supermanifold

open LineFamily LineBordism

variable {S S' : Supermanifold.{0}} {f : Hom S' S}

variable (n : ℤ) in
/-- The unit of an object in the twist of Fock spaces. -/
theorem flatCliffordTwist_one (hS : S.IsPoint) (s : S.space) (A : LineObject.ToPoint S) :
    ((flatCliffordTwist n).toLineTwist 𝓘(ℝ, PUnit.{1}) PUnit).one A =
      (A.1.refl.fockSystem n).global hS s (fockOne n A.1 s) :=
  LocalSystem.toSection_eq_global hS ((flatCliffordTwist n).isFlat_one_on A.1 ⊤)

namespace LineObject

variable {Y Y'' Z : LineObject S} {Y' : LineObject S'}

variable (Y) in
/-- The spinors on an object over a point as elements of its algebra. -/
def fockSpinor (hS : S.IsPoint) (s : S.space) :
    Y.Spinor →ₗ[ℝ] (Y.refl.fockSystem (-1)).sheaf.sections ⊤ :=
  ((Y.refl.fockSystem (-1)).global hS s).toLinearMap ∘ₗ Fock.Pieces.toSpace _ ∘ₗ
    ExteriorAlgebra.ι ℝ ∘ₗ Y.spinorChain hS s

theorem parity_fockSpinor (hS : S.IsPoint) (s : S.space) (a : Y.Spinor) :
    (Y.refl.fockSystem (-1)).sheaf.parity ⊤ (Y.fockSpinor hS s a) = -Y.fockSpinor hS s a := by
  refine (LocalSystem.parity_global hS _).trans ?_
  refine (congrArg (LocalSystem.global _ hS s) ?_).trans (map_neg _ _)
  exact (congrArg (Fock.Pieces.toSpace _) (CliffordAlgebra.involute_ι _)).trans (map_neg _ _)

theorem map_fockSpinor (hS' : S'.IsPoint) (hS : S.IsPoint) {φ : LineBordism.Map f Y'.refl Y.refl}
    (h : φ.IsFibrewise) (t : S'.space) {U : Opens Y.total.space} {b : Y.total.functions U}
    {a : Y.Spinor} {a' : Y'.Spinor} (ha : Y.inclGerm.IsPullback b a.1)
    (ha' : (φ.onSource.germ.comp Y'.inclGerm).IsPullback b a'.1) :
    ((flatCliffordTwist (-1)).map φ h).onSections.app ⊤ (Y.fockSpinor hS (f t) a) =
      Y'.fockSpinor hS' t a' := by
  refine (LocalSystem.Map.pullback_global hS _ hS' t _).trans (congrArg _ ?_)
  have := Fintype.ofFinite (Y.refl.Pieces (-1) (f t))
  refine Fock.Iso.symm_map_eq ((Fock.Iso.map_mk _ _).trans (congrArg _
    ((ExteriorAlgebra.map_apply_ι _ _).trans (congrArg _ (Fock.Chain.ext_coeff fun x => ?_)))))
  obtain ⟨x, rfl⟩ := ((h.pieces t).copies (-1)).piece.2 x
  exact (Fock.Chain.coeff_map _ ((h.pieces t).copies (-1)).piece.1 x _).trans
    (coeff_spinorChain_map hS' hS φ t ha ha' x).symm

/-- The chain of a spinor on a disjoint union. -/
theorem spinorChain_union (hS : S.IsPoint) (s : S.space) {φ : LineBordism.Map (.id S) Y.refl Z.refl}
    {ψ : LineBordism.Map (.id S) Y''.refl Z.refl} (w : φ.IsUnion ψ) {U : Opens Z.total.space}
    {b : Z.total.functions U} {a : Y.Spinor} {a' : Y''.Spinor} {c : Z.Spinor}
    (hc : Z.inclGerm.IsPullback b c.1) (ha : (φ.onSource.germ.comp Y.inclGerm).IsPullback b a.1)
    (ha' : (ψ.onSource.germ.comp Y''.inclGerm).IsPullback b a'.1) : Z.spinorChain hS s c =
      .map ((w.pieces s).copies (-1)).iso.left (Fock.Iso.left_neg _) (Y.spinorChain hS s a) +
      .map ((w.pieces s).copies (-1)).iso.right (Fock.Iso.right_neg _) (Y''.spinorChain hS s a') := by
  have := Fintype.ofFinite (Z.refl.Pieces (-1) s)
  have hu := ((w.pieces s).copies (-1)).piece
  have hl : Function.Injective ((φ.pieces s).copies (-1)).onPiece := fun x y e =>
    Sum.inl_injective (hu.1 (a₁ := .inl x) (a₂ := .inl y) e)
  have hr : Function.Injective ((ψ.pieces s).copies (-1)).onPiece := fun x y e =>
    Sum.inr_injective (hu.1 (a₁ := .inr x) (a₂ := .inr y) e)
  refine Fock.Chain.ext_coeff fun x => ?_
  obtain ⟨x | x, rfl⟩ := hu.2 x
  · refine (coeff_spinorChain_map hS hS φ s hc ha x).trans (Eq.trans ?_ (map_add _ _ _).symm)
    exact (add_zero _).symm.trans (congrArg₂ (· + ·) (Fock.Chain.coeff_map _ hl x _).symm
      (Fock.Chain.coeff_map_of_notMem _ (fun y e =>
        Sum.inr_ne_inl (hu.1 (a₁ := .inr y) (a₂ := .inl x) e)) _).symm)
  · refine (coeff_spinorChain_map hS hS ψ s hc ha' x).trans (Eq.trans ?_ (map_add _ _ _).symm)
    exact (zero_add _).symm.trans (congrArg₂ (· + ·) (Fock.Chain.coeff_map_of_notMem _ (fun y e =>
      Sum.inl_ne_inr (hu.1 (a₁ := .inl y) (a₂ := .inr x) e)) _).symm
        (Fock.Chain.coeff_map _ hr x _).symm)

theorem union_fockSpinor (hS : S.IsPoint) (s : S.space) {φ : LineBordism.Map (.id S) Y.refl Z.refl}
    {ψ : LineBordism.Map (.id S) Y''.refl Z.refl} (w : φ.IsUnion ψ) {U : Opens Z.total.space}
    {b : Z.total.functions U} {a : Y.Spinor} {a' : Y''.Spinor} {c : Z.Spinor}
    (hc : Z.inclGerm.IsPullback b c.1) (ha : (φ.onSource.germ.comp Y.inclGerm).IsPullback b a.1)
    (ha' : (ψ.onSource.germ.comp Y''.inclGerm).IsPullback b a'.1) :
    Z.fockSpinor hS s c =
      ((flatCliffordTwist (-1)).union w).onSections.app ⊤ (Y.fockSpinor hS s a)
        ((Y''.refl.fockSystem (-1)).global hS s (fockOne (-1) Y'' s)) +
      ((flatCliffordTwist (-1)).union w).onSections.app ⊤
        ((Y.refl.fockSystem (-1)).global hS s (fockOne (-1) Y s)) (Y''.fockSpinor hS s a') := by
  let u := ((w.pieces s).copies (-1)).iso
  have e := (LocalSystem.Product.mul_global hS ((flatCliffordTwist (-1)).union w)
    (Fock.Pieces.toSpace _ (ExteriorAlgebra.ι ℝ (Y.spinorChain hS s a))) (fockOne (-1) Y'' s)).trans
      (congrArg _ (u.union_ι_one _))
  have e' := (LocalSystem.Product.mul_global hS ((flatCliffordTwist (-1)).union w)
    (fockOne (-1) Y s) (Fock.Pieces.toSpace _ (ExteriorAlgebra.ι ℝ (Y''.spinorChain hS s a')))).trans
      (congrArg _ (u.union_one_ι _))
  refine Eq.trans ?_ (congrArg₂ (· + ·) e e').symm
  refine (LinearMap.congr_arg (f := ((Z.refl.fockSystem (-1)).global hS s).toLinearMap ∘ₗ
    Fock.Pieces.toSpace _ ∘ₗ ExteriorAlgebra.ι ℝ) (spinorChain_union hS s w hc ha ha')).trans
      (map_add _ _ _)

end LineObject

end Supermanifold

end
