import Canon.Lemmas.Dichromatic.ColourDecomposition
import Canon.Lemmas.Dichromatic.Flip
import Canon.Published3.Braid.GarsideFlip
import Canon.Published3.ReshetikhinTuraev.CouponTrace
import Canon.Published3.TensorCat.KirbyColour

/-!
# Colours of closed braids in the dichromatic invariant

The dichromatic invariant of the double of a finite group `G` is calculated from closed braids that
are coloured by one object of the centre of `Vec_G`, the regular object, and cut down by a
projection on each component.

## Main results

* `Published3.Links.DichromaticColours.kirbyColour_center`: the regular object is the Kirby colour.
* `Published3.Links.DichromaticColours.cutTrace_eq_couponTrace`: the trace of a closed braid with
  projections is that of a closed braid with coupons.
* `Published3.Links.DichromaticColours.mk_flipWord`: the reflected word is a word for the reflected
  braid.
-/

universe v u

open CategoryTheory MonoidalCategory ReshetikhinTuraev TensorCat TensorCat.VecG groupCohomology

namespace Published3.Links.DichromaticColours

variable (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (G : Type) [Group G] [Fintype G]
  [DecidableEq G]

omit [DecidableEq G] in
/-- The centre of graded vector spaces is a spherical fusion category. -/
theorem isSphericalFusion_center :
    IsSphericalFusion k (DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ))) :=
  have hG : (Nat.card G : k) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  { (isModular_pivotalTwist_drinfeldCenter k (1 : mulCocycles₃ G kˣ) hG).1.1,
    (inferInstance : IsSpherical (DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ)))) with }

/-- **The regular object is the Kirby colour** of the centre of graded vector spaces: each simple
object occurs in it as often as the coefficient of the Kirby colour says. -/
theorem kirbyColour_center (a : SimpleClass (DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ)))) :
    haveI := isSphericalFusion_center k G
    kirbyColour k (DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ))) a =
      (Module.finrank k (Dichromatic.kirbyObj k G ⟶ a.out) : k) := by
  classical
  simp only [kirbyColour, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  rw [DrinfeldCenter.scalarDim_eq_forget, VecG.scalarDim_eq, Dichromatic.finrank_hom_kirbyObj]

/-- **Projections are coupons**: the trace of a closed braid cut down by an endomorphism for each
component is that of the closed braid with these endomorphisms as coupons. -/
theorem cutTrace_eq_couponTrace {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) {X : C} {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) (p : Component w → (X ⟶ X)) :
    cutTrace θ w p = Published3.ReshetikhinTuraev.couponTrace θ w fun a => p (Component.mk w a) :=
  rfl

/-- **The reflected word** is a word for the braid that the symmetry of the braid group gives. -/
theorem mk_flipWord {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    Braid.BraidGroup.mk n (FreeGroup.mk (flipWord w)) =
      garsideFlip n (Braid.BraidGroup.mk n (FreeGroup.mk w)) := by
  rw [_root_.ReshetikhinTuraev.mk_flipWord, garsideFlip, MulAut.conj_apply, inv_inv]

end Published3.Links.DichromaticColours
