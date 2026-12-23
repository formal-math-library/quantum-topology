import Canon.Lemmas.TensorCat.SimpleClassDual
import Canon.Lemmas.ZPlusRing.Basic
import Canon.RingTheory.ZPlusRing.Basic
import Canon.TensorCat.GrothendieckBasis

/-!
# The based Grothendieck ring with the duality of simple objects

* `TensorCat.GrothendieckRing.toBasedRing k C`: the Grothendieck ring of a fusion category over an
  algebraically closed field as a based ring, with the duality of the classes of simple objects as
  its involution.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace TensorCat.GrothendieckRing

variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C]

theorem tau_dual_mul (a : SimpleClass C) :
    ZPlusRingB.tau (basedRing k C).1
      ((basedRing k C).1 (SimpleClass.dual k a) * (basedRing k C).1 a) = 1 := by
  let := IsLocallyFinite.toAbelian k C
  have : ∀ X Y : C, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom
  obtain ⟨p⟩ := SimpleClass.nonempty_exactPairing_out_dual k (SimpleClass.dual k a)
  rw [SimpleClass.dual_dual] at p
  rw [tau_basis_mul_basis_eq_finrank k (basedRing k C).1 (X := fun i => i.out)
    (fun i => inferInstance) (basedRing k C).2.2.1 _ _ a.out,
    finrank_endomorphism_simple_eq_one k a.out, Nat.cast_one]

/-- The Grothendieck ring of a fusion category over an algebraically closed field as a based ring:
the basis consists of the classes of the simple objects, and the involution is the duality. -/
noncomputable def toBasedRing : BasedRing (SimpleClass C) (GrothendieckRing C) :=
  have h := (basedRing k C).2.1
  have hs : SimpleClass.dual k = h.2.choose :=
    ZPlusRingB.star_unique (tau_dual_mul k C) h.2.choose_spec.2.2.2
  { basis := (basedRing k C).1
    isZPlusBasis := h.1.1
    repr_one_nonneg := h.1.2
    dual := SimpleClass.dual k
    dual_involutive := SimpleClass.dual_involutive k
    dualMap_mul := by rw [hs]; exact h.2.choose_spec.2.1
    tau_mul_dual := fun a => by
      have h := tau_dual_mul k C (SimpleClass.dual k a)
      rwa [SimpleClass.dual_dual] at h
    tau_mul_of_ne := by rw [hs]; exact h.2.choose_spec.2.2.2 }

theorem toBasedRing_basis (a : SimpleClass C) : (toBasedRing k C).basis a = mk a.out :=
  (basedRing k C).2.2.1 a

end TensorCat.GrothendieckRing
