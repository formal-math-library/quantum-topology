/-
The local ring of a torus at its unit, with the action of the automorphisms of the characters.
-/
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Ring.Action.Basic
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# The germs of functions at the unit of a torus

For a lattice `Λ` the ring `StatementNotions.GenusOne.torusGerm k Λ` is the local ring of the torus
with characters `Λ` at its unit.  The automorphisms of `Λ` act on it.

## Main definitions

* `StatementNotions.GenusOne.torusGerm`: the local ring.
* `StatementNotions.GenusOne.torusGerm.char`: the characters as germs.

## Main results

* `StatementNotions.GenusOne.torusGerm.exists_smul_sub_eq`: a reflection changes every germ by a
  multiple of `u ^ α - 1`.
-/

noncomputable section

open AddMonoidAlgebra Multiplicative

namespace StatementNotions.GenusOne

variable (k Λ : Type*) [Field k] [AddCommGroup Λ]

/-- The ideal of the functions on the torus that vanish at the unit. -/
abbrev unitIdeal : Ideal (AddMonoidAlgebra k Λ) :=
  RingHom.ker (Bialgebra.counitAlgHom k (AddMonoidAlgebra k Λ))

instance : (unitIdeal k Λ).IsPrime := RingHom.ker_isPrime _

/-- **The germs of functions at the unit** of the torus with characters `Λ`. -/
def torusGerm : Type _ := Localization.AtPrime (unitIdeal k Λ)

namespace torusGerm

instance : CommRing (torusGerm k Λ) :=
  inferInstanceAs (CommRing (Localization.AtPrime (unitIdeal k Λ)))

instance : Algebra (AddMonoidAlgebra k Λ) (torusGerm k Λ) :=
  inferInstanceAs (Algebra _ (Localization.AtPrime (unitIdeal k Λ)))

instance : Algebra k (torusGerm k Λ) :=
  inferInstanceAs (Algebra k (Localization.AtPrime (unitIdeal k Λ)))

instance : IsScalarTower k (AddMonoidAlgebra k Λ) (torusGerm k Λ) :=
  inferInstanceAs (IsScalarTower k _ (Localization.AtPrime (unitIdeal k Λ)))

instance : IsLocalization.AtPrime (torusGerm k Λ) (unitIdeal k Λ) :=
  inferInstanceAs (IsLocalization.AtPrime (Localization.AtPrime _) (unitIdeal k Λ))

instance : IsLocalRing (torusGerm k Λ) :=
  inferInstanceAs (IsLocalRing (Localization.AtPrime (unitIdeal k Λ)))

/-- The characters of the torus as germs. -/
def char : Multiplicative Λ →* torusGerm k Λ :=
  (algebraMap (AddMonoidAlgebra k Λ) (torusGerm k Λ) : _ →* _).comp (AddMonoidAlgebra.of k Λ)

variable {k Λ}

/-- An automorphism of the characters fixes the unit. -/
theorem counit_domCongr (e : Λ ≃+ Λ) (f : AddMonoidAlgebra k Λ) :
    Bialgebra.counitAlgHom k _ (AddMonoidAlgebra.domCongr k k e f) =
      Bialgebra.counitAlgHom k _ f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | single x r => simp

/-- The action of an automorphism of the characters on germs. -/
def map (e : Λ ≃+ Λ) : torusGerm k Λ →+* torusGerm k Λ :=
  Localization.localRingHom (unitIdeal k Λ) (unitIdeal k Λ)
    (AddMonoidAlgebra.domCongr k k e : AddMonoidAlgebra k Λ →+* AddMonoidAlgebra k Λ)
    (Ideal.ext fun f => by
      rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.mem_ker]
      exact (counit_domCongr e f).symm ▸ Iff.rfl)

theorem map_algebraMap (e : Λ ≃+ Λ) (f : AddMonoidAlgebra k Λ) :
    map e (algebraMap _ (torusGerm k Λ) f) =
      algebraMap _ (torusGerm k Λ) (AddMonoidAlgebra.domCongr k k e f) :=
  Localization.localRingHom_to_map _ _ _ _ f

/-- Maps of germs that agree on functions are equal. -/
theorem hom_ext {R : Type*} [CommSemiring R] {f g : torusGerm k Λ →+* R}
    (h : ∀ a : AddMonoidAlgebra k Λ, f (algebraMap _ _ a) = g (algebraMap _ _ a)) : f = g :=
  IsLocalization.ringHom_ext (unitIdeal k Λ).primeCompl (RingHom.ext h)

theorem map_refl : map (k := k) (AddEquiv.refl Λ) = RingHom.id _ := by
  refine hom_ext fun a => ?_
  rw [map_algebraMap, RingHom.id_apply]
  congr 1
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, hf, hg]
  | single x r => simp

theorem map_trans (e d : Λ ≃+ Λ) : map (k := k) (e.trans d) = (map d).comp (map e) := by
  refine hom_ext fun a => ?_
  rw [RingHom.comp_apply, map_algebraMap, map_algebraMap, map_algebraMap]
  congr 1
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | single x r => simp

/-- The automorphisms of the characters act on germs. -/
instance : MulSemiringAction (Λ ≃ₗ[ℤ] Λ) (torusGerm k Λ) where
  smul e g := map e.toAddEquiv g
  one_smul g := RingHom.congr_fun map_refl g
  mul_smul d e g := RingHom.congr_fun (map_trans e.toAddEquiv d.toAddEquiv) g
  smul_zero e := map_zero (map e.toAddEquiv)
  smul_add e := map_add (map e.toAddEquiv)
  smul_one e := map_one (map e.toAddEquiv)
  smul_mul e := map_mul (map e.toAddEquiv)

theorem smul_algebraMap (e : Λ ≃ₗ[ℤ] Λ) (f : AddMonoidAlgebra k Λ) :
    e • algebraMap _ (torusGerm k Λ) f =
      algebraMap _ (torusGerm k Λ) (AddMonoidAlgebra.domCongr k k e.toAddEquiv f) :=
  map_algebraMap _ f

theorem char_apply (x : Λ) : char k Λ (ofAdd x) =
    algebraMap (AddMonoidAlgebra k Λ) (torusGerm k Λ) (AddMonoidAlgebra.single x 1) := rfl

theorem smul_char (e : Λ ≃ₗ[ℤ] Λ) (x : Λ) : e • char k Λ (ofAdd x) = char k Λ (ofAdd (e x)) := by
  rw [char_apply, char_apply, smul_algebraMap, AddMonoidAlgebra.domCongr_single]
  rfl

theorem smul_algebraMap_self (e : Λ ≃ₗ[ℤ] Λ) (r : k) :
    e • algebraMap k (torusGerm k Λ) r = algebraMap k (torusGerm k Λ) r := by
  rw [IsScalarTower.algebraMap_apply k (AddMonoidAlgebra k Λ) (torusGerm k Λ), smul_algebraMap,
    AlgEquiv.commutes]

instance : SMulCommClass (Λ ≃ₗ[ℤ] Λ) k (torusGerm k Λ) where
  smul_comm e r g := by
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul', smul_algebraMap_self]

/-- **A reflection in the root `α` changes every germ by a multiple of `u ^ α - 1`.** -/
theorem exists_smul_sub_eq {e : Λ ≃ₗ[ℤ] Λ} {α : Λ} {f : Λ → ℤ} (he : ∀ x, e x = x - f x • α)
    (g : torusGerm k Λ) : ∃ h, e • g - g = (char k Λ (ofAdd α) - 1) * h := by
  let I := Ideal.span {char k Λ (ofAdd α) - 1}
  suffices h : (Ideal.Quotient.mk I).comp (MulSemiringAction.toRingHom _ _ e) =
      Ideal.Quotient.mk I from
    Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 (RingHom.congr_fun h g)) |>.imp
      fun _ h => h.symm.trans (mul_comm _ _)
  have hα : Ideal.Quotient.mk I (char k Λ (ofAdd α)) = 1 := by
    rw [← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq]
    exact Ideal.mem_span_singleton_self _
  have hn (n : ℤ) : Ideal.Quotient.mk I (char k Λ (ofAdd (n • α))) = 1 := by
    let φ : Multiplicative Λ →* torusGerm k Λ ⧸ I :=
      (Ideal.Quotient.mk I : _ →* _).comp (char k Λ)
    have h : φ.toHomUnits (ofAdd α) = 1 := Units.ext hα
    have h2 := congrArg Units.val ((map_zpow φ.toHomUnits (ofAdd α) n).trans (by rw [h, one_zpow]))
    rwa [← ofAdd_zsmul] at h2
  refine hom_ext fun a => ?_
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | single x r =>
    have hx : algebraMap (AddMonoidAlgebra k Λ) (torusGerm k Λ) (AddMonoidAlgebra.single x r) =
        algebraMap k _ r * char k Λ (ofAdd x) := by
      rw [IsScalarTower.algebraMap_apply k (AddMonoidAlgebra k Λ) (torusGerm k Λ), char_apply,
        ← map_mul]
      congr 1
      simp
    rw [hx, RingHom.comp_apply, MulSemiringAction.toRingHom_apply, smul_mul', smul_algebraMap_self,
      smul_char, map_mul, map_mul, he, sub_eq_add_neg, ofAdd_add, map_mul, map_mul, ← neg_smul, hn,
      mul_one]

end torusGerm

end StatementNotions.GenusOne
