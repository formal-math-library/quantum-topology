import Canon.Other.Proofs.Lemmas.CharacterVariety.GroupSkein.Isomorphism
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.RingTheory.Nilpotent.Defs

/-!
# The character ring of an abelian group

The skein algebra of an abelian group `A` embeds in the group algebra by `[a] ↦ a + a⁻¹`: the
linear map `a ↦ [a] / 2` is a left inverse. So it is reduced when the group algebra is, for
example for a finitely generated free abelian group.
-/

noncomputable section

namespace Canon.CharacterVariety.GroupSkein

open GroupSkeinAlgebra MvPolynomial

variable {A : Type*} [CommGroup A]

/-- The multiplicative map `[a] ↦ a + a⁻¹` from the skein algebra to the group algebra. -/
def toGroupAlgebra : GroupSkeinAlgebra ℂ A →ₐ[ℂ] MonoidAlgebra ℂ A :=
  Ideal.Quotient.liftₐ _
    (aeval fun a => MonoidAlgebra.of ℂ A a + MonoidAlgebra.of ℂ A a⁻¹) fun p hp => by
      refine (Ideal.span_le (I := RingHom.ker (aeval fun a =>
        MonoidAlgebra.of ℂ A a + MonoidAlgebra.of ℂ A a⁻¹ :
          MvPolynomial A ℂ →ₐ[ℂ] MonoidAlgebra ℂ A))).2 ?_ hp
      rintro _ (rfl | ⟨⟨g, h⟩, rfl⟩)
      · change aeval _ (X 1 - 2 : MvPolynomial A ℂ) = 0
        rw [map_sub, aeval_X, inv_one, map_one, map_ofNat, one_add_one_eq_two, sub_self]
      · change aeval _ (X g * X h - X (g * h) - X (g * h⁻¹) : MvPolynomial A ℂ) = 0
        simp only [map_sub, map_mul, aeval_X, mul_inv_rev, inv_inv]
        ring

theorem toGroupAlgebra_gen (a : A) :
    toGroupAlgebra (gen ℂ a) = MonoidAlgebra.of ℂ A a + MonoidAlgebra.of ℂ A a⁻¹ :=
  (Ideal.Quotient.lift_mk ..).trans (aeval_X _ a)

/-- The skein algebra of a group is spanned by the classes of the group elements. -/
theorem span_gen_eq_top (G : Type*) [Group G] :
    Submodule.span ℂ (Set.range (gen ℂ : G → GroupSkeinAlgebra ℂ G)) = ⊤ := by
  set S := Submodule.span ℂ (Set.range (gen ℂ : G → GroupSkeinAlgebra ℂ G))
  have hmul : ∀ h, ∀ x ∈ S, x * gen ℂ h ∈ S := fun h x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, rfl⟩ := hx
      rw [gen_mul_gen]
      exact add_mem (Submodule.subset_span ⟨_, rfl⟩) (Submodule.subset_span ⟨_, rfl⟩)
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
    | smul c x _ hx => rw [smul_mul_assoc]; exact S.smul_mem c hx
  refine Submodule.eq_top_iff'.2 fun x => ?_
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span (groupSkeinRelations ℂ G)) x
  induction p using MvPolynomial.induction_on with
  | C c =>
    change algebraMap ℂ (GroupSkeinAlgebra ℂ G) c ∈ S
    have h : algebraMap ℂ (GroupSkeinAlgebra ℂ G) c = (c / 2) • gen ℂ (1 : G) := by
      rw [gen_one, Algebra.smul_def, ← map_ofNat (algebraMap ℂ (GroupSkeinAlgebra ℂ G)) 2,
        ← map_mul, div_mul_cancel₀ c two_ne_zero]
    exact h ▸ S.smul_mem _ (Submodule.subset_span ⟨1, rfl⟩)
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p g hp => rw [map_mul]; exact hmul g _ hp

/-- `[a] ↦ a + a⁻¹` embeds the skein algebra of an abelian group in the group algebra. -/
theorem toGroupAlgebra_injective :
    Function.Injective (toGroupAlgebra : GroupSkeinAlgebra ℂ A → MonoidAlgebra ℂ A) := by
  let back : MonoidAlgebra ℂ A →ₗ[ℂ] GroupSkeinAlgebra ℂ A :=
    (MonoidAlgebra.basis A ℂ).constr ℂ fun a => (2⁻¹ : ℂ) • gen ℂ a
  have key : back.comp toGroupAlgebra.toLinearMap = LinearMap.id := by
    refine LinearMap.ext_on (span_gen_eq_top A) ?_
    rintro _ ⟨a, rfl⟩
    change back (toGroupAlgebra (gen ℂ a)) = gen ℂ a
    rw [toGroupAlgebra_gen, map_add]
    simp only [back, MonoidAlgebra.of_apply, ← MonoidAlgebra.basis_apply, Module.Basis.constr_basis,
      gen_inv]
    module
  exact Function.LeftInverse.injective (g := back) fun x => LinearMap.congr_fun key x

/-- The skein algebra of an abelian group with reduced group algebra is reduced. -/
theorem isReduced_groupSkeinAlgebra [IsReduced (MonoidAlgebra ℂ A)] :
    IsReduced (GroupSkeinAlgebra ℂ A) :=
  isReduced_of_injective toGroupAlgebra toGroupAlgebra_injective

end Canon.CharacterVariety.GroupSkein

namespace Canon.CharacterVariety

open GroupSkein in
/-- The character ring of an abelian group with reduced group algebra, such as `ℤ × ℤ`, is
reduced. -/
theorem isReduced_characterRing_of_comm {A : Type*} [CommGroup A]
    [IsReduced (MonoidAlgebra ℂ A)] : IsReduced (characterRing A) :=
  have := isReduced_groupSkeinAlgebra (A := A)
  isReduced_of_injective (equivCharacterRing A).symm (equivCharacterRing A).symm.injective

end Canon.CharacterVariety

end
