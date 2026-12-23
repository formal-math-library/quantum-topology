/-
The abelianisation of a group over a free abelian quotient with kernel of exponent two there.
-/
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# The abelianisation over a free quotient

If a homomorphism of a group onto a free abelian group has a kernel whose classes in the
abelianisation have order at most two, then the kernel of the induced map of the abelianisation
is its torsion subgroup, of exponent two, and a direct factor.

## Main results

* `StableMappingClass.TorelliAbelianisation.abelianization_over_free`
-/

noncomputable section

namespace StableMappingClass.TorelliAbelianisation

/-- A surjection onto a free abelian group whose kernel has exponent two in the abelianisation
splits off the torsion subgroup of the abelianisation. -/
theorem abelianization_over_free {G L : Type*} [Group G] [AddCommGroup L] [Module ℤ L]
    [Module.Free ℤ L] (τ : G →* Multiplicative L) (hτ : Function.Surjective τ)
    (hsq : ∀ x, τ x = 1 → Abelianization.of x ^ 2 = 1) :
    Function.Surjective (Abelianization.lift τ) ∧
      (Abelianization.lift τ).ker = CommGroup.torsion (Abelianization G) ∧
      (∀ t ∈ CommGroup.torsion (Abelianization G), t ^ 2 = 1) ∧
      Nonempty (Abelianization G ≃* Multiplicative L × CommGroup.torsion (Abelianization G)) := by
  have hsurj : Function.Surjective (Abelianization.lift τ) := fun y => by
    obtain ⟨x, hx⟩ := hτ y
    exact ⟨Abelianization.of x, by rwa [Abelianization.lift_apply_of]⟩
  have hsq' : ∀ t, Abelianization.lift τ t = 1 → t ^ 2 = 1 := fun t => by
    induction t using QuotientGroup.induction_on with
    | H x => exact hsq x
  have hker : (Abelianization.lift τ).ker = CommGroup.torsion (Abelianization G) := by
    refine le_antisymm (fun t ht => ?_) fun t ht => ?_
    · exact isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, hsq' t (MonoidHom.mem_ker.1 ht)⟩
    · obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 ht
      rw [MonoidHom.mem_ker, ← toAdd_eq_zero]
      have h : (n : ℤ) • (Abelianization.lift τ t).toAdd = 0 := by
        rw [natCast_zsmul, ← toAdd_pow, ← map_pow, hpow, map_one, toAdd_one]
      have b := Module.Free.chooseBasis ℤ L
      refine b.repr.injective (Finsupp.ext fun i => ?_)
      have hi := congrArg (fun v => b.repr v i) h
      simp only [map_zsmul, Finsupp.smul_apply, map_zero, Finsupp.zero_apply, smul_eq_mul,
        mul_eq_zero, Int.natCast_eq_zero] at hi ⊢
      exact hi.resolve_left hn.ne'
  refine ⟨hsurj, hker, fun t ht => hsq' t (by rwa [← MonoidHom.mem_ker, hker]), ?_⟩
  let b := Module.Free.chooseBasis ℤ L
  choose v hv using fun i => hsurj (Multiplicative.ofAdd (b i))
  let s₀ : L →+ Additive (Abelianization G) :=
    (Finsupp.liftAddHom fun i => zmultiplesHom _ (Additive.ofMul (v i))).comp
      b.repr.toLinearMap.toAddMonoidHom
  let s : Multiplicative L →* Abelianization G := AddMonoidHom.toMultiplicativeLeft s₀
  have hs : ∀ y, Abelianization.lift τ (s y) = y := by
    suffices h : ∀ l, (Abelianization.lift τ (s₀ (b.repr.symm l)).toMul).toAdd = b.repr.symm l by
      intro y
      have h' := h (b.repr y.toAdd)
      rw [LinearEquiv.symm_apply_apply] at h'
      exact congrArg Multiplicative.ofAdd h'
    intro l
    induction l using Finsupp.induction_linear with
    | zero => simp
    | add l l' hl hl' => rw [map_add, map_add, toMul_add, map_mul, toAdd_mul, hl, hl']
    | single i n =>
      rw [Module.Basis.repr_symm_single]
      simp [s₀, hv]
      exact (int_smul_eq_zsmul ‹Module ℤ L› n (b i)).symm
  have hmem : ∀ a, a * (s (Abelianization.lift τ a))⁻¹ ∈ CommGroup.torsion (Abelianization G) :=
    fun a => by rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, hs, mul_inv_cancel]
  have hz : ∀ t : CommGroup.torsion (Abelianization G), Abelianization.lift τ t = 1 := fun t => by
    rw [← MonoidHom.mem_ker, hker]
    exact t.2
  exact ⟨{
    toFun := fun a => (Abelianization.lift τ a, ⟨_, hmem a⟩)
    invFun := fun p => s p.1 * p.2
    left_inv := fun a => mul_mul_inv_cancel'_right _ _
    right_inv := fun p => by
      refine Prod.ext (by simp [hs, hz]) (Subtype.ext ?_)
      simp [hs, hz]
    map_mul' := fun a a' => by
      refine Prod.ext (map_mul _ _ _) (Subtype.ext ?_)
      simp only [map_mul, mul_inv_rev, Prod.mk_mul_mk, Subgroup.coe_mul]
      ac_rfl }⟩

end StableMappingClass.TorelliAbelianisation
