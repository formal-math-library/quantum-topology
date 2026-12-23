/-
First homology modulo torsion and its group ring.
-/
import Canon.AlgebraicTopology.BettiNumber
import Canon.Lemmas.Alexander.LinkAbelianization
import Canon.Lemmas.Alexander.Multivariable
import Canon.Lemmas.SingularHomology.Betti
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Manifold3.AlexanderNorm
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# First homology modulo torsion and its group ring

For a space with finitely generated fundamental group the group `H` of first homology modulo
torsion is free of rank the first Betti number, its group ring has unique factorisation and its
units are the monomials `± h`, so associated elements give one Alexander norm.  Integral and real
classes factor through the homomorphism `Manifold3.deckClass`.

* `Manifold3.free_finite_freeFirstHomology`
* `Manifold3.bettiNumber_one_eq_finrank`
* `AddMonoidAlgebra.uniqueFactorizationMonoid_int_of_free`
* `Manifold3.supportWidth_congr`
* `Manifold3.exists_deckClass_lift`, `Manifold3.neg_freeEval_deckClass`
-/

universe u

open AddMonoidAlgebra

namespace AddMonoidAlgebra

/-- The integral group ring of a free abelian group of finite rank has unique factorisation. -/
theorem uniqueFactorizationMonoid_int_of_free (H : Type*) [AddCommGroup H] [Module.Free ℤ H]
    [Module.Finite ℤ H] : UniqueFactorizationMonoid (AddMonoidAlgebra ℤ H) :=
  (mapDomainRingEquiv ℤ
    (Module.finBasis ℤ H).equivFun.toAddEquiv).symm.toMulEquiv.uniqueFactorizationMonoid
    (uniqueFactorizationMonoid_int_pi _)

end AddMonoidAlgebra

namespace Manifold3

variable {X : Type u} [TopologicalSpace X] {x₀ : X}

/-- The class of a loop under `deckClass` is minus its class modulo torsion. -/
theorem deckClass_apply (g : FundamentalGroup X x₀) :
    (deckClass X x₀ g).toAdd = -freeClass (Additive.ofMul (Abelianization.of g)) := by
  simp [deckClass]

/-- First homology modulo torsion has no torsion. -/
theorem isAddTorsionFree_freeFirstHomology : IsAddTorsionFree (FreeFirstHomology X x₀) := by
  refine ⟨fun n hn a b hab => ?_⟩
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective _ a
  obtain ⟨d, rfl⟩ := QuotientAddGroup.mk'_surjective _ b
  rw [← sub_eq_zero, ← map_sub, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  simp only [← map_nsmul] at hab
  rw [← sub_eq_zero, ← map_sub, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
    ← smul_sub] at hab
  obtain ⟨m, hm, hmc⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hab
  exact isOfFinAddOrder_iff_nsmul_eq_zero.2
    ⟨m * n, Nat.mul_pos hm (Nat.pos_of_ne_zero hn), by rw [mul_nsmul', hmc]⟩

/-- For a finitely generated fundamental group, first homology modulo torsion is free of finite
rank. -/
theorem free_finite_freeFirstHomology [Group.FG (FundamentalGroup X x₀)] :
    Module.Free ℤ (FreeFirstHomology X x₀) ∧ Module.Finite ℤ (FreeFirstHomology X x₀) := by
  have := isAddTorsionFree_freeFirstHomology (X := X) (x₀ := x₀)
  have hsurj : Function.Surjective (freeClass.comp
      (MonoidHom.toAdditive (Abelianization.of (G := FundamentalGroup X x₀)))) :=
    (QuotientAddGroup.mk'_surjective _).comp fun c =>
      let ⟨g, hg⟩ := QuotientGroup.mk_surjective c.toMul
      ⟨Additive.ofMul g, congrArg Additive.ofMul hg⟩
  have : AddGroup.FG (Additive (FundamentalGroup X x₀)) := inferInstance
  have : Module.Finite ℤ (FreeFirstHomology X x₀) :=
    Module.Finite.iff_addGroup_fg.2 (AddGroup.fg_of_surjective hsurj)
  exact ⟨inferInstance, this⟩

/-- The first Betti number of a path-connected space is the rank of first homology modulo
torsion. -/
theorem bettiNumber_one_eq_rank [PathConnectedSpace X] :
    AlgebraicTopology.bettiNumber 1 X = Module.rank ℤ (FreeFirstHomology X x₀) := by
  rw [AlgebraicTopology.bettiNumber_eq_rank_of_linearEquiv
    (Hurewicz.hurewiczAddEquiv (B₀ := ModuleCat.of ℤ (ULift.{u} ℤ)) ULift.moduleEquiv
      x₀).symm.toIntLinearEquiv]
  refine (rank_quotient_eq_of_le_torsion
    (M' := AddSubgroup.toIntSubmodule (AddCommGroup.torsion _)) fun c hc => ?_).symm
  obtain ⟨n, hn, hnc⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hc
  exact ⟨⟨(n : ℤ), mem_nonZeroDivisors_of_ne_zero (Int.natCast_ne_zero.2 hn.ne')⟩,
    (natCast_zsmul c n).trans hnc⟩

/-- The first Betti number as a natural number. -/
theorem bettiNumber_one_eq_finrank [PathConnectedSpace X] [Group.FG (FundamentalGroup X x₀)] :
    AlgebraicTopology.bettiNumber 1 X = Module.finrank ℤ (FreeFirstHomology X x₀) := by
  obtain ⟨_, _⟩ := free_finite_freeFirstHomology (X := X) (x₀ := x₀)
  rw [bettiNumber_one_eq_rank (x₀ := x₀), Module.finrank_eq_rank]

/-- Multiplication by a unit does not change the width of the support, so the Alexander norm does
not depend on the chosen polynomial. -/
theorem supportWidth_congr [Group.FG (FundamentalGroup X x₀)]
    {Δ Δ' : AddMonoidAlgebra ℤ (FreeFirstHomology X x₀)} (h : Associated Δ Δ') :
    supportWidth Δ' = supportWidth Δ := by
  classical
  obtain ⟨_, _⟩ := free_finite_freeFirstHomology (X := X) (x₀ := x₀)
  have : TwoUniqueSums (FreeFirstHomology X x₀) :=
    (Module.finBasis ℤ (FreeFirstHomology X x₀)).equivFun.toAddEquiv.twoUniqueSums_iff.mpr
      inferInstance
  obtain ⟨u, rfl⟩ := h
  obtain ⟨a, ha⟩ := int_isUnit_iff.1 u.isUnit
  obtain ⟨ε, hε, hu⟩ : ∃ ε : ℤ, ε ≠ 0 ∧ (u : AddMonoidAlgebra ℤ _) = single a ε :=
    ha.elim (fun h => ⟨1, one_ne_zero, h⟩) fun h => ⟨-1, by norm_num, h⟩
  have hc : ∀ x, (Δ * u).coeff (x + a) = Δ.coeff x * ε := fun x => by
    rw [hu, coeff_mul_single_apply, add_neg_cancel_right]
  have hsupp : ∀ x, x + a ∈ (Δ * u).coeff.support ↔ x ∈ Δ.coeff.support := fun x => by
    simp [Finsupp.mem_support_iff, hc, hε]
  funext φ
  simp only [supportWidth]
  by_cases h0 : Δ.coeff.support.Nonempty
  · obtain ⟨x, hx⟩ := h0
    have h0' : (Δ * u).coeff.support.Nonempty := ⟨x + a, (hsupp x).2 hx⟩
    rw [dif_pos h0', dif_pos ⟨x, hx⟩]
    refine le_antisymm (Finset.sup'_le _ _ fun y hy => ?_) (Finset.sup'_le _ _ fun y hy => ?_)
    · obtain ⟨h1, h2⟩ := Finset.mem_product.1 hy
      refine le_trans (le_of_eq ?_) (Finset.le_sup' (fun p => freeEval φ p.1 - freeEval φ p.2)
        (b := (y.1 - a, y.2 - a)) (Finset.mem_product.2
          ⟨(hsupp _).1 (by rwa [sub_add_cancel]), (hsupp _).1 (by rwa [sub_add_cancel])⟩))
      simp
    · obtain ⟨h1, h2⟩ := Finset.mem_product.1 hy
      refine le_trans (le_of_eq ?_) (Finset.le_sup' (fun p => freeEval φ p.1 - freeEval φ p.2)
        (b := (y.1 + a, y.2 + a)) (Finset.mem_product.2 ⟨(hsupp _).2 h1, (hsupp _).2 h2⟩))
      simp
  · rw [dif_neg fun ⟨x, hx⟩ => h0 ⟨x - a, (hsupp _).1 (by rwa [sub_add_cancel])⟩, dif_neg h0]

/-- An integral class factors through `deckClass`. -/
theorem exists_deckClass_lift (χ : FundamentalGroup X x₀ →* Multiplicative ℤ) :
    ∃ φ : FreeFirstHomology X x₀ →+ ℤ, ∀ g, φ (deckClass X x₀ g).toAdd = (χ g).toAdd := by
  refine ⟨-(QuotientAddGroup.lift _ (MonoidHom.toAdditiveLeft (Abelianization.lift χ))
    fun c hc => ?_), fun g => ?_⟩
  · obtain ⟨n, hn, hnc⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hc
    have h := congrArg (MonoidHom.toAdditiveLeft (Abelianization.lift χ)) hnc
    rw [map_nsmul, map_zero, smul_eq_zero] at h
    exact h.resolve_left hn.ne'
  · simp [deckClass_apply, freeClass]

/-- Minus the evaluation of a real class pulls back along `deckClass` to the class. -/
theorem neg_freeEval_deckClass (φ : RealFirstCohomology X x₀) (g : FundamentalGroup X x₀) :
    (-freeEval φ) (deckClass X x₀ g).toAdd = φ (Additive.ofMul g) := by
  simp [deckClass_apply, freeEval, freeClass, abelianEval]

end Manifold3
