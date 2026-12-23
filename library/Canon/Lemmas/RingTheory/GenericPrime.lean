/-
Lemmas only: ideals that derivations do not distinguish from a prime ideal.
-/
import Mathlib.RingTheory.Smooth.Field

/-!
# Ideals that are prime at their generic points

Let `J ≤ p` be ideals of an algebra of finite type over a field of characteristic zero, `p` prime.
If `J` and `p` have the same tangent vectors at the generic point of `p`, then they agree near it.

## Main result

* `Ideal.exists_forall_mul_mem_of_derivation`
-/

open IsLocalRing

namespace Ideal

/-- **An ideal below a prime ideal agrees with it at its generic point** if each derivation there
that kills the smaller ideal kills the prime ideal. -/
theorem exists_forall_mul_mem_of_derivation {k A E : Type*} [Field k] [CharZero k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] [Field E] [Algebra k E] [Algebra A E]
    [IsScalarTower k A E] {J p : Ideal A} [p.IsPrime] (hp : RingHom.ker (algebraMap A E) = p)
    (hJ : J ≤ p) (h : ∀ D : Derivation k A E, (∀ a ∈ J, D a = 0) → ∀ a ∈ p, D a = 0) :
    ∃ f ∉ p, ∀ a ∈ p, f * a ∈ J := by
  let R := Localization.AtPrime p
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : Algebra.EssFiniteType k p.ResidueField := .comp _ A _
  have hmap : p.map (algebraMap A R) = maximalIdeal R := Localization.AtPrime.map_eq_maximalIdeal
  have h₁ : maximalIdeal R ≤ J.map (algebraMap A R) := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
      (maximalIdeal_le_jacobson _) ?_
    let I₂ : Ideal R := J.map (algebraMap A R) ⊔ maximalIdeal R • maximalIdeal R
    have hI₂ : I₂ ≤ maximalIdeal R :=
      sup_le ((map_mono hJ).trans hmap.le) mul_le_left
    let π : R ⧸ I₂ →ₐ[k] p.ResidueField := Quotient.factorₐ k hI₂
    have hπ : Function.Surjective π := Quotient.factor_surjective hI₂
    have hker (x y : R ⧸ I₂) (hx : π x = 0) (hy : π y = 0) : x * y = 0 := by
      obtain ⟨x, rfl⟩ := Quotient.mk_surjective x
      obtain ⟨y, rfl⟩ := Quotient.mk_surjective y
      rw [← map_mul, Quotient.eq_zero_iff_mem]
      exact le_sup_right (a := J.map (algebraMap A R)) (mul_mem_mul
        (Quotient.eq_zero_iff_mem.1 hx) (Quotient.eq_zero_iff_mem.1 hy))
    -- a section of the residue field
    let σ : p.ResidueField →ₐ[k] R ⧸ I₂ := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id k _) π
      hπ ⟨2, le_bot_iff.1 ((sq _).le.trans (mul_le.2 fun x hx y hy => hker x y hx hy))⟩
    have hσ (x) : π (σ x) = x := Algebra.FormallySmooth.liftOfSurjective_apply _ _ hπ _ x
    let _ := σ.toRingHom.toAlgebra
    let ι : p.ResidueField →+* E := ResidueField.lift p (algebraMap A E) hp.ge fun a ha =>
      IsUnit.mk0 _ fun h0 => ha (hp.le h0)
    have hι (a : A) : ι (algebraMap A _ a) = algebraMap A E a := ResidueField.lift_algebraMap ..
    have hπA (a : A) : π (algebraMap A _ a) = algebraMap A _ a := rfl
    refine hmap.ge.trans (map_le_iff_le_comap.2 fun a ha => ?_)
    by_contra ha'
    obtain ⟨l, hl⟩ : ∃ l : Module.Dual p.ResidueField (R ⧸ I₂), l (algebraMap A _ a) ≠ 0 := by
      by_contra! hl
      exact ha' (mem_comap.2 (Quotient.eq_zero_iff_mem.1
        ((Module.forall_dual_apply_eq_zero_iff p.ResidueField _).1 hl)))
    have hl' (c : p.ResidueField) (x) : l (σ c * x) = c * l x := l.map_smul c x
    have hιk (c : k) : ι (algebraMap k _ c) = algebraMap k E c := by
      rw [IsScalarTower.algebraMap_apply k A p.ResidueField, hι, ← IsScalarTower.algebraMap_apply]
    let d (a : A) : R ⧸ I₂ := algebraMap A _ a - σ (algebraMap A _ a)
    have hd (a : A) : π (d a) = 0 := by simp only [d, map_sub, hσ, hπA, sub_self]
    let D : Derivation k A E := .mk'
      { toFun := fun a => ι (l (d a))
        map_add' := fun a b => by
          rw [← map_add, ← map_add]
          congr 2
          simp only [d, map_add]
          ring
        map_smul' := fun c a => by
          have h₂ : d (c • a) = σ (algebraMap k _ c) * d a := by
            simp only [d, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply k A,
              AlgHom.commutes]
            ring
          rw [h₂, hl', map_mul, hιk, RingHom.id_apply, Algebra.smul_def] } fun a b => by
      have h₂ : d (a * b) = σ (algebraMap A _ a) * d b + σ (algebraMap A _ b) * d a := by
        have h₃ := hker _ _ (hd a) (hd b)
        rw [← sub_eq_zero, ← h₃]
        simp only [d, map_mul]
        ring
      change ι (l (d (a * b))) = a • ι (l (d b)) + b • ι (l (d a))
      rw [h₂, map_add, hl', hl', map_add, map_mul, map_mul, hι, hι, Algebra.smul_def,
        Algebra.smul_def]
    have hdp (b : A) (hb : b ∈ p) : d b = algebraMap A _ b := by
      simp only [d, algebraMap_residueField_eq_zero.2 hb, map_zero, sub_zero]
    have h₂ : ι (l (d a)) = 0 := h D (fun b hb => by
      change ι (l (d b)) = 0
      rw [hdp b (hJ hb), show algebraMap A (R ⧸ I₂) b = 0 from Quotient.eq_zero_iff_mem.2
        (le_sup_left (b := maximalIdeal R • maximalIdeal R) (mem_map_of_mem _ hb)),
        map_zero, map_zero]) a ha
    exact hl (hdp a ha ▸ (map_eq_zero ι).1 h₂)
  obtain ⟨t, ht⟩ := IsNoetherian.noetherian p
  have h₂ (a : A) (ha : a ∈ p) : ∃ s ∈ p.primeCompl, s * a ∈ J :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff p.primeCompl R J a).1
      (h₁ (hmap.le (mem_map_of_mem _ ha)))
  choose! s hs hs' using h₂
  refine ⟨∏ a ∈ t, s a, p.primeCompl.prod_mem fun a ha => hs a (ht.le (Submodule.subset_span ha)),
    fun a ha => ?_⟩
  have h₃ : p ≤ Submodule.comap (LinearMap.mulLeft A (∏ a ∈ t, s a)) J := by
    rw [← ht]
    refine Submodule.span_le.2 fun a ha => ?_
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem s ha
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply, hc, mul_right_comm]
    exact J.mul_mem_right _ (hs' a (ht.le (Submodule.subset_span ha)))
  exact h₃ ha

end Ideal
