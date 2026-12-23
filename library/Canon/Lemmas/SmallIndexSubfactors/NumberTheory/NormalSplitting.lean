import Canon.FieldTheory.MaxCyclotomic
import Canon.Lemmas.FieldTheory.RootsOfUnityClosure
import Mathlib.FieldTheory.Galois.Abelian
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.Trace.Basic

/-!
# A simple root splits the reduction of a normal polynomial

Let `g` be the minimal polynomial of an algebraic integer `x` that generates a normal extension
`L` of `ℚ`. The products `g' x * y`, `y` an integer of `L`, are polynomials in `x` with integer
coefficients, so a simple root `a` of `g` in a field `k` gives a ring homomorphism from the
integers of `L` to `k`. The conjugates of `x` are such integers, hence `g` splits over `k`. As
the fields inside a cyclotomic field are normal over `ℚ`, a polynomial that has a simple root in
some `k` without splitting there has no cyclotomic root, once it is irreducible.

## Main results

* `SmallIndexSubfactors.exists_derivative_mul_eq_aeval`: the products `g' x * y`.
* `SmallIndexSubfactors.splits_of_simple_root_of_normal`: the splitting.
* `SmallIndexSubfactors.notMem_maxCyclotomic_of_simple_root`: the test.
-/

open Polynomial
open scoped Pointwise

namespace SmallIndexSubfactors

variable {L : Type*} [Field L] [CharZero L] [FiniteDimensional ℚ L] {x : L}

/-- For an algebraic integer `x` that generates `L` over `ℚ`, with minimal polynomial `g`, and an
algebraic integer `y` of `L`, the product `g' x * y` is a polynomial in `x` with integer
coefficients. -/
theorem exists_derivative_mul_eq_aeval (hgen : Algebra.adjoin ℚ {x} = ⊤) (hx : IsIntegral ℤ x)
    {y : L} (hy : IsIntegral ℤ y) :
    ∃ u : ℤ[X], aeval x (derivative (minpoly ℤ x)) * y = aeval x u := by
  have hgQ : minpoly ℚ x = (minpoly ℤ x).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx
  set d := aeval x (derivative (minpoly ℤ x)) with hd
  have hdQ : aeval x (derivative (minpoly ℚ x)) = d := by
    rw [hgQ, derivative_map, aeval_map_algebraMap]
  have hd0 : d ≠ 0 := by
    rw [← hdQ]
    exact (Algebra.IsSeparable.isSeparable ℚ x).aeval_derivative_ne_zero (minpoly.aeval _ _)
  have hdual : y ∈ (Algebra.traceForm ℚ L).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin ℤ {x})) := by
    intro z hz
    have hzint : IsIntegral ℤ z := adjoin_le_integralClosure hx hz
    exact Submodule.mem_one.2 (IsIntegrallyClosed.isIntegral_iff.1
      (Algebra.isIntegral_trace (L := ℚ) (hy.mul hzint)))
  rw [traceForm_dualSubmodule_adjoin ℤ ℚ hgen hx, hdQ] at hdual
  obtain ⟨z, hz, rfl⟩ := hdual
  obtain ⟨u, hu⟩ := Algebra.adjoin_singleton_eq_range_aeval ℤ x ▸
    (hz : z ∈ Algebra.adjoin ℤ {x})
  exact ⟨u, by rw [show (aeval x : ℤ[X] →ₐ[ℤ] L) u = z from hu]; exact mul_inv_cancel_left₀ hd0 z⟩

/-- A simple root in a field of the minimal polynomial of an integral generator of a normal
extension of `ℚ` makes this polynomial split over that field. -/
theorem splits_of_simple_root_of_normal [Normal ℚ L] (hgen : Algebra.adjoin ℚ {x} = ⊤)
    (hx : IsIntegral ℤ x) {k : Type*} [Field k] {a : k} (ha : aeval a (minpoly ℤ x) = 0)
    (ha' : aeval a (derivative (minpoly ℤ x)) ≠ 0) :
    ((minpoly ℤ x).map (algebraMap ℤ k)).Splits := by
  set g := minpoly ℤ x with hg
  set d := aeval a (derivative g) with hd
  choose u hu using fun y : integralClosure ℤ L =>
    exists_derivative_mul_eq_aeval hgen hx (y := (y : L)) y.2
  have hcongr : ∀ v w : ℤ[X], aeval x v = aeval x w → aeval a v = aeval a w := fun v w hvw => by
    obtain ⟨c, hc⟩ :=
      minpoly.isIntegrallyClosed_dvd hx (p := v - w) (by rw [map_sub, hvw, sub_self])
    rw [← sub_eq_zero, ← map_sub, hc, map_mul, ← hg, ha, zero_mul]
  let ψ : integralClosure ℤ L →+* k :=
    { toFun := fun y => aeval a (u y) / d
      map_zero' := by
        rw [hcongr _ 0 (by rw [← hu, map_zero, ZeroMemClass.coe_zero, mul_zero]), map_zero,
          zero_div]
      map_one' := by
        rw [hcongr _ (derivative g) (by rw [← hu, OneMemClass.coe_one, mul_one]), ← hd,
          div_self ha']
      map_add' := fun y z => by
        rw [hcongr _ (u y + u z) (by
          rw [← hu, map_add, ← hu y, ← hu z, AddMemClass.coe_add, mul_add]), map_add, add_div]
      map_mul' := fun y z => by
        have h1 := hcongr (derivative g * u (y * z)) (u y * u z) (by
          rw [map_mul, map_mul, ← hu, ← hu y, ← hu z, MulMemClass.coe_mul]; ring)
        rw [map_mul, map_mul, ← hd] at h1
        rw [div_mul_div_comm, ← h1, mul_div_mul_left _ _ ha'] }
  have hO : (g.map (algebraMap ℤ (integralClosure ℤ L))).Splits := by
    have hL : (g.map (algebraMap ℤ L)).Splits := by
      have := Normal.splits (inferInstance : Normal ℚ L) x
      rwa [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx, map_map,
        RingHom.ext_int ((algebraMap ℚ L).comp (algebraMap ℤ ℚ)) (algebraMap ℤ L)] at this
    have hmonic : (g.map (algebraMap ℤ L)).Monic := (minpoly.monic hx).map _
    have hint : ∀ r ∈ (g.map (algebraMap ℤ L)).roots, r ∈ integralClosure ℤ L := fun r hr =>
      ⟨g, minpoly.monic hx, by simpa [eval_map] using (mem_roots'.1 hr).2⟩
    obtain ⟨s, hs⟩ : ∃ s : Multiset (integralClosure ℤ L),
        s.map Subtype.val = (g.map (algebraMap ℤ L)).roots :=
      ⟨(g.map (algebraMap ℤ L)).roots.pmap Subtype.mk hint, by
        simp [Multiset.map_pmap, Multiset.pmap_eq_map]⟩
    have key : g.map (algebraMap ℤ (integralClosure ℤ L)) = (s.map fun r => X - C r).prod := by
      apply Polynomial.map_injective (integralClosure ℤ L).val.toRingHom Subtype.val_injective
      rw [map_map, RingHom.ext_int (RingHom.comp _ _) (algebraMap ℤ L),
        Polynomial.map_multiset_prod, Multiset.map_map, hL.eq_prod_roots_of_monic hmonic, ← hs,
        Multiset.map_map]
      congr 1
      exact Multiset.map_congr rfl fun r _ => by simp
    rw [key]
    refine Submonoid.multiset_prod_mem _ _ fun q hq => ?_
    obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hq
    exact Splits.X_sub_C r
  have := hO.map ψ
  rwa [map_map, RingHom.ext_int (ψ.comp (algebraMap ℤ (integralClosure ℤ L))) (algebraMap ℤ k)]
    at this

/-- A monic irreducible integer polynomial with a simple root in a field over which it does not
split has no root among the cyclotomic numbers. -/
theorem notMem_maxCyclotomic_of_simple_root {g : ℤ[X]} (hmon : g.Monic) (hirr : Irreducible g)
    {α : ℂ} (hα : aeval α g = 0) {k : Type*} [Field k] {a : k} (ha : aeval a g = 0)
    (ha' : aeval a (derivative g) ≠ 0) (hk : ¬ (g.map (algebraMap ℤ k)).Splits) :
    α ∉ maxCyclotomic ℂ := by
  intro hmem
  have hext := RootsOfUnityClosure.isCyclotomicExtension_univ ℂ
  have := IsCyclotomicExtension.isAbelianGalois Set.univ ℚ
    (Subfield.closure {ζ : ℂ | ∃ n : ℕ, n ≠ 0 ∧ ζ ^ n = 1})
  let z : Subfield.closure {ζ : ℂ | ∃ n : ℕ, n ≠ 0 ∧ ζ ^ n = 1} := ⟨α, hmem⟩
  have hzQ : IsIntegral ℚ z := Algebra.IsIntegral.isIntegral z
  have := IntermediateField.adjoin.finiteDimensional hzQ
  let x := IntermediateField.AdjoinSimple.gen ℚ z
  have hxg : aeval x g = 0 := by
    apply Subtype.val_injective
    apply Subtype.val_injective
    rw [show ((((aeval x g : IntermediateField.adjoin ℚ {z})) : _) : ℂ) =
      aeval α g from ((Polynomial.aeval_algHom_apply
        (((Subfield.closure {ζ : ℂ | ∃ n : ℕ, n ≠ 0 ∧ ζ ^ n = 1}).subtype.toIntAlgHom).comp
          ((IntermediateField.adjoin ℚ {z}).val.restrictScalars ℤ)) x g).symm)]
    exact hα
  have hxint : IsIntegral ℤ x := ⟨g, hmon, by rw [← aeval_def]; exact hxg⟩
  have hmin : minpoly ℤ x = g :=
    eq_of_monic_of_associated (minpoly.monic hxint) hmon
      ((minpoly.irreducible hxint).associated_of_dvd hirr
        (minpoly.isIntegrallyClosed_dvd hxint hxg))
  have hgen : Algebra.adjoin ℚ {x} = ⊤ :=
    (IntermediateField.adjoin.powerBasis hzQ).adjoin_gen_eq_top
  have := IsAbelianGalois.tower_bot ℚ (IntermediateField.adjoin ℚ {z})
    (Subfield.closure {ζ : ℂ | ∃ n : ℕ, n ≠ 0 ∧ ζ ^ n = 1})
  rw [← hmin] at hk ha ha'
  exact hk (splits_of_simple_root_of_normal hgen hxint ha ha')

end SmallIndexSubfactors
