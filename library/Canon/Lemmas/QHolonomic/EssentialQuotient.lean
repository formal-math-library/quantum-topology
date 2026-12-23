/-
Essential equality of polynomials in two variables by their quotient.
-/
import Canon.QHolonomic.MEssentialEquality
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Essential equality by the quotient

## Main result

* `QHolonomic.isMEssentiallyEqual_iff_div_mem_range`: nonzero polynomials in `M` and `L` are
  `M`-essentially equal if and only if their quotient does not depend on `L`.
-/

open Polynomial

namespace QHolonomic

/-- **Essential equality by the quotient.**  Nonzero polynomials `f` and `g` in `M` and `L` are
`M`-essentially equal if and only if the quotient `f / g`, a rational function of `L` over the
field of rational functions of `M`, does not depend on `L`. -/
theorem isMEssentiallyEqual_iff_div_mem_range {k : Type*} [CommRing k] [IsDomain k]
    {f g : k[X][X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    IsMEssentiallyEqual f g ↔
      algebraMap _ (RatFunc (RatFunc k)) (f.map (algebraMap k[X] (RatFunc k))) /
          algebraMap _ (RatFunc (RatFunc k)) (g.map (algebraMap k[X] (RatFunc k))) ∈
        Set.range (algebraMap (RatFunc k) (RatFunc (RatFunc k))) := by
  have h0 : Function.Injective (algebraMap k[X] (RatFunc k)) := IsFractionRing.injective _ _
  have h1 : Function.Injective (algebraMap (RatFunc k)[X] (RatFunc (RatFunc k))) :=
    IsFractionRing.injective _ _
  have hne {p : k[X][X]} (hp : p ≠ 0) : algebraMap (RatFunc k)[X] (RatFunc (RatFunc k))
      (p.map (algebraMap k[X] (RatFunc k))) ≠ 0 :=
    (map_ne_zero_iff _ h1).2 ((Polynomial.map_ne_zero_iff h0).2 hp)
  have key (a b : k[X]) (hb : b ≠ 0) : algebraMap _ (RatFunc (RatFunc k))
      (f.map (algebraMap k[X] (RatFunc k))) /
        algebraMap _ (RatFunc (RatFunc k)) (g.map (algebraMap k[X] (RatFunc k))) =
      algebraMap (RatFunc k) (RatFunc (RatFunc k)) (algebraMap _ _ a / algebraMap _ _ b) ↔
      C b * f = C a * g := by
    rw [map_div₀, div_eq_div_iff (hne hg)
      ((_root_.map_ne_zero _).2 ((map_ne_zero_iff _ h0).2 hb)),
      IsScalarTower.algebraMap_apply (RatFunc k) (RatFunc k)[X] (RatFunc (RatFunc k)),
      IsScalarTower.algebraMap_apply (RatFunc k) (RatFunc k)[X] (RatFunc (RatFunc k)),
      ← map_mul, ← map_mul, h1.eq_iff, Polynomial.algebraMap_eq, ← map_C, ← map_C,
      ← Polynomial.map_mul, ← Polynomial.map_mul, (Polynomial.map_injective _ h0).eq_iff, mul_comm]
  constructor
  · rintro ⟨a, b, ha, -, h⟩
    exact ⟨_, ((key b a ha).2 h).symm⟩
  · rintro ⟨c, hc⟩
    obtain ⟨b, a, ha, rfl⟩ := IsFractionRing.div_surjective (A := k[X]) c
    have ha := nonZeroDivisors.ne_zero ha
    have h := (key b a ha).1 hc.symm
    refine ⟨a, b, ha, ?_, h⟩
    rintro rfl
    rw [C_0, zero_mul, mul_eq_zero, C_eq_zero] at h
    exact h.elim ha hf

end QHolonomic
