/-
The h-adic quantized enveloping algebra over a field has no `h`-torsion.
-/
import Canon.Lemmas.QuantumGroup.HadicPBW.TopologicalBasis
import Canon.Lemmas.QuantumGroup.PBW.Theorem

/-!
# `U_h(𝔤)` over a field has no `h`-torsion

Over a field of characteristic zero and for a parameter `t` with nonzero constant term, so that
`q = e^{t h}` is not a root of unity in the field of fractions of `k⟦X⟧`, the PBW theorem over
that field of fractions makes the family `F^(m) K_m H^κ E^(n)` of a longest reduced word a
topological basis of `U_h(𝔤)`.  A module with a topological basis has no `h`-torsion.

## Main results

* `Hadic.IsTopologicalBasis.injective_X_smul`: multiplication by `X` is injective on a module
  over `k⟦X⟧` with a topological basis.
* `QuantumGroup.UhB.isTopologicalBasis_pbwFamily_of_constantCoeff_ne_zero`: the topological PBW
  basis of `U_h(𝔤)` over a field.
* `QuantumGroup.UhB.eq_zero_of_X_smul_eq_zero`: `U_h(𝔤)` over a field has no `h`-torsion.
-/

open PowerSeries

namespace Hadic

variable {k : Type*} [CommRing k] {V : Type*} [AddCommGroup V] [Module k⟦X⟧ V] {ι : Type*}

/-- Multiplication by `X` is injective on a module over `k⟦X⟧` with a topological basis: the
coordinates of `X • x` are `X` times those of `x`, and `X` is not a zero divisor in `k⟦X⟧`. -/
theorem IsTopologicalBasis.injective_X_smul {e : ι → V} (he : IsTopologicalBasis k e) :
    Function.Injective fun x : V => (X : k⟦X⟧) • x := by
  have := he.isAdicComplete
  have key : ∀ x : V, (X : k⟦X⟧) • x = 0 → x = 0 := by
    intro x hx
    obtain ⟨a, ⟨ha, hax⟩, -⟩ := he.existsUnique_coord x
    obtain ⟨b, -, hb⟩ := he.existsUnique_coord (0 : V)
    have hzero : (fun i => (0 : ι → k⟦X⟧) i • e i) = 0 := by
      funext i
      simp
    have h1 : (fun i => (X : k⟦X⟧) * a i) = b := by
      refine hb _ ⟨ha.smul k (X : k⟦X⟧), ?_⟩
      have h2 := hax.smul k (X : k⟦X⟧)
      rw [hx] at h2
      have h3 : ((X : k⟦X⟧) • fun i => a i • e i) = fun i => ((X : k⟦X⟧) * a i) • e i := by
        funext i
        simp [mul_smul]
      rwa [h3] at h2
    have h0 : (0 : ι → k⟦X⟧) = b := by
      refine hb _ ⟨isZeroConvergent_zero k, ?_⟩
      rw [hzero]
      exact hasSum_zero k
    have ha0 : a = 0 := by
      funext i
      have h2 : (X : k⟦X⟧) * a i = X * 0 := by
        have := congrFun (h1.trans h0.symm) i
        simpa using this
      exact X_mul_cancel h2
    subst ha0
    rw [hzero] at hax
    exact hax.unique k (hasSum_zero k)
  intro x y hxy
  exact sub_eq_zero.mp (key (x - y) (by rw [smul_sub]; exact sub_eq_zero.mpr hxy))

end Hadic

namespace QuantumGroup

namespace UhB

variable {I : Type*} [DecidableEq I] [Fintype I] (k : Type*) [Field k] [Algebra ℚ k]
  (C : CartanDatum I) (t : k⟦X⟧)

/-- **The topological PBW basis of `U_h(𝔤)` over a field.**  For a datum of finite type, a
parameter `t` with nonzero constant term and a longest reduced word `w`, the family
`F^(m) K_m H^κ E^(n)` of `w` is a topological basis of `U_h(𝔤)`. -/
theorem isTopologicalBasis_pbwFamily_of_constantCoeff_ne_zero (hC : C.IsFiniteType)
    (ht : constantCoeff t ≠ 0) (w : List I) (hw : C.IsLongestWord w) :
    Hadic.IsTopologicalBasis k (pbwFamily k C t w) := by
  have hq := qFrac_pow_ne_one k t ht
  obtain ⟨hdeg, -, hE, hF⟩ :=
    Uq.linearIndependent_pbwMonomial (k := FractionRing k⟦X⟧) hC hq hw
  exact isTopologicalBasis_pbwFamily k C t hC hq w hw hE hF hdeg

/-- **`U_h(𝔤)` over a field has no `h`-torsion**, for a datum of finite type with a longest
reduced word and a parameter `t` with nonzero constant term. -/
theorem eq_zero_of_X_smul_eq_zero (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) (w : List I)
    (hw : C.IsLongestWord w) {u : UhB k C t} (hu : (X : k⟦X⟧) • u = 0) : u = 0 :=
  (isTopologicalBasis_pbwFamily_of_constantCoeff_ne_zero k C t hC ht w hw).injective_X_smul
    (hu.trans (smul_zero _).symm)

end UhB

end QuantumGroup
