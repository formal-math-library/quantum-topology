/-
Smooth algebras over a field are reduced.
-/
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.RingTheory.Unramified.Field

/-!
# Smooth algebras over fields are reduced

A standard smooth algebra over a field is étale over a polynomial ring, so it embeds by flatness
in an algebra étale over a field of rational functions, which is reduced. A smooth algebra is
covered by standard smooth ones.

## Main results

* `Algebra.IsStandardSmooth.isReduced_of_field`
* `Algebra.Smooth.isReduced_of_field`
-/

open TensorProduct

namespace Algebra

universe u v

variable (k : Type u) {S : Type v} [Field k] [CommRing S] [Algebra k S]

/-- A standard smooth algebra over a field is reduced. -/
theorem IsStandardSmooth.isReduced_of_field [IsStandardSmooth k S] : IsReduced S := by
  obtain ⟨n, g, -, hg⟩ := RingHom.IsStandardSmooth.exists_etale_mvPolynomial
    (RingHom.isStandardSmooth_algebraMap.2 ‹IsStandardSmooth k S›)
  algebraize [g]
  let F := FractionRing (MvPolynomial (Fin n) k)
  have : IsReduced (F ⊗[MvPolynomial (Fin n) k] S) := FormallyUnramified.isReduced_of_field F _
  exact isReduced_of_injective _ (TensorProduct.includeRight_injective (R := MvPolynomial (Fin n) k)
    (A := F) (B := S) (IsFractionRing.injective (MvPolynomial (Fin n) k) F))

/-- A smooth algebra over a field is reduced. -/
theorem Smooth.isReduced_of_field [Smooth k S] : IsReduced S := by
  obtain ⟨s, hs, hS⟩ := Smooth.exists_span_eq_top_isStandardSmooth k S
  refine ⟨fun x hx => ?_⟩
  let J : Ideal S := LinearMap.ker (LinearMap.toSpanSingleton S S x)
  suffices h : J.radical = ⊤ by
    simpa [J] using (Ideal.eq_top_iff_one J).1 (Ideal.radical_eq_top.1 h)
  refine top_unique (hs.ge.trans (Ideal.span_le.2 fun r hr => ?_))
  have := hS r hr
  have := IsStandardSmooth.isReduced_of_field k (S := Localization.Away r)
  have h0 : algebraMap S (Localization.Away r) x = 0 :=
    (hx.map (algebraMap S (Localization.Away r))).eq_zero
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers r) _ x).1 h0
  exact ⟨m, hm⟩

end Algebra
