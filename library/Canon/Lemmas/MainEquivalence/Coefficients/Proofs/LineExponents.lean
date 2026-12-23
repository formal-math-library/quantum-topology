import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.LineRestriction
import Canon.Lemmas.MainEquivalence.Coefficients.WeylCones

/-!
# Exponents along an affine line

Let `B` be the ring of polynomials in one variable `v` over a smooth algebra `S` over a field of
characteristic zero. A vector field on `S` and a weight on `v` give a vector field on `B`. If a
complex of modules over the operators of `B` has integral exponents for it, its direct image has
integral exponents for the vector field on `S`, and so have the inverse images to points if the
weight is zero. If the exponents for `v ∂` are not integers, then the direct image of the complex,
twisted by the exponential of `v`, has the cohomology of the inverse image to the points where
`v = 1`.

## Main results

* `DerivedGeometry.IsMonomialBasis.integralExponents_directImage`: direct images.
* `DerivedGeometry.IsMonomialBasis.integralExponents_derivedPullback`: inverse images to points.
* `DerivedGeometry.IsMonomialBasis.nonempty_directImage_shift_homology_iso`: the comparison.
-/

universe u

noncomputable section

open CategoryTheory Limits
open SatakeTheory.CoarseFunctor.Joint SatakeTheory.MainEquivalence
open SatakeTheory.CoarseFunctor.Spencer (relativeOperator)

namespace DerivedGeometry.IsMonomialBasis

variable {k S B : Type u} [Field k] [CommRing S] [CommRing B] [Algebra k S] [Algebra k B]
  [Algebra S B] [IsScalarTower k S B] {b : Module.Basis ℕ S B} (hb : IsMonomialBasis b)

section Operators

variable {D : Derivation S B B} (hD : D (b 1) = 1)
  {E : Derivation k S S} {E' : Derivation k B B}
  (hE : ∀ s, E' (algebraMap S B s) = algebraMap S B (E s)) {m : ℤ} (hm : E' (b 1) = m • b 1)

include hD hE hm in
/-- A vector field with a weight on the variable. -/
theorem relativeOperator_eq : relativeOperator k k B E' =
    hb.operatorMap k (relativeOperator k k S E) +
      m • (mulOperator (b 1) * relativeOperator k S B D) :=
  Subtype.ext (hom_ext_basis b fun s i => by
    show E' (s • b i) = (hb.operatorMap k _).1 (s • b i) + m • (b 1 * D (s • b i))
    rw [operatorMap_smul, hb.derivation_smul hD, Algebra.smul_def, E'.leibniz, hE,
      hb.basis_eq_pow i, hb.basis_eq_pow (i - 1), E'.leibniz_pow, hm]
    show _ = E s • b 1 ^ i + _
    cases i with
    | zero => simp [Algebra.smul_def]
    | succ i =>
      simp only [Algebra.smul_def (R := S) (A := B), smul_eq_mul, zsmul_eq_mul, nsmul_eq_mul,
        Nat.add_sub_cancel]
      ring)

include hD hE hm in
/-- The same with a function of the constants. -/
theorem relativeOperator_add_eq (a : S) :
    relativeOperator k k B E' + mulOperator (algebraMap S B a) =
      hb.operatorMap k (relativeOperator k k S E + mulOperator a) +
        m • (mulOperator (b 1) * relativeOperator k S B D) := by
  rw [hb.relativeOperator_eq hD hE hm, map_add, operatorMap_mulOperator, add_right_comm]

end Operators

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {E : Derivation k S S} {E' : Derivation k B B}
  (hE : ∀ s, E' (algebraMap S B s) = algebraMap S B (E s))

include hb hE

/-- Exponents of direct images along a line. -/
theorem integralExponents_directImage [CharZero k] [Algebra.Smooth k S] {D : Derivation S B B}
    (hD : D (b 1) = 1) {m : ℤ} (hm : E' (b 1) = m • b 1) {f : S →ₐ[k] B}
    (hf : ∀ s, algebraMap S B s = f s) {a : S}
    {M : DerivedCategory (ModuleCat.{u} (differentialOperators k B))}
    (hM : integralExponents (relativeOperator k k B E' + mulOperator (f a)) M) :
    integralExponents (relativeOperator k k S E + mulOperator a) ((directImage f).obj M) := by
  obtain ⟨i⟩ := hb.nonempty_directImage_shift_iso hD hf
  rw [← hf, hb.relativeOperator_add_eq hD hE hm] at hM
  exact (integralExponents_shift_iff 1).1 ((integralExponents _).prop_of_iso (i.symm.app M)
    (integralExponents_coneDerived _ (by rw [relativeOperator_mul_mulOperator hD]) hM))

/-- Exponents of inverse images to points of a line. -/
theorem integralExponents_derivedPullback [Algebra.Smooth k B] {D : Derivation S B B}
    (hD : D (b 1) = 1) (hm : E' (b 1) = 0) {g : B →ₐ[k] S}
    (hg : ∀ s, g (algebraMap S B s) = s) {c : k} (hc : g (b 1) = algebraMap k S c) {a : S}
    {M : DerivedCategory (ModuleCat.{u} (differentialOperators k B))}
    (hM : integralExponents (relativeOperator k k B E' + mulOperator (algebraMap S B a)) M) :
    integralExponents (relativeOperator k k S E + mulOperator a) ((derivedPullback g).obj M) := by
  obtain ⟨i⟩ := hb.nonempty_derivedPullback_iso_coneDerived hg hc
  rw [hb.relativeOperator_add_eq hD hE (m := 0) (by rw [hm, zero_smul]), zero_smul, add_zero] at hM
  exact (integralExponents _).prop_of_iso (i.symm.app M) (integralExponents_coneDerived (z := 0)
    (m := 0) _ (by rw [zero_smul, zero_smul]) (by rwa [zero_smul, add_zero]))

omit hE in
/-- **Without integral exponents the direct image along a line, moved by one degree, has the
cohomology of the value at one.** -/
theorem nonempty_directImage_shift_homology_iso [CharZero k] [Algebra.Smooth k S]
    [Algebra.Smooth k B] {D : Derivation S B B} (hD : D (b 1) = 1) {f : S →ₐ[k] B}
    (hf : ∀ s, algebraMap S B s = f s) {g : B →ₐ[k] S} (hg : ∀ s, g (algebraMap S B s) = s)
    (hg₁ : g (b 1) = 1) {α : k} (hα : ∀ n : ℤ, α ≠ n) {e : differentialOperators k B}
    (he : ∀ x, (e : Module.End k B) x = b 1 * (D x - x) - α • x) (p : ℤ) :
    Nonempty ((integralExponents e).ι ⋙ directImage f ⋙ shiftFunctor _ (1 : ℤ) ⋙
        DerivedCategory.homologyFunctor _ p ≅
      (integralExponents e).ι ⋙ derivedPullback g ⋙ DerivedCategory.homologyFunctor _ p) := by
  obtain ⟨i⟩ := hb.nonempty_directImage_shift_iso hD hf
  obtain ⟨j⟩ := hb.nonempty_derivedPullback_iso_coneDerived (c := 1) hg (by rw [hg₁, map_one])
  have hv (r) : Commute (hb.operatorMap k r) (mulOperator (b 1)) := by
    have h := hb.operatorMap_commute_variable 0 r
    rwa [map_zero, sub_zero] at h
  have hq : mulOperator (k := k) (b 1 - algebraMap k B 1) = mulOperator (b 1) - 1 := by
    rw [map_one (algebraMap k B)]
    exact (map_sub mulOperator (b 1) 1).trans (congrArg (mulOperator (b 1) - ·) (map_one _))
  obtain ⟨t⟩ := nonempty_coneDerived_iso (D := differentialOperators k B)
    (D' := differentialOperators k S) hv (relativeOperator_mul_mulOperator hD) hα hq
    (Subtype.ext (LinearMap.ext he)) (hb.operatorMap_commute hD)
    (hb.operatorMap_commute_variable 1) p
  exact ⟨Functor.isoWhiskerLeft (integralExponents e).ι (Functor.isoWhiskerRight i _) ≪≫ t ≪≫
    Functor.isoWhiskerLeft (integralExponents e).ι (Functor.isoWhiskerRight j.symm _)⟩

end DerivedGeometry.IsMonomialBasis

end
