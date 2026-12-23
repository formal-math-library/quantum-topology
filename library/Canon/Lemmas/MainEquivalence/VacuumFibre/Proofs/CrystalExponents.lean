import Canon.Lemmas.MainEquivalence.Centre.Proofs.CrystalShift
import Canon.Lemmas.MainEquivalence.Coefficients.ConeExponents
import Canon.Lemmas.MainEquivalence.Scaling.LaurentCoordinates
import Canon.Lemmas.MainEquivalence.Transformations.Proofs.ChartRotations
import Canon.Lemmas.MainEquivalence.VacuumFibre.LaurentRotations

/-!
# Exponents of crystals on a chart with a rotation

A chart of a prestack is scaled by a cocharacter, and a root of unity of the cocharacter is an
element of the centre of the prestack.  So the scalar by which this element acts on a crystal gives
the exponents of the Euler field of the scaling on the chart.

## Main results

* `SatakeTheory.MainEquivalence.integralExponents_of_rotation`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry LaurentPolynomial
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint
open SatakeTheory.CoarseFunctor.Spencer (relativeOperator)

namespace SatakeTheory.MainEquivalence

/-- Scalars act on the modules of a crystal. -/
theorem chartModule_map_smul {k : Type u} [Field k] [CharZero k]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    {X : ClassicalPrestack k} {a : X.obj} [Algebra.Smooth k (X.p.obj a)]
    {F : StableHomotopy (isStableCategory_qcoh X.deRham)} {f : F ⟶ F} {c : k} (hf : f = c • 𝟙 F)
    (x : (chartModule a).obj F) :
    (chartModule a).map f x = algebraMap k (differentialOperators k (X.p.obj a)) c • x := by
  rw [hf, Functor.map_smul, CategoryTheory.Functor.map_id]
  rfl

/-- **A rotation of a chart gives exponents of crystals.** Let `s` be a map from a chart with
coordinates `x` to the chart over its Laurent polynomials that multiplies the coordinates by powers
of `T ^ N`, and let `t` be the rotation of `T` by a primitive root of unity `ζ` of order `N`. If
`s ≫ t` is `s` up to an element of the centre that acts on a crystal as `ζ ^ p`, then the Euler
field has the exponents `p / N` modulo integers on this crystal. -/
theorem integralExponents_of_rotation {k : Type u} [Field k] [CharZero k]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    {X : ClassicalPrestack k} {a b : X.obj} [Algebra.Smooth k (X.p.obj a)] {n : ℕ}
    {x : Fin n → X.p.obj a} (hx : Function.Bijective (MvPolynomial.aeval (R := k) x)) {m s : a ⟶ b}
    {e : (X.p.obj a)[T;T⁻¹] ≃ₐ[k] X.p.obj b} (hm : ∀ r, (X.p.map m).hom r = e (C r)) {N : ℕ}
    [NeZero N] {c : Fin n → ℤ} (hs : ∀ q, (X.p.map s).hom (x q) = e (.single (N * c q) (x q)))
    {ζ : kˣ} (hζ : IsPrimitiveRoot ζ N) {z : X.baseCenter} {t : b ⟶ b} (hτ : m ≫ t = m)
    (hT : (X.p.map t).hom (e (T 1)) = (ζ : k) • e (T 1)) (h : s ≫ t = z.1.app a ≫ s)
    {E : Derivation k (X.p.obj a) (X.p.obj a)} (hE : ∀ q, E (x q) = c q • x q) {p : ℤ}
    {F : StableHomotopy (isStableCategory_qcoh X.deRham)}
    (hF : (crystalAction X z).app F = ((ζ ^ p : kˣ) : k) • 𝟙 F) :
    integralExponents (relativeOperator k k _ E + mulOperator (algebraMap k _ (-(p / N : k))))
      ((chartComplex a).obj F) := by
  have hA := CoordinateSystem.smooth_laurentPolynomial (X.p.obj a)
  have : Algebra.Smooth k (X.p.obj a)[T;T⁻¹] := .comp k (X.p.obj a) _
  have : Algebra.Smooth k (X.p.obj b) := .of_equiv e
  let cA : CoordinateSystem k (X.p.obj a) (Fin n) :=
    CoordinateSystem.ofMvPolynomial (.ofBijective _ hx)
  have hd (i j) : cA.deriv i (x j) = if i = j then 1 else 0 := by
    rw [← show cA.coord j = x j from MvPolynomial.aeval_X x j, cA.deriv_coord]
  have ht (r) : (X.p.map t).hom (e (C r)) = e (C r) := by
    have h' : X.p.map m ≫ X.p.map t = X.p.map m := by rw [← X.p.map_comp, hτ]
    rw [← hm]
    exact congrArg (fun f => f.hom r) h'
  obtain ⟨c', -⟩ := cA.exists_laurentCoordinates
  let := e.toRingHom.toAlgebra
  have : IsScalarTower k (X.p.obj a)[T;T⁻¹] (X.p.obj b) :=
    .of_algebraMap_eq fun c => (e.commutes c).symm
  have : Algebra.FormallyEtale (X.p.obj a)[T;T⁻¹] (X.p.obj b) :=
    .of_equiv { e with commutes' := fun _ => rfl }
  let δ : Derivation k (X.p.obj b) (X.p.obj b) :=
    (extendDerivation (0 : Derivation k (X.p.obj a) (X.p.obj a)) 1).conj e
  have hC (r) : δ (e (C r)) = 0 := by
    rw [Derivation.conj_apply]
    exact (congrArg e (extendDerivation_single _ _ _ _)).trans (by simp)
  have hc := conj_of_scaling hx.surjective hs hE
  intro i y
  obtain ⟨j⟩ := nonempty_chartModule_shift_iso a F i
  refine .of_iso j.symm ?_
  obtain ⟨u, u', v, hu, huc, hus, hui, hv, hvu, hvu'⟩ := exists_chartRotation hτ h
    (cA.smooth_of_scaling hd e (m := 0) fun j => hm _).flat (cA.smooth_of_scaling hd e hs).flat
    (.of_bijective (bijective_of_map_T ht hT)) cA (c'.ofFormallyEtale (X.p.obj b))
    (P := relativeOperator k k _ δ) (Q := relativeOperator k k _ ((N : ℤ) • E))
    (fun r hr => map_eq_of_conj_eq_zero ht hr) (fun r => (congrArg δ (hm r)).trans (hC r))
    (fun r => (hc r).trans (map_zsmul (X.p.map s).hom _ _).symm)
    (Derivation.map_one_eq_zero _) (F⟦i⟧)
  refine hasExponents_of_laurentRotation hx.surjective hs hE hζ ht hT hu huc hus hui hv hvu
    (fun x => ?_) _
  have hF' : (crystalAction X z).app (F⟦i⟧) = ((ζ ^ p : kˣ) : k) • 𝟙 (F⟦i⟧) := by
    rw [crystalAction_app_shift, hF, Functor.map_smul, CategoryTheory.Functor.map_id]
  have h' (c : k) := hus (algebraMap k _ c) (algebraMap k _ c)
    (fun r => (map_smul (X.p.map s).hom c r).symm) x
  exact (hvu' x).trans ((congrArg u' (chartModule_map_smul hF' x)).trans (h' _).symm)

end SatakeTheory.MainEquivalence

end
