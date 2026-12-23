import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Diagram.SpacedSteps

/-!
# A point of a curve with a transcendental coordinate

A curve over an algebraically closed field has a point over a larger one at which a coordinate is
transcendental over the constants.  In characteristic zero every transcendental element has the
value one under a derivation over the constants.

## Main results

* `SatakeTheory.exists_derivation_eq_one`: the derivation.
* `SatakeTheory.exists_transcendental_value`: the point.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands ClassicalLanglands.CurveBridge
  KaehlerDifferential LanglandsStatement

namespace SatakeTheory

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- In characteristic zero an element that is transcendental over a field has the value one under a
derivation over this field. -/
theorem exists_derivation_eq_one {k L : Type*} [Field k] [CharZero k] [Field L] [Algebra k L]
    {c : L} (hc : Transcendental k c) : ∃ D : Derivation k L L, D c = 1 := by
  obtain ⟨s, hcs, hs⟩ := exists_isTranscendenceBasis_superset (R := k) (s := {c})
    (algebraicIndependent_unique_type_iff.2 hc)
  let F := IntermediateField.adjoin k (Set.range ((↑) : s → L))
  let A := Algebra.adjoin k (Set.range ((↑) : s → L))
  let P := MvPolynomial s k
  have : Algebra.IsAlgebraic F L := hs.isAlgebraic_field
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have : Algebra.FormallyEtale F L := .of_isSeparable _ L
  have : Algebra.FormallyEtale A F := .of_isLocalization (nonZeroDivisors _)
  have : Algebra.FormallyEtale A L := .comp _ F _
  let e : P ≃ₐ[k] A := hs.1.aevalEquiv
  let _ : Algebra P A := e.toRingHom.toAlgebra
  let _ : Algebra P L := ((algebraMap A L).comp e.toRingHom).toAlgebra
  have : IsScalarTower k P L := .of_algebraMap_eq fun a =>
    congrArg (algebraMap A L) (e.commutes a).symm
  have : IsScalarTower P A L := .of_algebraMap_eq fun a => rfl
  have : Algebra.FormallyEtale P A :=
    .of_equiv (AlgEquiv.ofBijective (Algebra.ofId P A) e.bijective)
  have : Algebra.FormallyEtale P L := .comp _ A _
  let b := ((mvPolynomialBasis k s).baseChange L).map (tensorKaehlerEquivOfFormallyEtale k P L)
  have hb : b ⟨c, hcs rfl⟩ = D k L c := by
    have hc : algebraMap P L (.X ⟨c, hcs rfl⟩) = c :=
      (hs.1.algebraMap_aevalEquiv _).trans (MvPolynomial.aeval_X _ _)
    rw [Module.Basis.map_apply, Module.Basis.baseChange_apply, mvPolynomialBasis_apply,
      ← tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, LinearEquiv.apply_symm_apply, hc]
  exact ⟨(b.coord ⟨c, hcs rfl⟩).compDer (D k L), by
    change b.coord _ (D k L c) = 1
    rw [← hb, b.coord_apply, b.repr_self, Finsupp.single_eq_same]⟩

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

section Point

variable {K : CommAlgCat.{u} k} {U : X.left.Opens} (hU : IsAffineOpen U) {t : Γ(X.left, U)}
  (ht : IsCoordinate X.hom t) (φ : Γ(X.left, U) →+* K)

include hU ht in
/-- A map from the functions on an affine open with a coordinate gives a point. -/
theorem exists_chartedPoint (hφ : φ.comp (constants X.hom U) = algebraMap k K) :
    ∃ p : ChartedPoint K X, p.value = φ t := by
  let f : Spec (CommRingCat.of K) ⟶ X.left := Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec
  have hf : f ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap k K)) := by
    have h := IsAffineOpen.SpecMap_appLE_fromSpec X.hom (isAffineOpen_top _) hU
      (le_top.trans_eq X.hom.preimage_top.symm)
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp] at h
    rw [Category.assoc, ← h, ← Spec.map_comp, ← hφ]
    rfl
  let q : testScheme K ⟶ X := Over.homMk f hf
  have h : ⊤ ≤ q.left ⁻¹ᵁ U := fun x _ =>
    hU.range_fromSpec.le ⟨Spec.map (CommRingCat.ofHom φ) x, rfl⟩
  refine ⟨⟨q, U, hU, h, t, ht⟩, ?_⟩
  have h₁ := (cancel_mono hU.fromSpec).1 (specMap_curveValue hU h)
  exact congrArg (fun ψ => ψ.hom t) (Spec.map_injective h₁)

end Point

variable (X) in
/-- A curve has a point over an algebraically closed field at which a coordinate is
transcendental. -/
theorem exists_transcendental_value [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L) (_ : IsAlgClosed L)
      (p : ChartedPoint (CommAlgCat.of k L) X), Transcendental k p.value := by
  have := IsSmoothProjectiveCurve.connectedSpace X.hom
  have := isIntegral_of_connected X.hom
  obtain ⟨x⟩ := (inferInstance : Nonempty X.left)
  obtain ⟨U, hx, hU, t, ht⟩ := exists_isCoordinate X.hom x
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  let _ := (constants X.hom U).toAlgebra
  let L := AlgebraicClosure (FractionRing Γ(X.left, U))
  have hi : Function.Injective (algebraMap Γ(X.left, U) L) :=
    (algebraMap (FractionRing Γ(X.left, U)) L).injective.comp (IsFractionRing.injective _ _)
  obtain ⟨p, hp⟩ := exists_chartedPoint (K := CommAlgCat.of k L) hU ht (algebraMap Γ(X.left, U) L)
    (IsScalarTower.algebraMap_eq k Γ(X.left, U) L).symm
  refine ⟨L, inferInstance, inferInstance, inferInstance, p, fun h => ?_⟩
  rw [hp] at h
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one k _
    (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible h.isIntegral))
  obtain ⟨b, hb⟩ := ht
  have e : t = algebraMap k Γ(X.left, U) c := hi (by
    rw [← IsScalarTower.algebraMap_apply]
    exact hc.symm)
  exact b.ne_zero 0 (hb.trans (by rw [e, Derivation.map_algebraMap]))

end SatakeTheory
