import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.LocalBasis
import Canon.MainEquivalence.ContractingChart
import Mathlib.RingTheory.MvPolynomial.Localization

/-!
# Contracting charts over smaller bases

The base of a contracting chart may be replaced by a principal open part. So near a point with
values in a field there is a contracting chart whose base has coordinates.

## Main results

* `DerivedGeometry.ClassicalPrestack.ContractingChart.exists_coordinates`
-/

noncomputable section

universe u

open CategoryTheory LaurentPolynomial

namespace DerivedGeometry.ClassicalPrestack.ContractingChart

section Polynomials

variable {k R S σ : Type*} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  (f : R →ₐ[k] S) (w : σ → ℕ)

/-- Scaling the variables commutes with maps of the coefficients. -/
theorem mapAlgHom_aeval (p : MvPolynomial σ R) :
    AddMonoidAlgebra.mapAlgHom ℤ (MvPolynomial.mapAlgHom f)
        (MvPolynomial.aeval (fun i => C (MvPolynomial.X i) * T (w i : ℤ)) p) =
      MvPolynomial.aeval (fun i => C (MvPolynomial.X i) * T (w i : ℤ))
        (MvPolynomial.mapAlgHom f p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.mapAlgHom_apply, MvPolynomial.map_C, MvPolynomial.algHom_C,
      MvPolynomial.algHom_C]
    exact (AddMonoidAlgebra.mapAlgHom_single _ 0 _).trans (congrArg (AddMonoidAlgebra.single 0)
      (MvPolynomial.map_C (f : R →+* S) a))
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p i hp =>
    have h : AddMonoidAlgebra.mapAlgHom ℤ (MvPolynomial.mapAlgHom f)
        (C (MvPolynomial.X i) * T (w i : ℤ)) = C (MvPolynomial.X i) * T (w i : ℤ) := by
      rw [← single_eq_C_mul_T, ← single_eq_C_mul_T, AddMonoidAlgebra.mapAlgHom_single,
        MvPolynomial.mapAlgHom_apply, MvPolynomial.map_X]
    rw [map_mul, map_mul, hp, map_mul, map_mul, MvPolynomial.aeval_X, h,
      MvPolynomial.mapAlgHom_apply _ (MvPolynomial.X i), MvPolynomial.map_X, MvPolynomial.aeval_X]

end Polynomials

attribute [local instance] ContractingChart.commRing ContractingChart.algebra
  ContractingChart.smooth

variable {k : Type u} [Field k] {X : ClassicalPrestack k} (c : X.ContractingChart)

attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- **Near a point with values in a field** there is a contracting chart with coordinates on its
base. -/
theorem exists_coordinates {x : X.obj} (g : c.point ⟶ x) (hx : IsField (X.p.obj x)) :
    ∃ (c' : X.ContractingChart) (h : c.point ⟶ c'.point) (g' : c'.point ⟶ x) (d : ℕ),
      Nonempty (CoordinateSystem k c'.base (Fin d)) ∧ h ≫ g' = g ∧
        c'.zeroIdeal = c.zeroIdeal.map (X.p.map h).hom := by
  let := hx.toField
  let P := MvPolynomial (Fin c.n) c.base
  let a (s : c.base) : X.p.obj c.point := c.coordinates.symm (MvPolynomial.C s)
  obtain ⟨t, ht, hc⟩ := SatakeTheory.CoarseFunctor.Presentation.exists_finset_coordinates (k := k)
    (A := c.base) c.base
  obtain ⟨s, hs, hs0⟩ : ∃ s ∈ t, (X.p.map g).hom (a s) ≠ 0 := by
    by_contra! h
    let ι : c.base →+* X.p.obj x := (X.p.map g).hom.toRingHom.comp
      (c.coordinates.symm.toRingHom.comp MvPolynomial.C)
    have h1 : Ideal.span (t : Set c.base) ≤ RingHom.ker ι := Ideal.span_le.2 h
    rw [ht] at h1
    exact one_ne_zero ((map_one ι).symm.trans (h1 (x := 1) trivial))
  let R' := Localization.Away s
  have : Algebra.Smooth c.base R' := .of_isLocalization_Away s
  have : Algebra.Smooth k R' := .comp k c.base R'
  let P' := MvPolynomial (Fin c.n) R'
  obtain ⟨⟨d, hd⟩, -⟩ := hc s hs R'
  let φ : P →ₐ[k] P' := MvPolynomial.mapAlgHom (IsScalarTower.toAlgHom k c.base R')
  let ψ := AddMonoidAlgebra.mapAlgHom ℤ φ
  obtain ⟨b, m, e, hm⟩ := X.exists_lift_iso c.point
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k (X.p.obj c.point) (Localization.Away (a s))))
  have : IsScalarTower k P P' := IsScalarTower.of_algebraMap_eq fun r => (φ.commutes r).symm
  let q : Localization.Away (a s) ≃ₐ[k] P' :=
    IsLocalization.algEquivOfAlgEquiv (M := .powers (a s)) (T := (Submonoid.powers s).map
      MvPolynomial.C) _ _ c.coordinates (by
        rw [Submonoid.map_powers, Submonoid.map_powers]
        exact congrArg Submonoid.powers (c.coordinates.apply_symm_apply _))
  let q' : X.p.obj b ≃ₐ[k] P' := (CommAlgCat.algEquivOfIso e).symm.trans q
  have hq (z) : q' ((X.p.map m).hom z) = φ (c.coordinates z) := by
    have h : (CommAlgCat.algEquivOfIso e).symm ((X.p.map m).hom z) = algebraMap _ _ z :=
      (AlgEquiv.symm_apply_eq _).2 (congrArg (fun f => f.hom z) hm)
    exact (congrArg q h).trans (IsLocalization.algEquivOfAlgEquiv_eq _ z)
  obtain ⟨y, i, u, v, huv⟩ := c.exists_scaling
  obtain ⟨y', m', e', hm'⟩ := X.exists_lift_iso y
    (S := .of k P'[T;T⁻¹]) (CommAlgCat.ofHom (ψ.comp (i : X.p.obj y →ₐ[k] P[T;T⁻¹])))
  have key (u : c.point ⟶ y) (θ : P → P[T;T⁻¹]) (θ' : P' →ₐ[k] P'[T;T⁻¹])
      (hθ : ∀ p, ψ (θ p) = θ' (φ p)) (hu : ∀ z, i ((X.p.map u).hom z) = θ (c.coordinates z)) :
      ∃ u' : b ⟶ y', ∀ z, (CommAlgCat.algEquivOfIso e').symm ((X.p.map u').hom z) = θ' (q' z) := by
    obtain ⟨u', hu', -⟩ := X.exists_factor m (u ≫ m')
      (CommAlgCat.ofHom (θ'.comp (q' : X.p.obj b →ₐ[k] P')) ≫ e'.hom) (by
        ext z
        rw [Functor.map_comp, hm']
        change e'.hom.hom (ψ (i ((X.p.map u).hom z))) = e'.hom.hom (θ' (q' ((X.p.map m).hom z)))
        rw [hu, hθ, hq])
    refine ⟨u', fun z => (AlgEquiv.symm_apply_eq _).2 ?_⟩
    rw [hu']
    rfl
  obtain ⟨u', hu⟩ := key u C (IsScalarTower.toAlgHom k P' P'[T;T⁻¹])
    (fun p => AddMonoidAlgebra.mapAlgHom_single φ 0 p) fun z => (huv z).1
  obtain ⟨v', hv⟩ := key v _ ((MvPolynomial.aeval fun i => C (MvPolynomial.X i) *
    T (c.weight i : ℤ)).restrictScalars k) (mapAlgHom_aeval _ c.weight) fun z => (huv z).2
  obtain ⟨g', -, hg⟩ := X.exists_factor m g (e.inv ≫ CommAlgCat.ofHom
    (IsLocalization.liftAlgHom (M := .powers (a s)) (f := (X.p.map g).hom) (by
      rintro ⟨_, n, rfl⟩
      exact map_pow (X.p.map g).hom (a s) n ▸ (isUnit_iff_ne_zero.2 hs0).pow n))) (by
    rw [hm, Category.assoc, Iso.hom_inv_id_assoc]
    ext r
    exact (IsLocalization.lift_eq _ r).symm)
  refine ⟨{ base := R', n := c.n, weight := c.weight, weight_pos := c.weight_pos, point := b,
            coordinates := q', hasInfinitesimalLifting := c.hasInfinitesimalLifting.away m _ e hm
            exists_scaling := ⟨y', _, u', v', fun z => ⟨hu z, hv z⟩⟩ }, m, g', d, hd, hg, ?_⟩
  refine (congrArg Ideal.span ?_).trans (Ideal.map_span _ _).symm
  rw [← Set.range_comp]
  refine congrArg Set.range (funext fun i => (AlgEquiv.symm_apply_eq _).2 ((hq _).trans ?_).symm)
  exact (congrArg φ (c.coordinates.apply_symm_apply _)).trans (MvPolynomial.map_X _ i)

end DerivedGeometry.ClassicalPrestack.ContractingChart

end
