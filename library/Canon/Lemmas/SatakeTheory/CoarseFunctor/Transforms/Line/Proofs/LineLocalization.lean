import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Line.BaseModule
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Line.Proofs.DivisorVanishing
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Line.Proofs.LocalizedCohomology
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Complexes of modules on a product with the projective line

A complex of modules over the operators on the product of a base with the projective line has a
restriction to both charts.  If it vanishes at infinity then the cohomology modules of one
restriction are localisations of those of the other.

## Main definitions and results

* `SatakeTheory.Transforms.overlapMap`, `SatakeTheory.Transforms.overlapInverse`: the overlap.
* `SatakeTheory.Transforms.exists_isLocalized`
-/

noncomputable section

universe u

open CategoryTheory Limits Polynomial DerivedGeometry DerivedCategory SatakeTheory.CoarseFunctor.Joint
open LaurentPolynomial (invert)
open scoped LaurentPolynomial

namespace SatakeTheory.Transforms

section Overlap

variable (k R : Type u) [CommRing k] [CommRing R] [Algebra k R]

/-- Products with a line are smooth. -/
instance smooth_polynomial [Algebra.Smooth k R] : Algebra.Smooth k R[X] :=
  have : Algebra.Smooth R R[X] := ⟨inferInstance, inferInstance⟩
  Algebra.Smooth.comp k R R[X]

instance isScalarTower_laurentPolynomial : IsScalarTower k R[X] R[T;T⁻¹] :=
  .of_algebraMap_eq fun c => by
    rw [LaurentPolynomial.algebraMap_eq_toLaurent, IsScalarTower.algebraMap_apply k R R[X],
      IsScalarTower.algebraMap_apply k R R[T;T⁻¹]]
    exact (toLaurent_C _).symm

/-- The overlap of two charts of a product with the projective line is smooth. -/
instance smooth_laurentPolynomial [Algebra.Smooth k R] : Algebra.Smooth k R[T;T⁻¹] :=
  have := Algebra.Smooth.of_isLocalization_Away (A := R[T;T⁻¹]) (X : R[X])
  Algebra.Smooth.comp k R[X] R[T;T⁻¹]

/-- The overlap in the chart with coordinate `t`. -/
abbrev overlapMap : R[X] →ₐ[k] R[T;T⁻¹] := toLaurentAlg.restrictScalars k

/-- The overlap in the chart with coordinate `1 / t`. -/
abbrev overlapInverse : R[X] →ₐ[k] R[T;T⁻¹] :=
  (invert.toAlgHom.comp toLaurentAlg).restrictScalars k

theorem overlapMap_X : overlapMap k R X = LaurentPolynomial.T 1 :=
  toLaurent_X

theorem overlapInverse_X : overlapInverse k R X = LaurentPolynomial.T (-1) :=
  (congrArg invert toLaurent_X).trans (LaurentPolynomial.invert_T 1)

theorem overlapInverse_mul_overlapMap : overlapInverse k R X * overlapMap k R X = 1 := by
  rw [overlapInverse_X, overlapMap_X, ← LaurentPolynomial.T_add, neg_add_cancel,
    LaurentPolynomial.T_zero]

theorem overlapInverse_C (r : R) : overlapInverse k R (C r) = overlapMap k R (C r) := by
  change invert (toLaurent (C r)) = toLaurent (C r)
  rw [toLaurent_C, LaurentPolynomial.invert_C]

end Overlap

/-- Localisations followed by an isomorphism. -/
theorem isLocalization_toAlgebra {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] (M : Submonoid A) [IsLocalization M B] (e : B ≃+* C) {f : A →+* C}
    (hf : ∀ a, f a = e (algebraMap A B a)) : letI := f.toAlgebra; IsLocalization M C :=
  letI := f.toAlgebra
  IsLocalization.isLocalization_of_algEquiv M (AlgEquiv.ofRingEquiv (f := e) fun a => (hf a).symm)

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] {n : ℕ}
  (c : CoordinateSystem k R (Fin n))

/-- Coordinates of the overlap. -/
private abbrev overlapCoordinates : CoordinateSystem k R[T;T⁻¹] (Fin (n + 1)) :=
  c.line.localization (Submonoid.powers (X : R[X])) R[T;T⁻¹]

private theorem deriv_overlapMap_coord (j l : Fin (n + 1)) : (overlapCoordinates c).deriv j
    (overlapMap k R (c.line.coord l)) = if j = l then 1 else 0 :=
  (overlapCoordinates c).deriv_coord j l

private theorem deriv_overlapInverse_castSucc (j : Fin (n + 1)) (l : Fin n) :
    (overlapCoordinates c).deriv j (overlapInverse k R (c.line.coord l.castSucc)) =
      if j = l.castSucc then 1 else 0 := by
  rw [← deriv_overlapMap_coord c, c.line_coord_castSucc, overlapInverse_C]

private theorem deriv_overlapInverse_last (j : Fin (n + 1)) :
    (overlapCoordinates c).deriv j (overlapInverse k R (c.line.coord (Fin.last n))) =
      if j = Fin.last n then overlapInverse k R (-X ^ 2) else 0 := by
  rw [c.line_coord_last]
  refine (((overlapCoordinates c).deriv j).leibniz_of_mul_eq_one
    (overlapInverse_mul_overlapMap k R)).trans ?_
  rw [← c.line_coord_last, deriv_overlapMap_coord, c.line_coord_last, map_neg, map_pow]
  split_ifs <;> simp

section Modules

variable {M M' : ModuleCat.{u} (differentialOperators k R[X])}
  {N N' : ModuleCat.{u} (differentialOperators k R[T;T⁻¹])} {u : M →+ N} {v : M' →+ N'}
  (hu : IsOperatorLocalization (overlapMap k R) X u)
  (hv : IsOperatorLocalization (overlapInverse k R) X v)

include hu in
private theorem derivOperator_smul_left (j : Fin (n + 1)) (x : M) :
    (overlapCoordinates c).derivOperator j • u x = u (c.line.derivOperator j • x) := by
  rw [hu.derivOperator_smul c.line]
  simp only [deriv_overlapMap_coord c, apply_ite (mulOperator (k := k)), map_one, map_zero,
    ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

include hv in
private theorem derivOperator_castSucc_smul_right (j : Fin n) (y : M') :
    (overlapCoordinates c).derivOperator j.castSucc • v y =
      v (c.line.derivOperator j.castSucc • y) := by
  rw [hv.derivOperator_smul c.line, Fin.sum_univ_castSucc]
  simp only [deriv_overlapInverse_castSucc c, deriv_overlapInverse_last c, j.castSucc_ne_last,
    Fin.castSucc_inj, apply_ite (mulOperator (k := k)), map_one, map_zero, ite_smul, one_smul,
    zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true, if_false, add_zero]

include hv in
private theorem derivOperator_last_smul_right (y : M') :
    (overlapCoordinates c).derivOperator (Fin.last n) • v y =
      v ((mulOperator (-X ^ 2) : differentialOperators k R[X]) •
        c.line.derivOperator (Fin.last n) • y) := by
  rw [hv.derivOperator_smul c.line, Fin.sum_univ_castSucc]
  simp only [deriv_overlapInverse_castSucc c, deriv_overlapInverse_last c,
    (Fin.castSucc_ne_last _).symm, if_true, if_false, map_zero, zero_smul, Finset.sum_const_zero,
    zero_add, hv.mulOperator_smul]

variable [CharZero k] (E : N ≅ N') (hX : Function.Bijective (c.lineCoordinate.app M'))

include hv hX in
theorem bijective_of_isOperatorLocalization : Function.Bijective v := by
  have h0 (m : ℕ) : Function.Bijective fun y : M' =>
      (mulOperator (X ^ m) : differentialOperators k R[X]) • y := by
    induction m with
    | zero => simpa using! Function.bijective_id (α := M')
    | succ m ih =>
      have h1 (y : M') : (mulOperator (X ^ (m + 1)) : differentialOperators k R[X]) • y =
          (mulOperator (X ^ m) : differentialOperators k R[X]) •
            (mulOperator X : differentialOperators k R[X]) • y := by
        rw [pow_succ, map_mul, mul_smul]
      simp_rw [h1]
      exact ih.comp hX
  refine ⟨(injective_iff_map_eq_zero v).2 fun y hy => ?_, fun z => ?_⟩
  · obtain ⟨m, hm⟩ := hv.exists_eq_zero y hy
    exact (h0 m).1 (hm.trans (smul_zero _).symm)
  · obtain ⟨m, y, hy⟩ := hv.exists_eq z
    obtain ⟨y, rfl⟩ := (h0 m).2 y
    have h1 : IsUnit (overlapInverse k R (X ^ m)) := by
      rw [map_pow, overlapInverse_X]
      exact (LaurentPolynomial.isUnit_T _).pow m
    exact ⟨y, ((h1.map (mulOperator (k := k))).smul_left_cancel.1
      (hy.trans (hv.mulOperator_smul _ _))).symm⟩

variable {ρ : M →+ M'} (hρ : ∀ x, v (ρ x) = E.hom (u x))

include hu hv hX hρ

private theorem map_constantOperators_smul (P : differentialOperators k R) (x : M) :
    ρ (c.constantOperators P • x) = c.constantOperators P • ρ x := by
  have hb := (bijective_of_isOperatorLocalization c hv hX).1
  let S : Subring (differentialOperators k R) :=
    { carrier := {P | ∀ x : M, ρ (c.constantOperators P • x) = c.constantOperators P • ρ x}
      mul_mem' := fun {P P'} hP hP' x => by rw [map_mul, mul_smul, hP, hP', mul_smul]
      one_mem' := fun x => by rw [map_one, one_smul, one_smul]
      add_mem' := fun {P P'} hP hP' x => by rw [map_add, add_smul, add_smul, map_add, hP, hP']
      zero_mem' := fun x => by rw [map_zero, zero_smul, zero_smul, map_zero]
      neg_mem' := fun {P} hP x => by rw [map_neg, neg_smul, neg_smul, map_neg, hP] }
  have hS : S = ⊤ := c.subring_eq_top
    (fun r x => hb (by
      rw [hρ, c.constantOperators_mulOperator, hu.mulOperator_smul, map_smul, hv.mulOperator_smul,
        hρ, overlapInverse_C]))
    fun j x => hb (by
      rw [hρ, c.constantOperators_derivOperator, ← derivOperator_smul_left c hu, map_smul,
        ← derivOperator_castSucc_smul_right c hv, hρ])
  exact hS.ge (Subring.mem_top P) x

private theorem mulOperator_smul_map (x : M) : (mulOperator X : differentialOperators k R[X]) •
    ρ ((mulOperator X : differentialOperators k R[X]) • x) = ρ x := by
  refine (bijective_of_isOperatorLocalization c hv hX).1 ?_
  rw [hv.mulOperator_smul, hρ, hρ, hu.mulOperator_smul, map_smul, smul_smul, ← map_mul,
    overlapInverse_mul_overlapMap, map_one, one_smul]

private theorem map_derivOperator_last_smul (x : M) : ρ (c.line.derivOperator (Fin.last n) • x) =
    (mulOperator (-X ^ 2) : differentialOperators k R[X]) •
      c.line.derivOperator (Fin.last n) • ρ x := by
  refine (bijective_of_isOperatorLocalization c hv hX).1 ?_
  rw [hρ, ← derivOperator_smul_left c hu, map_smul, ← hρ, derivOperator_last_smul_right c hv]

private theorem exists_pow_smul_map_eq (y : M') :
    ∃ (i : ℕ) (x : M), (mulOperator (X ^ i) : differentialOperators k R[X]) • ρ x = y := by
  obtain ⟨i, x, hx⟩ := hu.exists_eq (E.inv (v y))
  refine ⟨i, x, (bijective_of_isOperatorLocalization c hv hX).1 ?_⟩
  rw [hv.mulOperator_smul, hρ, ← hx, map_smul, smul_smul, ← map_mul, map_pow, map_pow, ← mul_pow,
    overlapInverse_mul_overlapMap, one_pow, map_one, one_smul]
  exact E.toLinearEquiv.apply_symm_apply _

omit hρ in
private theorem exists_isLocalized_map : ∃ ρ : c.baseModule.obj M ⟶ c.baseModule.obj M',
    c.IsLocalized ρ ∧ ∀ x : M, v (ρ x) = E.hom (u x) := by
  let w := AddEquiv.ofBijective v (bijective_of_isOperatorLocalization c hv hX)
  let ρ₀ : M →+ M' := w.symm.toAddMonoidHom.comp (E.hom.hom.toAddMonoidHom.comp u)
  have hρ (x : M) : v (ρ₀ x) = E.hom (u x) := w.apply_symm_apply _
  refine ⟨ModuleCat.ofHom (X := c.baseModule.obj M) (Y := c.baseModule.obj M')
    { toFun := ρ₀
      map_add' := ρ₀.map_add
      map_smul' := map_constantOperators_smul c hu hv E hX hρ }, ⟨hX, ?_, ?_, fun x hx => ?_,
        exists_pow_smul_map_eq c hu hv E hX hρ⟩, hρ⟩
  · ext x
    exact mulOperator_smul_map c hu hv E hX hρ x
  · ext x
    refine (map_derivOperator_last_smul c hu hv E hX hρ x).trans ?_
    rw [map_neg, map_pow, pow_two, neg_smul, mul_smul]
    rfl
  · refine hu.exists_eq_zero x (E.toLinearEquiv.injective ?_)
    refine (hρ x).symm.trans ((congrArg v hx).trans ?_)
    exact (map_zero v).trans (map_zero E.toLinearEquiv).symm

end Modules

variable [CharZero k] [Algebra.Smooth k R] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **Complexes that vanish at infinity** are localised at the coordinate in the other chart. -/
theorem exists_isLocalized {K K' : DerivedCategory (ModuleCat.{u} (differentialOperators k R[X]))}
    (e : (derivedPullback (overlapMap k R)).obj K ≅ (derivedPullback (overlapInverse k R)).obj K')
    (h : IsZero ((derivedPullback ((aeval (0 : R)).restrictScalars k : R[X] →ₐ[k] R)).obj K'))
    (i : ℤ) : ∃ ρ : c.baseModule.obj ((homologyFunctor _ i).obj K) ⟶
        c.baseModule.obj ((homologyFunctor _ i).obj K'), c.IsLocalized ρ ∧
      ∀ (f : K ⟶ K) (f' : K' ⟶ K'),
        (derivedPullback _).map f ≫ e.hom = e.hom ≫ (derivedPullback _).map f' →
          c.baseModule.map ((homologyFunctor _ i).map f) ≫ ρ =
            ρ ≫ c.baseModule.map ((homologyFunctor _ i).map f') := by
  obtain ⟨u, hu, hu'⟩ := exists_isOperatorLocalization (overlapMap k R) (X : R[X])
    (isLocalization_toAlgebra (B := R[T;T⁻¹]) _ (RingEquiv.refl _) fun a => rfl) i
  obtain ⟨v, hv, hv'⟩ := exists_isOperatorLocalization (overlapInverse k R) (X : R[X])
    (isLocalization_toAlgebra (B := R[T;T⁻¹]) _ invert.toRingEquiv fun a => rfl) i
  have hX : Function.Bijective (c.lineCoordinate.app ((homologyFunctor _ i).obj K')) :=
    bijective_smul_of_isZero _ (monic_X.mem_nonZeroDivisors)
      (fun b => by simp [X_dvd_iff, coeff_zero_eq_aeval_zero]) (fun r => ⟨C r, by simp⟩) h i
  let E := (homologyFunctor _ i).mapIso e
  obtain ⟨ρ, hρ, h1⟩ := exists_isLocalized_map c (hu' K) (hv' K') E hX
  refine ⟨ρ, hρ, fun f f' hf => ?_⟩
  ext x
  refine (bijective_of_isOperatorLocalization c (hv' K') hX).1 ?_
  refine (h1 _).trans ((congrArg E.hom (hu K K f x)).trans ?_)
  refine (congrArg (fun g => g.hom (u K x)) ((CommSq.mk hf).map (homologyFunctor _ i)).w).trans ?_
  exact (congrArg ((homologyFunctor _ i).map ((derivedPullback _).map f')) (h1 x).symm).trans
    (hv K' K' f' (ρ x)).symm

end SatakeTheory.Transforms

end
