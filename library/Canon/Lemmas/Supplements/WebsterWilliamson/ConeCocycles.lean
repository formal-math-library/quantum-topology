import Canon.Lemmas.Supplements.EtaleCohomology.TorsionDescent
import Canon.Lemmas.Supplements.WebsterWilliamson.ConeStalks

/-!
# Torsion cocycles near the zeros of a function

Let the zeros of the function `c` on the space of a quotient stack look like a cone. Near a point
where the coordinates vanish, all torsion cocycles on the open part where `c` is invertible come, up
to coboundaries, from the complement of the zeros of the polynomial of the cone. Only coboundaries
become coboundaries.

## Main results

* `Supplements.WebsterWilliamson.ConeModel.isTorsionBoundary_of_map`
* `Supplements.WebsterWilliamson.ConeModel.exists_isTorsionBoundary_sub`
-/

open CategoryTheory WebsterWilliamson QuotientStack StatementNotions StatementNotions.EtaleCohomology
  Supplements.EtaleCohomology ComparisonTheorems.GeometricCanonicalBasis
open scoped TensorProduct

namespace Supplements.WebsterWilliamson.ConeModel

variable {k : Type} [Field k] {S : QuotientStack k} {c : SemiInvariant S} (M : ConeModel c)
  {H : CommAlgCat.{0} k} [Algebra.Smooth k H]
  (hH : (S.group ⋙ forget GrpCat).CorepresentableBy H) {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] [IsAlgClosed F] (J : UnitsResolution.{0, 0} k) {N : ℕ}
  (hN : (N : F) ≠ 0) {R : Type} [CommRing R] [Algebra k R] [Algebra F R] [IsScalarTower k F R]
  [Algebra.FiniteType F R] {x : S.Points R} (hx : IsSmooth x) (hax : IsUnit (M.a R x))
  {ε : R →ₐ[F] F} (hε : ∀ i, ε (M.z R x i) = 0) {B : Type} [CommRing B] [Algebra k B] [Algebra R B]
  [IsScalarTower k R B] [IsLocalization.Away (c.value x) B] {φ : M.complement F →ₐ[k] B}
  (hφ : ∀ r : F, φ (algebraMap F _ r) = algebraMap R B (algebraMap F R r))
  (hφ' : ∀ i, φ (algebraMap (MvPolynomial M.ι F) _ (.X i)) = algebraMap R B (M.z R x i)) {n : ℕ}

include hH hN hx hax hε hφ hφ'

/-- A strict localisation at a value where the coordinates vanish, and the cohomology of its part
where `c` is invertible. -/
theorem exists_isTorsionEquiv_includeLeft : ∃ (T : Type) (_ : CommRing T) (_ : Algebra R T)
    (ε' : T →+* F), ObjectProperty.ind.{0} (etaleAlgebras R) (.of R T) ∧
      ε'.comp (algebraMap R T) = ε ∧
        J.IsTorsionEquiv N ((Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[R] T).comp φ) := by
  let : Algebra R F := ε.toRingHom.toAlgebra
  obtain ⟨T, _, _, _, _, hT, _⟩ := exists_isStrictLocalization_isLocalHom R F
  have := hT.isLocalRing
  have := hT.hasEtaleSections
  have := weaklyEtale_of_ind_etaleAlgebras hT.ind_etaleAlgebras
  refine ⟨T, inferInstance, inferInstance, algebraMap T F, hT.ind_etaleAlgebras,
    (IsScalarTower.algebraMap_eq R T F).symm, ?_⟩
  let : Algebra F T := ((algebraMap R T).comp (algebraMap F R)).toAlgebra
  have : IsScalarTower F R T := .of_algebraMap_eq' rfl
  let ε' : T →ₐ[F] F := { algebraMap T F with
    commutes' := fun r ↦ (congr_arg (algebraMap T F) rfl).trans
      ((IsScalarTower.algebraMap_apply R T F _).symm.trans (ε.commutes r)) }
  have : IsLocalHom ε' := ⟨fun t ht ↦ isUnit_of_map_unit (algebraMap T F) t ht⟩
  let := Algebra.TensorProduct.rightAlgebra (R := R) (A := B) (B := T)
  let T' := B ⊗[R] T
  have : IsLocalization.Away (algebraMap R T (c.value x)) T' := inferInstance
  let : Algebra F T' := ((algebraMap T T').comp (algebraMap F T)).toAlgebra
  have : IsScalarTower F T T' := .of_algebraMap_eq' rfl
  have hT' (r : R) : algebraMap T T' (algebraMap R T r) = algebraMap R B r ⊗ₜ 1 :=
    (Algebra.TensorProduct.tmul_one_eq_one_tmul r).symm
  have : IsScalarTower k F T' := .of_algebraMap_eq fun r ↦ by
    refine .trans ?_ (hT' _).symm
    rw [← IsScalarTower.algebraMap_apply k F R, ← IsScalarTower.algebraMap_apply k R B]
    rfl
  let φ' : M.complement F →ₐ[F] T' :=
    { (Algebra.TensorProduct.includeLeft : B →ₐ[k] T').comp φ with
      commutes' := fun r ↦ (congr_arg (· ⊗ₜ 1) (hφ r)).trans (hT' _).symm }
  exact FlasqueComplex.isTorsionEquiv_restrictScalars_iff.1
    (M.isTorsionEquiv hH (J.restrictScalars F) hN hx hax (ε := ε')
      (fun i ↦ (IsScalarTower.algebraMap_apply R T F _).symm.trans (hε i)) (φ := φ')
      fun i ↦ (congr_arg (· ⊗ₜ 1) (hφ' i)).trans (hT' _).symm)

/-- A torsion cocycle of the complement of the cone is a coboundary, if it is one on the part where
`c` is invertible. -/
theorem isTorsionBoundary_of_map {w : J.obj n (M.complement F)} (hw : N • w = 0)
    (hw' : J.d n _ w = 0) (h : J.IsTorsionBoundary N n (J.map n φ w)) :
    J.IsTorsionBoundary N n w := by
  obtain ⟨T, _, _, -, -, -, hT⟩ := M.exists_isTorsionEquiv_includeLeft hH J hN hx hax hε hφ hφ'
  refine hT.injective n w hw hw' ?_
  rw [J.map_comp]
  exact h.map _

/-- A torsion cocycle on the part where `c` is invertible comes, up to a coboundary on an étale
neighbourhood, from the complement of the cone. -/
theorem exists_isTorsionBoundary_sub {s : J.obj n B} (hs : N • s = 0) (hs' : J.d n _ s = 0) :
    ∃ w, N • w = 0 ∧ J.d n _ w = 0 ∧ ∃ (W : Type) (_ : CommRing W) (_ : Algebra R W) (v : W →+* F),
      Algebra.Etale R W ∧ v.comp (algebraMap R W) = ε ∧ J.IsTorsionBoundary N n
        (J.map n (Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[R] W) (s - J.map n φ w)) := by
  obtain ⟨T, _, _, ε', hT, hε', hT'⟩ :=
    M.exists_isTorsionEquiv_includeLeft hH J hN hx hax hε hφ hφ'
  let i : B →ₐ[k] B ⊗[R] T := Algebra.TensorProduct.includeLeft
  obtain ⟨w, hw, hw', h⟩ := hT'.surjective n (J.map n i s) (by rw [← map_nsmul, hs, map_zero])
    (by rw [J.d_map, hs', map_zero])
  rw [J.map_comp, ← map_sub] at h
  obtain ⟨W, f, hW, h⟩ := exists_isTorsionBoundary_includeLeft hT J.toFlasqueComplex
    (by rw [smul_sub, hs, ← map_nsmul, hw, map_zero, sub_zero]) h
  exact ⟨w, hw, hw', W, inferInstance, inferInstance, ε'.comp f, hW,
    hε' ▸ RingHom.ext fun r ↦ congr_arg ε' (f.commutes r), h⟩

end Supplements.WebsterWilliamson.ConeModel
