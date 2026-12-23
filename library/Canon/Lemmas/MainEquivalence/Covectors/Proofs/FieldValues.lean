import Canon.Lemmas.MainEquivalence.Covectors.Proofs.HalfTwistedCharts
import Canon.Lemmas.MainEquivalence.Covectors.Subfields

/-!
# Points of the characteristic variety with values in fields

A point of the characteristic variety of a half-twisted crystal on a chart whose coordinates lie in
a field comes from a covector over this field, even if the algebra that acts does not. If covectors
of the crystal kill the derivations of their fields, then the canonical form vanishes on the
characteristic variety.

## Main results

* `SatakeTheory.MainEquivalence.exists_isCovectorOf_of_field`: coordinates in a smaller field.
* `SatakeTheory.MainEquivalence.sum_derivation_eq_zero`: the canonical form.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsStatement
open AlgebraicGeometry ClassicalLanglands TensorProduct
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {C : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve C.hom]
  {L : StackLine (bunStack C ((Spec (.of H)).asOver (Spec (.of k))))} {A : Type u} [CommRing A]
  [Algebra k A] [IsNoetherianRing A] {N : StableHomotopy (isStableCategory_halfTwisted L)}
  (α : A →ₐ[k] End ((ofHalfTwisted L).obj N)) {P : SquareRootPoint L}
  (hP : IsField ((squareRootGerbe L).p.obj P)) {w : (squareRootGerbe L).obj}
  [Algebra.Smooth k ((squareRootGerbe L).p.obj w)]
  (hw : (squareRootGerbe L).HasInfinitesimalLifting w) {n : ℕ}
  (c : CoordinateSystem k ((squareRootGerbe L).p.obj w) (Fin n)) (g : w ⟶ P)

include hP hw in
/-- **The points of the characteristic variety over a larger field** whose coordinates lie in the
field of a point come from covectors at this point. -/
theorem exists_isCovectorOf_of_field {K : Type u} [Field K] [Algebra k K]
    (f : (squareRootGerbe L).p.obj P →ₐ[k] K) (χ : A →ₐ[k] K) {i : ℤ}
    {η : Fin n → (squareRootGerbe L).p.obj P}
    (hη : c.IsCharacteristic (chartAction α w i) (Algebra.TensorProduct.productMap χ
      (f.comp ((squareRootGerbe L).p.map g).hom)).toRingHom fun l => f (η l)) :
    ∃ ξ : Covector P.point, (rootCovector ξ).coordinates c g = η ∧ IsCovectorOf α ξ := by
  obtain ⟨y, u, e, hu⟩ := (squareRootGerbe L).exists_lift_iso P (S := .of k K)
    (CommAlgCat.ofHom f)
  have hy : IsField ((squareRootGerbe L).p.obj y) :=
    (CommAlgCat.algEquivOfIso e).toRingEquiv.symm.toMulEquiv.isField (Field.toIsField K)
  have : IsDomain ((squareRootGerbe L).p.obj y) := hy.isDomain
  have hinj : Function.Injective ((squareRootGerbe L).p.map u).hom :=
    let := hP.toField
    ((squareRootGerbe L).p.map u).hom.toRingHom.injective
  have hl : IsLocalRing ((bunStack C ((Spec (.of H)).asOver (Spec (.of k)))).p.obj P.point) :=
    let := hP.toField
    inferInstanceAs (IsLocalRing ((squareRootGerbe L).p.obj P))
  have hue (a) : e.hom.hom (f a) = ((squareRootGerbe L).p.map u).hom a :=
    (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hu) a).symm
  have h₂ : e.hom.hom.comp (Algebra.TensorProduct.productMap χ
      (f.comp ((squareRootGerbe L).p.map g).hom)) = Algebra.TensorProduct.productMap
        (e.hom.hom.comp χ) ((squareRootGerbe L).p.map (g ≫ u)).hom := by
    ext a
    · simp
    · simpa [hue] using (DFunLike.congr_fun
        (congrArg CommAlgCat.Hom.hom ((squareRootGerbe L).p.map_comp g u)) a).symm
  obtain ⟨ξ', hξ', h'⟩ := exists_isCovectorOf α hy hw c (g ≫ u) (i := i)
    (η := fun l => e.hom.hom (f (η l))) (by rw [← h₂]; exact hη.comp_ringHom e.hom.hom.toRingHom)
  obtain ⟨Ξ, hΞ⟩ := Covector.exists_isMap_of_coordinates c hw (exists_gerbeCoproduct L w) hinj
    (rootCovector ξ') (η := η) fun l => (congrFun hξ' l).trans (hue _)
  obtain ⟨ξ, rfl⟩ := (bijective_rootCovector (P := P) (isUnit_iff_ne_zero.2 two_ne_zero)).2 Ξ
  have h₃ : (rootCovector ξ).coordinates c g = η := funext fun l => hinj <|
    (hΞ.coordinates c g l).symm.trans ((congrFun hξ' l).trans (hue _))
  refine ⟨ξ, h₃, (isCovectorOf_iff α hP hw c g ξ).2 ⟨K, _, _, f, χ, i, ?_⟩⟩
  rw [h₃]
  exact hη

include hw in
/-- **The canonical form vanishes on the characteristic variety** if covectors of the crystal kill
the derivations of their fields. -/
theorem sum_derivation_eq_zero
    (hα : ∀ (E : BunPoint C ((Spec (.of H)).asOver (Spec (.of k)))) (_ : IsField E.algebra)
      (ξ : Covector (X := bunStack C ((Spec (.of H)).asOver (Spec (.of k)))) E),
      IsCovectorOf α ξ → ∀ D, ξ.toFun (𝟙 E) D = 0) (i : ℤ) {F : Type u} [Field F] [Algebra k F]
    (q : A ⊗[k] (squareRootGerbe L).p.obj w →ₐ[k] F) {η : Fin n → F}
    (hη : c.IsCharacteristic (chartAction α w i) q.toRingHom η) (δ : Derivation k F F) :
    ∑ l, η l * δ (q (1 ⊗ₜ c.coord l)) = 0 := by
  obtain ⟨y, g, e, hg⟩ := (squareRootGerbe L).exists_lift_iso w (S := .of k F)
    (CommAlgCat.ofHom (q.comp Algebra.TensorProduct.includeRight))
  let e' := CommAlgCat.algEquivOfIso e
  have hy : IsField ((squareRootGerbe L).p.obj y) :=
    e'.toRingEquiv.symm.toMulEquiv.isField (Field.toIsField F)
  have hg' (a) : ((squareRootGerbe L).p.map g).hom a = e' (q (1 ⊗ₜ a)) :=
    DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hg) a
  have hq : Algebra.TensorProduct.productMap (q.comp Algebra.TensorProduct.includeLeft)
      ((e'.symm : _ →ₐ[k] F).comp ((squareRootGerbe L).p.map g).hom) = q :=
    Algebra.TensorProduct.ext (Algebra.TensorProduct.productMap_left _ _)
      ((Algebra.TensorProduct.productMap_right _ _).trans (AlgHom.ext fun a ↦
        (congrArg e'.symm (hg' a)).trans (e'.symm_apply_apply _)))
  obtain ⟨ξ, hξ, h⟩ := exists_isCovectorOf_of_field α hy hw c g (e'.symm : _ →ₐ[k] F)
    (q.comp Algebra.TensorProduct.includeLeft) (i := i) (η := fun l ↦ e' (η l)) (by
      rw [hq]
      simpa using hη)
  let D : tangentVectors ((bunStack C ((Spec (.of H)).asOver (Spec (.of k)))).p.map
      (𝟙 y.point)).hom := ⟨e'.toLinearMap ∘ₗ (δ : F →ₗ[k] F) ∘ₗ e'.symm.toLinearMap, fun a b ↦ by
        refine (congrArg e' ((congrArg δ (map_mul e'.symm a b)).trans (δ.leibniz _ _))).trans ?_
        rw [map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul]
        exact congrArg₂ (· + ·) (congrArg (· * _) (e'.apply_symm_apply a))
          (congrArg (· * _) (e'.apply_symm_apply b))⟩
  let E : tangentVectors ((squareRootGerbe L).p.map g).hom :=
    ⟨_, comp_mem_tangentVectors g.point (𝟙 y.point) D.2⟩
  have h₀ : (rootCovector ξ).toFun g E = 0 := (ξ.toFun_eq (m := g.point) (p := 𝟙 _)
    (Category.comp_id _) fun a ↦ rfl).trans (hα y.point hy ξ h D)
  rw [c.eq_sum_tangentVector _ E, map_sum] at h₀
  refine e'.injective ((map_sum e' _ _).trans
    ((Finset.sum_congr rfl fun l _ ↦ ?_).trans (h₀.trans (map_zero e').symm)))
  rw [map_smul, smul_eq_mul, mul_comm, map_mul]
  refine congrArg₂ (· * ·) ?_ (congrFun hξ l).symm
  exact congrArg e' (congrArg δ ((congrArg e'.symm (hg' _)).trans (e'.symm_apply_apply _)).symm)

end SatakeTheory.MainEquivalence
