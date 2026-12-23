import Canon.Lemmas.Soergel.RightFreeTensor
import Canon.Lemmas.Soergel.PolynomialAction
import Mathlib.RingTheory.FiniteType
import Mathlib.LinearAlgebra.Finsupp.Pi

/-!
# Complexes of graded bimodules with finite bases on the right

A complex of graded bimodules has a basis indexed by `J` on the right when its carrier is `R^J`,
the right multiplication by a variable being the multiplication of all coordinates.  Twisted
direct sums, grading shifts, the model `Bfun` and tensor products keep the property, and a map of
right modules between two such complexes with bases of the same size is bijective as soon as it
is surjective.

## Main definitions

* `Soergel.BimoduleComplex.HasRightBasis M J`: the predicate.

## Main results

* `Soergel.BimoduleComplex.HasRightBasis.tensor`: bases of the factors give one of the product.
* `Soergel.BimoduleComplex.HasRightBasis.bijective_of_surjective`: the rank argument.
* `Soergel.BimoduleComplex.HasRightBasis.rightFree`: such a complex is free on the right.
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {M N : BimoduleComplex k n} {J J' : Type}

/-- The carrier of `M` is `R^J`, the right multiplications by the variables being the
multiplications of all coordinates. -/
def HasRightBasis (M : BimoduleComplex k n) (J : Type) : Prop :=
  ∃ e : M.carrier ≃ₗ[k] (J → MvPolynomial (Fin n) k),
    ∀ p m j, e (M.xr p m) j = MvPolynomial.X p * e m j

namespace HasRightBasis

/-- Coordinates of a basis turn the right action of a polynomial into multiplication. -/
theorem apply_ract {e : M.carrier ≃ₗ[k] (J → MvPolynomial (Fin n) k)}
    (he : ∀ p m j, e (M.xr p m) j = MvPolynomial.X p * e m j) (f : MvPolynomial (Fin n) k)
    (m : M.carrier) (j : J) : e (ract M f m) j = f * e m j := by
  induction f using MvPolynomial.induction_on generalizing m with
  | C a => rw [ract_C, map_smul, Pi.smul_apply, MvPolynomial.smul_eq_C_mul]
  | add p q hp hq => rw [map_add, LinearMap.add_apply, map_add, Pi.add_apply, hp, hq, add_mul]
  | mul_X p i hp => rw [ract_mul_X, hp, he, mul_assoc]

/-- A basis can be indexed by any type of the same size. -/
theorem congr (h : HasRightBasis M J) (σ : J ≃ J') : HasRightBasis M J' := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.trans (LinearEquiv.funCongrLeft k (MvPolynomial (Fin n) k) σ.symm), fun p m j => ?_⟩
  exact he p m (σ.symm j)

/-- The two bases of the terms of a twisted direct sum form a basis of it. -/
theorem twist (hM : HasRightBasis M J) (hN : HasRightBasis N J') (φ : TwistMap M N) :
    HasRightBasis (BimoduleComplex.twist M N φ) (J ⊕ J') := by
  obtain ⟨e, he⟩ := hM
  obtain ⟨e', he'⟩ := hN
  refine ⟨(e.prodCongr e').trans
    (LinearEquiv.sumArrowLequivProdArrow J J' k (MvPolynomial (Fin n) k)).symm, fun p m j => ?_⟩
  obtain ⟨x, y⟩ := m
  cases j with
  | inl j => exact he p x j
  | inr j => exact he' p y j

/-- A basis of a complex is one of its grading shifts. -/
theorem shift (h : HasRightBasis M J) (a b : ℤ) :
    HasRightBasis (BimoduleComplex.shift a b M) J := h

/-- Two copies of a basis form a basis of the model of the tensor product with `B`. -/
theorem Bfun (h : HasRightBasis M J) (i j : Fin n) :
    HasRightBasis (BimoduleComplex.Bfun i j M) (J ⊕ J) := by
  obtain ⟨e, he⟩ := h
  refine ⟨(e.prodCongr e).trans
    (LinearEquiv.sumArrowLequivProdArrow J J k (MvPolynomial (Fin n) k)).symm, fun p m l => ?_⟩
  obtain ⟨x, y⟩ := m
  cases l with
  | inl l => exact he p x l
  | inr l => exact he p y l

section Tensor

variable [Fintype J] [DecidableEq J]
  (e : M.carrier ≃ₗ[k] (J → MvPolynomial (Fin n) k))
  (he : ∀ p m j, e (M.xr p m) j = MvPolynomial.X p * e m j)

variable (N) in
include he in
/-- With a basis of `M` the tensor product `M ⊗ N` is a sum of copies of `N`, compatibly with
the right multiplications. -/
theorem exists_tensor_coordinates : ∃ E : (M.tensor N).carrier ≃ₗ[k] (J → N.carrier),
    ∀ p t j, E ((M.tensor N).xr p t) j = N.xr p (E t j) := by
  let f : M.carrier →ₗ[k] N.carrier →ₗ[k] (J → N.carrier) :=
    LinearMap.mk₂ k (fun m x j => lact N (e m j) x)
      (fun m m' x => by funext j; simp)
      (fun c m x => by funext j; simp)
      (fun m x x' => by funext j; simp)
      (fun c m x => by funext j; simp)
  have hf : ∀ i m x, f (M.xr i m) x = f m (N.xl i x) := fun i m x => by
    funext j
    change lact N (e (M.xr i m) j) x = lact N (e m j) (N.xl i x)
    rw [he, mul_comm, lact_mul_X]
  let b : J → M.carrier := fun j => e.symm (Pi.single j 1)
  let G : (J → N.carrier) →ₗ[k] (M.tensor N).carrier :=
    ∑ j, tmulₗ M N (b j) ∘ₗ LinearMap.proj j
  have hG : ∀ g, G g = ∑ j, tmul M N (b j) (g j) := fun g => by
    simp only [G, LinearMap.sum_apply]
    rfl
  have hb : ∀ m, m = ∑ j, ract M (e m j) (b j) := fun m => by
    apply e.injective
    funext l
    simp [b, apply_ract he, map_sum, Finset.sum_apply, Pi.single_apply]
  have h1 : ∀ t, G (tensorLift M N f hf t) = t := fun t => by
    induction t using tensor_induction with
    | tmul m x =>
      rw [tensorLift_tmul, hG]
      change ∑ j, tmul M N (b j) (lact N (e m j) x) = _
      conv_rhs => rw [hb m]
      simp only [← ract_tmul]
      exact (map_sum ((tmulₗ M N).flip x) _ Finset.univ).symm
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have h2 : ∀ g, tensorLift M N f hf (G g) = g := fun g => by
    rw [hG, map_sum]
    funext l
    rw [Finset.sum_apply]
    simp only [tensorLift_tmul]
    change ∑ j, lact N (e (b j) l) (g j) = g l
    rw [Finset.sum_eq_single l]
    · simp [b]
    · intro j _ hjl
      simp [b, Pi.single_eq_of_ne' hjl]
    · simp
  refine ⟨LinearEquiv.ofLinearMap (tensorLift M N f hf) G (LinearMap.ext h2) (LinearMap.ext h1),
    fun p t j => ?_⟩
  change tensorLift M N f hf ((M.tensor N).xr p t) j = N.xr p (tensorLift M N f hf t j)
  induction t using tensor_induction with
  | tmul m x =>
    rw [tensor_xr_tmul, tensorLift_tmul, tensorLift_tmul]
    exact lact_xr N (e m j) p x
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

end Tensor

/-- The products of two bases form a basis of the tensor product. -/
theorem tensor [Fintype J] (hM : HasRightBasis M J) (hN : HasRightBasis N J') :
    HasRightBasis (M.tensor N) (J × J') := by
  classical
  obtain ⟨e, he⟩ := hM
  obtain ⟨e', he'⟩ := hN
  obtain ⟨E, hE⟩ := exists_tensor_coordinates N e he
  refine ⟨(E.trans (LinearEquiv.piCongrRight fun _ => e')).trans
    (LinearEquiv.curry k (MvPolynomial (Fin n) k) J J').symm, fun p t q => ?_⟩
  change e' (E ((M.tensor N).xr p t) q.1) q.2 = MvPolynomial.X p * e' (E t q.1) q.2
  rw [hE, he']

/-- A surjective map of right modules between complexes with bases of the same size is
bijective. -/
theorem bijective_of_surjective [Fintype J] [Fintype J'] (hM : HasRightBasis M J)
    (hN : HasRightBasis N J') (hcard : Fintype.card J = Fintype.card J')
    {f : M.carrier →ₗ[k] N.carrier} (hxr : ∀ p m, f (M.xr p m) = N.xr p (f m))
    (hs : Function.Surjective f) : Function.Bijective f := by
  obtain ⟨e, he⟩ := hM
  obtain ⟨e', he'⟩ := hN
  let σ : J ≃ J' := Fintype.equivOfCardEq hcard
  let F : (J → MvPolynomial (Fin n) k) →ₗ[MvPolynomial (Fin n) k]
      (J → MvPolynomial (Fin n) k) :=
    { toFun := fun g j => e' (f (e.symm g)) (σ j)
      map_add' := fun g g' => by funext j; simp
      map_smul' := fun r g => by
        funext j
        have h : e.symm (r • g) = ract M r (e.symm g) := by
          apply e.injective
          funext l
          rw [LinearEquiv.apply_symm_apply, apply_ract he, LinearEquiv.apply_symm_apply,
            Pi.smul_apply, smul_eq_mul]
        rw [h, comp_ract M N f hxr, RingHom.id_apply, Pi.smul_apply, apply_ract he',
          smul_eq_mul] }
  have hF : Function.Surjective F := fun g => by
    obtain ⟨m, hm⟩ := hs (e'.symm fun l => g (σ.symm l))
    refine ⟨e m, funext fun j => ?_⟩
    change e' (f (e.symm (e m))) (σ j) = g j
    rw [e.symm_apply_apply, hm, e'.apply_symm_apply, σ.symm_apply_apply]
  refine ⟨fun m m' h => e.injective ?_, hs⟩
  refine OrzechProperty.injective_of_surjective_endomorphism F hF (funext fun j => ?_)
  change e' (f (e.symm (e m))) (σ j) = e' (f (e.symm (e m'))) (σ j)
  rw [e.symm_apply_apply, e.symm_apply_apply, h]

/-- A complex with a finite basis on the right is free on the right. -/
theorem rightFree [Fintype J] (h : HasRightBasis M J) : M.RightFree := by
  classical
  obtain ⟨e, he⟩ := h
  let c₁ : (J → MvPolynomial (Fin n) k) →ₗ[k] ((Fin n →₀ ℕ) →₀ J → k) :=
    ∑ j, Finsupp.mapRange.linearMap (LinearMap.single k (fun _ : J => k) j) ∘ₗ
      (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap ∘ₗ LinearMap.proj j
  let c₂ : ((Fin n →₀ ℕ) →₀ J → k) →ₗ[k] (J → MvPolynomial (Fin n) k) :=
    LinearMap.pi fun j => (AddMonoidAlgebra.coeffLinearEquiv k).symm.toLinearMap ∘ₗ
      Finsupp.mapRange.linearMap (LinearMap.proj j)
  have hc : ∀ g α l, c₁ g α l = AddMonoidAlgebra.coeffLinearEquiv k (g l) α := fun g α l => by
    simp [c₁, LinearMap.sum_apply, Finsupp.finsetSum_apply, Finset.sum_apply, Pi.single_apply]
  have h1 : c₁ ∘ₗ c₂ = LinearMap.id := by
    refine LinearMap.ext fun g => Finsupp.ext fun α => funext fun l => ?_
    simp [hc, c₂]
  have h2 : c₂ ∘ₗ c₁ = LinearMap.id := by
    refine LinearMap.ext fun g => funext fun l =>
      (AddMonoidAlgebra.coeffLinearEquiv k).injective (Finsupp.ext fun α => ?_)
    simp [hc, c₂]
  let c : (J → MvPolynomial (Fin n) k) ≃ₗ[k] ((Fin n →₀ ℕ) →₀ J → k) :=
    LinearEquiv.ofLinearMap c₁ c₂ h1 h2
  refine ⟨J → k, inferInstance, inferInstance, e.trans c, fun q x => ?_⟩
  have hcol : e (M.xr q x) = fun l => MvPolynomial.X q * e x l := funext (he q x)
  change c₁ (e (M.xr q x)) = Finsupp.mapDomain _ (c₁ (e x))
  rw [hcol]
  simp only [c₁, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearEquiv.coe_coe, Finsupp.mapRange.linearMap_apply, coeffLinearEquiv_X_mul,
    Finsupp.mapDomain_finsetSum]
  exact Finset.sum_congr rfl fun j _ => (Finsupp.mapDomain_mapRange _ _ _ (map_zero _)
    (map_add _)).symm

end HasRightBasis

end BimoduleComplex

end Soergel
