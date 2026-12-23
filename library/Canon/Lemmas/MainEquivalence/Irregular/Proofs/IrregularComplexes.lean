/-
Irregular complexes on a space with an action have no Whittaker coefficients.
-/
import Canon.Lemmas.MainEquivalence.AffineImages.Proofs.DirectImageDegrees
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.CoefficientMaps
import Canon.Lemmas.MainEquivalence.Irregular.ActionFamilies
import Canon.Lemmas.MainEquivalence.Irregular.IrregularQuotients
import Canon.Lemmas.MainEquivalence.Irregular.KilledComplexes
import Canon.Lemmas.MainEquivalence.Irregular.KilledQuotients
import Canon.Lemmas.MainEquivalence.Irregular.Proofs.SliceDirectImage

/-!
# Whittaker coefficients of irregular complexes

A reductive group acts on a smooth affine variety. Let the homology of a complex of modules over the
differential operators be integrable and irregular. Then its Whittaker coefficients are zero: these
are the inverse images along the action of a unipotent group, twisted by a nondegenerate character
and integrated over the group.

Indeed the lowering vectors are not injective on the homology. On the elements on which one of them
is locally nilpotent, the derivative of the twisted inverse image in its direction is bijective.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.isZero_directImage_of_forall_injective`: twisted integrals.
* `HopfAlgebra.TriangularFrame.isZero_directImage`: Whittaker coefficients.
-/

noncomputable section

universe u

open scoped TensorProduct
open CategoryTheory Limits RootPairing DerivedGeometry DerivedGeometry.SmoothCrystals
open SatakeTheory.CoarseFunctor HopfAlgebra
open HopfAlgebra.PointDerivation (leftInvariant)

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {R R₀ B : Type u} [CommRing R] [Algebra k R] [Algebra.Smooth k R] [CommRing R₀] [Algebra k R₀]
  [Algebra.Smooth k R₀] [CommRing B] [Algebra k B]

/-- Inverse images of modules along flat maps, twisted by an exponential, lie in one degree. -/
theorem isLE_exponentialTwist_derivedPullback {a : R →ₐ[k] B} (ha : a.toRingHom.Flat) (ψ : B)
    (L : ModuleCat.{u} (differentialOperators k R)) : ((exponentialTwist ψ).obj
      ((derivedPullback a).obj ((DerivedCategory.singleFunctor _ 0).obj L))).IsLE 0 := by
  let _ : Algebra R B := a.toRingHom.toAlgebra
  have : IsScalarTower k R B := .of_algebraMap_eq fun c => (a.commutes c).symm
  have : Module.Flat R B := ha
  obtain ⟨_, _⟩ := preservesFiniteLimits_colimits_inverseImage (k := k) (R := R) (S := B)
  obtain ⟨e⟩ := IsDerivedInverseImage.nonempty_iso_mapDerivedCategory
    (isInverseImageAlong_derivedPullback a)
  let I := inverseImage k R B
  let T : ModuleCat.{u} (differentialOperators k B) ⥤ ModuleCat.{u} (differentialOperators k B) :=
    ModuleCat.restrictScalars (expTwist (k := k) ψ).toRingEquiv.toRingHom
  exact DerivedCategory.TStructure.t.isLE_of_iso (X := (DerivedCategory.singleFunctor _ 0).obj
    (T.obj (I.obj L))) (T.mapDerivedCategory.mapIso (e.app _ ≪≫
      (I.mapDerivedCategorySingleFunctor 0).app L) ≪≫
        (T.mapDerivedCategorySingleFunctor 0).app _).symm 0

/-- **Twisted integrals along affine spaces vanish** on a complex if on each quotient of its
homology that is not zero one of some locally nilpotent fields is not injective. The fields lift to
locally nilpotent fields along the affine spaces under which the exponential is not invariant. It is
enough to consider the quotients on which given endomorphisms of the homology act. -/
theorem isZero_directImage_of_forall_injective [Algebra.Smooth k B] {a : R →ₐ[k] B}
    (ha : a.toRingHom.Flat) {ι : Type*} [Finite ι] (e : MvPolynomial ι R₀ ≃ₐ[k] B) {p : R₀ →ₐ[k] B}
    (he : ∀ r, e (MvPolynomial.C r) = p r) {I : Type*} {w : I → Derivation k R R}
    (hw : ∀ i r, ∃ n, (w i)^[n] r = 0) {D : I → Derivation k B B}
    (hD : ∀ i x, ∃ n, (D i)^[n] x = 0) (hp : ∀ i r, D i (p r) = 0)
    (hDw : ∀ i r, D i (a r) = a (w i r)) {ψ : B} (hψ : ∀ i, ∃ c : kˣ, D i ψ = algebraMap k B c)
    {Q : DerivedCategory (ModuleCat.{u} (differentialOperators k R))}
    (S : ∀ n, Set (End ((DerivedCategory.homologyFunctor (ModuleCat _) n).obj Q)))
    (h : ∀ n (L : ModuleCat.{u} (differentialOperators k R))
      (f : (DerivedCategory.homologyFunctor (ModuleCat _) n).obj Q ⟶ L), Function.Surjective f →
      (∀ s ∈ S n, ∃ t : End L, s ≫ f = f ≫ t) →
      (∀ i, ∀ x : L, (w i).toOperator • x = 0 → x = 0) → Subsingleton L) :
    IsZero ((directImage p).obj ((exponentialTwist ψ).obj ((derivedPullback a).obj Q))) := by
  let F := derivedPullback a ⋙ exponentialTwist ψ ⋙ directImage p
  have : (exponentialTwist (k := k) ψ).IsTriangulated := by
    delta exponentialTwist
    exact inferInstanceAs (Functor.mapDerivedCategory _).IsTriangulated
  have h1 (J : Type u) : PreservesColimitsOfShape (Discrete J) F := by
    have : PreservesColimitsOfShape (Discrete J) (directImage p) :=
      preservesCoproducts_directImage p (by
        let _ := p.toRingHom.toAlgebra
        have : Algebra.Smooth R₀ (MvPolynomial ι R₀) := ⟨inferInstance, inferInstance⟩
        exact Algebra.Smooth.of_equiv (AlgEquiv.ofRingEquiv (f := e.toRingEquiv) he)) J
    infer_instance
  have hN (P : ModuleCat.{u} (differentialOperators k R)) (n : ℤ) (hn : (0 + Nat.card ι : ℤ) < n) :
      IsZero ((DerivedCategory.homologyFunctor _ n).obj
        (F.obj ((DerivedCategory.singleFunctor _ 0).obj P))) :=
    (DerivedCategory.isLE_iff _ _).1
      (isLE_directImage e he (isLE_exponentialTwist_derivedPullback ha ψ P)) n hn
  refine DerivedCategory.isZero_obj_of_homology F hN fun n =>
    DerivedCategory.isZero_obj_of_forall_injective F hN
      (fun i => Derivation.exists_iterate_commutator_eq_zero (hw i)) (fun i L hL => ?_) (h n)
  obtain ⟨c, hc⟩ := hψ i
  exact isZero_directImage_exponentialTwist p ha (hD i) (hp i) (hDw i) c.ne_zero hc hL

end SatakeTheory.CoarseFunctor.Joint

namespace HopfAlgebra.TriangularFrame

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X ι Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : RootDatum ι X Y}
  {φ : H →ₐc[k] AddMonoidAlgebra k X} {b : D.Base} (F : TriangularFrame φ b)
  {R : Type u} [CommRing R] [Algebra k R] {P : RightComodule k H R} (hP : P.IsAlgebraCoaction)
  [CharZero k] {A : Type u} [CommRing A] [Algebra k A] [IsAlgClosed k] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] [Fintype ι] [D.IsReduced] [Module.Free ℤ X]
  [Algebra.Smooth k R] [IsNoetherianRing A]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

open Classical in
include F in
/-- **Irregular complexes have no Whittaker coefficients.** `γ` is a point of the group over an
affine space, `ψ` a function on it; the right translations by the `F.f i` act on the space by the
locally nilpotent `δ i`, and on `ψ` by nonzero constants. -/
theorem isZero_directImage (Q : DerivedCategory (ModuleCat.{u} (differentialOperators k R)))
    (β : ∀ n, A →ₐ[k] End ((DerivedCategory.homologyFunctor (ModuleCat _) n).obj Q))
    (hL : ∀ n, F.IsIntegrable hP ((DerivedCategory.homologyFunctor (ModuleCat _) n).obj Q))
    (hβ : ∀ n, F.IsIrregular hP (β n))
    {τ : Type u} [Finite τ] (γ : H →ₐ[k] MvPolynomial τ k) (ψ : MvPolynomial τ k)
    (δ : b.support → Derivation k (MvPolynomial τ k) (MvPolynomial τ k))
    (hδ : ∀ i x, ∃ n, (δ i)^[n] x = 0) (hγ : ∀ i h, δ i (γ h) = γ (leftInvariant (F.f i) h))
    (hψ : ∀ i, ∃ a : kˣ, δ i ψ = algebraMap k _ a) :
    IsZero ((Joint.directImage (Algebra.TensorProduct.includeLeft :
      R →ₐ[k] R ⊗[k] MvPolynomial τ k)).obj ((Joint.exponentialTwist (1 ⊗ₜ ψ)).obj
        ((Joint.derivedPullback ((Algebra.TensorProduct.map (AlgHom.id k R) γ).comp
          hP.algHom)).obj Q))) := by
  have : Algebra.Smooth k (MvPolynomial τ k) := ⟨inferInstance, inferInstance⟩
  have : Algebra.Smooth k (R ⊗[k] MvPolynomial τ k) := .comp k R _
  refine Joint.isZero_directImage_of_forall_injective (hP.flat_map_comp_algHom γ)
    ((MvPolynomial.algebraTensorAlgEquiv k R).symm.restrictScalars k)
    (p := Algebra.TensorProduct.includeLeft)
    (fun r => (MvPolynomial.algebraTensorAlgEquiv k R).symm.commutes r)
    (fun i => hP.exists_iterate_field_eq_zero (F.exists_iterate_leftInvariant_f_eq_zero i))
    (D := fun i => (δ i).onSecondFactor) (fun i => LinearMap.exists_iterate_lTensor_eq_zero (hδ i))
    (fun i r => ?_) (fun i => hP.onSecondFactor_map_algHom γ (hγ i)) (fun i => ?_)
    (fun n => Set.range (β n)) fun n L f hf hS hi => ?_
  · exact (congrArg (r ⊗ₜ[k] ·) (δ i).map_one_eq_zero).trans (TensorProduct.tmul_zero _ _)
  · obtain ⟨c, hc⟩ := hψ i
    exact ⟨c, (congrArg ((1 : R) ⊗ₜ[k] ·) hc).trans
      (Algebra.TensorProduct.includeRight.commutes (c : k))⟩
  · have : Epi f := (ModuleCat.epi_iff_surjective f).2 hf
    obtain ⟨β', hβ'⟩ := exists_algHom_end_of_epi (β n) f fun a => hS _ ⟨a, rfl⟩
    exact F.subsingleton_of_injective hP ((hL n).of_surjective f.hom hf)
      ((hβ n).of_surjective hβ' hf) hi

end HopfAlgebra.TriangularFrame
