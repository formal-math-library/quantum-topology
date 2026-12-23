import Canon.Lemmas.MainEquivalence.Irregular.BorelFields
import Canon.Lemmas.MainEquivalence.Irregular.JetFields
import Canon.Lemmas.MainEquivalence.Irregular.LocallyFiniteFields
import Canon.Lemmas.MainEquivalence.Irregular.NilpotentFlow
import Canon.Lemmas.MainEquivalence.Irregular.Proofs.JetIntegral
import Canon.Lemmas.MainEquivalence.Irregular.Proofs.OppositeBorel

/-!
# Covectors of the inner integrals

The opposite Iwahori subgroup does not change the inner integrals of Whittaker coefficients.  So
each of their cohomology classes satisfies a polynomial in each field of this subgroup, and their
covectors vanish on these fields.

## Main results

* `SatakeTheory.MainEquivalence.isIntegrable_jetIntegral`: the opposite Borel subgroup acts.
* `SatakeTheory.MainEquivalence.sum_eq_zero_of_isJetField`: covectors vanish on the fields.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry HopfAlgebra TensorProduct
open DerivedGeometry.SmoothCrystals (isInverseImage_homology
  exists_finset_forall_lift_smul_eq_zero)
open SatakeTheory.CoarseFunctor.Joint (derivedPullback)
open SatakeTheory.OneLabel (jetArc coeff_jetArc)
open Polynomial (derivative' aeval)
open scoped Polynomial

/-- If a complex is equivariant under the flow of a derivation, the derivation is locally nilpotent
on the cohomology. -/
theorem Derivation.exists_pow_toOperator_smul_eq_zero {k A : Type u} [Field k]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    [CommRing A] [Algebra k A] [Algebra.Smooth k A] {θ : Derivation k A A}
    {α : A →ₐ[k] A ⊗[k] k[X]} (hα : α.toRingHom.Flat)
    (hθ : ∀ a, (derivative' (R := k)).onSecondFactor (α a) = α (θ a))
    {ρ : A ⊗[k] k[X] →+* A} (hρ : ∀ a, ρ (α a) = a)
    {Q : DerivedCategory (ModuleCat.{u} (differentialOperators k A))}
    (hQ : Nonempty ((derivedPullback α).obj Q ≅
      (derivedPullback (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] k[X])).obj Q)) (n : ℤ)
    (x : (DerivedCategory.homologyFunctor (ModuleCat _) n).obj Q) :
    ∃ N, θ.toOperator ^ N • x = 0 := by
  obtain ⟨e⟩ := hQ
  obtain ⟨i⟩ := isInverseImage_homology hα Q n
  obtain ⟨s, hs⟩ := exists_finset_forall_lift_smul_eq_zero.{u, 0} (isInverseImage_homology
    (f := (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] k[X]))
    (RingHom.flat_algebraMap_iff.2 inferInstance) Q n)
    ⟨i ≪≫ (DerivedCategory.homologyFunctor _ n).mapIso e⟩ hρ x
  refine ⟨s.sup Polynomial.natDegree + 1, ?_⟩
  have h := hs PUnit (fun _ ↦ derivative') (fun _ ↦ θ) (fun _ ↦ hθ)
    (FreeAlgebra.ι k PUnit.unit ^ (s.sup Polynomial.natDegree + 1)) fun a ha ↦ ?_
  · rwa [map_pow, FreeAlgebra.lift_ι_apply] at h
  · rw [map_pow, FreeAlgebra.lift_ι_apply, Module.End.pow_apply]
    exact Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_of_le (Finset.le_sup ha))

namespace SatakeTheory.MainEquivalence

/-- The value of the universal jet at `t = 0`. -/
theorem toAlgHom_centre_jetArc {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FormallySmooth k H] {R : CommAlgCat.{u} k} {m : ℕ} (hm : 0 < m) (a : H) :
    (pointsMap k H (SatakeTheory.PointFibre.centre _) (jetArc (ofJets H R m))).toAlgHom a =
      jetCoordinate (R := R) (m := m) 1 0 a :=
  (PowerSeries.coeff_zero_eq_constantCoeff_apply _).symm.trans
    ((coeff_jetArc (ofJets H R m) a hm).trans (by simp [jetCoordinate]))

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  {ι Λ : Type u} [Fintype ι] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {D : CellDatum k H ι Λ (Λ →+ ℤ)} [D.P.IsReduced] {b b' : D.P.Base} {B : BorelTorus k H Λ}
  {F₀ : RootDecomposition B.torus D.P} (hF : D.root = F₀.rootCurve) (hD : D.torus = B.torus)
  (hev : ∀ x l, D.P.toLinearMap x l = l x) (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
  (hb' : ∀ i, b'.IsPos i ↔ ¬ b.IsPos i) {μ : Λ →+ ℤ} (hμ : ∀ i ∈ b.support, 0 < D.P.root' i μ)
  {R : CommAlgCat.{u} k} {m : ℕ} [Algebra.Smooth k (jetBase H R m)] (hm : 0 < m)
  {C : Type*} [Category* C] (M : LoopValues k H R C) (N : C)

include hF hD hev hlpos hb' hμ hm in
/-- **The opposite Borel subgroup acts on the cohomology of the inner integrals.** -/
theorem isIntegrable_jetIntegral {F : TriangularFrame D.torus b'}
    {A : RightComodule k H (jetBase H R m)} (hA : IsJetAction A) (n : ℤ) :
    F.IsIntegrable hA.isAlgebraCoaction ((DerivedCategory.homologyFunctor (ModuleCat _) n).obj
      ((jetIntegral m M D b μ).obj N)) := by
  have key (φ : H →ₐc[k] AddMonoidAlgebra k Λ) (h : B.torus = φ) (F : TriangularFrame φ b') :
      F.IsIntegrable hA.isAlgebraCoaction ((DerivedCategory.homologyFunctor (ModuleCat _) n).obj
        ((jetIntegral m M D b μ).obj N)) := by
    subst h
    refine isIntegrable_homology D F₀ hF hev hD b hlpos hb' hμ M (ofBase H R m).hom
      (jetArc (ofJets H R m)) hA.isAlgebraCoaction (AlgHom.ext fun r ↦ ?_)
      (Points.toAlgHom_injective (AlgHom.ext fun a ↦ ?_)) F N n
    · have h1 := hA.coact_jetCoordinate r 1 0
      rwa [jetCoordinate_zero_one hm, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
        LinearMap.rTensor_tmul, jetCoordinate_zero_one hm] at h1
    · let g := pointsMap k H (SatakeTheory.PointFibre.centre _) (jetArc (ofJets H R m))
      let i : jetBase H R m →ₐ[k] jetBase H R m ⊗[k] H := Algebra.TensorProduct.includeLeft
      let j : H →ₐ[k] jetBase H R m ⊗[k] H := Algebra.TensorProduct.includeRight
      refine ((congrArg A.coact (toAlgHom_centre_jetArc hm a)).trans
        (hA.coact_jetCoordinate 1 a 0)).trans (Eq.trans ?_ (AlgHom.convMul_apply
          (pointsMap k H i g : WithConv (H →ₐ[k] jetBase H R m ⊗[k] H))
            (Points.ofAlgHom k H j) a).symm)
      induction Coalgebra.comul (R := k) a with
      | zero => simp
      | add x y hx hy => rw [map_add, hx, hy, map_add]
      | tmul x y =>
        refine Eq.trans ?_ (Algebra.TensorProduct.lift_tmul _ _ _ x y).symm
        exact ((congrArg (i · * j y) (toAlgHom_centre_jetArc hm x)).trans
          ((Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans (by
            rw [mul_one, one_mul]
            rfl))).symm
  exact key _ hD.symm F

include hF hD hev hlpos hb' hμ hm in
/-- **Fields of positive order** are locally nilpotent on the cohomology of the inner integrals. -/
theorem exists_pow_smul_jetIntegral_eq_zero {v : PointDerivation k H} {s : ℕ} (hs : 0 < s)
    {θ : Derivation k (jetBase H R m) (jetBase H R m)} (hθ : IsJetField R m v s θ) (n : ℤ)
    (x : (DerivedCategory.homologyFunctor (ModuleCat _) n).obj ((jetIntegral m M D b μ).obj N)) :
    ∃ N, θ.toOperator ^ N • x = 0 := by
  obtain ⟨α, hα, hα', h0, h1⟩ := θ.exists_flow fun p ↦ hθ.exists_iterate_eq_zero hs hm p
  have hc (r : R) (a : H) : α (jetCoordinate r 0 a) = jetCoordinate r 0 a ⊗ₜ 1 :=
    h1 _ ((hθ r a 0 hm).trans (if_neg (by omega)))
  let u : ArcGroup k H (jetBase H R m) := jetArc (ofJets H R m)
  have hu : pointsMap k H α (pointsMap k H (SatakeTheory.PointFibre.centre _) u) =
      pointsMap k H Algebra.TensorProduct.includeLeft
        (pointsMap k H (SatakeTheory.PointFibre.centre _) u) :=
    Points.toAlgHom_injective (AlgHom.ext fun a ↦ (congrArg α (toAlgHom_centre_jetArc hm a)).trans
      ((hc 1 a).trans (congrArg (· ⊗ₜ[k] (1 : k[X])) (toAlgHom_centre_jetArc hm a).symm)))
  have : Algebra.Smooth k k[X] := ⟨inferInstance, inferInstance⟩
  have : Algebra.Smooth k (jetBase H R m ⊗[k] k[X]) := Algebra.Smooth.comp k (jetBase H R m) _
  obtain ⟨e⟩ := nonempty_orbitIntegral_points D F₀ hF hev hD b hlpos hb' hμ M (ofBase H R m).hom
    u α Algebra.TensorProduct.includeLeft (AlgHom.ext fun r ↦ by
      have h2 := hc r 1
      rwa [jetCoordinate_zero_one hm] at h2)
    (D.isIwahoriArc_of_centre b' fun ψ ↦ by
      rw [map_mul, map_inv, pointsMap_centre, pointsMap_centre, hu, inv_mul_cancel, map_one,
        map_one]
      exact one_mem _)
  exact θ.exists_pow_toOperator_smul_eq_zero hα hα'
    (ρ := (Algebra.TensorProduct.lift (AlgHom.id k _) (aeval 0) fun _ _ ↦ .all _ _).toRingHom) h0
      ⟨e.app N⟩ n x

include hF hD hev hlpos hb' hμ hm in
/-- **Fields of the Iwahori subgroup** satisfy polynomials on each cohomology class of the inner
integrals. -/
theorem exists_monic_aeval_smul_jetIntegral_eq_zero {v : PointDerivation k H} {s : ℕ}
    (h : 0 < s ∨ toTangent v ∈ D.borelTangent b' k) :
    ∃ θ : Derivation k (jetBase H R m) (jetBase H R m), IsJetField R m v s θ ∧ ∀ (n : ℤ)
      (x : (DerivedCategory.homologyFunctor (ModuleCat _) n).obj ((jetIntegral m M D b μ).obj N)),
        ∃ p : k[X], p.Monic ∧ aeval θ.toOperator p • x = 0 := by
  obtain rfl | hs := s.eq_zero_or_pos
  · obtain ⟨A, hA⟩ := exists_isJetAction H R m
    obtain ⟨F₁, hF₁⟩ : ∃ F₁ : RootDecomposition D.torus D.P, D.root = F₁.rootCurve := hD ▸ ⟨F₀, hF⟩
    obtain ⟨F, -⟩ := F₁.exists_triangularFrame b' (fun i ↦ F₁.rootVec i)
      (fun i l ↦ F₁.lie_torus l i) fun i ↦ F₁.rootVec_ne_zero i
    refine ⟨hA.isAlgebraCoaction.field v, fun r a n _ ↦ ?_, fun n x ↦ ?_⟩
    · exact (hA.field_jetCoordinate v r a n).trans (if_pos n.zero_le).symm
    · exact (isIntegrable_jetIntegral hF hD hev hlpos hb' hμ hm M N hA
        n).exists_monic_aeval_smul_eq_zero
          (F.mem_lieSpan_of_toTangent_mem hF₁ (h.resolve_left (lt_irrefl 0))) x
  · have : IsLocalization.Away (1 : jetBase H R m) (jetBase H R m) :=
      IsLocalization.away_of_isUnit_of_bijective _ isUnit_one Function.bijective_id
    obtain ⟨θ, hθ⟩ := exists_isJetField (R := R) (m := m) 1 (jetBase H R m) v s
    refine ⟨θ, hθ, fun n x ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_pow_smul_jetIntegral_eq_zero hF hD hev hlpos hb' hμ hm M N hs hθ n x
    exact ⟨Polynomial.X ^ N, Polynomial.monic_X_pow N, by rwa [map_pow, Polynomial.aeval_X]⟩

variable {n : ℤ} {K : Type u} [Field K] [Algebra k K] {B' : Type u} [CommRing B'] [Algebra k B']
  [Algebra (jetBase H R m) B'] [IsScalarTower k (jetBase H R m) B'] {d : ℕ}
  {c : CoordinateSystem k B' (Fin d)}
  {β : K →ₐ[k] End ((SmoothCrystals.inverseImage k (jetBase H R m) B').obj
    ((DerivedCategory.homologyFunctor (ModuleCat _) n).obj ((jetIntegral m M D b μ).obj N)))}
  {Ω : Type*} [CommRing Ω] [IsDomain Ω] {q : K ⊗[k] B' →+* Ω} {η : Fin d → Ω}

include hF hD hev hlpos hb' hμ hm in
/-- **Covectors of the inner integrals vanish** on the fields of the Iwahori subgroup. -/
theorem sum_eq_zero_of_isJetField (g : jetBase H R m) [IsLocalization.Away g B']
    (hη : c.IsCharacteristic β q η) {v : PointDerivation k H} {s : ℕ}
    (h : 0 < s ∨ toTangent v ∈ D.borelTangent b' k) {δ : Derivation k B' B'}
    (hδ : IsJetField R m v s δ) : ∑ j, q (1 ⊗ₜ δ (c.coord j)) * η j = 0 := by
  obtain ⟨θ, hθ, hx⟩ := exists_monic_aeval_smul_jetIntegral_eq_zero hF hD hev hlpos hb' hμ hm M N h
  have : Algebra.FiniteType (jetBase H R m) B' :=
    IsLocalization.finiteType_of_monoid_fg (Submonoid.powers g) B'
  have : Algebra.FiniteType k B' := .trans (S := jetBase H R m) inferInstance this
  have : IsNoetherianRing (K ⊗[k] B') := Algebra.FiniteType.isNoetherianRing K _
  exact hη.sum_eq_zero_of_forall_aeval_smul_eq_zero (hθ.apply_algebraMap hm hδ) (hx n)

end SatakeTheory.MainEquivalence
