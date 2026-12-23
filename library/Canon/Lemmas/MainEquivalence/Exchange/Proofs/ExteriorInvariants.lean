import Canon.Lemmas.MainEquivalence.Exchange.Proofs.HalfTwistedImages
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.AffineSpaceCover
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ProductInvariants
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.CoefficientImages
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.RootLifts
import Canon.Lemmas.MainEquivalence.Quotients.AffineSquares
import Canon.Lemmas.MainEquivalence.Quotients.Proofs.FiniteCovers
import Canon.Lemmas.MainEquivalence.Zeros.Proofs.TupleSheaves
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ThickColours

/-!
# Universal invariant arrows to coefficients

Let `y` be a half-twisted crystal on a stack of bundles such that maps from `y` are maps, at a point
`c₀` over an affine space, from the dual of a shifted exponential.  Let `N` be the exterior product
of `y` with a symmetric sheaf `M` on tuples of points of the curve, and let `T` be a finite cover of
an affine scheme `S`, with a map to the tuples.  If the restriction of `N` to bundles over `T` has a
universal invariant arrow to a sheaf `Φ` on bundles over `S`, then the restriction of `M` to `T` has
one to the coefficient of `Φ`.

## Main results

* `SatakeTheory.MainEquivalence.exists_isPerfectCover_affineBase`: affine spaces.
* `SatakeTheory.MainEquivalence.exists_isUniversalInvariant_coefficient`: the arrow.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Simplicial AlgebraicGeometry Opposite LanglandsSpectral
open ClassicalLanglands LanglandsStatement MainEquivalence SatakeTheory.CoarseFunctor
open DerivedGeometry (ClassicalPrestack Prestack differentialOperators)
open DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (IsUniversallyLeftAdjointable)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- Shifted exponentials of functions restrict along maps of algebras. -/
theorem shiftedExponential_map (e : (Prestack.QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌)
    {A B : CommAlgCat.{u} k} {α : (affineBase B).toBasedCategory ⥤ᵇ (affineBase A).toBasedCategory}
    {f : A ⟶ B} (hα : affineMap α = f) (ψ : A) (n : ℤ) : shiftedExponential e (f.hom ψ) n =
      (colourPullback (deRhamMap α)).obj (shiftedExponential e ψ n) := by
  have h : α.comp (functionMap ψ) = functionMap (f.hom ψ) := by
    rw [affineMap_injective (hα.trans (Category.comp_id f).symm :
      affineMap α = affineMap (ofFunctorMap (coyoneda.map f.op)))]
    exact congrArg ofFunctorMap
      (coyonedaEquiv_symm_map (F := forget (CommAlgCat.{u} k)) f ψ).symm
  rw [shiftedExponential, shiftedExponential, ← colourPullback_deRhamMap_comp_obj, h]

/-- **The de Rham prestack of an affine space** has compact units and a perfect cover. -/
theorem exists_isPerfectCover_affineBase [SSet.Quasicategory (DerivedGeometry.DGAlgebra k)]
    {A : CommAlgCat.{u} k} {n : ℕ} (i : CommAlgCat.of k (MvPolynomial (Fin n) k) ≅ A) :
    HasCompactUnits (isModuleFamily_moduleFamilyProj k) (𝟙 (DerivedGeometry.DGAlgebra k))
        (Prestack.dgPoints.algebra (affineBase A).deRham) ∧
      ∃ (Y : Prestack k) (c : Y ⟶ (affineBase A).deRham), IsPerfectCover c := by
  let j : (DerivedGeometry.deRhamSpec k).obj (op (.of k (MvPolynomial (Fin n) k))) ≅
      (affineBase A).deRham := (DerivedGeometry.deRhamSpec k).mapIso i.op.symm ≪≫
    DerivedGeometry.deRhamOfFunctor.mapIso (coyonedaIsoSchemePoints A).symm
  obtain ⟨Y, c, hc⟩ := exists_isPerfectCover_affineSpace k n
  refine ⟨Vanishing.hasCompactUnits_algebra (Vanishing.hasCompactUnit_of_retract
    (r := Prestack.dgPointsMap j.hom) (s := Prestack.dgPointsMap j.inv) ?_ ?_), Y, _,
      hc.comp_isIso j.hom⟩
  · rw [← Prestack.dgPointsMap_comp, j.inv_hom_id, Prestack.dgPointsMap_id]
  · exact (Prestack.dgPointsMap_algebra j.hom).symm ▸ Vanishing.hasCompactUnit_affineSpace n

variable {X : Over (Spec (CommRingCat.of k))} {H : Type u} [CommRing H] [HopfAlgebra k H]
  {L : StackLine (bunStack X (hopfGroup k H))} {ι : Type u} {c₀ : (squareRootGerbe L).obj}
  {y : HoHalfTwisted L} {E : sheafColours (affineBase ((squareRootGerbe L).p.obj c₀)).deRham}
  (w : E ⟶ (colourPullback (deRhamMap (pointsTo (Z := squareRootGerbe L) c₀))).obj
    ((toSheafColours _).obj ((ofHalfTwisted L).obj y)))
  (hw : ∀ N : HoHalfTwisted L, Function.Bijective
    fun φ : (toSheafColours _).obj ((ofHalfTwisted L).obj y) ⟶
        (toSheafColours _).obj ((ofHalfTwisted L).obj N) =>
      w ≫ (colourPullback (deRhamMap (pointsTo (Z := squareRootGerbe L) c₀))).map φ)

include hw

/-- Arrows to direct images of half-twisted crystals are seen at a point if arrows to half-twisted
crystals are. -/
theorem bijective_comp_map_of_isDirectImage {Y : Prestack k} {c : Y ⟶ tuplesDeRham X ι}
    (hc : IsPerfectCover c) {N : sheafColours ((squareRootGerbe L).prod (pointsStack X ι)).deRham}
    {N' : HoHalfTwistedProd L (pointsStack X ι)}
    (hN : (toSheafColours _).obj ((ofHalfTwistedProd L _).obj N') ≅ N)
    {d : Prestack.prod (squareRootGerbe L).deRham Y ⟶
      ((squareRootGerbe L).prod (pointsStack X ι)).deRham}
    (hd : d ≫ Tori.bundlePart X (squareRootGerbe L) ι = Prestack.prod.fst _ _)
    (hd' : d ≫ Tori.tuplePart (squareRootGerbe L) ι = Prestack.prod.snd _ _ ≫ c)
    (V V' : sheafColours Y) [ExactPairing V' V] {F : sheafColours (squareRootGerbe L).deRham}
    {a : (colourPullback (Prestack.prod.fst (squareRootGerbe L).deRham Y)).obj F ⟶
      (colourPullback d).obj N ⊗ (colourPullback (Prestack.prod.snd _ _)).obj V}
    (ha : IsDirectImage _ a) : Function.Bijective
      fun φ : (toSheafColours _).obj ((ofHalfTwisted L).obj y) ⟶ F =>
        w ≫ (colourPullback (deRhamMap (pointsTo (Z := squareRootGerbe L) c₀))).map φ := by
  obtain ⟨F', ⟨i⟩⟩ := exists_ofHalfTwisted_iso_of_isDirectImage hc hd hd' N' V V'
    (ha.comp_iso (whiskerRightIso ((colourPullback d).mapIso hN.symm) _))
  refine (Function.Bijective.of_comp_iff _ i.homToEquiv.bijective).1 ?_
  refine (congrArg Function.Bijective (funext fun φ => ?_)).mp
    (((colourPullback _).mapIso i).homToEquiv.bijective.comp (hw F'))
  exact (Category.assoc _ _ _).trans (congrArg (w ≫ ·) (Functor.map_comp _ _ _).symm)

variable [IsSmoothProjectiveCurve X.hom] [Fintype ι] {d : ℕ}
  (i₀ : CommAlgCat.of k (MvPolynomial (Fin d) k) ≅ (squareRootGerbe L).p.obj c₀)
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {e : (Prestack.QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} (he : IsExponentialCrystal e)
  {ψ₀ : (squareRootGerbe L).p.obj c₀} {n : ℤ} [ExactPairing (shiftedExponential e ψ₀ n) E]
  (M : TupleSheaf X ι) {v : Equiv.Perm ι → (((squareRootGerbe L).prod (pointsStack X ι)).deRham ⟶
    ((squareRootGerbe L).prod (pointsStack X ι)).deRham)} {hv : ∀ σ τ, v σ ≫ v τ = v (σ * τ)}
  (hvp : ∀ σ, v σ ≫ Tori.bundlePart X (squareRootGerbe L) ι =
    Tori.bundlePart X (squareRootGerbe L) ι)
  (hvt : ∀ σ, v σ ≫ Tori.tuplePart (squareRootGerbe L) ι =
    Tori.tuplePart (squareRootGerbe L) ι ≫ tuplesDiagonal X σ)
  (N : ActedSheaf hv) {N' : HoHalfTwistedProd L (pointsStack X ι)}
  (hN : (toSheafColours _).obj ((ofHalfTwistedProd L _).obj N') ≅ N.obj)
  {ε : ((ActedSheaf.ofBase hvp ((toSheafColours _).obj ((ofHalfTwisted L).obj y))).tensor
    (ActedSheaf.pullback M hv (Tori.tuplePart (squareRootGerbe L) ι) hvt)).obj ⟶ N.obj}
  (hε : ∀ A : sheafColours (tuplesDeRham X ι), Function.Bijective fun φ : A ⟶ M.obj =>
    (colourPullback (Tori.bundlePart X (squareRootGerbe L) ι)).obj
        ((toSheafColours _).obj ((ofHalfTwisted L).obj y)) ◁
      (colourPullback (Tori.tuplePart (squareRootGerbe L) ι)).map φ ≫ ε)
  (hε' : ∀ σ, (((ActedSheaf.ofBase hvp ((toSheafColours _).obj ((ofHalfTwisted L).obj y))).tensor
      (ActedSheaf.pullback M hv (Tori.tuplePart (squareRootGerbe L) ι) hvt)).move σ).hom ≫
    (colourPullback (v σ)).map ε = ε ≫ (N.move σ).hom)
  {S R : CommAlgCat.{u} k} [Algebra.Smooth k S]
  {φ : (affineBase R).toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory}
  (hφ : (affineMap φ).hom.toRingHom.Finite)
  {a : Equiv.Perm ι → ((affineBase R).toBasedCategory ⥤ᵇ (affineBase R).toBasedCategory)}
  (ha : ∀ σ τ, (a σ).comp (a τ) = a (σ * τ)) (haφ : ∀ σ, (a σ).comp φ = φ)
  {g : (affineBase R).deRham ⟶ tuplesDeRham X ι}
  (hg : ∀ σ, deRhamMap (a σ) ≫ g = g ≫ tuplesDiagonal X σ)
  {G : (fiberProduct φ (rootBase L S)).deRham ⟶
    ((squareRootGerbe L).prod (pointsStack X ι)).deRham}
  (hG : G ≫ Tori.bundlePart X (squareRootGerbe L) ι =
    deRhamMap (fiberProductSnd φ (rootBase L S)) ≫ deRhamMap (rootOver L))
  (hG' : G ≫ Tori.tuplePart (squareRootGerbe L) ι =
    deRhamMap (fiberProductFst φ (rootBase L S)) ≫ g)
  (hvG : ∀ σ, deRhamMap (moveFirst (rootBase L S) (haφ σ)) ≫ G = G ≫ v σ)
  {c : (squareRootGerbe (lineOver L S)).obj}
  [Algebra.Smooth k ((squareRootGerbe (lineOver L S)).p.obj c)] (m : c₀ ⟶ (rootOver L).obj c)
  (hm : Nonempty (Limits.IsColimit (Limits.BinaryCofan.mk ((squareRootGerbe L).p.map m)
    (fromBase (rootBase L S) c))))

include i₀ he hN hε hε' hφ hG hG' hm

/-- **Universal invariant arrows to coefficients**: `c` is the point `c₀` times `S`, and its
coefficient is taken with the exponential of the function of `c₀`. -/
theorem exists_isUniversalInvariant_coefficient
    {Φ : sheafColours (squareRootGerbe (lineOver L S)).deRham}
    {ν : (N.pullback (deRhamMap_moveFirst_comp ha haφ (rootBase L S)) G hvG).obj ⟶
      (colourPullback (deRhamMap (fiberProductSnd φ (rootBase L S)))).obj Φ}
    (hν : IsUniversalInvariant (fun _ : Unit =>
      (N.pullback (deRhamMap_moveFirst_comp ha haφ (rootBase L S)) G hvG).toBase
        fun σ => deRhamMap_moveFirst_snd (rootBase L S) (haφ σ)) fun _ => ν)
    (ha' : ∀ σ τ, deRhamMap (a σ) ≫ deRhamMap (a τ) = deRhamMap (a (σ * τ)))
    (haφ' : ∀ σ, deRhamMap (a σ) ≫ deRhamMap φ = deRhamMap φ) :
    ∃ K : sheafColours (affineBase S).deRham,
      Nonempty ((colourComplex (basePoint S)).obj K ≅
        ((colourCoefficient c (fromBase (rootBase L S) c) ((squareRootGerbe L).p.map m ψ₀)).obj
          Φ)⟦n⟧) ∧
      ∃ μ : (ActedSheaf.pullback M ha' g hg).obj ⟶ (colourPullback (deRhamMap φ)).obj K,
        IsUniversalInvariant (fun _ : Unit => (ActedSheaf.pullback M ha' g hg).toBase haφ')
          fun _ => μ := by
  have := DerivedGeometry.quasicategory_dgAlgebra k
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  have hS : IsReduced S := isReduced_of_smooth k S
  obtain ⟨Y', c', hc', -⟩ := exists_dualityCover_tuplesDeRham X
    (DerivedGeometry.isCoCartesianFamily_moduleFamilyProj k) ι
  obtain ⟨hU, Y, cov, hcov⟩ := exists_isPerfectCover_affineBase i₀
  let Z := squareRootGerbe L
  let Z' := squareRootGerbe (lineOver L S)
  obtain ⟨α, hα⟩ : ∃ α : (affineBase (Z'.p.obj c)).toBasedCategory ⥤ᵇ
      (affineBase (Z.p.obj c₀)).toBasedCategory, affineMap α = Z.p.map m := exists_affineMap_eq _
  obtain ⟨x₂, h₁, h₂, ⟨θ⟩⟩ : ∃ x₂ : (affineBase (Z'.p.obj c)).toBasedCategory ⥤ᵇ Z'.toBasedCategory,
      x₂.comp (rootOver L) = α.comp (pointsTo (Z := Z) c₀) ∧
        affineMap (x₂.comp (rootBase L S)) = fromBase (rootBase L S) c ∧
          Nonempty (x₂ ⟶ pointsTo (Z := Z') c) := by
    obtain ⟨β, hβ⟩ := exists_affineMap_eq (fromBase (rootBase L S) c)
    exact ⟨rootLift (α.comp (pointsTo (Z := Z) c₀)) β, rootLift_comp_rootOver _ _,
      (congrArg affineMap (rootLift_comp_rootBase _ _)).trans hβ,
      nonempty_rootLift_pointsTo m hα hβ⟩
  let β := x₂.comp (rootBase L S)
  let x := fiberProductMap φ (rootBase L S) x₂
  obtain ⟨K, ⟨i⟩, γ, hγ⟩ := exists_isDirectImage_colourCoefficient he (Y := Z') c (b := β)
    (Z.p.map m ψ₀) n Φ
  obtain ⟨j⟩ := nonempty_colourPullback_iso θ
  rw [h₂] at i
  have comp {A B C : ClassicalPrestack k} (F : A.toBasedCategory ⥤ᵇ B.toBasedCategory)
      (G : B.toBasedCategory ⥤ᵇ C.toBasedCategory) :
      deRhamMap F ≫ deRhamMap G = deRhamMap (F.comp G) := LanglandsTheory.deRhamMap_comp_eq F G
  have hq : IsUniversallyLeftAdjointable (deRhamMap φ) := by
    rw [affineMap_injective ((Category.comp_id _).symm.trans (Category.comp_id _).symm :
      affineMap φ = affineMap (ofFunctorMap (coyoneda.map (affineMap φ).op)))]
    exact isUniversallyLeftAdjointable_deRhamMap_coyoneda inferInstance hS _ hφ
  have hp₂ : deRhamMap α ≫ deRhamMap (pointsTo (Z := Z) c₀) =
      deRhamMap x₂ ≫ deRhamMap (rootOver L) :=
    (comp _ _).trans ((congrArg deRhamMap h₁.symm).trans (comp _ _).symm)
  have hC₂ : IsPullback (Prestack.Hom.points (deRhamMap α)) (Prestack.Hom.points (deRhamMap β))
      (affineBase (Z.p.obj c₀)).deRham.proj (affineBase S).deRham.proj :=
    isPullback_points_deRhamMap_toPoint (isPullback_pointsMap_coproduct hm.some hα h₂)
  have hb := isPullback_points_deRhamMap (isPullback_pointsMap_affine φ β).flip ((comp _ _).trans
    ((congrArg deRhamMap (fiberProduct_condition φ β).symm).trans (comp _ _).symm))
  have hx₂ := isPullback_points_deRhamMap
    (isPullback_pointsMap_fiberProductMap φ (rootBase L S) x₂) ((comp _ _).trans (comp _ _).symm)
  have hx : deRhamMap x ≫ deRhamMap (fiberProductFst φ (rootBase L S)) =
      deRhamMap (fiberProductFst φ β) := comp _ _
  have hrx (σ) : deRhamMap (moveFirst β (haφ σ)) ≫ deRhamMap x =
      deRhamMap x ≫ deRhamMap (moveFirst (rootBase L S) (haφ σ)) :=
    (comp _ _).trans ((congrArg deRhamMap (fiberProduct_ext (F := (moveFirst β (haφ σ)).comp x)
      (G := x.comp (moveFirst (rootBase L S) (haφ σ))) rfl rfl)).trans (comp _ _).symm)
  have hre (σ) : deRhamMap (moveFirst β (haφ σ)) ≫ deRhamMap (fiberProductFst φ β) =
      deRhamMap (fiberProductFst φ β) ≫ deRhamMap (a σ) := (comp _ _).trans (comp _ _).symm
  exact ⟨K, ⟨i⟩, exists_isUniversalInvariant_exterior (E' := shiftedExponential e ψ₀ n)
    (Tori.isIso_lift_bundlePart X _ ι) hcov hU hc' hG' hq
    (isUniversallyLeftAdjointable_snd_of_finite inferInstance hS hφ (rootBase L S))
    (leftFibrations_points_deRhamMap _ (leftFibrations_pointsMap_fiberProductSnd _ _)) hG hp₂ hC₂
    hx hb hx₂ ha' hg haφ' hvp hvt (deRhamMap_moveFirst_comp ha haφ (rootBase L S)) hvG
    (fun σ => deRhamMap_moveFirst_snd (rootBase L S) (haφ σ)) (deRhamMap_moveFirst_comp ha haφ β)
    hrx hre (fun σ => deRhamMap_moveFirst_snd β (haφ σ)) w M N
    (bijective_comp_map_of_isDirectImage w hw hc' hN) hε hε' hν
    (hγ.comp_iso (eqToIso (shiftedExponential_map e hα ψ₀ n) ⊗ᵢ (j.app Φ).symm))⟩

end SatakeTheory.MainEquivalence

end
