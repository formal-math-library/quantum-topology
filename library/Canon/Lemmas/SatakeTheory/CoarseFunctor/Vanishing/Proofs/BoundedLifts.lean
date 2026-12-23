import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.LiftedVanishing
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.ColourPowers
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.ProductLifts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ThickColours

/-!
# Lifts of internal homomorphisms that keep bounds

Let `B` be the classifying stack of a connected reductive group, and `x` a point of a complete
curve.  Given is a finite family of coordinates of framed sheaves, whose members are pushforwards
over one further point.  The powers of the members without maps to the framed sheaf of a crystal
bound it.  The integrals of colours and their right adjoints keep the bounds of half-twisted
crystals.  So internal homomorphisms from the tensor powers of the largest member lift, by functors
whose left adjoints keep the bounds.

## Main results

* `SatakeTheory.CoarseFunctor.isZero_ihomPow_integral`: integrals of colours keep bounds.
* `SatakeTheory.CoarseFunctor.exists_coordinateLift`: the lifts.
-/

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Simplicial SSet
  DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsStatement Limits
  ClassicalLanglands LanglandsTheory LanglandsSpectral LanglandsSpectral.RankOne
  SatakeTheory.ModuleFibre SatakeTheory.Tori TensorPullback
open LanglandsTheory.RanTuples (Labels)
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)
open BraidRep (tensorPow)

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- Lifts for isomorphic tensor powers lift the permutations of the factors. -/
theorem HomLift.LiftsPerm.congr {C D : Type*} [Category* C] [Category* D] [MonoidalCategory D]
    [SymmetricCategory D] {J : Type*} {P : J → D} {N : C ⥤ D} {K K' : D} {n : ℕ}
    {H : HomLift P N (tensorPow K n)} (h : H.LiftsPerm) (e : K ≅ K') :
    (H.ofIso (tensorPowCongr e n)).LiftsPerm :=
  H.liftsPerm_ofIso _ fun σ X => by
    obtain ⟨β, hβ⟩ := h σ X
    refine ⟨β, fun j g => (hβ j g).trans (congrArg (fun f => f ▷ P j ≫ _) ?_)⟩
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact permPow_naturality e.hom n σ

open FramedFamily FramedConvolution

attribute [local instance] quasicategory_dgAlgebra preadditiveColours hasShiftColours
  hasZeroObjectColours additiveShiftColours pretriangulatedColours

variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing G] [HopfAlgebra k G]
  [Algebra.FiniteType k G] [ConnectedSpace (PrimeSpectrum G)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k G))} {B : Prestack k} {m : ℕ}
  {T : (QCoh (spreadPrestack X B (Labels.{u} m)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwisted L}
  {R : StableHomotopy (isStableCategory_qcoh (spreadPrestack X B (Labels.{u} m))) →
    HoHalfTwisted L ⥤ HoHalfTwisted L}
  (adj : ∀ C, (StableHomotopy.map₂ (isStableCategory_qcoh _) (isStableCategory_halfTwisted L)
    (isStableCategory_halfTwisted L) T).obj C ⊣ R C)
  {μ : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (ranSpread X B)}
  {θ : ∀ C, TupleArrows (isCoCartesianFamily_moduleFamilyProj k) B
    (fun n : ℕ => Option (ULift.{u} (Fin (n + 1))))
      (StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _) μ ⋙
        toColours _ _ ⋙ (colourPullbacks _).map (allSpreadIso X B).hom)
      (((colourPullbacks _).map (tuplesSpreadIso X B (Labels.{u} m)).hom).obj
        ((toColours _ _).obj C)) (R C)}
  (hθ : ∀ C, (θ C).IsSymmetric)
  {x : (algebraPoints X).sections} {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {η : classifyingPoints k H ⟶ B.obj} (hη : IsClassifyingStack k H η)
  (hL : IsPerfectArtinStack (localSystems X B)) {κ : Type u} {n : κ → ℕ}
  {a : ∀ i, ColoursQCoh (isCoCartesianFamily_moduleFamilyProj k)
    ((framedBundles x η).obj (tuples x (ULift.{u} (Fin (n i + 1)))))}
  (ha : ∀ Y, (∀ i (m : ℤ) (f : (tuplePush (a i))⟦m⟧ ⟶ Y), f = 0) → IsZero Y)
  [MonoidalClosed (StableHomotopy (isStableCategory_qcoh ((framedBundles x η).obj (all x))))]
  {ι : Type*} [DecidableEq ι] {F : CoordinateFamily
    (StableHomotopy (isStableCategory_qcoh ((framedBundles x η).obj (all x)))) ι}
  {c : Finset ι → ColoursQCoh (isCoCartesianFamily_moduleFamilyProj k)
    ((framedBundles x η).obj (tuples x (ULift.{u} (Fin 1))))}
  (eF : ∀ I, F.obj I ≅ tuplePush (c I))
  (hμ : SSet.PreservesSmallColimits.{u} μ)

include adj hθ hH hη hL ha eF hμ in
omit [Algebra.FiniteType k G] [ConnectedSpace (PrimeSpectrum G)] in
/-- **Right adjoints of the integrals of colours keep bounds.** -/
theorem isZero_ihomPow_rightAdjoint
    {O : (QCoh (spreadPrestack X B (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
    (hO : sheafClass O ∈ crystalClasses X B (Labels.{u} m)) {b : (ℤˣ →* ℤˣ) × ℕ × Finset ι}
    {M : HoHalfTwisted L} (h : IsZero ((F.ihomPow b).obj
      ((StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _) μ ⋙
        hoPull (framedToRan x η)).obj M))) : IsZero ((F.ihomPow b).obj
      ((StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _) μ ⋙
        hoPull (framedToRan x η)).obj ((R (hoObj O)).obj M))) := by
  obtain ⟨_, _⟩ := FurtherTheory.StableHomotopy.exists_isTriangulated_map.{u, u + 1}
    (hC := isStableCategory_halfTwisted L) (hD := isStableCategory_qcoh (ranSpread X B)) hμ
  obtain ⟨_, _⟩ := FurtherTheory.StableHomotopy.exists_isTriangulated_map.{u, u + 1}
    (hC := isStableCategory_qcoh (ranSpread X B))
    (hD := isStableCategory_qcoh ((framedBundles x η).obj (.all x)))
    (preservesSmallColimits_underlyingPullback_field (framedToRan x η))
  obtain ⟨A, hA, hA'⟩ := exists_productsLift hH hη hL (adj (hoObj O)) (hθ _)
    (P := fun i : κ × ℤ => (tuplePush (a i.1))⟦i.2⟧)
    (fun i => (nonempty_shift_tuplePush_iso (a i.1) i.2).some) eF
    (factorsFiniteSums_of_mem_crystalClasses hη hH hL hO)
  rw [← hA]
  exact F.isZero_ihomPow_right ha hA' h

variable {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {S : representationFamily X B ⟶ (automorphicFamily k G X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X B)
    (automorphicFamily.proj k G X) S}
  {hG' : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  (hG : HopfAlgebra.IsReductive k G) (hI : IsIdentityOnTuples S)
  (hone : ∀ {s : ℕ} (e : Fin (0 + 1) → Fin s)
    {O : (QCoh (spreadPrestack X B (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}, sheafClass O = 1 →
      ∀ N : Δ[0] ⟶ (fibre (globalAutomorphicFamily.proj χ hχ)
        (nerveEquiv.symm (HeckeActionOperad.moduleObject s)) : SSet.{u + 1}), IsAction χ hχ e
          (SSet.const O ≫ fromSpreadSheaves X B 0 ≫ fibreMap S hS.choose _) N N)
  {b : (QCoh (spreadPrestack X B (Labels.{u} m)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} m))}
  (hb : IsColourValue hS hG' b) (hT : PreservesColimitsInEachVariable.{u} T)
  {τ : StableHomotopy.map₂ (isStableCategory_qcoh _) (isStableCategory_halfTwisted L)
      (isStableCategory_halfTwistedProd L _) b ⟶
    StableHomotopy.map₂ (isStableCategory_qcoh _) (isStableCategory_halfTwisted L)
        (isStableCategory_halfTwisted L) T ⋙
      (Functor.whiskeringRight _ _ _).obj (hoHalfTwistedFst L _)}
  (hτ : ∀ A F, (hoHalfTwistedFst L _).IsUniversalArrowTo ((τ.app A).app F))

include adj hθ hH hη hL ha eF hμ hG hI hone hb hT hτ

/-- **The integrals of colours keep bounds.** -/
theorem isZero_ihomPow_integral
    {O : (QCoh (spreadPrestack X B (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
    (hO : sheafClass O ∈ crystalClasses X B (Labels.{u} m)) {b : (ℤˣ →* ℤˣ) × ℕ × Finset ι}
    {M : HoHalfTwisted L} (h : IsZero ((F.ihomPow b).obj
      ((StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _) μ ⋙
        hoPull (framedToRan x η)).obj M))) : IsZero ((F.ihomPow b).obj
      ((StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _) μ ⋙
        hoPull (framedToRan x η)).obj (((StableHomotopy.map₂ (isStableCategory_qcoh _)
          (isStableCategory_halfTwisted L) (isStableCategory_halfTwisted L) T).obj
            (hoObj O)).obj M))) := by
  obtain ⟨_, _⟩ := FurtherTheory.StableHomotopy.exists_isTriangulated_map.{u, u + 1}
    (hC := isStableCategory_halfTwisted L) (hD := isStableCategory_qcoh (ranSpread X B)) hμ
  obtain ⟨_, _⟩ := FurtherTheory.StableHomotopy.exists_isTriangulated_map.{u, u + 1}
    (hC := isStableCategory_qcoh (ranSpread X B))
    (hD := isStableCategory_qcoh ((framedBundles x η).obj (.all x)))
    (preservesSmallColimits_underlyingPullback_field (framedToRan x η))
  let P : ObjectProperty (HoHalfTwisted L) := (killedBy F.ihomPow [b]).inverseImage
    (StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _) μ ⋙
      hoPull (framedToRan x η))
  have : P.IsTriangulated := inferInstance
  have : P.IsStableUnderRetracts := ⟨fun r h =>
    (killedBy F.ihomPow [b]).prop_of_retract (r.map _) h⟩
  exact hb.prop_of_rightAdjoints hG hI hone hT hτ P (fun O hO => ⟨_, ⟨adj (hoObj O)⟩,
    fun M hM => isZero_ihomPow_rightAdjoint adj hθ hH hη hL ha eF hμ hO hM⟩) hO h

/-- **Internal homomorphisms from the tensor powers of the largest member lift**, and the left
adjoints of the lifts keep bounds. -/
theorem exists_coordinateLift [Fintype ι]
    (hθ' : ∀ C (s : Equiv.Perm (Labels.{u} m)) f M,
      ∃ ρ, (θ C).IsCompatibleWith (θ C) s (F := M) f ρ)
    {O : (QCoh (spreadPrestack X B (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
    (hO : sheafClass O ∈ crystalClasses X B (Labels.{u} 0))
    (e : F.obj Finset.univ ≅ (framedColours _ (pointSlice.leftFibrations_points B
      (η.left.app _ (trivialTorsor k H))) (Labels.{u} 0)).obj (hoObj O)) :
    ∃ A : HomLift (fun j : (κ × ℤ) × ℕ × Finset ι =>
        (tuplePush (a j.1.1))⟦j.1.2⟧ ⊗ tensorPow (F.obj j.2.2) j.2.1)
      (StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _) μ ⋙
        hoPull (framedToRan x η)) (tensorPow (F.obj Finset.univ) (m + 1)), A.LiftsPerm ∧
      (∀ j σ, A.NaturalAlong j
        ((tuplePush (a j.1.1))⟦j.1.2⟧ ◁ (permPow (F.obj j.2.2) j.2.1 σ).hom)) ∧
      ∀ b M, IsZero ((F.ihomPow b).obj
        ((StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _) μ ⋙
          hoPull (framedToRan x η)).obj M)) → IsZero ((F.ihomPow b).obj
        ((StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _) μ ⋙
          hoPull (framedToRan x η)).obj (A.left.obj M))) := by
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  obtain ⟨O', hO', ⟨u⟩⟩ :=
    exists_tensorTuple_relabel_iso (isCoCartesianFamily_moduleFamilyProj k) hO m
  obtain ⟨A, hA, hA₁, hA₂⟩ := exists_powerProductsLift hH hη hL (adj (hoObj O')) (hθ _)
    (P := fun i : κ × ℤ => (tuplePush (a i.1))⟦i.2⟧)
    (fun i => (nonempty_shift_tuplePush_iso (a i.1) i.2).some) eF (hθ' _)
    (factorsFiniteSums_of_mem_crystalClasses hη hH hL hO) Equiv.ulift.symm u
  refine ⟨A.ofIso (tensorPowCongr e.symm (m + 1)), hA₁.congr e.symm, fun j σ => (hA₂ j σ).ofIso _,
    fun b M h => ?_⟩
  have hA' : (A.ofIso (tensorPowCongr e.symm (m + 1))).left = A.left := rfl
  rw [hA', hA]
  exact isZero_ihomPow_integral adj hθ hH hη hL ha eF hμ hG hI hone hb hT hτ hO' h

end SatakeTheory.CoarseFunctor

end
