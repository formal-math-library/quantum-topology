import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.LiftedBounds
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Bounds.Proofs.FamilySections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.FramedCompact
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.SectionsOverFrames
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.SystemSheaves

/-!
# Framed sheaves with bounds come from local systems

Let `x` be a point of a curve, and let `N` be a functor to the sheaves on bundles with a frame at
`x`.  A finite family of coordinates is given, and internal homomorphisms from the tensor powers of
its largest member lift along `N`.  If the sections over frames of each sheaf that a member kills
come from local systems, then so do those of the values of `N` that an exterior power of the largest
and a symmetric power of the smallest member kill.

## Main results

* `SatakeTheory.CoarseFunctor.exists_system_of_bounds`
-/

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Simplicial SSet
  InfinityCat DerivedGeometry DerivedGeometry.Prestack Limits LanglandsStatement LanglandsSpectral
  LanglandsSpectral.RankOne ClassicalLanglands SatakeTheory.Tori BraidRep Pretriangulated
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)
open CategoryTheory.Triangulated.CompactLocalizing (finitelySupported_of_factorsFiniteSums)

namespace SatakeTheory.CoarseFunctor

open FramedFamily

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {x : (algebraPoints X).sections} {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {B : Prestack k} {η : classifyingPoints k H ⟶ B.obj} (hη : IsClassifyingStack k H η)
  [MonoidalClosed (StableHomotopy (isStableCategory_qcoh ((framedBundles x η).obj (all x))))]
  {ι : Type*} [DecidableEq ι] [Fintype ι] {C : CoordinateFamily
    (StableHomotopy (isStableCategory_qcoh ((framedBundles x η).obj (all x)))) ι}
  (hC : factorsFiniteSums.{u} _ (C.obj Finset.univ))
  (hC' : ∀ a b, NoNegativeMaps (tensorPow (C.obj Finset.univ) a) (tensorPow (C.obj ∅) b))
  {K : StableHomotopy (isStableCategory_qcoh ((framedBundles x η).obj (all x)))}
  (hK : factorsFiniteSums.{u} _ K)
  (hK' : ∀ {N} {I : Finset ι}, IsZero ((ihom K).obj N) → IsZero ((ihom (C.obj I)).obj N) →
    ∀ {Q : (QCoh (ranSpread X B) : SSet.{u + 1}) _⦋0⦌}, IsSectionsOverFrames x η N (hoObj Q) →
      ∃ (M : (QCoh (localSystems X B) : SSet.{u + 1}) _⦋0⦌)
        (θ : Edge ((underlyingPullback (ranEvaluation X B)).app _ Q)
          ((underlyingPullback (prod.fst (localSystems X B) (ranSpace X))).app _ M)),
        ∀ Z, Function.Bijective (pullbackThen (ranEvaluation X B) (edgeHo θ) Z))
  {𝒞 : Type*} [Category* 𝒞] [HasShift 𝒞 ℤ] [HasZeroObject 𝒞] [Preadditive 𝒞]
  [∀ n : ℤ, (shiftFunctor 𝒞 n).Additive] [Pretriangulated 𝒞] [IsTriangulated 𝒞]
  [HasCoproducts.{u} 𝒞]
  {N : 𝒞 ⥤ StableHomotopy (isStableCategory_qcoh ((framedBundles x η).obj (all x)))}
  [N.CommShift ℤ] [N.IsTriangulated] [PreservesColimitsOfShape (Discrete (ULift.{u} ℕ)) N]
  (hN : ∀ F, IsZero ((ihom K).obj (N.obj F)))
  {κ : Type*} {E : κ → StableHomotopy (isStableCategory_qcoh ((framedBundles x η).obj (all x)))}
  (hE : ∀ i, factorsFiniteSums.{u} _ (E i))
  (hE' : ∀ Y, (∀ i (n : ℤ) (f : (E i)⟦n⟧ ⟶ Y), f = 0) → IsZero Y)
  {R : ∀ n, HomLift (fun j : (κ × ℤ) × ℕ × Finset ι =>
    (E j.1.1)⟦j.1.2⟧ ⊗ tensorPow (C.obj j.2.2) j.2.1) N (tensorPow (C.obj Finset.univ) n)}
  (hR : ∀ n, (R n).LiftsPerm)
  (hR' : ∀ n j σ, (R n).NaturalAlong j ((E j.1.1)⟦j.1.2⟧ ◁ (permPow (C.obj j.2.2) j.2.1 σ).hom))
  (hleft : ∀ n a F, IsZero ((C.ihomPow a).obj (N.obj F)) →
    IsZero ((C.ihomPow a).obj (N.obj ((R n).left.obj F))))

include hH hη hC hC' hK hK' hN hE hE' hR hR' hleft

/-- **Framed sheaves with bounds come from local systems.** -/
theorem exists_system_of_bounds {r s : ℕ} {F : 𝒞}
    (hr : IsZero ((ihom (altPow (C.obj Finset.univ) (r + 1))).obj (N.obj F)))
    (hs : IsZero ((ihom (symPow (C.obj ∅) (s + 1))).obj (N.obj F))) :
    ∃ Q : (QCoh (ranSpread X B) : SSet.{u + 1}) _⦋0⦌,
      IsSectionsOverFrames x η (N.obj F) (hoObj Q) ∧
      ∃ (M : (QCoh (localSystems X B) : SSet.{u + 1}) _⦋0⦌)
        (θ : Edge ((underlyingPullback (ranEvaluation X B)).app _ Q)
          ((underlyingPullback (prod.fst (localSystems X B) (ranSpace X))).app _ M)),
        ∀ Z, Function.Bijective (pullbackThen (ranEvaluation X B) (edgeHo θ) Z) := by
  have hL := isPerfectArtinStack_localSystems (X := X) hH hη
  have he := (isAffineMorphism_trivialTorsor hη).1
  obtain ⟨P, _, _, -, -, hP⟩ := exists_isTriangulated_systems X hη hL
  obtain ⟨Ψ, hΨ, hΨ'⟩ := exists_sectionsOverFrames x hH hη
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_qcoh ((framedBundles x η).obj (all x))) (isCocomplete_qcoh _)
  obtain ⟨_, _⟩ := FurtherTheory.StableHomotopy.exists_isTriangulated_map.{u, u + 1}
    (hC := isStableCategory_qcoh ((framedBundles x η).obj (all x)))
    (hD := isStableCategory_qcoh (ranSpread X B)) hΨ
  have h₁ := FramedConvolution.preservesCoproducts_ihom hη hH hL he hK (ULift.{u} ℕ)
  have h₂ (I) := FramedConvolution.preservesCoproducts_ihom_obj hη hH hL he hC I (ULift.{u} ℕ)
  refine ⟨Ψ.app _ (N.obj F).as.as, hΨ' (N.obj F).as.as, (hP _).1 ?_⟩
  let U := killedBy (fun _ : Unit => ihom K) [()]
  have h₃ : U.IsTriangulated := inferInstance
  have h₄ : U.IsClosedUnderIsomorphisms := inferInstance
  have h₅ : U.IsClosedUnderColimitsOfShape (Discrete (ULift.{u} ℕ)) := inferInstance
  exact CoordinateFamily.prop_of_lift.{u} C (fun hi => C.isSymExact_coeff hη hH hL hC' hi)
    (fun i n => finitelySupported_of_factorsFiniteSums
      ((factorsFiniteSums.{u} _).le_shift n _ (hE i))) hE' hR hR' hleft U
    (P.inverseImage (StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_qcoh _) Ψ))
    (fun I Y hY => ((ihom _).map_isZero hY).of_iso ((ihomComm _ _).app Y))
    (fun I Y hY hI => (hP _).2 (hK' hY hI (hΨ' Y.as.as))) hN hr hs

end SatakeTheory.CoarseFunctor
