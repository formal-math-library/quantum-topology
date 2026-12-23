import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.FrameTelescopes
import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.StructureSheafImages
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.SheafFunctor
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ReachedLabels

/-!
# Values at the sheaves of closed points

The inverse image of the sheaf of a closed point along a map of local systems has values of a
Langlands functor, and these are reached from products of labels.

## Main results

* `SatakeTheory.MainEquivalence.LanglandsDatum.reachedObjects_isLabelProduct`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial SSet InfinityCat DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsTheory LanglandsSpectral Limits Pretriangulated
  DerivedGeometry.Prestack HopfAlgebra SatakeTheory.Parabolic SatakeTheory.CoarseFunctor
  MonoidalCategory _root_.MainEquivalence
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {P : HopfAlgebra.Pinning k H Λ} {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}

/-- **Values at the sheaf of a closed point** are reached from products of labels. -/
theorem LanglandsDatum.reachedObjects_isLabelProduct [Algebra.FiniteType k H]
    (E : LanglandsDatum X P Pd) (hGd : HopfAlgebra.IsReductive k Hd) {H₀ : Type u} [CommRing H₀]
    [HopfAlgebra k H₀] [Algebra.FiniteType k H₀] [ConnectedSpace (PrimeSpectrum H₀)]
    (hH₀ : HopfAlgebra.IsReductive k H₀) {BG : Prestack k} {η : classifyingPoints k H₀ ⟶ BG.obj}
    (hη : IsClassifyingStack k H₀ η) (x : point k ⟶ schemeDeRham X) {G₀ : _}
    (hG₀ : IsRealisation η G₀) (q : E.BG ⟶ BG)
    {f : Over.mk (nerveMap (localSystemAlgebras X H₀) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
      (localSystems X BG).obj} {A : LocalSystemPoint X ((Spec (.of H₀)).asOver (Spec (.of k)))}
    (hA : Function.Bijective (algebraMap k A.toBunPoint.algebra)) {N : _}
    (hN : IsPointSheaf (localSystems X BG) (localSystemPoint f A).pt N) (i : ℤ) :
    reachedObjects (fun N => IsLabelProduct x hG₀.sheaves ((toColours _).obj N))
      (hoPull (localSystemsMap X q) ⋙ E.e) (E.vacuum⟦i⟧) N := by
  have : Algebra.Smooth k Hd := hGd.1
  have : Algebra.Smooth k H₀ := hH₀.1
  have hY := isPerfectArtinStack_localSystems (X := X) hGd E.isClassifyingStack
  have hY₀ := isPerfectArtinStack_localSystems (X := X) hH₀ hη
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_halfTwisted E.L) (isCocomplete_halfTwisted E.L)
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_qcoh (localSystems X E.BG)) hY.2.1.2.1
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_halfTwisted E.L)
    (hD := isStableCategory_qcoh (localSystems X E.BG)) E.preservesSmallColimits
  have := FurtherTheory.StableHomotopy.preservesCoproducts
    (hC := isStableCategory_halfTwisted E.L) (hD := isStableCategory_qcoh (localSystems X E.BG))
    (isCocomplete_halfTwisted E.L) E.preservesSmallColimits
  let := E.adj.leftAdjointCommShift ℤ
  have := E.adj.commShift_of_rightAdjoint ℤ
  have := E.adj.isTriangulated_leftAdjoint
  have (J : Type u) : PreservesColimitsOfShape (Discrete J) E.e :=
    E.adj.leftAdjoint_preservesColimits.1
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_qcoh (localSystems X BG))
    (hD := isStableCategory_qcoh (localSystems X E.BG))
    (preservesSmallColimits_underlyingPullback_field (localSystemsMap X q))
  have := FurtherTheory.StableHomotopy.preservesCoproducts
    (hC := isStableCategory_qcoh (localSystems X BG))
    (hD := isStableCategory_qcoh (localSystems X E.BG)) hY₀.2.1.2.1
    (preservesSmallColimits_underlyingPullback_field (localSystemsMap X q))
  exact SatakeTheory.MainEquivalence.reachedObjects_isLabelProduct x hH₀ hη
    hG₀.isRepresentationClass_sheaves hA hN ((factorsFiniteSums _).le_shift i _
      (Triangulated.factorsFiniteSums_obj E.adj (factorsFiniteSums_structureSheaf hY)))

end SatakeTheory.MainEquivalence

end
