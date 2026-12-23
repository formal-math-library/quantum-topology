import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.AffineImages
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.LocalSystems
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.PointCoproducts
import Canon.Lemmas.MainEquivalence.Parabolic.LeviData

/-!
# Direct images along maps of perfect stacks

Let `f : Y → Z` be a map of perfect Artin stacks.  Direct images along `f` preserve coproducts.  So
a localizing subcategory of sheaves on `Z` with all direct images from the images of the points of
`Y` over fields contains the direct images of the sheaves that these points generate.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, 3.10.

## Main results

* `SatakeTheory.MainEquivalence.preservesCoproducts_of_underlyingPullback`: direct images preserve
  coproducts.
* `SatakeTheory.MainEquivalence.obj_of_pointImages_le`: direct images in a localizing subcategory.
* `SatakeTheory.MainEquivalence.obj_of_isLeviDatum`: the local systems of a Levi subgroup.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Opposite Simplicial SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack ClassicalLanglands LanglandsStatement LanglandsSpectral
  _root_.MainEquivalence

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] DivisionRing.toRatAlgebra

section

variable {k : Type u} [Field k] [CharZero k] {Y Z : Prestack k} (hY : IsPerfectArtinStack Y)
  (hZ : IsPerfectArtinStack Z) (f : Y ⟶ Z)
  {R : StableHomotopy (isStableCategory_qcoh Y) ⥤ StableHomotopy (isStableCategory_qcoh Z)}
  (adj : StableHomotopy.map (isStableCategory_qcoh Z) (isStableCategory_qcoh Y)
    (underlyingPullback f) ⊣ R)

include hY hZ adj

/-- **Direct images along maps of perfect Artin stacks preserve coproducts.** -/
theorem preservesCoproducts_of_underlyingPullback (J : Type u) :
    PreservesColimitsOfShape (Discrete J) R := by
  have hQ : SSet.IsCocomplete.{u} (QCoh Z : SSet.{u + 1}) := hZ.2.1.2.1
  have hM : SSet.IsCocomplete.{u} (QCoh Y : SSet.{u + 1}) := hY.2.1.2.1
  have : HasCoproducts.{u} (StableHomotopy (isStableCategory_qcoh Z)) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} hQ
  have : HasCoproducts.{u} (StableHomotopy (isStableCategory_qcoh Y)) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} hM
  obtain ⟨-, ι, S, hS, hdet⟩ := StableHomotopy.hasCompactGenerators.{u}
    (hC := isStableCategory_qcoh Z) hZ.2.1
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u} (hC := isStableCategory_qcoh Z)
    (hD := isStableCategory_qcoh Y) (preservesSmallColimits_underlyingPullback_field f)
  have := adj.right_adjoint_additive
  have hS' (p : ι × ℤ) := ObjectProperty.le_shift _ p.2 _ (hS p.1)
  refine CoarseFunctor.preservesCoproducts_of_compact.{u} adj (fun p : ι × ℤ => (S p.1)⟦p.2⟧)
    (fun p n => ⟨(p.1, p.2 + n), ⟨(shiftFunctorAdd _ p.2 n).app _⟩⟩)
    (fun Z hZ => hdet Z fun i n => hZ (i, n)) hS' (fun p => ?_) J
  exact (StableHomotopy.isCardinalCompact_iff hM _).1 ((hY.2.2 _).2
    (LanglandsSpectral.isDualisable_underlyingPullback _ ((hZ.2.2 _).1
      ((StableHomotopy.isCardinalCompact_iff hQ _).2 (hS' p)))))

/-- **Direct images lie in a localizing subcategory** with the direct images from the points. -/
theorem obj_of_pointImages_le (𝒢 : ObjectProperty (StableHomotopy (isStableCategory_qcoh Z)))
    [𝒢.IsLocalizing.{u}]
    (h : ∀ (K : CommAlgCat.{u} k) (z : Y.points _⦋0⦌), IsField K →
      Y.proj.app _ z = (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ K) → pointImages Z ((Hom.points f).app _ z) ≤ 𝒢)
    {E : StableHomotopy (isStableCategory_qcoh Y)}
    (hE : ObjectProperty.localizingClosure.{u} (fieldImages Y) E) : 𝒢 (R.obj E) := by
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u} (hC := isStableCategory_qcoh Z)
    (hD := isStableCategory_qcoh Y) (preservesSmallColimits_underlyingPullback_field f)
  let := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  have := adj.isTriangulated_rightAdjoint
  have hR := preservesCoproducts_of_underlyingPullback hY hZ f adj
  have : (𝒢.inverseImage R).IsLocalizing.{u} :=
    { isClosedUnderCoproducts := fun _ => ⟨fun _ ⟨p⟩ => 𝒢.prop_of_isColimit
        (isColimitOfPreserves R p.isColimit) fun j => p.prop_diag_obj j⟩ }
  refine hE (𝒢.inverseImage R) inferInstance ?_
  rintro N ⟨K, T, t, σ, G, adj', M, hK, ht, hKt, ⟨i⟩⟩
  refine 𝒢.prop_of_iso (R.mapIso i).symm (h K ((Hom.points σ).app _ t) hK ?_ _
    (pointImages_obj (σ := σ ≫ f) ht (SSet.Edge.id _)
      ⟨(SSet.Edge.InvStruct.invStructId _).ofEq rfl⟩ ((adj.comp adj').ofNatIsoLeft (eqToIso ?_)) M))
  · rw [← hKt, ← Hom.points_proj σ]
    rfl
  · exact (StableHomotopy.map_comp _ _).symm.trans
      (congrArg sheafMap (underlyingPullback_comp σ f).symm)

end

variable {k H A B Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing A] [HopfAlgebra k A]
  [CommRing B] [HopfAlgebra k B] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {l : Λ →+ ℤ} {π : H →ₐc[k] A} {ι : A →ₐc[k] B}
  {ρ : B →ₐc[k] A} {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ} (hD : IsLeviDatum P.torus l π ι ρ ζ)
  (hH : HopfAlgebra.IsReductive k H) {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {BG BM : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
  (hη : IsClassifyingStack k H η) {ηM : classifyingPoints k B ⟶ BM.obj}
  (hηM : IsClassifyingStack k B ηM) (g : BM ⟶ BG)

include hD hH hη hηM

/-- **Direct images from the local systems of a Levi subgroup** lie in a localizing subcategory with
the direct images from their points over fields. -/
theorem obj_of_isLeviDatum
    {R : StableHomotopy (isStableCategory_qcoh (localSystems X BM)) ⥤
      StableHomotopy (isStableCategory_qcoh (localSystems X BG))}
    (adj : StableHomotopy.map _ _ (underlyingPullback (localSystemsMap X g)) ⊣ R)
    (𝒢 : ObjectProperty (StableHomotopy (isStableCategory_qcoh (localSystems X BG))))
    [𝒢.IsLocalizing.{u}]
    (h : ∀ (K : CommAlgCat.{u} k) (z : (localSystems X BM).points _⦋0⦌), IsField K →
      (localSystems X BM).proj.app _ z = (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ K) → pointImages _ ((Hom.points (localSystemsMap X g)).app _ z) ≤ 𝒢)
    (E : StableHomotopy (isStableCategory_qcoh (localSystems X BM))) : 𝒢 (R.obj E) := by
  have := hD.finiteType
  have := hD.connectedSpace
  have hB := hD.isReductive hH
  have := hB.1
  have := hH.1
  exact obj_of_pointImages_le (isPerfectArtinStack_localSystems hB hηM)
    (isPerfectArtinStack_localSystems hH hη) _ adj 𝒢 h
    (localizingClosure_fieldImages_localSystems hB hηM E)

end SatakeTheory.MainEquivalence
