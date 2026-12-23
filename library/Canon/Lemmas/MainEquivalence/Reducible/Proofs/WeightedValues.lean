import Canon.Lemmas.MainEquivalence.ConstantRank.Proofs.UnitPoints
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.LeviImages
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.EdgeParts
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.UnitColour

/-!
# Sheaves of weights other than zero on the local systems of a Levi subgroup

Let `M` be the Levi subgroup of two opposite parabolic subgroups of a reductive group `G`.  On a
smooth projective curve a localizing subcategory of the sheaves on the `G`-local systems with the
edges of both parabolic subgroups contains the direct images of the sheaves on the `M`-local systems
that are built from colours of weights other than zero.  There are no maps from the structure sheaf
to them.

## Main results

* `SatakeTheory.MainEquivalence.prop_obj_of_weights`: the direct images.
* `SatakeTheory.MainEquivalence.eq_zero_of_weights`: a left adjoint of a Langlands functor has no maps
  from the vacuum object to them.
-/

noncomputable section

universe u

open CategoryTheory Limits Pretriangulated Triangulated AlgebraicGeometry SSet InfinityCat
  ClassicalLanglands DerivedGeometry DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral
  SatakeTheory.CoarseFunctor _root_.MainEquivalence ZeroObject

open Triangulated.CompactThick (factorsFiniteSums)

namespace SatakeTheory.MainEquivalence

/-- The objects of small weights form a localizing subcategory, if the generators are compact. -/
theorem isLocalizing_weightsLE {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
    [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    [HasCoproducts.{u} C] {I : Type u} {G : I → C} (hG : ∀ i, factorsFiniteSums.{u} C (G i))
    {d : I → ℤ} {b : ℤ} : (weightsLE G d b).IsLocalizing.{u} := by
  have : (weightsLE G d b).IsTriangulated := by unfold weightsLE; infer_instance
  have : (weightsLE G d b).IsClosedUnderIsomorphisms := by unfold weightsLE; infer_instance
  exact { isClosedUnderCoproducts := isClosedUnderColimitsOfShape_weightsLE hG b }

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H Λ : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
  {l : Λ →+ ℤ} {π : H →ₐc[k] A} {ι : A →ₐc[k] B} {ρ : B →ₐc[k] A}
  {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ} {BG BM : Prestack k}
  {η : classifyingPoints k H ⟶ BG.obj} {ηM : classifyingPoints k B ⟶ BM.obj}
  (hH : HopfAlgebra.IsReductive k H) (hη : IsClassifyingStack k H η)
  (hηM : IsClassifyingStack k B ηM) {T : HopfAlgebra.BorelTorus k H Λ}
  (hD : IsLeviDatum T.torus l π ι ρ ζ) (D : ParabolicStack π ι ρ η ηM)
  (x : point k ⟶ schemeDeRham X)

include hH hηM hD D x

/-- There are no maps from the structure sheaf to a colour of negative weight. -/
theorem eq_zero_of_isWeightColour_of_neg {d : ℤ} (hd : d < 0) {E : _}
    (hE : IsWeightColour X ηM ζ d E) (n : ℤ)
    (f : (unitObject (localSystems X BM))⟦n⟧ ⟶ E) : f = 0 := by
  have := hD.finiteType
  have := hD.connectedSpace
  have hB := hD.isReductive hH
  have := hB.1
  obtain ⟨I, E₀, d₀, hE₀, hc, h₀⟩ := exists_weightGenerators X hH hD hηM
  have hO := factorsFiniteSums_structureSheaf (isPerfectArtinStack_localSystems hB hηM (X := X))
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_qcoh (localSystems X BM)) (isCocomplete_qcoh _)
  have := isLocalizing_weightsLE (fun _ : PUnit.{u + 1} => hO) (d := fun _ => 0) (b := -1)
  refine (weightsLE_iff _ _ _ _).1 (hE.prop_of_compact hB hηM (weightsLE (fun _ : PUnit.{u + 1} =>
    hoObj (structureSheaf (localSystems X BM))) (fun _ => 0) (-1)) fun E₁ h₁ c₁ =>
      (weightsLE_iff _ _ _ _).2 fun _ _ => ?_) ⟨⟩ (by simp) n f
  exact (weightsLE_iff _ _ _ _).1 (weightsLE_and_of_isWeightColour hH hηM hD D x (I := Option I)
    (E := fun o => o.elim (hoObj (structureSheaf (localSystems X BM))) E₀)
    (d := fun o => o.elim 0 d₀)
    (by rintro (_ | i); exacts [isWeightColour_structureSheaf hηM ζ x, hE₀ i])
    (by rintro (_ | i); exacts [hO, hc i]) (fun Z hZ => h₀ Z fun i => hZ (some i)) h₁ c₁).2 none hd

include hη

/-- Direct images of a colour of negative weight. -/
theorem prop_obj_of_isWeightColour_of_neg
    (𝒢 : ObjectProperty (StableHomotopy (isStableCategory_qcoh (localSystems X BG))))
    [𝒢.IsLocalizing.{u}] (h : D.HasEdges X x ζ 𝒢) {d : ℤ} (hd : d < 0) {E : _}
    (hE : IsWeightColour X ηM ζ d E) {R : _}
    (a : inverseImage (localSystemsMap X (D.ofLevi ≫ D.toWhole)) ⊣ R) : 𝒢 (R.obj E) := by
  have := hD.finiteType
  have := hD.connectedSpace
  have hB := hD.isReductive hH
  have := hB.1
  obtain ⟨I, E₀, d₀, hE₀, hc, h₀⟩ := exists_weightGenerators X hH hD hηM
  have g := areHeadedGenerators_reducedSystems hH hD hηM D x hE₀ hc h₀
  have : LocallySmall.{u} (StableHomotopy (isStableCategory_qcoh (localSystems X BM))) :=
    (StableHomotopy.hasCompactGenerators.{u} (hC := isStableCategory_qcoh _)
      (isPerfectArtinStack_localSystems hB hηM).2.1).1
  let t := toReducedSystems (X := X) x D.ofLevi
  have := g.isLeftAdjoint (isStableCategory_qcoh (localSystems X BM))
    (preservesSmallColimits_underlyingPullback_field t)
  obtain ⟨Q, ⟨b⟩, -⟩ := exists_push_toWholeSystems hH hD hη hηM D x
  let b' := Adjunction.ofIsLeftAdjoint (inverseImage t)
  have hq : inverseImage (D.toWholeSystems X x) ⋙ inverseImage t =
      inverseImage (localSystemsMap X (D.ofLevi ≫ D.toWhole)) := by
    rw [← D.toReducedSystems_comp_toWholeSystems]
    exact (StableHomotopy.map_comp _ _).symm.trans (congrArg _
      (Prestack.underlyingPullback_comp _ _).symm)
  have hz := isZero_zero (StableHomotopy (isStableCategory_qcoh (reducedSystems x D.ofLevi)))
  obtain ⟨Z, u, v, hT⟩ := distinguished_cocone_triangle (0 : (inverseImage t).obj 0 ⟶ E)
  obtain ⟨i⟩ : Nonempty (E ≅ Z) := ⟨@asIso _ _ _ _ u ((Triangle.isZero₁_iff_isIso₂ _ hT).1
    ((inverseImage t).map_isZero hz))⟩
  obtain ⟨Z', u', v', hT', hZ'⟩ := trW_of_hasEdges hH hη hηM hD D x 𝒢 h
    (Y := 0) (fun 𝒬 _ _ => 𝒬.prop_of_isZero hz) (ObjectProperty.trW.mk _ hT
      (fun 𝒬 _ h𝒬 => 𝒬.prop_of_iso i (h𝒬 _ ⟨d, hd, hE⟩))) b b'
  have := b.right_adjoint_additive
  exact 𝒢.prop_of_iso ((((b.comp b').ofNatIsoLeft (eqToIso hq)).rightAdjointUniq a).app E)
    (𝒢.ext_of_isTriangulatedClosed₂ _ hT' (𝒢.prop_of_isZero (Q.map_isZero hz)) hZ')

variable {A' : Type u} [CommRing A'] [HopfAlgebra k A'] {π' : H →ₐc[k] A'} {ι' : A' →ₐc[k] B}
  {ρ' : B →ₐc[k] A'} {ζ' : B →ₐc[k] AddMonoidAlgebra k ℤ}
  (hD' : IsLeviDatum T.torus (-l) π' ι' ρ' ζ') (hι : ι'.comp π' = ι.comp π)
  (D' : ParabolicStack π' ι' ρ' η ηM)

include hD' hι

/-- **Direct images of sheaves of weights other than zero** lie in a localizing subcategory with the
edges of two opposite parabolic subgroups, and have no sections. -/
theorem prop_obj_of_weights
    (𝒢 : ObjectProperty (StableHomotopy (isStableCategory_qcoh (localSystems X BG))))
    [𝒢.IsLocalizing.{u}] (h : D.HasEdges X x ζ 𝒢) (h' : D'.HasEdges X x ζ' 𝒢) {N : _}
    (hN : (ObjectProperty.localizingClosure.{u} fun E : StableHomotopy (isStableCategory_qcoh
      (localSystems X BM)) => ∃ d ≠ 0, IsWeightColour X ηM ζ d E) N) {R : _}
    (a : inverseImage (localSystemsMap X (D.ofLevi ≫ D.toWhole)) ⊣ R) :
    𝒢 (R.obj N) ∧ ∀ (n : ℤ) (f : unitObject (localSystems X BM) ⟶ N⟦n⟧), f = 0 := by
  have := hD.finiteType
  have := hD.connectedSpace
  have hB := hD.isReductive hH
  have := hB.1
  have := hH.1
  have hY := isPerfectArtinStack_localSystems hB hηM (X := X)
  have hO := factorsFiniteSums_structureSheaf hY
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_qcoh (localSystems X BM)) (isCocomplete_qcoh _)
  have := isLocalizing_weightsLE (fun _ : PUnit.{u + 1} => hO) (d := fun _ => 0) (b := -1)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh _)
    (hD := isStableCategory_qcoh _) (preservesSmallColimits_underlyingPullback_field
      (localSystemsMap X (D.ofLevi ≫ D.toWhole)))
  let := a.rightAdjointCommShift ℤ
  have := a.commShift_of_leftAdjoint ℤ
  have := a.isTriangulated_rightAdjoint
  have (J : Type u) := preservesCoproducts_of_underlyingPullback hY
    (isPerfectArtinStack_localSystems hH hη) _ a J
  have := 𝒢.isLocalizing_inverseImage R
  have hq := Tori.isInducedClassifyingMap_comp D.isInduced_ofLevi D.isInduced_toWhole
  have hq' := Tori.isInducedClassifyingMap_comp D'.isInduced_ofLevi D'.isInduced_toWhole
  obtain ⟨i⟩ := nonempty_inverseImage_iso (areNaturallyEquivalentOver_localSystemsMap X
    (Tori.areNaturallyEquivalentOver_of_induced hηM hη hq (hι ▸ hq')))
  refine ⟨hN (𝒢.inverseImage R) inferInstance ?_, fun n f => (shiftFunctor _ (-n)).map_injective
    ((cancel_mono ((shiftFunctorCompIsoId _ n (-n) (add_neg_cancel n)).hom.app N)).1 ?_)⟩
  · rintro E ⟨d, hd, hE⟩
    obtain hd | hd := hd.lt_or_gt
    · exact prop_obj_of_isWeightColour_of_neg hH hη hηM hD D x 𝒢 h hd hE a
    · exact prop_obj_of_isWeightColour_of_neg hH hη hηM hD' D' x 𝒢 h' (neg_neg_of_pos hd)
        (IsWeightColour.neg hD hD' hι hE) (a.ofNatIsoLeft i)
  · rw [Functor.map_zero, zero_comp]
    refine (weightsLE_iff _ _ _ _).1 (hN (weightsLE (fun _ : PUnit.{u + 1} => _) (fun _ => 0) (-1))
      inferInstance ?_) ⟨⟩ (by simp) _ _
    rintro E ⟨d, hd, hE⟩
    refine (weightsLE_iff _ _ _ _).2 fun _ _ n f => ?_
    obtain hd | hd := hd.lt_or_gt
    · exact eq_zero_of_isWeightColour_of_neg hH hηM hD D x hd hE n f
    · exact eq_zero_of_isWeightColour_of_neg hH hηM hD' D' x (neg_neg_of_pos hd)
        (IsWeightColour.neg hD hD' hι hE) n f

/-- **Sheaves of weights other than zero have no values**: there are no maps from the vacuum object
to their direct images. -/
theorem eq_zero_of_weights {K : Type u} [CommRing K] [HopfAlgebra k K]
    {L : StackLine (bunStack X (hopfGroup k K))}
    {c : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG)}
    (hc : SSet.PreservesSmallColimits.{u} c)
    {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
      StableHomotopy (isStableCategory_halfTwisted L)}
    (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_qcoh (localSystems X BG)) c)
    (h : D.HasEdges X x ζ (unitBijective e)) (h' : D'.HasEdges X x ζ' (unitBijective e)) {N : _}
    (hN : (ObjectProperty.localizingClosure.{u} fun E : StableHomotopy (isStableCategory_qcoh
      (localSystems X BM)) => ∃ d ≠ 0, IsWeightColour X ηM ζ d E) N) {R : _}
    (a : inverseImage (localSystemsMap X (D.ofLevi ≫ D.toWhole)) ⊣ R) {i : ℤ}
    (f : e.obj (hoObj (structureSheaf (localSystems X BG))) ⟶ (e.obj (R.obj N))⟦i⟧) : f = 0 := by
  obtain ⟨_, _, _⟩ := exists_isLocalizing_unitBijective hH hη hc adj
  obtain ⟨h₁, h₂⟩ := prop_obj_of_weights hH hη hηM hD D x hD' hι D' (unitBijective e) h h' hN a
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh _)
    (hD := isStableCategory_qcoh _) (preservesSmallColimits_underlyingPullback_field
      (localSystemsMap X (D.ofLevi ≫ D.toWhole)))
  let := a.rightAdjointCommShift ℤ
  have := a.right_adjoint_additive
  obtain ⟨g, hg⟩ : ∃ g : unitObject (localSystems X BG) ⟶ (R.obj N)⟦i⟧,
      e.map g = f ≫ (e.commShiftIso i).inv.app _ := (h₁ i).2 _
  have hv : (a.homEquiv _ _).symm (g ≫ (R.commShiftIso i).inv.app N) = 0 :=
    (cancel_epi (eqToHom (hoPull_obj_unitObject _).symm)).1 ((h₂ i _).trans comp_zero.symm)
  have hg' : g = 0 := by
    rw [← cancel_mono ((R.commShiftIso i).inv.app N), zero_comp,
      ← (a.homEquiv _ _).apply_symm_apply (g ≫ _), hv, a.homEquiv_unit, Functor.map_zero, comp_zero]
  refine (cancel_mono ((e.commShiftIso i).inv.app _)).1 (hg.symm.trans ?_)
  rw [hg', Functor.map_zero, zero_comp]

end SatakeTheory.MainEquivalence

end
