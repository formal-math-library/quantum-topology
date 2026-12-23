import Canon.Lemmas.MainEquivalence.Doubled.Proofs.HasSwap
import Canon.Lemmas.MainEquivalence.Doubled.Proofs.PointSheaf
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.AffineImages
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.LeviSheaves
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.KeptArrows

/-!
# The swap for other classifying stacks

The swap is a statement on values at a doubled local system, which is the image of a local system of
`G`.  The direct image of the sheaf of a point is the sheaf of its image.  So it suffices to compare
values at direct images, for any one choice of the classifying stack.

## Main results

* `SatakeTheory.MainEquivalence.IsPointSheaf.nonempty_iso`: direct images of sheaves of points.
* `SatakeTheory.MainEquivalence.exists_hoPull_localSystemsMap_adjunction`: direct images of local
  systems.
* `SatakeTheory.MainEquivalence.hasSwap_of_comesFrom`: the swap from values at direct images.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial SSet InfinityCat DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsTheory LanglandsSpectral DerivedGeometry.Prestack
  HopfAlgebra SatakeTheory.CoarseFunctor _root_.MainEquivalence

namespace SatakeTheory.MainEquivalence

section Points

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] DivisionRing.toRatAlgebra

/-- The direct image of the sheaf of a point is the sheaf of its image. -/
theorem IsPointSheaf.nonempty_iso {Y Y' : Prestack k} {f : Y ⟶ Y'} {z : Y.points _⦋0⦌}
    {N : StableHomotopy (isStableCategory_qcoh Y)} (hN : IsPointSheaf Y z N)
    {R : StableHomotopy (isStableCategory_qcoh Y) ⥤ StableHomotopy (isStableCategory_qcoh Y')}
    (a : hoPull f ⊣ R) {W : StableHomotopy (isStableCategory_qcoh Y')}
    (hW : IsPointSheaf Y' ((Hom.points f).app _ z) W) : Nonempty (W ≅ R.obj N) := by
  obtain ⟨G, b, ⟨i⟩⟩ := hN
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Y.property
  have := quasicategory_of_leftFibrations Y'.property
  let s := pointSlice.toBase Y z
  obtain ⟨y, hy, hz, h⟩ : ∃ y, y = (Hom.points f).app _ z ∧
      ∃ e : SSet.Edge y ((Hom.points (s ≫ f)).app _ (pointSlice.identityPoint Y z)),
        Y'.points.IsInvertibleEdge e.edge :=
    ⟨_, congrArg _ (pointSlice.toBase_identityPoint Y z), .id _,
      (isInvertibleEdge_iff_edge _).1 (isInvertibleEdge_id _)⟩
  rw [← hy] at hW
  obtain ⟨G', b', ⟨i'⟩⟩ := hW
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
  obtain ⟨E, hE', hE⟩ := exists_isEquivalence_comp_toBase (s ≫ f)
    (HomInitial.isStronglyInitial_identity z) hz h
  let F := hoPull E
  have : F.IsEquivalence :=
    StableHomotopy.isEquivalence_map (isEquivalence_underlyingPullback_of_isEquivalence E hE)
  have h' : hoPull (pointSlice.toBase Y' y) ⋙ F = hoPull f ⋙ hoPull s :=
    (sheafPullback_comp _ _).symm.trans
      ((congrArg sheafPullback hE').trans (sheafPullback_comp _ _))
  have c : hoPull (pointSlice.toBase Y' y) ⋙ F ⊣ G ⋙ R := (a.comp b).ofNatIsoLeft (eqToIso h'.symm)
  let c' : hoPull (pointSlice.toBase Y' y) ⊣ F ⋙ G ⋙ R := (c.comp
    F.asEquivalence.symm.toAdjunction).ofNatIsoLeft (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ F.asEquivalence.unitIso.symm ≪≫ Functor.rightUnitor _)
  exact ⟨i' ≪≫ (b'.rightAdjointUniq c').app _ ≪≫
    eqToIso (congrArg (G ⋙ R).obj (hoPull_obj_unitObject E)) ≪≫ R.mapIso i.symm⟩

end Points

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {P : HopfAlgebra.Pinning k H Λ} {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}

section ComesFrom

variable {D : LanglandsDatum X P Pd} {Y Y' : Prestack k} {q : D.LS ⟶ Y} {q' : D.LS ⟶ Y'}
  {W W' : D.Sheaves} {i : ℤ} {x : D.Value W i}

theorem LanglandsDatum.ComesFrom.comp (h : LanglandsDatum.ComesFrom q x) (t : W ⟶ W') :
    LanglandsDatum.ComesFrom q (x ≫ (shiftFunctor _ i).map (D.e.map t)) := by
  obtain ⟨N, x', s, rfl⟩ := h
  exact ⟨N, x', s ≫ t, by simp⟩

theorem LanglandsDatum.ComesFrom.of_iso (h : LanglandsDatum.ComesFrom q x)
    {T : StableHomotopy (isStableCategory_qcoh Y) ⥤ StableHomotopy (isStableCategory_qcoh Y')}
    (j : hoPull q ≅ T ⋙ hoPull q') : LanglandsDatum.ComesFrom q' x := by
  obtain ⟨N, x', s, rfl⟩ := h
  refine ⟨T.obj N, x' ≫ (shiftFunctor _ i).map (D.e.map (j.hom.app N)), j.inv.app N ≫ s, ?_⟩
  rw [Category.assoc, ← Functor.map_comp, ← D.e.map_comp, Iso.hom_inv_id_app_assoc]

end ComesFrom

section Stacks

variable {U V T : Prestack k}

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
theorem hoPull_localSystemsMap_comp (g : U ⟶ V) (g' : V ⟶ T) :
    hoPull (localSystemsMap X (g ≫ g')) =
      hoPull (localSystemsMap X g') ⋙ hoPull (localSystemsMap X g) :=
  (congrArg sheafPullback (localSystemsMap_comp X g g')).trans (sheafPullback_comp _ _)

/-- Direct images exist on the local systems of reductive groups. -/
theorem exists_hoPull_localSystemsMap_adjunction {H₁ H₀ : Type u} [CommRing H₁] [HopfAlgebra k H₁]
    [CommRing H₀] [HopfAlgebra k H₀] [ConnectedSpace (PrimeSpectrum H₁)]
    [ConnectedSpace (PrimeSpectrum H₀)] {η₁ : classifyingPoints k H₁ ⟶ U.obj}
    {η₀ : classifyingPoints k H₀ ⟶ V.obj} (hH₁ : HopfAlgebra.IsReductive k H₁)
    (hH₀ : HopfAlgebra.IsReductive k H₀) (h₁ : IsClassifyingStack k H₁ η₁)
    (h₀ : IsClassifyingStack k H₀ η₀) (g : U ⟶ V) :
    ∃ R, Nonempty (hoPull (localSystemsMap X g) ⊣ R) := by
  have := quasicategory_dgAlgebra k
  have : Algebra.Smooth k H₁ := hH₁.1
  have : Algebra.Smooth k H₀ := hH₀.1
  have := quasicategory_qcoh (localSystems X U)
  have := quasicategory_qcoh (localSystems X V)
  have : (hoPull (localSystemsMap X g)).IsLeftAdjoint := isLeftAdjoint_hoFunctor_map
    (isPerfectArtinStack_localSystems hH₀ h₀).2.1.isPresentable
    (isPerfectArtinStack_localSystems hH₁ h₁).2.1.isPresentable
    (preservesSmallColimits_underlyingPullback_field _)
  exact ⟨_, ⟨.ofIsLeftAdjoint _⟩⟩

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- Induced maps of one homomorphism have isomorphic inverse images of sheaves. -/
theorem nonempty_hoPull_localSystemsMap_iso {H₁ H₀ : Type u} [CommRing H₁] [HopfAlgebra k H₁]
    [CommRing H₀] [HopfAlgebra k H₀] {η₁ : classifyingPoints k H₁ ⟶ U.obj}
    {η₀ : classifyingPoints k H₀ ⟶ V.obj} (h₁ : IsClassifyingStack k H₁ η₁)
    (h₀ : IsClassifyingStack k H₀ η₀) {φ : H₀ →ₐc[k] H₁} {g g' : U ⟶ V}
    (hg : IsInducedClassifyingMap φ η₁ η₀ g) (hg' : IsInducedClassifyingMap φ η₁ η₀ g') :
    Nonempty (hoPull (localSystemsMap X g) ≅ hoPull (localSystemsMap X g')) :=
  nonempty_inverseImage_iso (areNaturallyEquivalentOver_localSystemsMap X
    (Tori.areNaturallyEquivalentOver_of_induced h₁ h₀ hg hg'))

variable {H' : Type u} [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
  {Λ' : Type u} [AddCommGroup Λ'] [Module.Free ℤ Λ'] [Module.Finite ℤ Λ']
  {Hd' : Type u} [CommRing Hd'] [HopfAlgebra k Hd'] {P' : Pinning k H' Λ'}
  {Pd' : Pinning k Hd' (Module.Dual ℤ Λ')}
  {Z : Type u} [AddCommGroup Z] [Module.Free ℤ Z] [Module.Finite ℤ Z]
  [ConnectedSpace (PrimeSpectrum Hd)] [ConnectedSpace (PrimeSpectrum Hd')]
  (hGd : HopfAlgebra.IsReductive k Hd) (hGd' : HopfAlgebra.IsReductive k Hd')
  {M : DoubledGroup Z P Pd P' Pd'} (D : LanglandsDatum X P Pd) (E : LanglandsDatum X P' Pd')
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj} (hη : IsClassifyingStack k Hd η)
  {p₁ p₂ : E.BG ⟶ BG} {δ : BG ⟶ E.BG} (hp₁ : IsInducedClassifyingMap M.fst E.η η p₁)
  (hp₂ : IsInducedClassifyingMap M.snd E.η η p₂)
  (hδ : IsInducedClassifyingMap M.diagonal η E.η δ)

include hGd hGd' hη hp₁ hp₂ hδ in
/-- **The swap** does not depend on the classifying stack. -/
theorem hasSwap_of_comesFrom
    {f : Over.mk (nerveMap (localSystemAlgebras X Hd) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
      D.LS.obj}
    (h : ∀ {f : Over.mk (nerveMap (localSystemAlgebras X Hd) ≫
        animatedAlgebras.ofAlgebraFunctor k) ⟶ (localSystems X BG).obj}
      {A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))},
      Function.Bijective (algebraMap k A.toBunPoint.algebra) → ∀ {N : _},
      IsPointSheaf (localSystems X BG) (localSystemPoint f A).pt N →
      ∀ {R : _} (_ : hoPull (localSystemsMap X δ) ⊣ R) {i : ℤ} {x : E.Value (R.obj N) i},
        LanglandsDatum.ComesFrom (localSystemsMap X p₁) x →
          LanglandsDatum.ComesFrom (localSystemsMap X p₂) x) : M.HasSwap D E f := by
  intro q₁ q₂ d h₁ h₂ hd A hA _ W hW i x hx
  obtain ⟨r, hr⟩ := exists_inducedMap D.isClassifyingStack hη (.id k Hd)
  obtain ⟨r', hr'⟩ := exists_inducedMap hη D.isClassifyingStack (.id k Hd)
  obtain ⟨Q, ⟨b⟩⟩ := exists_hoPull_localSystemsMap_adjunction (X := X) hGd hGd D.isClassifyingStack
    hη r
  obtain ⟨R, ⟨a⟩⟩ := exists_hoPull_localSystemsMap_adjunction (X := X) hGd hGd' hη
    E.isClassifyingStack δ
  obtain ⟨N₁, hN₁⟩ := exists_isPointSheaf hGd D (f := f) A
  have : Algebra.Smooth k Hd := hGd.1
  let f' : Over.mk (nerveMap (localSystemAlgebras X Hd) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    (localSystems X BG).obj := f ≫ (localSystemsMap X r).hom
  obtain ⟨s, hs⟩ := exists_isResolvedLift (D := nerveMap (localSystemAlgebras X Hd)) (Over.w f')
  obtain ⟨N₀, hN₀⟩ := hs.exists_isPointSheaf (isPerfectArtinStack_localSystems hGd hη) ⟨A, trivial⟩
  obtain ⟨j₀⟩ := hN₁.nonempty_iso b hN₀
  obtain ⟨j⟩ := nonempty_hoPull_localSystemsMap_iso (X := X) D.isClassifyingStack
    E.isClassifyingStack hd (BialgHom.id_comp M.diagonal ▸ Tori.isInducedClassifyingMap_comp hr hδ)
  obtain ⟨j₁⟩ := hN₁.nonempty_iso ((a.comp b).ofNatIsoLeft
    ((eqToIso (hoPull_localSystemsMap_comp _ _)).symm ≪≫ j.symm)) hW
  let w : W ≅ R.obj N₀ := j₁ ≪≫ R.mapIso j₀.symm
  obtain ⟨k₁⟩ := nonempty_hoPull_localSystemsMap_iso (X := X) E.isClassifyingStack
    D.isClassifyingStack h₁ (BialgHom.comp_id M.fst ▸ Tori.isInducedClassifyingMap_comp hp₁ hr')
  obtain ⟨k₂⟩ := nonempty_hoPull_localSystemsMap_iso (X := X) E.isClassifyingStack hη hp₂
    (BialgHom.comp_id M.snd ▸ Tori.isInducedClassifyingMap_comp h₂ hr)
  have h := (h hA hN₀ a ((hx.of_iso (k₁ ≪≫ eqToIso (hoPull_localSystemsMap_comp _ _))).comp
    w.hom)).of_iso (k₂ ≪≫ eqToIso (hoPull_localSystemsMap_comp _ _))
  simpa [← Functor.map_comp] using h.comp w.inv

end Stacks

end SatakeTheory.MainEquivalence

end
