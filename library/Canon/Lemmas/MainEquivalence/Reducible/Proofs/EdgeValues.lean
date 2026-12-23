import Canon.Lemmas.MainEquivalence.Reducible.CouniversalImages
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.EdgeParts
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.EdgeVanishing

/-!
# Values at parts of weight zero

Let `e` be the left adjoint of a Langlands functor `S`, with `S (e N) = N ⊗ A`. If `e` is bijective
on the maps from the structure sheaf to the edges of a parabolic subgroup, the direct image of a
sheaf of weights at most zero and that of its part of weight zero have the same cohomology after a
product with `A`.

## Main results

* `SatakeTheory.MainEquivalence.directImageArrow_eq`: maps of direct images in two steps.
* `SatakeTheory.MainEquivalence.exists_iso_directImageArrow`: the same in equivalent categories.
* `SatakeTheory.MainEquivalence.bijective_comp_whiskerRight`: maps to products with `A`.
* `SatakeTheory.MainEquivalence.bijective_directImageArrow`: parts of weight zero.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Limits AlgebraicGeometry SSet InfinityCat DerivedGeometry
open DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral LanglandsSpectral.RankOne
open SatakeTheory.CoarseFunctor _root_.MainEquivalence

namespace SatakeTheory.MainEquivalence

section Transport

variable {B C D B₀ C₀ D₀ : Type*} [Category* B] [Category* C] [Category* D] [Category* B₀]
  [Category* C₀] [Category* D₀] {G : B ⥤ C} {P : C ⥤ D} {Q : B ⥤ D} (κ : G ⋙ P ≅ Q) {R : C ⥤ B}
  (aR : G ⊣ R) {S : D ⥤ B} (aS : Q ⊣ S)

/-- The map of direct images in two steps. -/
theorem directImageArrow_eq {S' : D ⥤ C} (b : P ⊣ S') {y : C} {z : D} (β : P.obj y ⟶ z) :
    directImageArrow κ aR aS β = R.map (b.homEquiv _ _ β) ≫
      (((aR.comp b).ofNatIsoLeft κ).rightAdjointUniq aS).hom.app z := by
  have h₁ : ((aR.comp b).ofNatIsoLeft κ).homEquiv _ _
      (κ.inv.app (R.obj y) ≫ P.map (aR.counit.app y) ≫ β) = R.map (b.homEquiv _ _ β) := by
    rw [Adjunction.homEquiv_ofNatIsoLeft_apply, Iso.hom_inv_id_app_assoc, Adjunction.comp_homEquiv,
      Equiv.trans_apply, b.homEquiv_naturality_left, aR.homEquiv_unit, R.map_comp,
      aR.right_triangle_components_assoc]
    rfl
  rw [← h₁, directImageArrow, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Category.assoc,
    ← Adjunction.unit_rightAdjointUniq_hom_app ((aR.comp b).ofNatIsoLeft κ), Category.assoc,
    NatTrans.naturality]

/-- **Direct images in equivalent categories.** -/
theorem exists_iso_directImageArrow (EB : B₀ ≌ B) (EC : C₀ ≌ C) (ED : D₀ ≌ D) {G₀ : B₀ ⥤ C₀}
    {P₀ : C₀ ⥤ D₀} (γ : G₀ ⋙ EC.functor ≅ EB.functor ⋙ G) (π : P₀ ⋙ ED.functor ≅ EC.functor ⋙ P)
    {S₀ : D₀ ⥤ C₀} (b : P₀ ⊣ S₀) {y : C} {z : D} (β : P.obj y ⟶ z) :
    ∃ (R₀ : C₀ ⥤ B₀) (_ : G₀ ⊣ R₀) (f : P₀.obj (EC.inverse.obj y) ⟶ ED.inverse.obj z),
      Nonempty (Arrow.mk f ≅ Arrow.mk (ED.inverse.map β)) ∧
        Nonempty (Arrow.mk (R₀.map (b.homEquiv _ _ f)) ≅
          Arrow.mk (EB.inverse.map (directImageArrow κ aR aS β))) := by
  let θ : (EC.inverse ⋙ P₀) ⋙ ED.functor ≅ P := Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ π ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight EC.counitIso _ ≪≫ P.leftUnitor
  let b₁ := EC.symm.toAdjunction.comp b
  let b' := (b₁.comp ED.toAdjunction).ofNatIsoLeft θ
  let κ₀ : EB.functor ⋙ G ⋙ EC.inverse ≅ G₀ := (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight γ.symm _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ EC.unitIso.symm ≪≫ G₀.rightUnitor
  let i : P₀.obj (EC.inverse.obj y) ≅ ED.inverse.obj (P.obj y) :=
    ED.unitIso.app _ ≪≫ ED.inverse.mapIso (θ.app y)
  refine ⟨(EC.functor ⋙ R) ⋙ EB.inverse, (EB.toAdjunction.comp
    (aR.comp EC.symm.toAdjunction)).ofNatIsoLeft κ₀, i.hom ≫ ED.inverse.map β,
    ⟨Arrow.isoMk i (Iso.refl _) (by simp)⟩, ⟨?_⟩⟩
  have h : b'.homEquiv _ _ β = EC.symm.unitIso.hom.app y ≫
      EC.functor.map (b.homEquiv _ _ (i.hom ≫ ED.inverse.map β)) := by
    have h₁ : ED.toAdjunction.homEquiv _ _ (θ.hom.app y ≫ β) = i.hom ≫ ED.inverse.map β :=
      (Adjunction.homEquiv_unit _ _ _ _).trans ((congrArg (_ ≫ ·) (ED.inverse.map_comp _ _)).trans
        (Category.assoc _ _ _).symm)
    refine (Adjunction.homEquiv_ofNatIsoLeft_apply _ _ _).trans ?_
    rw [Adjunction.comp_homEquiv, Equiv.trans_apply]
    refine (congrArg _ h₁).trans ?_
    rw [Adjunction.comp_homEquiv, Equiv.trans_apply, Adjunction.homEquiv_unit]
    rfl
  have h' := directImageArrow_eq κ aR aS b' β
  rw [h] at h'
  exact Arrow.isoMk ((EB.inverse.mapIso (R.mapIso (EC.symm.unitIso.app y))).symm)
    (EB.inverse.mapIso ((((aR.comp b').ofNatIsoLeft κ).rightAdjointUniq aS).app z)) (by
      change EB.inverse.map (R.map (EC.symm.unitIso.inv.app y)) ≫
        EB.inverse.map (directImageArrow κ aR aS β) =
          EB.inverse.map (R.map (EC.functor.map _)) ≫ EB.inverse.map _
      rw [h', R.map_comp, Category.assoc, ← EB.inverse.map_comp, ← EB.inverse.map_comp,
        ← R.map_comp_assoc, Iso.inv_hom_id_app]
      simp)

/-- Maps out of a value of `e` are maps to products with `A`. -/
theorem bijective_comp_whiskerRight {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [MonoidalCategory E] (F : C ≌ E) {O : C} {I : E} (i : F.functor.obj O ≅ I) {e : C ⥤ D}
    {S : D ⥤ C} (adj : e ⊣ S) {A : E} (ν : (F.inverse ⋙ e) ⋙ S ⋙ F.functor ≅ tensorRight A)
    {M M' : E} (φ : M ⟶ M') (h : Function.Bijective fun w : e.obj O ⟶ e.obj (F.inverse.obj M) =>
      w ≫ e.map (F.inverse.map φ)) : Function.Bijective fun v : I ⟶ M ⊗ A => v ≫ φ ▷ A := by
  let Ψ (N : E) : (e.obj O ⟶ e.obj (F.inverse.obj N)) ≃ (I ⟶ N ⊗ A) :=
    (adj.homEquiv _ _).trans (F.fullyFaithfulFunctor.homEquiv.trans (i.homCongr (ν.app N)))
  have key (w) : Ψ M' (w ≫ e.map (F.inverse.map φ)) = Ψ M w ≫ φ ▷ A := by
    have h₁ : F.functor.map (S.map (e.map (F.inverse.map φ))) ≫ ν.hom.app M' =
        ν.hom.app M ≫ φ ▷ A := ν.hom.naturality φ
    change i.inv ≫ F.functor.map (adj.homEquiv _ _ (w ≫ _)) ≫ ν.hom.app M' =
      (i.inv ≫ F.functor.map (adj.homEquiv _ _ w) ≫ ν.hom.app M) ≫ φ ▷ A
    rw [adj.homEquiv_naturality_right, F.functor.map_comp, Category.assoc, h₁]
    simp
  refine Eq.mp (congrArg Function.Bijective (funext fun v => ?_))
    ((Ψ M').bijective.comp (h.comp (Ψ M).symm.bijective))
  exact (key _).trans (congrArg (· ≫ φ ▷ A) ((Ψ M).apply_symm_apply v))

end Transport

attribute [local instance] preadditiveColours hasShiftColours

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

include hH hη hηM hD

/-- **Values at parts of weight zero.** -/
theorem bijective_directImageArrow {C : SSet.{u + 1}} {hC : IsStableCategory C}
    (hC' : SSet.IsCocomplete.{u} C) {c : C ⟶ QCoh (localSystems X BG)}
    (hc : SSet.PreservesSmallColimits.{u} c)
    {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤ StableHomotopy hC}
    (adj : e ⊣ StableHomotopy.map hC (isStableCategory_qcoh (localSystems X BG)) c)
    (hE : D.HasEdges X x ζ (e.homBijectiveFrom (hoObj (structureSheaf _))))
    [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
    {A₀ : ColoursQCoh hm (localSystems X BG)}
    (ν : ((toColours hm _).inv ⋙ e) ⋙ StableHomotopy.map hC (isStableCategory_qcoh _) c ⋙
      toColours hm _ ≅ tensorRight A₀)
    {Y : ColoursQCoh hm (reducedSystems x D.ofLevi)}
    (hY : D.weightsLE x ζ 0 ((toColours hm _).inv.obj Y)) {N : ColoursQCoh hm (localSystems X BM)}
    {f : (pullbackColourMap hm (toReducedSystems x D.ofLevi)).obj Y ⟶ N}
    (hf : (ObjectProperty.localizingClosure.{u} fun E : StableHomotopy (isStableCategory_qcoh
      (localSystems X BM)) => ∃ d < 0, IsWeightColour X ηM ζ d E).trW ((toColours hm _).inv.map f))
    {q : ColoursQCoh hm (localSystems X BG) ⥤ ColoursQCoh hm (localSystems X BM)}
    (κ : pullbackColourMap hm (D.toWholeSystems X x) ⋙
      pullbackColourMap hm (toReducedSystems x D.ofLevi) ≅ q)
    {Q : _} (aQ : pullbackColourMap hm (D.toWholeSystems X x) ⊣ Q) {R : _} (aR : q ⊣ R) (i : ℤ) :
    Function.Bijective fun v : (𝟙_ (ColoursQCoh hm (localSystems X BG)))⟦i⟧ ⟶ Q.obj Y ⊗ A₀ =>
      v ≫ directImageArrow κ aQ aR f ▷ A₀ := by
  have := hD.finiteType
  have := hD.connectedSpace
  have hB := hD.isReductive hH
  have := hB.1
  have := hH.1
  have hP := isPerfectArtinStack_localSystems (X := X) hH hη
  obtain ⟨I, E₀, d₀, hE₀, hc₀, h₀⟩ := exists_weightGenerators X hH hD hηM
  have g := areHeadedGenerators_reducedSystems hH hD hηM D x hE₀ hc₀ h₀
  have : LocallySmall.{u} (StableHomotopy (isStableCategory_qcoh (localSystems X BM))) :=
    (StableHomotopy.hasCompactGenerators.{u} (hC := isStableCategory_qcoh _)
      (isPerfectArtinStack_localSystems hB hηM).2.1).1
  have := g.isLeftAdjoint (isStableCategory_qcoh (localSystems X BM))
    (preservesSmallColimits_underlyingPullback_field (toReducedSystems (X := X) x D.ofLevi))
  let b := Adjunction.ofIsLeftAdjoint (inverseImage (toReducedSystems (X := X) x D.ofLevi))
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (hC := hC) hC'
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_qcoh (localSystems X BG)) hP.2.1.2.1
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u} (hC := hC)
    (hD := isStableCategory_qcoh (localSystems X BG)) hc
  have := FurtherTheory.StableHomotopy.preservesCoproducts (hC := hC)
    (hD := isStableCategory_qcoh (localSystems X BG)) hC' hc
  let := adj.leftAdjointCommShift ℤ
  have := adj.commShift_of_rightAdjoint ℤ
  have := adj.isTriangulated_leftAdjoint
  have (J : Type u) : PreservesColimitsOfShape (Discrete J) e := adj.leftAdjoint_preservesColimits.1
  let O := unitObject (localSystems X BG)
  let 𝒵 := SatakeTheory.MainEquivalence.weightsLE (fun _ : PUnit.{u + 1} => e.obj O) (fun _ => 0) (-1)
  have hz (Z) : 𝒵 Z ↔ ∀ (n : ℤ) (f : (e.obj O)⟦n⟧ ⟶ Z), f = 0 := (weightsLE_iff _ _ _ _).trans
    ⟨fun h => h ⟨⟩ (by decide), fun h _ _ => h⟩
  have h𝒵 (J : Type u) : 𝒵.IsClosedUnderColimitsOfShape (Discrete J) :=
    isClosedUnderColimitsOfShape_weightsLE (fun _ => Triangulated.factorsFiniteSums_obj adj
      (factorsFiniteSums_structureSheaf hP)) _ J
  have : 𝒵.IsTriangulated := by unfold 𝒵 SatakeTheory.MainEquivalence.weightsLE; infer_instance
  have : 𝒵.IsClosedUnderIsomorphisms := by
    unfold 𝒵 SatakeTheory.MainEquivalence.weightsLE; infer_instance
  have : 𝒵.IsLocalizing.{u} := { isClosedUnderCoproducts := h𝒵 }
  have := 𝒵.isLocalizing_inverseImage e
  have hG : D.HasEdges X x ζ (𝒵.inverseImage e) := fun d E hE' hd R a => (hz _).2 fun n g => by
    obtain ⟨v, hv⟩ := (e.map_bijective_of_iso (Iso.refl (O⟦n⟧)) ((shiftFunctorCompIsoId _ (-n) n
      (neg_add_cancel n)).app _) (e.map_bijective_shift (hE d E hE' hd R a (-n)) n)).2
        ((e.commShiftIso n).hom.app O ≫ g)
    rw [directImage_eq_zero_of_isWeightColour hH hD hηM D a hE' hd n v, Functor.map_zero] at hv
    exact (cancel_epi ((e.commShiftIso n).hom.app O)).1 (hv.symm.trans comp_zero.symm)
  obtain ⟨R₀, a₀, f₀, ⟨i₁⟩, ⟨i₂⟩⟩ := exists_iso_directImageArrow κ aQ aR
    (toColours hm _).asEquivalence (toColours hm _).asEquivalence (toColours hm _).asEquivalence
      (toColoursPull hm _) (toColoursPull hm _) b f
  have h₁ := trW_of_hasEdges hH hη hηM hD D x (𝒵.inverseImage e) hG hY
    ((MorphismProperty.arrow_mk_iso_iff _ i₁).2 hf) a₀ b
  have h₂ := (𝒵.inverseImage_trW_iff e _).1 ((MorphismProperty.arrow_mk_iso_iff _ i₂).1 h₁)
  have h₃ : 𝒵.trW.isColocal (e.obj (O⟦i⟧)) := by
    rw [ObjectProperty.isColocal_trW]
    exact fun Z g hZ => (cancel_epi ((e.commShiftIso i).inv.app O)).1
      (((hz _).1 hZ i _).trans comp_zero.symm)
  let : (toColours hm (localSystems X BG)).CommShift ℤ := (chosenColours hm _).commShift
  exact bijective_comp_whiskerRight (toColours hm _).asEquivalence
    (((toColours hm _).commShiftIso i).app O ≪≫
      (shiftFunctor _ i).mapIso (nonempty_toColours_unitObject_iso hm _).some) adj ν _ (h₃ _ h₂)

end SatakeTheory.MainEquivalence

end
