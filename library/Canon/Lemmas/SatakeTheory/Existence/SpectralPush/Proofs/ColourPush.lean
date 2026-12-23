import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.MiddlePush
import Canon.Lemmas.SatakeTheory.Tori.Scalars.SpanColimits

/-!
# Push-forward over one colour

The sheaves over a tuple of one colour are the quasi-coherent sheaves on the points over it.  So
pullback of sheaves from the local Hecke spaces to the middle spaces has a right adjoint over each
colour, and this preserves small colimits.

## Main results

* `SatakeTheory.isIso_positionSheaf`, `SatakeTheory.colourObject`: sheaves over one colour.
* `SatakeTheory.exists_cocontinuous_adjunction_fibreMap`: push-forward over one colour.
* `SatakeTheory.exists_cocontinuous_adjunction_fromChains`: push-forward from the middle spaces.
-/

universe u v w

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open DerivedGeometry LanglandsStatement LanglandsSpectral LanglandsTheory AlgebraicGeometry
open LanglandsTheory.Sections (positionOperation pullbackSections)

noncomputable section

namespace SatakeTheory

/-- A functor to which one with a cocontinuous right adjoint corresponds under equivalences has a
cocontinuous right adjoint. -/
theorem exists_cocontinuous_rightAdjoint_of_model {C D C' D' : SSet.QCat.{w}} {F : C ⟶ D}
    {G : D ⟶ C} (adj : InfinityCat.Adjunction F G) (hG : SSet.PreservesSmallColimits.{v} G.hom)
    (F' : C' ⟶ D') {ΦC : C ⟶ C'} {ΦD : D ⟶ D'}
    (hC : InfinityCat.IsEquivalence ΦC.hom) (hD : InfinityCat.IsEquivalence ΦD.hom)
    (e : AreNaturallyEquivalent (F.hom ≫ ΦD.hom) (ΦC.hom ≫ F'.hom)) :
    ∃ (G' : D' ⟶ C') (_ : InfinityCat.Adjunction F' G'),
      SSet.PreservesSmallColimits.{v} G'.hom := by
  obtain ⟨G', ⟨adj'⟩⟩ := LanglandsTheory.Sections.exists_rightAdjoint_of_model adj F' hC hD e
  obtain ⟨G₀, ⟨adj₀⟩, h₀⟩ := exists_rightAdjoint_square F adj' hC hD e
  have := C.property
  have := C'.property
  have h₁ := adj.areNaturallyEquivalent_right adj₀ (areNaturallyEquivalent_refl _)
  exact ⟨G', adj', preservesSmallColimits_of_isEquivalence_comp hD
    ((FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent
      ((h₁.comp_right ΦC.hom).trans h₀)).1
        (PresentableObj.preservesSmallColimits_comp hG hC.preservesSmallColimits))⟩

section

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {W M : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)}
  {a : W ⟶ animatedAlgebras k} {ω' : M ⟶ nerve (Operation π)} {a' : M ⟶ animatedAlgebras k}
  {g : M ⟶ W} (hω : g ≫ ω = ω') (ha : g ≫ a = a') (hW : leftFibrations (lift ω a))
  (hM : leftFibrations (lift ω' a')) (σ₀ : ComposableArrows O 0)
  {r : Fin (π.obj (σ₀.obj 0)).card} (hr : ∀ s, s = r)

include hr in
/-- **The sheaves over a tuple of one colour** are those at its position. -/
theorem isIso_positionSheaf : IsIso (positionSheaf hW σ₀ r) := by
  obtain ⟨G, hG⟩ := exists_hom_positionSheaf hW (σ₀ := σ₀)
    (L := (Prestack.QCoh (positionPrestack hW σ₀ r) : SSet.{u + 1})) fun s => eqToHom (by rw [hr s])
  have h := hG r
  rw [eqToHom_refl] at h
  refine ⟨G, positionSheaf_hom_ext hW fun s => ?_, h⟩
  obtain rfl := hr s
  rw [Category.assoc, h, Category.comp_id, Category.id_comp]

/-- The object over a tuple of one colour given by a sheaf at its position. -/
def colourObject : (Prestack.QCoh (positionPrestack hW σ₀ r) : SSet.{u + 1}) ⟶
    tupleFibre (Limits.pullback.fst a (toAnimated k) ≫ ω)
      (Limits.pullback.snd a (toAnimated k)) (moduleFamilyProj k) σ₀ :=
  have := isIso_positionSheaf hW σ₀ hr
  inv (positionSheaf hW σ₀ r) ≫ toFibre _ _ _ σ₀

/-- Objects over a tuple of one colour are sheaves at its position. -/
theorem isEquivalence_colourObject
    [Quasicategory (tupleFibre (Limits.pullback.fst a (toAnimated k) ≫ ω)
      (Limits.pullback.snd a (toAnimated k)) (moduleFamilyProj k) σ₀)] :
    InfinityCat.IsEquivalence (colourObject hW σ₀ hr) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have := isIso_positionSheaf hW σ₀ hr
  have := fun X : Prestack k => Prestack.quasicategory_qcoh X
  have hp := isCoCartesianFibration_moduleFamilyProj k
  have := MarkedPair.quasicategory_sectionsOver hp.1 (vertexBase
    (Limits.pullback.fst a (toAnimated k) ≫ ω) (Limits.pullback.snd a (toAnimated k)) σ₀)
  exact (isEquivalence_of_isIso _).comp (LevelFibre.isEquivalence_toFibre _ _ _ σ₀ hp)

include hr in
/-- Pullback of objects over a tuple of one colour is pullback of sheaves at its position. -/
theorem underlyingPullback_colourObject :
    Prestack.underlyingPullback (operationPrestackMap hω ha hW hM (positionOperation σ₀ r)) ≫
      colourObject hM σ₀ hr = colourObject hW σ₀ hr ≫
        fibreMap (correspondenceFamily.pullback (moduleFamilyProj k) (dgPointsOverMap g ha)
          (dgPointsOverMap_operation hω ha) (Limits.pullback.lift_snd _ _ _))
            (correspondenceFamily.pullback_proj _ _ _ _) (σ₀ : (nerve O) _⦋0⦌) := by
  have := isIso_positionSheaf hW σ₀ hr
  have := isIso_positionSheaf hM σ₀ hr
  have h : inv (positionSheaf hW σ₀ r) ≫ pullbackSections (moduleFamilyProj k) σ₀
      (dgPointsOverMap g ha) (dgPointsOverMap_operation hω ha) (Limits.pullback.lift_snd _ _ _) =
      Prestack.underlyingPullback (operationPrestackMap hω ha hW hM (positionOperation σ₀ r)) ≫
        inv (positionSheaf hM σ₀ r) := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, ← pullbackSections_positionSheaf, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ toFibre _ _ _ σ₀) h.symm).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (LanglandsTheory.Sections.toFibre_fibreMap _ _ _ _ _).symm).trans (Category.assoc _ _ _).symm)))

include hr in
/-- **Push-forward at one colour** gives a cocontinuous one on the fibre over it. -/
theorem exists_cocontinuous_adjunction_fibreMap
    [hP : Quasicategory (tupleFibre (Limits.pullback.fst a (toAnimated k) ≫ ω)
      (Limits.pullback.snd a (toAnimated k)) (moduleFamilyProj k) σ₀)]
    [hQ : Quasicategory (tupleFibre (Limits.pullback.fst a' (toAnimated k) ≫ ω')
      (Limits.pullback.snd a' (toAnimated k)) (moduleFamilyProj k) σ₀)]
    {G : (⟨_, (Prestack.isStableCategory_qcoh (positionPrestack hM σ₀ r)).quasicategory⟩ :
        SSet.QCat.{u + 1}) ⟶
      ⟨_, (Prestack.isStableCategory_qcoh (positionPrestack hW σ₀ r)).quasicategory⟩}
    (adj : InfinityCat.Adjunction (ObjectProperty.homMk (Prestack.underlyingPullback
      (operationPrestackMap hω ha hW hM (positionOperation σ₀ r)))) G)
    (hG : SSet.PreservesSmallColimits.{u} G.hom) :
    ∃ (R : (⟨_, hQ⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hP⟩) (_ : InfinityCat.Adjunction
      (ObjectProperty.homMk (fibreMap (correspondenceFamily.pullback (moduleFamilyProj k)
        (dgPointsOverMap g ha) (dgPointsOverMap_operation hω ha) (Limits.pullback.lift_snd _ _ _))
          (correspondenceFamily.pullback_proj _ _ _ _) (σ₀ : (nerve O) _⦋0⦌))) R),
      SSet.PreservesSmallColimits.{u} R.hom :=
  exists_cocontinuous_rightAdjoint_of_model adj hG _
    (ΦC := ObjectProperty.homMk (colourObject hW σ₀ hr))
    (ΦD := ObjectProperty.homMk (colourObject hM σ₀ hr)) (isEquivalence_colourObject hW σ₀ hr)
    (isEquivalence_colourObject hM σ₀ hr)
    ((congrArg (AreNaturallyEquivalent · _) (underlyingPullback_colourObject hω ha hW hM σ₀ hr)).mpr
      (areNaturallyEquivalent_refl _))

end

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))) {W : Prestack k}

include hL in
/-- **Push-forward from the middle spaces over one colour** exists and preserves small colimits. -/
theorem exists_cocontinuous_adjunction_fromChains (hW : W.IsPerfectArtinStack)
    {Y : FactorisationOperad.{u + 1}} (hY : Subsingleton (Fin Y.index.card))
    (r : Fin Y.index.card) :
    ∃ (_ : Quasicategory (fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X)) (ComposableArrows.mk₀ Y) : SSet.{u + 1}))
      (_ : Quasicategory (fibre (middleSheaves.proj k H (spectralSpace X W))
        (ComposableArrows.mk₀ Y) : SSet.{u + 1}))
      (G : (⟨fibre (middleSheaves.proj k H (spectralSpace X W)) (ComposableArrows.mk₀ Y), ‹_›⟩ :
          SSet.QCat.{u + 1}) ⟶
        ⟨fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
          (automorphicPoints.toAlgebras k H X)) (ComposableArrows.mk₀ Y), ‹_›⟩)
      (_ : InfinityCat.Adjunction (ObjectProperty.homMk (fibreMap
        (middleSheaves.fromChains k H (spectralSpace X W)) (middleSheaves.fromChains_proj k H _)
          (ComposableArrows.mk₀ Y))) G),
      SSet.PreservesSmallColimits.{u} G.hom := by
  have := quasicategory_dgAlgebra k
  have hH := leftFibrations_localPoints hL
  have hM := leftFibrations_middleSpace W hL
  have := innerFibration_sheafFamily_proj hH
  have := innerFibration_sheafFamily_proj hM
  have h₁ := quasicategory_fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)) (ComposableArrows.mk₀ Y)
  have h₂ := quasicategory_fibre (middleSheaves.proj k H (spectralSpace X W))
    (ComposableArrows.mk₀ Y)
  obtain ⟨-, G, adj, hG, -⟩ := exists_pushforward_of_hasCompactUnits _
    (Prestack.leftFibrations_dgPointsMap _ (leftFibrations_operationPrestackMap rfl rfl hH hM
      (leftFibrations_toChains k H X W) (positionOperation (ComposableArrows.mk₀ Y) r)))
    (hasCompactUnits_middleSpace hL (hasCompactUnits_of_isPerfectArtinStack hW) _)
  exact ⟨h₁, h₂, exists_cocontinuous_adjunction_fibreMap rfl rfl hH hM (ComposableArrows.mk₀ Y)
    (fun s => hY.elim s r) (hP := h₁) (hQ := h₂) adj hG⟩

end SatakeTheory

end
