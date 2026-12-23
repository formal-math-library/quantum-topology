import Canon.Bridge.Proofs.DerivedGeometry.AffineSheaves.ProductPoints
import Canon.Lemmas.CategoryTheory.Triangulated.LocalizingSubcategoryCompact
import Canon.Lemmas.DerivedGeometry.AlgebraPushouts
import Canon.Lemmas.InfinityCat.InvolutionColimit
import Canon.Lemmas.InfinityCat.Proofs.CompactFiniteSums
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Frame.Proofs.PointwisePushforward
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.CompactUnit
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.ModuleFamily

/-!
# Smooth maps of de Rham prestacks have compact units

Let `A → A'` be a smooth map of algebras.  The unit sheaf is compact on the base change of the map
of de Rham prestacks to every affine left fibration: along étale maps, which are affine,
along projections from affine spaces, on which the functions are a compact crystal, and along
retracts of their composites.

## Main results

* `SatakeTheory.CoarseFunctor.Vanishing.hasCompactUnits_of_smooth`: the statement.
-/

noncomputable section

universe w u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial SSet AlgebraicGeometry InfinityCat
  DerivedGeometry DerivedGeometry.Prestack
open InfinityCat.FamilySheaves InfinityCat.SymmetricMonoidalInfinityCategory
open MonoidalCategory
open InfinityFoundations (exists_isTriangulated_hoFunctor)
open CategoryTheory.Triangulated (CompactThick.factorsFiniteSums)

open SatakeTheory.CoarseFunctor.Frame

namespace SatakeTheory.CoarseFunctor.Vanishing

/-- Compactness is reflected by faithful functors that preserve coproducts. -/
theorem factorsFiniteSums_of_faithful {C D : Type*} [Category* C] [Preadditive C] [Category* D]
    [Preadditive D] {F : C ⥤ D} [F.Additive] [F.Faithful] [HasCoproducts.{w} D]
    [∀ J : Type w, Limits.PreservesColimitsOfShape (Discrete J) F] {X : C}
    (hX : CompactThick.factorsFiniteSums.{w} D (F.obj X)) :
    CompactThick.factorsFiniteSums.{w} C X := by
  intro J Y _ f
  obtain ⟨s, hs⟩ := hX (fun j => F.obj (Y j)) (F.map f ≫ inv (sigmaComparison F Y))
  refine ⟨s, F.map_injective ?_⟩
  rw [← cancel_mono (inv (sigmaComparison F Y)), F.map_comp]
  refine Eq.trans ?_ hs
  have h := Triangulated.map_sigmaRestrict F Y s
  rw [← IsIso.eq_comp_inv] at h
  simp [h]

/-- Faithful functors reflect smallness of sets of maps. -/
theorem small_hom_of_faithful {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) [F.Faithful]
    {x d : C} {y : D} (i : F.obj x ≅ y) (h : Small.{w} (y ⟶ F.obj d)) : Small.{w} (x ⟶ d) :=
  small_of_injective (f := fun g : x ⟶ d => i.inv ≫ F.map g)
    fun _ _ hg => F.map_injective ((cancel_epi i.inv).1 hg)

section Retract

variable {M S L L' : SSet.{u + 1}} {p : M ⟶ S ⊗ NFin.{u + 1}}
  [Quasicategory S] {hp : IsModuleFamily p}

/-- **Compact unit sheaves pass to retracts.** -/
theorem hasCompactUnit_of_retract {w : L ⟶ S} {r : L' ⟶ L} {s : L ⟶ L'} (hs : s ≫ r = 𝟙 L)
    (h : HasCompactUnit hp (r ≫ w)) : HasCompactUnit hp w := by
  have hA := hp.isStableCategory_sheaves w
  have hB := hp.isStableCategory_sheaves (r ≫ w)
  have := hA.quasicategory
  have := hB.quasicategory
  let A : SSet.{u + 1} := underlying (sheaves hp.family w).proj
  let B : SSet.{u + 1} := underlying (sheaves hp.family (r ≫ w)).proj
  let F : A ⟶ B := (pullbackFunctor hp.family r rfl).hom
  have hsw : s ≫ r ≫ w = w := by rw [← Category.assoc, hs, Category.id_comp]
  let G : B ⟶ A := (pullbackFunctor hp.family s hsw).hom
  have hFG : F ≫ G = 𝟙 A := by
    refine InfinityCat.FamilySheaves.hom_ext ?_
    rw [whiskerLeft_comp_assoc, whiskerLeft_pullbackFunctor, whisker_exchange_assoc,
      whiskerLeft_pullbackFunctor, ← Category.assoc, ← comp_whiskerRight, hs]
    simp
  obtain ⟨_, _, _, _, _, -, -⟩ := exists_isTriangulated_hoFunctor _ hA
  obtain ⟨_, _, _, _, _, -, -⟩ := exists_isTriangulated_hoFunctor _ hB
  let E : hoFunctor.obj A ⥤ hoFunctor.obj B := (hoFunctor.map F).toFunctor
  have hF := hp.preservesSmallColimits_pullbackFunctor r (rfl : r ≫ w = r ≫ w)
  have : E.Additive := additive_hoFunctor_map.{u, u + 1} hA hB (hp.isCocomplete_sheaves w) hF
  have : HasCoproducts.{u} (hoFunctor.obj B) :=
    DiscreteDiagram.hasCoproducts.{u, u + 1} (hp.isCocomplete_sheaves _)
  have (J : Type u) : Limits.PreservesColimitsOfShape (Discrete J) E :=
    DiscreteDiagram.preservesCoproducts.{u, u + 1} F (hp.isCocomplete_sheaves w)
      (fun _ _ => (preservesSmallColimits_iff F).1 hF _ fun _ => ‹Small.{u} _›) J
  have hE : E ⋙ (hoFunctor.map G).toFunctor = 𝟭 _ := by
    have h₁ := (hoFunctor.map_comp F G).symm.trans ((congrArg hoFunctor.map hFG).trans
      (hoFunctor.map_id A))
    exact congrArg Cat.Hom.toFunctor h₁
  have : (E ⋙ (hoFunctor.map G).toFunctor).Faithful := hE ▸ inferInstance
  have : E.Faithful := .of_comp E (hoFunctor.map G).toFunctor
  intro e he
  obtain ⟨e', he'⟩ := Operators.exists_unitObject (sheaves hp.family (r ≫ w))
  obtain ⟨i⟩ := Operators.nonempty_iso_app_of_isUnitObject
    (isSymmetricMonoidalFunctor_pullback hp.family r (rfl : r ≫ w = r ≫ w)) he he'
  obtain ⟨hc, hsm⟩ := h e' he'
  refine ⟨?_, fun d => ?_⟩
  · refine (isCardinalCompact_iff_factorsFiniteSums_of_isCocomplete hA (hp.isCocomplete_sheaves w)
      e).2 (factorsFiniteSums_of_faithful (F := E) ?_)
    exact (CompactThick.factorsFiniteSums.{u} _).prop_of_iso i.symm
      ((isCardinalCompact_iff_factorsFiniteSums_of_isCocomplete hB (hp.isCocomplete_sheaves _)
        e').1 hc)
  · exact small_hom_of_faithful E (x := hoObj e) (d := hoObj d) i (hsm (F.app _ d))

variable {K : SSet.{u + 1}}

/-- **Compact units pass to retracts** over the target. -/
theorem hasCompactUnits_of_retract {v : K ⟶ S} {z : L ⟶ K} {r : L' ⟶ L} {s : L ⟶ L'}
    (hs : s ≫ r = 𝟙 L) (h : HasCompactUnits hp v (r ≫ z)) : HasCompactUnits hp v z := by
  intro U W g a f hsq hg c hc
  let r' : pullback (r ≫ z) g ⟶ W := hsq.lift (pullback.fst _ _ ≫ r) (pullback.snd _ _)
    ((Category.assoc _ _ _).trans pullback.condition)
  let s' : W ⟶ pullback (r ≫ z) g := pullback.lift (a ≫ s) f
    (by rw [Category.assoc, reassoc_of% hs, hsq.w])
  have hs' : s' ≫ r' = 𝟙 W := by
    refine hsq.hom_ext ?_ ?_
    · rw [Category.assoc, hsq.lift_fst, ← Category.assoc, pullback.lift_fst, Category.assoc, hs,
        Category.comp_id, Category.id_comp]
    · rw [Category.assoc, hsq.lift_snd, pullback.lift_snd, Category.id_comp]
  refine hasCompactUnit_of_retract hs' ?_
  rw [← Category.assoc, hsq.lift_snd]
  exact h g _ _ (.of_hasPullback _ _) hg c hc

end Retract

section Crystals

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]

/-- **The unit sheaf is compact along étale maps.** -/
theorem hasCompactUnits_of_etale {A A' : CommAlgCat.{u} k} (f : A ⟶ A')
    (hf : f.hom.toRingHom.Etale) :
    HasCompactUnits (isModuleFamily_moduleFamilyProj k) (dgPoints.algebra _)
      (dgPointsMap ((deRhamSpec k).map f.op)) := by
  let α := (Scheme.schemePoints (CommRingCat.of k)).map ((algSpec (CommRingCat.of k)).map f.op)
  have hz := leftFibrations_dgPointsMap _ (leftFibrations_points_functorDeRham α)
  have h := LanglandsTheory.isAffineMorphism_dgPointsMap_functorDeRham α (isEquivalence_toAnimated k)
    (exists_isInitial_elementsFibre_of_etale (bijective_map_schemePoints_algSpec A)
      (bijective_map_schemePoints_algSpec A') α
      ((Category.comp_id ((algSpec (CommRingCat.of k)).map f.op)).symm) hf)
  intro U W g a f' hsq hg c hc e he
  have hK := DerivedGeometry.quasicategory_of_leftFibrations
    (leftFibrations_dgPointsAlgebra ((deRhamSpec k).obj (op A)))
  have : Quasicategory (dgPoints ((functorDeRham k).obj ((Scheme.schemePoints
    (CommRingCat.of k)).obj ((algSpec (CommRingCat.of k)).obj (op A)))) : SSet.{u + 1}) := hK
  have := DerivedGeometry.quasicategory_of_leftFibrations hg
  have hf' : leftFibrations f' :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) hsq hz
  have := DerivedGeometry.quasicategory_of_leftFibrations hf'
  obtain ⟨w, hw⟩ := (exists_isStronglyInitial_iff_of_iso hsq.flip.isoPullback).2
    (h.exists_isStronglyInitial_pullback hg hc)
  have hp := isModuleFamily_moduleFamilyProj k
  obtain ⟨hL, -⟩ := hp.sheaves_perfect_of_isStronglyInitial _ hw
  have : Quasicategory (Operators.underlyingSSet (sheaves hp.family _)) := hL.1
  exact ⟨(isCompactGenerator_unit_moduleFamily k _ hw he).1,
    fun d => (hasSmallFillers_of_locallySmall hL.2.2.1).small_hom e d⟩

/-- A prestack with compact structure sheaf has compact units over every algebra. -/
theorem hasCompactUnits_algebra {Y : Prestack k}
    (hY : HasCompactUnit (isModuleFamily_moduleFamilyProj k) (dgPoints.algebra Y)) :
    HasCompactUnits (isModuleFamily_moduleFamilyProj k) (𝟙 (DGAlgebra k)) (dgPoints.algebra Y) := by
  intro U W g a f hsq hg c hc
  have := (leftFibrations_dgPointsAlgebra Y).innerFibration
  have := quasicategory_of_innerFibration (dgPoints.algebra Y)
  obtain ⟨G, adj, hG, -⟩ := (isModuleFamily_moduleFamilyProj k).exists_adjunction_affine
    (leftFibrations_dgPointsAlgebra Y) (h := hsq.w) (z := a)
    (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) hsq.flip hg)
    ((isAffineMorphism_of_hasPushouts (hasPushouts_dgAlgebra k)
      (SSet.leftHornInclusions.{u + 1}.rlp.id_mem _) (by rwa [Category.comp_id])
      (isStronglyInitial_groundSemifree k) hc).of_isPullback hsq.flip
        (leftFibrations_dgPointsAlgebra Y))
  rw [Category.comp_id]
  exact HasCompactUnit.of_adjunction adj hG hY

/-- The functions on an affine space are a compact crystal. -/
theorem hasCompactUnit_affineSpace (n : ℕ) :
    HasCompactUnit (isModuleFamily_moduleFamilyProj k) (dgPoints.algebra
      ((deRhamSpec k).obj (op (CommAlgCat.of k (MvPolynomial (Fin n) k))))) := by
  let R := CommAlgCat.of k (MvPolynomial (Fin n) k)
  let G := (deRhamSpec k).obj (op R)
  have := locallyOfFiniteType_algSpec R
  have := isSeparated_algSpec R
  refine .of_unit (e := structureSheaf G) ((isUnitVertex_structureSheaf G).isUnitObject
    (isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) G)) ?_ fun d => ?_
  · exact isCardinalCompact_structureSheaf_schemeDeRham
      (𝟙 ((algSpec (CommRingCat.of k)).obj (op R))) (isEquivalence_toAnimated k)
  · exact small_hom_deRhamSpec n _ _

/-- **The unit sheaf is compact along projections** from affine spaces. -/
theorem hasCompactUnits_mvPolynomial (A : CommAlgCat.{u} k) (n : ℕ) :
    HasCompactUnits (isModuleFamily_moduleFamilyProj k) (dgPoints.algebra _)
      (dgPointsMap ((deRhamSpec k).map (toPolynomials A n).op)) := by
  have h := isPullback_toPoint_functorDeRham (isPullback_schemePoints (isPushout_mvPolynomial A n))
    isTerminalSchemePoints
  have : IsIso (dgPoints.algebra (point k)) := isIso_algebra_point
  have h' := h.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (asIso (dgPoints.algebra (point k)))
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((dgPointsMap_algebra _).trans (Category.id_comp _).symm)
    ((dgPointsMap_algebra _).trans (Category.id_comp _).symm)
  have := (hasCompactUnits_algebra (hasCompactUnit_affineSpace (k := k) n)).of_isPullback h'
    (leftFibrations_dgPointsAlgebra _)
  rwa [Category.comp_id] at this

/-- **The unit sheaf is compact along smooth maps.** -/
theorem hasCompactUnits_of_smooth {A A' : CommAlgCat.{u} k} (f : A ⟶ A')
    (hf : f.hom.toRingHom.Smooth) :
    HasCompactUnits (isModuleFamily_moduleFamilyProj k) (dgPoints.algebra _)
      (dgPointsMap ((deRhamSpec k).map f.op)) := by
  let _ : Algebra A A' := f.hom.toRingHom.toAlgebra
  have : IsScalarTower k A A' := IsScalarTower.of_algebraMap_eq fun c ↦ (f.hom.commutes c).symm
  have : Algebra.Smooth A A' := RingHom.smooth_algebraMap.1 hf
  obtain ⟨n, W, _, _, _, _, _, s, r, hrs⟩ := Algebra.Smooth.exists_etale_retraction A A'
  let _ : Algebra k W := ((algebraMap A W).comp (algebraMap k A)).toAlgebra
  have : IsScalarTower k A W := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower k (MvPolynomial (Fin n) A) W :=
    IsScalarTower.to₁₃₄ k A (MvPolynomial (Fin n) A) W
  let P := CommAlgCat.of k (MvPolynomial (Fin n) A)
  let e : P ⟶ CommAlgCat.of k W :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k (MvPolynomial (Fin n) A) W)
  let s' : A' ⟶ CommAlgCat.of k W := CommAlgCat.ofHom (s.restrictScalars k)
  let r' : CommAlgCat.of k W ⟶ A' := CommAlgCat.ofHom (r.restrictScalars k)
  have hsr : s' ≫ r' = 𝟙 A' := CommAlgCat.hom_ext (AlgHom.ext fun a ↦ DFunLike.congr_fun hrs a)
  have hs : toPolynomials A n ≫ e = f ≫ s' := CommAlgCat.hom_ext (AlgHom.ext fun a ↦
    (IsScalarTower.algebraMap_apply A (MvPolynomial (Fin n) A) W a).symm.trans (s.commutes a).symm)
  let D {B B' : CommAlgCat.{u} k} (g : B ⟶ B') := dgPointsMap ((deRhamSpec k).map g.op)
  have hD {B B' B'' : CommAlgCat.{u} k} (g : B ⟶ B') (g' : B' ⟶ B'') :
      D g' ≫ D g = D (g ≫ g') := by
    rw [← dgPointsMap_comp, ← Functor.map_comp]
    rfl
  have hz {B B' : CommAlgCat.{u} k} (g : B ⟶ B') : leftFibrations (D g) :=
    leftFibrations_dgPointsMap _ (leftFibrations_points_functorDeRham _)
  have hA := leftFibrations_dgPointsAlgebra ((deRhamSpec k).obj (op A))
  have := DerivedGeometry.quasicategory_of_leftFibrations hA
  have hE := hasCompactUnits_of_etale e (RingHom.etale_algebraMap.2 ‹_›)
  have h := (hasCompactUnits_mvPolynomial A n).comp
    (fun _ _ v _ hc _ he => isCompactGenerator_unit_moduleFamily k v hc he)
    (hasPushouts_dgAlgebra k) hA (hz _) (hz e) (by rwa [dgPointsMap_algebra])
  refine hasCompactUnits_of_retract (r := D s') (s := D r') ?_ ?_
  · rw [hD, hsr]
    exact (congrArg dgPointsMap ((deRhamSpec k).map_id _)).trans (dgPointsMap_id _)
  · have hsf : D s' ≫ D f = D e ≫ D (toPolynomials A n) := by rw [hD, hD, hs]
    exact (congrArg (HasCompactUnits _ _) hsf).mpr h

end Crystals

end SatakeTheory.CoarseFunctor.Vanishing

end
