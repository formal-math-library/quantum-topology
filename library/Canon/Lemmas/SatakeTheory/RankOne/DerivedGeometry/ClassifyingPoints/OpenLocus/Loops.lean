import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.DiscreteConerves
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.OpenLocus.AwayHom
import Canon.Lemmas.DerivedGeometry.PerfectStacks.AnimatedLocalisation
import Canon.Lemmas.DerivedGeometry.PrincipalOpens.Basic
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingPoints.SubgroupLoops

/-!
# The loops of a classifying stack from an affine open of those of a larger group

Let `G = Spec H` map to `G' = Spec K` and let `φ : BG ⟶ S` be a left fibration compatible with the
trivial torsors of both groups.  Let `r` be a function on the trivialised points of `BG` whose
value at a coset of a point is that of `c ∈ K` there, with `c` invertible at the identity and on
`G`.  If the loops of `S` at the trivial torsor are `G'`, the trivialised points at which `r` is
invertible are corepresented over an algebra `B` with the cosets sent to `B ⟶ K[1/c] ⟶ R`, this
map `B ⟶ K[1/c]` is flat and `H = k ⊗_B K[1/c]`, then the loops of `BG` at the trivial torsor
are `G`.

## Main results

* `DerivedGeometry.isLocalisationAt_cosetPoints_map`: localisations between cosets of points.
* `DerivedGeometry.isInitialOver_torsorArrows_of_subgroup_unitLocus`: the theorem.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet InfinityCat InfinityCat.LeftLocalization SatakeTheory.RankOne.InfinityCat.LeftLocalization
  InfinityCat.mappingFibration
open scoped TensorProduct

noncomputable section

namespace SatakeTheory.RankOne.InfinityCat.LeftLocalization

/-- A map is a left fibration once its composite with a monomorphism is one. -/
theorem leftFibrations_of_comp_mono {X Y Z : SSet.{u}} {f : X ⟶ Y} (m : Y ⟶ Z) [Mono m]
    (h : SSet.leftFibrations (f ≫ m)) : SSet.leftFibrations f := fun _ _ i hi =>
  ⟨fun {σ τ} sq => by
    have := h i hi
    have sq' : CommSq σ i (f ≫ m) (τ ≫ m) := ⟨by rw [← Category.assoc, sq.w, Category.assoc]⟩
    exact ⟨⟨⟨sq'.lift, sq'.fac_left, by
      rw [← cancel_mono m, Category.assoc, sq'.fac_right]⟩⟩⟩⟩

/-- A point of a fibre product is initial once it is so in the fibre product of simplicial
subsets containing the images of both projections. -/
theorem isStronglyInitial_pullback_of_subcomplexes {P X L : SSet.{u}} {A : P.Subcomplex}
    {U : X.Subcomplex} (g : P ⟶ X) (l : L ⟶ X) (g' : (A : SSet.{u}) ⟶ U)
    (l' : L ⟶ (U : SSet.{u})) (hg : g' ≫ U.ι = A.ι ≫ g) (hl : l' ≫ U.ι = l)
    (hA : SSet.Subcomplex.range (pullback.fst g l) ≤ A) (v : (pullback g l) _⦋0⦌)
    (h : ∀ v' : (pullback g' l') _⦋0⦌,
      ((pullback.fst g' l').app _ v').1 = (pullback.fst g l).app _ v → IsStronglyInitial v') :
    IsStronglyInitial v := by
  let Θ : pullback g' l' ⟶ pullback g l :=
    pullback.lift (pullback.fst g' l' ≫ A.ι) (pullback.snd g' l') (by
      rw [Category.assoc, ← hg, ← hl, pullback.condition_assoc])
  let Θ' : pullback g l ⟶ pullback g' l' :=
    pullback.lift (SSet.Subcomplex.lift (pullback.fst g l) hA) (pullback.snd g l) (by
      rw [← cancel_mono U.ι, Category.assoc, Category.assoc, hg, hl, SSet.Subcomplex.lift_ι_assoc,
        pullback.condition])
  have Θ₁ : Θ ≫ pullback.fst g l = pullback.fst g' l' ≫ A.ι := pullback.lift_fst _ _ _
  have Θ₂ : Θ ≫ pullback.snd g l = pullback.snd g' l' := pullback.lift_snd _ _ _
  have Θ'₁ : Θ' ≫ pullback.fst g' l' = SSet.Subcomplex.lift (pullback.fst g l) hA :=
    pullback.lift_fst _ _ _
  have Θ'₂ : Θ' ≫ pullback.snd g' l' = pullback.snd g l := pullback.lift_snd _ _ _
  have : IsIso Θ' := ⟨Θ, by
      apply pullback.hom_ext
      · rw [Category.id_comp, Category.assoc, Θ₁, ← Category.assoc, Θ'₁, SSet.Subcomplex.lift_ι]
      · rw [Category.id_comp, Category.assoc, Θ₂, Θ'₂], by
      apply pullback.hom_ext
      · rw [← cancel_mono A.ι, Category.id_comp, Category.assoc, Category.assoc,
          reassoc_of% Θ'₁, SSet.Subcomplex.lift_ι, Θ₁]
      · rw [Category.id_comp, Category.assoc, Θ'₂, Θ₂]⟩
  refine (isStronglyInitial_app_iff_of_isIso Θ' v).1 (h _ ?_)
  exact congrArg (fun f : pullback g l ⟶ (A : SSet.{u}) => (f.app _ v).1) Θ'₁

end SatakeTheory.RankOne.InfinityCat.LeftLocalization

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [Field k]

section Algebra

variable {A : CommAlgCat.{u} k}

/-- The base change of a localisation at an element inverts the element universally. -/
theorem invertsUniversally_groundTensorMap (R : CommAlgCat.{u} k) (c : A) :
    InvertsUniversally (groundTensorMap R (CommAlgCat.awayMap c))
      ((groundTensorInclusion R A).hom c) := by
  have hP := isPushout_groundTensorInclusion R (CommAlgCat.awayMap c)
  refine ⟨?_, fun T g hg => ?_⟩
  · have e := congrArg (fun m => m.hom c) hP.w
    exact (congrArg IsUnit e).mpr
      ((CommAlgCat.isUnit_awayMap c).map (groundTensorInclusion R (CommAlgCat.away c)).hom)
  · refine ⟨hP.desc g (CommAlgCat.awayDesc (groundTensorInclusion R A ≫ g) hg)
      (CommAlgCat.awayMap_awayDesc _ _).symm, hP.inl_desc _ _ _, fun f hf => ?_⟩
    refine hP.hom_ext (hf.trans (hP.inl_desc _ _ _).symm) (CommAlgCat.awayHom_ext ?_)
    rw [hP.inr_desc]
    refine Eq.trans ?_ (CommAlgCat.awayMap_awayDesc _ _).symm
    rw [← Category.assoc, ← hP.w, Category.assoc, hf]

/-- The base change of a localisation at an element is étale. -/
theorem etale_groundTensorMap (R : CommAlgCat.{u} k) (c : A) :
    (groundTensorMap R (CommAlgCat.awayMap c)).hom.toRingHom.Etale := by
  have := RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.2
    RingHom.Etale.isStableUnderBaseChange
  refine MorphismProperty.of_isPushout (P := RingHom.toMorphismProperty RingHom.Etale)
    ((isPushout_groundTensorInclusion R (CommAlgCat.awayMap c)).map (underlyingRing (k := k))) ?_
  change (algebraMap A (Localization.Away c)).Etale
  rw [RingHom.Etale, toAlgebra_algebraMap]
  exact Algebra.Etale.of_isLocalizationAway c

/-- Universal inversion is invariant under isomorphisms. -/
theorem InvertsUniversally.of_iso {A' B B' : CommAlgCat.{u} k} (α : A ≅ A') (β : B ≅ B')
    {f : A' ⟶ B'} {a : A} (hf : InvertsUniversally f (α.hom.hom a)) :
    InvertsUniversally (α.hom ≫ f ≫ β.inv) a := by
  refine ⟨hf.1.map β.inv.hom, fun T g hg => ?_⟩
  obtain ⟨h, hh, hu⟩ := hf.2 T (α.inv ≫ g)
    ((congrArg IsUnit (congrArg (fun m => m.hom a) (α.hom_inv_id_assoc g))).mpr hg)
  refine ⟨β.hom ≫ h, by simp [hh], fun h' hh' => ?_⟩
  rw [← Iso.inv_comp_eq]
  refine hu _ ?_
  change f ≫ β.inv ≫ h' = α.inv ≫ g
  rw [Iso.eq_inv_comp, ← hh']
  simp

end Algebra

/-- A coCartesian edge inverting a value universally is a localisation there. -/
theorem isLocalisationAt_map {k : Type u} [CommRing k] {X B : SSet.{u + 1}}
    {π : B ⟶ nerve (CommAlgCat.{u} k)} {p : X ⟶ B} {x y : X _⦋0⦌} (d : SSet.Edge x y)
    {a : pointRing π p x} (hd : IsCoCartesianEdge π (d.map p).edge)
    (h : InvertsUniversally (pointMap π p d) a) : IsLocalisationAt π (d.map p) a :=
  ⟨hd, h.1, h.2⟩

/-- A function pulls back along a map. -/
theorem IsNaturalElement.comp {k : Type u} [CommRing k] {X Y B : SSet.{u + 1}}
    {π : B ⟶ nerve (CommAlgCat.{u} k)} {p : X ⟶ B} {r : ∀ x, pointRing π p x}
    (hr : IsNaturalElement π p r) (f : Y ⟶ X) :
    IsNaturalElement π (f ≫ p) fun y => r (f.app _ y) := fun e => hr (e.map f)

variable {H K : Type u} [CommRing H] [HopfAlgebra k H] [CommRing K] [HopfAlgebra k K]
  (ι : affineGroupFunctor k H ⟶ affineGroupFunctor k K)

/-- The localisation of the universal coset at an element, as a coset with a map from the
torsor. -/
abbrev localisedCosetArrow (R : TrivialTorsors k H) (c : CommAlgCat.of k K) :
    StructuredArrow R (subgroupTranslation ι).torsorFunctor :=
  StructuredArrow.mk (Y := (⟨CommAlgCat.of k (R.base ⊗[k] CommAlgCat.away c),
      (affineGroupFunctor k K).map (groundTensorMap R.base (CommAlgCat.awayMap c))
        (universalCosetArrow ι R).right.point⟩ : Coset ι))
    ⟨CommAlgCat.ofHom Algebra.TensorProduct.includeLeft, 1, rfl⟩

/-- The point of the localised coset. -/
theorem pointAlgebraHom_localised (R : TrivialTorsors k H) (c : CommAlgCat.of k K) :
    pointAlgebraHom (localisedCosetArrow ι R c).right.point =
      CommAlgCat.awayMap c ≫ groundTensorInclusion R.base (CommAlgCat.away c) := by
  refine Eq.trans ?_ (isPushout_groundTensorInclusion R.base (CommAlgCat.awayMap c)).w
  exact CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)

/-- The map from the universal coset to its localisation. -/
abbrev localisingCosetHom (R : TrivialTorsors k H) (c : CommAlgCat.of k K) :
    universalCosetArrow ι R ⟶ localisedCosetArrow ι R c :=
  StructuredArrow.homMk ⟨groundTensorMap R.base (CommAlgCat.awayMap c), 1, by
      rw [map_one]
      rfl⟩
    (ActedFunctor.QuotientPoint.Hom.ext
      (CommAlgCat.hom_ext (AlgHom.ext fun r => (Algebra.TensorProduct.map_tmul _ _ _ _).trans
        (congrArg ((r : R.base) ⊗ₜ[k] ·) (map_one _))))
      ((one_mul _).trans (map_one _)))

/-- The map from the localised coset to the universal point of `G`. -/
abbrev localisedCosetHom (R : TrivialTorsors k H) {c : CommAlgCat.of k K}
    (hc : IsUnit ((groupHomComap ι).hom c)) :
    localisedCosetArrow ι R c ⟶
      (toCosetArrows ι R).obj (StructuredArrow.mk (Translation.unitHom R)) :=
  StructuredArrow.homMk ⟨groundTensorMap R.base (CommAlgCat.awayDesc (groupHomComap ι) hc), 1, by
      have e : groundTensorMap R.base (CommAlgCat.awayMap c) ≫
          groundTensorMap R.base (CommAlgCat.awayDesc (groupHomComap ι) hc) =
          groundTensorMap R.base (groupHomComap ι) := by
        refine CommAlgCat.hom_ext (Algebra.TensorProduct.ext' fun r a => ?_)
        exact congrArg (fun m => (r : R.base) ⊗ₜ[k] m.hom a)
          (CommAlgCat.awayMap_awayDesc (groupHomComap ι) hc)
      refine (congrArg ((subgroupTranslation ι).act _ 1) ?_).trans
        (universalCosetHom ι R).right.act_map
      exact (CategoryTheory.Functor.map_comp_apply (affineGroupFunctor k K)
        (groundTensorMap R.base (CommAlgCat.awayMap c))
        (groundTensorMap R.base (CommAlgCat.awayDesc (groupHomComap ι) hc)) _).symm.trans
          (congrArg (fun m => (affineGroupFunctor k K).map m
            (universalCosetArrow ι R).right.point) e)⟩
    (ActedFunctor.QuotientPoint.Hom.ext
      (CommAlgCat.hom_ext (AlgHom.ext fun r => (Algebra.TensorProduct.map_tmul _ _ _ _).trans
        (congrArg ((r : R.base) ⊗ₜ[k] ·) (map_one _))))
      ((one_mul _).trans (map_one _)))

variable [Algebra ℚ k] {BG S : Over (animatedAlgebras k)} (η : classifyingPoints k H ⟶ BG)
  (η' : classifyingPoints k K ⟶ S) (φ : BG ⟶ S)
  (hfac : η.left ≫ φ.left = nerveMap (inducedTorsors ι) ≫ η'.left)

/-- The algebras under the trivialised points. -/
abbrev trivialisedBase : pullback φ.left (sliceEnd (torsorVertex K η')) ⟶ animatedAlgebras k :=
  pullback.fst φ.left (sliceEnd (torsorVertex K η')) ≫ φ.left ≫ S.hom

omit [Algebra ℚ k] in
/-- The edges of animated algebras under maps of cosets. -/
theorem cosetPoints_map_base {t t' : Coset ι} (f : t ⟶ t') :
    (trivialisedBase η' φ).app _ ((nerve.edgeMk f).map (cosetPoints ι η η' φ hfac)).edge =
      (ofAlgebraEdge k f.base).edge :=
  (congrArg (fun g : nerve (Coset ι) ⟶ animatedAlgebras k => g.app (op ⦋1⦌) (nerve.edgeMk f).edge)
    (cosetPoints_base ι η η' φ hfac)).trans
      (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌))
        (ComposableArrows.ext₁ rfl rfl
          ((Category.id_comp _).trans (Category.comp_id _)).symm))

/-- A map of cosets whose map of algebras is an étale localisation at the value of a function
gives a localisation of trivialised points. -/
theorem isLocalisationAt_cosetPoints_map (hT : InfinityCat.IsEquivalence (toAnimated k))
    (r : ∀ v, pointRing (animatedAlgebras.piZero k) (trivialisedBase η' φ) v)
    (c : CommAlgCat.of k K)
    (e : ∀ t : Coset ι, pointRing (animatedAlgebras.piZero k) (trivialisedBase η' φ)
        ((cosetPoints ι η η' φ hfac).app (op ⦋0⦌) (nerveEquiv.symm t)) ≅ t.base)
    (he : ∀ {t t' : Coset ι} (f : t ⟶ t'),
      pointMap (animatedAlgebras.piZero k) (trivialisedBase η' φ)
          ((nerve.edgeMk f).map (cosetPoints ι η η' φ hfac)) ≫ (e t').hom = (e t).hom ≫ f.base)
    (hre : ∀ t : Coset ι, (e t).hom.hom
        (r ((cosetPoints ι η η' φ hfac).app (op ⦋0⦌) (nerveEquiv.symm t))) =
      (pointAlgebraHom t.point).hom c)
    {t t' : Coset ι} (f : t ⟶ t') (hét : f.base.hom.toRingHom.Etale)
    (hf : InvertsUniversally f.base ((pointAlgebraHom t.point).hom c)) :
    IsLocalisationAt (animatedAlgebras.piZero k)
      (((nerve.edgeMk f).map (cosetPoints ι η η' φ hfac)).map (trivialisedBase η' φ))
      (r ((cosetPoints ι η η' φ hfac).app (op ⦋0⦌) (nerveEquiv.symm t))) := by
  let a := (nerve.edgeMk f).map (cosetPoints ι η η' φ hfac)
  let rt := r ((cosetPoints ι η η' φ hfac).app (op ⦋0⦌) (nerveEquiv.symm t))
  have hE : animatedAlgebras.IsEtale (a.map (trivialisedBase η' φ)).edge :=
    (congrArg animatedAlgebras.IsEtale ((cosetPoints_map_base ι η η' φ hfac f).trans
      (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌)) rfl))).mpr
        (isEtale_ofAlgebra f.base hét)
  have hpm : pointMap (animatedAlgebras.piZero k) (trivialisedBase η' φ) a =
      (e t).hom ≫ f.base ≫ (e t').inv :=
    ((Iso.eq_comp_inv _).2 (he f)).trans (Category.assoc _ _ _)
  have hinv : InvertsUniversally (pointMap (animatedAlgebras.piZero k) (trivialisedBase η' φ) a)
      rt := by
    rw [hpm]
    refine InvertsUniversally.of_iso (e t) (e t') ?_
    rw [hre t]
    exact hf
  exact isLocalisationAt_map a (animatedAlgebras.isCoCartesianEdge_of_isEtale hT hE) hinv

include hfac in
/-- **The loops of `BG` are `G`**, from those of `S` at the trivial torsor of the larger group
and the corepresentation of the trivialised points at which a function is invertible. -/
theorem isInitialOver_torsorArrows_of_subgroup_unitLocus
    (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hS : SSet.leftFibrations S.hom) (hφ : SSet.leftFibrations φ.left)
    (hloop : ∀ R : TrivialTorsors k K, IsInitialOver
      (pullback.snd (sliceEnd (torsorVertex K η')) (arrowTarget S.left) ≫ arrowSource S.left)
      ((torsorArrows η').app _ (universalPair R)))
    {r : ∀ v, pointRing (animatedAlgebras.piZero k) (trivialisedBase η' φ) v}
    (hr : IsNaturalElement (animatedAlgebras.piZero k) (trivialisedBase η' φ) r)
    (c : CommAlgCat.of k K)
    (e : ∀ t : Coset ι, pointRing (animatedAlgebras.piZero k) (trivialisedBase η' φ)
        ((cosetPoints ι η η' φ hfac).app (op ⦋0⦌) (nerveEquiv.symm t)) ≅ t.base)
    (he : ∀ {t t' : Coset ι} (f : t ⟶ t'),
      pointMap (animatedAlgebras.piZero k) (trivialisedBase η' φ)
          ((nerve.edgeMk f).map (cosetPoints ι η η' φ hfac)) ≫ (e t').hom = (e t).hom ≫ f.base)
    (hre : ∀ t : Coset ι, (e t).hom.hom
        (r ((cosetPoints ι η η' φ hfac).app (op ⦋0⦌) (nerveEquiv.symm t))) =
      (pointAlgebraHom t.point).hom c)
    (hc₁ : IsUnit ((pointAlgebraHom (1 : (affineGroupFunctor k K).obj (CommAlgCat.of k k))).hom c))
    (hcH : IsUnit ((groupHomComap ι).hom c))
    {B : CommAlgCat.{u} k}
    {x : (InfinityCat.fullSubcomplex (pullback φ.left (sliceEnd (torsorVertex K η')))
      (unitLocus (animatedAlgebras.piZero k) (trivialisedBase η' φ) r) : SSet.{u + 1}) _⦋0⦌}
    (hx : IsStronglyInitial x) (ψ : B ⟶ CommAlgCat.away c) (hψ : ψ.hom.toRingHom.Flat)
    (hpts : ∀ (t : Coset ι) (ht : IsUnit ((pointAlgebraHom t.point).hom c)), ∃ α : SSet.Edge x.1
        ((cosetPoints ι η η' φ hfac).app (op ⦋0⦌) (nerveEquiv.symm t)),
      (trivialisedBase η' φ).app _ α.edge =
        (ofAlgebraEdge k (ψ ≫ CommAlgCat.awayDesc (pointAlgebraHom t.point) ht)).edge)
    (hH : IsPushout ψ
      (ψ ≫ CommAlgCat.awayDesc
        (pointAlgebraHom (1 : (affineGroupFunctor k K).obj (CommAlgCat.of k k))) hc₁)
      (CommAlgCat.awayDesc (groupHomComap ι) hcH) (CommAlgCat.ofHom (Algebra.ofId k H)))
    (R : TrivialTorsors k H) :
    IsInitialOver
      (pullback.snd (sliceEnd (torsorVertex H η)) (arrowTarget BG.left) ≫ arrowSource BG.left)
      ((torsorArrows η).app _ (universalPair R)) := by
  have := animatedAlgebras.quasicategory k
  have := hS.innerFibration
  have : Quasicategory S.left := quasicategory_of_innerFibration S.hom
  have := hφ.innerFibration
  have : Quasicategory BG.left := quasicategory_of_innerFibration φ.left
  rw [isInitialOver_torsorArrows_iff]
  refine isStronglyInitial_torsorPairs_of_originPairs ι η η' φ hfac R (universalArrow R) ?_
  let W := pullback φ.left (sliceEnd (torsorVertex K η'))
  let pW : W ⟶ animatedAlgebras k := trivialisedBase η' φ
  let π := animatedAlgebras.piZero k
  let g : trivialisedPairs φ.left (torsorVertex K η') (torsorImage η R) ⟶ W :=
    pullback.fst (pullback.fst φ.left (sliceEnd (torsorVertex K η')))
      (sliceEnd (torsorImage η R))
  let w : W _⦋0⦌ := originCoset ι η η' φ hfac
  let t₀ := universalCosetArrow ι R
  let t₂ := localisedCosetArrow ι R c
  let t₁ := (toCosetArrows ι R).obj (StructuredArrow.mk (Translation.unitHom R))
  let P₀ := (cosetPairs ι η η' φ hfac R).app (op ⦋0⦌)
  let q := P₀ (nerveEquiv.symm t₀)
  have hfst : SSet.leftFibrations (pullback.fst φ.left (sliceEnd (torsorVertex K η'))) :=
    MorphismProperty.pullback_fst (P := leftHornInclusions.rlp) _ _ (leftFibrations_sliceEnd _)
  have hpW : SSet.leftFibrations pW := MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hfst
    (MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hφ hS)
  have hg : SSet.leftFibrations g :=
    MorphismProperty.pullback_fst (P := leftHornInclusions.rlp) _ _ (leftFibrations_sliceEnd _)
  have hgp : SSet.leftFibrations (g ≫ pW) :=
    MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hg hpW
  have := hfst.innerFibration
  have : Quasicategory W :=
    quasicategory_of_innerFibration (pullback.fst φ.left (sliceEnd (torsorVertex K η')))
  -- the universal pair in `S` gives the initial lifted pair
  have hq : IsStronglyInitial q := by
    refine IsStronglyInitial.of_trivialFibrations (rlp_trivialisedPairsMap φ.left _ _ hφ) ?_
    rw [← isInitialOver_pairsToArrows_iff]
    refine (congrArg (IsInitialOver _) ?_).mpr (hloop ((inducedTorsors ι).obj R))
    refine (congrArg (fun f => f.app (op ⦋0⦌) (nerveEquiv.symm t₀))
      (cosetPairs_pairsToArrows ι η η' φ hfac R)).trans ?_
    refine congrArg ((torsorArrows η').app (op ⦋0⦌)) ?_
    refine ComposableArrows.ext₀ ?_
    exact congrArg (structuredToComma ((inducedTorsors ι).obj R)).obj
      (inducedArrows_universalCosetArrow ι R)
  have hgt : ∀ t : StructuredArrow R (subgroupTranslation ι).torsorFunctor,
      g.app _ (P₀ (nerveEquiv.symm t)) =
        (cosetPoints ι η η' φ hfac).app (op ⦋0⦌) (nerveEquiv.symm t.right) := fun t =>
    (congrArg (fun f : nerve (StructuredArrow R (subgroupTranslation ι).torsorFunctor) ⟶ W =>
      f.app (op ⦋0⦌) (nerveEquiv.symm t)) (cosetPairs_fst ι η η' φ hfac R)).trans
      (congrArg ((cosetPoints ι η η' φ hfac).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
  have hmem : ∀ t : Coset ι, IsUnit ((pointAlgebraHom t.point).hom c) →
      (cosetPoints ι η η' φ hfac).app (op ⦋0⦌) (nerveEquiv.symm t) ∈ unitLocus π pW r :=
    fun t ht => by
      have h := ((hre t).symm ▸ ht).map (e t).inv.hom
      exact (congrArg IsUnit (congrArg (fun m => m.hom
        (r ((cosetPoints ι η η' φ hfac).app (op ⦋0⦌) (nerveEquiv.symm t))))
          (e t).hom_inv_id)).mp h
  have hc₂ : IsUnit ((pointAlgebraHom t₂.right.point).hom c) := by
    rw [pointAlgebraHom_localised]
    exact (CommAlgCat.isUnit_awayMap c).map
      (groundTensorInclusion R.base (CommAlgCat.away c)).hom
  -- the localised universal coset is initial among the lifted pairs over the locus
  let E := (nerve.edgeMk (localisingCosetHom ι R c)).map (cosetPairs ι η η' φ hfac R)
  have hE : IsLocalisationAt π (E.map (g ≫ pW)) (r (g.app _ q)) := by
    have key : ∀ {a b a' b' : W _⦋0⦌} (E₁ : SSet.Edge a b) (E₂ : SSet.Edge a' b'), a = a' →
        b = b' → E₁.edge = E₂.edge → IsLocalisationAt π (E₂.map pW) (r a') →
        IsLocalisationAt π (E₁.map pW) (r a) := by
      intro a b a' b' E₁ E₂ h₁ h₂ h₃ h
      subst h₁ h₂
      obtain rfl := SSet.Edge.ext h₃
      exact h
    refine key (E.map g)
      ((nerve.edgeMk (localisingCosetHom ι R c).right).map (cosetPoints ι η η' φ hfac))
      (hgt t₀) (hgt t₂) ?_ (isLocalisationAt_cosetPoints_map ι η η' φ hfac hT r c e he hre
        (localisingCosetHom ι R c).right (etale_groundTensorMap R.base c) ?_)
    · exact (congrArg (fun f : nerve (StructuredArrow R (subgroupTranslation ι).torsorFunctor) ⟶
          W => f.app (op ⦋1⦌) (nerve.edgeMk (localisingCosetHom ι R c)).edge)
        (cosetPairs_fst ι η η' φ hfac R)).trans
        (congrArg ((cosetPoints ι η η' φ hfac).app (op ⦋1⦌))
          (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm))
    · exact invertsUniversally_groundTensorMap R.base c
  have hrP := @IsNaturalElement.comp _ _ _ _ _ _ pW _ (@hr) g
  have hy₂ : P₀ (nerveEquiv.symm t₂) ∈ Set.univ ∩ unitLocus π (g ≫ pW) fun z => r (g.app _ z) :=
    ⟨Set.mem_univ _, (Set.mem_of_eq_of_mem (hgt t₂) (hmem t₂.right hc₂) :
      g.app _ (P₀ (nerveEquiv.symm t₂)) ∈ unitLocus π pW r)⟩
  have hy := hE.isStronglyInitial_push hgp (@hrP) (hx := Set.mem_univ _)
    (isStronglyInitial_univ hq) E hy₂
  -- the locus, the lifted pairs over it and the arrows out of the identity coset
  let U := InfinityCat.fullSubcomplex W (unitLocus π pW r)
  let Y := InfinityCat.fullSubcomplex (trivialisedPairs φ.left (torsorVertex K η')
    (torsorImage η R)) (Set.univ ∩ unitLocus π (g ≫ pW) fun z => r (g.app _ z))
  let gU : (Y : SSet.{u + 1}) ⟶ U := SSet.Subcomplex.lift (Y.ι ≫ g)
    (range_le_fullSubcomplex _ fun b => ((vertex_mem_fullSubcomplex_iff _).1 b.2).2)
  have hw : w ∈ unitLocus π pW r := hmem _ ((congrArg (fun m => IsUnit (m.hom c))
    (congrArg pointAlgebraHom (map_one (ι.app (CommAlgCat.of k k)).hom))).mpr hc₁)
  let h : LeftLocalization.slice w ⟶ U := SSet.Subcomplex.lift (sliceEnd w)
    (range_le_fullSubcomplex _ fun b => hr.mem_unitLocus_of_edge (LeftLocalization.sliceEdge b) hw)
  have hUι : SSet.leftFibrations U.ι :=
    leftFibrations_fullSubcomplex_ι _ fun a ha => hr.mem_unitLocus_of_edge a ha
  have hgU : SSet.leftFibrations gU := by
    refine leftFibrations_of_comp_mono U.ι ?_
    rw [SSet.Subcomplex.lift_ι]
    exact MorphismProperty.comp_mem leftHornInclusions.rlp _ _
      (leftFibrations_fullSubcomplex_ι _ fun a ha =>
        ⟨Set.mem_univ _, hrP.mem_unitLocus_of_edge a ha.2⟩) hg
  have hh : SSet.leftFibrations h := by
    refine leftFibrations_of_comp_mono U.ι ?_
    rw [SSet.Subcomplex.lift_ι]
    exact leftFibrations_sliceEnd w
  -- pairs with an arrow from the identity coset lie over the locus
  have hfstY : ∀ b, (pullback.fst g (sliceEnd w)).app (op ⦋0⦌) b ∈
      Set.univ ∩ unitLocus π (g ≫ pW) fun z => r (g.app _ z) := fun b =>
    ⟨Set.mem_univ _, (Set.mem_of_eq_of_mem (congrArg (fun f : pullback g (sliceEnd w) ⟶ W =>
      f.app (op ⦋0⦌) b) pullback.condition)
        (hr.mem_unitLocus_of_edge (LeftLocalization.sliceEdge
          ((pullback.snd g (sliceEnd w)).app _ b)) hw) :
      (pullback.fst g (sliceEnd w) ≫ g).app (op ⦋0⦌) b ∈ unitLocus π pW r)⟩
  let u := (originPairs ι η η' φ hfac R).app (op ⦋0⦌) (universalArrow R)
  refine (isStronglyInitial_app_iff_of_trivialFibration
    (rlp_forgetTrivialisation φ.left (torsorVertex K η') (torsorImage η R) w) u).2 ?_
  refine isStronglyInitial_pullback_of_subcomplexes g (sliceEnd w) gU h
    (SSet.Subcomplex.lift_ι _ _) (SSet.Subcomplex.lift_ι _ _)
    (range_le_fullSubcomplex _ hfstY) u fun u' hu' => ?_
  -- the two edges out of the initial point of the locus
  obtain ⟨α, hα⟩ := hpts t₂.right hc₂
  obtain ⟨β, hβ⟩ := hpts ((translationCoset ι).obj Translation.origin)
    ((congrArg (fun m => IsUnit (m.hom c))
      (congrArg pointAlgebraHom (map_one (ι.app (CommAlgCat.of k k)).hom))).mpr hc₁)
  let y : (Y : SSet.{u + 1}) _⦋0⦌ :=
    ⟨P₀ (nerveEquiv.symm t₂), (vertex_mem_fullSubcomplex_iff _).2 hy₂⟩
  obtain ⟨αU, hαU⟩ :=
    exists_edge_fullSubcomplex (x := x) (y := gU.app _ y) (α.ofEq rfl (hgt t₂).symm)
  obtain ⟨βU, hβU⟩ :=
    exists_edge_fullSubcomplex (x := x) (y := ⟨w, (vertex_mem_fullSubcomplex_iff _).2 hw⟩) β
  have hu₁ : (pullback.fst g (sliceEnd w)).app _ u = P₀ (nerveEquiv.symm t₁) :=
    (congrArg (fun f : nerve (StructuredArrow R (Translation.forgetPoint k H)) ⟶
        trivialisedPairs φ.left (torsorVertex K η') (torsorImage η R) =>
          f.app (op ⦋0⦌) (universalArrow R)) (pullback.lift_fst _ _ _)).trans
      (congrArg ((cosetPairs ι η η' φ hfac R).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
  have hu₂ := hu'.trans hu₁
  obtain ⟨aY, haY⟩ := exists_edge_fullSubcomplex (x := y)
    (y := (pullback.fst gU h).app _ u')
    (((nerve.edgeMk (localisedCosetHom ι R hcH)).map (cosetPairs ι η η' φ hfac R)).ofEq rfl
      hu₂.symm)
  have hbase : ∀ t : StructuredArrow R (subgroupTranslation ι).torsorFunctor,
      pW.app (op ⦋0⦌) (g.app _ (P₀ (nerveEquiv.symm t))) =
        (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm t.right.base) :=
    fun t =>
    (congrArg (fun f : nerve (StructuredArrow R (subgroupTranslation ι).torsorFunctor) ⟶
        animatedAlgebras k => f.app (op ⦋0⦌) (nerveEquiv.symm t))
      (cosetPairs_base ι η η' φ hfac R)).trans
      (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
  have e₂ : CommAlgCat.awayDesc (pointAlgebraHom t₂.right.point) hc₂ =
      groundTensorInclusion R.base (CommAlgCat.away c) :=
    CommAlgCat.awayHom_ext ((CommAlgCat.awayMap_awayDesc _ _).trans
      (pointAlgebraHom_localised ι R c))
  refine isStronglyInitial_pullback_of_ground hT
    (MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hUι hpW) hgU hh hx (y := y) hy
    (isStronglyInitial_identityArrow w) (w := ⟨w, (vertex_mem_fullSubcomplex_iff _).2 hw⟩)
    (Subtype.ext (sliceEnd_identityArrow w))
    (ψ := ψ ≫ groundTensorInclusion R.base (CommAlgCat.away c))
    (hH.paste_horiz (isPushout_groundTensorInclusion R.base
      (CommAlgCat.awayDesc (groupHomComap ι) hcH)))
    (RingHom.Flat.comp hψ (flat_groundTensorInclusion R.base (CommAlgCat.away c)))
    αU ((congrArg (fun a => pW.app (op ⦋1⦌) a.edge) hαU).trans
      (hα.trans (congrArg (fun m => (ofAlgebraEdge k (ψ ≫ m)).edge) e₂)))
    βU ((congrArg (fun a => pW.app (op ⦋1⦌) a.edge) hβU).trans
      (hβ.trans (congrArg (fun m => (ofAlgebraEdge k (ψ ≫ m)).edge) (CommAlgCat.awayHom_ext ?_))))
    _ ((congrArg (fun z => pW.app (op ⦋0⦌) (g.app _ z)) hu₂).trans (hbase t₁)) aY ?_
  · exact (CommAlgCat.awayMap_awayDesc _ _).trans ((congrArg pointAlgebraHom
      (map_one (ι.app (CommAlgCat.of k k)).hom)).trans (CommAlgCat.awayMap_awayDesc _ _).symm)
  · refine congrArg (π.app (op ⦋1⦌)) ?_
    refine (congrArg (fun a => pW.app (op ⦋1⦌) (g.app _ a.edge)) haY).trans ?_
    refine (congrArg (fun f : nerve (StructuredArrow R (subgroupTranslation ι).torsorFunctor) ⟶
      animatedAlgebras k => f.app (op ⦋1⦌) (nerve.edgeMk (localisedCosetHom ι R hcH)).edge)
        (cosetPairs_base ι η η' φ hfac R)).trans ?_
    exact congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌))
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

end SatakeTheory.RankOne.DerivedGeometry
