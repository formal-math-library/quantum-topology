import Canon.Lemmas.SatakeTheory.Existence.Haar.Proofs.SeparatePoints
import Canon.Lemmas.SatakeTheory.Existence.Proofs.Colimits.TransportPush
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Proofs.LabelValues
import Canon.Lemmas.SatakeTheory.Unique.Generation.Proofs.RepresentationKernel
import Canon.Lemmas.SatakeTheory.Unique.RepresentationStrata.Proofs.LabelledRepresentations
import Canon.Lemmas.SatakeTheory.Unique.Representations.Proofs.Evaluation
import Canon.Lemmas.SatakeTheory.Unique.TrivialPush.Proofs.PrestackProducts

/-!
# Values of maps from formal neighbourhoods at labels

A point of the space on which representations live is a tuple of points with a map to `W` from its
formal neighbourhood, so it has a value in `W` at every label.  Values of transported points agree
up to homotopy.  Over separate labels the points are the tuples together with their values.

## Main definitions and results

* `SatakeTheory.bundleValueAt`: the value at a label.
* `SatakeTheory.IsOperationMap.bundleValueAt`: values of transported points.
* `SatakeTheory.isPointwiseEquivalence_lift_representationTuple`: points over separate labels.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Simplicial MonoidalCategory InfinityCat SSet
  DerivedGeometry DerivedGeometry.Prestack LanglandsStatement ClassicalLanglands
  CartesianMonoidalCategory LanglandsSpectral
open Limits (pullback pullback.fst pullback.snd pullback.lift pullback.condition Fan IsLimit)

noncomputable section

namespace SatakeTheory

/-- The values of a map to a mapping object at a family of ends. -/
theorem lift_pairsEnd_uncurry {S : SSet.{u}} {N N' T Z : Over S} (j : N' ⟶ N)
    (f : T ⟶ mappingFibration N Z) {K : SSet.{u}} (g : K ⟶ T.left) (t : K ⟶ N'.left)
    (h : g ≫ T.hom = t ≫ N'.hom)
    (h' : (g ≫ f.left) ≫ (mappingFibration N Z).hom = t ≫ N'.hom) :
    pullback.lift g t h ≫ mappingFibration.pairsEnd j T ≫ (mappingFibration.uncurry f).left =
      pullback.lift (g ≫ f.left) t h' ≫ mappingFibration.pairsEnd j (mappingFibration N Z) ≫
        (mappingFibration.eval N Z).left := by
  have e : (pullback.lift g t h ≫ mappingFibration.pairsEnd j T) ≫
      pullback.lift (pullback.fst _ _ ≫ f.left) (pullback.snd _ _)
        (by rw [Category.assoc, Over.w f, pullback.condition]) =
      pullback.lift (g ≫ f.left) t h' ≫ mappingFibration.pairsEnd j (mappingFibration N Z) := by
    refine pullback.hom_ext ?_ ?_ <;> simp only [mappingFibration.pairsEnd, Category.assoc,
      pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_snd, pullback.lift_snd_assoc]
  have e' := congrArg (· ≫ (mappingFibration.eval N Z).left) e
  simp only [Category.assoc] at e'
  exact e'

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}

section

variable {K L : SSet.{u + 1}}

section Label

variable (t : K ⟶ (operationTuples X).left) (y : K ⟶ nerve (PresheafElements labelPresheaf))
  (w : t ≫ (operationTuples X).hom ≫ fst _ _ = y ≫ nerveMap (PresheafElements.proj _))

/-- A label of the operations of a family of tuples, as a label of the tuples. -/
def labelAlong : K ⟶ (labelsOver X).left :=
  (isPullback_labelsOver X).lift y t w.symm

/-- It is a label of the tuples. -/
theorem labelAlong_hom : labelAlong t y w ≫ (labelsOver X).hom = t :=
  (isPullback_labelsOver X).lift_snd _ _ _

/-- The label in a subfamily. -/
theorem comp_labelAlong (f : L ⟶ K) {t' : L ⟶ (operationTuples X).left}
    {y' : L ⟶ nerve (PresheafElements labelPresheaf)} (ht : f ≫ t = t') (hy : f ≫ y = y')
    (w' : t' ≫ (operationTuples X).hom ≫ fst _ _ = y' ≫ nerveMap (PresheafElements.proj _)) :
    f ≫ labelAlong t y w = labelAlong t' y' w' := by
  subst ht hy
  refine (isPullback_labelsOver X).hom_ext ?_ ?_
  · exact (Category.assoc _ _ _).trans ((congrArg (f ≫ ·)
      ((isPullback_labelsOver X).lift_fst _ _ _)).trans
        ((isPullback_labelsOver X).lift_fst _ _ _).symm)
  · exact (Category.assoc _ _ _).trans ((congrArg (f ≫ ·)
      ((isPullback_labelsOver X).lift_snd _ _ _)).trans
        ((isPullback_labelsOver X).lift_snd _ _ _).symm)

end Label

variable (g : K ⟶ (representationPoints X W).left)
  (y : K ⟶ nerve (PresheafElements labelPresheaf))
  (w : g ≫ representationPoints.toOperation X W = y ≫ nerveMap (PresheafElements.proj _))

/-- **The value at a label** of the operations of a family of maps from formal neighbourhoods. -/
def bundleValue : K ⟶ W.points :=
  pullback.lift g
    (labelAlong (g ≫ (representationPoints X W).hom) y ((Category.assoc _ _ _).trans w))
      (labelAlong_hom _ _ _).symm ≫ valueAtLabel X W

/-- The value lies over the algebra. -/
theorem bundleValue_proj :
    bundleValue g y w ≫ W.proj = g ≫ representationPoints.toAlgebras X W := by
  rw [bundleValue, Category.assoc, valueAtLabel_proj, pullback.lift_fst_assoc]
  rfl

/-- The value in a subfamily. -/
theorem comp_bundleValue (f : L ⟶ K) {g' : L ⟶ (representationPoints X W).left}
    {y' : L ⟶ nerve (PresheafElements labelPresheaf)} (hg : f ≫ g = g') (hy : f ≫ y = y')
    (w' : g' ≫ representationPoints.toOperation X W = y' ≫ nerveMap (PresheafElements.proj _)) :
    f ≫ bundleValue g y w = bundleValue g' y' w' := by
  subst hg hy
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ valueAtLabel X W)
    (pullback.hom_ext ?_ ?_))
  · exact (Category.assoc _ _ _).trans ((congrArg (f ≫ ·) (pullback.lift_fst _ _ _)).trans
      (pullback.lift_fst _ _ _).symm)
  · exact (Category.assoc _ _ _).trans ((congrArg (f ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((comp_labelAlong _ _ _ f (Category.assoc _ _ _).symm rfl _).trans
        (pullback.lift_snd _ _ _).symm))

end

section

variable [IsSeparated X.hom] [Algebra ℚ k] (hT : InfinityCat.IsEquivalence (toAnimated k))
  (hW : PreservesFiniteProductsOfPoints W.obj) {f : spectralSpace X W ⟶ representationPoints X W}
  (hf : mappingFibration.pairsEnd (partι (operationIncidence X) (tightIncidences X))
    (spectralSpace X W) ≫ (mappingFibration.uncurry f).left ≫ pullback.fst _ _ = tightValue X W)
include hT hW hf

/-- **The values of the maps of neighbourhoods** that a tuple with a point of `W` for each class of
labels gives are these points. -/
theorem areNaturallyEquivalentOver_bundleValue {K : SSet.{u + 1}} (g : K ⟶ (spectralSpace X W).left)
    (y : K ⟶ nerve (PresheafElements labelPresheaf))
    (w : g ≫ spectralSpace.toOperation X W = y ≫ nerveMap (PresheafElements.proj _))
    (w' : (g ≫ f.left) ≫ representationPoints.toOperation X W =
      y ≫ nerveMap (PresheafElements.proj _)) :
    AreNaturallyEquivalentOver W.proj (bundleValue (g ≫ f.left) y w') (labelValue g y w) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨h, h₀, h₁, hh⟩ := exists_labelHomotopy hT hW hf
  let t := labelAlong (g ≫ (spectralSpace X W).hom) y ((Category.assoc _ _ _).trans w)
  let l : K ⟶ labelledSpace X W := pullback.lift g t (labelAlong_hom _ _ _).symm
  have hl₁ : l ≫ pullback.fst _ _ = g := pullback.lift_fst _ _ _
  have hl₂ : l ≫ pullback.snd _ _ = t := pullback.lift_snd _ _ _
  refine SSet.areNaturallyEquivalentOver_of_overHomotopy
    (T := Over.mk (l ≫ labelledSpace.toAlgebras X W)) W.property (l ▷ Δ[1] ≫ h) ?_ ?_ ?_
  · have ht : labelAlong ((g ≫ f.left) ≫ (representationPoints X W).hom) y
        ((Category.assoc _ _ _).trans w') = t :=
      (Category.id_comp _).symm.trans (comp_labelAlong _ _ _ (𝟙 K) ((Category.id_comp _).trans
        ((Category.assoc _ _ _).trans (congrArg (g ≫ ·) (Over.w f)))) (Category.id_comp _) _)
    have hg : (g ≫ f.left) ≫ (representationPoints X W).hom = t ≫ (labelsOver X).hom :=
      (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) (Over.w f)).trans
        (labelAlong_hom _ _ _).symm)
    have key := congrArg (· ≫ pullback.fst W.obj.hom (operationTuples.toAlgebras X))
      (lift_pairsEnd_uncurry (labelIncidence X) f g t (labelAlong_hom _ _ _).symm hg)
    simp only [Category.assoc] at key
    rw [ι₀_comp_assoc, h₀]
    refine key.trans ?_
    refine congrArg (· ≫ valueAtLabel X W) (pullback.hom_ext ?_ ?_)
    · exact (pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm
    · exact (pullback.lift_snd _ _ _).trans (ht.symm.trans (pullback.lift_snd _ _ _).symm)
  · rw [ι₁_comp_assoc, h₁]
    refine (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ spectralSpace.value X W) (pullback.hom_ext ?_ ?_))
    · rw [Category.assoc, mappingFibration.pairsEnd, pullback.lift_fst, hl₁]
      exact (pullback.lift_fst _ _ _).symm
    · rw [Category.assoc, mappingFibration.pairsEnd, pullback.lift_snd]
      refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (labelClass X).left) hl₂).trans (Eq.symm ?_))
      exact pullback.lift_snd _ _ _
  · exact (Category.assoc _ _ _).trans ((congrArg (l ▷ Δ[1] ≫ ·) hh).trans
      (whiskerRight_fst_assoc _ _ _))

end

/-! ### Points over one operation -/

variable {ρ σ : FactorisationOperation.{u + 1}}

/-- The points of the spaces of representations over an operation lie over it. -/
theorem snd_toOperation_representationPoints :
    (pullback.snd _ _ : operationPoints (representationPoints.toOperation X W) ρ ⟶ _) ≫
      representationPoints.toOperation X W = SSet.const (nerveEquiv.symm ρ) :=
  pullback.condition.symm.trans (SSet.comp_const _ _)

variable (X W) in
/-- The value at a label of a map from a formal neighbourhood. -/
def bundleValueAt (j : labelPresheaf.{u}.obj (op ρ)) : representationPrestack X W ρ ⟶ W :=
  ObjectProperty.homMk (Over.homMk (bundleValue (pullback.snd _ _) (constLabel _ j)
    (snd_toOperation_representationPoints.trans (constLabel_proj _ j).symm))
      (bundleValue_proj _ _ _))

/-- The value of a family of points over one operation. -/
theorem comp_bundleValueAt {K : SSet.{u + 1}}
    (F : K ⟶ operationPoints (representationPoints.toOperation X W) ρ)
    (j : labelPresheaf.{u}.obj (op ρ)) {g : K ⟶ (representationPoints X W).left}
    (hg : F ≫ pullback.snd _ _ = g)
    (w : g ≫ representationPoints.toOperation X W =
      constLabel K j ≫ nerveMap (PresheafElements.proj _)) :
    F ≫ Prestack.Hom.points (bundleValueAt X W j) = bundleValue g (constLabel K j) w :=
  comp_bundleValue _ _ (snd_toOperation_representationPoints.trans (constLabel_proj _ j).symm) F hg
    (SSet.comp_const _ _) _

/-- **Values of transported points** agree. -/
theorem IsOperationMap.bundleValueAt {f : ρ ⟶ σ}
    {h : representationPrestack X W ρ ⟶ representationPrestack X W σ}
    (hh : IsOperationMap (leftFibrations_representationPoints X W) f h)
    (j : labelPresheaf.{u}.obj (op σ)) : AreNaturallyEquivalentOver W.proj
      (Hom.points (SatakeTheory.bundleValueAt X W (labelPresheaf.map f.op j)))
      (Hom.points (h ≫ SatakeTheory.bundleValueAt X W j)) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨L, hL, hLa, h₀, h₁⟩ := hh
  let e : PresheafElements.mk (P := labelPresheaf.{u}) ρ (labelPresheaf.map f.op j) ⟶
    PresheafElements.mk σ j := ⟨f, rfl⟩
  let y : operationPoints (representationPoints.toOperation X W) ρ ⊗ (Δ[1] : SSet.{u + 1}) ⟶
    nerve (PresheafElements labelPresheaf) :=
      snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk e).edge
  have he : SSet.yonedaEquiv.symm (nerve.edgeMk e).edge ≫ nerveMap (PresheafElements.proj _) =
      SSet.yonedaEquiv.symm (nerve.edgeMk f).edge :=
    (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm
      (ComposableArrows.ext₁ rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm))
  have hy : L ≫ representationPoints.toOperation X W = y ≫ nerveMap (PresheafElements.proj _) :=
    hL.trans ((congrArg (snd _ _ ≫ ·) he).symm.trans (Category.assoc _ _ _).symm)
  refine SSet.areNaturallyEquivalentOver_of_overHomotopy
    (T := (representationPrestack X W ρ).obj) W.property (bundleValue L y hy) ?_ ?_
      ((bundleValue_proj _ _ _).trans hLa)
  · exact comp_bundleValue _ _ hy _ h₀
      ((ι₀_snd_yonedaEquiv_symm _).trans (congrArg SSet.const (nerve.edgeMk e).src_eq))
        (snd_toOperation_representationPoints.trans (constLabel_proj _ _).symm)
  · have w : (Hom.points h ≫ pullback.snd _ _) ≫ representationPoints.toOperation X W =
        constLabel _ j ≫ nerveMap (PresheafElements.proj _) :=
      (Category.assoc _ _ _).trans ((congrArg (Hom.points h ≫ ·)
        snd_toOperation_representationPoints).trans ((SSet.comp_const _ _).trans
          (constLabel_proj _ j).symm))
    exact (comp_bundleValue _ _ hy _ h₁ ((ι₁_snd_yonedaEquiv_symm _).trans
      (congrArg SSet.const (nerve.edgeMk e).tgt_eq)) w).trans
        (comp_bundleValueAt (Hom.points h) j rfl w).symm

/-- **The points over separate labels** are the product of the tuples with the values. -/
theorem isIso_lift_spectralTuple (hρ : (FactorisationOperation.colour ρ).cluster = ⊥) {J : Type*}
    {P : Prestack k} {q : J → (P ⟶ W)} (h : IsLimit (Fan.mk P q))
    (e : J ≃ labelPresheaf.{u}.obj (op ρ)) {v : spectralPrestack X W ρ ⟶ P}
    (hv : ∀ j, v ≫ q j = spectralValue X W (e j)) : IsIso (prod.lift v (spectralTuple X W ρ)) := by
  obtain ⟨f, ⟨hf, hf'⟩, -⟩ := existsUnique_hom_of_values hρ
    (Prestack.prod.snd P (tuplePrestack X ρ)) fun j => Prestack.prod.fst _ _ ≫ q (e.symm j)
  have hf'' : f ≫ v = Prestack.prod.fst _ _ := Fan.IsLimit.hom_ext h _ _ fun j => by
    change (f ≫ v) ≫ q j = _ ≫ q j
    rw [Category.assoc, hv, hf', e.symm_apply_apply]
  refine ⟨f, (existsUnique_hom_of_values hρ (spectralTuple X W ρ) (spectralValue X W)).unique
    ⟨?_, fun j => ?_⟩ ⟨Category.id_comp _, fun j => Category.id_comp _⟩, prod.hom_ext ?_ ?_⟩
  · rw [Category.assoc, hf, prod.lift_snd]
  · rw [Category.assoc, hf', ← Category.assoc, prod.lift_fst, hv, e.apply_symm_apply]
  · rw [Category.assoc, prod.lift_fst, hf'', Category.id_comp]
  · rw [Category.assoc, prod.lift_snd, hf, Category.id_comp]

/-- Tuples of separate labels have one point for labels that meet. -/
theorem hasSeparatePoints_of_cluster_eq (hρ : (FactorisationOperation.colour ρ).cluster = ⊥)
    (b : (classicalTuples X ρ).obj) : HasSeparatePoints X b.1 := by
  obtain ⟨e, he⟩ := b
  subst he
  intro i j h
  by_contra hij
  exact h (e.2.down.2 i j ((congrArg (fun r : Setoid _ => ¬ r i j) hρ).mpr
    fun h' => hij (congrArg _ h')))

section

variable [IsSeparated X.hom] [Algebra ℚ k] (hT : InfinityCat.IsEquivalence (toAnimated k))
  (hW : PreservesFiniteProductsOfPoints W.obj) {f : spectralSpace X W ⟶ representationPoints X W}
  (hf : mappingFibration.pairsEnd (partι (operationIncidence X) (tightIncidences X))
    (spectralSpace X W) ≫ (mappingFibration.uncurry f).left ≫ pullback.fst _ _ = tightValue X W)
include hT hW hf

/-- The values of the maps of neighbourhoods that points of the spectral space give. -/
theorem areNaturallyEquivalentOver_bundleValueAt (j : labelPresheaf.{u}.obj (op ρ)) :
    AreNaturallyEquivalentOver W.proj
      (Hom.points (toRepresentationPrestack ρ f ≫ bundleValueAt X W j))
      (Hom.points (spectralValue X W j)) := by
  let p : operationPoints (spectralSpace.toOperation X W) ρ ⟶ _ := pullback.snd _ _
  let F : operationPoints (spectralSpace.toOperation X W) ρ ⟶
    operationPoints (representationPoints.toOperation X W) ρ :=
      operationPointsMap (left_toOperation f) ρ
  have hg : F ≫ pullback.snd _ _ = p ≫ f.left := operationPointsMap_snd (left_toOperation f) ρ
  have w : (p ≫ f.left) ≫ representationPoints.toOperation X W =
      constLabel _ j ≫ nerveMap (PresheafElements.proj _) :=
    (Category.assoc _ _ _).trans ((congrArg (p ≫ ·) (left_toOperation f)).trans
      (snd_toOperation.trans (constLabel_proj _ j).symm))
  have h₁ : F ≫ Hom.points (bundleValueAt X W j) = bundleValue (p ≫ f.left)
      (constLabel _ j) w := comp_bundleValueAt F j hg w
  have h := areNaturallyEquivalentOver_bundleValue hT hW hf p (constLabel _ j)
    (snd_toOperation.trans (constLabel_proj _ j).symm) w
  rw [← h₁] at h
  exact h

variable (hρ : (FactorisationOperation.colour ρ).cluster = ⊥)
include hρ

/-- Over separate labels the map to the spaces of representations is an equivalence. -/
theorem isPointwiseEquivalence_toRepresentationPrestack :
    IsPointwiseEquivalence (toRepresentationPrestack ρ f) :=
  (isEquivalenceOnFibres_toRepresentations hT hW hf).isPointwiseEquivalence fun _ =>
    (congrArg (HasSeparatePoints X) (tupleAt_fibreTuples X ρ _)).mpr
      (hasSeparatePoints_of_cluster_eq hρ _)

/-- **Over separate labels** the spaces of representations are the product of the tuples with the
values. -/
theorem isPointwiseEquivalence_lift_representationTuple {J : Type*} {P : Prestack k}
    {q : J → (P ⟶ W)} (h : IsLimit (Fan.mk P q)) (e : J ≃ labelPresheaf.{u}.obj (op ρ))
    {v : representationPrestack X W ρ ⟶ P} {v' : spectralPrestack X W ρ ⟶ P}
    (hv' : ∀ j, v' ≫ q j = spectralValue X W (e j)) (hv : AreNaturallyEquivalentOver P.proj
      (Hom.points (toRepresentationPrestack ρ f ≫ v)) (Hom.points v')) :
    IsPointwiseEquivalence (prod.lift v (representationTuple X W ρ)) := by
  have := isIso_lift_spectralTuple hρ h e hv'
  refine (isPointwiseEquivalence_toRepresentationPrestack hT hW hf hρ).of_comp_left ?_
  have ht : toRepresentationPrestack ρ f ≫ representationTuple X W ρ = spectralTuple X W ρ :=
    operationPrestackMap_comp rfl rfl (left_toOperation f) (left_toAlgebras f) _ _ _ ρ (Over.w f)
      rfl rfl
  have hl : toRepresentationPrestack ρ f ≫ prod.lift v (representationTuple X W ρ) =
      prod.lift (toRepresentationPrestack ρ f ≫ v) (spectralTuple X W ρ) :=
    prod.hom_ext (by rw [Category.assoc, prod.lift_fst, prod.lift_fst])
      (by rw [Category.assoc, prod.lift_snd, prod.lift_snd, ht])
  rw [hl]
  exact (isPointwiseEquivalence_iff_of_equivalent (areNaturallyEquivalentOver_lift _ hv)).2
    (isPointwiseEquivalence_of_isIso _)

end

end SatakeTheory

end
