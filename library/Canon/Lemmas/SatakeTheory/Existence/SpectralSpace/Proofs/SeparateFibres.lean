import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.PowerFibres
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Proofs.TightClasses
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Proofs.ToRepresentations

/-!
# The spaces of representations over tuples whose labels have one point as soon as they meet

Over such a tuple a map from its formal neighbourhood to `W` is a point of `W` for each class of
labels: the tight incidences out of the tuple are its classes over algebras that are not zero.

## Main results

* `SatakeTheory.isWeakEquivalence_fibre_toRepresentations`: the fibres over such tuples.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial MonoidalCategory InfinityCat
  DerivedGeometry LanglandsStatement ClassicalLanglands InfinityCat.mappingFibration
  CartesianMonoidalCategory InfinityCat.LeftLocalization SSet.ArrowRetraction

noncomputable section

namespace SatakeTheory

/-- **A map from a power to a mapping object** whose ends may be restricted is a weak equivalence on
the fibre at a point when restriction of maps along the map of exponents over the arrows out of the
point is one. -/
theorem isWeakEquivalence_fibre_of_ends {N S A : SSet.{u}} {p : N ⟶ S} {a : S ⟶ A}
    {N₀ N' : Over S} (γ : N'.left ⟶ N) (hγ : γ ≫ p = N'.hom) {V : Over A} [SSet.Quasicategory S]
    (hp : IsDiscreteRightFibration p) (hV : SSet.leftFibrations V.hom) (j : N' ⟶ N₀)
    (hj : (MorphismProperty.monomorphisms SSet.{u}).rlp (precomp j ((Over.pullback a).obj V)).left)
    (f : Over.mk (variablePower.hom p a V.hom) ⟶ mappingFibration N₀ ((Over.pullback a).obj V))
    (hf : pairsEnd j (Over.mk (variablePower.hom p a V.hom)) ≫ (uncurry f).left ≫
      pullback.fst V.hom a = exponentMap γ hγ (variablePower.hom p a V.hom) ≫
        variablePower.ev p a V.hom) (s : S _⦋0⦌)
    (h : HigherCat.IsWeakEquivalence
      (mapOver.precomp (exponentMap γ hγ (outArrows (SSet.const s : Δ[0] ⟶ S)).hom)
        (exponentMap_hom γ hγ (a := a) _) V.hom)) :
    HigherCat.IsWeakEquivalence
      (pullback.map (variablePower.hom p a V.hom) (SSet.const (X := Δ[0]) s)
        (mappingFibration N₀ ((Over.pullback a).obj V)).hom (SSet.const s) f.left (𝟙 _) (𝟙 _)
          ((Category.comp_id _).trans (Over.w f).symm)
          ((Category.comp_id _).trans (Category.id_comp _).symm)) := by
  have h₁ := isWeakEquivalence_fibre_of_exponentMap γ hγ (f ≫ precomp j _)
    ((congrArg (· ≫ pullback.fst _ _) (uncurry_precomp j f)).trans
      ((Category.assoc _ _ _).trans hf)) hp hV s h
  have h₂ := CobordismLow.isWeakEquivalence_of_rlp fun i _ =>
    rlp_pullback_map (Over.w (precomp j ((Over.pullback a).obj V))) hj (SSet.const (X := Δ[0]) s) i
      (MorphismProperty.monomorphisms.infer_property i)
  refine h₂.of_comp_right ?_
  rw [pullback.map_comp]
  simp only [Category.comp_id]
  exact h₁

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- Tuples along an arrow. -/
theorem HasSeparatePoints.of_edge {s s' : (operationTuples X).left _⦋0⦌} (ε : SSet.Edge s s')
    (h : HasSeparatePoints X (OneLabel.tupleAt X s)) :
    HasSeparatePoints X (OneLabel.tupleAt X s') :=
  h.of_hom (nerve.homEquiv (ε.map (tupleNerve X)))

/-- The ends of the arrows out of a tuple whose labels have one point as soon as they meet. -/
theorem HasSeparatePoints.outArrows {s : (operationTuples X).left _⦋0⦌}
    (h : HasSeparatePoints X (OneLabel.tupleAt X s))
    (d : (outArrows (SSet.const s : Δ[0] ⟶ (operationTuples X).left)).left _⦋0⦌) :
    HasSeparatePoints X (OneLabel.tupleAt X
      ((outArrows (SSet.const s : Δ[0] ⟶ (operationTuples X).left)).hom.app _ d)) := by
  let g := pullback.snd (SSet.const s : Δ[0] ⟶ (operationTuples X).left)
    (source (operationTuples X).left)
  have h₀ : SSet.ι₀ ≫ toHomotopy g = SSet.const s :=
    (comp_source g).symm.trans (pullback.condition.symm.trans (SSet.comp_const _ _))
  have h₁ : (SSet.ι₀ ≫ toHomotopy g).app _ d = s := by rw [h₀]; exact SSet.const_app_vertex _ _
  refine (congrArg (fun m : _ ⟶ (operationTuples X).left => HasSeparatePoints X
    (OneLabel.tupleAt X (m.app _ d))) (comp_target g)).mpr
      (HasSeparatePoints.of_edge (homotopyEdge (toHomotopy g) d) ?_)
  exact (congrArg (fun v => HasSeparatePoints X (OneLabel.tupleAt X v)) h₁).mpr h

variable [IsSeparated X.hom]

/-- Restriction to tight incidences of maps out of classes. -/
theorem isWeakEquivalence_precomp_tightToClass [Algebra ℚ k]
    (hT : InfinityCat.IsEquivalence (toAnimated k)) {W : Over (animatedAlgebras k)}
    (hW : SSet.leftFibrations W.hom) (hP : PreservesFiniteProductsOfPoints W) {T : SSet.{u + 1}}
    {t : T ⟶ (operationTuples X).left} (htS : SSet.leftFibrations t)
    (ht : ∀ d : T _⦋0⦌, HasSeparatePoints X (OneLabel.tupleAt X (t.app _ d)))
    {c : pullback t ((tightIncidences X).ι ≫ (operationIncidence X).hom) ⟶ animatedAlgebras k}
    (hc : tightToClass t ≫ pullback.fst t (classesOver X).hom ≫ t ≫ operationTuples.toAlgebras X =
      c) :
    HigherCat.IsWeakEquivalence (mapOver.precomp (tightToClass t) hc W.hom) := by
  have := quasicategory_operationTuples X
  have : SSet.Quasicategory (classesOver X).left :=
    quasicategory_pullback_nerveMap (tupleNerve X) (PresheafElements.proj (labelClasses X))
  have := SSet.leftFibrations.innerFibration (MorphismProperty.pullback_snd
    (P := SSet.leftHornInclusions.rlp) t (classesOver X).hom htS)
  have : SSet.Quasicategory (pullback t (classesOver X).hom) :=
    SSet.quasicategory_of_innerFibration (pullback.snd t (classesOver X).hom)
  have key : ∀ {b : pullback t (classesOver X).hom ⟶ animatedAlgebras k}
      (_ : classPoint ht ≫ incidenceAlgebras X = b) (hc : tightToClass t ≫ b = c),
      HigherCat.IsWeakEquivalence (mapOver.precomp (tightToClass t) hc W.hom) := by
    rintro _ rfl hc
    have hr : HigherCat.IsWeakEquivalence
        (restr (subι (classPoint ht ≫ incidenceAlgebras X) (nonzeroClasses ht)) W) :=
      CobordismLow.isWeakEquivalence_of_rlp fun i _ =>
        restricts_nonzeroPart hT hW hP _ i (MorphismProperty.monomorphisms.infer_property i)
    have hj : (tightClassesIso ht).hom ≫ (nonzeroClasses ht).ι ≫ classPoint ht ≫
        incidenceAlgebras X = c := by
      rw [← Category.assoc, tightClassesIso_hom_ι, hc]
    have := isIso_precomp (tightClassesIso ht).hom hj W.hom
    have h := hr.comp (HigherCat.isWeakEquivalence_of_isIso
      (mapOver.precomp (tightClassesIso ht).hom hj W.hom))
    rw [SSet.ArrowRetraction.precomp_comp] at h
    exact precomp_congr (tightClassesIso_hom_ι ht) _ hc ▸ h
  refine key ?_ hc
  rw [← Category.assoc, classPoint_hom, Category.assoc]


/-- **Over tuples whose labels have one point as soon as they meet** the spaces with a point of `W`
for each class of labels are the spaces of representations. -/
theorem isWeakEquivalence_fibre_toRepresentations [Algebra ℚ k]
    (hT : InfinityCat.IsEquivalence (toAnimated k)) {W : Prestack k}
    (hP : PreservesFiniteProductsOfPoints W.obj) {f : spectralSpace X W ⟶ representationPoints X W}
    (hf : pairsEnd (partι (operationIncidence X) (tightIncidences X)) (spectralSpace X W) ≫
      (mappingFibration.uncurry f).left ≫ pullback.fst _ _ = tightValue X W)
    {s : (operationTuples X).left _⦋0⦌} (hs : HasSeparatePoints X (OneLabel.tupleAt X s)) :
    HigherCat.IsWeakEquivalence (pullback.map (spectralSpace X W).hom (SSet.const (X := Δ[0]) s)
      (representationPoints X W).hom (SSet.const s) f.left (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans (Over.w f).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)) := by
  have := quasicategory_operationTuples X
  exact isWeakEquivalence_fibre_of_ends (N' := Over.mk ((tightIncidences X).ι ≫
      (operationIncidence X).hom)) (classOfTight X) classOfTight_hom
    (isDiscreteRightFibration_classesOver X) W.property _ (rlp_precomp_tight hT W.property hP) f hf
    s (isWeakEquivalence_precomp_tightToClass hT W.property hP
      (MarkedPair.leftFibrations_outArrows s) hs.outArrows _)

end SatakeTheory
