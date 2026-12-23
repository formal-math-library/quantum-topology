import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.CouniversalSections
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.EvaluationFullyFaithful

/-!
# Sections of colours that come from sheaves on local systems

A sheaf on the maps from neighbourhoods of finite subsets of a curve with marked points gives
sections of colours.  If it is the pushforward along evaluation of a sheaf that comes from the local
systems with the marks, these sections come from the spectral family.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main results

* `SatakeTheory.mem_fibrewiseImage_of_markedColours`: with marked points.
* `SatakeTheory.mem_fibrewiseImage_of_evaluation`: without marked points.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
open DerivedGeometry.Prestack (QCoh underlyingPullback)
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) {BG : Prestack k}
  {t : newColours (representationFamily.proj X BG) ⟶ representationFamily X BG}
  (ht : t ≫ representationFamily.proj X BG =
    pullback.snd _ _ ≫ nerveMap LabelledOperator.coloursLast)
  (ht' : IsTransportOf (representationFamily.proj X BG) LabelledOperator.coloursIso.hom
    (pullback.snd _ _) (pullback.fst _ _) t)
  (Y : ColourEmbedding (plainProj (spectralFamily.proj X BG)) (representationFamily.proj X BG)
    (pullback.fst _ _ ≫ spectralFamily.keepColours X BG))
  (hY : Y.orbit = evaluationOrbit x₀ ht)

/-- The new colours, with the further one last. -/
abbrev toLast : newColours (representationFamily.proj X BG) ⟶
    pullback (nerveMap LabelledOperator.coloursLast) (representationFamily.proj X BG) :=
  pullback.lift (pullback.snd _ _) t ht.symm

include ht' hY in
/-- **Sections of colours of a sheaf come from the spectral family** if the sheaf is the pushforward
along evaluation of one that comes from the local systems with the marks. -/
theorem mem_fibrewiseImage_of_markedColours {n : ℕ}
    {V : (colourSectionsOver (representationFamily.proj X BG) (PlainOperator.moduleObject n) :
      SSet.{u + 1}) _⦋0⦌} {M : (QCoh (markedSpread X BG (ULift.{u} (Fin n))) : SSet.{u + 1}) _⦋0⦌}
    {ν : Edge ((fibreMap (SectionFamily.map (toLast ht) (pullback.lift_fst _ _ _))
      (SectionFamily.map_proj _ _) _).app _ V) ((markedColours X BG n).app _ M)}
    (hν : IsInvertibleEdge ν)
    {d : (QCoh (localSystemsWithTuples X BG (ULift.{u} (Fin n))) : SSet.{u + 1}) _⦋0⦌}
    (θ : Edge ((underlyingPullback (markedEvaluation X BG (ULift.{u} (Fin n)))).app _ M)
      ((underlyingPullback (withMarks X BG (ULift.{u} (Fin n)))).app _ d))
    (hθ : ∀ (κ : Type u) [Finite κ] [Nonempty κ] (u : ULift.{u} (Fin n) → κ)
      (m : Edge ((underlyingPullback (restrictToTuple X BG κ)).app _
          ((underlyingPullback (spreadMarked X BG u)).app _ M))
        ((underlyingPullback (withTuplesMarked X BG u)).app _
          ((underlyingPullback (withMarks X BG (ULift.{u} (Fin n)))).app _ d))),
      m.edge = (underlyingPullback (withTuplesMarked X BG u)).app _ θ.edge →
        ∀ Z, Function.Bijective (pullbackThen (restrictToTuple X BG κ) (edgeHo m) Z)) :
    V.1 ∈ fibrewiseImage (SectionFamily.proj _ _) Y.map := by
  have hr := LanglandsSpectral.isCoCartesianFibration_representationFamily X BG
  have hq : IsCoCartesianFibration (plainProj (spectralFamily.proj X BG)) :=
    .of_isPullback (IsPullback.of_hasPullback _ _)
      (LanglandsTheory.SpectralFibration.isCoCartesianFibration_spectralFamily X BG)
  have := hq.1
  have hl := hr.of_isPullback (IsPullback.of_hasPullback
    (nerveMap LabelledOperator.coloursLast.{u + 1}) (representationFamily.proj X BG)).flip
  have hm : IsCoCartesianFibration (pullback.snd (representationFamily.proj X BG)
      (nerveMap LabelledOperator.colours.{u + 1})) :=
    .of_isPullback (IsPullback.of_hasPullback _ _) hr
  have hn : IsCoCartesianFibration (pullback.snd (plainProj (spectralFamily.proj X BG))
      (nerveMap LabelledOperator.relabel.{u + 1})) :=
    .of_isPullback (IsPullback.of_hasPullback _ _) hq
  have := quasicategory_dgAlgebra k
  have hQ (Z : Prestack k) : Quasicategory (QCoh Z : SSet.{u + 1}) := Prestack.quasicategory_qcoh Z
  have := hm.1
  have := hl.1
  have := hn.1
  obtain ⟨j, -, hjΘ⟩ := exists_restrict_markedSections (n := n) Y
  have hΞ := markedColours_evaluation BG n x₀
  obtain ⟨e, he⟩ := SectionFamily.exists_edge_of_couniversal (π := LabelledOperator.proj) Y.isOver
    (pullback.lift_fst _ _ _) (relabelledEvaluation_snd x₀ BG) hm hn.1 hl.1 hY.symm
    (fun x =>
      ((isEquivalenceOver_coloursLast ht ht').isEquivalence_fibreMap x).isFullyFaithful_mapSpace)
    hν ((θ.map (markedSections X BG n)).ofEq (congrArg (fun f => f.app _ M) hΞ).symm rfl)
    fun x => by
      obtain ⟨m, l, rfl⟩ : ∃ (m : ℕ) (l : Fin n → Fin (m + 1)),
          SectionFamily.fiberVertex (aloneFiber.{u} l) = x := by
        obtain ⟨⟨⟨P, m, l⟩, hP⟩, rfl⟩ := SectionFamily.exists_fiberVertex_eq x
        obtain rfl : P = PlainOperator.moduleObject n := hP
        exact ⟨m, l, rfl⟩
      obtain ⟨E, hE, hE'⟩ := exists_isEquivalence_labelColours l X BG
      obtain ⟨F, hF, hF'⟩ := exists_isEquivalence_labelModules l X BG
      have hC := hE.2.1
      have hD := hF.2.1
      obtain ⟨f, hf, hf'⟩ := exists_couniversal_of_values hE hF.isFullyFaithful_mapSpace
        (comp_fibreMap_relabelledEvaluation x₀ hE' hF') (markedColours_value l hE')
        (markedSections_value l hF') ((underlyingPullback_comp _ _).symm.trans ((congrArg
          underlyingPullback (restrictToTuple_spreadMarked X BG (labelsUnder l))).symm.trans
            (underlyingPullback_comp _ _))) θ (hθ _ (labelsUnder l))
      exact ⟨f, hf, fun z => hf' _⟩
  exact Y.mem_fibrewiseImage_of_adjoint hjΘ d he

include ht' hY in
/-- **Sections of colours of a sheaf over the Ran space come from the spectral family** if the sheaf
is the pushforward along evaluation of one that comes from the local systems. -/
theorem mem_fibrewiseImage_of_evaluation [IsSmoothProjectiveCurve X.hom] {H : Type u}
    [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H] {η : classifyingPoints k H ⟶ BG.obj}
    (hη : IsClassifyingStack k H η) (hL : Prestack.IsPerfectArtinStack (localSystems X BG))
    {V : (colourSectionsOver (representationFamily.proj X BG) (PlainOperator.moduleObject 0) :
      SSet.{u + 1}) _⦋0⦌} {M : (QCoh (ranSpread X BG) : SSet.{u + 1}) _⦋0⦌}
    {ν : Edge ((fibreMap (SectionFamily.map (toLast ht) (pullback.lift_fst _ _ _))
      (SectionFamily.map_proj _ _) _).app _ V)
        ((markedColours X BG 0).app _
          ((underlyingPullback (markedSpread.toSpread X BG (ULift.{u} (Fin 0)))).app _ M))}
    (hν : IsInvertibleEdge ν) {d : (QCoh (localSystems X BG) : SSet.{u + 1}) _⦋0⦌}
    (θ : Edge ((underlyingPullback (ranEvaluation X BG)).app _ M)
      ((underlyingPullback (Prestack.prod.fst _ (Prestack.ranSpace X))).app _ d))
    (hθ : ∀ Z, Function.Bijective (pullbackThen (ranEvaluation X BG) (edgeHo θ) Z)) :
    V.1 ∈ fibrewiseImage (SectionFamily.proj _ _) Y.map := by
  have := quasicategory_dgAlgebra k
  have haff := fun (I : SurjectionIndex.{u}) (U : Prestack k)
      (u₀ : U ⟶ spreadPrestack X BG (ULift.down I).carrier)
      (_ : ∃ y : (Prestack.dgPoints U : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial y) =>
    isAffineMorphism_fibreToProd_classifyingStack X BG η hη (ULift.down I).carrier U u₀
  let ι := ULift.{u} (Fin 0)
  let t := Prestack.prod.map (𝟙 (localSystems X BG)) (markedRan.subset X ι)
  let y := (underlyingPullback (Prestack.prod.fst _ (Prestack.ranSpace X))).app (op ⦋0⦌) d
  have w₁ : markedEvaluation X BG ι ≫ markedSpread.toSpread X BG ι = t ≫ ranEvaluation X BG :=
    markedSpread.lift_toSpread _ _ _
  have w₂ : withMarks X BG ι ≫ forgetTuple X BG ι = t ≫ Prestack.prod.fst _ _ :=
    (Prestack.prod.map_fst _ _).trans (Prestack.prod.map_fst _ _).symm
  have h₁ : (underlyingPullback t).app _ ((underlyingPullback (ranEvaluation X BG)).app _ M) =
      (underlyingPullback (markedEvaluation X BG ι)).app _
        ((underlyingPullback (markedSpread.toSpread X BG ι)).app _ M) :=
    congrArg (fun f => f.app _ M) ((underlyingPullback_comp _ _).symm.trans
      ((congrArg underlyingPullback w₁.symm).trans (underlyingPullback_comp _ _)))
  have h₂ : (underlyingPullback t).app (op ⦋0⦌) y = (underlyingPullback (withMarks X BG ι)).app _
      ((underlyingPullback (forgetTuple X BG ι)).app _ d) :=
    congrArg (fun f => f.app _ d) ((underlyingPullback_comp _ _).symm.trans
      ((congrArg underlyingPullback w₂.symm).trans (underlyingPullback_comp _ _)))
  refine mem_fibrewiseImage_of_markedColours x₀ ht ht' Y hY hν
    ((θ.map (underlyingPullback t)).ofEq h₁ h₂) fun κ _ _ u => ?_
  have key := bijective_couniversal_of_isPullback (ranEvaluation X BG)
    (qcoh_perfect_fibres_of_affine (Prestack.prod.fst _ _) _ hL
      (isAffineMorphism_points_fibreToProd_ranEvaluation X BG haff))
    (markedSpread.toSpread X BG ι) (leftFibrations_markedSpread_toSpread X BG ι)
    (markedEvaluation X BG ι) t (isPullback_markedEvaluation X BG ι) w₁ θ hθ
    ((θ.map (underlyingPullback t)).ofEq h₁ rfl) rfl
  revert h₂
  generalize (underlyingPullback (withMarks X BG ι)).app (op ⦋0⦌) _ = z
  rintro rfl m hm
  exact bijective_couniversal_restrictToTuple X BG hL haff u _ key m hm

end SatakeTheory

end
