import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.EvaluationAdjoint
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.MarkedCounits
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.MarkedSectionsFullyFaithful
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.MarkedValues
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.OfMarks
import Canon.Lemmas.SatakeTheory.Tori.Localisation.RestrictMarked
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.TupleFibres
import Canon.Lemmas.SatakeTheory.Tori.Orbit.RepresentationPairs
import Canon.Lemmas.SatakeTheory.Tori.Proofs.PlainInstances

/-!
# Local systems embed fully faithfully in the sections of colours

If the local systems of a smooth group form a perfect Artin stack, the embedding of the spectral
family in the sections of colours by the right adjoint of evaluation, after an equivalence of the
colours, is fully faithful over every operator.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main results

* `SatakeTheory.isFullyFaithful_evaluationEmbedding`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
open DerivedGeometry.Prestack (QCoh underlyingPullback)
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory

open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

/-- **Couniversal arrows go along a square** of functors with an equivalence on one side and a fully
faithful functor on the other. -/
theorem bijective_couniversal_of_square {A B C D : SSet.{u}} [Quasicategory A] [Quasicategory B]
    [Quasicategory C] [Quasicategory D] {r : A ⟶ B} {E : A ⟶ C} (hE : IsEquivalence E) {F : B ⟶ D}
    (hF : InfinityCat.IsFullyFaithful F) {G : C ⟶ D} (h : E ≫ G = r ≫ F) {v : A _⦋0⦌} {w : B _⦋0⦌}
    {m : Edge (r.app _ v) w} (hm : ∀ z : HomotopyCategory ((truncation 2).obj A),
      Function.Bijective fun k : z ⟶ HomotopyCategory.mk v =>
        (mapHomotopyCategory ((truncation 2).map r)).map k ≫ HomotopyCategory.homMk m.toTruncated)
    {c : C _⦋0⦌} {d : D _⦋0⦌} (hc : c = E.app _ v) (hd : d = F.app _ w) {f : Edge (G.app _ c) d}
    (hf : f.edge = F.app _ m.edge) (z : HomotopyCategory ((truncation 2).obj C)) :
    Function.Bijective fun k : z ⟶ HomotopyCategory.mk c =>
      (mapHomotopyCategory ((truncation 2).map G)).map k ≫
        HomotopyCategory.homMk f.toTruncated := by
  subst hc hd
  exact bijective_map_of_isEquivalence_comp hE
    (fun z => bijective_map_comp_of_isFullyFaithful hF h (hm z) hf) z

/-- **Couniversal arrows between values**: `s` and `w` are the values of the sections `c` and `d`,
up to an equivalence and a fully faithful functor. -/
theorem exists_couniversal_of_values {N Q N' Q' A B C D : SSet.{u}} [Quasicategory A]
    [Quasicategory B] [Quasicategory C] [Quasicategory D] {r : A ⟶ B} {E : A ⟶ C} {F : B ⟶ D}
    {G : C ⟶ D} (hE : IsEquivalence E) (hF : InfinityCat.IsFullyFaithful F) (h : E ≫ G = r ≫ F)
    {c : N ⟶ N'} {v : N' ⟶ C} {s : N ⟶ A} (hc : c ≫ v = s ≫ E) {d : Q ⟶ Q'} {v' : Q' ⟶ D}
    {w : Q ⟶ B} (hd : d ≫ v' = w ≫ F) {e : N ⟶ Q} (he : e ≫ w = s ≫ r) {g : N _⦋0⦌} {a : Q _⦋0⦌}
    (θ : Edge (e.app _ g) a) (hθ : ∀ m : Edge (r.app _ (s.app _ g)) (w.app _ a),
      m.edge = w.app _ θ.edge → ∀ z : HomotopyCategory ((truncation 2).obj A),
        Function.Bijective fun k : z ⟶ HomotopyCategory.mk (s.app _ g) =>
          (mapHomotopyCategory ((truncation 2).map r)).map k ≫
            HomotopyCategory.homMk m.toTruncated) :
    ∃ f : Edge (G.app _ (v.app _ (c.app _ g))) (v'.app _ (d.app _ a)),
      f.edge = ((θ.map d).map v').edge ∧ ∀ z : HomotopyCategory ((truncation 2).obj C),
        Function.Bijective fun k : z ⟶ HomotopyCategory.mk (v.app _ (c.app _ g)) =>
          (mapHomotopyCategory ((truncation 2).map G)).map k ≫
            HomotopyCategory.homMk f.toTruncated := by
  have hc' : v.app _ (c.app _ g) = E.app _ (s.app _ g) := congrArg (fun f => f.app _ g) hc
  have hd' {n} (x : Q _⦋n⦌) : v'.app _ (d.app _ x) = F.app _ (w.app _ x) :=
    congrArg (fun f => f.app _ x) hd
  have he' : w.app _ (e.app _ g) = r.app _ (s.app _ g) := congrArg (fun f => f.app _ g) he
  have hs : v'.app _ (d.app _ (e.app _ g)) = G.app _ (v.app _ (c.app _ g)) := by
    rw [hc', hd', he']
    exact (congrArg (fun f => f.app _ (s.app _ g)) h).symm
  exact ⟨((θ.map d).map v').ofEq hs rfl, rfl, bijective_couniversal_of_square hE hF h
    (hθ ((θ.map w).ofEq he' rfl) rfl) hc' (hd' a) (hd' θ.edge)⟩

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) {BG : Prestack k}
  {L : newColours (representationFamily.proj X BG) ⟶
    pullback (nerveMap LabelledOperator.coloursLast) (representationFamily.proj X BG)}
  (hL : IsEquivalenceOver (pullback.snd _ _) (pullback.fst _ _) L)
  (Y : ColourEmbedding (plainProj (spectralFamily.proj X BG)) (representationFamily.proj X BG)
    (pullback.fst _ _ ≫ spectralFamily.keepColours X BG))
  (hY : L ≫ relabelledEvaluation x₀ BG = Y.orbit)

include hL hY in
/-- The embedding is fully faithful over a module alone with labels, if every sheaf on the local
systems with tuples has universal counits on those with marked points. -/
theorem isFullyFaithful_map_of_marks (n : ℕ)
    (hu : ∀ M : (QCoh (localSystemsWithTuples X BG (ULift.{u} (Fin n))) : SSet.{u + 1}) _⦋0⦌,
    ∃ (g : (QCoh (markedSpread X BG (ULift.{u} (Fin n))) : SSet.{u + 1}) _⦋0⦌)
      (θ : Edge ((underlyingPullback (markedEvaluation X BG (ULift.{u} (Fin n)))).app _ g)
        ((underlyingPullback (withMarks X BG (ULift.{u} (Fin n)))).app _ M)),
      IsUniversalArrow (underlyingPullback (withMarks X BG (ULift.{u} (Fin n)))) θ ∧
        ∀ (κ : Type u) [Finite κ] [Nonempty κ] (u : ULift.{u} (Fin n) → κ)
          (m : Edge ((underlyingPullback (restrictToTuple X BG κ)).app _
              ((underlyingPullback (spreadMarked X BG u)).app _ g))
            ((underlyingPullback (withTuplesMarked X BG u)).app _
              ((underlyingPullback (withMarks X BG (ULift.{u} (Fin n)))).app _ M))),
          m.edge = (underlyingPullback (withTuplesMarked X BG u)).app _ θ.edge →
            ∀ Z, Function.Bijective (pullbackThen (restrictToTuple X BG κ) (edgeHo m) Z)) :
    InfinityCat.IsFullyFaithful (fibreMap Y.map Y.map_proj
      (nerveEquiv.symm (PlainOperator.moduleObject.{u + 1} n))) := by
  have hr := LanglandsSpectral.isCoCartesianFibration_representationFamily X BG
  have hq : IsCoCartesianFibration (plainProj (spectralFamily.proj X BG)) :=
    .of_isPullback (IsPullback.of_hasPullback _ _)
      (LanglandsTheory.SpectralFibration.isCoCartesianFibration_spectralFamily X BG)
  have hl := hr.of_isPullback (IsPullback.of_hasPullback
    (nerveMap LabelledOperator.coloursLast.{u + 1}) (representationFamily.proj X BG)).flip
  have := quasicategory_dgAlgebra k
  have hQ (Z : Prestack k) : Quasicategory (QCoh Z : SSet.{u + 1}) := Prestack.quasicategory_qcoh Z
  obtain ⟨j, hj, hjΘ⟩ := exists_restrict_markedSections (n := n) Y
  refine Y.isFullyFaithful_fibreMap_map_of_universal (relabelledEvaluation_snd x₀ BG) hq hr hl hL hY
    hj (isFullyFaithful_markedSections X BG n) hjΘ (markedColours_evaluation BG n x₀) fun M => ?_
  obtain ⟨g, θ, hθ, hm⟩ := hu M
  refine ⟨g, θ, hθ, fun x => ?_⟩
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
    (markedSections_value l hF') ((underlyingPullback_comp _ _).symm.trans
      ((congrArg underlyingPullback (restrictToTuple_spreadMarked X BG (labelsUnder l))).symm.trans
        (underlyingPullback_comp _ _))) θ (hm _ (labelsUnder l))
  exact ⟨f, hf, fun z => hf' _⟩

include hL hY in
/-- **Local systems embed fully faithfully in the sections of colours** over every operator, if they
form a perfect Artin stack. -/
theorem isFullyFaithful_evaluationEmbedding [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
    {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
    {η : classifyingPoints k H ⟶ BG.obj} (hη : IsClassifyingStack k H η)
    (hX : Prestack.IsPerfectArtinStack (localSystems X BG))
    (s : (nerve PlainOperator.{u + 1}) _⦋0⦌) :
    InfinityCat.IsFullyFaithful (fibreMap Y.map Y.map_proj s) := by
  have hB := LanglandsTheory.SpectralFibration.isCoCartesianFibration_spectralFamily X BG
  have hcol := plainPart_colours (spectralFamily.keepColours_proj X BG)
  exact Y.isFullyFaithful_fibreMap_map (.of_isPullback (IsPullback.of_hasPullback _ _) hB)
    (LanglandsSpectral.isCoCartesianFibration_representationFamily X BG) hcol
    (isCoCartesianEdge_plainPart_colours hB (isCoCartesianEdge_spectralFamily_keepColours X BG))
    (fun f hact hl => exists_value_spectralFamily X BG f hact hl hcol)
    (exists_isEquivalence_lift_representations X BG)
    (fun n => isFullyFaithful_map_of_marks x₀ hL Y hY n
      (exists_universal_counit_withMarks X hη hX (ULift.{u} (Fin n)))) s

end SatakeTheory

end
