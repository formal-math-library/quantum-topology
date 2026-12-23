import Canon.Lemmas.InfinityCat.InnerFactorisation
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.InfinityCat.ModuleCategory.SectionEquivalence
import Canon.Lemmas.InfinityTwo.CoreFibration
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.LastDirection

/-!
# Points of algebras form a fibration

The space of the points of an algebra depends on the algebra in a homotopy invariant way: before
completion, the functor from the Morita category of algebras with points to that of algebras is a
Kan fibration of Kan complexes at each level.

## Main results

* `Supplements.isIsofibration_liftedPart`
* `Supplements.PointedMorita.fibration_forget`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat InfinityCat HomotopicalAlgebra
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open SSet.modelCategoryQuillen hiding fibration_iff

noncomputable section

namespace Supplements

variable {X Y : SSet.{u}} {γ : X ⟶ Y} {A : Y.Subcomplex} {B : X.Subcomplex}

/-- The map from the part of `X` over `A` with its vertices in `B` to `A`. -/
abbrev liftedPartProj (γ : X ⟶ Y) (A : Y.Subcomplex) (B : X.Subcomplex) :
    (liftedPart γ A B : SSet.{u}) ⟶ (A : SSet.{u}) :=
  Subcomplex.homOfLE inf_le_left ≫ A.fromPreimage γ

/-- If `B` is a left fibration over `Y`, the part of `X` over `A` with its vertices in `B` is an
isofibration over `A`. -/
theorem isIsofibration_liftedPart [Quasicategory (A : SSet.{u})] [InnerFibration γ]
    (hB : leftFibrations (B.ι ≫ γ)) : InfinityCat.IsIsofibration (liftedPartProj γ A B) := by
  refine ⟨quasicategory_liftedPart, inferInstance, ?_, fun x y f hf => ?_⟩
  · let R := InfinityCat.fullSubcomplex X (B.obj (op ⦋0⦌))
    have h : IsPullback (Subcomplex.homOfLE inf_le_right : (liftedPart γ A B : SSet.{u}) ⟶ R)
        (liftedPartProj γ A B) (R.ι ≫ γ) A.ι := ⟨⟨rfl⟩, ⟨Limits.PullbackCone.IsLimit.mk _
      (fun s => Subcomplex.lift (s.fst ≫ R.ι) (by
        rintro k _ ⟨a, rfl⟩
        have e := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition k) a
        exact ⟨(Set.mem_preimage.2 (e ▸ (s.snd.app k a).2 : _ ∈ A.obj k)), (s.fst.app k a).2⟩))
      (fun s => rfl) (fun s => by
        rw [← cancel_mono A.ι]
        exact s.condition) fun s m h₁ _ => by
        rw [← cancel_mono (Subcomplex.ι _)]
        exact congrArg (· ≫ R.ι) h₁⟩⟩
    have := innerFibration_fullSubcomplex_ι (Z := X) (B.obj (op ⦋0⦌))
    exact Straightening.innerFibration_of_isPullback h
      ⟨MorphismProperty.comp_mem _ _ _ this.mem (mem_innerFibrations γ)⟩
  · have hg : leftFibrations (A.fromPreimage (B.ι ≫ γ)) :=
      MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
        (isPullback_fromPreimage (B.ι ≫ γ) A) hB
    let C := A.preimage (B.ι ≫ γ)
    let j : (C : SSet.{u}) ⟶ (liftedPart γ A B : SSet.{u}) := Subcomplex.lift (C.ι ≫ B.ι) (by
      rintro k _ ⟨b, rfl⟩
      exact ⟨b.2, fun v => B.map v.op b.1.2⟩)
    let c : (C : SSet.{u}) _⦋0⦌ := ⟨⟨x.1, by simpa using x.2.2 (𝟙 _)⟩, x.2.1⟩
    obtain ⟨e, he, hef, -⟩ := hg.isCoCartesianFibration.2 c f.edge f.src_eq
    have hinv : SSet.IsInvertibleEdge _ (j.app _ e) := LocalizationExistence.isInvertibleEdge_app j
      (hg.isInvertibleEdge_of_map (hef ▸ (⟨hf.some.ofEq rfl⟩ : SSet.IsInvertibleEdge _ f.edge)))
    have := quasicategory_liftedPart (γ := γ) (A := A) (B := B)
    let e' : Edge x _ := Edge.mk (j.app _ e) ((δ_naturality_apply j 1 e).symm.trans
      (congrArg (j.app _) he)) rfl
    exact ⟨_, e', ((isInvertibleEdge_iff_edge e').2 hinv).nonempty_invStruct, hef⟩

/-- A map with the same image in `X ⟶ Y` as a Kan fibration is one. -/
theorem fibration_of_range_eq {P P' Q Q' : SSet.{u}} {i : P ⟶ X} {j : Q ⟶ Y} {g : P ⟶ Q}
    (w : g ≫ j = i ≫ γ) {i' : P' ⟶ X} {j' : Q' ⟶ Y} {g' : P' ⟶ Q'} (w' : g' ≫ j' = i' ≫ γ)
    (hi : Mono i ∧ Subcomplex.range i = Subcomplex.range i')
    (hj : Mono j ∧ Subcomplex.range j = Subcomplex.range j') [Mono i'] [Mono j'] [KanComplex Q']
    [Fibration g'] : KanComplex Q ∧ Fibration g := by
  have := hi.1
  have := hj.1
  obtain ⟨a, ha⟩ := exists_iso_comp_eq_of_range_eq i i' hi.2
  obtain ⟨b, hb⟩ := exists_iso_comp_eq_of_range_eq j j' hj.2
  refine ⟨isFibrant_of_fibration b.hom, ?_⟩
  have e : g = a.hom ≫ g' ≫ b.inv := by
    rw [← cancel_mono j, w, Category.assoc, Category.assoc, (Iso.inv_comp_eq b).2 hb.symm, w',
      reassoc_of% ha]
  rw [e]
  infer_instance

/-! ## Forgetting points -/

variable {V W : SSet.{u}} {q : V ⟶ NFin.{u}} {w : W ⟶ V} {n : ℕ}

/-- **Points of algebras form a fibration** of spaces at each level, before completion. -/
theorem PointedMorita.fibration_forget (h : IsPointing q w) (P : PointedMorita q w n)
    (k : SegalGamma) (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    KanComplex ((P.plain.obj k).obj K) ∧ Fibration ((P.forget.app k).app K) := by
  obtain ⟨K⟩ := K
  have := h.isCoCartesianFibration.1
  have := innerFibration_whiskerRight ((ihom (gammaUnder.{u}.obj (op k))).map w) (NDelta.{u} n)
  have := quasicategory_image_compositeAlg h k ((initFunctor n).obj K)
  let D : SSet.{u} := SSet.stdSimplex.obj (K (Fin.last n))
  let γ := (ihom (NDelta.over.{u} ((initFunctor n).obj K))).map
    ((ihom (gammaUnder.{u}.obj (op k))).map w ▷ NDelta.{u} n)
  let A := (compositeAlg (deltaPower.proj q n k) ((initFunctor n).obj K)).image
    ((ihom _).map (deltaPower q n k).ι)
  have := AdditionalLemmas.InfinityTwo.fibration_coreMap ((isIsofibration_liftedPart (γ := γ) (A := A)
    (leftFibrations_coCartesianDiagrams h.isCoCartesianFibration)).ihom_map D)
  have := mono_chainsIn D (pointedAlgebras q w k ((initFunctor n).obj K))
  have := mono_chainsIn D A
  have := InfinityCat.kanComplex_core ((ihom D).obj (A : SSet.{u}))
  refine fibration_of_range_eq (γ := (ihom D).map γ) (i := (P.pointedι.app k).app (op K))
    (j := (P.plainι.app k).app (op K)) (congrArg (fun t => (t.app k).app (op K)) P.forget_ι)
    (g' := coreMap ((ihom D).map (liftedPartProj γ _ _))) rfl
    ⟨(P.isEmbedding_pointedι k K).1, P.range_pointedι h k K⟩
    ⟨(P.isEmbedding_plainι k K).1, (P.isEmbedding_plainι k K).2.trans (Bridge.range_core_image _ _)⟩

end Supplements

end
