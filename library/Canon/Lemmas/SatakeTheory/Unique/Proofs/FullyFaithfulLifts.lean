import Canon.Bridge.Proofs.InfinityCat.Equivalence.FullyFaithful
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Proofs.LocallyTrivial
import Canon.Lemmas.InfinityCat.CoCartesianEndsEquivalent
import Canon.Lemmas.InfinityCat.CoCartesianSectionsTransport
import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.Proofs.FullyFaithfulBaseChange
import Canon.Lemmas.InfinityCat.SectionsRestrictionMaps
import Canon.Lemmas.InfinityCat.UniversalMapFactor

/-!
# Lifts along a fully faithful map of left fibrations

Let a fully faithful map of left fibrations lie over a fully faithful map of the bases.  Maps into
the target over the smaller base whose values are reached by values of the map lift along it, up to
natural equivalences over the bases, and such lifts are unique.

## Main results

* `SatakeTheory.exists_lift_of_isFullyFaithful`: lifts.
* `SatakeTheory.areNaturallyEquivalentOver_of_isFullyFaithful`: their uniqueness.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat MonoidalCategory
  CartesianMonoidalCategory

namespace SatakeTheory

variable {C A S B T : SSet.{u}} [Quasicategory A] [Quasicategory B] {p : C ⟶ A} {q : S ⟶ B}
  {G : A ⟶ B} {κ : C ⟶ S}

/-- The points of the base change reached by the map form a left fibration equivalent to its
source. -/
theorem exists_isEquivalenceOver_reachedPart (hp : leftFibrations p) (hq : leftFibrations q)
    (hG : InfinityCat.IsFullyFaithful G) (hκ : κ ≫ q = p ≫ G)
    (hf : InfinityCat.IsFullyFaithful κ) :
    let κ₀ : C ⟶ pullback q G := pullback.lift κ p hκ
    let P : Set ((pullback q G : SSet.{u}) _⦋0⦌) := {v | ∃ c, Nonempty (Edge (κ₀.app _ c) v)}
    leftFibrations ((InfinityCat.fullSubcomplex _ P).ι ≫ pullback.snd q G) ∧
      ∃ κ₁ : C ⟶ (InfinityCat.fullSubcomplex _ P : SSet.{u}),
        κ₁ ≫ (InfinityCat.fullSubcomplex _ P).ι = κ₀ ∧
          IsEquivalenceOver p ((InfinityCat.fullSubcomplex _ P).ι ≫ pullback.snd q G) κ₁ := by
  intro κ₀ P
  have h₀ : leftFibrations (pullback.snd q G) :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) _ _ hq
  have := hp.innerFibration
  have := hq.innerFibration
  have := h₀.innerFibration
  have : Quasicategory C := quasicategory_of_innerFibration p
  have : Quasicategory S := quasicategory_of_innerFibration q
  have : Quasicategory (pullback q G : SSet.{u}) :=
    quasicategory_of_innerFibration (pullback.snd q G)
  have hκ₁ : κ₀ ≫ pullback.fst q G = κ := pullback.lift_fst _ _ _
  have hκ₂ : κ₀ ≫ pullback.snd q G = p := pullback.lift_snd _ _ _
  have hκf : InfinityCat.IsFullyFaithful κ₀ :=
    isFullyFaithful_of_comp_right (isFullyFaithful_pullback_fst hq hG) (hκ₁.symm ▸ hf)
  have hP : leftFibrations ((InfinityCat.fullSubcomplex _ P).ι ≫ pullback.snd q G) :=
    MorphismProperty.comp_mem leftHornInclusions.rlp _ _
      (InfinityCat.leftFibrations_fullSubcomplex_ι P fun x y e ⟨c, ⟨a⟩⟩ =>
        ⟨c, ⟨(InfinityCat.exists_compStruct a e).choose⟩⟩) h₀
  let κ₁ : C ⟶ (InfinityCat.fullSubcomplex _ P : SSet.{u}) :=
    Subcomplex.lift κ₀ (InfinityCat.range_le_fullSubcomplex _ fun c => ⟨c, ⟨Edge.id _⟩⟩)
  have hι : κ₁ ≫ (InfinityCat.fullSubcomplex _ P).ι = κ₀ := Subcomplex.lift_ι _ _
  have := hP.innerFibration
  have : Quasicategory (InfinityCat.fullSubcomplex _ P : SSet.{u}) :=
    quasicategory_of_innerFibration ((InfinityCat.fullSubcomplex _ P).ι ≫ pullback.snd q G)
  have hw : κ₁ ≫ (InfinityCat.fullSubcomplex _ P).ι ≫ pullback.snd q G = p := by
    rw [reassoc_of% hι, hκ₂]
  refine ⟨hP, κ₁, hι, (isEquivalence_of_isFullyFaithful_of_essSurj
    (isFullyFaithful_of_comp_right (isFullyFaithful_fullSubcomplex_ι P) (hι.symm ▸ hκf))
      fun v => ?_).isEquivalenceOver hp.isCoCartesianFibration hP.isCoCartesianFibration hw⟩
  obtain ⟨c, ⟨a⟩⟩ := (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 v.2
  have hend : p.app _ c = (pullback.snd q G).app _ (κ₀.app _ c) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hκ₂ (op ⦋0⦌)) c).symm
  let b := (a.map (pullback.snd q G)).ofEq hend.symm rfl
  obtain ⟨c', g, hc', hg⟩ := hp.exists_edge_lift c b
  obtain ⟨d, hd⟩ := h₀.exists_edge_over_compStruct (g.map κ₀) a (Edge.CompStruct.compId b)
    ((ConcreteCategory.congr_hom (NatTrans.congr_app hκ₂ (op ⦋1⦌)) g.edge).trans hg) rfl
  have hc : κ₀.app _ c' ∈ P := ⟨c', ⟨Edge.id _⟩⟩
  let e : Edge (X := (InfinityCat.fullSubcomplex _ P : SSet.{u})) (κ₁.app _ c') v :=
    Edge.mk ⟨d.edge, mem_fullSubcomplex_of_edge d hc ((vertex_mem_fullSubcomplex_iff _).1 v.2)⟩
      (Subtype.ext d.src_eq) (Subtype.ext d.tgt_eq)
  refine ⟨c', e, (isInvertibleEdge_iff_edge _).2 (hP.isInvertibleEdge_of_map ?_)⟩
  exact (congrArg (SSet.IsInvertibleEdge (X := A)) hd).mpr
    ((isInvertibleEdge_iff_edge _).1 (isInvertibleEdge_id _))

/-- **Maps over the smaller base with reached values lift.** -/
theorem exists_lift_of_isFullyFaithful (hp : leftFibrations p) (hq : leftFibrations q)
    (hG : InfinityCat.IsFullyFaithful G) (hκ : κ ≫ q = p ≫ G)
    (hf : InfinityCat.IsFullyFaithful κ) {f : T ⟶ S} {g : T ⟶ A} (hfg : f ≫ q = g ≫ G)
    (hT : ∀ x : T _⦋0⦌, ∃ (c : C _⦋0⦌) (a : Edge (p.app _ c) (g.app _ x))
      (e : Edge (κ.app _ c) (f.app _ x)), q.app _ e.edge = G.app _ a.edge) :
    ∃ c : T ⟶ C, c ≫ p = g ∧ AreNaturallyEquivalentOver q (c ≫ κ) f := by
  have := hq.innerFibration
  obtain ⟨-, κ₁, hι, -, r, hr, -, hr₂⟩ := exists_isEquivalenceOver_reachedPart hp hq hG hκ hf
  let κ₀ : C ⟶ pullback q G := pullback.lift κ p hκ
  let P : Set ((pullback q G : SSet.{u}) _⦋0⦌) := {v | ∃ c, Nonempty (Edge (κ₀.app _ c) v)}
  have hκ₁ : κ₀ ≫ pullback.fst q G = κ := pullback.lift_fst _ _ _
  have hκ₂ : κ₀ ≫ pullback.snd q G = p := pullback.lift_snd _ _ _
  let f₀ : T ⟶ pullback q G := pullback.lift f g hfg
  have hf₀ : f₀ ≫ pullback.fst q G = f := pullback.lift_fst _ _ _
  have hg₀ : f₀ ≫ pullback.snd q G = g := pullback.lift_snd _ _ _
  have hP : ∀ x : T _⦋0⦌, f₀.app _ x ∈ P := fun x => by
    obtain ⟨c, a, e, he⟩ := hT x
    have sq := IsPullback.of_hasPullback q G
    obtain ⟨z, hz₁, hz₂⟩ := exists_app_of_isPullback sq e.edge a.edge he
    have hy₁ : ∀ y, (pullback.fst q G).app (op ⦋0⦌) (κ₀.app _ y) = κ.app _ y := fun y =>
      ConcreteCategory.congr_hom (NatTrans.congr_app hκ₁ (op ⦋0⦌)) y
    have hy₂ : ∀ y, (pullback.snd q G).app (op ⦋0⦌) (κ₀.app _ y) = p.app _ y := fun y =>
      ConcreteCategory.congr_hom (NatTrans.congr_app hκ₂ (op ⦋0⦌)) y
    have hx₁ : (pullback.fst q G).app (op ⦋0⦌) (f₀.app _ x) = f.app _ x :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hf₀ (op ⦋0⦌)) x
    have hx₂ : (pullback.snd q G).app (op ⦋0⦌) (f₀.app _ x) = g.app _ x :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hg₀ (op ⦋0⦌)) x
    exact ⟨c, ⟨Edge.mk z
      (app_ext_of_isPullback sq
        ((δ_naturality_apply _ 1 z).trans ((congrArg (S.δ 1) hz₁).trans
          (e.src_eq.trans (hy₁ c).symm)))
        ((δ_naturality_apply _ 1 z).trans ((congrArg (A.δ 1) hz₂).trans
          (a.src_eq.trans (hy₂ c).symm))))
      (app_ext_of_isPullback sq
        ((δ_naturality_apply _ 0 z).trans ((congrArg (S.δ 0) hz₁).trans (e.tgt_eq.trans hx₁.symm)))
        ((δ_naturality_apply _ 0 z).trans ((congrArg (A.δ 0) hz₂).trans
          (a.tgt_eq.trans hx₂.symm))))⟩⟩
  let f₁ : T ⟶ (InfinityCat.fullSubcomplex _ P : SSet.{u}) :=
    Subcomplex.lift f₀ (InfinityCat.range_le_fullSubcomplex _ hP)
  have hf₁ : f₁ ≫ (InfinityCat.fullSubcomplex _ P).ι = f₀ := Subcomplex.lift_ι _ _
  refine ⟨f₁ ≫ r, ?_, ?_⟩
  · rw [Category.assoc, hr, reassoc_of% hf₁, hg₀]
  · have h := (CatTransfer.areNaturallyEquivalentOver_comp_left f₁ hr₂).comp_of_comm (q := q)
      ((InfinityCat.fullSubcomplex _ P).ι ≫ pullback.fst q G) G (by
        rw [Category.assoc, Category.assoc, pullback.condition])
    have e₁ : κ₁ ≫ (InfinityCat.fullSubcomplex _ P).ι ≫ pullback.fst q G = κ :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst q G) hι).trans hκ₁)
    have e₂ : f₁ ≫ (InfinityCat.fullSubcomplex _ P).ι ≫ pullback.fst q G = f :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst q G) hf₁).trans hf₀)
    rw [Category.comp_id, e₂] at h
    simp only [Category.assoc] at h ⊢
    rwa [e₁] at h

/-- **Lifts are unique.** -/
theorem areNaturallyEquivalentOver_of_isFullyFaithful (hp : leftFibrations p)
    (hq : leftFibrations q) (hG : InfinityCat.IsFullyFaithful G) (hκ : κ ≫ q = p ≫ G)
    (hf : InfinityCat.IsFullyFaithful κ) {c c' : T ⟶ C} (hc : c ≫ p = c' ≫ p)
    (h : AreNaturallyEquivalentOver q (c ≫ κ) (c' ≫ κ)) : AreNaturallyEquivalentOver p c c' := by
  obtain ⟨hP, κ₁, hι, -, r, hr, hr₁, -⟩ := exists_isEquivalenceOver_reachedPart hp hq hG hκ hf
  let κ₀ : C ⟶ pullback q G := pullback.lift κ p hκ
  let P : Set ((pullback q G : SSet.{u}) _⦋0⦌) := {v | ∃ c, Nonempty (Edge (κ₀.app _ c) v)}
  have hκ₁ : κ₀ ≫ pullback.fst q G = κ := pullback.lift_fst _ _ _
  have hκ₂ : κ₀ ≫ pullback.snd q G = p := pullback.lift_snd _ _ _
  have hp' := hp.isCoCartesianFibration
  have hu : leftFibrations (pullback.snd q G) :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) q G hq
  have := hu.innerFibration
  have h₀ : AreNaturallyEquivalentOver (pullback.snd q G) (c ≫ κ₀) (c' ≫ κ₀) :=
    areNaturallyEquivalentOver_of_isPullback (IsPullback.of_hasPullback q G)
      hq.isCoCartesianFibration (by rw [Category.assoc, Category.assoc, hκ₂, hc])
      (by rwa [Category.assoc, Category.assoc, hκ₁])
  have h₁ : AreNaturallyEquivalentOver ((InfinityCat.fullSubcomplex _ P).ι ≫ pullback.snd q G)
      (c ≫ κ₁) (c' ≫ κ₁) := by
    obtain ⟨H, H₀, H₁, hH, -⟩ := h₀.exists_invertibleTransformation
    have hr : ∀ x, H.app (op ⦋0⦌) x ∈ P := by
      rintro ⟨t, i⟩
      obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
      fin_cases j
      · exact ⟨c.app _ t, ⟨(Edge.id _).ofEq rfl
          (ConcreteCategory.congr_hom (NatTrans.congr_app H₀ (op ⦋0⦌)) t).symm⟩⟩
      · exact ⟨c'.app _ t, ⟨(Edge.id _).ofEq rfl
          (ConcreteCategory.congr_hom (NatTrans.congr_app H₁ (op ⦋0⦌)) t).symm⟩⟩
    let H' : T ⊗ Δ[1] ⟶ (InfinityCat.fullSubcomplex _ P : SSet.{u}) :=
      Subcomplex.lift H (InfinityCat.range_le_fullSubcomplex _ hr)
    have hH' : H' ≫ (InfinityCat.fullSubcomplex _ P).ι = H := Subcomplex.lift_ι _ _
    refine areNaturallyEquivalentOver_of_overHomotopy (T := Over.mk (c ≫ p))
      (Q := Over.mk ((InfinityCat.fullSubcomplex _ P).ι ≫ pullback.snd q G)) hP H'
      ((cancel_mono (InfinityCat.fullSubcomplex _ P).ι).1 ?_)
      ((cancel_mono (InfinityCat.fullSubcomplex _ P).ι).1 ?_) ?_
    · rw [Category.assoc, hH', H₀, Category.assoc, hι]
    · rw [Category.assoc, hH', H₁, Category.assoc, hι]
    · change H' ≫ (InfinityCat.fullSubcomplex _ P).ι ≫ pullback.snd q G = fst _ _ ≫ c ≫ p
      rw [reassoc_of% hH', hH, Category.assoc, hκ₂]
  have := hp.innerFibration
  have h₂ := CatTransfer.areNaturallyEquivalentOver_comp_right (r := p) r hr h₁
  have h₃ := CatTransfer.areNaturallyEquivalentOver_comp_left c hr₁
  have h₄ := CatTransfer.areNaturallyEquivalentOver_comp_left c' hr₁
  rw [Category.comp_id] at h₃ h₄
  rw [Category.assoc, Category.assoc] at h₂
  exact CatTransfer.areNaturallyEquivalentOver_trans hp' h₃
    (CatTransfer.areNaturallyEquivalentOver_trans hp' h₂
      (CatTransfer.areNaturallyEquivalentOver_symm hp' h₄))

end SatakeTheory

end
