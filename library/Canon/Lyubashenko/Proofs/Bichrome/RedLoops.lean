import Canon.Bridge.Proofs.SpinModular.Pair.Cylinder
import Canon.Lyubashenko.Proofs.Bichrome.GraphValue
import Canon.Lyubashenko.Proofs.Bichrome.Reversal
import Canon.Other.Proofs.Lemmas.Knot.Framing.Negation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Recolour
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Reversal

/-!
# Recoloured and reversed red loops

Loops of placeholder colours added to a graph are recoloured by a map of colours that fixes the
colours of the graph and the blue ones, and the value is that for the red colours pulled back.
With an element fixed by the reversals of the legs, loops of chosen red colours, absent from the
graph, may be run backwards.  So any red loops may be, given one further colour.

## Main results

* `Lyubashenko.Bichrome.graphValue_withLoops_recolour`
* `Lyubashenko.Bichrome.graphValue_withLoops_reverse`
* `Lyubashenko.Bichrome.graphValue_redLoops_reverse`: any red loops of one colour may be reversed.
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat Lyubashenko.Contraction
open Canon.Skein Canon.Skein.RibbonLevel
open scoped Manifold ContDiff

noncomputable section

namespace Lyubashenko.Bichrome

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Loops run backwards with negated framing are, up to isotopy, the reversed components. -/
theorem withLoops_reverseComponents_isIsotopic (G : ClosedGraph C) (L : SpatialFramedLink)
    (σ : C → Bool) (c : Fin L.numComponents → C) (hG : ∀ e, σ (G.1.strandColour e) = false)
    (hd : Disjoint L.toFramedLink.image G.1.image)
    (hd' : Disjoint (L.reverseComponents fun i => σ (c i)).toFramedLink.image G.1.image) :
    ((RibbonValue.withLoops G L.toFramedLink c hd).reverseLoops σ).IsIsotopic
      (RibbonValue.withLoops G (L.reverseComponents fun i => σ (c i)).toFramedLink c hd') := by
  set K := L.reverseComponents fun i => σ (c i)
  have hom : ∀ i, AreFramingsHomotopic (K.curve i) (K.framing i)
      (fun t => bif σ (c i) then -K.framing i t else K.framing i t) := fun i => by
    cases σ (c i)
    · exact (K.isFraming i).homotopic_refl
    · exact (K.isFraming i).homotopic_neg (K.smooth i) (K.periodic i) (K.deriv_ne_zero i)
  have hw : ∀ i, IsFraming (K.curve i)
      (fun t => bif σ (c i) then -K.framing i t else K.framing i t) := fun i => by
    obtain ⟨F, -, hF, -, h1⟩ := hom i
    exact h1 ▸ hF 1
  have hd'' : Disjoint (⟨K.toLink, _, hw⟩ : SpatialFramedLink).toFramedLink.image G.1.image := by
    refine Eq.subst (motive := fun A => Disjoint A G.1.image) ?_ hd'
    simp only [FramedLink.image, FramedLink.support, Set.image_iUnion, ← Set.range_comp]
    rfl
  refine Relation.EqvGen.trans _ _ _
    (.rel _ _ (ClosedEmbeddedRibbonGraph.IsotopyStep.of_hasPieces ?_))
    (Relation.EqvGen.symm _ _
      (RibbonValue.withLoops_isIsotopic_of_framings G K _ hw hom c hd' hd''))
  refine ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun i t => ?_, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  show Fin.append _ G.1.loop i t =
    reversedBand (σ (Fin.append c G.1.loopColour i)) (Fin.append L.toFramedLink.band G.1.loop i) t
  induction i using Fin.addCases with
  | left i =>
    erw [Fin.append_left, Fin.append_left, Fin.append_left]
    show Skein.RibbonExamples.framedPoint (if σ (c i) then L.curve i (-t) else L.curve i t)
        (bif σ (c i) then -(if σ (c i) then L.framing i (-t) else L.framing i t) else
          if σ (c i) then L.framing i (-t) else L.framing i t) = _
    cases σ (c i) <;> rfl
  | right i =>
    erw [Fin.append_right, Fin.append_right, Fin.append_right]
    rw [show σ (G.1.loopColour i) = false from hG (.inl i)]
    rfl

variable [HasZeroMorphisms C]

/-- A map of colours that fixes those of the graph recolours the added loops. -/
theorem substitute_withLoops_isIsotopic (G : ClosedGraph C)
    (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (c : Fin L.numComponents → C) (g : C → C)
    (hg : ∀ e, g (G.1.strandColour e) = G.1.strandColour e) (hd : Disjoint L.image G.1.image) :
    ((RibbonValue.withLoops G L c hd).substitute g (substituteBox g)).IsIsotopic
      (RibbonValue.withLoops G L (fun i => g (c i)) hd) := by
  refine Relation.EqvGen.symm _ _ (.rel _ _ (ClosedEmbeddedRibbonGraph.IsotopyStep.of_hasPieces
    ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun i => ?_, fun i => ?_, fun j => ?_,
      fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩))
  · refine Fin.addCases (m := L.numComponents) (n := G.1.numLoops) (fun i => ?_) (fun i => ?_) i
    · show g (Fin.append c G.1.loopColour (Fin.castAdd _ i)) =
        Fin.append (fun i => g (c i)) G.1.loopColour (Fin.castAdd _ i)
      rw [Fin.append_left, Fin.append_left]
    · show g (Fin.append c G.1.loopColour (Fin.natAdd _ i)) =
        Fin.append (fun i => g (c i)) G.1.loopColour (Fin.natAdd _ i)
      rw [Fin.append_right, Fin.append_right]
      exact hg (.inl i)
  · show g (Sum.elim (fun i => i.elim0) G.1.edgeColour (finSumFinEquiv.symm i)) =
      Sum.elim (fun i => i.elim0) G.1.edgeColour (finSumFinEquiv.symm i)
    rcases finSumFinEquiv.symm i with i | i
    · exact i.elim0
    · exact hg (.inr i)
  · show CouponLabel.mapColours g (substituteBox g)
        (Sum.elim (fun j => j.elim0) G.1.label (finSumFinEquiv.symm j)) =
      Sum.elim (fun j => j.elim0) G.1.label (finSumFinEquiv.symm j)
    rcases finSumFinEquiv.symm j with j | j
    · exact j.elim0
    · refine CouponLabel.mapColours_substituteBox _ fun a ha => ?_
      obtain ⟨e, he⟩ := G.1.exists_edgeColour_eq j ha
      rw [← he]
      exact hg (.inr e)

variable [BraidedCategory C] [Canon.RibbonCategory C] {red : C → Prop} {I : ObjectProperty C}
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F}
  {k : Type w} [Zero k] {t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) → k}

omit [HasZeroMorphisms C] [BraidedCategory C] [Canon.RibbonCategory C] in
/-- A map of colours that fixes those of the graph keeps admissibility. -/
theorem IsAdmissibleGraph.comap {G : ClosedGraph C} (hG : IsAdmissibleGraph red I G) {g : C → C}
    (hg : ∀ e, g (G.1.strandColour e) = G.1.strandColour e) :
    IsAdmissibleGraph (fun X => red (g X)) I G := by
  obtain ⟨hc, e, he, heI⟩ := hG
  refine ⟨fun i a ha => ?_, e, by simpa only [hg e] using he, heI⟩
  obtain ⟨b, hb⟩ := G.1.exists_edgeColour_eq i ha
  show ¬ red (g a.1)
  rw [← hb, show g (G.1.edgeColour b) = G.1.edgeColour b from hg (.inr b), hb]
  exact hc i a ha

/-- **Recoloured red loops**: the value is that for the pulled back red colours. -/
theorem graphValue_withLoops_recolour (hj : IsRightDualCoend F j) (hI : ModifiedTrace.IsIdeal I)
    (ht : ∀ (P Q : I.FullSubcategory) (f : P.obj ⟶ Q.obj) (g : Q.obj ⟶ P.obj),
      t P (f ≫ g) = t Q (g ≫ f))
    (hα : IsReversalFixed j α) {G : ClosedGraph C} (hG : IsAdmissibleGraph red I G)
    (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (c : Fin L.numComponents → C) {g : C → C}
    (hb : ∀ X, ¬ red (g X) → g X = X) (hg : ∀ e, g (G.1.strandColour e) = G.1.strandColour e)
    (hd : Disjoint L.image G.1.image) :
    graphValue j α red t (RibbonValue.withLoops G L (fun i => g (c i)) hd) =
      graphValue j α (fun X => red (g X)) t (RibbonValue.withLoops G L c hd) := by
  have hG₁ := (hG.comap hg).withLoops L c hd
  obtain ⟨G', d, hiso, hdraw⟩ := exists_isIsotopic_isDrawing (RibbonValue.withLoops G L c hd)
  have hiso' : (RibbonValue.withLoops G L (fun i => g (c i)) hd).IsIsotopic
      (G'.substitute g (substituteBox g)) :=
    .trans _ _ _ (.symm _ _ (substitute_withLoops_isIsotopic G L c g hg hd))
      (hiso.substitute (f := g) (g := substituteBox g))
  have hdraw' : IsDrawing (RibbonPicture.ofGraph (G'.substitute g (substituteBox g)).1)
      (d.mapColours g (substituteBox g)) := by
    rw [RibbonPicture.ofGraph_substitute]
    exact hdraw.mapColours
  have hT : (Prod.map g _root_.id : TangleEnd C → TangleEnd C) = redirectEnd g fun _ => false :=
    funext fun a => by simp [redirectEnd, Prod.map]
  have hslices : (d.mapColours g (substituteBox g)).slices =
      d.slices.map (redirectSlice g fun _ => false) :=
    List.map_congr_left fun x _ => (Slice.mapColours_eq_mapEnds x).trans
      (congrArg (fun T => x.mapEnds T (castBox T)) hT)
  rw [graphValue_eq_of_isDrawing hj hI ht (hG.withLoops L _ hd) hiso' hdraw',
    graphValue_eq_of_isDrawing hj hI ht hG₁ hiso hdraw, hslices]
  exact value_redirect hj hα (fun X hX => ⟨hb X hX, rfl⟩) d.isPath
    (isAdmissible_of_isDrawing (hG₁.of_isIsotopic hiso) hdraw).1

/-- **Red loops of colours absent from the graph may be run backwards.** -/
theorem graphValue_withLoops_reverse (hj : IsRightDualCoend F j) (hI : ModifiedTrace.IsIdeal I)
    (ht : ∀ (P Q : I.FullSubcategory) (f : P.obj ⟶ Q.obj) (g : Q.obj ⟶ P.obj),
      t P (f ≫ g) = t Q (g ≫ f))
    (hα : IsReversalFixed j α) {G : ClosedGraph C} (hG : IsAdmissibleGraph red I G)
    (L : SpatialFramedLink) (c : Fin L.numComponents → C) (σ : C → Bool)
    (hb : ∀ X, σ X = true → red X) (hσ : ∀ e, σ (G.1.strandColour e) = false)
    (hd : Disjoint L.toFramedLink.image G.1.image)
    (hd' : Disjoint (L.reverseComponents fun i => σ (c i)).toFramedLink.image G.1.image) :
    graphValue j α red t
        (RibbonValue.withLoops G (L.reverseComponents fun i => σ (c i)).toFramedLink c hd') =
      graphValue j α red t (RibbonValue.withLoops G L.toFramedLink c hd) := by
  obtain ⟨G', d, hiso, hdraw⟩ :=
    exists_isIsotopic_isDrawing (RibbonValue.withLoops G L.toFramedLink c hd)
  have hedge : ∀ i, σ (G'.1.edgeColour i) = false := fun i => by
    obtain ⟨eL, eE, hcol⟩ := hiso.exists_strandEquiv
    obtain ⟨m, rfl⟩ := eE.surjective i
    rw [show G'.1.edgeColour (eE m) =
        (RibbonValue.withLoops G L.toFramedLink c hd).1.edgeColour m from hcol (.inr m)]
    show σ (Sum.elim (fun i => i.elim0) G.1.edgeColour (finSumFinEquiv.symm m)) = false
    rcases finSumFinEquiv.symm m with l | l
    · exact l.elim0
    · exact hσ (.inr l)
  have hfix : ∀ m, (⟨_, _, castBox (redirectEnd _root_.id σ) (G'.1.label m).box⟩ :
      CouponLabel C (CouponColour C)) = G'.1.label m := fun m => by
    refine CouponLabel.mk_castBox _ _ ?_ ?_ <;>
      refine (List.map_congr_left fun a ha => ?_).trans (List.map_id' _) <;>
      obtain ⟨i, hi⟩ := G'.1.exists_edgeColour_eq m (a := a) (by simp [ha]) <;>
      simp [redirectEnd, ← hi, hedge i] <;> rw [hi]
  have hiso' : (RibbonValue.withLoops G (L.reverseComponents fun i => σ (c i)).toFramedLink c
      hd').IsIsotopic (G'.reverseLoops σ) :=
    .trans _ _ _ (.symm _ _ (withLoops_reverseComponents_isIsotopic G L σ c hσ hd hd'))
      (hiso.reverseLoops σ)
  rw [graphValue_eq_of_isDrawing hj hI ht (hG.withLoops _ c hd') hiso'
      (hdraw.reverseLoops σ hedge (castBox _) hfix),
    graphValue_eq_of_isDrawing hj hI ht (hG.withLoops _ c hd) hiso hdraw]
  exact value_redirect hj hα (g := _root_.id) (s := σ)
    (fun X hX => ⟨rfl, Bool.eq_false_iff.2 fun h => hX (hb X h)⟩) d.isPath
    (isAdmissible_of_isDrawing ((hG.withLoops _ c hd).of_isIsotopic hiso) hdraw).1

/-- **Red loops may be reversed**, given a further colour `ρ'` absent from the graph. -/
theorem graphValue_redLoops_reverse (hj : IsRightDualCoend F j) (hI : ModifiedTrace.IsIdeal I)
    (ht : ∀ (P Q : I.FullSubcategory) (f : P.obj ⟶ Q.obj) (g : Q.obj ⟶ P.obj),
      t P (f ≫ g) = t Q (g ≫ f))
    (hα : IsReversalFixed j α) {G : ClosedGraph C} (hG : IsAdmissibleGraph red I G)
    {ρ ρ' : C} (hρ : red ρ) (hne : ρ' ≠ ρ) (hρ' : ∀ e, G.1.strandColour e ≠ ρ')
    (L : SpatialFramedLink) (s : Fin L.numComponents → Bool)
    (hd : Disjoint L.toFramedLink.image G.1.image)
    (hd' : Disjoint (L.reverseComponents s).toFramedLink.image G.1.image) :
    graphValue j α red t
        (RibbonValue.withLoops G (L.reverseComponents s).toFramedLink (fun _ => ρ) hd') =
      graphValue j α red t (RibbonValue.withLoops G L.toFramedLink (fun _ => ρ) hd) := by
  classical
  let g : C → C := fun X => if X = ρ' then ρ else X
  have hg : ∀ e, g (G.1.strandColour e) = G.1.strandColour e := fun e => if_neg (hρ' e)
  have hb : ∀ X, ¬ red (g X) → g X = X := fun X hX => by
    by_cases h : X = ρ'
    · exact absurd (by simpa [g, h] using hρ) hX
    · exact if_neg h
  let σ : C → Bool := fun X => decide (X = ρ')
  let c : Fin L.numComponents → C := fun i => bif s i then ρ' else ρ
  have hc : ∀ i, g (c i) = ρ := fun i => by cases h : s i <;> simp [g, c, h]
  have hs : (fun i => σ (c i)) = s :=
    funext fun i => by cases h : s i <;> simp [σ, c, h, hne.symm]
  have hd'' : Disjoint (L.reverseComponents fun i => σ (c i)).toFramedLink.image G.1.image := by
    rw [hs]; exact hd'
  have e₁ := graphValue_withLoops_recolour hj hI ht hα hG (L.reverseComponents s).toFramedLink c
    hb hg hd'
  have e₂ := graphValue_withLoops_recolour hj hI ht hα hG L.toFramedLink c hb hg hd
  have recol : ∀ (K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
      (f f' : Fin K.numComponents → C) (h : Disjoint K.image G.1.image), f = f' →
      graphValue j α red t (RibbonValue.withLoops G K f h) =
        graphValue j α red t (RibbonValue.withLoops G K f' h) := by rintro _ _ _ _ rfl; rfl
  have e₃ := graphValue_withLoops_reverse hj hI ht hα (hG.comap hg) L c σ
    (fun X hX => by simpa [g, of_decide_eq_true hX] using hρ)
    (fun e => decide_eq_false (hρ' e)) hd hd''
  refine (recol _ _ _ _ (funext hc).symm).trans (e₁.trans (Eq.trans ?_
    (e₂.symm.trans (recol _ _ _ _ (funext hc)))))
  revert e₃ hd''
  rw [hs]
  exact fun _ e => e

end Lyubashenko.Bichrome

end
