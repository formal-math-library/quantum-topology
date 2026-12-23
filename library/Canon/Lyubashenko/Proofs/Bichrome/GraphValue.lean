import Canon.Bridge.Proofs.SpinModular.Pair.Value
import Canon.Lyubashenko.Proofs.Bichrome.Invariance
import Canon.Other.Proofs.Lemmas.Skein.DrawingCoupons
import Canon.Other.Proofs.Lemmas.Skein.RibbonDrawing.LoopColour

/-!
# The value of a closed graph in space with red and blue colours

A closed graph in space is admissible if its coupons are blue and one of its blue strands has a
colour in the ideal.  The words of its drawings are then admissible and have one value, which is
the value of the graph and depends only on its isotopy class.

## Main definitions

* `Lyubashenko.Bichrome.IsAdmissibleGraph`: admissible closed graphs.
* `Lyubashenko.Bichrome.graphValue`: the value of a closed graph.

## Main results

* `Lyubashenko.Bichrome.isAdmissible_of_isDrawing`
* `Lyubashenko.Bichrome.graphValue_eq_of_isDrawing`
* `Lyubashenko.Bichrome.graphValue_eq_of_isIsotopic`
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat Lyubashenko.Contraction
open Canon.Skein Canon.Skein.RibbonLevel
open scoped Manifold ContDiff

noncomputable section

namespace Lyubashenko.Bichrome

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The coupons of the graph have blue ends and some blue strand has a colour in the ideal. -/
def IsAdmissibleGraph (red : C → Prop) (I : ObjectProperty C) (G : ClosedGraph C) : Prop :=
  (∀ c, ∀ a ∈ (G.1.label c).bottom ++ (G.1.label c).top, ¬ red a.1) ∧
    ∃ e : G.1.Strand, ¬ red (G.1.strandColour e) ∧ I (G.1.strandColour e)

variable {red : C → Prop} {I : ObjectProperty C}

/-- A blue colour of a line of a closed word is among the lowered ends. -/
theorem exists_mem_ends_of_mem {κ : Type u}
    {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {red : κ → Prop}
    {W : List (Slice κ Coupon)} (hW : IsPath [] W []) {x : Slice κ Coupon} (hx : x ∈ W)
    {a : TangleEnd κ} (ha : a ∈ x.src ++ x.tgt) (hred : ¬ red a.1) :
    ∃ b ∈ (nf red W).ends, b.1 = a.1 := by
  obtain ⟨b, r, rfl⟩ := List.append_of_mem hx
  obtain ⟨S, hb, hs, hr⟩ := isPath_append_iff.1 hW
  subst hs
  rcases List.mem_append.1 ha with ha | ha
  · rcases exists_mem_ends (red := red) hb ha hred with ⟨e, he, -⟩ | ⟨e, he, h⟩
    · exact absurd he List.not_mem_nil
    · refine ⟨e, ?_, h⟩
      simp only [nf_append, Normal.below, List.mem_append]
      exact Or.inl he
  · have hx' : IsPath x.src [x] x.tgt := ⟨rfl, rfl⟩
    rcases exists_mem_ends (red := red) (hb.append hx') ha hred
      with ⟨e, he, -⟩ | ⟨e, he, h⟩
    · exact absurd he List.not_mem_nil
    · refine ⟨e, ?_, h⟩
      rw [show b ++ x :: r = (b ++ [x]) ++ r by simp, nf_append (red := red) (b ++ [x]) r]
      simp only [Normal.below, List.mem_append]
      exact Or.inl he

/-- The word of a drawing of an admissible graph is admissible. -/
theorem isAdmissible_of_isDrawing {G : ClosedGraph C} (hG : IsAdmissibleGraph red I G)
    {d : ClosedRibbonGraphDiagram C} (hd : IsDrawing (RibbonPicture.ofGraph G.1) d) :
    IsAdmissible red I d.slices := by
  obtain ⟨hc, e, he, heI⟩ := hG
  refine ⟨isSeparated_iff.2 fun x hx s t box hgen =>
    hd.forall_couponLabel (fun l => ∀ a ∈ l.bottom ++ l.top, ¬ red a.1) hc x hx box hgen, ?_⟩
  obtain ⟨x, hx, a, ha, hae⟩ := exists_end_of_isDrawing hd e
  obtain ⟨b, hb, hbe⟩ := exists_mem_ends_of_mem (red := red) d.isPath hx ha (hae.symm ▸ he)
  exact ⟨b, hb, by rw [hbe, hae]; exact heI⟩

/-- Admissibility depends on the isotopy class alone. -/
theorem IsAdmissibleGraph.of_isIsotopic {G G' : ClosedGraph C} (h : G.IsIsotopic G')
    (hG : IsAdmissibleGraph red I G) : IsAdmissibleGraph red I G' := by
  classical
  obtain ⟨hc, e, he, heI⟩ := hG
  refine ⟨fun c => ?_, ?_⟩
  · by_contra hne
    have := prod_coupons_isotopic
      (fun l : CouponLabel C (CouponColour C) => if ∀ a ∈ l.bottom ++ l.top, ¬ red a.1 then 1 else 0)
      (A := ℕ) h
    rw [Finset.prod_eq_one (fun c _ => if_pos (hc c)),
      Finset.prod_eq_zero (Finset.mem_univ c) (if_neg hne)] at this
    exact one_ne_zero this
  · obtain ⟨eL, eE, hcol⟩ := h.exists_strandEquiv
    exact ⟨Equiv.sumCongr eL eE e, by rw [hcol]; exact ⟨he, heI⟩⟩

/-- Graphs carried onto one graph are admissible together. -/
theorem IsAdmissibleGraph.of_isCarriedBy {M : Type*} [TopologicalSpace M]
    [ChartedSpace RibbonTangle.Space M] [IsManifold (𝓡 3) ∞ M] {f g : RibbonTangle.Space → M}
    {G G' : ClosedGraph C} {X : EmbeddedRibbonGraph C (CouponColour C) (𝓡 3) M}
    (hf : EmbeddedRibbonGraph.IsCarriedBy f G.1 X) (hg : EmbeddedRibbonGraph.IsCarriedBy g G'.1 X)
    (hG : IsAdmissibleGraph red I G) : IsAdmissibleGraph red I G' := by
  obtain ⟨aL, aE, aC, haL, haE, haC, -⟩ := hf
  obtain ⟨bL, bE, bC, hbL, hbE, hbC, -⟩ := hg
  obtain ⟨hc, e, he, heI⟩ := hG
  refine ⟨fun c => ?_, Equiv.sumCongr (aL.trans bL.symm) (aE.trans bE.symm) e, ?_⟩
  · rw [← hbC c, ← aC.apply_symm_apply (bC c), haC]
    exact hc _
  · suffices h : G'.1.strandColour (Equiv.sumCongr (aL.trans bL.symm) (aE.trans bE.symm) e) =
        G.1.strandColour e by rw [h]; exact ⟨he, heI⟩
    rcases e with i | i
    · exact (hbL _).symm.trans ((congrArg X.loopColour (bL.apply_symm_apply _)).trans (haL i))
    · exact (hbE _).symm.trans ((congrArg X.edgeColour (bE.apply_symm_apply _)).trans (haE i))

/-- Loops of any colour may be added to an admissible graph. -/
theorem IsAdmissibleGraph.withLoops {G : ClosedGraph C} (hG : IsAdmissibleGraph red I G)
    (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (c : Fin L.numComponents → C)
    (hd : Disjoint L.image G.1.image) :
    IsAdmissibleGraph red I (Canon.RibbonValue.withLoops G L c hd) := by
  obtain ⟨hc, e, he, heI⟩ := hG
  refine ⟨fun j => ?_, ?_⟩
  · obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    rcases j with j | j
    · exact j.elim0
    · simpa [Canon.RibbonValue.withLoops, EmbeddedRibbonGraph.union] using hc j
  · rcases e with i | i
    · exact ⟨.inl (Fin.natAdd _ i), by
        simpa [Canon.RibbonValue.withLoops, EmbeddedRibbonGraph.union,
          EmbeddedRibbonGraph.strandColour] using And.intro he heI⟩
    · exact ⟨.inr (Fin.natAdd _ i), by
        simpa [Canon.RibbonValue.withLoops, EmbeddedRibbonGraph.union,
          EmbeddedRibbonGraph.strandColour] using And.intro he heI⟩

variable [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F}
  {k : Type w} [Zero k] {t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) → k}

/-- The value of a closed graph in space with red and blue colours: that of the word of a drawing
of an isotopic graph. -/
def graphValue (j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F) (α : 𝟙_ C ⟶ F) (red : C → Prop)
    (t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) → k) (G : ClosedGraph C) : k :=
  value j α red t (exists_isIsotopic_isDrawing G).choose_spec.choose.slices

/-- The value of an admissible graph is that of every drawing of an isotopic graph. -/
theorem graphValue_eq_of_isDrawing (hj : IsRightDualCoend F j) (hI : ModifiedTrace.IsIdeal I)
    (ht : ∀ (P Q : I.FullSubcategory) (f : P.obj ⟶ Q.obj) (g : Q.obj ⟶ P.obj),
      t P (f ≫ g) = t Q (g ≫ f))
    {G G' : ClosedGraph C} (hG : IsAdmissibleGraph red I G) (h : G.IsIsotopic G')
    {d : ClosedRibbonGraphDiagram C} (hd : IsDrawing (RibbonPicture.ofGraph G'.1) d) :
    graphValue j α red t G = value j α red t d.slices := by
  obtain ⟨hiso, hdraw⟩ := (exists_isIsotopic_isDrawing G).choose_spec.choose_spec
  exact ((value_eq_of_equivalent hj hI ht (equivalent_of_isIsotopic_of_isDrawing
    (.trans _ _ _ (.symm _ _ hiso) h) hdraw hd)).2
      (isAdmissible_of_isDrawing (hG.of_isIsotopic hiso) hdraw))

/-- Isotopic admissible graphs have one value. -/
theorem graphValue_eq_of_isIsotopic (hj : IsRightDualCoend F j) (hI : ModifiedTrace.IsIdeal I)
    (ht : ∀ (P Q : I.FullSubcategory) (f : P.obj ⟶ Q.obj) (g : Q.obj ⟶ P.obj),
      t P (f ≫ g) = t Q (g ≫ f))
    {G G' : ClosedGraph C} (hG : IsAdmissibleGraph red I G) (h : G.IsIsotopic G') :
    graphValue j α red t G = graphValue j α red t G' := by
  obtain ⟨T, d, hiso, hd⟩ := exists_isIsotopic_isDrawing G'
  rw [graphValue_eq_of_isDrawing hj hI ht hG (.trans _ _ _ h hiso) hd,
    graphValue_eq_of_isDrawing hj hI ht (hG.of_isIsotopic h) hiso hd]

end Lyubashenko.Bichrome

end
