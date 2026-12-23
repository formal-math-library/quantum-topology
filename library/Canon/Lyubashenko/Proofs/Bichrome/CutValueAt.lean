import Canon.Lyubashenko.Proofs.Bichrome.CutColours
import Canon.Lyubashenko.Proofs.Bichrome.CutExpression
import Canon.Lyubashenko.Proofs.Bichrome.CutValue
import Canon.Lyubashenko.Proofs.Bichrome.LoopComponent
import Canon.Lyubashenko.Proofs.Bichrome.PresentedColours
import Canon.Lyubashenko.Proofs.Bichrome.StrandColours

/-!
# The value of a cut graph is the value of the graph with red loops

A cut of a surgery presentation at a projective colour, taken at colours of the components that
are red and are no colours of the rest, gives the value of the rest with loops of these colours.

## Main results

* `Lyubashenko.Bichrome.graphValue_withLoops_eq_cut`
-/

open CategoryTheory MonoidalCategory Limits Set
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat Lyubashenko.Contraction
open RibbonDiagramB.OtherBridge (BracketedColour rowsReading forgetWord forgetSlice)
open scoped Manifold ContDiff

noncomputable section

namespace Lyubashenko.Bichrome

universe w x v u

section Minima

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C]

/-- Forgetting rows keeps the minima. -/
theorem map_forgetSlice_pairCups (S : List (TangleEnd C)) : ∀ cs : List C,
    (pairCups (Coupon := BracketedColour C) cs S).map forgetSlice = pairCups cs S
  | [] => rfl
  | c :: cs => by
    rw [pairCups, List.map_append, map_forgetSlice_pairCups S cs]
    rfl

end Minima

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [Preadditive C]
  [BraidedCategory C] [Canon.RibbonCategory C]

variable {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {α : 𝟙_ C ⟶ F}

omit [Preadditive C] [BraidedCategory C] [Canon.RibbonCategory C] in
/-- The endomorphism of the cut edge. -/
theorem strandEnd_cut {n m : ℕ} (h : m = n) {V : C} (f : BraidRep.tensorPow F n ⊗ V ⟶ V) :
    strandEnd (((λ_ (lineObj [((V, true) : TangleEnd C)])).inv ≫
        powPoint α m ▷ lineObj [((V, true) : TangleEnd C)]) ≫
          (eqToHom (congrArg (BraidRep.tensorPow F) h) ⊗ₘ (ρ_ V).hom) ≫ f ≫ (ρ_ V).inv) =
      (λ_ V).inv ≫ (powPoint α n ▷ V) ≫ f := by
  subst h
  change (ρ_ V).inv ≫ ((((λ_ (V ⊗ 𝟙_ C)).inv ≫ powPoint α m ▷ (V ⊗ 𝟙_ C)) ≫
    (𝟙 _ ⊗ₘ (ρ_ V).hom) ≫ f ≫ (ρ_ V).inv)) ≫ (ρ_ V).hom = _
  simp only [id_tensorHom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    ← whisker_exchange_assoc]
  monoidal

section Presentation

variable {red : C → Prop} {I : ObjectProperty C} {k : Type w} [Zero k]
  {t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) → k}
  {M : Type x} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {n : ℕ} {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {Tb : Knot.Tube L} {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {G : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
    RibbonGraphB.Boundary.empty}
  {κ : Fin n → Fin G.graph.ribbons} {T : RibbonGraphB.InManifold C o}

/-- **The value of a cut** is the value of the rest with loops of the colours of the cut. -/
theorem graphValue_withLoops_eq_cut (hj : IsRightDualCoend F (toRightCoendLeg i))
    (hI : ModifiedTrace.IsIdeal I)
    (ht : ∀ (P Q : I.FullSubcategory) (f : P.obj ⟶ Q.obj) (g : Q.obj ⟶ P.obj),
      t P (f ≫ g) = t Q (g ≫ f))
    {θ : 𝟭 C ≅ 𝟭 C} (hθ : ∀ X : C, θ.hom.app X = (twist X).hom)
    (h : CGP.IsSurgeryPresentation Tb φ G κ T) (R : h.rest.Realisation) {Y : Fin n → C}
    (hY : Function.Injective Y) (hYred : ∀ a, red (Y a))
    (hrest : ∀ e, ¬ red ((restGraph h R).1.strandColour e))
    (hA : IsAdmissibleGraph red I (restGraph h R))
    (he : ∀ a Z, Epi (toRightCoendLeg i (Y a) ▷ Z))
    {V : C} (hV : I V) (hblue : ¬ red V)
    (hpartial : ∀ (h : I (V ⊗ (Vᘁ : C))) (f : V ⊗ (Vᘁ : C) ⟶ V ⊗ (Vᘁ : C)),
      t ⟨_, h⟩ f = t ⟨V, hV⟩ (rightPartialTrace (Vᘁ : C) f))
    {S : RibbonDiagramB C (bottomRow n Y V) (.of (V, true))}
    {f : BraidRep.tensorPow F n ⊗ V ⟶ V}
    (hf : bottomLegs i n Y V ≫ f = RibbonDiagramB.eval θ S)
    {G' : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
      RibbonGraphB.Boundary.empty} (hG' : G.IsRecolouring κ Y G')
    (hE : G'.IsPresentedBy (RibbonDiagramB.closure ((bottomArcs n Y V).comp S))) :
    graphValue (toRightCoendLeg i) α red t (Canon.RibbonValue.withLoops (restGraph h R)
        (G.annuliLink h.2.1 fun a => (h.2.2.1 a).1).toFramedLink Y
        (disjoint_framedLink_restGraph h R)) =
      t ⟨V, hV⟩ ((λ_ V).inv ≫ (powPoint α n ▷ V) ≫ f) := by
  obtain ⟨W, hW, heval⟩ := exists_word_of_cutExpression i hθ hf
  let cs := List.ofFn Y
  let a : TangleEnd C := (V, true)
  set d : SlicedTangle C (BracketedColour C) [] [] :=
    SlicedTangle.closeUp ⟨pairCups cs [a] ++ W.slices, (isPath_pairCups cs _).append W.isPath⟩
    with hd
  have hval : rowsReading.value (RibbonDiagramB.closure ((bottomArcs n Y V).comp S)) =
      DiagramCategory.homMk (X := 𝟙_ _) (Y := 𝟙_ _) d := by
    refine Eq.trans ?_ (rowsValue_closure_bottomArcs W)
    unfold RibbonDiagramB.closure
    simp only [RibbonDiagramB.OtherBridge.Interpretation.value]
    erw [hW]
  obtain ⟨G₀, hiso, hdraw⟩ := exists_isDrawing_withLoops h R Y hG' hE d hval
  let W₀ : List (Sl C) := (forgetWord W).slices
  have hW₀ : IsPath (redPairs cs ++ [a]) W₀ [a] := (forgetWord W).isPath
  have hslices : ((idTransfer C).mapDiagram (forgetWord d)).slices =
      (SlicedTangle.closeUp (⟨pairCups cs [a] ++ W₀, (isPath_pairCups cs _).append hW₀⟩ :
        SlicedTangle C (Box C) [a] [a])).slices := by
    rw [slices_mapDiagram_idTransfer]
    have hcomm : ∀ (l : List (Slice C (BracketedColour C))) (R : List (TangleEnd C)),
        (l.map (Slice.whisker · [] R)).map forgetSlice =
          (l.map forgetSlice).map (Slice.whisker · [] R) := fun l R => by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun x _ => rfl
    simp only [hd, W₀, forgetWord, SlicedTangle.closeUp, SlicedTangle.comp,
      SlicedTangle.whiskerRight, ofGenerator, List.map_append, hcomm, map_forgetSlice_pairCups]
    rfl
  have hA₁ := hA.withLoops (G.annuliLink h.2.1 fun a => (h.2.2.1 a).1).toFramedLink Y
    (disjoint_framedLink_restGraph h R)
  have hA₀ := hA₁.of_isIsotopic hiso
  rw [graphValue_eq_of_isDrawing hj hI ht hA₁ hiso hdraw, hslices]
  have hsep : IsSeparated red (SlicedTangle.closeUp
      (⟨pairCups cs [a] ++ W₀, (isPath_pairCups cs _).append hW₀⟩ :
        SlicedTangle C (Box C) [a] [a])).slices :=
    hslices ▸ (isAdmissible_of_isDrawing hA₀ hdraw).1
  set U : List (Sl C) := W₀.map (Slice.whisker · [] [(V, false)]) ++ [⟨[], .cap a, []⟩] with hU
  have hshape : ((idTransfer C).mapDiagram (forgetWord d)).slices =
      (⟨[], .cup a, []⟩ :: pairCups cs [a, a.flip]) ++ U := by
    rw [hslices]
    simp [hU, a, SlicedTangle.closeUp, SlicedTangle.comp, SlicedTangle.whiskerRight, ofGenerator,
      map_whisker_pairCups, TangleEnd.flip]
  have hW' : IsSeparated red W₀ := by
    intro z hz hk
    have hz' : z.whisker [] [(V, false)] ∈ U := by
      rw [hU]; exact List.mem_append_left _ (List.mem_map_of_mem hz)
    exact hsep (z.whisker [] [(V, false)])
      (by rw [← hslices, hshape]; exact List.mem_append_right _ hz') hk
  have hc : NoClose red U := by
    refine noClose_of_forall fun p x q e c hk => ?_
    have hx : ((idTransfer C).mapDiagram (forgetWord d)).slices =
        ((⟨[], .cup a, []⟩ :: pairCups cs [a, a.flip]) ++ p) ++ x :: q := by
      rw [hshape, e, List.append_assoc]
    have hgen : x.gen = .cup c := (liftNoCoupon_of_keep hk).symm
    have hδ : red c.1 := red_of_keep_cup hk
    obtain ⟨m, hm⟩ : ∃ m, c.1 = Y m := by
      rcases colour_of_mem_slice_withLoops hiso hdraw (x := x) (by rw [hx]; simp) (z := c)
          (by simp [Slice.tgt, hgen, Generator.tgt]) with ⟨m, hm⟩ | ⟨e₀, he₀⟩
      · exact ⟨m, hm⟩
      · exact absurd (he₀ ▸ hδ) (hrest e₀)
    obtain ⟨l, hl, huniq, hbox⟩ := exists_loop_of_isIsotopic_withLoops hY
      (fun b e₀ h' => hrest e₀ (h' ▸ hYred b)) hiso m
    refine mate_ne_of_loopColour hdraw (δ := c.1) hδ l (hl.trans hm.symm)
      (fun e' he' => huniq e' (he'.trans hm))
      (fun b e' he' h' => hbox b e' he' (h'.trans hm))
      ((hslices.symm ▸ hsep : IsSeparated red _)) hx hk rfl ?_
    obtain ⟨y, hy, ey⟩ := exists_mem_pairCups (Coupon := Box C) (S := [a, a.flip]) (cs := cs)
        (c := c.1) (by rw [hm]; exact List.mem_ofFn.2 ⟨m, rfl⟩)
    exact ⟨y, List.mem_append_left _ (List.mem_cons_of_mem _ hy), ey⟩
  refine (value_closeUp_pairCups hj hI ht hV hpartial hblue (List.nodup_ofFn.2 hY)
    (fun c hc => by obtain ⟨m, rfl⟩ := List.mem_ofFn.1 hc; exact hYred m)
    (fun c hc Z => by obtain ⟨m, rfl⟩ := List.mem_ofFn.1 hc; exact he m Z)
    hW₀ hW' hc heval).trans ?_
  exact congrArg (t ⟨V, hV⟩) (strandEnd_cut List.length_ofFn f)

end Presentation

end Lyubashenko.Bichrome

end
