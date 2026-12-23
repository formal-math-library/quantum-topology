/-
The graph invariant of a presented filling coloured in a modular category.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ExtendedFilling
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Bridge.Proofs.Closed.ClosureFigure
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Bridge.Proofs.Closed.ClosureInvariant
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Bridge.Proofs.Closed.DualSum
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Bridge.Proofs.Closed.Time
import Canon.Lemmas.FrobeniusSchur.Bantay
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Bridge.Proofs.Closed.LevelDiagram
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Bridge.Proofs.Closed.WordLevel
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.SlotLanes
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.SlotWindow

/-!
# The invariant of a presented filling

A surgery presentation of a closed filling coloured in a modular category over the trivial group
is, in the round box, a level of coupons below a braid word.  So the invariant of the coloured
graph is the presented value times the power of the anomaly by the weight less the signature.

## Main results

* `ShortProofs.SurgeryHQFT.endScalar_levels`: the trace of a level and a word in the box.
* `ShortProofs.SurgeryHQFT.isGraphInvariant_presentation`: the invariant.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT RibbonGraphB FieldTheoryResults.SurgeryHQFT Set
open DefectTQFT.SurgeryHQFT.OpenBook
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)
open FieldTheoryResults.Orbifold (slotsListIso slotBraid slotRow labels_slotRow labelObj_slotRow)
open LatticeConjectures.Skein.LabelledLanes (labelRow endObjs_labelRow)
open scoped Manifold ContDiff

universe v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type v} [Field k] {A : Type u}
  [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A]
  [BraidedCategory A] [RigidCategory A]

omit [Preadditive A] [MonoidalPreadditive A] [BraidedCategory A] [RigidCategory A] in
/-- One object in front of a list: the two comparisons of the products agree. -/
theorem tensorListAppend_singleton_hom (y : A) : ∀ L : List A,
    (RibbonDiagramB.tensorListAppend [y] L).hom = (tensorListCons y L).hom
  | [] => rfl
  | _ :: _ => rfl

omit [Preadditive A] [MonoidalPreadditive A] [BraidedCategory A] [RigidCategory A] in
/-- An equality of evaluations of lists is kept on putting an object in front. -/
theorem cons_eqToHom_evaluation {y Y Z : A} {L L' : List A} (h : L = L')
    {r : RibbonGraphB.tensorList L ⟶ Y} {q : Y = Z} {l : RibbonGraphB.tensorList L' ⟶ Z}
    (hr : r ≫ eqToHom q = eqToHom (congrArg RibbonGraphB.tensorList h) ≫ l) :
    ((RibbonDiagramB.tensorListAppend [y] L).hom ≫ (𝟙 y ⊗ₘ r)) ≫
        eqToHom (congrArg (y ⊗ ·) q) =
      eqToHom (congrArg (fun M => RibbonGraphB.tensorList (y :: M)) h) ≫
        (tensorListCons y L').hom ≫ y ◁ l := by
  subst h
  subst q
  obtain rfl : r = l := by simpa using hr
  erw [tensorListAppend_singleton_hom, id_tensorHom]
  simp
  rfl

omit [Preadditive A] [MonoidalPreadditive A] [BraidedCategory A] in
/-- The rebracketing of the slots of a family is the comparison of the list of its objects. -/
theorem slotRow_evaluation {ι : Type*} (a : ι → A × Bool) {n : ℕ} (g : Fin n → ι)
    (e : RibbonDiagramB.endObjs (labelRow a (slotRow g)) =
      List.ofFn fun s => RibbonDiagramB.signedObj (a (g s))) :
    (RibbonDiagramB.rowIso (labelRow a (slotRow g))).hom ≫ eqToHom (labelObj_slotRow a g) =
      eqToHom (congrArg RibbonGraphB.tensorList e) ≫
        (slotsListIso fun s => RibbonDiagramB.signedObj (a (g s))).hom := by
  induction n with
  | zero =>
    exact (Category.id_comp _).trans
      ((eqToHom_trans _ _).symm.trans (congrArg _ (eqToIso.hom _).symm))
  | succ n ih =>
    have e' : RibbonDiagramB.endObjs (labelRow a (slotRow fun s => g s.succ)) =
        List.ofFn fun s => RibbonDiagramB.signedObj (a (g s.succ)) := by
      rw [endObjs_labelRow, labels_slotRow, List.map_ofFn]
      rfl
    refine (cons_eqToHom_evaluation e' (ih (fun s => g s.succ) e')).trans ?_
    simp [slotsListIso, eqToHom_trans_assoc]
    rfl

omit [Preadditive A] [MonoidalPreadditive A] [BraidedCategory A] in
/-- A row at the places of the slots evaluates to the product of the list of its objects. -/
theorem drawnSlotsIso_hom {n : ℕ} (a : Fin n → A × Bool)
    (e : (drawnRow a).pointList.map Boundary.ptObj =
      List.ofFn fun s => RibbonDiagramB.signedObj (a s)) :
    (drawnSlotsIso a).hom = eqToHom (congrArg RibbonGraphB.tensorList e) ≫
      (slotsListIso fun s => RibbonDiagramB.signedObj (a s)).hom := by
  have e' : RibbonDiagramB.endObjs (labelRow a (slotRow fun s : Fin n => s)) =
      List.ofFn fun s => RibbonDiagramB.signedObj (a s) := by
    rw [endObjs_labelRow, labels_slotRow, List.map_ofFn]
    rfl
  simp only [drawnSlotsIso, LatticeConjectures.Skein.LabelledLanes.rowComparison, Iso.trans_hom,
    eqToIso.hom, Category.assoc]
  rw [slotRow_evaluation a (fun s : Fin n => s) e', ← Category.assoc, eqToHom_trans]

variable [PivotalCategoryB A] [IsSpherical A] {φ : FundamentalGroup.Concat X x ≃* PUnit.{1}}
  {P : Filling (BraidedGCrossed.overPUnit k A) φ} (Q : SurgeryPresentation P)

/-- **The trace of the level of the coupons and the word in the box** is the invariant of the
drawing with the duals of the colours on the link. -/
theorem endScalar_levels (hθ : IsRibbon (pivotalTwist A pivotalIso pivotalIso_naturality))
    (col : Fin Q.components → A)
    {D₁ : Diagram (drawnRow (slotColour Q (fillingColours P) col))
      (drawnRow (slotColourBelow Q (fillingColours P) col))}
    {D₂ : Diagram (drawnRow (slotColourBelow Q (fillingColours P) col))
      (drawnRow (slotColour Q (fillingColours P) col))}
    (hv₁ : Arrow.mk (D₁.presentedVal hθ (drawnRow_isCentred _) (drawnRow_isCentred _)) =
      Arrow.mk (levelHom (V := fun l => RibbonDiagramB.signedObj
          (signedColour Q (fillingColours P) col l)) k P.drawnInputs P.drawnOutputs Q.shift
        (fun c => eqToHom (rowObj_map (BraidedGCrossed.overPUnit k A) (fun l =>
            RibbonDiagramB.signedObj (signedColour Q (fillingColours P) col l)) Sum.inl
              (P.colouring.inputs c)) ≫ P.colouring.hom c ≫
          eqToHom (rowObj_map (BraidedGCrossed.overPUnit k A) (fun l =>
            RibbonDiagramB.signedObj (signedColour Q (fillingColours P) col l)) Sum.inl
              (P.colouring.outputs c)).symm) Q.segments))
    (hv₂ : D₂.presentedVal hθ (drawnRow_isCentred _) (drawnRow_isCentred _) =
      (drawnSlotsIso (slotColourBelow Q (fillingColours P) col)).hom ≫
        slotBraid Q.word (fun s => RibbonDiagramB.signedObj (slotColour Q (fillingColours P) col s))
          ≫ (drawnSlotsIso (slotColour Q (fillingColours P) col)).inv) :
    endScalar k (ribbonTrace (pivotalTwist A pivotalIso pivotalIso_naturality)
        (D₁.presentedVal hθ (drawnRow_isCentred _) (drawnRow_isCentred _) ≫
          D₂.presentedVal hθ (drawnRow_isCentred _) (drawnRow_isCentred _))) =
      Q.drawnTrace P.colouring.colour_mem (B := fun c => ((col c)ᘁ : A))
        (fun _ => Or.inl (Subsingleton.elim _ _)) P.colouring.hom := by
  set V : P.graph.Arc ⊕ Fin Q.components → A := fun l =>
    RibbonDiagramB.signedObj (signedColour Q (fillingColours P) col l) with hVdef
  set f : ∀ c, rowObj (BraidedGCrossed.overPUnit k A) V (P.drawnInputs c) ⟶
      rowObj (BraidedGCrossed.overPUnit k A) V (P.drawnOutputs c) := fun c =>
    eqToHom (rowObj_map _ V Sum.inl (P.colouring.inputs c)) ≫ P.colouring.hom c ≫
      eqToHom (rowObj_map _ V Sum.inl (P.colouring.outputs c)).symm with hf
  let d := Sum.elim P.colouring.degree Q.linkDegree
  have htop : layerTop P.drawnInputs Q.shift Q.segments =
      List.ofFn fun s => ((1 : PUnit.{1}), slotLabel Q s) := eq_ofFn_row _ Q.length_eq
  have hbot := layerBottom_eq_ofFn d _ _ _ Q.row_eq htop
  have ea : (drawnRow (slotColour Q (fillingColours P) col)).pointList.map Boundary.ptObj =
      List.ofFn fun s => V (slotLabel Q s) := map_ptObj_drawnRow_ofFn _
  have eb : (drawnRow (slotColourBelow Q (fillingColours P) col)).pointList.map Boundary.ptObj =
      List.ofFn fun s => V (slotLabel Q ((Braid.strandPerm Q.word).symm s)) :=
    map_ptObj_drawnRow_ofFn _
  let L := eqToHom (congrArg RibbonGraphB.tensorList ea).symm ≫
    D₁.presentedVal hθ (drawnRow_isCentred _) (drawnRow_isCentred _) ≫
    eqToHom (congrArg RibbonGraphB.tensorList eb)
  have hL : Arrow.mk L = Arrow.mk (levelHom k P.drawnInputs P.drawnOutputs Q.shift f Q.segments) :=
    (arrow_mk_eqToHom_comp _ _ _).trans hv₁
  have hV : ∀ a, (BraidedGCrossed.overPUnit k A).grading.component (d a) (V a) := fun _ =>
    Or.inl (Subsingleton.elim _ _)
  -- the invariant of the drawing is the trace of the level and the braid
  have htr := couponBraidTrace_eq_ribbonTrace P.drawnInputs P.drawnOutputs Q.shift f (d := d) hV
    Q.word Q.segments Q.row_eq (slotLabel Q) htop L hL
  have hdrawn : couponBraidTrace (BraidedGCrossed.overPUnit k A) V P.drawnInputs P.drawnOutputs
      Q.shift f d hV Q.word Q.segments Q.row_eq =
      Q.drawnTrace P.colouring.colour_mem (B := fun c => ((col c)ᘁ : A))
        (fun _ => Or.inl (Subsingleton.elim _ _)) P.colouring.hom := by
    have key : ∀ {V' : P.graph.Arc ⊕ Fin Q.components → A} (_ : V = V')
        (hV' : ∀ a, (BraidedGCrossed.overPUnit k A).grading.component (d a) (V' a))
        (f' : ∀ c, rowObj (BraidedGCrossed.overPUnit k A) V' (P.drawnInputs c) ⟶
          rowObj (BraidedGCrossed.overPUnit k A) V' (P.drawnOutputs c)),
        (∀ c, HEq (f c) (f' c)) →
        couponBraidTrace (BraidedGCrossed.overPUnit k A) V P.drawnInputs P.drawnOutputs Q.shift f d
            hV Q.word Q.segments Q.row_eq =
          couponBraidTrace (BraidedGCrossed.overPUnit k A) V' P.drawnInputs P.drawnOutputs Q.shift
            f' d hV' Q.word Q.segments Q.row_eq := by
      intro V' h hV' f' hff
      subst h
      rw [funext fun c => eq_of_heq (hff c)]
    refine key (funext fun l => by rcases l with a | c <;> rfl) _ _ fun c => ?_
    simp only [hf, SurgeryPresentation.arcHom]
    refine HEq.trans ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)) ?_
    exact ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm
  rw [← hdrawn, htr, endScalar_ribbonTrace_pivotalTwist, endScalar_ribbonTrace_pivotalTwist]
  -- the values in the box, between the products at the slots
  have hw₁ : D₁.presentedVal hθ (drawnRow_isCentred _) (drawnRow_isCentred _) =
      eqToHom (congrArg RibbonGraphB.tensorList ea) ≫ L ≫
        eqToHom (congrArg RibbonGraphB.tensorList eb).symm := by
    simp [L]
  have key : ∀ {a a' b b' s s' : A} (p : a = b) (q : a' = b') (M : b ⟶ b') (S : b ≅ s)
      (S' : b' ≅ s') (B : s' ⟶ s),
      PivotalCategoryB.scalarTrace k ((eqToHom p ≫ M ≫ eqToHom q.symm) ≫
          (eqToHom q ≫ S'.hom) ≫ B ≫ (eqToIso p ≪≫ S).inv) =
        PivotalCategoryB.scalarTrace k ((S.inv ≫ M ≫ S'.hom) ≫ B) := by
    intro a a' b b' s s' p q M S S' B
    subst p q
    simp only [eqToHom_refl, eqToIso_refl, Iso.refl_trans, Category.id_comp, Category.comp_id]
    rw [← Category.assoc S'.hom, ← Category.assoc M, PivotalCategoryB.scalarTrace_comp_comm]
    simp only [Category.assoc]
  rw [hw₁, hv₂, drawnSlotsIso_hom _ eb, (Iso.ext (drawnSlotsIso_hom _ ea) :
    drawnSlotsIso (slotColour Q (fillingColours P) col) = eqToIso _ ≪≫ slotsListIso _)]
  exact key _ _ L _ _ _

variable [IsAlgClosed k] [MonoidalLinear k A]

/-- **The invariant of a presented filling**: the presented value times the power of the anomaly by
the weight less the signature of the link. -/
theorem isGraphInvariant_presentation
    (hθ : IsModular k (pivotalTwist A pivotalIso pivotalIso_naturality)) {D : k}
    (hD : D ^ 2 = premodularDim k (pivotalTwist A pivotalIso pivotalIso_naturality))
    (T : InManifold A P.bare.orientation.toOrientation) (hT : T.figure = (fillingColours P).figure)
    (n : ℤ) (N : PUnit.{1} → ℕ) (R : ∀ a, Fin (N a) → A)
    (hR : ∀ a i, (BraidedGCrossed.overPUnit k A).grading.component a (R a i))
    (e : Fin (N 1) ≃ TensorCat.SimpleClass A) (he : ∀ i, Nonempty (R 1 i ≅ (e i).out)) :
    ReshetikhinTuraev.IsGraphInvariant k (pivotalTwist A pivotalIso pivotalIso_naturality) D T n
      ((D / gaussSum k (pivotalTwist A pivotalIso pivotalIso_naturality) (-1)) ^
          (n - DefectTQFT.linkSignature Q) * Q.value D N R hR) := by
  classical
  set θ := pivotalTwist A pivotalIso pivotalIso_naturality
  have := hθ.1.1
  let _ : Fintype (TensorCat.SimpleClass A) := Fintype.ofEquiv _ e
  obtain ⟨τ, hτ, hd, h4, haff, h1⟩ := exists_drawnTime
  let γ := fillingColours P
  let c₀ : (Fin Q.components → TensorCat.SimpleClass A) → Fin Q.components → A :=
    fun col j => (col j).out
  choose D₁ hfig₁ hval₁ using fun col => exists_levelDiagram Q (c₀ col) hθ.1.2
  choose D₂ hfig₂ hval₂ using fun col =>
    exists_wordDiagram hθ.1.2 (isDrawnDepth_wordDepth hτ hd haff h1 Q.word)
      (slotColour Q γ (c₀ col))
  choose H hH using fun col => (D₁ col).exists_isStack (D₂ col)
  have hz := isGraphInvariant_drawnClosure (D₀ := D) hθ hD Q.componentSlot_unique
    (fun c t => Q.link_eq c t) Q.isSurgeryMap Q.framing_eq T (drawnFigure Q γ)
    (drawnFigure_off_link Q γ).1 (drawnFigure_off_link Q γ).2
    (hT.trans (image_drawnFigure Q γ).symm) (isBox_drawn (n := Q.slots) hτ hd h4)
    (fun col => drawnRow (slotColour Q γ (c₀ col))) (fun col => drawnRow_isCentred _) H
    (fun col => by
      have hsq : ∀ top : Bool, RibbonGraphB.squeeze top =
          stretchHeight (RibbonGraphB.level top / 2) (1 / 2) := fun top => funext fun p => by
        simp [RibbonGraphB.squeeze, stretchHeight]
        ring
      have hHfig : (H col).figure = (D₁ col).figure.map (RibbonGraphB.squeeze false) ⊔
          (D₂ col).figure.map (RibbonGraphB.squeeze true) := Prod.ext (hH col).1 (hH col).2
      rw [← map_boxMap_levels Q γ (c₀ col) hτ hd h4 haff h1
        (isDrawnDepth_wordDepth hτ hd haff h1 Q.word), hHfig, hfig₁, hfig₂, hsq, hsq]
      simp [RibbonGraphB.level]
      rfl)
  obtain ⟨hb, hD', hF, m, L, Tb, ψ, Λ, κ, F, hpres, hrec, hz⟩ := hz
  refine ⟨hb, hD', hF, m, L, Tb, ψ, Λ, κ, F, hpres, hrec, ?_⟩
  -- the sum is the presented one
  let g : (Fin Q.components → A) → k := fun B => Q.drawnTrace P.colouring.colour_mem (B := B)
    (fun _ => Or.inl (Subsingleton.elim _ _)) P.colouring.hom
  have hsum : (∑ col : Fin Q.components → TensorCat.SimpleClass A,
      (∏ j, ribbonScalarDim k θ (col j).out) * endScalar k (ribbonTrace θ
        ((H col).presentedVal hθ.1.2 (drawnRow_isCentred _) (drawnRow_isCentred _)))) =
      ∑ l : Fin Q.components → Fin (N 1),
        (∏ c, PivotalCategoryB.scalarDim k (R 1 (l c))) * g fun c => R 1 (l c) := by
    rw [← sum_dual_eq hθ.1.2 e he g fun B B' h =>
      (drawnTrace_congr_link Q P.colouring.colour_mem _ _ (fun c => (h c).some)
        P.colouring.hom).symm]
    refine Finset.sum_congr rfl fun col _ => congrArg _ ?_
    rw [(hH col).presentedVal_eq hθ.1.2 (drawnRow_isCentred _) (drawnRow_isCentred _)
      (drawnRow_isCentred _)]
    exact endScalar_levels Q hθ.1.2 (c₀ col) (hval₁ col) (hval₂ col)
  have hQ : Q.value D N R hR = D ^ (-(Q.components : ℤ) - 1) *
      ∑ l : Fin Q.components → Fin (N 1),
        (∏ c, PivotalCategoryB.scalarDim k (R 1 (l c))) * g fun c => R 1 (l c) :=
    Q.value_eq_sum_drawnTrace D N R hR
  have hD0 : D ≠ 0 := fun h => hθ.premodularDim_ne_zero (k := k) (by rw [← hD, h]; simp)
  have hG : gaussSum k θ (-1) ≠ 0 := fun h => hθ.premodularDim_ne_zero (k := k) (by
    rw [← hθ.gaussSum_mul_gaussSum k, h, mul_zero])
  have halg : ∀ (σ : ℤ) (m : ℕ) (s : k), ReshetikhinTuraev.anomalyFactor k θ D n *
      (ReshetikhinTuraev.surgeryFactor k θ D σ m * s) =
      (D / gaussSum k θ (-1)) ^ (n - σ) * (D ^ (-(m : ℤ) - 1) * s) := fun σ m s => by
    rw [ReshetikhinTuraev.anomalyFactor, ReshetikhinTuraev.surgeryFactor,
      zpow_sub₀ (div_ne_zero hD0 hG), div_zpow D _ σ,
      show (-σ - (m : ℤ) - 1) = -σ + (-(m : ℤ) - 1) by ring, zpow_add₀ hD0, zpow_neg]
    field_simp
  rw [hQ, ← halg, ← hsum]
  refine congrArg (ReshetikhinTuraev.anomalyFactor k θ D n * ·) ?_
  rw [show ReshetikhinTuraev.anomalyFactor k θ D 0 = 1 from zpow_zero _, one_mul] at hz
  convert hz using 5
  simp [DefectTQFT.linkSignature]

end ShortProofs.SurgeryHQFT

end
