/-
Every class of framed tangles is the class of the tangles of a drawn expression without coupons.
-/
import Canon.Lemmas.RibbonGraph.Surface.DiscWords.Generators
import Canon.Lemmas.RibbonGraph.EvalLaws.TwistClass
import Canon.Lemmas.RibbonDiagram.SplitFigure
import Canon.Lemmas.Tangle.Ribbon.Generation
import Canon.Lemmas.Tangle.Ribbon.Twist

/-!
# Every class of framed tangles is drawn

Fix a colour `V`. A class of framed tangles between sign words is drawn between two rows of `V`
with these signs if some expression in elementary graphs without coupons is drawn by a diagram
whose tangles are in the class. The crossing with the first strand in front, the full twist of a
strand directed upwards and one cup and one cap are drawn by the elementary graphs; the classes
that are drawn are closed under stacking and juxtaposition, the other cup and the other cap are
composites of these, and the opposite crossing is the rotated crossing. So every class is drawn.

* `RibbonDiagramB.Draws`: an expression between two rows draws a class of framed tangles.
* `RibbonDiagramB.IsRealised`: a class is drawn between all rows of a colour with its signs.
* `RibbonDiagramB.isRealised`: every class of framed tangles is realised.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB TangleB

universe v u

noncomputable section

namespace RibbonDiagramB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Some expression from the row `X` to the row `Y` is drawn by a diagram without coupons whose
tangles are members of the class `f`. -/
def Draws (X Y : FreeMonoidalCategory (C × Bool)) {v w : List Bool} (f : FramedHom v w) : Prop :=
  ∃ (D : RibbonDiagramB C X Y) (E : Diagram (boundary X) (boundary Y)), E.figure = D.figure ∧
    E.graph.coupons = 0 ∧ ∃ (n c : ℕ) (S : FramedTangleB n c), E.IsTangle S ∧ f.IsClassOf S

variable {X Y Z X' Y' : FreeMonoidalCategory (C × Bool)} {u v w z : List Bool}

/-- A drawn class goes from the word of the bottom row to the word of the top row. -/
theorem Draws.signs {f : FramedHom v w} (h : Draws X Y f) :
    v = (boundary X).signs ∧ w = (boundary Y).signs := by
  obtain ⟨D, E, -, h0, n, c, S, hS, hf⟩ := h
  obtain ⟨hends, -⟩ := hf
  have h' := hS.hasEnds h0 (isCentred_boundary X) (isCentred_boundary Y)
  exact ⟨hends.1.symm.trans h'.1, hends.2.symm.trans h'.2⟩

/-- Parallel strands are drawn between rows with the same entries. -/
theorem draws_strands (h : ends X = ends Y) (hv : (ends X).map Prod.snd = v) :
    Draws X Y (FramedHom.strands v) := by
  obtain ⟨s⟩ := nonempty_hom_of_ends_eq h
  obtain ⟨E, hE⟩ := isDrawn_struct (C := C) s
  obtain ⟨h0, n, c, S, hS, hcl⟩ := isClassOf_strands_struct hE
  obtain rfl : v = (boundary X).signs := hv.symm.trans (signs_boundary X).symm
  exact ⟨_, E, hE, h0, n, c, S, hS, hcl⟩

/-- A composite of drawn classes is drawn. -/
theorem Draws.comp {f : FramedHom u v} {g : FramedHom v w} (hf : Draws X Y f)
    (hg : Draws Y Z g) : Draws X Z (FramedHom.comp f g) := by
  obtain ⟨rfl, rfl⟩ := hf.signs
  obtain ⟨-, rfl⟩ := hg.signs
  obtain ⟨D, E, hE, h0, n, c, S, hS, hfS⟩ := hf
  obtain ⟨D', E', hE', h0', n', c', S', hS', hgS⟩ := hg
  have hX := isCentred_boundary X
  have hY := isCentred_boundary Y
  have hZ := isCentred_boundary Z
  obtain rfl := hfS.eq (hS.isClassOf h0 hX hY)
  obtain rfl := hgS.eq (hS'.isClassOf h0' hY hZ)
  obtain ⟨H, hH⟩ := E.exists_isStack E'
  have hH0 := hH.coupons_eq_zero h0 h0'
  refine ⟨D.comp D', H, Prod.ext ?_ ?_, hH0, _, _, H.tangle hH0 hX hZ,
    H.isTangle_tangle hH0 hX hZ, ?_⟩
  · rw [hH.1, hE, hE']
    rfl
  · rw [hH.2, hE, hE']
    rfl
  · rw [← (FramedHom.isComp_iff _ _ _).1 (hH.isComp_tangleClass h0 h0' hH0 hX hY hZ)]
    exact (H.isTangle_tangle hH0 hX hZ).isClassOf hH0 hX hZ

/-- A juxtaposition of drawn classes is drawn. -/
theorem Draws.tensor {f : FramedHom u v} {g : FramedHom w z} (hf : Draws X Y f)
    (hg : Draws X' Y' g) : Draws (X.tensor X') (Y.tensor Y') (FramedHom.tensor f g) := by
  obtain ⟨rfl, rfl⟩ := hf.signs
  obtain ⟨rfl, rfl⟩ := hg.signs
  obtain ⟨D, E, hE, h0, n, c, S, hS, hfS⟩ := hf
  obtain ⟨D', E', hE', h0', n', c', S', hS', hgS⟩ := hg
  have hX := isCentred_boundary X
  have hY := isCentred_boundary Y
  have hX' := isCentred_boundary X'
  have hY' := isCentred_boundary Y'
  obtain rfl := hfS.eq (hS.isClassOf h0 hX hY)
  obtain rfl := hgS.eq (hS'.isClassOf h0' hX' hY')
  obtain ⟨H, hH⟩ := E.exists_isTensor E'
  have hH0 := hH.coupons_eq_zero h0 h0'
  have key : ∀ {x y : List Bool} (h : FramedHom x y),
      x = (boundary X).signs ++ (boundary X').signs →
      y = (boundary Y).signs ++ (boundary Y').signs →
      (E.tangleClass h0 hX hY).IsTensor (E'.tangleClass h0' hX' hY') h →
      ∀ {a b : ℕ} {U : FramedTangleB a b}, h.IsClassOf U →
      (FramedHom.tensor (E.tangleClass h0 hX hY) (E'.tangleClass h0' hX' hY')).IsClassOf U := by
    rintro x y h rfl rfl hT a b U hU
    rwa [← (FramedHom.isTensor_iff _ _ _).1 hT]
  have happ : ∀ A B : FreeMonoidalCategory (C × Bool), ((boundary A).tensor (boundary B)).signs =
      (boundary A).signs ++ (boundary B).signs := fun A B => by
    show (boundary (A.tensor B)).signs = _
    rw [signs_boundary, signs_boundary, signs_boundary, ends, List.map_append]
  refine ⟨D.tensor D', H, ?_, hH0, _, _, H.tangle hH0 (hX.tensor hX') (hY.tensor hY'),
    H.isTangle_tangle hH0 _ _, key _ (happ X X') (happ Y Y')
      (hH.isTensor_tangleClass h0 h0' hH0 hX hY hX' hY')
      ((H.isTangle_tangle hH0 _ _).isClassOf hH0 _ _)⟩
  refine (show H.figure = _ from hH).trans ?_
  rw [hE, hE']
  rfl

/-- The class `f` is drawn between all rows of the colour `V` with the signs of `f`. -/
def IsRealised (V : C) {v w : List Bool} (f : FramedHom v w) : Prop :=
  ∀ X Y : FreeMonoidalCategory (C × Bool),
    ends X = v.map (Prod.mk V) → ends Y = w.map (Prod.mk V) → Draws X Y f

variable {V : C}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The signs of a list of one colour. -/
theorem map_snd_map_mk (v : List Bool) : (v.map (Prod.mk V)).map Prod.snd = v := by
  simp

/-- The class of parallel strands is realised. -/
theorem isRealised_strands (v : List Bool) : IsRealised V (FramedHom.strands v) :=
  fun _ _ hX hY => draws_strands (hX.trans hY.symm) (by rw [hX, map_snd_map_mk])

/-- A class that agrees with the class of parallel strands on one word is realised. -/
theorem isRealised_of_heq {f : FramedHom v w} (hvw : v = w) (h : HEq f (FramedHom.strands v)) :
    IsRealised V f := by
  subst hvw
  rw [eq_of_heq h]
  exact isRealised_strands v

/-- The classes of associators and unitors are realised. -/
theorem isRealised_real_coherence (u v w : RibbonCat) :
    IsRealised V (FramedHom.stacking.real (α_ u v w).hom) ∧
    IsRealised V (FramedHom.stacking.real (α_ u v w).inv) ∧
    IsRealised V (FramedHom.stacking.real (λ_ u).hom) ∧
    IsRealised V (FramedHom.stacking.real (ρ_ u).inv) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show IsRealised V (FramedHom.stacking.eval (α_ u.as v.as w.as).hom)
    exact isRealised_of_heq (List.append_assoc _ _ _) (FramedHom.stacking.model.eval_ofEq _)
  · show IsRealised V (FramedHom.stacking.eval (α_ u.as v.as w.as).inv)
    exact isRealised_of_heq (List.append_assoc _ _ _).symm (FramedHom.stacking.model.eval_ofEq _)
  · show IsRealised V (FramedHom.stacking.eval (λ_ u.as).hom)
    exact isRealised_of_heq rfl (FramedHom.stacking.model.eval_ofEq _)
  · show IsRealised V (FramedHom.stacking.eval (ρ_ u.as).inv)
    exact isRealised_of_heq (List.append_nil _).symm (FramedHom.stacking.model.eval_ofEq _)

/-- A class drawn between one pair of rows of one colour is realised. -/
theorem Draws.isRealised {f : FramedHom v w} (h : Draws X Y f) (hX : ends X = v.map (Prod.mk V))
    (hY : ends Y = w.map (Prod.mk V)) : IsRealised V f := fun X₁ Y₁ hX₁ hY₁ => by
  have h' := ((draws_strands (v := v) (hX₁.trans hX.symm) (by rw [hX₁, map_snd_map_mk])).comp
    h).comp (draws_strands (v := w) (hY.trans hY₁.symm) (by rw [hY, map_snd_map_mk]))
  rwa [FramedHom.strands_comp, FramedHom.comp_strands] at h'

/-- A composite of realised classes is realised. -/
theorem IsRealised.comp {f : FramedHom u v} {g : FramedHom v w} (hf : IsRealised V f)
    (hg : IsRealised V g) : IsRealised V (FramedHom.comp f g) := fun X Z hX hZ =>
  (hf X (listRow (v.map (Prod.mk V))) hX (ends_listRow _)).comp
    (hg _ Z (ends_listRow _) hZ)

/-- A juxtaposition of realised classes is realised. -/
theorem IsRealised.tensor {f : FramedHom u v} {g : FramedHom w z} (hf : IsRealised V f)
    (hg : IsRealised V g) : IsRealised V (FramedHom.tensor f g) :=
  ((hf (listRow (u.map (Prod.mk V))) (listRow (v.map (Prod.mk V))) (ends_listRow _)
      (ends_listRow _)).tensor
    (hg (listRow (w.map (Prod.mk V))) (listRow (z.map (Prod.mk V))) (ends_listRow _)
      (ends_listRow _))).isRealised
    (by simp only [ends, ends_listRow, List.map_append])
    (by simp only [ends, ends_listRow, List.map_append])

/-- The crossing in which the strand from the bottom left is in front is realised. -/
theorem isRealised_crossing_true (s t : Bool) :
    IsRealised V (FramedHom.crossing true s t) := by
  obtain ⟨E, hE⟩ :=
    isDrawn_crossing (FreeMonoidalCategory.of (V, s)) (FreeMonoidalCategory.of (V, t))
  have h0 : E.graph.coupons = 0 := Diagram.coupons_eq_zero_of_figure_eq_braidFigure hE
  have hA := isCentred_boundary
    ((FreeMonoidalCategory.of (V, s)).tensor (FreeMonoidalCategory.of (V, t)))
  have hB := isCentred_boundary
    ((FreeMonoidalCategory.of (V, t)).tensor (FreeMonoidalCategory.of (V, s)))
  have hcl := Diagram.isClassOf_crossing_of_figure_eq_braidFigure (E := E) rfl rfl hE h0 hA hB
  have hS := E.isTangle_tangle h0 hA hB
  have hS' := hS.isClassOf h0 hA hB
  refine Draws.isRealised (X := (FreeMonoidalCategory.of (V, s)).tensor
    (FreeMonoidalCategory.of (V, t))) (Y := (FreeMonoidalCategory.of (V, t)).tensor
    (FreeMonoidalCategory.of (V, s))) ?_ rfl rfl
  obtain ⟨S, hSe, hSc⟩ : ∃ S : FramedTangleB _ _, E.IsTangle S ∧
      (E.tangleClass h0 hA hB).IsClassOf S := ⟨_, hS, hS'⟩
  obtain ⟨h₁, h₂⟩ := hSc.components hcl
  revert S
  rw [h₁, h₂]
  intro S hSe hSc
  exact ⟨_, E, hE, h0, _, _, S, hSe, (FramedHom.isClassOf_mk _ _).of_freeEndIsotopic
    (hcl.freeEndIsotopic hSc)⟩

/-- The full turn of the framing of a strand directed upwards is realised. -/
theorem isRealised_twist : IsRealised V FramedHom.twist := by
  obtain ⟨E, hE⟩ := isDrawn_twist (FreeMonoidalCategory.of (V, true))
  have h0 : E.graph.coupons = 0 := by
    rw [Diagram.coupons_eq_zero_iff_figure, hE]
    exact Boundary.tubeFigure_snd _ _
  have hA := isCentred_boundary (FreeMonoidalCategory.of (V, true))
  have hS := E.isTangle_tangle h0 hA hA
  have hcl := hS.isClassOf_twistApp FramedHom.stacking rfl hE
  rw [RibbonCat.twistApp_pt, FramedHom.Stacking.real_twistPt] at hcl
  exact Draws.isRealised ⟨_, E, hE, h0, _, _, _, hS, hcl⟩ rfl rfl

/-- The cup of sign `true` is realised. -/
theorem isRealised_cup_true : IsRealised V (FramedHom.cup true) := by
  obtain ⟨E, hE⟩ := isDrawn_cup V
  have h0 : E.graph.coupons = 0 := by
    rw [Diagram.coupons_eq_zero_iff_figure, hE]
    simp [figure, Boundary.arcsFigure, arcFigure, point]
  obtain ⟨S, hS, hcl⟩ := isTangle_cup hE
  exact Draws.isRealised ⟨_, E, hE, h0, _, _, S, hS, hcl⟩ rfl rfl

/-- The cap of sign `true` is realised. -/
theorem isRealised_cap_true : IsRealised V (FramedHom.cap true) := by
  obtain ⟨E, hE⟩ := isDrawn_cap V
  have h0 : E.graph.coupons = 0 := by
    rw [Diagram.coupons_eq_zero_iff_figure, hE]
    simp [figure, Boundary.arcsFigure, arcFigure, point]
  obtain ⟨S, hS, hcl⟩ := isTangle_cap hE
  exact Draws.isRealised ⟨_, E, hE, h0, _, _, S, hS, hcl⟩ rfl rfl

/-- Every cup is realised. -/
theorem isRealised_cup : ∀ s : Bool, IsRealised V (FramedHom.cup s)
  | true => isRealised_cup_true
  | false => by
    have h : FramedHom.stacking.real (RibbonCat.cup' true) = FramedHom.cup false :=
      FramedHom.stacking.eval_cup' true
    rw [← h, RibbonCat.cup'_eq, FramedHom.Stacking.real_comp, FramedHom.Stacking.real_comp,
      FramedHom.Stacking.real_whiskerRight, RibbonCat.braiding_pt_pt,
      FramedHom.Stacking.real_X_hom, FramedHom.Stacking.real_cup,
      FramedHom.Stacking.real_twistPt]
    exact isRealised_cup_true.comp
      ((isRealised_twist.tensor (isRealised_strands _)).comp (isRealised_crossing_true _ _))

/-- Every cap is realised. -/
theorem isRealised_cap : ∀ s : Bool, IsRealised V (FramedHom.cap s)
  | true => isRealised_cap_true
  | false => by
    have h : FramedHom.stacking.real (RibbonCat.cap' true) = FramedHom.cap false :=
      FramedHom.stacking.eval_cap' true
    rw [← h, RibbonCat.cap'_eq, FramedHom.Stacking.real_comp, FramedHom.Stacking.real_comp,
      FramedHom.Stacking.real_whiskerRight, RibbonCat.braiding_pt_pt,
      FramedHom.Stacking.real_X_hom, FramedHom.Stacking.real_cap,
      FramedHom.Stacking.real_twistPt]
    exact (isRealised_twist.tensor (isRealised_strands _)).comp
      ((isRealised_crossing_true _ _).comp isRealised_cap_true)

/-- In a braided category, the inverse of the braiding of `a` and `b` is the braiding of `a`
and the dual of `b`, bent round by the unit and the counit of the duality. -/
private theorem braiding_inv_eq_bend {D : Type*} [Category D] [MonoidalCategory D]
    [BraidedCategory D] (a b b' : D) [ExactPairing b' b] :
    (β_ a b).inv = b ◁ ((ρ_ a).inv ≫ a ◁ η_ b' b ≫ (α_ a b' b).inv ≫ (β_ a b').hom ▷ b ≫
        (α_ b' a b).hom) ≫ (α_ b b' (a ⊗ b)).inv ≫ ε_ b' b ▷ (a ⊗ b) ≫ (λ_ (a ⊗ b)).hom := by
  have h := BraidedCategory.braiding_naturality_right a (η_ b' b)
  rw [BraidedCategory.braiding_tensor_right_hom, braiding_tensorUnit_right] at h
  have h' : (ρ_ a).inv ≫ a ◁ η_ b' b ≫ (α_ a b' b).inv ≫ (β_ a b').hom ▷ b ≫ (α_ b' a b).hom =
      (λ_ a).inv ≫ η_ b' b ▷ a ≫ (α_ b' b a).hom ≫ b' ◁ (β_ a b).inv := by
    rw [← cancel_mono (b' ◁ (β_ a b).hom), ← cancel_mono (α_ b' b a).inv]
    simp only [Category.assoc, ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id,
      Category.id_comp, Iso.hom_inv_id, Category.comp_id]
    rw [h]
    simp
  rw [h']
  simp only [whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]
  have key : b ◁ (λ_ a).inv ≫ b ◁ η_ b' b ▷ a ≫ b ◁ (α_ b' b a).hom ≫
      (α_ b b' (b ⊗ a)).inv ≫ ε_ b' b ▷ (b ⊗ a) ≫ (λ_ (b ⊗ a)).hom = 𝟙 (b ⊗ a) :=
    calc
      _ = ((ρ_ b).inv ≫ (b ◁ η_ b' b ≫ (α_ b b' b).inv ≫ ε_ b' b ▷ b) ≫ (λ_ b).hom) ▷ a := by
        monoidal
      _ = 𝟙 _ := by
        rw [ExactPairing.coevaluation_evaluation]
        simp
  rw [reassoc_of% key]

/-- The crossing in which the strand from the bottom left is behind is realised. -/
theorem isRealised_crossing_false (s t : Bool) : IsRealised V (FramedHom.crossing false s t) := by
  let _ := RibbonCat.pairing' s
  have h := braiding_inv_eq_bend (RibbonCat.pt t) (RibbonCat.pt s) (RibbonCat.pt (!s))
  rw [RibbonCat.braiding_pt_pt, RibbonCat.braiding_pt_pt] at h
  rw [← FramedHom.Stacking.real_X_inv FramedHom.stacking t s, h]
  simp only [FramedHom.Stacking.real_comp, FramedHom.Stacking.real_whiskerLeft,
    FramedHom.Stacking.real_whiskerRight, FramedHom.Stacking.real_X_hom]
  have hη : FramedHom.stacking.real (η_ (RibbonCat.pt (!s)) (RibbonCat.pt s)) =
      FramedHom.cup' s := FramedHom.stacking.eval_cup' s
  have hε : FramedHom.stacking.real (ε_ (RibbonCat.pt (!s)) (RibbonCat.pt s)) =
      FramedHom.cap' s := FramedHom.stacking.eval_cap' s
  rw [hη, hε]
  have hcup : IsRealised V (FramedHom.cup' s) := by cases s <;> exact isRealised_cup _
  have hcap : IsRealised V (FramedHom.cap' s) := by cases s <;> exact isRealised_cap _
  refine IsRealised.comp (IsRealised.tensor (isRealised_strands _) (IsRealised.comp ?_
    (IsRealised.comp (IsRealised.tensor (isRealised_strands _) hcup) (IsRealised.comp ?_
      (IsRealised.comp (IsRealised.tensor (isRealised_crossing_true _ _) (isRealised_strands _))
        ?_))))) (IsRealised.comp ?_ (IsRealised.comp (IsRealised.tensor hcap (isRealised_strands _))
          ?_))
  exacts [(isRealised_real_coherence _ (RibbonCat.pt t) (RibbonCat.pt t)).2.2.2,
    (isRealised_real_coherence _ _ _).2.1, (isRealised_real_coherence _ _ _).1,
    (isRealised_real_coherence _ _ _).2.1,
    (isRealised_real_coherence _ (RibbonCat.pt t) (RibbonCat.pt t)).2.2.1]

/-- **Every class of framed tangles is drawn.** -/
theorem isRealised {v w : List Bool} (f : FramedHom v w) : IsRealised V f := by
  have h := FramedHom.isGenerated f
  induction h with
  | strands v => exact isRealised_strands v
  | crossing p s t =>
    cases p
    · exact isRealised_crossing_false s t
    · exact isRealised_crossing_true s t
  | cup s => exact isRealised_cup s
  | cap s => exact isRealised_cap s
  | comp _ _ hf hg => exact hf.comp hg
  | tensor _ _ hf hg => exact hf.tensor hg

end RibbonDiagramB

end
