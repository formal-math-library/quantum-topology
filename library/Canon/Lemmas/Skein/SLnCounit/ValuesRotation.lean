/-
A coupon of a vertex with a leg swept round over its top.
-/
import Canon.Lemmas.Skein.SLnCounit.ValuesTurn

/-!
# Rotating the legs of a vertex

A coupon of a vertex stands over the ends of its legs on the bottom face.  When the first leg is
led round over the top of the coupon to the last place of its base, by a turn below, the coupon
beside a strand and a turn above, the value of the drawing does not change.

## Main definitions

* `Skein.SLnCounit.straightFirst`, `Skein.SLnCounit.sweptFirstFigure`: the first leg swept.

## Main results

* `Skein.SLnCounit.presentedVal_sweptFirst`: the values agree.
-/

open CategoryTheory MonoidalCategory RibbonGraphB RibbonDiagramB

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

/-- The figure of three layers, the lowest a juxtaposition. -/
theorem figure_eq_of_layers {V : Type u} [Category V] [MonoidalCategory V] [RightRigidCategory V]
    {A A' B B' P Q : Boundary V} {F : Diagram A B} {G : Diagram A' B'}
    {L : Diagram (A.tensor A') (B.tensor B')} {C : Diagram (B.tensor B') P} {D : Diagram P Q}
    {T : Diagram (B.tensor B') Q} {E : Diagram (A.tensor A') Q} (hL : F.IsTensor G L)
    (hT : C.IsStack D T) (hE : L.IsStack T E) {f g c d : Figure V} (hF : F.figure = f)
    (hG : G.figure = g) (hC : C.figure = c) (hD : D.figure = d) :
    E.figure = (f.map (Block.tube fun _ => Block.lHalf) ⊔
        g.map (Block.tube fun _ => Block.rHalf)).map (squeeze false) ⊔
      (c.map (squeeze false) ⊔ d.map (squeeze true)).map (squeeze true) := by
  subst hF hG hC hD
  have hT' : T.figure = C.figure.map (squeeze false) ⊔ D.figure.map (squeeze true) :=
    Prod.ext hT.1 hT.2
  rw [← hT', ← hL]
  exact Prod.ext hE.1 hE.2

variable {R : Type u} [CommRing R] {m : ℕ} (v : Rˣ) (k : Bool)

/-- The bottom face for sweeping the first leg: the row of legs, bracketed with the empty row on
its right. -/
def firstRow : FreeMonoidalCategory (VectorCat R (m + 1) v × Bool) :=
  (rowW v k (m + 1)).tensor FreeMonoidalCategory.unit

/-- The coupon of a vertex over its straight legs. -/
def straightFirst :
    RibbonDiagramB (VectorCat R (m + 1) v) (firstRow v k) FreeMonoidalCategory.unit :=
  RibbonDiagramB.coupon (firstRow v k) FreeMonoidalCategory.unit
    (rowHom v ((ρ_ (obj (rowW v k (m + 1)))) ≪≫ rowGenIso v k (m + 1)))

/-- The rebracketing that sets the first leg and the dangling strand apart. -/
def firstShift :
    (rowW (R := R) (n := m + 1) v k (m + 1)).tensor (turnRow v k) ⟶
      (letterW v k).tensor (((rowW v k m).tensor (letterW v k)).tensor (letterW v (!k))) :=
  (α_ (letterW v k) (rowW v k m) (turnRow v k)).hom ≫
    (𝟙 (letterW v k) ⊗ₘ (α_ (rowW v k m) (letterW v k) (letterW v (!k))).inv)

/-- The coupon between the swept leg and the strand that continues it. -/
def sweptFirstMiddle : RibbonDiagramB (VectorCat R (m + 1) v)
    ((rowW v k (m + 1)).tensor (turnRow v k)) (turnRow v k) :=
  ((RibbonDiagramB.struct (firstShift v k)).comp
    ((RibbonDiagramB.id (letterW v k)).tensor
      ((RibbonDiagramB.coupon ((rowW v k m).tensor (letterW v k)) FreeMonoidalCategory.unit
        (rowHom v (snocGenIso v k m))).tensor (RibbonDiagramB.id (letterW v (!k)))))).comp
    (RibbonDiagramB.struct (𝟙 (letterW v k) ⊗ₘ (λ_ (letterW v (!k))).hom))

/-- The drawing with the first leg swept over the top of the coupon: a turn beside the row, the
coupon beside the strands and a turn on top. -/
def sweptFirstFigure : Figure (VectorCat R (m + 1) v) :=
  ((boundary (rowW v k (m + 1))).cylinder.map (Block.tube fun _ => Block.lHalf) ⊔
      (turnFigure v true k).map (Block.tube fun _ => Block.rHalf)).map (squeeze false) ⊔
    ((sweptFirstMiddle v k).figure.map (squeeze false) ⊔
      (turnFigure v false k).map (squeeze true)).map (squeeze true)

/-- A rebracketing of rows has the states of the two sides in one order. -/
theorem Preserves.project_tensorHom
    {C₁ C₂ D₁ D₂ : FreeMonoidalCategory (VectorCat R (m + 1) v × Bool)}
    {s : C₁ ⟶ C₂} {t : D₁ ⟶ D₂}
    (hs : Preserves (v := v) ((FreeMonoidalCategory.project RibbonDiagramB.signedObj).map s))
    (ht : Preserves (v := v) ((FreeMonoidalCategory.project RibbonDiagramB.signedObj).map t)) :
    Preserves (v := v)
      ((FreeMonoidalCategory.project RibbonDiagramB.signedObj).map (s ⊗ₘ t)) := by
  rw [project_map_tensorHom]
  exact hs.tensorHom ht

/-- A composite of rebracketings of rows keeps the states. -/
theorem Preserves.project_comp {C₁ C₂ C₃ : FreeMonoidalCategory (VectorCat R (m + 1) v × Bool)}
    {s : C₁ ⟶ C₂} {t : C₂ ⟶ C₃}
    (hs : Preserves (v := v) ((FreeMonoidalCategory.project RibbonDiagramB.signedObj).map s))
    (ht : Preserves (v := v) ((FreeMonoidalCategory.project RibbonDiagramB.signedObj).map t)) :
    Preserves (v := v) ((FreeMonoidalCategory.project RibbonDiagramB.signedObj).map (s ≫ t)) := by
  rw [Functor.map_comp]
  exact hs.comp ht

/-- The identity of a row keeps the states. -/
theorem Preserves.project_id (C₁ : FreeMonoidalCategory (VectorCat R (m + 1) v × Bool)) :
    Preserves (v := v) ((FreeMonoidalCategory.project RibbonDiagramB.signedObj).map (𝟙 C₁)) := by
  rw [CategoryTheory.Functor.map_id]
  exact Preserves.id _

/-- The rebracketings for the first leg keep the states. -/
theorem Preserves.firstShift : Preserves (v := v)
    ((FreeMonoidalCategory.project RibbonDiagramB.signedObj).map
      (Skein.SLnCounit.firstShift (R := R) (m := m) v k)) :=
  Preserves.project_comp v (Preserves.associator _ _ _)
    (Preserves.project_tensorHom v (Preserves.project_id v _)
      (Preserves.inv (Preserves.associator _ _ _)))

/-- The drawing with the first leg swept exists. -/
theorem exists_sweptFirst :
    ∃ E : Diagram (boundary (firstRow (R := R) (m := m) v k))
        (boundary FreeMonoidalCategory.unit), E.figure = sweptFirstFigure v k := by
  obtain ⟨V₀, hV⟩ := (boundary (rowW (R := R) (n := m + 1) v k (m + 1))).exists_isVertical
  obtain ⟨U, hU, -⟩ := exists_turnUp (R := R) (n := m + 1) v k
  obtain ⟨C, hC⟩ := RibbonDiagramB.isDrawn (sweptFirstMiddle (R := R) (m := m) v k)
  obtain ⟨D, hD, -⟩ := exists_turnDown (R := R) (n := m + 1) v k
  obtain ⟨L, hL⟩ := V₀.exists_isTensor U
  obtain ⟨T, hT⟩ := C.exists_isStack D
  obtain ⟨E, hE⟩ := L.exists_isStack T
  exact ⟨E, figure_eq_of_layers hL hT hE hV hU hC hD⟩

/-- A middle layer between a strand and a strand: the coupon of the vertex between identities. -/
theorem entry_id_tensorHom_vertex {W W' X : VectorCat R (m + 1) v}
    (hW : strandCount W.word = 1) (hW' : strandCount W'.word = 1) {e : X ≅ ⟨genPow (!k) (m + 1)⟩}
    (he : Preserves e.hom) (g : Fin (m + 1) → Fin (m + 1)) (x y e₁ e₂ : Fin (m + 1)) :
    entry (𝟙 W ⊗ₘ (rowHom v e ⊗ₘ 𝟙 W')) ([x] ++ (List.ofFn g ++ [y])) ([e₁] ++ ([] ++ [e₂])) =
      if x = e₁ ∧ y = e₂ then vertexOut v g else 0 := by
  have hX : (List.ofFn g).length = strandCount X.word := by
    rw [List.length_ofFn, he.1]
    exact (strandCount_genPow (!k) (m + 1)).symm
  rw [entry_tensorHom (a := [x]) (b := [e₁]) _ _ hW.symm hW.symm,
    entry_tensorHom (rowHom v e) (𝟙 W') hX rfl, entry_rowHom v he, entry_id, entry_id]
  by_cases hx : x = e₁ <;> by_cases hy : y = e₂ <;> simp [hx, hy, hW, hW']

/-- Juxtaposition with vertical ribbons on the left and a turn on the right. -/
theorem entry_layers {A P : FreeMonoidalCategory (VectorCat R (m + 1) v × Bool)} {T : Bool}
    {V₀ : Diagram (boundary A) (boundary A)} (hV : V₀.IsVertical)
    {U : Diagram (boundary FreeMonoidalCategory.unit) (boundary (turnRow v T))}
    {L : Diagram ((boundary A).tensor (boundary FreeMonoidalCategory.unit))
      ((boundary A).tensor (boundary (turnRow v T)))} (hL : V₀.IsTensor U L)
    {C : Diagram (boundary (A.tensor (turnRow v T))) (boundary (turnRow v T))}
    {D : Diagram (boundary (turnRow v T)) (boundary P)}
    {M : Diagram (boundary (A.tensor (turnRow v T))) (boundary P)} (hM : C.IsStack D M)
    {E : Diagram (boundary (A.tensor FreeMonoidalCategory.unit)) (boundary P)}
    (hE : L.IsStack M E) {a : List (Fin (m + 1))}
    (ha : a.length = strandCount (obj A).word) :
    entry (E.presentedVal (VectorCat.isRibbon_twist v) (isCentred_boundary _)
        (isCentred_boundary _)) a [] =
      ∑ c, ∑ d, entry (U.presentedVal (VectorCat.isRibbon_twist v) (isCentred_boundary _)
          (isCentred_boundary _)) [] [c, d] *
        ∑ e, ∑ f, entry (C.presentedVal (VectorCat.isRibbon_twist v) (isCentred_boundary _)
            (isCentred_boundary _)) (a ++ [c, d]) [e, f] *
          entry (D.presentedVal (VectorCat.isRibbon_twist v) (isCentred_boundary _)
            (isCentred_boundary _)) [e, f] [] := by
  have h2 : strandCount (obj (turnRow (R := R) (n := m + 1) v T)).word = 2 :=
    congrArg₂ (· + ·) (strandCount_letterW v T) (strandCount_letterW v (!T))
  have ha' : a.length = strandCount (boundary A).evalObj.word :=
    ha.trans (strandCount_boundary A).symm
  have hθ := VectorCat.isRibbon_twist (R := R) (n := m + 1) v
  have hc := fun X : FreeMonoidalCategory (VectorCat R (m + 1) v × Bool) => isCentred_boundary X
  have hval : E.presentedVal hθ (hc _) (hc _) =
      (Boundary.evalObjTensor (boundary A) (boundary FreeMonoidalCategory.unit)).inv ≫
        (boundary A).evalObj ◁ U.presentedVal hθ (hc _) (hc _) ≫
          (Boundary.evalObjTensor (boundary A) (boundary (turnRow v T))).hom ≫
            C.presentedVal hθ (hc _) (hc _) ≫ D.presentedVal hθ (hc _) (hc _) := by
    refine
      (Diagram.IsStack.presentedVal_eq hθ (hc _) (hc (A.tensor (turnRow v T))) (hc P) hE).trans ?_
    refine (congrArg₂ (· ≫ ·) (hL.presentedVal_eq R hθ (hc A) (hc A) (hc _) (hc _))
      (Diagram.IsStack.presentedVal_eq hθ (hc _) (hc (turnRow v T)) (hc P) hM)).trans ?_
    rw [(isCentredEvaluation_presentedVal hθ).vertical (hc A) hV, id_tensorHom]
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))
  conv_lhs => rw [← List.append_nil a]
  refine (congrArg (fun f => entry f (a ++ []) []) hval).trans ?_
  refine ((Preserves.inv (Preserves.evalObjTensor _ _)).entry_comp_left _ _ _).trans ?_
  refine (entry_whiskerLeft_comp _ _ ha' _ _).trans ?_
  refine (sum_stateList_two ((strandCount_boundary _).trans h2) fun l =>
    entry _ [] l * entry _ (a ++ l) []).trans ?_
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => congrArg _ ?_
  refine ((Preserves.evalObjTensor _ _).entry_comp_left _ _ _).trans ?_
  exact (entry_comp _ _ _ _).trans (sum_stateList_two ((strandCount_boundary _).trans h2) fun l =>
    entry _ (a ++ [c, d]) l * entry _ l [])

/-- The entries of the middle layer of a sweep of the first leg. -/
theorem entry_sweptFirstMiddle (x : Fin (m + 1)) (w : Fin m → Fin (m + 1))
    (c d e f : Fin (m + 1)) :
    entry (eval (VectorCat.twist R (m + 1) v) (sweptFirstMiddle v k))
        (List.ofFn (Fin.cons x w : Fin (m + 1) → Fin (m + 1)) ++ [c, d]) [e, f] =
      if x = e ∧ d = f then vertexOut v (Fin.snoc w c : Fin (m + 1) → Fin (m + 1)) else 0 := by
  show entry (((FreeMonoidalCategory.project RibbonDiagramB.signedObj).map (firstShift v k) ≫
      (𝟙 (obj (letterW v k)) ⊗ₘ
        (rowHom v (snocGenIso v k m) ⊗ₘ 𝟙 (obj (letterW v (!k)))))) ≫
      (FreeMonoidalCategory.project RibbonDiagramB.signedObj).map
        (𝟙 (letterW v k) ⊗ₘ (λ_ (letterW v (!k))).hom)) _ _ = _
  have h : Preserves (v := v) ((FreeMonoidalCategory.project RibbonDiagramB.signedObj).map
      (λ_ (letterW (R := R) (n := m + 1) v (!k))).hom) := by
    rw [project_map_leftUnitor_hom]
    exact Preserves.leftUnitor _
  refine ((Preserves.project_tensorHom v (Preserves.project_id v (letterW v k))
    h).entry_comp_right _ _ _).trans ?_
  refine ((Preserves.firstShift v k).entry_comp_left _ _ _).trans ?_
  rw [show List.ofFn (Fin.cons x w : Fin (m + 1) → Fin (m + 1)) ++ [c, d] =
      [x] ++ (List.ofFn (Fin.snoc w c : Fin (m + 1) → Fin (m + 1)) ++ [d]) by
    rw [List.ofFn_succ, List.ofFn_succ' (f := (Fin.snoc w c : Fin (m + 1) → Fin (m + 1)))]
    simp]
  exact entry_id_tensorHom_vertex v k (strandCount_letterW v k) (strandCount_letterW v (!k))
    (Preserves.snocGenIso v k m) _ x d e f

/-- A cup and a cap joined to a function of the letters of the cup. -/
theorem sum_cupMat_capMat_fst (x : Fin (m + 1)) (F : Fin (m + 1) → R) :
    ∑ c, ∑ d, cupMat v PUnit.unit (c, d) *
        ∑ e, ∑ f, (if x = e ∧ d = f then F c else 0) * capMat v (e, f) PUnit.unit =
      (loopWeight v x : R) * F x := by
  simp only [cupMat, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, capMat, mul_ite, mul_zero, Fin.rev_rev]
  rw [← wallConst_div_rev, Units.val_mul]
  ring

/-- The values of the straight coupons are the weights of the vertex. -/
theorem entry_straight {X : FreeMonoidalCategory (VectorCat R (m + 1) v × Bool)} {j : Bool}
    {e : obj X ≅ ⟨genPow (!j) (m + 1)⟩} (he : Preserves e.hom)
    {E : Diagram (boundary X) (boundary FreeMonoidalCategory.unit)}
    (hE : E.figure =
      (RibbonDiagramB.coupon X FreeMonoidalCategory.unit (rowHom v e)).figure)
    (g : Fin (m + 1) → Fin (m + 1)) :
    entry (E.presentedVal (VectorCat.isRibbon_twist v) (isCentred_boundary _)
      (isCentred_boundary _)) (List.ofFn g) [] = vertexOut v g := by
  have hv := hasValue_coupon (X := X) (Y := FreeMonoidalCategory.unit)
    (rowHom v e) (VectorCat.isRibbon_twist (R := R) (n := m + 1) v)
  exact (entry_presentedVal_of_hasValue hv hE _ _).trans (entry_rowHom v he g)

/-- Morphisms to the unit with the entries at all words of states are equal. -/
theorem hom_ext_sink {X Y : VectorCat R (m + 1) v} {f g : X ⟶ Y}
    (hX : strandCount X.word = m + 1) (hY : strandCount Y.word = 0)
    (h : ∀ w : Fin (m + 1) → Fin (m + 1), entry f (List.ofFn w) [] = entry g (List.ofFn w) []) :
    f = g := by
  refine hom_ext_entry fun a b => ?_
  by_cases ha : a.length = m + 1
  · by_cases hb : b.length = 0
    · obtain rfl := List.eq_nil_of_length_eq_zero hb
      have e : a = List.ofFn fun i : Fin (m + 1) => a[i.1]'(by omega) :=
        List.ext_getElem (ha.trans List.length_ofFn.symm) fun i _ _ => by rw [List.getElem_ofFn]
      rw [e]
      exact h _
    · rw [entry_eq_zero_right f a (hY.symm ▸ hb), entry_eq_zero_right g a (hY.symm ▸ hb)]
  · rw [entry_eq_zero_left f (hX.symm ▸ ha), entry_eq_zero_left g (hX.symm ▸ ha)]

/-- **The first leg of a vertex may be swept over the top of its coupon.** -/
theorem presentedVal_sweptFirst
    {E₀ E₁ : Diagram (boundary (firstRow (R := R) (m := m) v k))
      (boundary FreeMonoidalCategory.unit)}
    (h₀ : E₀.figure = (straightFirst v k).figure) (h₁ : E₁.figure = sweptFirstFigure v k) :
    E₀.presentedVal (VectorCat.isRibbon_twist v) (isCentred_boundary _) (isCentred_boundary _) =
      E₁.presentedVal (VectorCat.isRibbon_twist v) (isCentred_boundary _)
        (isCentred_boundary _) := by
  obtain ⟨V₀, hV⟩ := (boundary (rowW (R := R) (n := m + 1) v k (m + 1))).exists_isVertical
  obtain ⟨U, hU, hUv⟩ := exists_turnUp (R := R) (n := m + 1) v k
  obtain ⟨C, hC⟩ := RibbonDiagramB.isDrawn (sweptFirstMiddle (R := R) (m := m) v k)
  obtain ⟨D, hD, hDv⟩ := exists_turnDown (R := R) (n := m + 1) v k
  obtain ⟨L, hL⟩ := V₀.exists_isTensor U
  obtain ⟨M, hM⟩ := C.exists_isStack D
  obtain ⟨E, hE⟩ := L.exists_isStack M
  rw [Diagram.presentedVal_eq_of_figure_eq _ _ _
    (h₁.trans (figure_eq_of_layers hL hM hE hV hU hC hD).symm)]
  refine hom_ext_sink v (by rw [strandCount_boundary]; exact strandCount_rowW v k (m + 1))
    (by rw [strandCount_boundary]; rfl) fun g => ?_
  obtain ⟨x, w, rfl⟩ : ∃ x w, g = Fin.cons x w :=
    ⟨g 0, Fin.tail g, (Fin.cons_self_tail g).symm⟩
  rw [entry_straight v ((Preserves.rightUnitor _).comp (Preserves.rowGenIso v k (m + 1))) h₀]
  refine Eq.trans ?_ (entry_layers v hV hL hM hE
    (by rw [List.length_ofFn, strandCount_rowW])).symm
  have hev := isCentredEvaluation_presentedVal (VectorCat.isRibbon_twist (R := R) (n := m + 1) v)
  have hmid : HasValue (VectorCat.twist R (m + 1) v) (fun hA hB E => E.presentedVal
      (VectorCat.isRibbon_twist v) hA hB) (sweptFirstMiddle (R := R) (m := m) v k) :=
    HasValue.comp hev (HasValue.comp hev (hasValue_struct hev _)
      (HasValue.tensor hev R (hasValue_id hev _)
        (HasValue.tensor hev R (hasValue_coupon _ (VectorCat.isRibbon_twist v))
          (hasValue_id hev _)))) (hasValue_struct hev _)
  simp only [hUv, hDv, entry_presentedVal_of_hasValue hmid hC, entry_sweptFirstMiddle]
  rw [sum_cupMat_capMat_fst, vertexOut_cons]

end Skein.SLnCounit

end
