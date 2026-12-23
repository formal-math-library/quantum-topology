import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.LeeValue.Colour
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.ClosedPoints
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.MorsePieceEntries
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.Refinement
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.FilledPairing

/-!
# Colours forced across a map in one piece

A map in one piece of two cut diagrams has value zero between colourings of two states unless they
agree outside the piece. A canonical colouring changes at each crossing, so it is forced by its
colours outside a piece without free circles whose strands all reach the rim. Hence next to such a
piece the colouring at one end of the map forces the one at the other.

## Main definitions

* `Canon.BarNatan.Cut.spotPoint`: a point of the diagram at a point of the filling.

## Main results

* `Canon.BarNatan.Cut.colourEntry_map_ne_zero_iff`: when a value is not zero;
* `Canon.BarNatan.Cut.agree_outside_of_ne_zero`: a value that is not zero;
* `Canon.BarNatan.Cut.eq_of_agree_outside`: canonical colourings agreeing outside such a piece.
-/

noncomputable section

namespace Canon.BarNatan

open CategoryTheory Sum

/-- A renaming cylinder without ends has value zero unless it keeps colours. -/
theorem eq_comp_of_undottedColour_relabel_ne_zero {S T : Smoothing 0} (ε : S.Circle ≃ T.Circle)
    (hm : T.matching = S.matching) {x : S.Circle → Bool} {y : T.Circle → Bool}
    (h : undottedColour (X := ⟨S⟩) (Y := ⟨T⟩) x y Fin.elim0
      (UndottedCob.ofCobordism (k := ℤ) (Cobordism.relabel ε hm)
        (UndottedCob.isUndotted_relabel ε hm)) ≠ 0) : x = y ∘ ε := by
  classical
  rw [undottedColour_ofCobordism] at h
  refine funext fun C => by_contra fun hne => h (colourValue_eq_zero _ (p := ComponentData.map
    (atomMap (S := S) (T := T) id ε id) (Cobordism.cylinder C)) ?_ ?_)
  · rw [Cobordism.relabel_components]
    exact Multiset.mem_map_of_mem _
      (Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _ (Finset.mem_univ C))))
  · refine componentColourValue_eq_zero _ (a := inl C) (b := inr (inl (ε C))) ?_ ?_ hne
    · exact Finset.mem_image.2 ⟨inl C, Finset.mem_insert_self _ _, rfl⟩
    · exact Finset.mem_image.2
        ⟨inr (inl C), Finset.mem_insert_of_mem (Finset.mem_singleton_self _), rfl⟩

/-- A morphism between renamed smoothings has value zero unless it has a value between the renamed
colours. -/
theorem undottedColour_ne_zero_of_relabel {S S' T T' : Smoothing 0} (ε : S.Circle ≃ T.Circle)
    (hm : T.matching = S.matching) (ε' : S'.Circle ≃ T'.Circle) (hm' : T'.matching = S'.matching)
    (u : (⟨S⟩ : UndottedCob ℤ 0) ⟶ ⟨S'⟩) {x : T.Circle → Bool} {y : T'.Circle → Bool}
    (h : undottedColour (X := ⟨T⟩) (Y := ⟨T'⟩) x y Fin.elim0
      ((UndottedCob.relabelIso ε hm).inv ≫ u ≫ (UndottedCob.relabelIso ε' hm').hom) ≠ 0) :
    undottedColour (X := ⟨S⟩) (Y := ⟨S'⟩) (x ∘ ε) (y ∘ ε') Fin.elim0 u ≠ 0 := by
  rw [undottedColour_comp] at h
  obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hzx : z = x ∘ ε := by
    have := eq_comp_of_undottedColour_relabel_ne_zero ε.symm hm.symm (left_ne_zero_of_mul hz)
    funext C
    simp [this]
  subst hzx
  have h' := right_ne_zero_of_mul hz
  rw [undottedColour_comp] at h'
  obtain ⟨z', -, hz'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
  obtain rfl := eq_comp_of_undottedColour_relabel_ne_zero ε' hm' (right_ne_zero_of_mul hz')
  exact left_ne_zero_of_mul hz'

/-- Renaming circles with their colours keeps whether a value is zero. -/
theorem undottedColour_relabel_ne_zero_iff {S S' T T' : Smoothing 0} (ε : S.Circle ≃ T.Circle)
    (hm : T.matching = S.matching) (ε' : S'.Circle ≃ T'.Circle) (hm' : T'.matching = S'.matching)
    (u : (⟨S⟩ : UndottedCob ℤ 0) ⟶ ⟨S'⟩) {x : T.Circle → Bool} {y : T'.Circle → Bool} :
    undottedColour (X := ⟨T⟩) (Y := ⟨T'⟩) x y Fin.elim0
      ((UndottedCob.relabelIso ε hm).inv ≫ u ≫ (UndottedCob.relabelIso ε' hm').hom) ≠ 0 ↔
    undottedColour (X := ⟨S⟩) (Y := ⟨S'⟩) (x ∘ ε) (y ∘ ε') Fin.elim0 u ≠ 0 := by
  refine ⟨undottedColour_ne_zero_of_relabel ε hm ε' hm' u, fun h => ?_⟩
  have := undottedColour_ne_zero_of_relabel ε.symm hm.symm ε'.symm hm'.symm
    ((UndottedCob.relabelIso ε hm).inv ≫ u ≫ (UndottedCob.relabelIso ε' hm').hom)
    (x := x ∘ ε) (y := y ∘ ε') (ne_of_eq_of_ne (congrArg (undottedColour _ _ _) ?_) h)
  · simpa [Function.comp_assoc] using this
  · show (UndottedCob.relabelIso ε hm).hom ≫ ((UndottedCob.relabelIso ε hm).inv ≫ u ≫
      (UndottedCob.relabelIso ε' hm').hom) ≫ (UndottedCob.relabelIso ε' hm').inv = u
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

open UnorientedVirtualTangleDiagram VirtualTangleDiagram in
/-- The identity of an unchanged piece has value zero unless its components keep colours. -/
theorem colour_eq_of_homEntry_eqToHom_ne_zero {n : ℕ} {P Q : VirtualTangleDiagram n} (h : P = Q)
    (hP : P.IsPlanar) (hQ : Q.IsPlanar) (hb : P.bracket ℤ hP = Q.bracket ℤ hQ)
    (a : Σ s, ((P.bracket ℤ hP).X s).ι) (b : Σ s, ((Q.bracket ℤ hQ).X s).ι)
    {x : (stateSmoothing hP (summandState a)).Circle → Bool}
    {y : (stateSmoothing hQ (summandState b)).Circle → Bool} {e : Fin n → Bool}
    (hne : colourHom x y e (HomologicalComplex.homEntry (eqToHom hb) a b).1 ≠ 0) (w : P.Spot) :
    (∃ C C', stateComponent hP (summandState a) w = Smoothing.circleComponent C ∧
        stateComponent hQ (summandState b) (castSpot h.symm w) = Smoothing.circleComponent C' ∧
        x C = y C') ∨
      ∃ o, stateComponent hP (summandState a) w = Smoothing.endComponent o ∧
        stateComponent hQ (summandState b) (castSpot h.symm w) = Smoothing.endComponent o := by
  classical
  have hs : summandState b = castState h (summandState a) := by
    by_contra hc
    exact hne (by rw [(homEntry_eqToHom h hP hQ hb a b).1 hc]; exact map_zero _)
  subst h
  obtain ⟨θ, hm, hθ, he, -⟩ := (homEntry_eqToHom rfl hP hQ hb a b).2 hs
  rw [he] at hne
  have hxy : ∀ C, x C = y (θ C) := fun C => by
    by_contra hc
    refine hne ((colourHom_localClass _ _ _ _).trans (colourValue_eq_zero _ (p := ComponentData.map
      (atomMap (S := stateSmoothing hP (summandState a)) (T := stateSmoothing hQ (summandState b))
        id θ id) (Cobordism.cylinder C)) ?_ ?_))
    · rw [Cobordism.relabel_components]
      exact Multiset.mem_map_of_mem _
        (Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _ (Finset.mem_univ C))))
    · refine componentColourValue_eq_zero _ (a := inl C) (b := inr (inl (θ C))) ?_ ?_ hc
      · exact Finset.mem_image.2 ⟨inl C, Finset.mem_insert_self _ _, rfl⟩
      · exact Finset.mem_image.2
          ⟨inr (inl C), Finset.mem_insert_of_mem (Finset.mem_singleton_self _), rfl⟩
  have hw := hθ w
  rcases Quot.exists_rep (stateComponent hP (summandState a) w) with ⟨C | o, hC⟩
  · refine .inl ⟨C, θ C, hC.symm, ?_, hxy C⟩
    exact hw.symm.trans (congrArg (Smoothing.Component.map θ hm) hC.symm)
  · refine .inr ⟨o, hC.symm, ?_⟩
    exact hw.symm.trans (congrArg (Smoothing.Component.map θ hm) hC.symm)

end Canon.BarNatan

namespace Canon.ArcCode

open Relation Sum BarNatan

variable {d : ℕ} {k : Fin d → ℕ} (A : ArcCode k 0)

/-- The component through a point of a loop is the loop. -/
theorem pointComponent_eq_of_mem_loopPoints (S : ∀ i, Smoothing (k i)) {C : A.HoleLoop S}
    {z : Point k 0} (hz : z ∈ A.loopPoints S C) :
    A.pointComponent S z = Smoothing.circleComponent (inr (inl C)) :=
  A.pointComponent_of_loop S (.symm _ _ (mem_orbitSet.1
    ((loopPoints_eq_orbitSet hz).le (loopPoint_mem C))))

end Canon.ArcCode

namespace Canon.LinkHomology

open Sum

/-- A canonical colouring changes along each strand through a crossing. -/
theorem IsCanonicalColour.apply_add_two {D : LinkDiagram} {R : Finset (Fin D.numCrossings)}
    {l : PointColouring D} (h : IsCanonicalColour D R l) (e : Fin D.numCrossings) (t : Fin 4) :
    l (inl (e, t + 2)) = !l (inl (e, t)) := by
  have h₀ := h.smoothPartner (e, 0)
  have h₂ := h.smoothPartner (e, 2)
  have hne := h.ne e
  rw [UnorientedDiagram.smoothPartner] at h₀ h₂
  refine Bool.eq_not.2 ?_
  by_cases he : e ∈ R <;> simp [he] at h₀ h₂ <;> fin_cases t <;> simp_all [eq_comm]

end Canon.LinkHomology

namespace Canon.BarNatan

open CategoryTheory Sum

namespace Cut

open UnorientedVirtualTangleDiagram Relation LinkHomology
open VirtualTangleDiagram (castSpot castState ofLinkDiagram)

variable {d : ℕ} {k : Fin d → ℕ} {A : ArcCode k 0} {T T' : ∀ i, VirtualTangleDiagram (k i)}
  {D D' : LinkDiagram} (c : Cut A T (ofLinkDiagram D)) (c' : Cut A T' (ofLinkDiagram D'))
  (hT : ∀ i, (T i).IsPlanar) (hT' : ∀ i, (T' i).IsPlanar) {hD : (ofLinkDiagram D).IsPlanar}
  {hD' : (ofLinkDiagram D').IsPlanar}

/-- A point of the diagram on the circle through a point of the filling, at every state. -/
def spotPoint (s : A.FillSpot fun i => (c.pieces i).Spot) : MarkedPoint D.toUnorientedDiagram :=
  (c.exists_closedPoint hT s).choose

/-- Every state of the diagram is that of states of the pieces. -/
theorem exists_state_eq (c : Cut A T (ofLinkDiagram D)) (R : Finset (Fin D.numCrossings)) :
    ∃ B : ∀ i, Finset (Fin (T i).numCrossings), c.state B = R := by
  obtain ⟨B, hB⟩ := A.joinedState_surjective c.pieces (R.map c.renumber.symm.toEmbedding)
  refine ⟨B, ?_⟩
  show (A.joinedState c.pieces B).map _ = R
  rw [hB]
  exact Finset.ext fun z => (Finset.mem_map_equiv).trans ((Finset.mem_map_equiv).trans
    (iff_of_eq (congrArg (· ∈ R) (c.renumber.apply_symm_apply z))))

variable {c hT} {B : ∀ i, Finset (Fin (T i).numCrossings)} {κ : PointColouring D}

/-- The colours of the circles of a filling are those of the points of the diagram. -/
theorem circleValue_fillCircle (hκ : IsColoured D (c.state B) κ)
    (s : A.FillSpot fun i => (c.pieces i).Spot) :
    circleValue hD (c.state B) κ
        (c.circleEquiv hT hD B (ArcCode.fillCircle c.pieces hT A B s)) =
      κ (c.spotPoint hT s) := by
  rw [← (c.exists_closedPoint hT s).choose_spec B]
  exact (congrArg (circleValue hD (c.state B) κ) (c.circleEquiv_fillCircle hT hD B _)).trans
    (hκ.circleValue_closedCircleOf _)

theorem colour_spotPoint_eq (hκ : IsColoured D (c.state B) κ) (hD : (ofLinkDiagram D).IsPlanar)
    {s t : A.FillSpot fun i => (c.pieces i).Spot}
    (h : ArcCode.fillCircle c.pieces hT A B s = ArcCode.fillCircle c.pieces hT A B t) :
    κ (c.spotPoint hT s) = κ (c.spotPoint hT t) := by
  rw [← circleValue_fillCircle (hD := hD) hκ s, ← circleValue_fillCircle (hD := hD) hκ t, h]

theorem colour_spotPoint_closedPoint (hκ : IsColoured D (c.state B) κ)
    (hD : (ofLinkDiagram D).IsPlanar) (q : MarkedPoint D.toUnorientedDiagram) :
    κ (c.spotPoint hT (c.closedPoint q)) = κ q := by
  exact (circleValue_fillCircle (hD := hD) hκ _).symm.trans
    ((congrArg (circleValue hD (c.state B) κ) (c.circleEquiv_fillCircle hT hD B q)).trans
      (hκ.circleValue_closedCircleOf q))

variable (c hT) in
/-- A value of a map of cut diagrams is not zero exactly when those in the holes are not and the
pieces that join the holes keep colours. -/
theorem colourEntry_map_ne_zero_iff {μ : PointColouring D'}
    (f : ∀ i, (T i).bracket ℤ (hT i) ⟶ (T' i).bracket ℤ (hT' i)) {r : ℤ}
    (x : TensorLayer ℤ T hT r) (y : TensorLayer ℤ T' hT' r)
    (hμ : IsColoured D' (c'.state fun i => summandState (y.1 i)) μ) :
    let S := ArcCode.stateFamily c.pieces hT fun i => summandState (x.1 i)
    let S' := ArcCode.stateFamily c'.pieces hT' fun i => summandState (y.1 i)
    let u := circleValue hD (c.state fun i => summandState (x.1 i)) κ ∘
      c.circleEquiv hT hD fun i => summandState (x.1 i)
    let v := circleValue hD' (c'.state fun i => summandState (y.1 i)) μ ∘
      c'.circleEquiv hT' hD' fun i => summandState (y.1 i)
    let p := fun z => μ (c'.spotPoint hT' (inl (inr z)))
    colourEntry κ μ (chainEntry ℤ hD hD' (c.map c' hD hD' f) r (c.layerEquiv hT r x)
        (c'.layerEquiv hT' r y)) ≠ 0 ↔
      (∀ i, colourHom (fun C => u (inl ⟨i, C⟩)) (fun C => v (inl ⟨i, C⟩)) (fun j => p (inl ⟨i, j⟩))
          (HomologicalComplex.homEntry (f i) (x.1 i) (y.1 i)).1 ≠ 0) ∧
        colourValue (Sum.elim (boundaryColour u v fun o => p (inr o)) fun z => p (inl z))
          (A.joiningPieces S S') ≠ 0 := by
  classical
  intro S S' u v p
  have hstep : ∀ z w, EqvGen (Step [ArcCode.holePartner S', A.arc]) z w → p z = p w :=
    fun z w hzw => colour_spotPoint_eq hμ hD' (congrArg Smoothing.Component.toCircle
      (A.pointComponent_eq_of_eqvGen S' hzw))
  have harc : ∀ z, p (A.arc z) = p z := fun z =>
    (hstep _ _ (.rel _ _ ⟨A.arc, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩)).symm
  have hT₁ : ∀ i j, p (inl ⟨i, (S' i).arc j⟩) = p (inl ⟨i, j⟩) := fun i j =>
    (hstep (inl ⟨i, j⟩) _ (.rel _ _ ⟨ArcCode.holePartner S', List.mem_cons_self, rfl⟩)).symm
  have hforced : ∀ g : ∀ i, Cobordism (S i) (S' i),
      cobordismColour (A.fillCobordism g) u v (fun o => p (inr o)) =
        colourValue (Sum.elim (boundaryColour u v fun o => p (inr o)) fun z => p (inl z))
          (A.gluingPieces g) := fun g => by
    refine A.cobordismColour_fill_eq g fun κ' hκ' hne w => ?_
    refine A.colour_point_eq (U := S') g hne (.inr rfl) harc hT₁
      (fun o => o.elim0) (fun C => inl (inr (inl (inr (inl C))))) (fun C z hz => ⟨?_, _,
        Multiset.mem_add.2 (.inr (A.mem_joiningPieces.2 (.inr (.inr (.inr ⟨C, rfl⟩))))),
        Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hz)⟩)
      (inl w)
    refine (congrFun hκ' _).trans ((congrArg v ?_).trans (circleValue_fillCircle hμ (inl (inr z))))
    show _ = Smoothing.Component.toCircle (A.pointComponent _ z)
    rw [A.pointComponent_eq_of_mem_loopPoints S' hz]
    rfl
  obtain ⟨m, hm⟩ := c.exists_map_entry c' hD hD' f r x y
  rw [show colourEntry κ μ (chainEntry ℤ hD hD' (c.map c' hD hD' f) r (c.layerEquiv hT r x)
    (c'.layerEquiv hT' r y)) = _ from (congrArg (colourEntry κ μ) hm).trans (map_zsmul _ _ _),
    smul_ne_zero_iff, and_iff_right (pow_ne_zero m (neg_ne_zero.2 one_ne_zero))]
  refine (undottedColour_relabel_ne_zero_iff (c.circleEquiv hT hD fun i => summandState (x.1 i)) _
    (c'.circleEquiv hT' hD' fun i => summandState (y.1 i)) _ _).trans ?_
  show colourHom u v Fin.elim0 (A.fillLocal (localRelations ℤ) fun i =>
    (HomologicalComplex.homEntry (f i) (x.1 i) (y.1 i)).1) ≠ 0 ↔ _
  rw [show (Fin.elim0 : Fin 0 → Bool) = fun o => p (inr o) from funext fun o => o.elim0]
  refine (iff_of_eq (congrArg (· ≠ 0) (A.colourHom_fillLocal_eq (S := S) (T := S') hforced
    _))).trans ?_
  rw [mul_ne_zero_iff, Finset.prod_ne_zero_iff]
  exact and_congr_left fun _ => forall_congr' fun _ => forall_prop_of_true (Finset.mem_univ _)

variable (c hT) {i₀ : Fin d} {hsame : ∀ i, i ≠ i₀ → T i = T' i}

/-- **A map in one piece forces colours outside it.** -/
theorem agree_outside_of_ne_zero (hsame : ∀ i, i ≠ i₀ → T i = T' i)
    (E : (T i₀).bracket ℤ (hT i₀) ⟶ (T' i₀).bracket ℤ (hT' i₀)) {r : ℤ}
    {S : (ofLinkDiagram D).Layer r} {S' : (ofLinkDiagram D').Layer r} {μ : PointColouring D'}
    (hκ : IsColoured D S.1 κ) (hμ : IsColoured D' S'.1 μ)
    (h : colourEntry κ μ (chainEntry ℤ hD hD' (c.map c' hD hD' (slotFamily i₀ E)) r S S') ≠ 0)
    (s : A.FillSpot fun i => {_w : (T i).Spot // i ≠ i₀}) :
    κ (c.spotPoint hT (c.outsideSpot s)) = μ (c'.spotPoint hT' (outsideSpot' hsame c' s)) := by
  classical
  obtain ⟨x, rfl⟩ := (c.layerEquiv (R := ℤ) hT r).surjective S
  obtain ⟨y, rfl⟩ := (c'.layerEquiv (R := ℤ) hT' r).surjective S'
  set B := fun i => summandState (x.1 i)
  set B' := fun i => summandState (y.1 i)
  set u : (A.fillSmoothing (ArcCode.stateFamily c.pieces hT B)).Circle → Bool :=
    circleValue hD (c.state B) κ ∘ c.circleEquiv hT hD B
  set v : (A.fillSmoothing (ArcCode.stateFamily c'.pieces hT' B')).Circle → Bool :=
    circleValue hD' (c'.state B') μ ∘ c'.circleEquiv hT' hD' B'
  set p : ArcCode.Point k 0 → Bool := fun z => μ (c'.spotPoint hT' (inl (inr z)))
  have hu : ∀ s, u (ArcCode.fillCircle c.pieces hT A B s) = κ (c.spotPoint hT s) :=
    circleValue_fillCircle hκ
  have hv : ∀ s, v (ArcCode.fillCircle c'.pieces hT' A B' s) = μ (c'.spotPoint hT' s) :=
    circleValue_fillCircle hμ
  obtain ⟨hprod, hjoin⟩ := (c.colourEntry_map_ne_zero_iff c' hT hT' _ x y hμ).1 h
  set L : A.FillLabel (ArcCode.stateFamily c.pieces hT B) (ArcCode.stateFamily c'.pieces hT' B') →
      Bool := Sum.elim (boundaryColour u v fun o => p (inr o)) fun z => p (inl z)
  have mono : ∀ q ∈ A.joiningPieces (ArcCode.stateFamily c.pieces hT B)
      (ArcCode.stateFamily c'.pieces hT' B'), ∀ a ∈ q.boundary, ∀ b ∈ q.boundary, L a = L b :=
    fun q hq a ha b hb => by
      by_contra hne
      exact hjoin (colourValue_eq_zero L hq (componentColourValue_eq_zero L ha hb hne))
  have point : ∀ z, κ (c.spotPoint hT (inl (inr z))) = p z := fun z => by
    obtain ⟨C, hC⟩ := ArcCode.exists_loopPoints_eq (D := A)
      (S := ArcCode.stateFamily c.pieces hT B) (x := z) fun o => o.elim0
    have hz : z ∈ A.loopPoints _ C := hC ▸ mem_orbitSet_self
    rw [← hu, show ArcCode.fillCircle c.pieces hT A B (inl (inr z)) = inr (inl C) from
      (congrArg Smoothing.Component.toCircle (A.pointComponent_eq_of_mem_loopPoints _ hz)).trans
        rfl]
    refine (mono _ (A.mem_joiningPieces.2 (.inr (.inr (.inl ⟨C, rfl⟩)))) _
      (Finset.mem_insert_self _ _) _
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hz))).trans ?_
    rcases z with z | o
    exacts [rfl, o.elim0]
  rcases s with (⟨i, w, hi⟩ | z) | q
  · have hw := hprod i
    rw [slotFamily_of_ne hi, sameMap, dif_pos (hsame i hi)] at hw
    show κ (c.spotPoint hT (inl (inl ⟨i, w⟩))) =
      μ (c'.spotPoint hT' (inl (inl ⟨i, castSpot (hsame i hi).symm w⟩)))
    rw [← hu, ← hv]
    rcases colour_eq_of_homEntry_eqToHom_ne_zero (hsame i hi) (hT i) (hT' i) _ _ _ hw w with
      ⟨C, C', hC, hC', he⟩ | ⟨o, ho, ho'⟩
    · refine Eq.trans (congrArg u ?_) (he.trans (congrArg v ?_))
      · exact congrArg Smoothing.Component.toCircle
          (congrArg (A.holeComponent (ArcCode.stateFamily c.pieces hT B) i) hC)
      · exact (congrArg Smoothing.Component.toCircle
          (congrArg (A.holeComponent (ArcCode.stateFamily c'.pieces hT' B') i) hC')).symm
    · refine Eq.trans (congrArg u ?_) ((hu (inl (inr (inl ⟨i, o⟩)))).trans
        ((point _).trans ((hv _).symm.trans (congrArg v ?_))))
      · exact congrArg Smoothing.Component.toCircle
          (congrArg (A.holeComponent (ArcCode.stateFamily c.pieces hT B) i) ho)
      · exact (congrArg Smoothing.Component.toCircle
          (congrArg (A.holeComponent (ArcCode.stateFamily c'.pieces hT' B') i) ho')).symm
  · exact point z
  · show κ (c.spotPoint hT (inr q)) = μ (c'.spotPoint hT' (inr q))
    rw [← hu, ← hv]
    exact mono _ (A.mem_joiningPieces.2 (.inr (.inl ⟨q, rfl⟩))) _
      (Finset.mem_insert_self _ _) _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

variable {c hT}

/-- **Canonical colourings that agree outside a piece of arcs alone are equal.** -/
theorem eq_of_agree_outside {μ : PointColouring D} {S S' : Finset (Fin D.numCrossings)}
    (hD : (ofLinkDiagram D).IsPlanar) (hκ : IsCanonicalColour D S κ)
    (hμ : IsCanonicalColour D S' μ) (hfree : IsEmpty (Fin (T i₀).numFreeCircles))
    (hrim : ∀ x, ∃ o, generatedSetoid (T i₀).edge (T i₀).opposite x (inr o))
    (h : ∀ s : A.FillSpot fun i => {_w : (T i).Spot // i ≠ i₀},
      κ (c.spotPoint hT (c.outsideSpot s)) = μ (c.spotPoint hT (c.outsideSpot s))) : κ = μ := by
  classical
  have alternating : ∀ {R : Finset (Fin D.numCrossings)} {l : PointColouring D},
      IsCanonicalColour D R l → ∀ (e : Fin D.numCrossings) (t : Fin 4),
        l (inl (e, t + 2)) = !l (inl (e, t)) :=
    fun hl e t => hl.apply_add_two e t
  obtain ⟨B, rfl⟩ := c.exists_state_eq S
  obtain ⟨B', rfl⟩ := c.exists_state_eq S'
  let piece : (T i₀).Spot → A.FillSpot fun i => (c.pieces i).Spot := fun w => inl (inl ⟨i₀, w⟩)
  have rim : ∀ {B₁ : ∀ i, Finset (Fin (T i).numCrossings)} {l : PointColouring D},
      IsColoured D (c.state B₁) l → ∀ o,
        l (c.spotPoint hT (piece (inl (inr o)))) = l (c.spotPoint hT (inl (inr (inl ⟨i₀, o⟩)))) :=
    fun {B₁ l} hl o => colour_spotPoint_eq hl hD (congrArg Smoothing.Component.toCircle
      (congrArg (A.holeComponent (ArcCode.stateFamily c.pieces hT B₁) i₀)
        (stateComponent_of_rim (hT i₀) (B₁ i₀) (.refl (inr o)))))
  have edge : ∀ {B₁ : ∀ i, Finset (Fin (T i).numCrossings)} {l : PointColouring D},
      IsColoured D (c.state B₁) l → ∀ x : (T i₀).toUnorientedVirtualTangleDiagram.Place,
        l (c.spotPoint hT (piece (inl ((T i₀).edge x)))) = l (c.spotPoint hT (piece (inl x))) :=
    fun {B₁ l} hl x => colour_spotPoint_eq hl hD (congrArg Smoothing.Component.toCircle
      (congrArg (A.holeComponent (ArcCode.stateFamily c.pieces hT B₁) i₀)
        (stateComponent_eq_of_stateSetoid (hT i₀) (B₁ i₀) (.symm _ _ (.rel _ _ (.inl rfl))))))
  have slot : ∀ {B₁ : ∀ i, Finset (Fin (T i).numCrossings)} {l : PointColouring D},
      IsColoured D (c.state B₁) l → ∀ a t,
        l (c.spotPoint hT (piece (inl (inl (a, t))))) = l (inl (c.crossing ⟨i₀, a⟩, t)) :=
    fun {B₁ l} hl a t => by
      rw [show piece (inl (inl (a, t))) = c.closedPoint (inl (c.crossing ⟨i₀, a⟩, t)) from
        (c.spot_crossing i₀ a t).symm]
      exact colour_spotPoint_closedPoint hl hD _
  have key : ∀ x, (κ (c.spotPoint hT (piece (inl x))) = μ (c.spotPoint hT (piece (inl x)))) := by
    intro x
    obtain ⟨o, ho⟩ := hrim x
    suffices hxy : ∀ a b, generatedSetoid (T i₀).edge (T i₀).opposite a b →
        ((κ (c.spotPoint hT (piece (inl a))) = μ (c.spotPoint hT (piece (inl a)))) ↔
          (κ (c.spotPoint hT (piece (inl b))) = μ (c.spotPoint hT (piece (inl b))))) by
      refine (hxy _ _ ho).2 ?_
      rw [rim hκ.toIsColoured, rim hμ.toIsColoured]
      exact h (inl (inr (inl ⟨i₀, o⟩)))
    intro a b hab
    induction hab with
    | rel a b hab =>
      rcases hab with rfl | rfl
      · rw [edge hκ.toIsColoured, edge hμ.toIsColoured]
      rcases a with ⟨e, t⟩ | o'
      · rw [show (T i₀).opposite (inl (e, t)) = inl (e, t + 2) from rfl, slot hκ.toIsColoured,
          slot hκ.toIsColoured, slot hμ.toIsColoured, slot hμ.toIsColoured]
        exact Bool.not_inj_iff.symm.trans (Iff.of_eq (congrArg₂ (· = ·)
          (alternating hκ (c.crossing ⟨i₀, e⟩) t).symm
          (alternating hμ (c.crossing ⟨i₀, e⟩) t).symm))
      · rfl
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  refine funext fun q => ?_
  rw [← colour_spotPoint_closedPoint (hT := hT) hκ.toIsColoured hD q,
    ← colour_spotPoint_closedPoint (hT := hT) hμ.toIsColoured hD q]
  rcases c.closedPoint q with (⟨i, w⟩ | z) | e
  · rcases eq_or_ne i i₀ with rfl | hi
    · rcases w with x | f
      exacts [key x, hfree.elim f]
    · exact h (inl (inl ⟨i, w, hi⟩))
  · exact h (inl (inr z))
  · exact h (inr e)

end Cut

end Canon.BarNatan

end
