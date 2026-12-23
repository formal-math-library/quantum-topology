import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.DottedMovieMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Crossingless
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.LeeValue.ForcedEnd
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.LeeValue.Steps
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.MorsePieceEntries
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.MorseStep
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.Forced

/-!
# Discs in one piece have values other than zero

Discs have a unit as value where each curve of their boundary has one colour. So a map in one
piece of two cut diagrams that is given by discs between crossingless pieces has a value other
than zero between canonical colourings that agree outside the piece.

## Main results

* `Canon.BarNatan.Cobordism.IsDiscs.isUnit_cobordismColour`;
* `Canon.BarNatan.Cut.colourEntry_map_discs_ne_zero`.
-/

noncomputable section

namespace Canon.BarNatan

open CategoryTheory Sum Relation UnorientedVirtualTangleDiagram

namespace Cobordism

variable {n : ℕ} {S T : Smoothing n} {x : S.Circle → Bool} {y : T.Circle → Bool}
  {e : Fin n → Bool}

/-- Discs have a unit as value where the ends of each arc have one colour. -/
theorem IsDiscs.isUnit_cobordismColour {f : Cobordism S T} (hf : f.IsDiscs)
    (hS : ∀ j, e (S.arc j) = e j) (hT : ∀ j, e (T.arc j) = e j) :
    IsUnit (cobordismColour f x y e) := by
  classical
  refine isUnit_colourValue _ fun p hp => ?_
  have hb := (hf p hp).1.2.1
  rw [ComponentData.boundaryCircles_eq_card_image, Finset.card_eq_one] at hb
  obtain ⟨γ, hγ⟩ := hb
  obtain ⟨a, ha⟩ : p.boundary.Nonempty :=
    Finset.Nonempty.of_image (hγ ▸ Finset.singleton_nonempty γ)
  refine ⟨a, ha, fun b hb' => ?_⟩
  have he : ComponentData.curveOf b = ComponentData.curveOf a :=
    (Finset.mem_singleton.1 (hγ ▸ Finset.mem_image_of_mem _ hb')).trans
      (Finset.mem_singleton.1 (hγ ▸ Finset.mem_image_of_mem _ ha)).symm
  rcases a with a | a | a <;> rcases b with b | b | b <;>
    simp only [ComponentData.curveOf, map_inl, map_inr, id_eq, reduceCtorEq, inr.injEq,
      inl.injEq] at he <;> (try (subst he; rfl))
  show e b = e a
  have hmem : b ∈ closureUnder S.arc T.arc a := by
    rw [← he, mem_closureUnder_iff S.arc.injective T.arc.injective]
  rw [mem_closureUnder_iff S.arc.injective T.arc.injective] at hmem
  clear he ha hb'
  induction hmem with
  | rel z w h =>
    rcases h with rfl | rfl
    exacts [hS z, hT z]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih'.trans ih

/-- A renaming cylinder that keeps colours has a unit as value. -/
theorem isUnit_cobordismColour_relabel (θ : S.Circle ≃ T.Circle) (hm : T.matching = S.matching)
    (hθ : ∀ C, x C = y (θ C)) (hS : ∀ j, e (S.arc j) = e j) :
    IsUnit (cobordismColour (Cobordism.relabel θ hm) x y e) := by
  classical
  refine isUnit_colourValue _ fun p hp => ?_
  rw [Cobordism.relabel_components] at hp
  obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
  rcases Multiset.mem_add.1 hq with hq | hq <;> obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hq
  · refine ⟨inl z, ?_, fun a ha => ?_⟩
    · exact Finset.mem_image.2 ⟨inl z, by simp [Cobordism.cylinder], rfl⟩
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
      simp only [Cobordism.cylinder, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl
      exacts [rfl, (hθ z).symm]
  · refine ⟨inr (inr z), ?_, fun a ha => ?_⟩
    · exact Finset.mem_image.2 ⟨inr (inr z), by simp [Cobordism.curtain], rfl⟩
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
      simp only [Cobordism.curtain, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl
      exacts [rfl, hS z]

end Cobordism

namespace Cut

open LinkHomology
open VirtualTangleDiagram (ofLinkDiagram castSpot castState homEntry_eqToHom)

variable {d : ℕ} {k : Fin d → ℕ} {A : ArcCode k 0} {T T' : ∀ i, VirtualTangleDiagram (k i)}
  {D D' : LinkDiagram} (c : Cut A T (ofLinkDiagram D)) (c' : Cut A T' (ofLinkDiagram D'))
  {hT : ∀ i, (T i).IsPlanar} {hT' : ∀ i, (T' i).IsPlanar} {hD : (ofLinkDiagram D).IsPlanar}
  {hD' : (ofLinkDiagram D').IsPlanar} {i₀ : Fin d} {κ : PointColouring D} {μ : PointColouring D'}

/-- The entry given by discs between crossingless codes has a value other than zero where the
ends of each arc have one colour. -/
private theorem colourHom_homEntry_ne_zero {n : ℕ} {P Q : VirtualTangleDiagram n}
    [IsEmpty (Fin P.numCrossings)] [IsEmpty (Fin Q.numCrossings)] {hP : P.IsPlanar}
    {hQ : Q.IsPlanar} (F : Cobordism (stateSmoothing hP ∅) (stateSmoothing hQ ∅)) (hF : F.IsDiscs)
    {u : P.bracket ℤ hP ⟶ Q.bracket ℤ hQ}
    (hu : u.f 0 (emptyLayer P) (emptyLayer Q) = UndottedCob.ofCobordism F hF.isUndotted)
    (a : Σ s, ((P.bracket ℤ hP).X s).ι) (b : Σ s, ((Q.bracket ℤ hQ).X s).ι)
    {x : (stateSmoothing hP (summandState a)).Circle → Bool}
    {y : (stateSmoothing hQ (summandState b)).Circle → Bool} {e : Fin n → Bool}
    (hS : ∀ j, e ((stateSmoothing hP (summandState a)).arc j) = e j)
    (hT : ∀ j, e ((stateSmoothing hQ (summandState b)).arc j) = e j) :
    colourHom x y e (HomologicalComplex.homEntry u a b).1 ≠ 0 := by
  obtain ⟨s, a⟩ := a
  obtain ⟨t, b⟩ := b
  obtain ⟨ha, rfl⟩ := layer_of_isEmpty P a
  obtain ⟨hb, rfl⟩ := layer_of_isEmpty Q b
  obtain rfl : a = emptyLayer P := Subtype.ext ha
  obtain rfl : b = emptyLayer Q := Subtype.ext hb
  have h : HomologicalComplex.homEntry u ⟨0, emptyLayer P⟩ ⟨0, emptyLayer Q⟩ =
      UndottedCob.ofCobordism F hF.isUndotted :=
    (congrFun (congrFun (HomologicalComplex.degreeMatrix_self u _) _) _).trans hu
  rw [h]
  exact IsUnit.ne_zero ((colourHom_localClass F x y e).symm ▸ hF.isUnit_cobordismColour hS hT)

/-- **Discs in one piece have a value other than zero** between canonical colourings that agree
outside it, if the pieces there are crossingless and `g` generates the maps of their degree. -/
theorem colourEntry_map_discs_ne_zero (hsame : ∀ i, i ≠ i₀ → T i = T' i) {r : ℤ}
    {S : (ofLinkDiagram D).Layer r} {S' : (ofLinkDiagram D').Layer r}
    (hκ : IsCanonicalColour D S.1 κ) (hμ : IsCanonicalColour D' S'.1 μ)
    (hag : ∀ s : A.FillSpot fun i => {_w : (T i).Spot // i ≠ i₀},
      κ (c.spotPoint hT (c.outsideSpot s)) = μ (c'.spotPoint hT' (outsideSpot' hsame c' s)))
    [IsEmpty (Fin (T i₀).numCrossings)] [IsEmpty (Fin (T' i₀).numCrossings)]
    (F : Cobordism (stateSmoothing (hT i₀) ∅) (stateSmoothing (hT' i₀) ∅)) (hF : F.IsDiscs)
    {g : (T i₀).bracket ℤ (hT i₀) ⟶ (T' i₀).bracket ℤ (hT' i₀)}
    (hg : IsDegreeGenerator F.degree g) :
    colourEntry κ μ (chainEntry ℤ hD hD' (c.map c' hD hD' (slotFamily i₀ g)) r S S') ≠ 0 := by
  classical
  obtain ⟨u, hu⟩ := exists_hom_entry (R := ℤ) (hT := hT i₀) (hT' := hT' i₀) F hF
  let : Unique ((((T i₀).bracket ℤ (hT i₀)).X 0).ι) :=
    ⟨⟨emptyLayer (T i₀)⟩, fun B => Subtype.ext (layer_of_isEmpty _ B).1⟩
  let : Unique ((((T' i₀).bracket ℤ (hT' i₀)).X 0).ι) :=
    ⟨⟨emptyLayer (T' i₀)⟩, fun B => Subtype.ext (layer_of_isEmpty _ B).1⟩
  have hu' : IsDegreeGenerator F.degree u :=
    isDegreeGenerator_of_single 0 (fun r hr => ⟨fun B => hr (layer_of_isEmpty _ B).2⟩)
      (fun r hr => ⟨fun B => hr (layer_of_isEmpty _ B).2⟩) u F hF hu
  have key : colourEntry κ μ (chainEntry ℤ hD hD' (c.map c' hD hD' (slotFamily i₀ u)) r S S')
      ≠ 0 := by
    obtain ⟨x, rfl⟩ := (c.layerEquiv (R := ℤ) hT r).surjective S
    obtain ⟨y, rfl⟩ := (c'.layerEquiv (R := ℤ) hT' r).surjective S'
    set B := fun i => summandState (x.1 i)
    set B' := fun i => summandState (y.1 i)
    refine (c.colourEntry_map_ne_zero_iff c' hT hT' _ x y hμ.toIsColoured).2 ?_
    have hu₀ : ∀ s, circleValue hD (c.state B) κ (c.circleEquiv hT hD B
        (ArcCode.fillCircle c.pieces hT A B s)) = κ (c.spotPoint hT s) :=
      circleValue_fillCircle hκ.toIsColoured
    have hv : ∀ s, circleValue hD' (c'.state B') μ (c'.circleEquiv hT' hD' B'
        (ArcCode.fillCircle c'.pieces hT' A B' s)) = μ (c'.spotPoint hT' s) :=
      circleValue_fillCircle hμ.toIsColoured
    have point : ∀ z, κ (c.spotPoint hT (inl (inr z))) = μ (c'.spotPoint hT' (inl (inr z))) :=
      fun z => hag (inl (inr z))
    have step : ∀ (z w : ArcCode.Point k 0), EqvGen (Step [ArcCode.holePartner
        (ArcCode.stateFamily c.pieces hT B), A.arc]) z w →
        μ (c'.spotPoint hT' (inl (inr z))) = μ (c'.spotPoint hT' (inl (inr w))) := fun z w h => by
      rw [← point, ← point]
      exact colour_spotPoint_eq hκ.toIsColoured hD (congrArg Smoothing.Component.toCircle
        (A.pointComponent_eq_of_eqvGen _ h))
    have step' : ∀ (z w : ArcCode.Point k 0), EqvGen (Step [ArcCode.holePartner
        (ArcCode.stateFamily c'.pieces hT' B'), A.arc]) z w →
        μ (c'.spotPoint hT' (inl (inr z))) = μ (c'.spotPoint hT' (inl (inr w))) := fun z w h =>
      colour_spotPoint_eq hμ.toIsColoured hD' (congrArg Smoothing.Component.toCircle
        (A.pointComponent_eq_of_eqvGen _ h))
    have arcs : ∀ i j, μ (c'.spotPoint hT' (inl (inr (inl ⟨i,
        (ArcCode.stateFamily c.pieces hT B i).arc j⟩)))) =
        μ (c'.spotPoint hT' (inl (inr (inl ⟨i, j⟩)))) := fun i j =>
      (step (inl ⟨i, j⟩) _ (.rel _ _ ⟨ArcCode.holePartner _, List.mem_cons_self, rfl⟩)).symm
    have arcs' : ∀ i j, μ (c'.spotPoint hT' (inl (inr (inl ⟨i,
        (ArcCode.stateFamily c'.pieces hT' B' i).arc j⟩)))) =
        μ (c'.spotPoint hT' (inl (inr (inl ⟨i, j⟩)))) := fun i j =>
      (step' (inl ⟨i, j⟩) _ (.rel _ _ ⟨ArcCode.holePartner _, List.mem_cons_self, rfl⟩)).symm
    refine ⟨fun i => ?_, ?_⟩
    · rcases eq_or_ne i i₀ with rfl | hi
      · rw [slotFamily_self]
        exact colourHom_homEntry_ne_zero F hF hu _ _ (arcs i) (arcs' i)
      · rw [slotFamily_of_ne hi, sameMap, dif_pos (hsame i hi)]
        have hs : summandState (y.1 i) = castState (hsame i hi) (summandState (x.1 i)) := by
          refine Finset.ext fun a' => ?_
          obtain ⟨a, rfl⟩ := (finCongr (congrArg (fun Q : VirtualTangleDiagram (k i) =>
            Q.numCrossings) (hsame i hi))).surjective a'
          rw [VirtualTangleDiagram.mem_castState]
          refine c'.crossing_mem_state.symm.trans ((hκ.mem_iff_mem hμ fun t => ?_).trans
            c.crossing_mem_state)
          have := hag (inl (inl ⟨i, inl (inl (a, t)), hi⟩))
          rw [show c.outsideSpot (inl (inl ⟨i, inl (inl (a, t)), hi⟩)) =
              c.closedPoint (inl (c.crossing ⟨i, a⟩, t)) from (c.spot_crossing i a t).symm] at this
          replace this := (colour_spotPoint_closedPoint (hT := hT) hκ.toIsColoured hD _).symm.trans
            this
          refine (this.trans ((congrArg μ (congrArg (c'.spotPoint hT') ?_)).trans
            (colour_spotPoint_closedPoint hμ.toIsColoured hD' _))).symm
          show (inl (inl ⟨i, castSpot (hsame i hi).symm (inl (inl (a, t)))⟩) :
            A.FillSpot fun j => (c'.pieces j).Spot) = _
          rw [VirtualTangleDiagram.castSpot_symm_slot (hsame i hi)]
          exact (c'.spot_crossing i _ t).symm
        obtain ⟨θ, hm, hθ, he, -⟩ := (homEntry_eqToHom (hsame i hi) _ _ _ _ _).2 hs
        rw [he]
        refine (IsUnit.ne_zero ?_)
        change IsUnit (undottedColour _ _ _ (UndottedCob.ofCobordism (Cobordism.relabel θ hm)
          (UndottedCob.isUndotted_relabel θ hm)))
        refine Eq.mpr (congrArg IsUnit (undottedColour_ofCobordism _ _ _ _ _)) ?_
        refine Cobordism.isUnit_cobordismColour_relabel θ hm (fun C => ?_) (arcs i)
        obtain ⟨w, hw⟩ := exists_stateComponent_eq (hT i) (B := B i) C
        have hw' : stateComponent (hT' i) (B' i) (castSpot (hsame i hi).symm w) =
            Smoothing.circleComponent (θ C) := by
          rw [← hθ, castSpot_castSpot_symm, hw]
          rfl
        refine Eq.trans ?_ ((hag (inl (inl ⟨i, w, hi⟩))).trans ?_)
        · exact (congrArg _ (congrArg (c.circleEquiv hT hD B) (congrArg Smoothing.Component.toCircle
            (congrArg (A.holeComponent (ArcCode.stateFamily c.pieces hT B) i) hw)).symm)).trans
              (hu₀ (inl (inl ⟨i, w⟩)))
        · exact (hv (inl (inl ⟨i, castSpot (hsame i hi).symm w⟩))).symm.trans
            (congrArg _ (congrArg (c'.circleEquiv hT' hD' B') (congrArg Smoothing.Component.toCircle
              (congrArg (A.holeComponent (ArcCode.stateFamily c'.pieces hT' B') i) hw'))))
    · refine IsUnit.ne_zero (isUnit_colourValue _ fun q hq => ?_)
      have loop : ∀ (T₁ : ∀ i, VirtualTangleDiagram (k i)) (E : LinkDiagram)
          (e : Cut A T₁ (ofLinkDiagram E)) (hT₁ : ∀ i, (T₁ i).IsPlanar) (B₁) {C}
          {z}, z ∈ A.loopPoints (ArcCode.stateFamily e.pieces hT₁ B₁) C →
            ArcCode.fillCircle e.pieces hT₁ A B₁ (inl (inr z)) = inr (inl C) :=
        fun _ _ e hT₁ B₁ _ _ hz => congrArg Smoothing.Component.toCircle
          (A.pointComponent_eq_of_mem_loopPoints _ hz)
      have label : ∀ z, Sum.elim (boundaryColour
          (circleValue hD (c.state B) κ ∘ c.circleEquiv hT hD B)
          (circleValue hD' (c'.state B') μ ∘ c'.circleEquiv hT' hD' B')
          fun o => μ (c'.spotPoint hT' (inl (inr (inr o)))))
          (fun z => μ (c'.spotPoint hT' (inl (inr (inl z)))))
          (A.pointLabel _ _ z) = μ (c'.spotPoint hT' (inl (inr z))) := fun z => by
        rcases z with z | o
        exacts [rfl, o.elim0]
      rcases A.mem_joiningPieces.1 hq with ⟨z, rfl⟩ | ⟨C, rfl⟩ | ⟨C, rfl⟩ | ⟨C, rfl⟩
      · refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _), fun a ha => ?_⟩
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 ha
        rw [label, label]
        rcases Finset.mem_insert.1 hw with rfl | hw
        · rfl
        rw [Finset.mem_singleton.1 hw]
        exact (step' z _ (.rel _ _ ⟨A.arc, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩)).symm
      · refine ⟨_, Finset.mem_insert_self _ _, fun a ha => ?_⟩
        rcases Finset.mem_insert.1 ha with rfl | ha
        · rfl
        rw [Finset.mem_singleton.1 ha]
        exact (hv (inr C)).trans ((hag (inr C)).symm.trans (hu₀ (inr C)).symm)
      · refine ⟨_, Finset.mem_insert_self _ _, fun a ha => ?_⟩
        rcases Finset.mem_insert.1 ha with rfl | ha
        · rfl
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 ha
        refine (label w).trans ((point w).symm.trans ((hu₀ _).symm.trans ?_))
        exact congrArg _ (congrArg _ (loop T D c hT B (by simpa [ArcCode.loopPoints] using hw)))
      · refine ⟨_, Finset.mem_insert_self _ _, fun a ha => ?_⟩
        rcases Finset.mem_insert.1 ha with rfl | ha
        · rfl
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 ha
        refine (label w).trans ((hv _).symm.trans ?_)
        exact congrArg _ (congrArg _ (loop T' D' c' hT' B'
            (by simpa [ArcCode.loopPoints] using hw)))
  rcases hg.homotopic_or_homotopic_neg hu' with h | h <;>
  · refine colourEntry_ne_zero_congr (φ' := c.map c' hD hD' (slotFamily i₀ u)) ?_ hκ hμ key
    refine homotopic_of_toKobUpToSign_map_eq (c.toKobUpToSign_map_congr c' hD hD' fun i => ?_)
    rcases eq_or_ne i i₀ with rfl | hi
    · simp only [slotFamily_self]
      first | exact .inl h | exact .inr h
    · simp only [slotFamily_of_ne hi]
      exact .inl ⟨Homotopy.refl _⟩

end Cut

end Canon.BarNatan

end
