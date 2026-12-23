import Canon.Other.Proofs.Lemmas.Knot.Tangle.ClosedMoves
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.HomogeneousMatrix
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Moves
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KinkInvariance
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.BlockEntries
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.KinkSurfaces
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.KinkTubes
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.Matrices
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.PlaceSurfaces
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.SaddleDisc
import Canon.Other.Proofs.Lemmas.LinkHomology.CurlPoints

/-!
# The formal maps of a first Reidemeister move exist

The bracket of a diagram with a curl retracts onto the block in which the loop is not cut off,
and the points of the diagram without the curl make that block its bracket. The inclusion so
obtained has the entries of Bar-Natan's map, by the four tube relation where the `0`-smoothing
cuts off the loop, and the retraction splits it. Its entries are the death of the loop, below the
handle on the loop less the tube to the strand where the `1`-smoothing cuts off the loop.
-/

noncomputable section

namespace Canon.UnorientedVirtualTangleDiagram.LocalMatch

open BarNatan CategoryTheory

variable {b : ℕ} {D : UnorientedVirtualTangleDiagram b} {O : Type} [Fintype O] [LinearOrder O]
  {o : O ↪ Fin D.numCrossings} {σ : Finset (Fin D.numCrossings)} {c : Fin D.numCrossings}
  {k : Type*} [CommRing k] {hD : D.IsPlanar} {X : Finset O → UndottedCob k b}

/-- The inclusion of a block beside which a merged circle is born, summand by summand. -/
theorem diagonal_comp_split_sub (M : LocalMatch D D o o σ (insert c σ) Unit)
    (hc : ∀ i, o i ≠ c) (hcσ : c ∉ σ) {x₀ : D.Place}
    (hedge : ∀ B (h : D.joinState o σ B ⋖ D.joinState o (insert c σ) B),
      stateSaddle hD h = (M.relabel hD hD B).comp
        (Cobordism.mergeAt _ (stateAtom hD (D.joinState o (insert c σ) B) x₀)))
    (u : ∀ B, X B ⟶ ⟨stateSmoothing hD (D.joinState o (insert c σ) B)⟩) :
    Mat_.diagonal u ≫
        ((Mat_.diagonal fun B =>
            UndottedCob.split k _ (stateAtom hD (D.joinState o (insert c σ) B) x₀) ≫
              (M.iso hD hD B).inv) -
          (Mat_.diagonal fun B =>
              UndottedCob.split k _ (stateAtom hD (D.joinState o (insert c σ) B) x₀) ≫
                (M.iso hD hD B).inv) ≫
            blockEntry o k hD σ (insert c σ) ≫ M.cupBlock k hD (σ.filter fun l => l < c).card) =
      Mat_.diagonal fun B => u B ≫
        (UndottedCob.split k _ (stateAtom hD (D.joinState o (insert c σ) B) x₀) -
          UndottedCob.split k _ (stateAtom hD (D.joinState o (insert c σ) B) x₀) ≫
            UndottedCob.merge k _ (stateAtom hD (D.joinState o (insert c σ) B) x₀) ≫
              UndottedCob.cup k _) ≫ (M.iso hD hD B).inv := by
  rw [M.blockEntry_eq_merge hc hcσ hedge]
  simp only [LocalMatch.cupBlock, Mat_.diagonal_comp_diagonal, Mat_.diagonal_sub]
  refine congrArg Mat_.diagonal (funext fun B => ?_)
  simp [smul_smul, neg_one_pow_mul_self]

/-- Splitting a circle off, less the correction by a birth, has degree minus one. -/
theorem isHomogeneousMatrix_split_sub (M : LocalMatch D D o o σ (insert c σ) Unit) (x₀ : D.Place)
    (m : ℕ) :
    IsHomogeneousMatrix (-1)
      ((Mat_.diagonal fun B =>
          UndottedCob.split k _ (stateAtom hD (D.joinState o (insert c σ) B) x₀) ≫
            (M.iso hD hD B).inv) -
        (Mat_.diagonal fun B =>
            UndottedCob.split k _ (stateAtom hD (D.joinState o (insert c σ) B) x₀) ≫
              (M.iso hD hD B).inv) ≫
          blockEntry o k hD σ (insert c σ) ≫ M.cupBlock k hD m) := by
  have h : IsHomogeneousMatrix (-1) (Mat_.diagonal fun B =>
      UndottedCob.split k _ (stateAtom hD (D.joinState o (insert c σ) B) x₀) ≫
        (M.iso hD hD B).inv) :=
    diagonal_mem_homDegree fun B => add_zero (-1 : ℤ) ▸
      UndottedCob.comp_mem_homDegree (split_mem_homDegree _ _) (relabelIso_mem_homDegree _ _).2
  exact h.sub (h.comp_eq ((isHomogeneousMatrix_blockEntry hD _ _).comp_eq
    (M.isHomogeneousMatrix_cupBlock hD m) (neg_add_cancel 1)) (add_zero _))

/-- The retraction of a block beside which a split circle dies, summand by summand. -/
theorem merge_sub_eq_diagonal (M : LocalMatch D D o o (insert c σ) σ Unit)
    (hc : ∀ i, o i ≠ c) (hcσ : c ∉ σ) {x₀ : D.Place}
    (hedge : ∀ B (h : D.joinState o σ B ⋖ D.joinState o (insert c σ) B),
      (stateSaddle hD h).comp (M.relabel hD hD B) =
        Cobordism.splitAt _ (stateAtom hD (D.joinState o σ B) x₀)) :
    ((Mat_.diagonal fun B => (M.iso hD hD B).hom ≫
          UndottedCob.merge k _ (stateAtom hD (D.joinState o σ B) x₀)) -
        M.capBlock k hD (σ.filter fun l => l < c).card ≫ blockEntry o k hD σ (insert c σ) ≫
          Mat_.diagonal fun B => (M.iso hD hD B).hom ≫
            UndottedCob.merge k _ (stateAtom hD (D.joinState o σ B) x₀)) =
      Mat_.diagonal fun B => (M.iso (k := k) hD hD B).hom ≫
        (UndottedCob.merge k _ (stateAtom hD (D.joinState o σ B) x₀) -
          UndottedCob.cap k _ ≫ UndottedCob.split k _ (stateAtom hD (D.joinState o σ B) x₀) ≫
            UndottedCob.merge k _ (stateAtom hD (D.joinState o σ B) x₀)) := by
  rw [M.blockEntry_eq_split hc hcσ hedge]
  simp only [LocalMatch.capBlock, Mat_.diagonal_comp_diagonal, Mat_.diagonal_sub]
  refine congrArg Mat_.diagonal (funext fun B => ?_)
  simp [smul_smul, neg_one_pow_mul_self]

/-- Merging a circle in, less the correction by a cap, has degree minus one. -/
theorem isHomogeneousMatrix_merge_sub (M : LocalMatch D D o o (insert c σ) σ Unit) (x₀ : D.Place)
    (m : ℕ) :
    IsHomogeneousMatrix (-1)
      ((Mat_.diagonal fun B => (M.iso hD hD B).hom ≫
          UndottedCob.merge k _ (stateAtom hD (D.joinState o σ B) x₀)) -
        M.capBlock k hD m ≫ blockEntry o k hD σ (insert c σ) ≫
          Mat_.diagonal fun B => (M.iso hD hD B).hom ≫
            UndottedCob.merge k _ (stateAtom hD (D.joinState o σ B) x₀)) := by
  have h : IsHomogeneousMatrix (-1) (Mat_.diagonal fun B => (M.iso hD hD B).hom ≫
      UndottedCob.merge k _ (stateAtom hD (D.joinState o σ B) x₀)) :=
    diagonal_mem_homDegree fun B => zero_add (-1 : ℤ) ▸
      UndottedCob.comp_mem_homDegree (relabelIso_mem_homDegree _ _).1 (merge_mem_homDegree _ _)
  exact h.sub ((M.isHomogeneousMatrix_capBlock hD m).comp_eq
    ((isHomogeneousMatrix_blockEntry hD _ _).comp_eq h (c := -2) (by norm_num)) (by norm_num))

end Canon.UnorientedVirtualTangleDiagram.LocalMatch

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram Sum

variable (k : Type*) [CommRing k] {D : LinkDiagram}
  (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)

/-- The links of the points with themselves span the cylinders of a state. -/
theorem spanned_eq_id (B : Finset (Fin D.numCrossings)) :
    Cobordism.spanned (fun C C' => ∃ p q : MarkedPoint D.toUnorientedDiagram, p = q ∧
        closedCircleOf hD B p = C ∧ closedCircleOf hD B q = C') (fun _ => 0) =
      Cobordism.id (stateSmoothing hD B) := by
  refine (Cobordism.spanned_eq_relabel _ (Equiv.refl _) rfl (fun C X => ⟨?_, ?_⟩) _
    fun _ => rfl).trans (Cobordism.relabel_refl _)
  · rintro ⟨p, _, rfl, rfl, rfl⟩
    rfl
  · rintro rfl
    obtain ⟨p, rfl⟩ := closedCircleOf_surjective hD C
    exact ⟨p, p, rfl, rfl, rfl⟩

/-- A handle at a point on the cylinders of a state is the tube from the point to itself. -/
theorem pointSurface_handle (B : Finset (Fin D.numCrossings))
    (p : MarkedPoint D.toUnorientedDiagram) :
    pointSurface k hD hD B B Eq {p} = tubeEnd k hD B p p := by
  classical
  refine pointSurface_eq_ofCobordism k hD hD _ _ (congrArg Cobordism.components ?_)
  rw [Cobordism.addTube_congr (a' := inr (inl (closedCircleOf hD B p)))
      (b' := inr (inl (closedCircleOf hD B p))) (Cobordism.sameComponent_id _ _)
      (Cobordism.sameComponent_id _ _), ← spanned_eq_id hD B, Cobordism.spanned_addTube_self]
  refine congrArg (Cobordism.spanned _) (funext fun a => ?_)
  rcases a with a | a | a
  · simp
  · by_cases ha : a = closedCircleOf hD B p
    · subst ha
      simp
      exact (congrArg Finset.card (Finset.filter_true_of_mem fun q hq =>
        (Finset.mem_singleton.1 hq) ▸ rfl)).trans (Finset.card_singleton p)
    · simp [ha]
      exact Finset.filter_false_of_mem fun q hq e =>
        ha (e.symm.trans ((Finset.mem_singleton.1 hq) ▸ rfl))
  · exact a.elim0

/-- A further link between the circles of two points is the tube between them. -/
theorem pointSurface_tube (B : Finset (Fin D.numCrossings))
    {p q : MarkedPoint D.toUnorientedDiagram} (h : markedCircle p B ≠ markedCircle q B) :
    pointSurface k hD hD B B (fun x y => x = y ∨ (x = p ∧ y = q)) = tubeEnd k hD B p q := by
  classical
  refine pointSurface_eq_ofCobordism k hD hD _ _ (congrArg Cobordism.components ?_)
  rw [Cobordism.addTube_congr (a' := inl (closedCircleOf hD B p))
      (b' := inr (inl (closedCircleOf hD B q))) (Cobordism.sameComponent_self _ _)
      (Cobordism.sameComponent_id _ _), ← spanned_eq_id hD B,
    Cobordism.spanned_addTube _ _ fun e => ?_]
  · refine congrArg₂ Cobordism.spanned (funext fun C => funext fun C' => propext ?_)
      (funext fun a => ?_)
    · constructor
      · rintro ⟨x, y, hxy | ⟨rfl, rfl⟩, rfl, rfl⟩
        exacts [.inl ⟨x, y, hxy, rfl, rfl⟩, .inr ⟨rfl, rfl⟩]
      · rintro (⟨x, y, hxy, hC, hC'⟩ | ⟨rfl, rfl⟩)
        exacts [⟨x, y, .inl hxy, hC, hC'⟩, ⟨p, q, .inr ⟨rfl, rfl⟩, rfl, rfl⟩]
    · rcases a with a | a | a <;> simp
      exact Finset.filter_empty _
  · refine h ((closedCircleOf_eq_iff_markedCircle hD _ _).1 ?_)
    exact Cobordism.label_eq_of_mem_linkClass _
      (G := Sum.elim id (Sum.elim id fun i => i.elim0))
      (fun C C' hC => by obtain ⟨x, _, rfl, rfl, rfl⟩ := hC; rfl)
      ((Cobordism.linkClass_eq_iff _).1 e.symm) |>.symm

end Canon.LinkHomology

namespace Canon.VirtualTangleDiagram

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory

variable {b : ℕ} {D D' : VirtualTangleDiagram b} {O : Type} [Fintype O] [LinearOrder O]
  {o : O ↪ Fin D.numCrossings} {o' : O ↪ Fin D'.numCrossings}
  {τ : Finset (Fin D.numCrossings)} {σ' : Finset (Fin D'.numCrossings)} {k : Type*} [CommRing k]

/-- A block matched with a whole cube has the matrix of its edges. -/
theorem blockEntry_comp_matchedBlockIso (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    (N : LocalMatch D.toUnorientedVirtualTangleDiagram D'.toUnorientedVirtualTangleDiagram o o'
      τ σ' Empty)
    (hwhole : Function.Bijective fun x : (_ : Unit) × Finset O => D'.joinState o' σ' x.2) :
    blockEntry o k hD τ τ ≫ (matchedBlockIso k hD hD' N hwhole).hom =
      (matchedBlockIso k hD hD' N hwhole).hom ≫ edgeMatrix k hD' := by
  refine Eq.trans ?_ (Category.assoc (Mat_.diagonal fun B => (N.iso₀ (k := k) hD hD' B).hom)
    (wholeBlockIso k hD' hwhole).hom (edgeMatrix k hD')).symm
  rw [← blockEntry_comp_wholeBlockIso, ← Category.assoc,
    ← blockEntry_comp_diagonal N.outer N.outer' (N.outerSaddle_comp_iso₀ hD hD'), Category.assoc]
  rfl

/-- A block matched with a whole cube keeps degrees that agree on matched states. -/
theorem supportedIn_matchedBlockIso (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    (N : LocalMatch D.toUnorientedVirtualTangleDiagram D'.toUnorientedVirtualTangleDiagram o o'
      τ σ' Empty)
    (hwhole : Function.Bijective fun x : (_ : Unit) × Finset O => D'.joinState o' σ' x.2)
    (deg : Finset O → ℤ) (h : ∀ B, D'.stateDegree (D'.joinState o' σ' B) = deg B) :
    Mat_.SupportedIn deg D'.stateDegree 0 (matchedBlockIso k hD hD' N hwhole).hom ∧
      Mat_.SupportedIn D'.stateDegree deg 0 (matchedBlockIso k hD hD' N hwhole).inv := by
  obtain rfl := funext h
  let deg : Finset O → ℤ := fun B => D'.stateDegree (D'.joinState o' σ' B)
  let e := Mat_.diagonalIso fun B => N.iso₀ (k := k) hD hD' B
  have he : Mat_.SupportedIn (M := blockStates o k hD τ) (N := blockStates o' k hD' σ') deg deg 0
      e.hom :=
    Mat_.supportedIn_diagonal _ fun B => (add_zero (deg B)).symm
  have he' : Mat_.SupportedIn (M := blockStates o' k hD' σ') (N := blockStates o k hD τ) deg deg 0
      e.inv :=
    Mat_.supportedIn_diagonal _ fun B => (add_zero (deg B)).symm
  have hι : Mat_.SupportedIn deg D'.stateDegree 0 (wholeBlockIso k hD' hwhole).hom :=
    supportedIn_stateSplitting_ι (loc := fun _ : Unit => σ') hD' hwhole D'.stateDegree ()
  have hπ : Mat_.SupportedIn D'.stateDegree deg 0 (wholeBlockIso k hD' hwhole).inv :=
    supportedIn_stateSplitting_π (loc := fun _ : Unit => σ') hD' hwhole D'.stateDegree ()
  exact ⟨he.comp hι (add_zero 0), hπ.comp he' (add_zero 0)⟩

end Canon.VirtualTangleDiagram

namespace Canon.LinkHomology.ReidemeisterOneData

open BarNatan UnorientedVirtualTangleDiagram VirtualTangleDiagram CategoryTheory Sum

variable {D D' : LinkDiagram} (M : ReidemeisterOneData D D')

private theorem comp_iso_cancel {C : Type*} [Category C] {X Y Z Z' V W : C} (p : X ⟶ Y)
    (u : Y ⟶ Z) (m : Z ≅ Z') (r : Z ⟶ V) (w : V ⟶ W) :
    ((((p ≫ u) ≫ m.hom) ≫ m.inv) ≫ r) ≫ w = p ≫ (u ≫ r) ≫ w := by
  simp

/-- The crossing of the curl carries a loop in the tangle code. -/
theorem isKink_ofLinkDiagram : (ofLinkDiagram D').IsKink M.crossing M.s :=
  toLinkDiagram_isKink_iff.1 M.isKink

/-- Erasing the curl in the tangle code gives the code of the diagram without it. -/
theorem isErasure_ofLinkDiagram : (ofLinkDiagram D').IsErasure {M.crossing}
    (ofLinkDiagram D).toUnorientedVirtualTangleDiagram M.old :=
  (toLinkDiagram_isErasure_iff (D := ofLinkDiagram D') (D' := ofLinkDiagram D)).1 M.isErasure

theorem old_ne_crossing (i : Fin D.numCrossings) :
    M.isErasure_ofLinkDiagram.embedding i ≠ M.crossing :=
  (M.old_lt_crossing i).ne

/-- The new crossing comes last, so no block changes signs. -/
theorem blockSign_eq_zero {σ : Finset (Fin (ofLinkDiagram D').numCrossings)} (hσ : σ ⊆ {M.crossing})
    (B : Finset (Fin (ofLinkDiagram D).numCrossings)) :
    blockSign M.isErasure_ofLinkDiagram.embedding σ B = 0 := by
  have h1 : ((B ×ˢ B).filter fun x => x.1 < x.2 ∧
      M.isErasure_ofLinkDiagram.embedding x.2 < M.isErasure_ofLinkDiagram.embedding x.1) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun x _ h => (lt_asymm (show (x.1 : ℕ) < x.2 from h.1) h.2)
  have h2 : ((B ×ˢ σ).filter fun x => x.2 < M.isErasure_ofLinkDiagram.embedding x.1) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun x hx h => by
      rw [Finset.mem_singleton.1 (hσ (Finset.mem_product.1 hx).2)] at h
      exact lt_asymm h (M.old_lt_crossing _)
  exact congrArg₂ (· + ·) (congrArg Finset.card h1) (congrArg Finset.card h2)

/-- A state of a block has the old smoothings. -/
theorem mem_extendedState_iff {σ : Finset (Fin (ofLinkDiagram D').numCrossings)}
    (hσ : σ ⊆ {M.crossing}) (B : Finset (Fin (ofLinkDiagram D).numCrossings))
    (i : Fin D.numCrossings) :
    i ∈ extendedState (D := D) (Function.Embedding.refl _) ∅ B ↔
      M.old i ∈ extendedState (D := D') M.isErasure_ofLinkDiagram.embedding σ B :=
  (iff_of_eq (congrArg (i ∈ ·) (joinState_refl _ B))).trans
    (preimage_joinState (M.isErasure_ofLinkDiagram.embedding_not_mem hσ) B i).symm

/-- Where the loop is not cut off it runs along the strand of the curl. -/
theorem markedCircle_loopPoint {B' : Finset (Fin D'.numCrossings)}
    (h : ¬(M.crossing ∈ B' ↔ (M.s : ℕ) % 2 = 1)) :
    markedCircle M.loopPoint B' =
      markedCircle (.inl (D'.opposite (M.crossing, M.s))) B' := by
  refine (markedCircle_inl_eq_iff B').2 (.trans _ (M.crossing, M.s + 1) _
    (.rel _ _ (Or.inl M.isKink)) (.rel _ _ (Or.inr ?_)))
  show (M.crossing, _) = (M.crossing, M.s + 2)
  refine congrArg (Prod.mk M.crossing) ?_
  by_cases hc : M.crossing ∈ B' <;>
    simp only [hc, if_true, if_false, true_iff, false_iff, not_not] at h ⊢ <;>
    revert h <;> generalize M.s = s <;> revert s <;>
    decide

/-- The strand of either curl goes, in every state, along one old circle. -/
theorem exists_strand_point : ∃ p, ∀ B'' : Finset (Fin D'.numCrossings),
    markedCircle (.inl (D'.opposite (M.crossing, M.s))) B'' = markedCircle (M.curlPoint p) B'' := by
  rcases Nat.mod_two_eq_zero_or_one (M.s : ℕ) with hs | hs
  · exact M.exists_strand hs
  obtain ⟨p, hp⟩ := M.mirror.exists_strand (M.mirror_s_even hs)
  refine ⟨mirrorPoint D p, fun B'' => ?_⟩
  have e : mirrorPoint D' (.inl (D'.mirror.opposite (M.mirror.crossing, M.mirror.s))) =
      .inl (D'.opposite (M.crossing, M.s)) :=
    congrArg Sum.inl (Prod.ext rfl
      ((by decide : ∀ u k : Fin 4, u - k + 2 + k = u + 2) M.s (D'.mirrorShift M.crossing)))
  rw [← e, curlPoint, ← M.mirrorPoint_mapPoint]
  exact (markedCircle_mirrorPoint_iff D' _ _ _).2 (hp _)

/-- The block in which the loop is not cut off is the cube of the diagram without the curl. -/
theorem followsBlock {τ : Finset (Fin (ofLinkDiagram D').numCrossings)}
    (hτ : τ ⊆ {M.crossing}) (hcτ : M.crossing ∈ τ ↔ (M.s : ℕ) % 2 = 0) :
    FollowsBlock M.curlPoint (Function.Embedding.refl _) M.isErasure_ofLinkDiagram.embedding
      ∅ τ := by
  refine ⟨fun _ => Finset.notMem_empty _, M.isErasure_ofLinkDiagram.embedding_not_mem hτ,
    fun B => (M.curlCircles (M.mem_extendedState_iff hτ B)).agree, fun q => ?_⟩
  rcases M.point_cases q with ⟨p, hp⟩ | hq
  · exact ⟨p, fun B => hp _⟩
  · obtain ⟨p, hp⟩ := M.exists_strand_point
    refine ⟨p, fun B => (hq _).trans ((M.markedCircle_loopPoint fun h => ?_).trans (hp _))⟩
    have h' : M.crossing ∈ τ ↔ (M.s : ℕ) % 2 = 1 :=
      (mem_joinState_of_local M.old_ne_crossing).symm.trans h
    rw [hcτ] at h'
    omega

/-- Where the loop is cut off it is another circle than the strand across it. -/
theorem markedCircle_loop_ne_strand (hs : ¬(M.s : ℕ) % 2 = 0) {B : Finset (Fin D.numCrossings)}
    {B' : Finset (Fin D'.numCrossings)} (h : B' = insert M.crossing (B.image M.old)) :
    markedCircle M.loopPoint B' ≠
      markedCircle (.inl (D'.opposite (M.crossing, M.s))) B' := by
  obtain ⟨p, hp⟩ := M.exists_strand_point
  have hB : ∀ i, i ∈ B ↔ M.old i ∈ B' := fun i => by
    rw [h, Finset.mem_insert, Finset.mem_image]
    refine ⟨fun hi => .inr ⟨i, hi, rfl⟩, fun hi => hi.elim (fun e => absurd e (M.old_ne_crossing i))
      fun ⟨j, hj, e⟩ => ?_⟩
    exact M.isErasure_ofLinkDiagram.embedding.injective e ▸ hj
  have hm : M.crossing ∈ B' := h ▸ Finset.mem_insert_self _ _
  rw [hp]
  exact ((M.curlCircles hB).ne_loop (iff_of_true hm (by omega)) p).symm

variable (k : Type*) [CommRing k] (hD : (ofLinkDiagram D).IsPlanar)
  (hD' : (ofLinkDiagram D').IsPlanar)

/-- Where the `1`-smoothing cuts off the loop the retraction is the death below the handle on the
loop less the tube to the strand. -/
theorem retractEntry_of_odd (hs : ¬(M.s : ℕ) % 2 = 0) (B : Finset (Fin D.numCrossings))
    {B' : Finset (Fin D'.numCrossings)} (h : B' = insert M.crossing (B.image M.old)) :
    M.retractEntry k hD hD' B' B =
      (tubeEnd k hD' B' M.loopPoint M.loopPoint -
          tubeEnd k hD' B' M.loopPoint (.inl (D'.opposite (M.crossing, M.s)))) ≫
        pointSurface k hD' hD B' B fun q p => q = M.curlPoint p := by
  refine (if_neg hs).trans ((if_pos h).trans (congrArg (· ≫ _) (congrArg₂ (· - ·) ?_ ?_)))
  · exact pointSurface_handle k hD' B' _
  · exact pointSurface_tube k hD' B' (M.markedCircle_loop_ne_strand hs h)

theorem formalEntry_of_even (hs : (M.s : ℕ) % 2 = 0) (B : Finset (Fin D.numCrossings))
    {B' : Finset (Fin D'.numCrossings)} (h : B' = B.image M.old) :
    M.formalEntry k hD hD' B B' =
      pointSurface k hD hD' B B' (fun p q => q = M.curlPoint p) {M.loopPoint} -
        pointSurface k hD hD' B B' fun p q => q = M.curlPoint p ∨
          (q = M.loopPoint ∧ markedCircle (M.curlPoint p) B' =
            markedCircle (.inl (D'.opposite (M.crossing, M.s))) B') :=
  (if_pos hs).trans (if_pos h)

theorem formalEntry_of_even_ne (hs : (M.s : ℕ) % 2 = 0) (B : Finset (Fin D.numCrossings))
    {B' : Finset (Fin D'.numCrossings)} (h : B' ≠ B.image M.old) :
    M.formalEntry k hD hD' B B' = 0 :=
  (if_pos hs).trans (if_neg h)

theorem formalEntry_of_odd (hs : ¬(M.s : ℕ) % 2 = 0) (B : Finset (Fin D.numCrossings))
    {B' : Finset (Fin D'.numCrossings)} (h : B' = insert M.crossing (B.image M.old)) :
    M.formalEntry k hD hD' B B' = pointSurface k hD hD' B B' fun p q => q = M.curlPoint p :=
  (if_neg hs).trans (if_pos h)

theorem formalEntry_of_odd_ne (hs : ¬(M.s : ℕ) % 2 = 0) (B : Finset (Fin D.numCrossings))
    {B' : Finset (Fin D'.numCrossings)} (h : B' ≠ insert M.crossing (B.image M.old)) :
    M.formalEntry k hD hD' B B' = 0 :=
  (if_neg hs).trans (if_neg h)

/-- A retraction onto the block in which the loop is not cut off, matched with the cube of the
diagram without the curl and with the entries of Bar-Natan's map along the points, gives one of
the brackets. -/
theorem exists_retraction_of_matched {τ : Finset (Fin (ofLinkDiagram D').numCrossings)}
    (hτ : τ ⊆ {M.crossing}) (hcτ : M.crossing ∈ τ ↔ (M.s : ℕ) % 2 = 0)
    (N : LocalMatch (ofLinkDiagram D').toUnorientedVirtualTangleDiagram
      (ofLinkDiagram D).toUnorientedVirtualTangleDiagram M.isErasure_ofLinkDiagram.embedding
      (Function.Embedding.refl _) τ ∅ Empty)
    (T : DeformationRetraction (edgeMatrix k hD') (edgeMatrix k hD))
    (hf : Mat_.SupportedIn (ofLinkDiagram D').stateDegree (ofLinkDiagram D).stateDegree 0 T.f)
    (hg : Mat_.SupportedIn (ofLinkDiagram D).stateDegree (ofLinkDiagram D').stateDegree 0 T.g)
    (hga : IsHomogeneousMatrix ((ofLinkDiagram D).signSum - (ofLinkDiagram D').signSum) T.g)
    (hfa : IsHomogeneousMatrix ((ofLinkDiagram D').signSum - (ofLinkDiagram D).signSum) T.f)
    (hentry : ∀ B B', (((M.followsBlock hτ hcτ).blockIso k hD hD').hom ≫
      (matchedBlockIso k hD' hD N (bijective_joinState_refl _)).hom ≫ T.g) B B' =
        M.formalEntry k hD hD' (extendedState (Function.Embedding.refl _) ∅ B) B')
    (hretr : ∀ B' B, (((T.f ≫ (matchedBlockIso k hD' hD N (bijective_joinState_refl _)).inv) ≫
      ((M.followsBlock hτ hcτ).blockIso k hD hD').inv) ≫
        (wholeBlockIso k hD (bijective_joinState_refl
          (ofLinkDiagram D).toUnorientedVirtualTangleDiagram)).hom) B'
            (extendedState (D := D) (Function.Embedding.refl _) ∅ B) =
        M.retractEntry k hD hD' B' (extendedState (Function.Embedding.refl _) ∅ B)) :
    ∃ R : DeformationRetraction (edgeMatrix k hD') (edgeMatrix k hD),
      (IsDegreeZero k hD hD' R.g ∧ IsHomogeneousMatrix
        ((ofLinkDiagram D).signSum - (ofLinkDiagram D').signSum) R.g) ∧
      (IsDegreeZero k hD' hD R.f ∧ IsHomogeneousMatrix
        ((ofLinkDiagram D').signSum - (ofLinkDiagram D).signSum) R.f) ∧
        (∀ B' B, R.f B' B = M.retractEntry k hD hD' B' B) ∧
          ∀ B B', R.g B B' = M.formalEntry k hD hD' B B' := by
  classical
  let deg := (ofLinkDiagram D).stateDegree
  let S₀ := extendedState (D := D) (Function.Embedding.refl _) ∅
  have hwhole := bijective_joinState_refl (ofLinkDiagram D).toUnorientedVirtualTangleDiagram
  let W := wholeBlockIso k hD hwhole
  let K := (M.followsBlock hτ hcτ).blockIso k hD hD'
  let R := ((T.trans (DeformationRetraction.ofIso (matchedBlockIso k hD' hD N hwhole).symm
      (DeformationRetraction.ofIso _
        (blockEntry_comp_matchedBlockIso hD' hD N hwhole)).comm_g)).trans
    (DeformationRetraction.ofIso K.symm (DeformationRetraction.ofIso K
      ((M.followsBlock hτ hcτ).blockEntry_comp_blockIso k hD hD')).comm_g)).trans
    (DeformationRetraction.ofIso W (blockEntry_comp_wholeBlockIso hD hwhole))
  let dY : Finset (Fin D.numCrossings) → ℤ := fun B => deg (S₀ B)
  obtain ⟨hN, hN'⟩ := supportedIn_matchedBlockIso (k := k) hD' hD N hwhole dY fun B => rfl
  have hW₁ : Mat_.SupportedIn deg dY 0 W.inv :=
    supportedIn_stateSplitting_π (loc := fun _ : Unit => ∅) hD hwhole deg ()
  have hW₂ : Mat_.SupportedIn dY deg 0 W.hom :=
    supportedIn_stateSplitting_ι (loc := fun _ : Unit => ∅) hD hwhole deg ()
  have hK₁ : Mat_.SupportedIn dY dY 0 K.hom :=
    Mat_.supportedIn_diagonal _ fun B => (add_zero _).symm
  have hK₂ : Mat_.SupportedIn dY dY 0 K.inv :=
    Mat_.supportedIn_diagonal _ fun B => (add_zero _).symm
  have hW := isHomogeneousMatrix_stateSplitting (k := k)
    (loc := fun _ : Unit => (∅ : Finset (Fin (ofLinkDiagram D).numCrossings))) hD hwhole ()
  have hM := isHomogeneousMatrix_matchedBlockIso (k := k) hD' hD N hwhole
  have hK : IsHomogeneousMatrix 0 K.hom ∧ IsHomogeneousMatrix 0 K.inv :=
    ⟨diagonal_mem_homDegree fun B => (relabelIso_mem_homDegree _ _).1,
      diagonal_mem_homDegree fun B => (relabelIso_mem_homDegree _ _).2⟩
  refine ⟨R, ⟨hW₁.comp (hK₁.comp (hN.comp hg (add_zero 0)) (add_zero 0)) (add_zero 0),
      hW.1.comp_eq (hK.1.comp_eq (hM.1.comp_eq hga (zero_add _)) (zero_add _)) (zero_add _)⟩,
    ⟨((hf.comp hN' (add_zero 0)).comp hK₂ (add_zero 0)).comp hW₂ (add_zero 0),
      ((hfa.comp_eq hM.2 (add_zero _)).comp_eq hK.2 (add_zero _)).comp_eq hW.2 (add_zero _)⟩,
    fun B' B => ?_, fun B B' => ?_⟩
  · obtain ⟨B, rfl⟩ : ∃ B₀, S₀ B₀ = B := ⟨B, joinState_refl _ B⟩
    exact hretr B' B
  obtain ⟨B, rfl⟩ : ∃ B₀, S₀ B₀ = B := ⟨B, joinState_refl _ B⟩
  exact (π_comp_apply (loc := fun _ : Unit => ∅) (a := ()) _
    (K.hom ≫ (matchedBlockIso k hD' hD N hwhole).hom ≫ T.g) B B' (blockSign_refl _ B)).trans
      (hentry B B')

/-- The retraction where the `0`-smoothing cuts off the loop. -/
theorem exists_retraction_of_even (hs : (M.s : ℕ) % 2 = 0) :
    ∃ R : DeformationRetraction (edgeMatrix k hD') (edgeMatrix k hD),
      (IsDegreeZero k hD hD' R.g ∧ IsHomogeneousMatrix
        ((ofLinkDiagram D).signSum - (ofLinkDiagram D').signSum) R.g) ∧
      (IsDegreeZero k hD' hD R.f ∧ IsHomogeneousMatrix
        ((ofLinkDiagram D').signSum - (ofLinkDiagram D).signSum) R.f) ∧
        (∀ B' B, R.f B' B = M.retractEntry k hD hD' B' B) ∧
          ∀ B B', R.g B B' = M.formalEntry k hD hD' B B' := by
  classical
  let c : Fin (ofLinkDiagram D').numCrossings := M.crossing
  let S₀ := extendedState (D := D) (Function.Embedding.refl _) ∅
  let S := extendedState (D := D') M.isErasure_ofLinkDiagram.embedding
  have hwhole := bijective_joinState_refl (ofLinkDiagram D).toUnorientedVirtualTangleDiagram
  have hS₀ : ∀ B, S₀ B = B := joinState_refl _
  have hS : ∀ σ B, S σ B = B.image M.old ∪ σ := fun σ B =>
    congrArg (· ∪ σ) (Finset.map_eq_image _ _)
  have hn : (ofLinkDiagram D').numNegative = (ofLinkDiagram D).numNegative +
      (if (M.s : ℕ) % 2 = 0 then 0 else 1) := M.numSigns.2
  have h₁ : (insert c ∅ : Finset (Fin (ofLinkDiagram D').numCrossings)) ⊆ {M.crossing} :=
    Finset.singleton_subset_iff.2 (Finset.mem_singleton_self M.crossing)
  have h₀ : (∅ : Finset (Fin (ofLinkDiagram D').numCrossings)) ⊆ {M.crossing} :=
    Finset.empty_subset _
  have hm₁ : M.crossing ∈ (insert c ∅ : Finset (Fin (ofLinkDiagram D').numCrossings)) :=
    Finset.mem_insert_self _ _
  have hm₀ : M.crossing ∉ (∅ : Finset (Fin (ofLinkDiagram D').numCrossings)) :=
    Finset.notMem_empty _
  have hcut := M.isKink_ofLinkDiagram.isCut M.isErasure_ofLinkDiagram (σ := ∅) (τ := insert c ∅)
    (iff_of_false hm₀ (by omega)) (iff_of_true hm₁ hs)
  let M₁ := hcut.localMatch (M.isErasure_ofLinkDiagram.embedding_not_mem h₀)
    (M.isErasure_ofLinkDiagram.embedding_not_mem h₁)
  let N := M.isKink_ofLinkDiagram.straightMatch (τ := insert c ∅) M.isErasure_ofLinkDiagram h₁
    (iff_of_true hm₁ hs)
  obtain ⟨T, hTf, hTg, hf, hg, -⟩ := exists_retraction_of_merge (k := k) hD' hD M.old_ne_crossing
    (Finset.notMem_empty c) M.isErasure_ofLinkDiagram.bijective_joinState hwhole
    (by simp [hs] at hn ⊢; omega)
    M₁ N (inl (c, M.s)) fun B h =>
      hcut.stateSaddle_eq_mergeAt hD' _ _ (Finset.covBy_insert (Finset.notMem_empty c)) h
  have hp : (ofLinkDiagram D').numPositive = (ofLinkDiagram D).numPositive +
      (if (M.s : ℕ) % 2 = 0 then 1 else 0) := M.numSigns.1
  have ha : (ofLinkDiagram D).signSum - (ofLinkDiagram D').signSum = -1 ∧
      (ofLinkDiagram D').signSum - (ofLinkDiagram D).signSum = 1 := by
    simp [hs] at hp hn
    simp only [VirtualTangleDiagram.signSum]
    omega
  have hV := isHomogeneousMatrix_stateSplitting (k := k)
    (loc := fun a => bif a then insert c ∅ else ∅) hD'
    M.isErasure_ofLinkDiagram.bijective_joinState false
  have hN := isHomogeneousMatrix_matchedBlockIso (k := k) hD' hD N hwhole
  have hga : IsHomogeneousMatrix (-1) T.g := by
    rw [hTg]
    exact hN.2.comp_eq ((M₁.isHomogeneousMatrix_split_sub (inl (c, M.s)) _).comp_eq hV.2
      (add_zero _)) (zero_add _)
  have hfa : IsHomogeneousMatrix 1 T.f := by
    have hu : IsHomogeneousMatrix 1 (Mat_.diagonal fun B =>
        (M₁.iso (k := k) hD' hD' B).hom ≫ UndottedCob.cap k _) :=
      diagonal_mem_homDegree fun B => zero_add (1 : ℤ) ▸
        UndottedCob.comp_mem_homDegree (relabelIso_mem_homDegree _ _).1 (cap_mem_homDegree _)
    rw [hTf]
    exact (hV.1.comp_eq hu (zero_add _)).comp_eq hN.1 (add_zero _)
  refine M.exists_retraction_of_matched k hD hD' (τ := insert c ∅) h₁
    (iff_of_true hm₁ hs) N T hf hg (ha.1.symm ▸ hga) (ha.2.symm ▸ hfa) (fun B B' => ?_)
    fun B' B => ?_
  rotate_left
  · let F := M.followsBlock (τ := insert c ∅) h₁ (iff_of_true hm₁ hs)
    let W := wholeBlockIso k hD hwhole
    let V := stateSplitting (loc := fun a => bif a then insert c ∅ else ∅) k hD'
      M.isErasure_ofLinkDiagram.bijective_joinState
    let f := fun B => ((M₁.iso (k := k) hD' hD' B).hom ≫ UndottedCob.cap k _) ≫
      (F.iso k hD hD' B).inv
    have hX : ((T.f ≫ (matchedBlockIso k hD' hD N hwhole).inv) ≫ (F.blockIso k hD hD').inv) ≫
        W.hom = V.π false ≫ Mat_.diagonal f ≫ W.hom := by
      refine (congrArg (fun g => ((g ≫ _) ≫ _) ≫ _) hTf).trans ?_
      refine (comp_iso_cancel _ _ (matchedBlockIso k hD' hD N hwhole) _ _).trans ?_
      exact congrArg (fun g => V.π false ≫ g ≫ W.hom) (Mat_.diagonal_comp_diagonal _ _)
    refine (congrFun (congrFun hX B') (S₀ B)).trans ?_
    have hA : S ∅ B = (S₀ B).image M.old :=
      (hS ∅ B).trans ((Finset.union_empty _).trans
        (congrArg (Finset.image M.old) (hS₀ B).symm))
    refine Eq.trans ?_ (if_pos hs).symm
    by_cases h1 : B' = S ∅ B
    swap
    · refine (π_comp_diagonal_comp_ι_apply_of_ne
        (loc := fun a => bif a then insert c ∅ else ∅) (a := false) (loc₀ := fun _ => ∅)
        M.isErasure_ofLinkDiagram.bijective_joinState hwhole f B h1).trans ?_
      exact (if_neg fun e => h1 (e.trans hA.symm)).symm
    subst h1
    refine (π_comp_diagonal_comp_ι_apply
      (loc := fun a => bif a then insert c ∅ else ∅) (a := false) (loc₀ := fun _ => ∅)
      M.isErasure_ofLinkDiagram.bijective_joinState hwhole f B (M.blockSign_eq_zero h₀ B)
      (blockSign_refl _ B)).trans ?_
    have hA' : M.crossing ∉ S ∅ B := (mem_joinState_of_local M.old_ne_crossing).not.2 hm₀
    refine Eq.trans ?_ (if_pos hA).symm
    exact relabel_comp_cap k hD hD' (F.circleEquiv hD hD' B)
      (F.circleEquiv_closedCircleOf hD hD' B) (Cobordism.matching_eq_of_isEmpty _ _)
      (M₁.circleEquiv hD' hD' B) (M₁.matching_eq hD' hD' B) M.loopPoint
      (fun q hq => hcut.circleEquiv_of_ne _ _ hD' B hq)
      ((M.curlCircles (M.mem_extendedState_iff h₀ B)).ne_loop (iff_of_false hA' (by omega)))
  let F := M.followsBlock (τ := insert c ∅) h₁ (iff_of_true hm₁ hs)
  let R₁ := fun B => M₁.iso (k := k) hD' hD' B
  let x := fun B => stateAtom hD' (S (insert c ∅) B) (inl (c, M.s))
  let core := fun B => (F.iso k hD hD' B).hom ≫ (UndottedCob.split k _ (x B) -
      UndottedCob.split k _ (x B) ≫ UndottedCob.merge k _ (x B) ≫ UndottedCob.cup k _) ≫
        (R₁ B).inv
  have hX : (F.blockIso k hD hD').hom ≫ (matchedBlockIso k hD' hD N hwhole).hom ≫ T.g =
      Mat_.diagonal core ≫
        (stateSplitting (loc := fun a => bif a then insert c ∅ else ∅) k hD'
           M.isErasure_ofLinkDiagram.bijective_joinState).ι false := by
    rw [hTg]
    refine (congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc _ _)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_))
    exact M₁.diagonal_comp_split_sub M.old_ne_crossing (Finset.notMem_empty c) (fun B h =>
      hcut.stateSaddle_eq_mergeAt hD' _ _ (Finset.covBy_insert (Finset.notMem_empty c)) h)
      fun B => (F.iso k hD hD' B).hom
  refine (congrFun (congrFun hX B) B').trans ?_
  have hA : S ∅ B = (S₀ B).image M.old :=
    (hS ∅ B).trans ((Finset.union_empty _).trans
      (congrArg (Finset.image M.old) (hS₀ B).symm))
  by_cases h1 : B' = S ∅ B
  swap
  · refine (diagonal_comp_ι_apply_of_ne (loc := fun a => bif a then insert c ∅ else ∅) (a := false)
      M.isErasure_ofLinkDiagram.bijective_joinState _ B h1).trans ?_
    exact (M.formalEntry_of_even_ne k hD hD' hs (S₀ B) fun e => h1 (e.trans hA.symm)).symm
  subst h1
  refine (diagonal_comp_ι_apply (loc := fun a => bif a then insert c ∅ else ∅) (a := false)
      M.isErasure_ofLinkDiagram.bijective_joinState _ B (M.blockSign_eq_zero h₀ B)).trans ?_
  obtain ⟨p₁, hp₁⟩ := M.exists_strand_point
  have hU : M.crossing ∈ S (insert c ∅) B := (mem_joinState_of_local M.old_ne_crossing).2 hm₁
  have hA' : M.crossing ∉ S ∅ B :=
    (mem_joinState_of_local M.old_ne_crossing).not.2 hm₀
  have hC := M.curlCircles (M.mem_extendedState_iff h₀ B)
  have hoff := hC.ne_loop (iff_of_false hA' (by omega))
  have hx : x B = inl (closedCircleOf hD' (S (insert c ∅) B) (M.curlPoint p₁)) := by
    refine ((dif_neg (fun ⟨i, _⟩ => i.elim0) : x B = _)).trans ?_
    exact congrArg inl ((closedCircleOf_eq_iff_markedCircle hD' M.loopPoint _).2
      ((M.markedCircle_loopPoint fun h => by have := h.1 hU; omega).trans (hp₁ _)))
  show (F.iso k hD hD' B).hom ≫ _ ≫ _ = _
  rw [← UndottedCob.torus_sub_split, hx, Preadditive.sub_comp, Preadditive.comp_sub,
    ← Category.assoc, ← Category.assoc]
  refine (congrArg₂ (· - ·)
    (relabel_comp_torus k hD hD' (F.circleEquiv hD hD' B)
      (F.circleEquiv_closedCircleOf hD hD' B) (Cobordism.matching_eq_of_isEmpty _ _)
      (M₁.circleEquiv hD' hD' B) (M₁.matching_eq hD' hD' B) M.loopPoint
      (hcut.circleEquiv_small _ _ hD' B) (fun q hq => hcut.circleEquiv_of_ne _ _ hD' B hq) hoff)
    (relabel_comp_split k hD hD' (F.circleEquiv hD hD' B)
      (F.circleEquiv_closedCircleOf hD hD' B) (Cobordism.matching_eq_of_isEmpty _ _)
      (M₁.circleEquiv hD' hD' B) (M₁.matching_eq hD' hD' B) M.loopPoint
      (hcut.circleEquiv_small _ _ hD' B) (fun q hq => hcut.circleEquiv_of_ne _ _ hD' B hq) hoff
      p₁)).trans ?_
  refine Eq.trans ?_ (M.formalEntry_of_even k hD hD' hs (S₀ B) hA).symm
  refine congrArg₂ (· - ·) rfl (congrArg (fun L => pointSurface k hD hD' _ _ L)
    (funext fun p => funext fun q => propext ?_))
  refine or_congr_right (and_congr_right fun _ => ?_)
  rw [hp₁]
  exact (hC.agree p p₁).symm

/-- The retraction where the `1`-smoothing cuts off the loop. -/
theorem exists_retraction_of_odd (hs : (M.s : ℕ) % 2 = 1) :
    ∃ R : DeformationRetraction (edgeMatrix k hD') (edgeMatrix k hD),
      (IsDegreeZero k hD hD' R.g ∧ IsHomogeneousMatrix
        ((ofLinkDiagram D).signSum - (ofLinkDiagram D').signSum) R.g) ∧
      (IsDegreeZero k hD' hD R.f ∧ IsHomogeneousMatrix
        ((ofLinkDiagram D').signSum - (ofLinkDiagram D).signSum) R.f) ∧
        (∀ B' B, R.f B' B = M.retractEntry k hD hD' B' B) ∧
          ∀ B B', R.g B B' = M.formalEntry k hD hD' B B' := by
  classical
  let c : Fin (ofLinkDiagram D').numCrossings := M.crossing
  let S₀ := extendedState (D := D) (Function.Embedding.refl _) ∅
  let S := extendedState (D := D') M.isErasure_ofLinkDiagram.embedding
  have hwhole := bijective_joinState_refl (ofLinkDiagram D).toUnorientedVirtualTangleDiagram
  have hS₀ : ∀ B, S₀ B = B := joinState_refl _
  have hS : ∀ σ B, S σ B = B.image M.old ∪ σ := fun σ B =>
    congrArg (· ∪ σ) (Finset.map_eq_image _ _)
  have hn : (ofLinkDiagram D').numNegative = (ofLinkDiagram D).numNegative +
      (if (M.s : ℕ) % 2 = 0 then 0 else 1) := M.numSigns.2
  have h₁ : (insert c ∅ : Finset (Fin (ofLinkDiagram D').numCrossings)) ⊆ {M.crossing} :=
    Finset.singleton_subset_iff.2 (Finset.mem_singleton_self M.crossing)
  have h₀ : (∅ : Finset (Fin (ofLinkDiagram D').numCrossings)) ⊆ {M.crossing} :=
    Finset.empty_subset _
  have hm₁ : M.crossing ∈ (insert c ∅ : Finset (Fin (ofLinkDiagram D').numCrossings)) :=
    Finset.mem_insert_self _ _
  have hm₀ : M.crossing ∉ (∅ : Finset (Fin (ofLinkDiagram D').numCrossings)) :=
    Finset.notMem_empty _
  have hcut := M.isKink_ofLinkDiagram.isCut M.isErasure_ofLinkDiagram (σ := insert c ∅) (τ := ∅)
    (iff_of_true hm₁ hs) (iff_of_false hm₀ (by omega))
  let M₁ := hcut.localMatch (M.isErasure_ofLinkDiagram.embedding_not_mem h₁)
    (M.isErasure_ofLinkDiagram.embedding_not_mem h₀)
  let N := M.isKink_ofLinkDiagram.straightMatch (τ := ∅) M.isErasure_ofLinkDiagram h₀
    (iff_of_false hm₀ (by omega))
  obtain ⟨T, hTf, hTg, hf, hg, -⟩ := exists_retraction_of_split (k := k) hD' hD M.old_ne_crossing
    (Finset.notMem_empty c) M.isErasure_ofLinkDiagram.bijective_joinState hwhole
    (by simp [hs] at hn ⊢; omega)
    M₁ N (inl (c, M.s)) fun B h =>
      hcut.stateSaddle_comp_relabel hD' _ _ (Finset.covBy_insert (Finset.notMem_empty c)) h
  have hp : (ofLinkDiagram D').numPositive = (ofLinkDiagram D).numPositive +
      (if (M.s : ℕ) % 2 = 0 then 1 else 0) := M.numSigns.1
  have ha : (ofLinkDiagram D).signSum - (ofLinkDiagram D').signSum = 1 ∧
      (ofLinkDiagram D').signSum - (ofLinkDiagram D).signSum = -1 := by
    simp [hs] at hp hn
    simp only [VirtualTangleDiagram.signSum]
    omega
  have hV := isHomogeneousMatrix_stateSplitting (k := k)
    (loc := fun a => bif a then insert c ∅ else ∅) hD'
    M.isErasure_ofLinkDiagram.bijective_joinState true
  have hN := isHomogeneousMatrix_matchedBlockIso (k := k) hD' hD N hwhole
  have hga : IsHomogeneousMatrix 1 T.g := by
    have hu : IsHomogeneousMatrix 1 (Mat_.diagonal fun B =>
        UndottedCob.cup k _ ≫ (M₁.iso (k := k) hD' hD' B).inv) :=
      diagonal_mem_homDegree fun B => add_zero (1 : ℤ) ▸
        UndottedCob.comp_mem_homDegree (cup_mem_homDegree _) (relabelIso_mem_homDegree _ _).2
    rw [hTg]
    exact hN.2.comp_eq (hu.comp_eq hV.2 (add_zero _)) (zero_add _)
  have hfa : IsHomogeneousMatrix (-1) T.f := by
    rw [hTf]
    exact (hV.1.comp_eq (M₁.isHomogeneousMatrix_merge_sub (inl (c, M.s)) _) (zero_add _)).comp_eq
      hN.1 (add_zero _)
  refine M.exists_retraction_of_matched k hD hD' (τ := ∅) h₀
    (iff_of_false hm₀ (by omega)) N T hf hg (ha.1.symm ▸ hga) (ha.2.symm ▸ hfa) (fun B B' => ?_)
    fun B' B => ?_
  rotate_left
  · let F := M.followsBlock (τ := ∅) h₀ (iff_of_false hm₀ (by omega))
    let W := wholeBlockIso k hD hwhole
    let V := stateSplitting (loc := fun a => bif a then insert c ∅ else ∅) k hD'
      M.isErasure_ofLinkDiagram.bijective_joinState
    let x := fun B => stateAtom hD' (S ∅ B) (inl (c, M.s))
    let f := fun B => ((M₁.iso (k := k) hD' hD' B).hom ≫ (UndottedCob.merge k _ (x B) -
      UndottedCob.cap k _ ≫ UndottedCob.split k _ (x B) ≫ UndottedCob.merge k _ (x B))) ≫
        (F.iso k hD hD' B).inv
    have hX : ((T.f ≫ (matchedBlockIso k hD' hD N hwhole).inv) ≫ (F.blockIso k hD hD').inv) ≫
        W.hom = V.π true ≫ Mat_.diagonal f ≫ W.hom := by
      refine (congrArg (fun g => ((g ≫ _) ≫ _) ≫ _) hTf).trans ?_
      refine (comp_iso_cancel _ _ (matchedBlockIso k hD' hD N hwhole) _ _).trans ?_
      exact congrArg (fun g => V.π true ≫ g ≫ W.hom) ((congrArg (· ≫ _)
        (M₁.merge_sub_eq_diagonal M.old_ne_crossing (Finset.notMem_empty c) fun B h =>
          hcut.stateSaddle_comp_relabel hD' _ _ (Finset.covBy_insert (Finset.notMem_empty c))
            h)).trans (Mat_.diagonal_comp_diagonal _ _))
    refine (congrFun (congrFun hX B') (S₀ B)).trans ?_
    have hA : S (insert c ∅) B = insert M.crossing ((S₀ B).image M.old) :=
      ((hS (insert c ∅) B).trans (Finset.union_singleton ..)).trans
        (congrArg (fun X => insert M.crossing (Finset.image M.old X)) (hS₀ B).symm)
    have hne : ¬(M.s : ℕ) % 2 = 0 := by omega
    by_cases h1 : B' = S (insert c ∅) B
    swap
    · refine (π_comp_diagonal_comp_ι_apply_of_ne
        (loc := fun a => bif a then insert c ∅ else ∅) (a := true) (loc₀ := fun _ => ∅)
        M.isErasure_ofLinkDiagram.bijective_joinState hwhole f B h1).trans ?_
      exact ((if_neg hne).trans (if_neg fun e => h1 (e.trans hA.symm))).symm
    subst h1
    refine (π_comp_diagonal_comp_ι_apply
      (loc := fun a => bif a then insert c ∅ else ∅) (a := true) (loc₀ := fun _ => ∅)
      M.isErasure_ofLinkDiagram.bijective_joinState hwhole f B (M.blockSign_eq_zero h₁ B)
      (blockSign_refl _ B)).trans ?_
    obtain ⟨p₁, hp₁⟩ := M.exists_strand_point
    have hU : M.crossing ∉ S ∅ B := (mem_joinState_of_local M.old_ne_crossing).not.2 hm₀
    have hA' : M.crossing ∈ S (insert c ∅) B := (mem_joinState_of_local M.old_ne_crossing).2 hm₁
    have hx : x B = inl (closedCircleOf hD' (S ∅ B) (M.curlPoint p₁)) := by
      refine ((dif_neg (fun ⟨i, _⟩ => i.elim0) : x B = _)).trans ?_
      exact congrArg inl ((closedCircleOf_eq_iff_markedCircle hD' M.loopPoint _).2
        ((M.markedCircle_loopPoint fun h => hU (h.2 hs)).trans (hp₁ _)))
    refine Eq.trans ?_ (M.retractEntry_of_odd k hD hD' hne (S₀ B) hA).symm
    simp only [f, hx]
    rw [tubeEnd_congr (p' := M.loopPoint) rfl (hp₁ _)]
    exact relabel_comp_merge_sub k hD hD' (F.circleEquiv hD hD' B)
      (F.circleEquiv_closedCircleOf hD hD' B) (Cobordism.matching_eq_of_isEmpty _ _)
      (M₁.circleEquiv hD' hD' B) (M₁.matching_eq hD' hD' B) M.loopPoint
      (hcut.circleEquiv_small _ _ hD' B) (fun q hq => hcut.circleEquiv_of_ne _ _ hD' B hq)
      ((M.curlCircles (M.mem_extendedState_iff h₁ B)).ne_loop (iff_of_true hA' hs)) p₁
  let F := M.followsBlock (τ := ∅) h₀ (iff_of_false hm₀ (by omega))
  have hX : (F.blockIso k hD hD').hom ≫ (matchedBlockIso k hD' hD N hwhole).hom ≫ T.g =
      Mat_.diagonal (fun B => (F.iso k hD hD' B).hom ≫ UndottedCob.cup k _ ≫
        (M₁.iso (k := k) hD' hD' B).inv) ≫
        (stateSplitting (loc := fun a => bif a then insert c ∅ else ∅) k hD'
           M.isErasure_ofLinkDiagram.bijective_joinState).ι true := by
    rw [hTg]
    exact (congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc _ _)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        (Mat_.diagonal_comp_diagonal _ _)))
  refine (congrFun (congrFun hX B) B').trans ?_
  have hA : S (insert c ∅) B = insert M.crossing ((S₀ B).image M.old) :=
    ((hS (insert c ∅) B).trans (Finset.union_singleton ..)).trans
      (congrArg (fun X => insert M.crossing (Finset.image M.old X)) (hS₀ B).symm)
  have hne : ¬(M.s : ℕ) % 2 = 0 := by omega
  by_cases h1 : B' = S (insert c ∅) B
  swap
  · refine (diagonal_comp_ι_apply_of_ne (loc := fun a => bif a then insert c ∅ else ∅) (a := true)
      M.isErasure_ofLinkDiagram.bijective_joinState _ B h1).trans ?_
    exact (M.formalEntry_of_odd_ne k hD hD' hne (S₀ B) fun e => h1 (e.trans hA.symm)).symm
  subst h1
  refine (diagonal_comp_ι_apply (loc := fun a => bif a then insert c ∅ else ∅) (a := true)
      M.isErasure_ofLinkDiagram.bijective_joinState _ B (M.blockSign_eq_zero h₁ B)).trans ?_
  have hA' : M.crossing ∈ S (insert c ∅) B := (mem_joinState_of_local M.old_ne_crossing).2 hm₁
  have hC := M.curlCircles (M.mem_extendedState_iff h₁ B)
  refine Eq.trans ?_ (M.formalEntry_of_odd k hD hD' hne (S₀ B) hA).symm
  refine Eq.trans ?_ (relabel_comp_cup k hD hD' (F.circleEquiv hD hD' B)
    (F.circleEquiv_closedCircleOf hD hD' B) (Cobordism.matching_eq_of_isEmpty _ _)
    (M₁.circleEquiv hD' hD' B) (M₁.matching_eq hD' hD' B) M.loopPoint
    (fun q hq => hcut.circleEquiv_of_ne _ _ hD' B hq) (hC.ne_loop (iff_of_true hA' hs)))
  exact (Category.assoc _ _ _).symm

/-- The bracket of the diagram with the curl retracts onto that of the diagram without it, with
the entries of Bar-Natan's map as inclusion, by matrices of the degree of the change of signs. -/
theorem exists_retraction :
    ∃ R : DeformationRetraction (edgeMatrix k hD') (edgeMatrix k hD),
      (IsDegreeZero k hD hD' R.g ∧ IsHomogeneousMatrix
        ((ofLinkDiagram D).signSum - (ofLinkDiagram D').signSum) R.g) ∧
      (IsDegreeZero k hD' hD R.f ∧ IsHomogeneousMatrix
        ((ofLinkDiagram D').signSum - (ofLinkDiagram D).signSum) R.f) ∧
        (∀ B' B, R.f B' B = M.retractEntry k hD hD' B' B) ∧
          ∀ B B', R.g B B' = M.formalEntry k hD hD' B B' :=
  (Nat.mod_two_eq_zero_or_one (M.s : ℕ)).elim (M.exists_retraction_of_even k hD hD')
    (M.exists_retraction_of_odd k hD hD')

/-- Bar-Natan's maps `F` and `G` of a first move exist, of the degrees of the change of signs. -/
theorem exists_isFormalMoveMap :
    (∃ φ, (ReidemeisterMove.one M).IsFormalMoveMap k hD hD' φ ∧
      IsHomogeneousMap ((ofLinkDiagram D).signSum - (ofLinkDiagram D').signSum) φ) ∧
      ∃ φ, (ReidemeisterMove.one M).IsFormalInverseMoveMap k hD hD' φ ∧
        IsHomogeneousMap ((ofLinkDiagram D').signSum - (ofLinkDiagram D).signSum) φ := by
  obtain ⟨R, ⟨hg, hgh⟩, ⟨hf, hfh⟩, hretr, hentry⟩ := M.exists_retraction k hD hD'
  obtain ⟨φ, hφ⟩ := exists_hom_of_matrix hg R.comm_g
  obtain ⟨ψ, hψ⟩ := exists_hom_of_matrix hf R.comm_f
  refine ⟨⟨φ, fun r B B' => (hφ r B B').trans (hentry _ _), fun r B B' => ?_⟩, ψ,
    fun r B' B => (hψ r B' B).trans (hretr _ _), fun r B B' => ?_⟩
  · exact (congrArg (· ∈ UndottedCob.homDegree k _ _ _) (hφ r B B')).mpr (hgh _ _)
  · exact (congrArg (· ∈ UndottedCob.homDegree k _ _ _) (hψ r B B')).mpr (hfh _ _)

end Canon.LinkHomology.ReidemeisterOneData

namespace Canon.LinkHomology.ReidemeisterMove

open BarNatan UnorientedVirtualTangleDiagram VirtualTangleDiagram CategoryTheory

/-- Bar-Natan's `G` splits his `F`, entry by entry: `GF = I`. -/
theorem IsFormalInverseMoveMap.split_one {k : Type*} [CommRing k] {D D' : LinkDiagram}
    {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}
    {M : ReidemeisterOneData D D'}
    {ψ : (ofLinkDiagram D').bracket k hD' ⟶ (ofLinkDiagram D).bracket k hD}
    (h : (one M).IsFormalInverseMoveMap k hD hD' ψ) (r : ℤ) (B B₁ : (ofLinkDiagram D).Layer r) :
    ∑ A, M.formalEntry k hD hD' (layerState B) (layerState A) ≫
        chainEntry k hD' hD ψ r A B₁ = chainEntry k hD hD (𝟙 _) r B B₁ := by
  obtain ⟨R, ⟨hg, -⟩, -, hretr, hentry⟩ := M.exists_retraction k hD hD'
  refine (Finset.sum_congr rfl fun A _ => congrArg₂ (· ≫ ·) (hentry _ _).symm
    ((h r A B₁).trans (hretr _ _).symm)).trans ?_
  exact (sum_layer_comp R.f hg B (layerState B₁)).trans
    ((congrFun (congrFun R.g_f _) _).trans (chainEntry_id B B₁).symm)

end Canon.LinkHomology.ReidemeisterMove
