import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.FirstMove
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.FlippedCircle
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.StateEntry
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.StepLabels
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.FirstMove

/-!
# The formal entries of a first move are units times its surfaces

Let the two comparisons be coloured ones whose colours agree on the old points. For a negative
kink the surface of the move is coloured, so it is a unit times the curtains with a disc. For a
positive kink the loop has the other colour than the strand beside it; with the loop reversed the
surface is coloured, and reversing it back gives the split less the curtains with a punctured
torus.

## Main results

* `ClarkMorrisonWalker.FormalComparison.exists_unit_entry_formalEntry_one`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open CategoryTheory BarNatan LinkHomology Sum UnorientedVirtualTangleDiagram DisorientedSurface
open VirtualTangleDiagram (ofLinkDiagram)

variable {D D' : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar}
  {hD' : (ofLinkDiagram D').IsPlanar} (M : ReidemeisterOneData D D')
  {B : Finset (Fin D.numCrossings)} {k : PointColouring D} {k' : PointColouring D'}

namespace KinkPoints

/-- An old point is linked to itself, and for a split those on the strand also to the loop. -/
def splitLink (P : MarkedPoint D.toUnorientedDiagram) (Q : MarkedPoint D'.toUnorientedDiagram) :
    Prop :=
  Q = M.curlPoint P ∨ (Q = M.loopPoint ∧
    markedCircle (M.curlPoint P) (kinkState M B) = markedCircle (M.strandPoint) (kinkState M B))

/-- An old point linked to itself. -/
abbrev oldLink (P : MarkedPoint D.toUnorientedDiagram) (Q : MarkedPoint D'.toUnorientedDiagram) :
    Prop :=
  Q = M.curlPoint P

variable (hD') in
/-- The circle of the loop. -/
abbrev loopCircle : (stateSmoothing hD' (kinkState M B)).Circle :=
  closedCircleOf hD' (kinkState M B) (M.loopPoint)

theorem curlCircles_kinkState : M.CurlCircles B (kinkState M B) True := by
  have h := M.curlCircles (B := B) (B' := kinkState M B) fun c => (old_mem_kinkState_iff M B c).symm
  rwa [eq_true (show M.crossing ∈ kinkState M B ↔ (M.s : ℕ) % 2 = 1 by
    rw [crossing_mem_kinkState_iff, isPositive_crossing, decide_eq_false_iff_not]; omega)] at h

/-- The old circles are not the loop. -/
theorem closedCircleOf_oldPoint_ne (P : MarkedPoint D.toUnorientedDiagram) :
    closedCircleOf hD' (kinkState M B) (M.curlPoint P) ≠ loopCircle hD' M := fun h =>
  (curlCircles_kinkState M).ne_loop trivial P ((closedCircleOf_eq_iff_markedCircle hD' _ _).1 h)

/-- Old points share a circle as before. -/
theorem closedCircleOf_oldPoint_iff (P Q : MarkedPoint D.toUnorientedDiagram) :
    closedCircleOf hD' (kinkState M B) (M.curlPoint P) =
        closedCircleOf hD' (kinkState M B) (M.curlPoint Q) ↔
      closedCircleOf hD B P = closedCircleOf hD B Q := by
  rw [closedCircleOf_eq_iff_markedCircle, closedCircleOf_eq_iff_markedCircle]
  exact (curlCircles_kinkState M).agree P Q

/-- The strand beside the loop is on an old circle. -/
theorem exists_closedCircleOf_beside (B : Finset (Fin D.numCrossings)) :
    ∃ P, cutSetoid D' (IsDisorientedAt D' (kinkState M B)) (M.curlPoint P) (besidePoint M) ∧
      closedCircleOf hD' (kinkState M B) (M.curlPoint P) =
        closedCircleOf hD' (kinkState M B) (besidePoint M) := by
  obtain ⟨P, hP⟩ := exists_oldPoint_beside M (P' := IsDisorientedAt D' (kinkState M B))
  exact ⟨P, hP, closedCircleOf_eq_of_cutSetoid hP⟩

/-- Labels extend over the surface of the move exactly if they agree on cells of linked circles,
the links being the old points and, for a positive kink, also the split. -/
theorem isLabelledBy_kinkSurface_iff
    (R : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram → Prop)
    (hold : ∀ P, R P (M.curlPoint P))
    (hsplit : D'.isPositive M.crossing = true → ∃ P, R P (M.loopPoint) ∧
      closedCircleOf hD' (kinkState M B) (M.curlPoint P) =
        closedCircleOf hD' (kinkState M B) (besidePoint M))
    (hR : ∀ P Q, R P Q → Q = M.curlPoint P ∨ (D'.isPositive M.crossing = true ∧
      Q = M.loopPoint ∧ closedCircleOf hD' (kinkState M B) (M.curlPoint P) =
        closedCircleOf hD' (kinkState M B) (besidePoint M)))
    (a : (disorientedSmoothing D B).Circle ⊕ StateMark D B → Bool)
    (b : (disorientedSmoothing D' (kinkState M B)).Circle ⊕ StateMark D' (kinkState M B) → Bool) :
    (kinkSurface M B).IsLabelledBy a b ↔
      ∀ c c', Cobordism.linkClass (circleLink hD hD' R)
            (cellCircle hD hD' (B := B) (B' := kinkState M B) c) =
          Cobordism.linkClass (circleLink hD hD' R) (cellCircle hD hD' c') →
        Sum.elim (cellLabel a) (cellLabel b) c = Sum.elim (cellLabel a) (cellLabel b) c' := by
  let G : MarkedPoint D'.toUnorientedDiagram →
      Finset (Atom (stateSmoothing hD B) (stateSmoothing hD' (kinkState M B))) := fun e =>
    Cobordism.linkClass (circleLink hD hD' R) (inr (inl (closedCircleOf hD' (kinkState M B) e)))
  have hend : ∀ e z, IsEndAt (oldAt M) some e z →
      Cobordism.linkClass (circleLink hD hD' R) (endCircle hD hD' z) = G e := by
    rintro e (P | Q) hz
    · obtain rfl := (oldAt_eq_some_iff M).1 hz
      exact Cobordism.linkClass_eq_of_link _ ⟨P, _, hold P, rfl, rfl⟩
    · obtain rfl := Option.some.inj hz
      rfl
  have hG : kinkSetoid M B ≤ Setoid.ker G := by
    refine sup_le (fun x y h => congrArg (fun C => Cobordism.linkClass _ (inr (inl C)))
      (closedCircleOf_eq_of_cutSetoid h)) (Setoid.eqvGen_le ?_)
    rintro x y ⟨hp, rfl, rfl⟩
    obtain ⟨P, hP, he⟩ := hsplit hp
    refine Setoid.ker_def.2 ?_
    show Cobordism.linkClass _ _ = Cobordism.linkClass _ _
    rw [← he]
    exact ((Cobordism.linkClass_eq_of_link _
      ⟨P, _, hP, rfl, rfl⟩).symm.trans (Cobordism.linkClass_eq_of_link _ ⟨P, _, hold P, rfl, rfl⟩))
  refine (isPointSurface_kinkSurface M B).isLabelledBy_iff (circleLink hD hD' R)
    (fun e e' z z' he hz hz' => (hend e z hz).trans ((Setoid.ker_def.1 (hG he)).trans
      (hend e' z' hz').symm)) ?_ a b
  rintro _ _ ⟨P, Q, hPQ, rfl, rfl⟩
  rcases hR P Q hPQ with rfl | ⟨hp, rfl, hb⟩
  · exact ⟨_, _, P, _, Setoid.refl' _ _, (oldAt_eq_some_iff M).2 rfl, rfl, rfl, rfl⟩
  · obtain ⟨P₁, h₁, he₁⟩ := exists_closedCircleOf_beside M (hD' := hD') B
    refine ⟨M.curlPoint P₁, M.loopPoint, P₁, M.loopPoint, Setoid.trans' _
      ((le_sup_left : _ ≤ kinkSetoid M B) h₁) ((le_sup_right : loopJoin M ≤ kinkSetoid M B)
        (.symm _ _ (.rel _ _ ⟨hp, rfl, rfl⟩))), (oldAt_eq_some_iff M).2 rfl, rfl,
      (closedCircleOf_oldPoint_iff M P₁ P).1 (he₁.trans hb.symm), rfl⟩

/-- The surface of the move is undotted and spanned. -/
theorem isUndotted_spans_kinkSurface :
    (kinkSurface M B).IsUndotted ∧ (kinkSurface M B).Spans :=
  ⟨(isPointSurface_kinkSurface M B).isUndotted, spans_stateSurface _⟩

/-- The curtains with a disc on the loop have Euler characteristic one. -/
theorem degree_spanned_oldLink :
    (Cobordism.spanned (S := stateSmoothing hD B) (T := stateSmoothing hD' (kinkState M B))
      (circleLink hD hD' (oldLink M)) fun _ => 0).degree = 1 := by
  set T := stateSmoothing hD' (kinkState M B)
  have hf : ∀ C : (stateSmoothing hD B).Circle, ∃ C' : T.Circle,
      circleLink hD hD' (oldLink M) C C' := fun C => by
    obtain ⟨P, rfl⟩ := closedCircleOf_surjective hD C
    exact ⟨_, P, _, rfl, rfl, rfl⟩
  choose f hf using hf
  have hL : ∀ C C', circleLink hD hD' (oldLink M) C C' ↔ f C = C' := fun C C' => by
    obtain ⟨P, Q, rfl, hC, hC'⟩ := hf C
    refine ⟨?_, fun e => e ▸ ⟨P, _, rfl, hC, hC'⟩⟩
    rintro ⟨P₂, Q₂, rfl, hC₂, rfl⟩
    rw [← hC']
    exact (closedCircleOf_oldPoint_iff M P P₂).2 (hC.trans hC₂.symm)
  have hinj : Function.Injective f := fun C C₂ e => by
    obtain ⟨P, Q, rfl, hC, hC'⟩ := hf C
    obtain ⟨P₂, Q₂, rfl, hC₂, hC₂'⟩ := hf C₂
    rw [← hC, ← hC₂]
    exact (closedCircleOf_oldPoint_iff M P P₂).1 (hC'.trans (e.trans hC₂'.symm))
  have himage : Finset.univ.image f = Finset.univ.erase (loopCircle hD' M) := by
    ext C'
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · rintro ⟨C, rfl⟩
      obtain ⟨P, Q, rfl, -, hC'⟩ := hf C
      exact hC' ▸ closedCircleOf_oldPoint_ne M P
    · intro hne
      obtain ⟨Q, rfl⟩ := closedCircleOf_surjective hD' C'
      rcases (curlCircles_kinkState M).cases Q with ⟨P, hP⟩ | hP
      · exact ⟨_, (hL _ _).1 ⟨P, _, rfl, rfl,
          ((closedCircleOf_eq_iff_markedCircle hD' _ _).2 hP).symm⟩⟩
      · exact absurd ((closedCircleOf_eq_iff_markedCircle hD' _ _).2 hP) hne
  have hcard : Fintype.card T.Circle = Fintype.card (stateSmoothing hD B).Circle + 1 := by
    have h := congrArg Finset.card himage
    rw [Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Finset.card_univ] at h
    have : 0 < Fintype.card T.Circle := Fintype.card_pos_iff.2 ⟨loopCircle hD' M⟩
    omega
  let G : Atom (stateSmoothing hD B) T → T.Circle := Sum.elim f (Sum.elim id Fin.elim0)
  have hcomp := Cobordism.spanned_components (circleLink hD hD' (oldLink M)) (fun _ => 0) G
    (fun q => 2 - (({a | G a = q} : Finset _).card : ℤ)) (fun C C' h => (hL C C').1 h)
    (fun a b h => ?_)
    (fun a => by simp; congr)
  · rw [Cobordism.degree, hcomp, labelComponents, Multiset.map_map, Multiset.map_map,
      Finset.image_univ_of_surjective fun q => ⟨inr (inl q), rfl⟩]
    simp only [Function.comp_def, Multiset.map_const', Multiset.sum_replicate, smul_zero,
      Nat.cast_zero, mul_zero, sub_zero]
    show ∑ q : T.Circle, (2 - (({a | G a = q} : Finset _).card : ℤ)) = 1
    rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_sum,
      ← Finset.card_eq_sum_card_fiberwise fun a _ => Finset.mem_univ (G a), Finset.card_univ,
      Finset.card_univ, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, hcard]
    push_cast
    ring
  · have key : ∀ a, Cobordism.linkClass (circleLink hD hD' (oldLink M)) a =
        Cobordism.linkClass (circleLink hD hD' (oldLink M)) (inr (inl (G a))) := by
      rintro (C | C | C)
      exacts [Cobordism.linkClass_eq_of_link _ ((hL _ _).2 rfl), rfl, C.elim0]
    rw [key a, key b, h]

/-- The loop and the strand beside it differ in a colour canonical at the oriented resolution. -/
theorem colour_besidePoint
    (hk' : IsCanonicalColour D' (Finset.univ.filter fun c => D'.isPositive c = false) k') :
    k' (besidePoint M) = !k' (M.loopPoint) := by
  have h₀ := hk'.smoothPartner (M.crossing, 0)
  have h₂ := hk'.smoothPartner (M.crossing, 2)
  have hne := hk'.ne M.crossing
  have hne' := hne.symm
  show k' (inl (M.crossing, M.s + 2)) = !k' (inl (M.crossing, M.s))
  generalize M.s = s
  cases hp : D'.isPositive M.crossing <;> fin_cases s <;>
    simp_all [UnorientedDiagram.smoothPartner, Bool.eq_not]

variable (hD hD') in
/-- The circles linked for the split. -/
abbrev splitCircles (B : Finset (Fin D.numCrossings)) :
    (stateSmoothing hD B).Circle → (stateSmoothing hD' (kinkState M B)).Circle → Prop :=
  circleLink hD hD' (splitLink M (B := B))

variable (hD hD') in
/-- The circles linked by the old points. -/
abbrev oldCircles (B : Finset (Fin D.numCrossings)) :
    (stateSmoothing hD B).Circle → (stateSmoothing hD' (kinkState M B)).Circle → Prop :=
  circleLink hD hD' (oldLink M)

/-- The links of the split but those into the loop are those of the old points. -/
theorem splitCircles_cut :
    (fun C C' => splitCircles hD hD' M B C C' ∧ C' ≠ loopCircle hD' M) =
      oldCircles hD hD' M B := by
  funext C C'
  refine propext ⟨?_, ?_⟩
  · rintro ⟨⟨p, q, rfl | ⟨rfl, -⟩, hC, hC'⟩, hne⟩
    · exact ⟨p, _, rfl, hC, hC'⟩
    · exact absurd hC'.symm hne
  · rintro ⟨p, q, rfl, hC, hC'⟩
    exact ⟨⟨p, _, .inl rfl, hC, hC'⟩, hC' ▸ closedCircleOf_oldPoint_ne M p⟩

/-- One old circle alone is linked to the loop for the split. -/
theorem exists_splitCircles_loopCircle :
    ∃ P₀, splitLink M (B := B) P₀ (M.loopPoint) ∧
      closedCircleOf hD' (kinkState M B) (M.curlPoint P₀) =
        closedCircleOf hD' (kinkState M B) (besidePoint M) ∧
      splitCircles hD hD' M B (closedCircleOf hD B P₀) (loopCircle hD' M) ∧
      ∀ C, splitCircles hD hD' M B C (loopCircle hD' M) → C = closedCircleOf hD B P₀ := by
  obtain ⟨P₀, -, hb⟩ := exists_closedCircleOf_beside M (hD' := hD') B
  have hstrand : ∀ p, markedCircle (M.curlPoint p) (kinkState M B) =
      markedCircle (M.strandPoint) (kinkState M B) ↔
        closedCircleOf hD' (kinkState M B) (M.curlPoint p) =
          closedCircleOf hD' (kinkState M B) (besidePoint M) := fun p =>
    (closedCircleOf_eq_iff_markedCircle hD' _ _).symm
  refine ⟨P₀, .inr ⟨rfl, (hstrand P₀).2 hb⟩, hb, ⟨P₀, _, .inr ⟨rfl, (hstrand P₀).2 hb⟩, rfl, rfl⟩,
    ?_⟩
  rintro _ ⟨p, q, rfl | ⟨rfl, hp⟩, rfl, hC'⟩
  · exact absurd hC' (closedCircleOf_oldPoint_ne M p)
  · exact (closedCircleOf_oldPoint_iff M p P₀).1 (((hstrand p).1 hp).trans hb.symm)

/-- For a positive kink the surface joins the circles as the split does. -/
theorem isLabelledBy_kinkSurface_split_iff (hpos : D'.isPositive M.crossing = true)
    (a : (stateSmoothing hD B).Circle → Bool)
    (d : (stateSmoothing hD' (kinkState M B)).Circle → Bool) :
    (kinkSurface M B).IsLabelledBy (fun x => a (markCircle hD B x))
        (fun x => d (markCircle hD' (kinkState M B) x)) ↔
      ∀ C C', splitCircles hD hD' M B C C' → a C = d C' := by
  obtain ⟨P₀, hl, hb, -, -⟩ := exists_splitCircles_loopCircle M (hD := hD) (hD' := hD') (B := B)
  refine (isLabelledBy_kinkSurface_iff (hD := hD) (hD' := hD') M (splitLink M (B := B))
    (fun _ => .inl rfl) (fun _ => ⟨P₀, hl, hb⟩) (fun p q h => h.imp id fun h => ⟨hpos, h.1,
      (closedCircleOf_eq_iff_markedCircle hD' _ _).2 h.2⟩) _ _).trans ?_
  let G : Atom (stateSmoothing hD B) (stateSmoothing hD' (kinkState M B)) → Bool :=
    Sum.elim a (Sum.elim d Fin.elim0)
  have hG : ∀ c, Sum.elim (cellLabel fun x => a (markCircle hD B x))
      (cellLabel fun x => d (markCircle hD' (kinkState M B) x)) c =
        G (cellCircle hD hD' c) := by
    rintro (c | c)
    exacts [congrArg a (markCircle_map_fst c), congrArg d (markCircle_map_fst c)]
  constructor
  · intro h C C' hL
    obtain ⟨c, hc⟩ := cellCircle_surjective (hD := hD) (hD' := hD')
      (B := B) (B' := kinkState M B) (inl C)
    obtain ⟨c', hc'⟩ := cellCircle_surjective (hD := hD) (hD' := hD')
      (B := B) (B' := kinkState M B) (inr (inl C'))
    have := h c c' (by rw [hc, hc']; exact Cobordism.linkClass_eq_of_link _ hL)
    exact (congrArg G hc).symm.trans
      ((hG c).symm.trans (this.trans ((hG c').trans (congrArg G hc'))))
  · intro h c c' hcc
    exact (hG c).trans ((Cobordism.label_eq_of_mem_linkClass _ (G := G) h
      ((Cobordism.linkClass_eq_iff _).1 hcc)).trans (hG c').symm)

/-- For a positive kink the surface is coloured once the loop is reversed. -/
theorem isColouredBy_kinkSurface_flip
    (hk : IsCanonicalColour D (Finset.univ.filter fun c => D.isPositive c = false) k)
    (hk' : IsCanonicalColour D' (Finset.univ.filter fun c => D'.isPositive c = false) k')
    (hkk : ∀ p, k' (M.curlPoint p) = k p) :
    (kinkSurface M B).IsColouredBy (stateColour k B) fun c =>
      stateColour k' (kinkState M B) c ^^ flipColour (loopCircle hD' M) (stateCircle hD' c) := by
  refine (isPointSurface_kinkSurface M B).isColouredBy_of_cells (stateColour_mark_not hk)
    (fun m b => ?_)
    (fun e => k' e ^^ flipColour (loopCircle hD' M) (closedCircleOf hD' (kinkState M B) e))
    (sup_le ?_ ?_) (fun e p c he hc => ?_) fun e q c he hc => ?_
  · rw [stateColour_mark_not hk', stateCircle_mark_not (hD := hD') m b, Bool.not_xor]
  · intro x y h
    exact Setoid.ker_def.2 (congrArg₂ Bool.xor (colour_eq_of_cutSetoid hk'.toIsColoured h)
      (congrArg (flipColour (loopCircle hD' M)) (closedCircleOf_eq_of_cutSetoid h)))
  · refine Setoid.eqvGen_le ?_
    rintro x y ⟨-, rfl, rfl⟩
    obtain ⟨p, -, hp⟩ := exists_closedCircleOf_beside M (hD' := hD') B
    refine Setoid.ker_def.2 ?_
    show (_ ^^ decide _) = (_ ^^ decide _)
    rw [decide_eq_true rfl, decide_eq_false (hp ▸ closedCircleOf_oldPoint_ne M p),
      colour_besidePoint M hk']
    cases k' (M.loopPoint) <;> rfl
  · obtain rfl := (oldAt_eq_some_iff M).1 he
    show stateColour k B c = (_ ^^ decide _)
    rw [stateColour_eq hk.toIsColoured hc, decide_eq_false (closedCircleOf_oldPoint_ne M p),
      Bool.xor_false, hkk]
  · obtain rfl := Option.some.inj he
    rw [stateColour_eq hk'.toIsColoured hc, stateCircle_eq hc]

/-- With the loop reversed the way back to the circles is coloured false but on the loop. -/
theorem isColouredBy_inv_flip
    {P' : DisorientedSurface
      (DisorientedSmoothing.ofCircles (stateSmoothing hD' (kinkState M B)).Circle)
      (disorientedSmoothing D' (kinkState M B))}
    {Q' : DisorientedSurface (disorientedSmoothing D' (kinkState M B))
      (DisorientedSmoothing.ofCircles (stateSmoothing hD' (kinkState M B)).Circle)}
    (hP' : IsColouredIso (markCircle hD' (kinkState M B)) (stateColour k' (kinkState M B)) P' Q') :
    Q'.IsColouredBy (fun c => stateColour k' (kinkState M B) c ^^
        flipColour (loopCircle hD' M) (stateCircle hD' c))
      (Sum.elim (flipColour (loopCircle hD' M)) fun x => x.1.elim) := by
  set δ := flipColour (loopCircle hD' M (B := B))
  have h := hP'.isColouredBy_inv.xor
    ((hP'.isLabelledBy_inv_iff (Sum.elim δ fun x => x.elim)
      (fun x => δ (markCircle hD' (kinkState M B) x))).2 fun _ => rfl)
  have e₁ : (fun c => stateColour k' (kinkState M B) c ^^
      δ (markCircle hD' (kinkState M B) (c.map id Prod.fst))) =
      fun c => stateColour k' (kinkState M B) c ^^ δ (stateCircle hD' c) :=
    funext fun c => congrArg (stateColour k' _ c ^^ ·) (congrArg δ (markCircle_map_fst c))
  have e₂ : (fun x : (DisorientedSmoothing.ofCircles
      (stateSmoothing hD' (kinkState M B)).Circle).Circle ⊕ Empty × Bool =>
      false ^^ Sum.elim δ (fun x => x.elim) (x.map id Prod.fst)) =
      Sum.elim δ fun x => x.1.elim := funext fun x => by
    rcases x with x | x
    · exact Bool.false_xor _
    · exact x.1.elim
  exact Eq.mp (congrArg₂ Q'.IsColouredBy e₁ e₂) h

/-- The split has Euler characteristic minus one. -/
theorem degree_spanned_splitCircles :
    (Cobordism.spanned (S := Smoothing.ofCircles (stateSmoothing hD B).Circle)
      (T := Smoothing.ofCircles (stateSmoothing hD' (kinkState M B)).Circle)
      (splitCircles hD hD' M B) fun _ => 0).degree = -1 := by
  obtain ⟨P₀, -, -, hz, hjoin⟩ := exists_splitCircles_loopCircle M (hD := hD) (hD' := hD') (B := B)
  rw [spanned_eq_addTube (loopCircle hD' M) hz fun C hC => by rw [hjoin C hC], splitCircles_cut,
    Cobordism.degree_addTube]
  exact (congrArg (· - (2 : ℤ)) (degree_spanned_oldLink (hD := hD) (hD' := hD') (B := B) M)).trans
    (by norm_num)

/-- **The sandwich at a positive kink**: between the circles of the two states the surface is a
unit times the split less the curtains with a punctured torus on the loop. -/
theorem exists_unit_sandwich_positive {R : Type} [CommRing R] {ω : Rˣ} (hω : (ω : R) ^ 2 = -1)
    (hpos : D'.isPositive M.crossing = true)
    (hk : IsCanonicalColour D (Finset.univ.filter fun c => D.isPositive c = false) k)
    (hk' : IsCanonicalColour D' (Finset.univ.filter fun c => D'.isPositive c = false) k')
    (hkk : ∀ p, k' (M.curlPoint p) = k p)
    {P : DisorientedSurface (DisorientedSmoothing.ofCircles (stateSmoothing hD B).Circle)
      (disorientedSmoothing D B)}
    {Q : DisorientedSurface (disorientedSmoothing D B)
      (DisorientedSmoothing.ofCircles (stateSmoothing hD B).Circle)}
    {P' : DisorientedSurface
      (DisorientedSmoothing.ofCircles (stateSmoothing hD' (kinkState M B)).Circle)
      (disorientedSmoothing D' (kinkState M B))}
    {Q' : DisorientedSurface (disorientedSmoothing D' (kinkState M B))
      (DisorientedSmoothing.ofCircles (stateSmoothing hD' (kinkState M B)).Circle)}
    (hP : IsColouredIso (markCircle hD B) (stateColour k B) P Q)
    (hP' : IsColouredIso (markCircle hD' (kinkState M B)) (stateColour k' (kinkState M B)) P' Q') :
    ∃ v : Rˣ, (DisorientedLocalCob.ofSurface ((P.stack (kinkSurface M B)).stack Q') :
      (DisorientedLocalCob.of _ : DisorientedLocalCob (dottedNeckRelations R ω)) ⟶
        DisorientedLocalCob.of _) =
      (v : R) • (DisorientedLocalCob.ofSurface (plainSurface
          (S := DisorientedSmoothing.ofCircles (stateSmoothing hD B).Circle)
          (T := DisorientedSmoothing.ofCircles (stateSmoothing hD' (kinkState M B)).Circle)
          (Cobordism.spanned (S := Smoothing.ofCircles (stateSmoothing hD B).Circle)
            (T := Smoothing.ofCircles (stateSmoothing hD' (kinkState M B)).Circle)
            (splitCircles hD hD' M B) fun _ => 0)) -
        DisorientedLocalCob.ofSurface (plainSurface
          (S := DisorientedSmoothing.ofCircles (stateSmoothing hD B).Circle)
          (T := DisorientedSmoothing.ofCircles (stateSmoothing hD' (kinkState M B)).Circle)
          ((Cobordism.spanned (S := Smoothing.ofCircles (stateSmoothing hD B).Circle)
            (T := Smoothing.ofCircles (stateSmoothing hD' (kinkState M B)).Circle)
            (oldCircles hD hD' M B) fun _ => 0).addTube
              (inr (inl (loopCircle hD' M))) (inr (inl (loopCircle hD' M)))))) := by
  obtain ⟨hYu, hYs⟩ := isUndotted_spans_kinkSurface M (B := B)
  obtain ⟨hZu, hZs, hZχ, hZl⟩ := hP.shape_stack_stack hP' hYu hYs
  obtain ⟨P₀, -, -, hz, hjoin⟩ := exists_splitCircles_loopCircle M (hD := hD) (hD' := hD') (B := B)
  obtain ⟨v, hv⟩ := exists_unit_ofSurface_eq_flipped (loopCircle hD' M)
    (rels := dottedNeckRelations R ω) subset_rfl hω
    (f := (P.stack (kinkSurface M B)).stack Q') hZu hZs
    ((hP.isColouredBy_hom.stack (isColouredBy_kinkSurface_flip M hk hk' hkk)).stack
      (isColouredBy_inv_flip M hP')) hz (fun C hC => by rw [hjoin C hC])
    (fun a d => (hZl a d).trans (isLabelledBy_kinkSurface_split_iff M hpos
      (fun C => a (inl C)) fun C => d (inl C)))
    (by rw [hZχ, eulerChar_kinkSurface, if_pos hpos]
        exact (degree_spanned_splitCircles M).symm)
  exact ⟨v, hv.trans (congrArg (fun L => (v : R) • (_ - DisorientedLocalCob.ofSurface (plainSurface
    (S := DisorientedSmoothing.ofCircles (stateSmoothing hD B).Circle)
    (T := DisorientedSmoothing.ofCircles (stateSmoothing hD' (kinkState M B)).Circle)
    ((Cobordism.spanned (S := Smoothing.ofCircles (stateSmoothing hD B).Circle)
      (T := Smoothing.ofCircles (stateSmoothing hD' (kinkState M B)).Circle) L fun _ => 0).addTube
        (inr (inl (loopCircle hD' M))) (inr (inl (loopCircle hD' M))))))) (splitCircles_cut M))⟩

end KinkPoints

open KinkPoints

variable {R : Type} [CommRing R] {ω : Rˣ}

namespace FormalComparison

variable (κ : FormalComparison (plainFunctor R ω) hD) (κ' : FormalComparison (plainFunctor R ω) hD')
  {P : DisorientedSurface (DisorientedSmoothing.ofCircles (stateSmoothing hD B).Circle)
    (disorientedSmoothing D B)}
  {Q : DisorientedSurface (disorientedSmoothing D B)
    (DisorientedSmoothing.ofCircles (stateSmoothing hD B).Circle)}
  {P' : DisorientedSurface
    (DisorientedSmoothing.ofCircles (stateSmoothing hD' (kinkState M B)).Circle)
    (disorientedSmoothing D' (kinkState M B))}
  {Q' : DisorientedSurface (disorientedSmoothing D' (kinkState M B))
    (DisorientedSmoothing.ofCircles (stateSmoothing hD' (kinkState M B)).Circle)}

/-- At a positive kink the surface is a unit times the entry of the formal one. -/
theorem exists_unit_ofSurface_eq_entry_positive (hω : (ω : R) ^ 2 = -1)
    (hk : IsCanonicalColour D (Finset.univ.filter fun c => D.isPositive c = false) k)
    (hk' : IsCanonicalColour D' (Finset.univ.filter fun c => D'.isPositive c = false) k')
    (hkk : ∀ p, k' (M.curlPoint p) = k p)
    (hP : IsColouredIso (markCircle hD B) (stateColour k B) P Q)
    (hP' : IsColouredIso (markCircle hD' (kinkState M B)) (stateColour k' (kinkState M B)) P' Q')
    (hhom : ∃ w : Rˣ, (κ.iso B).hom = (w : R) •
      UndottedDisorientedCob.ofSurface (X := (plainFunctor R ω).obj ⟨stateSmoothing hD B⟩)
        (Y := ⟨disorientedSmoothing D B, stateShift D B⟩) P hP.isUndotted_hom)
    (hinv : ∃ w : Rˣ, (κ'.iso (kinkState M B)).inv = (w : R) •
      UndottedDisorientedCob.ofSurface
        (X := ⟨disorientedSmoothing D' (kinkState M B), stateShift D' (kinkState M B)⟩)
        (Y := (plainFunctor R ω).obj ⟨stateSmoothing hD' (kinkState M B)⟩) Q'
        hP'.isUndotted_inv)
    (hpos : D'.isPositive M.crossing = true) :
    ∃ u : Rˣ, UndottedDisorientedCob.ofSurface (ω := ω)
      (X := ⟨disorientedSmoothing D B, stateShift D B⟩)
      (Y := ⟨disorientedSmoothing D' (kinkState M B), stateShift D' (kinkState M B)⟩)
      (kinkSurface M B) (isUndotted_spans_kinkSurface M).1 =
        (u : R) • κ.entry κ' (M.formalEntry R hD hD' B (kinkState M B)) := by
  have hs : (M.s : ℕ) % 2 = 0 := by simpa [isPositive_crossing M] using hpos
  rw [M.formalEntry_of_even R hD hD' hs B ((kinkState_eq_ite M B).trans (if_pos hs))]
  obtain ⟨v, hv⟩ := exists_unit_sandwich_positive M hω hpos hk hk' hkk hP hP'
  refine exists_unit_ofSurface_eq_of_sandwich hP.isUndotted_hom hP'.isUndotted_inv (κ.iso B)
    (κ'.iso (kinkState M B)) hhom hinv _ (v := -v) ?_
  rw [Units.val_neg, neg_smul, ← smul_neg, ← Functor.map_neg, neg_sub, Functor.map_sub]
  refine Subtype.ext (hv.trans (congrArg ((v : R) • ·) ?_))
  show _ - _ = _ - _
  refine congrArg₂ (· - ·) ?_ ?_
  · refine Eq.trans ?_ (congrArg Subtype.val (plainFunctor_map_ofCobordism _ _)).symm
    refine congrArg (fun g => DisorientedLocalCob.ofSurface (plainSurface
      (S := DisorientedSmoothing.ofCircles (stateSmoothing hD B).Circle)
      (T := DisorientedSmoothing.ofCircles (stateSmoothing hD' (kinkState M B)).Circle) g))
      (Cobordism.ext ?_)
    show _ = (Cobordism.spanned _ _).components
    congr 2
    funext x
    rcases x with x | x | x
    · rfl
    · simp only [Sum.elim_inr, Sum.elim_inl]
      exact (Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun q hq =>
        Finset.notMem_empty q (Finset.mem_filter.1 hq).1)).symm
    · exact x.elim0
  · refine Eq.trans ?_ (congrArg Subtype.val (plainFunctor_map_ofCobordism _ _)).symm
    refine congrArg (fun g => DisorientedLocalCob.ofSurface (plainSurface
      (S := DisorientedSmoothing.ofCircles (stateSmoothing hD B).Circle)
      (T := DisorientedSmoothing.ofCircles (stateSmoothing hD' (kinkState M B)).Circle) g))
      (Cobordism.ext ?_)
    rw [Cobordism.spanned_addTube_self]
    show _ = (Cobordism.spanned _ _).components
    congr 2
    funext x
    rcases x with x | x | x
    · simp
    · by_cases h : x = loopCircle hD' M
      · subst h
        refine (Function.update_self _ _ _).trans (Eq.symm ?_)
        exact (congrArg Finset.card (Finset.filter_true_of_mem fun q hq =>
          congrArg (closedCircleOf hD' _) (Finset.mem_singleton.1 hq))).trans
            (Finset.card_singleton _)
      · refine (Function.update_of_ne (fun e => h (inl_injective (inr_injective e))) _ _).trans
          (Eq.symm ?_)
        simp only [Sum.elim_inr, Sum.elim_inl]
        refine Finset.card_eq_zero.2 (Finset.filter_false_of_mem fun q hq e => h ?_)
        exact e.symm.trans (congrArg (closedCircleOf hD' _) (Finset.mem_singleton.1 hq))
    · exact x.elim0

/-- Coloured comparisons whose colours agree on old points make the formal entry of a first move
at each state a unit times the surface of the move. -/
theorem exists_unit_entry_formalEntry_one (hω : (ω : R) ^ 2 = -1)
    (hk : IsCanonicalColour D (Finset.univ.filter fun c => D.isPositive c = false) k)
    (hk' : IsCanonicalColour D' (Finset.univ.filter fun c => D'.isPositive c = false) k')
    (hkk : ∀ p, k' (M.curlPoint p) = k p)
    (hP : IsColouredIso (markCircle hD B) (stateColour k B) P Q)
    (hP' : IsColouredIso (markCircle hD' (kinkState M B)) (stateColour k' (kinkState M B)) P' Q')
    (hhom : ∃ w : Rˣ, (κ.iso B).hom = (w : R) •
      UndottedDisorientedCob.ofSurface (X := (plainFunctor R ω).obj ⟨stateSmoothing hD B⟩)
        (Y := ⟨disorientedSmoothing D B, stateShift D B⟩) P hP.isUndotted_hom)
    (hinv : ∃ w : Rˣ, (κ'.iso (kinkState M B)).inv = (w : R) •
      UndottedDisorientedCob.ofSurface
        (X := ⟨disorientedSmoothing D' (kinkState M B), stateShift D' (kinkState M B)⟩)
        (Y := (plainFunctor R ω).obj ⟨stateSmoothing hD' (kinkState M B)⟩) Q'
        hP'.isUndotted_inv) :
    ∃ u : Rˣ, κ.entry κ' (M.formalEntry R hD hD' B (kinkState M B)) =
      (u : R) • kinkHom M B R ω := by
  obtain ⟨hYu, hYs⟩ := isUndotted_spans_kinkSurface M (B := B)
  suffices h : ∃ u : Rˣ, UndottedDisorientedCob.ofSurface (ω := ω)
      (X := ⟨disorientedSmoothing D B, stateShift D B⟩)
      (Y := ⟨disorientedSmoothing D' (kinkState M B), stateShift D' (kinkState M B)⟩)
      (kinkSurface M B) hYu =
        (u : R) • κ.entry κ' (M.formalEntry R hD hD' B (kinkState M B)) by
    obtain ⟨u, hu⟩ := h
    refine ⟨u⁻¹, ?_⟩
    rw [show kinkHom M B R ω = _ from hu, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      one_smul]
  by_cases hpos : D'.isPositive M.crossing = true
  · exact exists_unit_ofSurface_eq_entry_positive M κ κ' hω hk hk' hkk hP hP' hhom hinv hpos
  · have hs : ¬(M.s : ℕ) % 2 = 0 := by simpa [isPositive_crossing M] using hpos
    rw [M.formalEntry_of_odd R hD hD' hs B ((kinkState_eq_ite M B).trans (if_neg hs))]
    refine exists_unit_ofSurface_eq_map hω hP hP' (κ.iso B) (κ'.iso (kinkState M B)) hhom hinv hYu
      hYs ?_ (oldLink M) ?_ ?_
    · refine (isPointSurface_kinkSurface M B).isColouredBy hk hk' k' (sup_le ?_ ?_)
        (fun e p he => ?_) fun e q he => congrArg k' (Option.some.inj he).symm
      · exact fun x y h => colour_eq_of_cutSetoid hk'.toIsColoured h
      · exact Setoid.eqvGen_le fun x y h => absurd h.1 hpos
      · exact (hkk p).symm.trans (congrArg k' ((oldAt_eq_some_iff M).1 he))
    · exact fun a b => isLabelledBy_kinkSurface_iff M (oldLink M) (fun _ => rfl)
        (fun h => absurd h hpos) (fun _ _ h => .inl h) a b
    · rw [eulerChar_kinkSurface, if_neg hpos]
      exact (degree_spanned_oldLink M).symm

end FormalComparison

end Canon.ClarkMorrisonWalker

end
