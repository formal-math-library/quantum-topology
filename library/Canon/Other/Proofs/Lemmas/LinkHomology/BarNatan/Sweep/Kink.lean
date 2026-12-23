import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.FirstMove
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.Cylinders
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.KeptCarry

/-!
# Twin curls

The map of a first move is the birth of the loop and its retraction the death, one of the two
below the handle on the loop less the tube to the strand, according to the smoothing that cuts off
the loop. When the crossing of the curl is switched the two change places. So a curl made, carried
along and undone is, seen in the twin diagrams, such a curl again: the handle less the tube passes
what is between and changes its sign, by the four tube relation.

## Main definitions

* `LinkHomology.ReidemeisterOneData.loopState`, `bornMatrix`, `deathMatrix`;
* `LinkHomology.Twin.IsOneStep`.

## Main results

* `LinkHomology.switchGauge_append_one`;
* `LinkHomology.Twin.IsOneStep.isTwinMap_comp_comp`.
-/

noncomputable section

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory Finset
open VirtualTangleDiagram (ofLinkDiagram)

/-- A switched crossing added after all others changes the gauge only where it is `1`-smoothed,
then by the switched `0`-smoothed crossings and the parity of its place. -/
theorem switchGauge_append_one {n n' m m' : ℕ} {π : Fin n → Fin n'} {π' : Fin m → Fin m'}
    {ι : Fin n → Fin m} {ι' : Fin n' → Fin m'} (hι : StrictMono ι) (hι' : StrictMono ι')
    {a : Fin m} (hall : ∀ x, x = a ∨ ∃ y, ι y = x) (hιa : ∀ x, ι x < a)
    (hπ : ∀ x, π' (ι x) = ι' (π x)) (hπa : ∀ x, ι' x < π' a)
    {arc : Finset (Fin n)} {odd : Fin n → Bool} {odd' : Fin m → Bool}
    (hodd : ∀ x ∈ arc, odd' (ι x) = odd x) {B : Finset (Fin n)} {C : Finset (Fin m)}
    (hC : ∀ x, ι x ∈ C ↔ x ∈ B) :
    switchGauge π' (insert a (arc.image ι)) odd' C =
      switchGauge π arc odd B + if a ∈ C then ((arc \ B).card : ZMod 2) + bit (odd' a) else 0 := by
  classical
  have huniv : (Finset.univ : Finset (Fin m)) = insert a (Finset.univ.image ι) := by
    ext x
    simpa using hall x
  have hsum : ∀ g : Fin m → ZMod 2, ∑ x, g x = g a + ∑ y, g (ι y) := fun g => by
    rw [huniv, Finset.sum_insert, Finset.sum_image fun _ _ _ _ e => hι.injective e]
    simpa using fun y => (hιa y).ne
  have mem_arc : ∀ x, ι x ∈ insert a (arc.image ι) ↔ x ∈ arc := fun x => by
    simp [(hιa x).ne, hι.injective.eq_iff]
  have hold : ∀ x y, pairTerm π' (insert a (arc.image ι)) C (ι x) (ι y) =
      pairTerm π arc B x y := fun x y => by
    simp only [pairTerm, mem_arc, hC, hπ, hι'.lt_iff_lt, hι.lt_iff_lt]
  have holda : ∀ x, pairTerm π' (insert a (arc.image ι)) C (ι x) a =
      if a ∈ C then bit (decide (x ∈ arc) && !decide (x ∈ B)) else 0 := fun x => by
    simp only [pairTerm, mem_arc, hC, hπ, hιa, (hπa _).not_gt]
    by_cases ha : a ∈ C <;> simp only [ha, if_true, if_false] <;>
      cases decide (x ∈ arc) <;> cases decide (x ∈ B) <;> simp [pairGauge, bit]
  have hzero : ∀ {x y}, ¬x < y → pairTerm π' (insert a (arc.image ι)) C x y = 0 :=
    fun h => if_neg h
  have hcard : ((arc \ B).card : ZMod 2) = ∑ x, bit (decide (x ∈ arc) && !decide (x ∈ B)) := by
    simp only [bit, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    rw [Finset.sum_boole]
    congr 2
    ext x
    simp
  have hodd' : ∀ x, bit (decide (x ∈ arc) && decide (x ∈ B) && odd' (ι x)) =
      bit (decide (x ∈ arc) && decide (x ∈ B) && odd x) := fun x => by
    by_cases hx : x ∈ arc
    · rw [hodd x hx]
    · simp [hx]
  rw [switchGauge, switchGauge, hsum, hsum (fun y => pairTerm π' _ _ a y),
    hsum fun x => bit (decide (x ∈ insert a (arc.image ι)) && decide (x ∈ C) && odd' x)]
  simp only [hsum (fun y => pairTerm π' _ _ (ι _) y), hold, holda, hzero (lt_irrefl a),
    fun y => hzero (hιa y).not_gt, mem_arc, hC, hodd', Finset.mem_insert_self, decide_true,
    Bool.true_and, Finset.sum_add_distrib, Finset.sum_const_zero, hcard]
  by_cases ha : a ∈ C <;> simp only [ha, if_true, if_false, decide_true, decide_false,
    Finset.sum_const_zero, Bool.true_and, Bool.false_and, bit, Bool.false_eq_true] <;> ring

section Surfaces

variable {k : Type*} [CommRing k] {D E : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar}
  {hE : (ofLinkDiagram E).IsPlanar} {B : Finset (Fin D.numCrossings)}
  {C : Finset (Fin E.numCrossings)}
  {R : MarkedPoint D.toUnorientedDiagram → MarkedPoint E.toUnorientedDiagram → Prop}

open Sum in
/-- A handle after a surface of linked points is one more handle on it. -/
theorem pointSurface_comp_tubeEnd_self (p : MarkedPoint E.toUnorientedDiagram) :
    pointSurface k hD hE B C R ≫ tubeEnd k hE C p p = pointSurface k hD hE B C R {p} := by
  classical
  refine (UndottedCob.ofCobordism_comp _ _ _ _).trans (Subtype.ext (congrArg (localClass _) ?_))
  show Cobordism.comp _ ((Cobordism.id _).addTube _ _) = _
  rw [Cobordism.comp_addTube _ (a' := inr (inl (closedCircleOf hE C p)))
      (b' := inr (inl (closedCircleOf hE C p)))
      ((Cobordism.joined_upper _ (Cobordism.sameComponent_id _ _)))
      ((Cobordism.joined_upper _ (Cobordism.sameComponent_id _ _))),
    Cobordism.comp_id, Cobordism.spanned_addTube_self]
  refine congrArg (Cobordism.spanned _) (funext fun a => ?_)
  rcases a with a | a | a
  · simp
  · by_cases ha : a = closedCircleOf hE C p
    · subst ha
      simp
      refine (congrArg (· + 1) (Finset.card_eq_zero.2 (Finset.filter_empty _))).trans
        (Finset.card_eq_one.2 ⟨p, ?_⟩).symm
      exact Finset.filter_true_of_mem fun z hz => congrArg _ (Finset.mem_singleton.1 hz)
    · simp [ha]
      refine (Finset.card_eq_zero.2 (Finset.filter_empty _)).trans
        (Finset.card_eq_zero.2 (Finset.filter_false_of_mem fun z hz e => ha ?_)).symm
      rw [← e, Finset.mem_singleton.1 hz]
  · exact a.elim0

open Sum in
/-- A tube after a surface of linked points, from a linked point to one that is not linked, links
the circles linked to the former to the latter. -/
theorem pointSurface_comp_tubeEnd {x₀ : MarkedPoint D.toUnorientedDiagram}
    {q y : MarkedPoint E.toUnorientedDiagram}
    (hx₀ : ∃ x y, R x y ∧ markedCircle x B = markedCircle x₀ B ∧
      markedCircle y C = markedCircle q C)
    (hy : ∀ x z, R x z → markedCircle z C ≠ markedCircle y C) :
    pointSurface k hD hE B C R ≫ tubeEnd k hE C y q =
      pointSurface k hD hE B C fun x z => R x z ∨
        (z = y ∧ markedCircle x B = markedCircle x₀ B) := by
  classical
  refine (UndottedCob.ofCobordism_comp _ _ _ _).trans (Subtype.ext (congrArg (localClass _) ?_))
  show Cobordism.comp _ ((Cobordism.id _).addTube _ _) = _
  rw [Cobordism.addTube_comm,
    Cobordism.comp_addTube _ (a' := inr (inl (closedCircleOf hE C q)))
      (b' := inr (inl (closedCircleOf hE C y)))
      ((Cobordism.joined_upper _ (Cobordism.sameComponent_id _ _)))
      ((Cobordism.joined_upper _ (Cobordism.sameComponent_id _ _))),
    Cobordism.comp_id]
  obtain ⟨x₁, y₁, hR, hx₁, hy₁⟩ := hx₀
  set L : (stateSmoothing hD B).Circle → (stateSmoothing hE C).Circle → Prop :=
    fun X Y => ∃ x z, R x z ∧ closedCircleOf hD B x = X ∧ closedCircleOf hE C z = Y
  have hLx : L (closedCircleOf hD B x₀) (closedCircleOf hE C q) := ⟨x₁, y₁, hR,
    (closedCircleOf_eq_iff_markedCircle hD _ _).2 hx₁,
    (closedCircleOf_eq_iff_markedCircle hE _ _).2 hy₁⟩
  have hlink : ∀ h, SameComponent (Cobordism.spanned L h).components
      (inr (inl (closedCircleOf hE C q)) : Atom (stateSmoothing hD B) (stateSmoothing hE C))
      (inl (closedCircleOf hD B x₀)) := fun _ =>
    ⟨_, Multiset.mem_map_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ
      (inl (closedCircleOf hD B x₀)))),
      (Cobordism.mem_linkClass _).2 (.rel _ _ ⟨_, _, rfl, rfl, hLx⟩),
      (Cobordism.mem_linkClass _).2 (.refl _)⟩
  rw [Cobordism.addTube_congr (hlink _) (Cobordism.sameComponent_self _ _),
    Cobordism.spanned_addTube]
  · refine congrArg₂ Cobordism.spanned (funext fun X => funext fun Y => propext ?_) rfl
    constructor
    · rintro (⟨x, z, h, hX, hY⟩ | ⟨rfl, rfl⟩)
      exacts [⟨x, z, .inl h, hX, hY⟩, ⟨x₀, y, .inr ⟨rfl, rfl⟩, rfl, rfl⟩]
    · rintro ⟨x, z, h | ⟨rfl, hx⟩, hX, hY⟩
      exacts [.inl ⟨x, z, h, hX, hY⟩, .inr ⟨hX.symm.trans
        ((closedCircleOf_eq_iff_markedCircle hD _ _).2 hx), hY.symm⟩]
  · intro e
    have := Cobordism.label_eq_of_mem_linkClass _
      (G := fun a => decide (a = inr (inl (closedCircleOf hE C y))))
      (fun X Y hL => ?_) ((Cobordism.linkClass_eq_iff _).1 e)
    · simp at this
    · obtain ⟨x, z, h, rfl, rfl⟩ := hL
      simpa using fun e' => hy x z h ((closedCircleOf_eq_iff_markedCircle hE _ _).1 e')

end Surfaces

namespace ReidemeisterOneData

variable {k : Type*} [CommRing k] {D E : LinkDiagram} (M : ReidemeisterOneData D E)

/-- The state over a state in which the loop is cut off. -/
def loopState (B : Finset (Fin D.numCrossings)) : Finset (Fin E.numCrossings) :=
  if (M.s : ℕ) % 2 = 0 then B.image M.old else insert M.crossing (B.image M.old)

private theorem old_inj : Function.Injective M.old := fun _ _ h =>
  Fin.ext (congrArg Fin.val h :)

theorem old_mem_loopState_iff (B : Finset (Fin D.numCrossings)) (c : Fin D.numCrossings) :
    M.old c ∈ M.loopState B ↔ c ∈ B := by
  rw [loopState]
  split_ifs <;> simp [(M.old_lt_crossing c).ne, M.old_inj.eq_iff]

theorem crossing_mem_loopState_iff (B : Finset (Fin D.numCrossings)) :
    M.crossing ∈ M.loopState B ↔ (M.s : ℕ) % 2 = 1 := by
  rw [loopState]
  split_ifs with h
  · simpa [h] using fun c _ => (M.old_lt_crossing c).ne
  · simp only [Finset.mem_insert_self, true_iff]
    omega

variable (k) (hD : (ofLinkDiagram D).IsPlanar) (hE : (ofLinkDiagram E).IsPlanar)

/-- The birth of the loop in every state. -/
def bornMatrix : allStates k hD ⟶ allStates k hE :=
  fun (B : Finset (Fin D.numCrossings)) (C : Finset (Fin E.numCrossings)) =>
    (if C = M.loopState B then pointSurface k hD hE B C fun p q => q = M.curlPoint p else 0 :
      StateHom k hD hE B C)

/-- The death of the loop in every state. -/
def deathMatrix : allStates k hE ⟶ allStates k hD :=
  fun (C : Finset (Fin E.numCrossings)) (B : Finset (Fin D.numCrossings)) =>
    (if C = M.loopState B then pointSurface k hE hD C B fun q p => q = M.curlPoint p else 0 :
      StateHom k hE hD C B)

/-- Where the `1`-smoothing cuts off the loop the map of a first move is its birth. -/
theorem formalEntry_eq_bornMatrix (hs : ¬(M.s : ℕ) % 2 = 0) :
    (M.formalEntry k hD hE : allStates k hD ⟶ allStates k hE) = M.bornMatrix k hD hE := by
  funext B C
  simp only [formalEntry, bornMatrix, loopState, if_neg hs]

/-- Where the `0`-smoothing cuts off the loop the retraction of a first move is its death. -/
theorem retractEntry_eq_deathMatrix (hs : (M.s : ℕ) % 2 = 0) :
    (M.retractEntry k hD hE : allStates k hE ⟶ allStates k hD) = M.deathMatrix k hD hE := by
  funext C B
  simp only [retractEntry, deathMatrix, loopState, if_pos hs]

/-- Otherwise it is the death below the handle on the loop less the tube to the strand. -/
theorem retractEntry_eq_handleMinusTube_comp (hs : ¬(M.s : ℕ) % 2 = 0) :
    (M.retractEntry k hD hE : allStates k hE ⟶ allStates k hD) =
      handleMinusTube k hE M.loopPoint M.strandPoint ≫ M.deathMatrix k hD hE := by
  classical
  refine funext fun (C : Finset (Fin E.numCrossings)) =>
    funext fun (B : Finset (Fin D.numCrossings)) => ?_
  refine Eq.trans ?_ (Mat_.diagonal_comp (X := fun B => (⟨stateSmoothing hE B⟩ : UndottedCob k 0))
    (Y := fun B => ⟨stateSmoothing hE B⟩) _ (M.deathMatrix k hD hE) C B).symm
  by_cases h : C = insert M.crossing (B.image M.old)
  · simp only [deathMatrix, loopState, if_neg hs, if_pos h, M.retractEntry_of_odd k hD hE hs B h]
  · simp only [retractEntry, deathMatrix, loopState, if_neg hs, if_neg h]
    simp

/-- Where the `0`-smoothing cuts off the loop the map of a first move is its birth below the
handle on the loop less the tube to the strand. -/
theorem formalEntry_eq_bornMatrix_comp (hs : (M.s : ℕ) % 2 = 0) :
    (M.formalEntry k hD hE : allStates k hD ⟶ allStates k hE) =
      M.bornMatrix k hD hE ≫ handleMinusTube k hE M.loopPoint M.strandPoint := by
  classical
  refine funext fun (B : Finset (Fin D.numCrossings)) =>
    funext fun (C : Finset (Fin E.numCrossings)) => ?_
  refine Eq.trans ?_ (Mat_.comp_diagonal (X := fun B => (⟨stateSmoothing hE B⟩ : UndottedCob k 0))
    (Y := fun B => ⟨stateSmoothing hE B⟩) _ (M.bornMatrix k hD hE) B C).symm
  simp only [formalEntry, bornMatrix, loopState, if_pos hs]
  split_ifs with h
  swap
  · simp
  subst h
  obtain ⟨p, hp⟩ := M.exists_strand hs
  have hC := M.curlCircles (B := B) (B' := B.image M.old)
    fun c => by simp [M.old_inj.eq_iff]
  rw [Preadditive.comp_sub, pointSurface_comp_tubeEnd_self,
    pointSurface_comp_tubeEnd (x₀ := p) ⟨p, M.curlPoint p, rfl, rfl, (hp _).symm⟩
      fun x z hz => by
        subst hz
        exact hC.ne_loop (iff_of_false (by simpa using fun c _ => (M.old_lt_crossing c).ne)
          (by omega)) x]
  refine congrArg₂ (· - ·) rfl (congrArg (fun L => pointSurface k hD hE _ _ L)
    (funext fun x => funext fun z => propext (or_congr_right (and_congr_right fun _ => ?_))))
  rw [hp]
  exact hC.agree x p

variable {k hD hE}

/-- Above the death of the loop a handle less a tube sees its points by their circles alone. -/
theorem handleMinusTube_comp_deathMatrix {p q p' q' : MarkedPoint E.toUnorientedDiagram}
    (hp : ∀ B, markedCircle p (M.loopState B) = markedCircle p' (M.loopState B))
    (hq : ∀ B, markedCircle q (M.loopState B) = markedCircle q' (M.loopState B)) :
    handleMinusTube k hE p q ≫ M.deathMatrix k hD hE =
      handleMinusTube k hE p' q' ≫ M.deathMatrix k hD hE := by
  classical
  refine funext fun (C : Finset (Fin E.numCrossings)) =>
    funext fun (B : Finset (Fin D.numCrossings)) => ?_
  refine (Mat_.diagonal_comp (X := fun B => (⟨stateSmoothing hE B⟩ : UndottedCob k 0))
    (Y := fun B => ⟨stateSmoothing hE B⟩) _ (M.deathMatrix k hD hE) C B).trans (Eq.trans ?_
    (Mat_.diagonal_comp (X := fun B => (⟨stateSmoothing hE B⟩ : UndottedCob k 0))
    (Y := fun B => ⟨stateSmoothing hE B⟩) _ (M.deathMatrix k hD hE) C B).symm)
  simp only [deathMatrix]
  split_ifs with h
  · subst h
    rw [tubeEnd_congr (hp B) (hp B), tubeEnd_congr (hp B) (hq B)]
  · simp

/-- So does it below the birth. -/
theorem bornMatrix_comp_handleMinusTube {p q p' q' : MarkedPoint E.toUnorientedDiagram}
    (hp : ∀ B, markedCircle p (M.loopState B) = markedCircle p' (M.loopState B))
    (hq : ∀ B, markedCircle q (M.loopState B) = markedCircle q' (M.loopState B)) :
    M.bornMatrix k hD hE ≫ handleMinusTube k hE p q =
      M.bornMatrix k hD hE ≫ handleMinusTube k hE p' q' := by
  classical
  refine funext fun (B : Finset (Fin D.numCrossings)) =>
    funext fun (C : Finset (Fin E.numCrossings)) => ?_
  refine (Mat_.comp_diagonal (X := fun B => (⟨stateSmoothing hE B⟩ : UndottedCob k 0))
    (Y := fun B => ⟨stateSmoothing hE B⟩) _ (M.bornMatrix k hD hE) B C).trans (Eq.trans ?_
    (Mat_.comp_diagonal (X := fun B => (⟨stateSmoothing hE B⟩ : UndottedCob k 0))
    (Y := fun B => ⟨stateSmoothing hE B⟩) _ (M.bornMatrix k hD hE) B C).symm)
  simp only [bornMatrix]
  split_ifs with h
  · subst h
    rw [tubeEnd_congr (hp B) (hp B), tubeEnd_congr (hp B) (hq B)]
  · simp

end ReidemeisterOneData

namespace Twin

variable {k : Type*} [CommRing k] {D D' E E' : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar}
  {hD' : (ofLinkDiagram D').IsPlanar} {hE : (ofLinkDiagram E).IsPlanar}
  {hE' : (ofLinkDiagram E').IsPlanar}

/-- The negative of a twin is a twin. -/
theorem IsTwinMap.neg {τ : Twin D D'} {τ' : Twin E E'} {F : allStates k hD ⟶ allStates k hE}
    {F' : allStates k hD' ⟶ allStates k hE'} (h : IsTwinMap τ τ' k F F') :
    IsTwinMap τ τ' k (-F) F' := by
  obtain ⟨ε, hε⟩ := h.agrees
  have hF : ∀ B C, (-F) B C = (-F B C : StateHom k hD hE B C) := fun _ _ => rfl
  refine ⟨fun B C e => (hF B C).trans ((congrArg Neg.neg (h.eq_zero B C e)).trans neg_zero),
    h.eq_zero', fun B C hB e hC =>
      (hF B C).trans ((congrArg Neg.neg (h.balanced B C hB e hC)).trans neg_zero),
    -ε, fun B C hB e => ?_⟩
  refine (hε B C hB e).trans ?_
  simp only [show ((-F) B C : StateHom k hD hE B C) = -F B C from hF B C, Preadditive.neg_comp,
    Units.val_neg, Int.cast_neg, neg_mul, neg_smul, smul_neg, neg_neg]

/-- Two first moves between twins that put a switched crossing on the arc and agree on the rest.
The loop is then cut off by the other smoothing. -/
structure IsOneStep (τ : Twin D D') (τ' : Twin E E') (M : ReidemeisterOneData D E)
    (M' : ReidemeisterOneData D' E') : Prop where
  /-- The old crossings correspond as before. -/
  crossing_old : ∀ c, τ'.crossing (M.old c) = M'.old (τ.crossing c)
  /-- The crossings of the curls correspond. -/
  crossing_crossing : τ'.crossing M.crossing = M'.crossing
  /-- It is switched. -/
  arc_eq : τ'.arc = insert M.crossing (τ.arc.image M.old)
  /-- The old crossings keep the parity of their places. -/
  odd_old : ∀ c ∈ τ.arc, τ'.odd (M.old c) = τ.odd c
  /-- The loops start at slots of different parity. -/
  s_ne : (M'.s : ℕ) % 2 ≠ (M.s : ℕ) % 2
  /-- The points correspond, up to their circles. -/
  curlPoint : ∀ B p, markedCircle (τ'.point (M.curlPoint p)) (M'.loopState (τ.state B)) =
    markedCircle (M'.curlPoint (τ.point p)) (M'.loopState (τ.state B))
  /-- The loops correspond, up to their circles. -/
  loopPoint : ∀ B, markedCircle (τ'.point M.loopPoint) (M'.loopState (τ.state B)) =
    markedCircle M'.loopPoint (M'.loopState (τ.state B))
  /-- The strands correspond, up to their circles. -/
  strandPoint : ∀ B, markedCircle (τ'.point M.strandPoint) (M'.loopState (τ.state B)) =
    markedCircle M'.strandPoint (M'.loopState (τ.state B))

namespace IsOneStep

variable {τ : Twin D D'} {τ' : Twin E E'} {M : ReidemeisterOneData D E}
  {M' : ReidemeisterOneData D' E'} (h : IsOneStep τ τ' M M') (B : Finset (Fin D.numCrossings))
include h

theorem old_mem_arc_iff (c : Fin D.numCrossings) : M.old c ∈ τ'.arc ↔ c ∈ τ.arc := by
  simp [h.arc_eq, (M.old_lt_crossing c).ne, M.old_inj.eq_iff]

theorem crossing_mem : M.crossing ∈ τ'.arc := by simp [h.arc_eq]

theorem state_loopState : τ'.state (M.loopState B) = M'.loopState (τ.state B) := by
  classical
  refine Finset.ext fun z => ?_
  obtain ⟨x, rfl⟩ := τ'.crossing.surjective z
  have e : τ'.crossing x ∈ τ'.state (M.loopState B) ↔ x ∈ symmDiff (M.loopState B) τ'.arc := by
    rw [state_apply]
    exact Finset.mem_map' _
  rw [e, Finset.mem_symmDiff]
  rcases M.eq_crossing_or_exists_old x with rfl | ⟨c, rfl⟩
  · rw [h.crossing_crossing, M.crossing_mem_loopState_iff, M'.crossing_mem_loopState_iff]
    have := h.s_ne
    simp [h.crossing_mem]
    omega
  · rw [h.crossing_old, M.old_mem_loopState_iff, h.old_mem_arc_iff, M'.old_mem_loopState_iff,
      state_apply]
    exact Finset.mem_symmDiff.symm.trans (Finset.mem_map' τ.crossing.toEmbedding).symm

theorem restHeight_loopState : restHeight τ'.arc (M.loopState B) = restHeight τ.arc B := by
  classical
  have e : M.loopState B \ τ'.arc = (B \ τ.arc).image M.old := by
    ext z
    rcases M.eq_crossing_or_exists_old z with rfl | ⟨c, rfl⟩
    · simpa [h.crossing_mem] using fun c _ _ => (M.old_lt_crossing c).ne
    · simp [M.old_mem_loopState_iff, h.old_mem_arc_iff, M.old_inj.eq_iff]
  rw [restHeight, restHeight, e, card_image_of_injective _ M.old_inj]

theorem isBalanced_loopState_iff : τ'.IsBalanced (M.loopState B) ↔ τ.IsBalanced B := by
  classical
  have hs : E.isPositive M.crossing = decide ((M.s : ℕ) % 2 = 0) :=
    LinkDiagram.isPositive_of_isKink M.isKink
  have hnot : ∀ X : Finset (Fin D.numCrossings), M.crossing ∉ X.image M.old := fun X => by
    simpa using fun c _ => (M.old_lt_crossing c).ne
  have hfilter : τ'.arc.filter (fun c => E.isPositive c = false) =
      if (M.s : ℕ) % 2 = 0 then (τ.arc.filter fun c => D.isPositive c = false).image M.old
      else insert M.crossing ((τ.arc.filter fun c => D.isPositive c = false).image M.old) := by
    have e : (τ.arc.image M.old).filter (fun c => E.isPositive c = false) =
        (τ.arc.filter fun c => D.isPositive c = false).image M.old := by
      rw [Finset.filter_image]
      exact congrArg _ (Finset.filter_congr fun c _ => by rw [M.isPositive_eq c]; rfl)
    rw [h.arc_eq, Finset.filter_insert, e, hs]
    by_cases h0 : (M.s : ℕ) % 2 = 0 <;> simp [h0]
  have hinter : M.loopState B ∩ τ'.arc = if (M.s : ℕ) % 2 = 0 then (B ∩ τ.arc).image M.old
      else insert M.crossing ((B ∩ τ.arc).image M.old) := by
    ext z
    rcases M.eq_crossing_or_exists_old z with rfl | ⟨c, rfl⟩
    · split_ifs with h0 <;> simp [M.crossing_mem_loopState_iff, h.crossing_mem, h0, hnot]
      omega
    · split_ifs <;> simp [M.old_mem_loopState_iff, h.old_mem_arc_iff, M.old_inj.eq_iff,
        (M.old_lt_crossing c).ne]
  rw [IsBalanced, IsBalanced, hfilter, hinter]
  split_ifs <;> simp [card_insert_of_notMem (hnot _), card_image_of_injective _ M.old_inj]

/-- The gauges of a balanced state and the state over it differ by a constant. -/
theorem gauge_add_gauge (hB : τ.IsBalanced B) :
    τ.gauge B + τ'.gauge (M.loopState B) =
      if (M.s : ℕ) % 2 = 1 then (τ.arc.card : ZMod 2) +
        (τ.arc.filter fun c => D.isPositive c = false).card + bit (τ'.odd M.crossing)
      else 0 := by
  classical
  have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
  have key : τ'.gauge (M.loopState B) = τ.gauge B + if M.crossing ∈ M.loopState B then
      ((τ.arc \ B).card : ZMod 2) + bit (τ'.odd M.crossing) else 0 := by
    rw [gauge, h.arc_eq]
    exact switchGauge_append_one (ι := M.old) (ι' := M'.old) (fun _ _ h => h) (fun _ _ h => h)
      M.eq_crossing_or_exists_old M.old_lt_crossing h.crossing_old
      (fun x => h.crossing_crossing.symm ▸ M'.old_lt_crossing x) h.odd_old
      (M.old_mem_loopState_iff B)
  have hcard : ((τ.arc \ B).card : ZMod 2) = (τ.arc.card : ZMod 2) +
      (τ.arc.filter fun c => D.isPositive c = false).card := by
    rw [← hB, Finset.inter_comm, ← card_sdiff_add_card_inter τ.arc B, Nat.cast_add]
    linear_combination -(h2 ((τ.arc ∩ B).card : ZMod 2))
  simp only [key, M.crossing_mem_loopState_iff, hcard]
  linear_combination h2 (τ.gauge B)

theorem isTwinMap_aux {C : Finset (Fin E.numCrossings)} :
    τ'.state C = M'.loopState (τ.state B) ↔ C = M.loopState B := by
  rw [← h.state_loopState, τ'.state.injective.eq_iff]

/-- The births of twin loops are twins. -/
theorem isTwinMap_born : IsTwinMap τ τ' k (M.bornMatrix k hD hE) (M'.bornMatrix k hD' hE') := by
  classical
  refine ⟨fun B C hlt => if_neg fun e => ?_, fun B C hlt => ?_,
    fun B C hB _ hC => if_neg fun e => ?_, (-1) ^ (if (M.s : ℕ) % 2 = 1 then (τ.arc.card : ZMod 2) +
      (τ.arc.filter fun c => D.isPositive c = false).card + bit (τ'.odd M.crossing) else 0).val,
    fun B C hB _ => ?_⟩
  · subst e
    exact lt_irrefl _ (h.restHeight_loopState B ▸ hlt)
  · obtain ⟨B, rfl⟩ := τ.state.surjective B
    obtain ⟨C, rfl⟩ := τ'.state.surjective C
    refine if_neg fun e => ?_
    obtain rfl := (h.isTwinMap_aux B).1 e
    rw [restHeight_state, restHeight_state, h.restHeight_loopState] at hlt
    exact lt_irrefl _ hlt
  · subst e
    exact hC ((h.isBalanced_loopState_iff B).2 hB)
  by_cases hC : C = M.loopState B
  swap
  · rw [show M.bornMatrix k hD hE B C = 0 from if_neg hC,
      show M'.bornMatrix k hD' hE' (τ.state B) (τ'.state C) = 0 from
        if_neg fun e => hC ((h.isTwinMap_aux B).1 e)]
    simp
  subst hC
  rw [sign_eq B _ (h.gauge_add_gauge B hB)]
  push_cast
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul,
    show M.bornMatrix k hD hE B (M.loopState B) = _ from if_pos rfl,
    show M'.bornMatrix k hD' hE' (τ.state B) (τ'.state (M.loopState B)) = _
      from if_pos (h.state_loopState B)]
  refine pointSurface_comp_eq_comp k hD hD' hE hE' (τ.markedCircle_point B) τ.point.surjective
    (τ'.markedCircle_point _) τ'.point.surjective (fun p q e => ⟨τ.point p, _, rfl, rfl, ?_⟩)
    fun p q e => ⟨τ.point.symm p, _, rfl, by rw [Equiv.apply_symm_apply], ?_⟩
  · rw [e, h.state_loopState]
    exact (h.curlPoint B p).symm
  · rw [e, h.state_loopState]
    exact (h.curlPoint B _).trans (by rw [Equiv.apply_symm_apply])

/-- The deaths of twin loops are twins. -/
theorem isTwinMap_death : IsTwinMap τ' τ k (M.deathMatrix k hD hE) (M'.deathMatrix k hD' hE') := by
  classical
  refine ⟨fun C B hlt => if_neg fun e => ?_, fun C B hlt => ?_,
    fun C B hC _ hB => if_neg fun e => ?_, (-1) ^ (if (M.s : ℕ) % 2 = 1 then (τ.arc.card : ZMod 2) +
      (τ.arc.filter fun c => D.isPositive c = false).card + bit (τ'.odd M.crossing) else 0).val,
    fun C B hC _ => ?_⟩
  · subst e
    exact lt_irrefl _ (h.restHeight_loopState B ▸ hlt)
  · obtain ⟨B, rfl⟩ := τ.state.surjective B
    obtain ⟨C, rfl⟩ := τ'.state.surjective C
    refine if_neg fun e => ?_
    obtain rfl := (h.isTwinMap_aux B).1 e
    rw [restHeight_state, restHeight_state, h.restHeight_loopState] at hlt
    exact lt_irrefl _ hlt
  · subst e
    exact hB ((h.isBalanced_loopState_iff B).1 hC)
  by_cases hC' : C = M.loopState B
  swap
  · rw [show M.deathMatrix k hD hE C B = 0 from if_neg hC',
      show M'.deathMatrix k hD' hE' (τ'.state C) (τ.state B) = 0 from
        if_neg fun e => hC' ((h.isTwinMap_aux B).1 e)]
    simp
  subst hC'
  rw [sign_eq _ B ((add_comm _ _).trans
    (h.gauge_add_gauge B ((h.isBalanced_loopState_iff B).1 hC)))]
  push_cast
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul,
    show M.deathMatrix k hD hE (M.loopState B) B = _ from if_pos rfl,
    show M'.deathMatrix k hD' hE' (τ'.state (M.loopState B)) (τ.state B) = _
      from if_pos (h.state_loopState B)]
  refine pointSurface_comp_eq_comp k hE hE' hD hD' (τ'.markedCircle_point _) τ'.point.surjective
    (τ.markedCircle_point B) τ.point.surjective (fun q p e => ⟨_, τ.point p, rfl, ?_, rfl⟩)
    fun q p e => ⟨_, τ.point.symm p, rfl, ?_, by rw [Equiv.apply_symm_apply]⟩
  · rw [e, h.state_loopState]
    exact (h.curlPoint B p).symm
  · rw [e, h.state_loopState]
    exact (h.curlPoint B _).trans (by rw [Equiv.apply_symm_apply])

omit h

/-- A curl made, carried along and undone is a twin of such a curl of switched crossing, if the
loop and the strand of the first are carried, where the height is kept, to the strand and the loop
of the second. -/
theorem isTwinMap_comp_comp {G G' H H' : LinkDiagram} {hG : (ofLinkDiagram G).IsPlanar}
    {hG' : (ofLinkDiagram G').IsPlanar} {hH : (ofLinkDiagram H).IsPlanar}
    {hH' : (ofLinkDiagram H').IsPlanar} (hM : IsOneStep τ τ' M M') {σ : Twin H H'}
    {σ' : Twin G G'} {N : ReidemeisterOneData H G} {N' : ReidemeisterOneData H' G'}
    (hN : IsOneStep σ σ' N N') (hs : (N.s : ℕ) % 2 = (M.s : ℕ) % 2)
    {F : allStates k hE ⟶ allStates k hG} {F' : allStates k hE' ⟶ allStates k hG'}
    (hF : IsTwinMap τ' σ' k F F') {p q : MarkedPoint G.toUnorientedDiagram}
    (hcarry : CarriesPairKept τ'.arc σ'.arc F M.loopPoint M.strandPoint p q)
    (hp : ∀ B, markedCircle p (N.loopState B) = markedCircle N.strandPoint (N.loopState B))
    (hq : ∀ B, markedCircle q (N.loopState B) = markedCircle N.loopPoint (N.loopState B)) :
    IsTwinMap τ σ k
      (@CategoryStruct.comp _ _ (allStates k hD) (allStates k hE) _ (M.formalEntry k hD hE)
        (F ≫ (N.retractEntry k hH hG : allStates k hG ⟶ allStates k hH)))
      (@CategoryStruct.comp _ _ (allStates k hD') (allStates k hE') _ (M'.formalEntry k hD' hE')
        (F' ≫ (N'.retractEntry k hH' hG' : allStates k hG' ⟶ allStates k hH'))) := by
  have e₁ := hM.s_ne
  have e₂ := hN.s_ne
  by_cases h0 : (M.s : ℕ) % 2 = 0
  · have hin : IsTwinMap τ' σ' k (handleMinusTube k hE M.loopPoint M.strandPoint ≫ F)
        (F' ≫ handleMinusTube k hG' (σ'.point q) (σ'.point p)) :=
      ((hF.comp (σ'.isTwinMap_handleMinusTube q p)).neg).congr fun B C hle =>
        hcarry.handleMinusTube_comp hle
    rw [M.formalEntry_eq_bornMatrix_comp k hD hE h0,
      N.retractEntry_eq_deathMatrix k hH hG (hs.trans h0),
      M'.formalEntry_eq_bornMatrix k hD' hE' (by omega),
      N'.retractEntry_eq_handleMinusTube_comp k hH' hG' (by omega),
      ← N'.handleMinusTube_comp_deathMatrix (p := σ'.point q) (q := σ'.point p)
        (fun B => ?_) (fun B => ?_)]
    · have h := (hM.isTwinMap_born (k := k) (hD := hD) (hD' := hD')).comp
        (hin.comp (hN.isTwinMap_death (k := k) (hD := hH) (hD' := hH')))
      simpa only [Category.assoc] using h
    · obtain ⟨B, rfl⟩ := σ.state.surjective B
      have e := hN.loopPoint B
      rw [← hN.state_loopState B] at e ⊢
      exact ((σ'.markedCircle_point _ _ _).2 (hq B)).trans e
    · obtain ⟨B, rfl⟩ := σ.state.surjective B
      have e := hN.strandPoint B
      rw [← hN.state_loopState B] at e ⊢
      exact ((σ'.markedCircle_point _ _ _).2 (hp B)).trans e
  · have hin : IsTwinMap τ' σ' k (F ≫ handleMinusTube k hG q p)
        (handleMinusTube k hE' (τ'.point M.loopPoint) (τ'.point M.strandPoint) ≫ F') :=
      (((τ'.isTwinMap_handleMinusTube _ _).comp hF).neg).congr fun B C hle => by
        have e := hcarry.handleMinusTube_comp hle
        exact (neg_eq_iff_eq_neg.2 e).symm
    rw [M.formalEntry_eq_bornMatrix k hD hE h0,
      N.retractEntry_eq_handleMinusTube_comp k hH hG (by omega),
      M'.formalEntry_eq_bornMatrix_comp k hD' hE' (by omega),
      N'.retractEntry_eq_deathMatrix k hH' hG' (by omega),
      ← N.handleMinusTube_comp_deathMatrix hq hp,
      ← M'.bornMatrix_comp_handleMinusTube (p := τ'.point M.loopPoint)
        (q := τ'.point M.strandPoint) (fun B => ?_) (fun B => ?_)]
    · have h := (hM.isTwinMap_born (k := k) (hD := hD) (hD' := hD')).comp
        (hin.comp (hN.isTwinMap_death (k := k) (hD := hH) (hD' := hH')))
      simpa only [Category.assoc] using h
    · obtain ⟨B, rfl⟩ := τ.state.surjective B
      exact hM.loopPoint B
    · obtain ⟨B, rfl⟩ := τ.state.surjective B
      exact hM.strandPoint B

end IsOneStep

end Twin

end Canon.LinkHomology

end
