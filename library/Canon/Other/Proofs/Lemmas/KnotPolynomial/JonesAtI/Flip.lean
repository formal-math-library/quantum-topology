import Canon.Other.Proofs.Lemmas.Knot.ReidemeisterInvariance
import Canon.Other.Proofs.Lemmas.Knot.ResolutionSum
import Canon.Other.Proofs.Lemmas.Knot.DiagramIso
import Canon.Other.Proofs.Lemmas.KnotPolynomial.KauffmanExistence.StackFamily
import Mathlib.Tactic.Ring

/-!
# Reversals of components and evenly linked diagrams

A marking of the slots that is constant on components says which components to turn round. The
crossings between the two parts then sum to twice a linking number; a diagram is evenly linked
when these sums are all divisible by four. Changing a crossing of a component with itself keeps
this property; at a crossing of two components only one of the two diagrams can have it, and then
the oriented smoothing has it as well.
-/

namespace Canon.LinkDiagram

open Finset UnorientedDiagram

variable (D : LinkDiagram)

/-- A marking of the slots that is constant along edges and through crossings. -/
def IsFlip (f : Fin D.numCrossings × Fin 4 → Bool) : Prop :=
  (∀ x, f (D.opposite x) = f x) ∧ ∀ x, f (D.edge x) = f x

/-- The sum of the signs of the crossings whose two strands have different marks. -/
def flipSum (f : Fin D.numCrossings × Fin 4 → Bool) : ℤ :=
  ∑ c, if f (c, 0) = f (c, 1) then 0 else D.sign c

/-- Every part of the components is linked evenly with the rest. -/
def IsEvenlyLinked : Prop := ∀ f, D.IsFlip f → (4 : ℤ) ∣ D.flipSum f

variable {D} {f : Fin D.numCrossings × Fin 4 → Bool} {c : Fin D.numCrossings}

/-- A marking is constant on the components. -/
theorem IsFlip.eq_of_rel (hf : D.IsFlip f) {x y : Fin D.numCrossings × Fin 4}
    (h : D.componentSetoid x y) : f x = f y := by
  induction h with
  | rel x y h =>
    rcases h with rfl | rfl
    exacts [(hf.2 x).symm, (hf.1 x).symm]
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Whether two neighbouring slots agree does not depend on the pair chosen. -/
theorem IsFlip.crossing_eq_iff (hf : D.IsFlip f) (d : Fin D.numCrossings) (j : Fin 4) :
    f (d, 0 + j) = f (d, 1 + j) ↔ f (d, 0) = f (d, 1) := by
  have h2 : f (d, 2) = f (d, 0) := hf.1 (d, 0)
  have h3 : f (d, 3) = f (d, 1) := hf.1 (d, 1)
  fin_cases j <;> simp [h2, h3] <;> exact eq_comm

/-- Turning the slots turns a marking into one of the switched diagram. -/
theorem IsFlip.switchCrossing (hf : D.IsFlip f) :
    (D.switchCrossing c).IsFlip (fun x => f (D.rotateSlots
      (fun d => if d = c then (if D.isPositive c then 3 else 1) else 0) x)) := by
  set k : Fin D.numCrossings → Fin 4 :=
    fun d => if d = c then (if D.isPositive c then 3 else 1) else 0
  refine ⟨fun x => ?_, fun (x : Fin D.numCrossings × Fin 4) => ?_⟩
  · refine Eq.trans (congrArg f ?_) (hf.1 _)
    exact Prod.ext rfl ((by decide : ∀ r j : Fin 4, r + 2 + j = r + j + 2) _ _)
  · show f (D.rotateSlots k ((D.rotateSlots k).symm (D.edge (D.rotateSlots k x)))) = _
    rw [Equiv.apply_symm_apply]
    exact hf.2 _

/-- Every marking of the switched diagram comes from one of the diagram. -/
theorem exists_isFlip_of_switchCrossing {g : Fin D.numCrossings × Fin 4 → Bool}
    (hg : (D.switchCrossing c).IsFlip g) :
    ∃ f, D.IsFlip f ∧ g = fun x => f (D.rotateSlots
      (fun d => if d = c then (if D.isPositive c then 3 else 1) else 0) x) := by
  set k : Fin D.numCrossings → Fin 4 :=
    fun d => if d = c then (if D.isPositive c then 3 else 1) else 0
  set ρ := D.rotateSlots k with hρ
  refine ⟨g ∘ ρ.symm, ⟨fun x => ?_, fun x => ?_⟩, funext fun x => by simp⟩
  · refine Eq.trans (congrArg g ?_) (hg.1 (ρ.symm x))
    exact Prod.ext rfl ((by decide : ∀ r j : Fin 4, r + 2 - j = r - j + 2) _ _)
  · refine Eq.trans (congrArg g ?_) (hg.2 (ρ.symm x))
    show _ = ρ.symm (D.edge (ρ (ρ.symm x)))
    rw [Equiv.apply_symm_apply]

/-- The sum of a marking after a switch. -/
theorem IsFlip.flipSum_switchCrossing (hf : D.IsFlip f) :
    (D.switchCrossing c).flipSum (fun x => f (D.rotateSlots
      (fun d => if d = c then (if D.isPositive c then 3 else 1) else 0) x)) =
      D.flipSum f - if f (c, 0) = f (c, 1) then 0 else 2 * D.sign c := by
  set k : Fin D.numCrossings → Fin 4 :=
    fun d => if d = c then (if D.isPositive c then 3 else 1) else 0
  have h : ∀ d : Fin D.numCrossings,
      (if f (d, 0 + k d) = f (d, 1 + k d) then 0 else (D.switchCrossing c).sign d) =
      (if f (d, 0) = f (d, 1) then 0 else D.sign d) -
        if d = c then (if f (c, 0) = f (c, 1) then 0 else 2 * D.sign c) else 0 := fun d => by
    simp only [hf.crossing_eq_iff]
    show (if f (d, 0) = f (d, 1) then 0
      else (if (if d = c then !D.isPositive d else D.isPositive d) then (1 : ℤ) else -1)) = _
    by_cases hd : d = c
    · subst hd
      by_cases he : f (d, 0) = f (d, 1) <;> cases hp : D.isPositive d <;> simp [sign, hp, he]
    · simp [sign, hd]
  show ∑ d : Fin D.numCrossings,
    (if f (d, 0 + k d) = f (d, 1 + k d) then 0 else (D.switchCrossing c).sign d) = _
  rw [sum_congr rfl fun d _ => h d, sum_sub_distrib, sum_ite_eq', if_pos (mem_univ c), flipSum]

/-- Switching a crossing of a component with itself keeps even linking. -/
theorem isEvenlyLinked_switchCrossing_iff (hc : D.componentSetoid (c, 0) (c, 1)) :
    (D.switchCrossing c).IsEvenlyLinked ↔ D.IsEvenlyLinked := by
  constructor
  · intro h f hf
    have e := (hf.flipSum_switchCrossing (c := c)).trans
      (by rw [if_pos (hf.eq_of_rel hc), sub_zero])
    exact (congrArg ((4 : ℤ) ∣ ·) e).mp (h _ hf.switchCrossing)
  · intro h g hg
    obtain ⟨f, hf, rfl⟩ := exists_isFlip_of_switchCrossing hg
    have e := (hf.flipSum_switchCrossing (c := c)).trans
      (by rw [if_pos (hf.eq_of_rel hc), sub_zero])
    exact (congrArg ((4 : ℤ) ∣ ·) e).mpr (h f hf)

/-- At a crossing of two components only one of the two diagrams is evenly linked. -/
theorem IsEvenlyLinked.not_switchCrossing (h : D.IsEvenlyLinked)
    (hc : ¬ D.componentSetoid (c, 0) (c, 1)) : ¬ (D.switchCrossing c).IsEvenlyLinked := by
  classical
  intro h'
  let f : Fin D.numCrossings × Fin 4 → Bool := fun x => decide (D.componentSetoid x (c, 0))
  have hiff : ∀ x y, D.componentSetoid x y → f x = f y := fun x y hxy => by
    simp only [f, decide_eq_decide]
    exact ⟨fun h => .trans _ _ _ (.symm _ _ hxy) h, fun h => .trans _ _ _ hxy h⟩
  have hf : D.IsFlip f :=
    ⟨fun x => (hiff _ _ (.rel _ _ (Or.inr rfl))).symm,
      fun x => (hiff _ _ (.rel _ _ (Or.inl rfl))).symm⟩
  have hne : f (c, 0) ≠ f (c, 1) := by
    simp only [f, ne_eq, decide_eq_decide]
    exact fun h => hc (.symm _ _ (h.1 (.refl _)))
  have h2 := h' _ (hf.switchCrossing (c := c))
  rw [hf.flipSum_switchCrossing, if_neg hne] at h2
  obtain ⟨a, ha⟩ := h f hf
  obtain ⟨b, hb⟩ := h2
  have : D.sign c = 1 ∨ D.sign c = -1 := by cases hp : D.isPositive c <;> simp [sign, hp]
  omega

section Smoothing

variable (D) (c : Fin D.numCrossings)

/-- The sum of a marking that agrees at `c` is that of its restriction to the smoothing. -/
theorem flipSum_smooth {f : Fin D.numCrossings × Fin 4 → Bool} (h : f (c, 0) = f (c, 1)) :
    (D.smooth c).flipSum (fun y => f ((D.slotsAway c).symm y : Fin D.numCrossings × Fin 4)) =
      D.flipSum f := by
  symm
  rw [flipSum, ← add_sum_erase univ _ (mem_univ c), if_pos h, zero_add,
    sum_subtype (univ.erase c) (p := fun d => d ≠ c) (fun d => by simp)]
  refine Fintype.sum_equiv (skipEquiv c) _ _ fun d => ?_
  have e : ∀ t : Fin 4, (((D.slotsAway c).symm (skipEquiv c d, t) : _) :
      Fin D.numCrossings × Fin 4) = (d.1, t) := fun t =>
    congrArg Subtype.val ((D.slotsAway c).symm_apply_apply ⟨(d.1, t), d.2⟩)
  show _ = if f ((D.slotsAway c).symm (skipEquiv c d, 0)).1 =
      f ((D.slotsAway c).symm (skipEquiv c d, 1)).1 then 0 else (D.smooth c).sign (skipEquiv c d)
  rw [e, e]
  simp [sign, LinkDiagram.smooth]

variable {D c}

/-- A marking of the smoothing at a crossing of two components comes from one of the diagram. -/
theorem IsFlip.exists_extension {g : Fin (D.numCrossings - 1) × Fin 4 → Bool}
    (hg : (D.smooth c).IsFlip g) (hc : ¬ D.componentSetoid (c, 0) (c, 1)) :
    ∃ f, D.IsFlip f ∧ f (c, 0) = f (c, 1) ∧
      (fun y => f ((D.slotsAway c).symm y : Fin D.numCrossings × Fin 4)) = g := by
  classical
  set b := !D.isPositive c
  let G : Fin D.numCrossings × Fin 4 → Bool := fun z =>
    if h : z.1 = c then false else g (D.slotsAway c ⟨z, h⟩)
  let f : Fin D.numCrossings × Fin 4 → Bool := fun x =>
    if x.1 ≠ c then G x
    else if (D.edge x).1 ≠ c then G (D.edge x) else G (D.edge (D.arcPartner b (D.edge x)))
  have hG : ∀ z, z.1 = c → G z = false := fun z h => dif_pos h
  have hP : ∀ x, D.arcPartner b (D.arcPartner b x) = x := D.arcPartner_arcPartner b
  have hPc : ∀ x, (D.arcPartner b x).1 = x.1 := D.arcPartner_fst b
  have hby : ∀ z, z.1 ≠ c → G (D.bypass c b z) = G z := fun z hz => by
    have h := hg.2 (D.slotsAway c ⟨z, hz⟩)
    have e : (D.smooth c).edge (D.slotsAway c ⟨z, hz⟩) =
        D.slotsAway c (D.bypassPerm c b ⟨z, hz⟩) :=
      congrArg (fun w => D.slotsAway c (D.bypassPerm c b w)) ((D.slotsAway c).symm_apply_apply _)
    erw [e] at h
    simp only [G, dif_neg hz, dif_neg (bypass_spec c b hz).1]
    exact h
  -- the two values at the ends of a smoothed arc
  have hPf : ∀ x, x.1 = c → f (D.arcPartner b x) = f x := by
    suffices key : ∀ x, x.1 = c → (D.edge x).1 ≠ c → f (D.arcPartner b x) = f x by
      intro x hx
      by_cases h₁ : (D.edge x).1 = c
      · by_cases h₂ : (D.edge (D.arcPartner b x)).1 = c
        · have z : ∀ u, u.1 = c → (D.edge u).1 = c → (D.edge (D.arcPartner b u)).1 = c →
              (D.edge (D.arcPartner b (D.edge u))).1 = c := fun u hu hu₁ hu₂ => by
            by_contra hw
            have hs := (bypass_spec c b hw).1
            have e₁ : D.edge (D.edge (D.arcPartner b (D.edge u))) = D.arcPartner b (D.edge u) :=
              D.edge_edge _
            have hm : (D.arcPartner b (D.edge u)).1 = c := (hPc _).trans hu₁
            rw [UnorientedDiagram.bypass, if_neg (by rw [e₁]; exact not_not.2 hm), e₁] at hs
            erw [hP, D.edge_edge, if_neg (not_not.2 hu)] at hs
            exact hs hu₂
          simp only [f, hPc, hx, ne_eq, not_true_eq_false, if_false, h₁, h₂]
          rw [hG _ (z x hx h₁ h₂), hG _ (z (D.arcPartner b x) ((hPc x).trans hx) h₂ (by rwa [hP]))]
        · simpa [hP] using (key (D.arcPartner b x) ((hPc x).trans hx) h₂).symm
      · exact key x hx h₁
    intro x hx h₁
    have e : D.edge (D.edge x) = x := D.edge_edge x
    simp only [f, hPc, hx, ne_eq, not_true_eq_false, if_false, h₁, not_false_eq_true, if_true]
    rw [← hby _ h₁, UnorientedDiagram.bypass, e, if_neg (not_not.2 hx)]
    split_ifs <;> first | rfl | contradiction
  have hedge : ∀ x, f (D.edge x) = f x := by
    intro x
    have e : D.edge (D.edge x) = x := D.edge_edge x
    by_cases hx : x.1 = c <;> by_cases h₁ : (D.edge x).1 = c
    · rw [← hPf x hx]
      simp only [f, hPc, hx, h₁, e, ne_eq, not_true_eq_false, if_false]
      by_cases h₂ : (D.edge (D.arcPartner b x)).1 = c
      · simp only [h₂, not_true_eq_false, if_false]
        have := hPf x hx
        simp only [f, hPc, hx, h₁, h₂, ne_eq, not_true_eq_false, if_false] at this
        rw [hG _ h₂]
        rw [this]
        by_contra hne
        have hw : (D.edge (D.arcPartner b (D.edge x))).1 ≠ c := fun h => hne (hG _ h).symm
        have hs := (bypass_spec c b hw).1
        rw [UnorientedDiagram.bypass, D.edge_edge (D.arcPartner b (D.edge x)),
          if_neg (not_not.2 ((hPc _).trans h₁))] at hs
        erw [hP, e, if_neg (not_not.2 hx)] at hs
        exact hs h₂
      · simp [h₂]
    · simp [f, hx, h₁]
    · simp [f, hx, h₁, e]
    · simp only [f, hx, h₁, ne_eq, not_false_eq_true, if_true]
      rw [← hby x hx, UnorientedDiagram.bypass, if_pos h₁]
  have hoppA : ∀ x, x.1 ≠ c → f (D.opposite x) = f x := fun x hx => by
    have hx' : (D.opposite x).1 ≠ c := hx
    simp only [f, ne_eq, hx, hx', not_false_eq_true, if_true, G, dif_neg]
    refine Eq.trans (congrArg g ?_) (hg.1 (D.slotsAway c ⟨x, hx⟩))
    rfl
  -- the lower strand keeps its mark, the ends of the edges of its component cancelling in pairs
  let h : Fin D.numCrossings × Fin 4 → ℤ := fun x =>
    if D.componentSetoid x (c, 0) ∧ f x = true then (if D.isOutgoing x then -1 else 1) else 0
  have hA : ∀ x y, D.componentSetoid x y →
      (D.componentSetoid x (c, 0) ↔ D.componentSetoid y (c, 0)) := fun x y hxy =>
    ⟨fun h => .trans _ _ _ (.symm _ _ hxy) h, fun h => .trans _ _ _ hxy h⟩
  have hhe : ∀ x, h (D.edge x) = -h x := fun x => by
    simp only [h, hedge, ← hA x (D.edge x) (.rel _ _ (Or.inl rfl)), D.isOutgoing_edge]
    split_ifs <;> simp_all
  have hsum : ∑ x, h x = 0 := by
    have := Equiv.sum_comp D.edge h
    rw [sum_congr rfl fun x _ => hhe x, sum_neg_distrib] at this
    linarith
  have hsum' : ∑ x, (h (D.opposite x) + h x) = 0 := by
    rw [sum_add_distrib, hsum, add_zero]
    exact (Fintype.sum_bijective _ (D.opposite_involutive.bijective) _ h fun _ => rfl).trans hsum
  rw [Fintype.sum_prod_type, sum_eq_single c ?_ (by simp)] at hsum'
  swap
  · intro d _ hd
    refine sum_eq_zero fun s _ => ?_
    simp only [h, hoppA (d, s) hd, ← hA (d, s) _ (.rel _ _ (Or.inr rfl)), D.isOutgoing_opposite]
    split_ifs <;> simp_all
  have hno : ¬ D.componentSetoid (c, 1) (c, 0) := fun e => hc (.symm _ _ e)
  have h20 : D.componentSetoid (c, 2) (c, 0) := .symm _ _ (.rel _ _ (Or.inr rfl))
  have h30 : ¬ D.componentSetoid (c, 3) (c, 0) := fun e =>
    hno ((hA (c, 1) (c, 3) (.rel _ _ (Or.inr rfl))).2 e)
  have h00 : D.componentSetoid (c, 0) (c, 0) := .refl _
  have hout : D.isOutgoing (c, 0) = false ∧ D.isOutgoing (c, 2) = true := ⟨rfl, rfl⟩
  rw [Fin.sum_univ_four] at hsum'
  simp only [h, UnorientedDiagram.opposite, hno, h20, h30, h00, hout.1, hout.2, true_and,
    false_and, if_false, Fin.reduceAdd, if_true, Bool.false_eq_true] at hsum'
  have h02 : f (c, 0) = f (c, 2) := by
    cases h0 : f (c, 0) <;> cases h2 : f (c, 2) <;> simp [h0, h2] at hsum' ⊢
  have hall : f (c, 1) = f (c, 0) ∧ f (c, 3) = f (c, 0) := by
    have p0 := hPf (c, 0) rfl
    have p2 := hPf (c, 2) rfl
    cases hp : D.isPositive c <;>
      simp [b, hp, UnorientedDiagram.arcPartner, UnorientedDiagram.smoothPartner] at p0 p2
    · exact ⟨p2.trans h02.symm, p0⟩
    · exact ⟨p0, p2.trans h02.symm⟩
  refine ⟨f, ⟨fun x => ?_, hedge⟩, hall.1.symm, funext fun y => ?_⟩
  · obtain ⟨d, s⟩ := x
    by_cases hd : d = c
    · subst hd
      fin_cases s <;> simp [UnorientedDiagram.opposite, h02, hall.1, hall.2]
    · exact hoppA _ hd
  · have hy := ((D.slotsAway c).symm y).2
    simp only [f, ne_eq, hy, not_false_eq_true, if_true, G, dif_neg]
    exact congrArg g ((D.slotsAway c).apply_symm_apply y)

/-- The smoothing of an evenly linked diagram at a crossing of two components is evenly linked. -/
theorem IsEvenlyLinked.smooth (h : D.IsEvenlyLinked) (hc : ¬ D.componentSetoid (c, 0) (c, 1)) :
    (D.smooth c).IsEvenlyLinked := fun g hg => by
  obtain ⟨f, hf, he, rfl⟩ := hg.exists_extension hc
  exact (congrArg ((4 : ℤ) ∣ ·) (D.flipSum_smooth c he)).mpr (h f hf)

/-- The components of a smoothing are those of the diagram with the one crossing resolved. -/
lemma numComponents_smooth_eq :
    (D.smooth c).numComponents =
      D.resolveCircles (Function.update (fun _ => 2) c (if D.isPositive c then 0 else 1)) +
        D.numFreeCircles := by
  classical
  set π : Fin D.numCrossings → Fin 3 :=
    Function.update (fun _ => 2) c (if D.isPositive c then 0 else 1)
  have hπ : ∀ d, (¬ ∃ i, D.unskip c i = d) →
      π d = if (!D.isPositive c) then 1 else 0 := fun d hd => by
    obtain rfl : d = c := by_contra fun h => hd ⟨skipEquiv c ⟨d, h⟩, by simp [unskip]⟩
    cases h : D.isPositive d <;> simp [π, h]
  have hstate : (isContraction_smooth (D := D.toUnorientedDiagram) c
      (!D.isPositive c)).state π = fun _ => 2 := funext fun i => by
    have : D.unskip c i ≠ c := ((skipEquiv c).symm i).2
    simp [IsContraction.state, SkeinState.pullState, isOddTurn, π, this]
  have h := (isContraction_smooth (D := D.toUnorientedDiagram) c
    (!D.isPositive c)).resolveCircles_add hπ
  rw [hstate] at h
  show ((D.toUnorientedDiagram.smooth c (!D.isPositive c))).numComponents = _
  rw [UnorientedDiagram.numComponents_eq_resolveCircles]
  exact h.symm

/-- The oriented smoothing has one component more at a crossing of a component with itself. -/
theorem numComponents_smooth_of_rel (hc : D.componentSetoid (c, 0) (c, 1)) :
    (D.smooth c).numComponents = D.numComponents + 1 := by
  rw [numComponents_smooth_eq, UnorientedDiagram.numComponents_eq_resolveCircles]
  have h1 := D.resolveCircles_update_of_rel hc
  cases hp : D.isPositive c <;> simp only [hp, Bool.false_eq_true, if_false, if_true] at h1 ⊢
  · omega
  · have hs := D.resolveCircles_update_sum (fun _ => 2) c
    have h2 : Function.update (fun _ : Fin D.numCrossings => (2 : Fin 3)) c 2 = fun _ => 2 :=
      Function.update_eq_self c _
    rw [Fin.sum_univ_three, h1, add_zero, h2, add_assoc, ← two_mul] at hs
    have h0 : (-2 : ℤ) ^ D.resolveCircles (Function.update (fun _ => 2) c 0) =
        (-2) ^ (D.resolveCircles (fun _ => 2) + 1) := by
      rw [pow_succ]
      linarith
    have h3 := congrArg Int.natAbs h0
    rw [Int.natAbs_pow, Int.natAbs_pow] at h3
    have := Nat.pow_right_injective (le_refl 2) h3
    omega

/-- The oriented smoothing has one component fewer at a crossing of two components. -/
theorem numComponents_smooth_of_not_rel (hc : ¬ D.componentSetoid (c, 0) (c, 1)) :
    (D.smooth c).numComponents + 1 = D.numComponents := by
  rw [numComponents_smooth_eq, UnorientedDiagram.numComponents_eq_resolveCircles]
  have h1 := D.resolveCircles_update_add_one_of_not_rel hc
  cases hp : D.isPositive c <;> simp only [Bool.false_eq_true, if_false, if_true]
  · omega
  · have hs := D.resolveCircles_update_sum (fun _ => 2) c
    have h2 : Function.update (fun _ : Fin D.numCrossings => (2 : Fin 3)) c 2 = fun _ => 2 :=
      Function.update_eq_self c _
    rw [Fin.sum_univ_three, h2, ← h1, pow_succ] at hs
    have h0 : (-2 : ℤ) ^ D.resolveCircles (Function.update (fun _ => 2) c 0) =
        (-2) ^ D.resolveCircles (Function.update (fun _ => 2) c 1) := by linarith
    have h3 := congrArg Int.natAbs h0
    rw [Int.natAbs_pow, Int.natAbs_pow] at h3
    have := Nat.pow_right_injective (le_refl 2) h3
    omega

end Smoothing

end Canon.LinkDiagram
