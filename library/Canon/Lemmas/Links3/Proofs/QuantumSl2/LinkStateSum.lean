import Canon.Lemmas.Links3.Proofs.Diagram.CodeComponents
import Canon.Lemmas.Links3.Proofs.QuantumSl2.ColouredCrossing
import Canon.Lemmas.Links3.Proofs.QuantumSl2.WeightModules
import Canon.Lemmas.Links3.Proofs.StateSum.VertexModel
import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.Network
import Canon.Published3.QuantumSl2.LinkStateSum

/-!
# State sums of coloured links in the bracket variable

A proof sums over the labellings of the edges of an oriented diagram by basis vectors of the modules
on its components; each free circle gives a factor of its own. The official state sum is that of a
downward diagram, in which free circles are edges. Both are cases of a state sum of the code of a
diagram with any turns of the edges and any unit in the place of `q`.

## Main definitions

* `Published3.Links.CodeStateSum.stateSum`: the common form.

## Main results

* `Published3.Links.CodeStateSum.linkStateSum_eq`: the official state sum in the common form.
* `Published3.Links.CodeStateSum.crossingEntry_eq`: the weights of a crossing agree.
* `Published3.Links.CodeStateSum.network_eq_stateSum`: the state sum of the proofs in the common
  form.
-/

open Diagram Finset Canon.QHolonomicity QuantumSl2
open Diagram.PD (ofUnoriented ofLinkOrientation)

namespace Published3.Links.CodeStateSum

universe u

variable {k : Type u} [Field k] {s : kˣ} {κ : Type*}

/-- The weight of the labelling `ℓ` in the state sum of the code of a diagram. The crossings are
drawn with the strands running upwards in the orientation `o`; the edge `e` then makes `t e` full
turns counterclockwise, and `u` stands in the place of `q`. -/
noncomputable def stateWeight {P : PD} (o : P.Orientation) (t : P.Edge → ℤ) (u : kˣ)
    (X : P.Component → WeightModuleB (s ^ 2)) (ℓ : ∀ e, (X (P.edgeComponent e)).ι) : k :=
  vertexStateWeight P (S := fun e => (X (P.edgeComponent e)).ι)
    (Published3.QuantumSl2.crossingEntry o X)
    (fun e a => ((u ^ (-t e * (X (P.edgeComponent e)).wt a) : kˣ) : k)) ℓ

/-- The sum of the weights of all labellings of the edges. -/
noncomputable def stateSum {P : PD} (o : P.Orientation) (t : P.Edge → ℤ) (u : kˣ)
    (X : P.Component → WeightModuleB (s ^ 2)) : k :=
  ∑ ℓ : ∀ e, (X (P.edgeComponent e)).ι, stateWeight o t u X ℓ

/-- **The official state sum** of a downward diagram: its strands run upwards in the opposite
direction, in which the edges turn the other way. -/
theorem linkStateSum_eq (X : DownwardDiagram) (V : X.toPD.Component → WeightModuleB (s ^ 2))
    {o : X.toPD.Orientation} (ho : ∀ d, o.out d = !X.orientation.out d) :
    Published3.QuantumSl2.linkStateSum X V = stateSum o (-X.edgeTurns) (s ^ 2) V := by
  obtain ⟨f, h1, h2, l⟩ := o
  obtain rfl : f = fun d => !X.orientation.out d := funext ho
  refine sum_congr rfl fun ℓ _ => congrArg (_ * ·) (prod_congr rfl fun e _ => ?_)
  change _ = (((s ^ 2) ^ (- -X.edgeTurns e * _) : kˣ) : k)
  rw [neg_neg]

/-- The weight of a crossing for labels that carry the names of their modules, the label of the
upper strand before the crossing first. It vanishes if a strand changes its module. -/
noncomputable def entry (Y : κ → WeightModuleB (s ^ 2)) (positive : Bool)
    (a b a' b' : Σ i, (Y i).ι) : k :=
  open Classical in
  if h : a'.1 = a.1 ∧ b'.1 = b.1 then
    WeightModule.braiding s positive (bracketModule (Y a.1)) (bracketModule (Y b.1)) a.2 b.2
      (cast (congrArg (fun i => (Y i).ι) h.1) a'.2) (cast (congrArg (fun i => (Y i).ι) h.2) b'.2)
  else 0

/-- The weight of a crossing that the strands `a` and `b` leave as they came. -/
theorem entry_eq (Y : κ → WeightModuleB (s ^ 2)) (positive : Bool) {i j i' j' : κ}
    (hi : i' = i) (hj : j' = j) (a : (Y i).ι) (b : (Y j).ι) (a' : (Y i').ι) (b' : (Y j').ι) :
    entry Y positive ⟨i, a⟩ ⟨j, b⟩ ⟨i', a'⟩ ⟨j', b'⟩ =
      WeightModule.braiding s positive (bracketModule (Y i)) (bracketModule (Y j)) a b
        (cast (congrArg (fun i => (Y i).ι) hi) a') (cast (congrArg (fun i => (Y i).ι) hj) b') :=
  dif_pos ⟨hi, hj⟩

/-- **The weights of a crossing agree**: the official weight of a crossing of an oriented diagram is
that of the proofs, with the upper strand on the left if the crossing is positive. -/
theorem crossingEntry_eq (hs : ∀ n : ℕ, n ≠ 0 → (s : k) ^ n ≠ 1) {P : PD} (o : P.Orientation)
    (f : P.Component → κ) (Y : κ → WeightModuleB (s ^ 2)) (c : P.Crossing)
    (ℓ : ∀ i : ZMod 4, (Y (f (P.componentOf (c, i)))).ι) (g : ZMod 4 → Σ i, (Y i).ι)
    (hg : ∀ i, g i = ⟨f (P.componentOf (c, i)), ℓ i⟩) {i : ZMod 4}
    (hi : Published3.QuantumSl2.lowerLeft o c = i) :
    Published3.QuantumSl2.crossingEntry o (fun a => Y (f a)) c ℓ =
      if P.sign o c = 1 then entry Y true (g i) (g (i + 1)) (g (i + 2)) (g (i + 1 + 2))
      else entry Y false (g (i + 1)) (g i) (g (i + 1 + 2)) (g (i + 2)) := by
  subst hi
  rw [Published3.QuantumSl2.crossingEntry]
  simp only [hg]
  have h1 : f (P.componentOf (c, Published3.QuantumSl2.lowerLeft o c + 2)) =
      f (P.componentOf (c, Published3.QuantumSl2.lowerLeft o c)) :=
    congrArg f (P.componentOf_opp (c, _))
  have h2 : f (P.componentOf (c, Published3.QuantumSl2.lowerLeft o c + 1 + 2)) =
      f (P.componentOf (c, Published3.QuantumSl2.lowerLeft o c + 1)) :=
    congrArg f (P.componentOf_opp (c, _))
  rw [entry_eq Y true h1 h2, entry_eq Y false h2 h1, ColouredCrossing.braiding_true_eq,
    ColouredCrossing.braiding_false_eq hs]
  split_ifs with h <;> simp only [h, decide_true, decide_false] <;> rfl

variable (D : Canon.LinkDiagram) (h : D.IsPlanar)

/-- The place of the lower left end of a crossing of an oriented diagram. -/
theorem lowerLeft_ofLinkOrientation (c : Fin D.numCrossings) :
    Published3.QuantumSl2.lowerLeft (ofLinkOrientation D h) c =
      if D.isPositive c then (3 : ZMod 4) else 0 := by
  change (if D.isOutgoing (c, 0) then (if D.isOutgoing (c, 1) then (2 : ZMod 4) else 1) else
    if D.isOutgoing (c, 1) then 3 else 0) = _
  cases hc : D.isPositive c <;> simp [Canon.LinkDiagram.isOutgoing, hc]

/-- The label after a visit is the label before the next one. -/
theorem sigma_after {X : D.Component → Type*} (w : ∀ v, X (D.componentAt v))
    (v : Fin D.numCrossings × Bool) :
    (⟨D.componentAt v, after w v⟩ : Σ i, X i) =
      ⟨D.componentAt (D.nextVisit v), w (D.nextVisit v)⟩ :=
  (Sigma.ext (D.componentAt_nextVisit v) (eqRec_heq _ _).symm).symm

variable {D h}
variable {e : (ofUnoriented D.toUnorientedDiagram h).Component ≃ D.Component}
  (he : ∀ x : Fin D.numCrossings × Fin 4,
    e ((ofUnoriented D.toUnorientedDiagram h).componentOf x) = D.componentOf x)
  (he' : ∀ k, e ((ofUnoriented D.toUnorientedDiagram h).loopComponent k) = Sum.inr k)

include he he' in
/-- The component on which an edge lies. -/
theorem edgeComponent_visitEdgeEquiv (a : (Fin D.numCrossings × Bool) ⊕ Fin D.numFreeCircles) :
    e ((ofUnoriented D.toUnorientedDiagram h).edgeComponent (visitEdgeEquiv D h a)) =
      Sum.elim D.componentAt Sum.inr a := by
  rcases a with v | k
  · exact he _
  · exact he' k

/-- The labellings of the edges of the code are those of the edges between the crossings and of the
free circles. -/
noncomputable def labelEquiv (Y : D.Component → WeightModuleB (s ^ 2)) :
    ((∀ v, (Y (D.componentAt v)).ι) × ∀ j, (Y (Sum.inr j)).ι) ≃
      ∀ E, (Y (e ((ofUnoriented D.toUnorientedDiagram h).edgeComponent E))).ι :=
  (Equiv.sumPiEquivProdPi fun a => (Y (Sum.elim D.componentAt Sum.inr a)).ι).symm.trans
    (Equiv.piCongr
      (Z := fun E => (Y (e ((ofUnoriented D.toUnorientedDiagram h).edgeComponent E))).ι)
      (visitEdgeEquiv D h) fun a => Equiv.cast
        (congrArg (fun i => (Y i).ι) (edgeComponent_visitEdgeEquiv he he' a).symm))

/-- The label of an edge. -/
theorem sigma_labelEquiv (Y : D.Component → WeightModuleB (s ^ 2))
    (p : (∀ v, (Y (D.componentAt v)).ι) × ∀ j, (Y (Sum.inr j)).ι)
    (a : (Fin D.numCrossings × Bool) ⊕ Fin D.numFreeCircles) :
    (⟨_, labelEquiv he he' Y p (visitEdgeEquiv D h a)⟩ : Σ i, (Y i).ι) =
      Sum.elim (fun v => ⟨_, p.1 v⟩) (fun j => ⟨_, p.2 j⟩) a := by
  have h1 := Equiv.piCongr_apply_apply
      (Z := fun E => (Y (e ((ofUnoriented D.toUnorientedDiagram h).edgeComponent E))).ι)
      (visitEdgeEquiv D h) (fun a => Equiv.cast
        (congrArg (fun i => (Y i).ι) (edgeComponent_visitEdgeEquiv he he' a).symm))
      ((Equiv.sumPiEquivProdPi fun a => (Y (Sum.elim D.componentAt Sum.inr a)).ι).symm p) a
  refine (Sigma.ext (edgeComponent_visitEdgeEquiv he he' a) ?_ :
    _ = (⟨_, ((Equiv.sumPiEquivProdPi fun a =>
      (Y (Sum.elim D.componentAt Sum.inr a)).ι).symm p) a⟩ : Σ i, (Y i).ι)).trans ?_
  · exact (heq_of_eq h1).trans (cast_heq _ _)
  · rcases a with v | k <;> rfl

/-- **The weights of a labelling agree.** -/
theorem stateWeight_labelEquiv (hs : ∀ n : ℕ, n ≠ 0 → (s : k) ^ n ≠ 1)
    (τ : Fin D.numCrossings × Bool → ℤ) (Y : D.Component → WeightModuleB (s ^ 2))
    (p : (∀ v, (Y (D.componentAt v)).ι) × ∀ j, (Y (Sum.inr j)).ι) :
    stateWeight (ofLinkOrientation D h)
      (fun E => Sum.elim (fun v => -τ v) (fun _ => -1) ((visitEdgeEquiv D h).symm E)) (-s ^ 2)
      (fun a => Y (e a)) (labelEquiv he he' Y p) =
        networkTerm D s τ (fun i => bracketModule (Y i)) p.1 *
          ∏ j, (((-s ^ 2) ^ (Y (Sum.inr j)).wt (p.2 j) : kˣ) : k) := by
  let g : (ofUnoriented D.toUnorientedDiagram h).Edge → Σ i, (Y i).ι :=
    fun E => ⟨_, labelEquiv he he' Y p E⟩
  let g' : (Fin D.numCrossings × Bool) ⊕ Fin D.numFreeCircles → Σ i, (Y i).ι :=
    Sum.elim (fun v => ⟨_, p.1 v⟩) (fun j => ⟨_, p.2 j⟩)
  have hg : ∀ a, g (visitEdgeEquiv D h a) = g' a := sigma_labelEquiv he he' Y p
  have hg' : ∀ E, g E = g' ((visitEdgeEquiv D h).symm E) := fun E =>
    (congrArg g ((visitEdgeEquiv D h).apply_symm_apply E)).symm.trans (hg _)
  have hin : ∀ c b, g ((ofUnoriented D.toUnorientedDiagram h).edgeOf (c, D.inSlot c b)) =
      ⟨_, p.1 (c, b)⟩ := fun c b =>
    (hg' _).trans (congrArg g' (visitEdgeEquiv_symm_inSlot D h c b))
  have hout : ∀ c b, g ((ofUnoriented D.toUnorientedDiagram h).edgeOf (c, D.outSlot c b)) =
      ⟨_, after (X := fun i => (Y i).ι) p.1 (c, b)⟩ := fun c b =>
    ((hg' _).trans (congrArg g' (visitEdgeEquiv_symm_outSlot D h c b))).trans
      (sigma_after D (X := fun i => (Y i).ι) p.1 (c, b)).symm
  refine Eq.trans (congrArg₂ (· * ·) (prod_congr rfl fun c _ => ?_) ?_) (mul_assoc _ _ _).symm
  · refine (crossingEntry_eq hs (ofLinkOrientation D h) e Y c _
      (fun i => g ((ofUnoriented D.toUnorientedDiagram h).edgeOf (c, i))) (fun i => rfl)
      (lowerLeft_ofLinkOrientation D h c)).trans ?_
    have hb : ∀ pos, entry Y pos
        (g ((ofUnoriented D.toUnorientedDiagram h).edgeOf (c, D.inSlot c true)))
        (g ((ofUnoriented D.toUnorientedDiagram h).edgeOf (c, D.inSlot c false)))
        (g ((ofUnoriented D.toUnorientedDiagram h).edgeOf (c, D.outSlot c true)))
        (g ((ofUnoriented D.toUnorientedDiagram h).edgeOf (c, D.outSlot c false))) =
        WeightModule.braiding s pos (bracketModule (Y (D.componentAt (c, true))))
          (bracketModule (Y (D.componentAt (c, false)))) (p.1 (c, true)) (p.1 (c, false))
          (after (X := fun i => (Y i).ι) p.1 (c, true))
          (after (X := fun i => (Y i).ι) p.1 (c, false)) := fun pos => by
      rw [hin, hin, hout, hout]
      exact entry_eq Y pos rfl rfl _ _ _ _
    rw [← hb]
    by_cases hc : D.isPositive c = true
    · rw [if_pos ((Diagram.PD.sign_ofLinkOrientation_eq_one_iff D h c).2 hc), hc]
      simp only [Canon.LinkDiagram.inSlot, Canon.LinkDiagram.outSlot, hc]
      rfl
    · rw [if_neg fun hh => hc ((Diagram.PD.sign_ofLinkOrientation_eq_one_iff D h c).1 hh),
        Bool.eq_false_iff.2 hc]
      simp only [Canon.LinkDiagram.inSlot, Canon.LinkDiagram.outSlot, hc]
      rfl
  · refine (Fintype.prod_equiv (visitEdgeEquiv D h).symm _
      (fun a => (((-s ^ 2) ^ (-Sum.elim (fun v => -τ v) (fun _ => -1) a *
        (Y (g' a).1).wt (g' a).2) : kˣ) : k)) fun E => ?_).trans
      ((Fintype.prod_sum_type _).trans (congrArg₂ (· * ·) (prod_congr rfl fun v _ => ?_)
        (prod_congr rfl fun j _ => ?_)))
    · rw [← hg' E]
    · simp only [g', Sum.elim_inl, neg_neg]
      rfl
    · simp only [g', Sum.elim_inr, neg_neg, one_mul]

include he he' in
/-- **The state sums agree**: for an oriented planar diagram whose components carry weight modules,
the state sum of the proofs is that of its code, with `u = -s²`, if `s` is not a root of unity. The
exponents of the proofs are the clockwise turns of the edges, and free circles run clockwise. -/
theorem network_eq_stateSum (hs : ∀ n : ℕ, n ≠ 0 → (s : k) ^ n ≠ 1)
    (τ : Fin D.numCrossings × Bool → ℤ) (Y : D.Component → WeightModuleB (s ^ 2)) :
    network D s τ (fun i => bracketModule (Y i)) =
      stateSum (ofLinkOrientation D h)
        (fun E => Sum.elim (fun v => -τ v) (fun _ => -1) ((visitEdgeEquiv D h).symm E)) (-s ^ 2)
        (fun a => Y (e a)) := by
  rw [network, stateSum]
  simp only [WeightModule.circleTrace]
  rw [Fintype.prod_sum, Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (labelEquiv he he' Y) _ _ fun p =>
    (stateWeight_labelEquiv he he' hs τ Y p).symm

end Published3.Links.CodeStateSum
