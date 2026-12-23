/-
Lemmas on virtual tangle diagrams that are wired together, and on their skeletons.
-/
import Canon.Lemmas.BarNatan.ClosedCurveSearch
import Canon.Lemmas.BarNatan.SubstAssoc
import Canon.Lemmas.BarNatan.TangleAct
import Canon.Published3.VirtualTangle.Wire

/-!
# Wiring virtual tangle diagrams together, and their skeletons

## Main results

* `Published3.VirtualTangleDiagram.isIso_of_arcs_eq_reindex`: two records with the same arcs, up to
  the numbering of the crossings, are records of one diagram.
* `Published3.VirtualTangleDiagram.IsIso.wire`: records of the same diagrams, wired together, are
  records of one diagram.
* `Published3.VirtualTangleDiagram.skeleton_wire`: the skeleton of diagrams wired together.
* `Published3.VirtualTangleDiagram.skeleton_loops_eq_zero_iff`: a diagram has no closed component
  exactly when one reaches an end from everywhere by going straight on at the crossings.
-/

namespace Published3

open BarNatan

/-- In a system of curves made of arcs `a` and seam crossings `b` there is no closed curve exactly
when every point walks to a free end. -/
theorem isEmpty_closedCurve_iff {Z : Type*} [Finite Z] {a b : Z → Z} (ha : Function.Involutive a)
    (hb : Function.Involutive b) :
    IsEmpty (ClosedCurve ha hb) ↔
      ∀ z, ∃ n : ℕ, b ((fun y => a (b y))^[n] z) = (fun y => a (b y))^[n] z := by
  constructor
  · intro h z
    by_contra hz
    push Not at hz
    refine h.false ⟨Quotient.mk _ z, fun x hx hbx => ?_⟩
    rcases Quotient.exact hx with h1 | h1
    · obtain ⟨n, hn⟩ := h1.symm.exists_nat_pow_eq
      rw [Equiv.Perm.coe_pow] at hn
      change (fun y => a (b y))^[n] z = x at hn
      exact hz n (by rw [hn, hbx])
    · rw [hbx] at h1
      obtain ⟨n, hn⟩ := h1.symm.exists_nat_pow_eq
      rw [Equiv.Perm.coe_pow] at hn
      change (fun y => a (b y))^[n] z = x at hn
      exact hz n (by rw [hn, hbx])
  · intro h
    refine ⟨fun γ => ?_⟩
    obtain ⟨z, hz⟩ := Quotient.exists_rep γ.1
    obtain ⟨n, hn⟩ := h z
    exact ClosedCurve.mk_ne_of_walk ha hb (N := n + 1) ⟨⟨n, Nat.lt_succ_self n⟩, hn⟩ γ hz

namespace VirtualTangleDiagram

variable {k : ℕ}

/-- The skeleton of virtual tangle diagrams wired together consists of their skeletons wired
together. -/
theorem skeleton_wire {d : ℕ} {ks : Fin d → ℕ} (W : ArcDiagram (Fin d) ks k)
    (T : ∀ i, VirtualTangleDiagram (ks i)) :
    (wire W T).skeleton = (W.subst fun i => (T i).skeleton).reindex (noHoleEquiv _) := by
  have h1 := ArcDiagram.reindex_subst (finSigmaFinEquiv (n := fun i => (T i).numCrossings))
    (W.subst fun i => (T i).arcs) fun _ => crossingSkeleton
  have h2 := ArcDiagram.subst_assoc W (fun i => (T i).arcs) fun _ _ => crossingSkeleton
  have h3 := ArcDiagram.subst_reindex (fun i => noHoleEquiv (Fin (T i).numCrossings)) W
    fun i => (T i).arcs.subst fun _ => crossingSkeleton
  refine (congrArg (ArcDiagram.reindex (noHoleEquiv _)) h1).trans ?_
  refine Eq.trans ?_ (congrArg (ArcDiagram.reindex (noHoleEquiv _)) (h3.trans
    (congrArg (ArcDiagram.reindex _) h2.symm))).symm
  rw [ArcDiagram.reindex_reindex, ArcDiagram.reindex_reindex, ArcDiagram.reindex_reindex]
  congr 1
  exact Equiv.ext fun x => x.2.elim0

/-- Two records whose arcs are the same wiring diagram with its inputs numbered in two ways, and
whose over strands correspond, are records of one diagram. -/
theorem isIso_of_arcs_eq_reindex {ι : Type*} {D D' : VirtualTangleDiagram k}
    (P : ArcDiagram ι (fun _ => 4) k) (α : ι ≃ Fin D.numCrossings) (β : ι ≃ Fin D'.numCrossings)
    (hD : D.arcs = P.reindex α) (hD' : D'.arcs = P.reindex β)
    (ho : ∀ i, D'.oddOver (β i) = D.oddOver (α i)) : D.IsIso D' := by
  have hrel : ∀ x : ArcEnd (Fin D.numCrossings) (fun _ => 4) k,
      TangleDiagram.relabel (α.symm.trans β) (fun _ => 0) x =
        ArcDiagram.reindexEnd (ks := fun _ => 4) β
          (ArcDiagram.reindexEndSymm (ks := fun _ => 4) α x) := by
    rintro (q | ⟨c, p⟩)
    · rfl
    · exact congrArg (fun p' => (Sum.inr ⟨β (α.symm c), p'⟩ :
        ArcEnd (Fin D'.numCrossings) (fun _ => 4) k)) (add_zero p)
  refine ⟨by rw [hD, hD']; rfl, α.symm.trans β, fun _ => 0, fun x => ?_, fun c => ?_⟩
  · rw [hD, hD', hrel, hrel]
    exact (congrArg (fun w => ArcDiagram.reindexEnd (ks := fun _ => 4) β (P.pair w))
        (ArcDiagram.reindexEndSymm_reindexEnd β _)).trans
      (congrArg (ArcDiagram.reindexEnd (ks := fun _ => 4) β)
        (ArcDiagram.reindexEndSymm_reindexEnd α _).symm)
  · rw [Equiv.trans_apply, ho, Equiv.apply_symm_apply]
    simp

/-- Records of the same diagrams, wired together along one wiring diagram, are records of one
diagram. -/
theorem IsIso.wire {d : ℕ} {ks : Fin d → ℕ} (W : ArcDiagram (Fin d) ks k)
    {T T' : ∀ i, VirtualTangleDiagram (ks i)} (h : ∀ i, (T i).IsIso (T' i)) :
    (VirtualTangleDiagram.wire W T).IsIso (VirtualTangleDiagram.wire W T') := by
  choose hl e r hp ho using h
  have h1 (x : ArcEnd (Fin (∑ i, (T i).numCrossings)) (fun _ => 4) k) :
      ArcDiagram.reindexEnd finSigmaFinEquiv ((W.subst fun i => (T' i).arcs).pair
        (ArcDiagram.reindexEndSymm (ks := fun _ => 4) finSigmaFinEquiv
          (TangleDiagram.relabel (ArcDiagram.actEquiv e) (ArcDiagram.actRot r) x))) =
      TangleDiagram.relabel (ArcDiagram.actEquiv e) (ArcDiagram.actRot r)
        (ArcDiagram.reindexEnd finSigmaFinEquiv ((W.subst fun i => (T i).arcs).pair
          (ArcDiagram.reindexEndSymm finSigmaFinEquiv x))) := by
    rw [ArcDiagram.reindexEndSymm_relabel, ArcDiagram.subst_pair_sigmaRelabel e r W hp,
      ArcDiagram.reindexEnd_sigmaRelabel]
  have h2 (c : Fin (∑ i, (T i).numCrossings)) :
      (T' (finSigmaFinEquiv.symm (ArcDiagram.actEquiv e c)).1).oddOver
        (finSigmaFinEquiv.symm (ArcDiagram.actEquiv e c)).2 =
      ((T (finSigmaFinEquiv.symm c).1).oddOver (finSigmaFinEquiv.symm c).2 !=
        decide (ArcDiagram.actRot r c = 1 ∨ ArcDiagram.actRot r c = 3)) := by
    rw [ArcDiagram.symm_actEquiv]
    exact ho _ _
  refine ⟨?_, ArcDiagram.actEquiv e, ArcDiagram.actRot r, h1, h2⟩
  change W.loops + ∑ i, (T i).arcs.loops +
      Fintype.card (ArcDiagram.SubstLoop W fun i => (T i).arcs) =
    W.loops + ∑ i, (T' i).arcs.loops +
      Fintype.card (ArcDiagram.SubstLoop W fun i => (T' i).arcs)
  rw [ArcDiagram.card_substLoop_congr e r W hp, Finset.sum_congr rfl fun i _ => hl i]

variable (D : VirtualTangleDiagram k)

/-- One goes straight on at the crossing that one has reached, and then along the next arc.  From an
end of the diagram one goes back along the arc that ends there. -/
def straightOn (x : ArcEnd (Fin D.numCrossings) (fun _ => 4) k) :
    ArcEnd (Fin D.numCrossings) (fun _ => 4) k :=
  D.arcs.pair (Sum.map id (fun y => ⟨y.1, y.2 + 2⟩) x)

/-- A virtual tangle diagram has no closed component exactly when no closed curve misses the
crossings and one reaches an end from everywhere by going straight on at the crossings. -/
theorem skeleton_loops_eq_zero_iff : D.skeleton.loops = 0 ↔ D.arcs.loops = 0 ∧
    ∀ x, ∃ n q, D.straightOn^[n] x = Sum.inl q := by
  have h0 : D.skeleton.loops = D.arcs.loops + ∑ _ : Fin D.numCrossings, 0 +
      Fintype.card (D.arcs.SubstLoop fun _ => crossingSkeleton) := rfl
  rw [h0, Finset.sum_const_zero, Nat.add_zero, Nat.add_eq_zero_iff, Fintype.card_eq_zero_iff]
  refine and_congr_right fun _ => ?_
  refine (isEmpty_closedCurve_iff _ _).trans ?_
  set a := ArcDiagram.substArc D.arcs fun _ => crossingSkeleton
  set b := ArcDiagram.substSeam (ι := Fin D.numCrossings) (ks := fun _ => 4) (k := k)
    (κ := fun _ => Fin 0) (ls := fun _ _ => 0)
  have hstep : ∀ y, a (b (a (b (Sum.inl (Sum.inr y))))) = Sum.inl (D.straightOn (Sum.inr y)) :=
    fun _ => rfl
  constructor
  · intro h
    have key : ∀ n x, b ((fun y => a (b y))^[n] (Sum.inl x)) = (fun y => a (b y))^[n] (Sum.inl x) →
        ∃ n q, D.straightOn^[n] x = Sum.inl q := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        rintro (q | y) hn
        · exact ⟨0, q, rfl⟩
        rcases n with - | - | n
        · cases hn
        · cases hn
        · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hstep] at hn
          obtain ⟨m, q, hm⟩ := ih n (by omega) _ hn
          exact ⟨m + 1, q, hm⟩
    intro x
    obtain ⟨n, hn⟩ := h (Sum.inl x)
    exact key n x hn
  · intro h
    have key : ∀ n x q, D.straightOn^[n] x = Sum.inl q →
        ∃ n, b ((fun y => a (b y))^[n] (Sum.inl x)) = (fun y => a (b y))^[n] (Sum.inl x) := by
      intro n
      induction n with
      | zero =>
        rintro _ q rfl
        exact ⟨0, rfl⟩
      | succ n ih =>
        rintro (p | y) q hn
        · exact ⟨0, rfl⟩
        · obtain ⟨m, hm⟩ := ih _ q hn
          exact ⟨m + 2, by rwa [Function.iterate_succ_apply, Function.iterate_succ_apply, hstep]⟩
    rintro (x | ⟨c, (p | ⟨i, -⟩)⟩)
    · obtain ⟨n, q, hn⟩ := h x
      exact key n x q hn
    · obtain ⟨n, q, hn⟩ := h (D.arcs.pair (Sum.inr ⟨c, p⟩))
      obtain ⟨m, hm⟩ := key n _ q hn
      exact ⟨m + 1, by rwa [Function.iterate_succ_apply]⟩
    · exact i.elim0

end VirtualTangleDiagram

end Published3
