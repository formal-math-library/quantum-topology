/-
Stacking virtual tangle diagrams is associative, and vertical strands are its units.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.StackAssoc
import Canon.Lemmas.BarNatan.JonesWenzl.StackUnits
import Canon.Lemmas.BarNatan.RegionSubstUnit
import Canon.Lemmas.Links3.VirtualTangle.Wire
import Canon.Published3.VirtualTangle.Stack

/-!
# The laws of stacking for virtual tangle diagrams

Three diagrams that are stacked in either order are wired together along one wiring diagram with
three inputs, so the two results are records of one diagram.  A diagram with vertical strands above
or below it is wired along the radial diagram, which leaves it as it is.

## Main results

* `Published3.VirtualTangleDiagram.isIso_stack_stack`: stacking is associative.
* `Published3.VirtualTangleDiagram.isIso_stack_vertical_top`,
  `Published3.VirtualTangleDiagram.isIso_stack_vertical_bottom`: vertical strands are units.
-/

namespace Published3.VirtualTangleDiagram

open BarNatan

variable {k : ℕ}

/-- The diagram `D` is a record of the diagrams `T i` wired together along `W`: its arcs are those
of the composed wiring diagram, and its crossings are those of the `T i` in some numbering. -/
def IsWiring {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} (W : ArcDiagram ι ks k)
    (T : ∀ i, VirtualTangleDiagram (ks i)) (D : VirtualTangleDiagram k) : Prop :=
  ∃ α : (Σ i, Fin (T i).numCrossings) ≃ Fin D.numCrossings,
    D.arcs = (W.subst fun i => (T i).arcs).reindex α ∧
      ∀ x, D.oddOver (α x) = (T x.1).oddOver x.2

/-- Two records of the same diagrams wired together are records of one diagram. -/
theorem IsWiring.isIso {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {W : ArcDiagram ι ks k}
    {T : ∀ i, VirtualTangleDiagram (ks i)} {D D' : VirtualTangleDiagram k} (h : IsWiring W T D)
    (h' : IsWiring W T D') : IsIso D D' := by
  obtain ⟨α, hα, ho⟩ := h
  obtain ⟨β, hβ, ho'⟩ := h'
  exact isIso_of_arcs_eq_reindex _ α β hα hβ fun x => (ho' x).trans (ho x).symm

/-- The crossings of diagrams wired together. -/
theorem wire_oddOver {d : ℕ} {ks : Fin d → ℕ} (W : ArcDiagram (Fin d) ks k)
    (T : ∀ i, VirtualTangleDiagram (ks i)) (x : Σ i, Fin (T i).numCrossings) :
    (wire W T).oddOver (finSigmaFinEquiv x) = (T x.1).oddOver x.2 :=
  congrArg (fun y : Σ i, Fin (T i).numCrossings => (T y.1).oddOver y.2)
    (finSigmaFinEquiv.symm_apply_apply x)

/-- Diagrams wired together. -/
theorem isWiring_wire {d : ℕ} {ks : Fin d → ℕ} (W : ArcDiagram (Fin d) ks k)
    (T : ∀ i, VirtualTangleDiagram (ks i)) : IsWiring W T (wire W T) :=
  ⟨finSigmaFinEquiv, rfl, wire_oddOver W T⟩

/-- A diagram is the one input of a radial wiring diagram. -/
theorem isWiring_radial (D : VirtualTangleDiagram k) :
    IsWiring (ArcDiagram.radial k) (fun _ => D) D :=
  ⟨Equiv.uniqueSigma _, (ArcDiagram.reindex_radial_subst D.arcs).symm, fun ⟨i, y⟩ => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl⟩

/-- Records of diagrams that are wired together along the `V i`, wired together along `W`, are the
diagrams `T i j` wired together along `W` with the `V i` in its inputs.  This diagram `S` is given
by its arcs and closed curves, with its inputs numbered by `σ`. -/
theorem isWiring_subst {d m : ℕ} {e ks : Fin d → ℕ} {ls : ∀ i, Fin (e i) → ℕ} {ks' : Fin m → ℕ}
    {W : ArcDiagram (Fin d) ks k} {V : ∀ i, ArcDiagram (Fin (e i)) (ls i) (ks i)}
    {T : ∀ i j, VirtualTangleDiagram (ls i j)} {U : ∀ i, VirtualTangleDiagram (ks i)}
    (hU : ∀ i, IsWiring (V i) (T i) (U i)) (σ : (Σ i, Fin (e i)) ≃ Fin m)
    (h : ∀ c, ls (σ.symm c).1 (σ.symm c).2 = ks' c) {S : ArcDiagram (Fin m) ks' k}
    {T' : ∀ c, VirtualTangleDiagram (ks' c)}
    (hp : ∀ x, S.pair (ArcDiagram.joinEnd σ h x) = ArcDiagram.joinEnd σ h ((W.subst V).pair x))
    (hl : S.loops = (W.subst V).loops) (hT : ∀ c, HEq (T' c) (T (σ.symm c).1 (σ.symm c).2)) :
    IsWiring S T' (wire W U) := by
  obtain rfl : (fun c => ls (σ.symm c).1 (σ.symm c).2) = ks' := funext h
  obtain rfl := ArcDiagram.eq_reindex_subst_of_joinEnd W V σ S hp hl
  obtain rfl : T' = fun c => T (σ.symm c).1 (σ.symm c).2 := funext fun c => eq_of_heq (hT c)
  choose f hf ho using hU
  let P := (W.subst V).subst fun p => (T p.1 p.2).arcs
  have hW : (wire W U).arcs = P.reindex
      ((Equiv.sigmaAssoc _).trans ((Equiv.sigmaCongrRight f).trans finSigmaFinEquiv)) :=
    (congrArg (fun A => (W.subst A).reindex finSigmaFinEquiv) (funext hf)).trans <|
    (congrArg (fun X => X.reindex finSigmaFinEquiv)
      ((ArcDiagram.subst_reindex f W fun i => (V i).subst fun j => (T i j).arcs).trans
        (congrArg (fun X => X.reindex (Equiv.sigmaCongrRight f))
          (ArcDiagram.subst_assoc W V fun i j => (T i j).arcs).symm))).trans <|
    (ArcDiagram.reindex_reindex _ _ _).trans (ArcDiagram.reindex_reindex _ _ _)
  refine ⟨(Equiv.sigmaCongrLeft' σ).symm.trans
    ((Equiv.sigmaAssoc _).trans ((Equiv.sigmaCongrRight f).trans finSigmaFinEquiv)), ?_, ?_⟩
  · refine hW.trans (Eq.trans ?_ (congrArg (ArcDiagram.reindex _)
      (ArcDiagram.reindex_subst σ (W.subst V) fun p => (T p.1 p.2).arcs)).symm)
    refine Eq.trans (congrArg P.reindex (Equiv.ext fun x => ?_))
      (ArcDiagram.reindex_reindex _ _ _).symm
    exact congrArg _ ((Equiv.sigmaCongrLeft' σ).symm_apply_apply x).symm
  · rintro ⟨c, p⟩
    exact (wire_oddOver W U ⟨_, f _ ⟨_, p⟩⟩).trans (ho _ ⟨_, p⟩)

section Assoc

variable {a b c d : ℕ} (F : VirtualTangleDiagram (c + d)) (E : VirtualTangleDiagram (b + c))
  (D : VirtualTangleDiagram (a + b))

/-- Three diagrams as the inputs of a triple stack, from the top. -/
def tripleInputs : ∀ i, VirtualTangleDiagram (tripleSizes a b c d i)
  | ⟨0, _⟩ => F
  | ⟨1, _⟩ => E
  | ⟨2, _⟩ => D

/-- **Stacking is associative.** -/
theorem isIso_stack_stack : IsIso (stack F (stack E D)) (stack (stack F E) D) := by
  have h1 : IsWiring (tripleArcs a b c d) (tripleInputs F E D) (stack F (stack E D)) :=
    isWiring_subst (V := lowerNest a b c d) (T := fun i => match i with
        | ⟨0, _⟩ => fun _ => F
        | ⟨1, _⟩ => Fin.cons E (Fin.cons D finZeroElim))
      (U := Fin.cons F (Fin.cons (stack E D) finZeroElim)) (fun i => match i with
        | ⟨0, _⟩ => isWiring_radial F
        | ⟨1, _⟩ => isWiring_wire _ _) lowerNestSlots (lowerNestSizes_eq a b c d)
      (tripleArcs_pair_lower a b c d) (tripleArcs_loops_lower a b c d) fun i => match i with
        | ⟨0, _⟩ => HEq.rfl
        | ⟨1, _⟩ => HEq.rfl
        | ⟨2, _⟩ => HEq.rfl
  have h2 : IsWiring (tripleArcs a b c d) (tripleInputs F E D) (stack (stack F E) D) :=
    isWiring_subst (V := upperNest a b c d) (T := fun i => match i with
        | ⟨0, _⟩ => Fin.cons F (Fin.cons E finZeroElim)
        | ⟨1, _⟩ => fun _ => D)
      (U := Fin.cons (stack F E) (Fin.cons D finZeroElim)) (fun i => match i with
        | ⟨0, _⟩ => isWiring_wire _ _
        | ⟨1, _⟩ => isWiring_radial D) upperNestSlots (upperNestSizes_eq a b c d)
      (tripleArcs_pair_upper a b c d) (tripleArcs_loops_upper a b c d) fun i => match i with
        | ⟨0, _⟩ => HEq.rfl
        | ⟨1, _⟩ => HEq.rfl
        | ⟨2, _⟩ => HEq.rfl
  exact h1.isIso h2

end Assoc

section Unit

open TemperleyLiebB (Diagram)

/-- Vertical strands, given by their arcs, are the identity tangle. -/
theorem isWiring_vertical {n : ℕ} {I : VirtualTangleDiagram (n + n)} (h0 : I.numCrossings = 0)
    (hl : I.arcs.loops = 0) (hp : ∀ q, I.arcs.pair (Sum.inl q) = Sum.inl q.rev)
    (T : ∀ i : Fin 0, VirtualTangleDiagram (i.elim0 : ℕ)) :
    IsWiring (Smoothing.ofDiagram (Diagram.id n)).toArcDiagram T I := by
  have : IsEmpty (Fin I.numCrossings) := by rw [h0]; infer_instance
  have : IsEmpty (Σ i, Fin (T i).numCrossings) := ⟨fun x => x.1.elim0⟩
  let O := (Smoothing.ofDiagram (Diagram.id n)).toArcDiagram
  refine ⟨Equiv.equivOfIsEmpty _ _, ArcDiagram.eq_of_pair_eq ?_ ?_, fun x => x.1.elim0⟩
  · rintro (q | ⟨i, -⟩)
    · have h1 : (Smoothing.ofDiagram (Diagram.id n)).pair q = q.rev := by
        obtain ⟨s, rfl⟩ := (boundaryEquiv n n).surjective q
        rw [ofDiagram_id_pair]
        refine Fin.ext ?_
        rw [Fin.val_rev, val_boundaryEquiv, val_boundaryEquiv]
        rcases s with i | i <;> simp [TemperleyLiebB.boundaryPos] <;> omega
      have h2 : (O.subst fun i => (T i).arcs).pair (Sum.inl q) = Sum.inl q.rev :=
        ArcDiagram.subst_pair_eq_of_iterate _ _ _ _ 0
          (congrArg (fun p => Sum.inl (Sum.inl p)) h1)
      exact (hp q).trans (congrArg (ArcDiagram.reindexEnd _) h2).symm
    · exact isEmptyElim i
  · have h2 : (O.subst fun i => (T i).arcs).loops = 0 :=
      ArcDiagram.subst_loops_of_iterate _ _ (by
        rintro ((q | ⟨i, -⟩) | ⟨i, -⟩)
        · exact ⟨0, rfl⟩
        · exact i.elim0
        · exact i.elim0)
    exact hl.trans h2.symm

variable {a b : ℕ} (D : VirtualTangleDiagram (a + b))

/-- **Vertical strands on top of a diagram change nothing.** -/
theorem isIso_stack_vertical_top {I : VirtualTangleDiagram (b + b)} (h0 : I.numCrossings = 0)
    (hl : I.arcs.loops = 0) (hp : ∀ q, I.arcs.pair (Sum.inl q) = Sum.inl q.rev) :
    IsIso (stack I D) D :=
  (isWiring_subst (W := stackArcs a b b) (V := topUnitParts a b) (T := fun i => match i with
      | ⟨0, _⟩ => fun j => j.elim0
      | ⟨1, _⟩ => fun _ => D)
    (U := Fin.cons I (Fin.cons D finZeroElim)) (fun i => match i with
      | ⟨0, _⟩ => isWiring_vertical h0 hl hp _
      | ⟨1, _⟩ => isWiring_radial D) topUnitSlot (topUnitSizes_eq a b)
    (radial_pair_topUnit a b) (radial_loops_topUnit a b) (T' := fun _ => D)
    fun _ => HEq.rfl).isIso (isWiring_radial D)

/-- **Vertical strands below a diagram change nothing.** -/
theorem isIso_stack_vertical_bottom {I : VirtualTangleDiagram (a + a)} (h0 : I.numCrossings = 0)
    (hl : I.arcs.loops = 0) (hp : ∀ q, I.arcs.pair (Sum.inl q) = Sum.inl q.rev) :
    IsIso (stack D I) D :=
  (isWiring_subst (W := stackArcs a a b) (V := botUnitParts a b) (T := fun i => match i with
      | ⟨0, _⟩ => fun _ => D
      | ⟨1, _⟩ => fun j => j.elim0)
    (U := Fin.cons D (Fin.cons I finZeroElim)) (fun i => match i with
      | ⟨0, _⟩ => isWiring_radial D
      | ⟨1, _⟩ => isWiring_vertical h0 hl hp _) botUnitSlot (botUnitSizes_eq a b)
    (radial_pair_botUnit a b) (radial_loops_botUnit a b) (T' := fun _ => D)
    fun _ => HEq.rfl).isIso (isWiring_radial D)

end Unit

end Published3.VirtualTangleDiagram
