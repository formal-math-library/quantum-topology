import Canon.Lemmas.WFoam.Wenjugation

/-!
# Wenjugation is natural, and this determines it

On the classes of orientable w-tangled foams wenjugation commutes with disjoint union, with the
action of every wiring diagram and with the orientation switches, unzips and deletions
(`WFoamB.FoamClass.aux_wenjugate_juxt`, `WFoamB.FoamClass.aux_wenjugate_rewire`,
`WFoamB.FoamClass.aux_wenjugate_aux`). These laws and the values on the generators determine it:
any map of classes that commutes with the same operations and has the same values on the
generators is wenjugation on every class of a foam
(`WFoamB.IsGenerated.map_eq_aux_wenjugate`). In particular its value on a foam with a closed
component, where no wen at a tangle end arrives, is forced by its value on the open foam of
which the closed component is a closure.
-/

namespace WFoamB

open Diagram

/-- Wenjugation, as an operation on valid diagrams, is the wenjugate of the proper diagram. -/
theorem properOp_ofoamAux_wenjugate (d : Diagram Bool) :
    properOp (ofoamAux (Sum.inr ())) d = wenjugate d.proper :=
  if_pos ((valid_wenjugate _).2 (valid_proper d))

/-- An operation on valid diagrams does not see whether its argument was already proper. -/
theorem properOp_proper (f : Diagram Bool → Diagram Bool) (d : Diagram Bool) :
    properOp f d.proper = properOp f d := by
  unfold properOp
  rw [proper_of_valid (valid_proper d)]

/-- The disjoint union on valid diagrams does not see whether its arguments were already
proper. -/
theorem properJuxt_proper (a b : Diagram Bool) :
    properJuxt a.proper b.proper = properJuxt a b := by
  unfold properJuxt
  rw [proper_of_valid (valid_proper a), proper_of_valid (valid_proper b)]

/-- Wenjugation commutes with the disjoint union of classes. -/
theorem FoamClass.aux_wenjugate_juxt (x y : FoamClass ORel ofoamAux) :
    (x.juxt y).aux (Sum.inr ()) = (x.aux (Sum.inr ())).juxt (y.aux (Sum.inr ())) := by
  induction x using Quot.ind with | _ a => ?_
  induction y using Quot.ind with | _ b => ?_
  refine congrArg (Quot.mk _) ?_
  rw [properOp_ofoamAux_wenjugate, properOp_ofoamAux_wenjugate, properOp_ofoamAux_wenjugate,
    proper_of_valid (valid_properJuxt a b), wenjugate_properJuxt, wenjugate_proper,
    wenjugate_proper, properJuxt_proper]

/-- Wenjugation commutes with the action of every wiring diagram. -/
theorem FoamClass.aux_wenjugate_rewire {ins : List (List Bool)} {out : List Bool}
    (D : WiringDiagram ins out) (x : FoamClass ORel ofoamAux) :
    (x.rewire D).aux (Sum.inr ()) = (x.aux (Sum.inr ())).rewire D := by
  induction x using Quot.ind with | _ a => ?_
  refine congrArg (Quot.mk _) ?_
  rw [properOp_ofoamAux_wenjugate, properOp_ofoamAux_wenjugate,
    proper_of_valid (valid_properOp _ a), wenjugate_properOp (fun d _ => wenjugate_rewire D d),
    wenjugate_proper, properOp_proper]

/-- Wenjugation commutes with the orientation switches, unzips and deletions. -/
theorem FoamClass.aux_wenjugate_aux (i : End ⊕ End ⊕ End) (x : FoamClass ORel ofoamAux) :
    (x.aux (Sum.inl i)).aux (Sum.inr ()) = (x.aux (Sum.inr ())).aux (Sum.inl i) := by
  induction x using Quot.ind with | _ a => ?_
  refine congrArg (Quot.mk _) ?_
  rw [properOp_ofoamAux_wenjugate, properOp_ofoamAux_wenjugate,
    proper_of_valid (valid_properOp _ a)]
  change WFoamB.wenjugate (properOp (foamAux i) a) =
    properOp (foamAux i) (WFoamB.wenjugate a.proper)
  rw [wenjugate_properOp (fun d hd => wenjugate_foamAux hd i), wenjugate_proper, properOp_proper]

/-- The wenjugate of a generating vertex is the generating vertex of the other type with the
order of its three ends reversed, already as an orientable foam. -/
theorem oRel_wenjugate_vertexOf (t a b c : Bool) :
    ∃ (x y z : Bool), ORel (properOp (Diagram.rewire (reverseEnds x y z)) (vertexOf (!t) a b c))
      (wenjugate (vertexOf t a b c)) := by
  cases t
  · exact ⟨c, b, a, by cases a <;> cases b <;> cases c <;> decide⟩
  · exact ⟨a, b, c, by cases a <;> cases b <;> cases c <;> decide⟩

/-- **Wenjugation is the only natural extension of its values on the generators**: a map `Φ` of
classes of orientable foams that commutes with disjoint union, wiring diagrams, orientation
switches, unzips and deletions, and that sends the empty foam and each generator to its
wenjugate, is wenjugation on the class of every orientable w-tangled foam. -/
theorem IsGenerated.map_eq_aux_wenjugate (Φ : FoamClass ORel ofoamAux → FoamClass ORel ofoamAux)
    (hj : ∀ x y, Φ (x.juxt y) = (Φ x).juxt (Φ y))
    (hw : ∀ (ins : List (List Bool)) (out : List Bool) (D : WiringDiagram ins out) x,
      Φ (x.rewire D) = (Φ x).rewire D)
    (hu : ∀ i x, Φ (x.aux (Sum.inl i)) = (Φ x).aux (Sum.inl i))
    (he : Φ (Quot.mk _ Diagram.empty) = Quot.mk _ Diagram.empty)
    (hg : ∀ g, Φ (Quot.mk _ (foamGen (Sum.inl g))) = Quot.mk _ (wenjugate (foamGen (Sum.inl g))))
    {x : FoamClass ORel ofoamAux}
    (hx : IsGenerated ORel ofoamAux (fun g => foamGen (Sum.inl g)) x) :
    Φ x = x.aux (Sum.inr ()) := by
  obtain ⟨d, hd, rfl⟩ := hx
  refine (hd (fun d => d.Valid ∧ Φ (Quot.mk _ d) = FoamClass.aux (Sum.inr ()) (Quot.mk _ d) ∧
    Φ (FoamClass.aux (Sum.inr ()) (Quot.mk _ d)) =
      FoamClass.aux (Sum.inr ()) (FoamClass.aux (Sum.inr ()) (Quot.mk _ d)))
    ?_ ?_ ?_ ?_ ?_).2.1
  · intro g
    have hv : ∀ g, (foamGen (Sum.inl g)).Valid := by decide
    have hwj : ∀ g, FoamClass.aux (Sum.inr ()) (Quot.mk _ (foamGen (Sum.inl g))) =
        (Quot.mk _ (wenjugate (foamGen (Sum.inl g))) : FoamClass ORel ofoamAux) := fun g =>
      congrArg (Quot.mk _) (by rw [properOp_ofoamAux_wenjugate, proper_of_valid (hv g)])
    refine ⟨hv g, (hg g).trans (hwj g).symm, ?_⟩
    rw [hwj g]
    rcases g with s | ⟨t, a, b, c⟩ | u
    · exact (hg (Sum.inl (!s))).trans (hwj (Sum.inl (!s))).symm
    · obtain ⟨p, q, r, hr⟩ := oRel_wenjugate_vertexOf t a b c
      have e : (Quot.mk _ (wenjugate (foamGen (Sum.inl (Sum.inr (Sum.inl (t, a, b, c)))))) :
          FoamClass ORel ofoamAux) =
          FoamClass.rewire (reverseEnds p q r)
            (Quot.mk _ (foamGen (Sum.inl (Sum.inr (Sum.inl (!t, a, b, c)))))) :=
        (Quot.sound (Cong.of _ _ hr)).symm
      rw [e]
      refine (hw _ _ _ _).trans ?_
      rw [hg, ← hwj]
      exact (FoamClass.aux_wenjugate_rewire _ _).symm
    · exact (hg (Sum.inr (Sum.inr u))).trans (hwj (Sum.inr (Sum.inr u))).symm
  · have e : FoamClass.aux (Sum.inr ()) (Quot.mk _ Diagram.empty) =
        (Quot.mk _ Diagram.empty : FoamClass ORel ofoamAux) :=
      congrArg (Quot.mk _) (by decide)
    rw [e, e]
    exact ⟨by decide, he, he⟩
  · rintro a b ⟨-, h₁, h₁'⟩ ⟨-, h₂, h₂'⟩
    have e : (Quot.mk _ (properJuxt a b) : FoamClass ORel ofoamAux) =
        FoamClass.juxt (Quot.mk _ a) (Quot.mk _ b) := rfl
    rw [e]
    refine ⟨valid_properJuxt a b, ?_⟩
    have key : ∀ A B : FoamClass ORel ofoamAux, Φ A = A.aux (Sum.inr ()) →
        Φ (A.aux (Sum.inr ())) = (A.aux (Sum.inr ())).aux (Sum.inr ()) →
        Φ B = B.aux (Sum.inr ()) →
        Φ (B.aux (Sum.inr ())) = (B.aux (Sum.inr ())).aux (Sum.inr ()) →
        Φ (A.juxt B) = (A.juxt B).aux (Sum.inr ()) ∧
          Φ ((A.juxt B).aux (Sum.inr ())) = ((A.juxt B).aux (Sum.inr ())).aux (Sum.inr ()) :=
      fun A B h₁ h₁' h₂ h₂' => by
        rw [FoamClass.aux_wenjugate_juxt, hj, hj, h₁, h₂, h₁', h₂', FoamClass.aux_wenjugate_juxt]
        exact ⟨rfl, rfl⟩
    exact key _ _ h₁ h₁' h₂ h₂'
  · rintro ins out D a ⟨-, h, h'⟩
    have e : (Quot.mk _ (properOp (Diagram.rewire D) a) : FoamClass ORel ofoamAux) =
        FoamClass.rewire D (Quot.mk _ a) := rfl
    rw [e]
    refine ⟨valid_properOp _ a, ?_⟩
    have key : ∀ A : FoamClass ORel ofoamAux, Φ A = A.aux (Sum.inr ()) →
        Φ (A.aux (Sum.inr ())) = (A.aux (Sum.inr ())).aux (Sum.inr ()) →
        Φ (A.rewire D) = (A.rewire D).aux (Sum.inr ()) ∧
          Φ ((A.rewire D).aux (Sum.inr ())) =
            ((A.rewire D).aux (Sum.inr ())).aux (Sum.inr ()) := fun A h h' => by
      rw [FoamClass.aux_wenjugate_rewire, hw _ _ D, hw _ _ D, h, h', FoamClass.aux_wenjugate_rewire]
      exact ⟨rfl, rfl⟩
    exact key _ h h'
  · rintro (i | ⟨⟩) a ⟨ha, h, h'⟩
    · have e : (Quot.mk _ (properOp (ofoamAux (Sum.inl i)) a) : FoamClass ORel ofoamAux) =
          FoamClass.aux (Sum.inl i) (Quot.mk _ a) := rfl
      rw [e]
      refine ⟨valid_properOp _ a, ?_⟩
      have key : ∀ A : FoamClass ORel ofoamAux, Φ A = A.aux (Sum.inr ()) →
          Φ (A.aux (Sum.inr ())) = (A.aux (Sum.inr ())).aux (Sum.inr ()) →
          Φ (A.aux (Sum.inl i)) = (A.aux (Sum.inl i)).aux (Sum.inr ()) ∧
            Φ ((A.aux (Sum.inl i)).aux (Sum.inr ())) =
              ((A.aux (Sum.inl i)).aux (Sum.inr ())).aux (Sum.inr ()) := fun A h h' => by
        rw [FoamClass.aux_wenjugate_aux, hu, hu, h, h', FoamClass.aux_wenjugate_aux]
        exact ⟨rfl, rfl⟩
      exact key _ h h'
    · have e : (Quot.mk _ (properOp (ofoamAux (Sum.inr ())) a) : FoamClass ORel ofoamAux) =
          FoamClass.aux (Sum.inr ()) (Quot.mk _ a) := rfl
      have inv : FoamClass.aux (Sum.inr ()) (FoamClass.aux (Sum.inr ()) (Quot.mk _ a)) =
          (Quot.mk _ a : FoamClass ORel ofoamAux) := by
        refine congrArg (Quot.mk _) ?_
        simp only [properOp_ofoamAux_wenjugate]
        rw [proper_of_valid ((valid_wenjugate _).2 (valid_proper a)), wenjugate_wenjugate,
          proper_of_valid ha]
      rw [e, inv]
      refine ⟨valid_properOp (ofoamAux (Sum.inr ())) a, h'.trans inv, ?_⟩
      exact h

end WFoamB
