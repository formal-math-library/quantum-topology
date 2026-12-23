/-
A mutation in a disc cuts a link diagram into two tangle diagrams.
-/
import Canon.Lemmas.Diagram.PieceRel
import Canon.Lemmas.Diagram.UnionIso
import Canon.Lemmas.Graph.TruncationPlanar
import Canon.Lemmas.Khovanov.Mutation.DiscMutation
import Canon.Lemmas.Links5.Proofs.DiagramMutation.CutTangle
import Canon.Published5.DiagramMutation

/-!
# A mutation in a disc cuts a link diagram into two tangle diagrams

Two diagram codes that differ by turning over a disc (`Diagram.PD.DiscMutation`) are the unions of a
tangle diagram `S` with a tangle diagram `T` and with `T` turned about one of the three axes
(`Published5.turnTangle`).  The arcs of `S` and `T` at their ends lead to crossings.

## Main result

* `Links5.DiagramMutation.exists_union`.
-/

namespace Links5.DiagramMutation

open Equiv CombinatorialMapB CircleArcs Diagram Published5
open TangleB.PD (boundaryEquiv)

variable {D D' : PD} (M : D.DiscMutation D')

/-- The circle of a mutation in a disc. -/
def circle : CircleArcs D.rotPerm D.edgePerm 4 where
  inside d := M.inside d.1
  innerEnd := M.innerEnd
  innerEnd_injective := M.innerEnd_injective
  inside_rot _ := rfl
  inside_innerEnd := M.inside_innerEnd
  inside_edge_innerEnd k :=
    (congrArg (fun d : D.Dart => M.inside d.1) (M.edge_innerEnd k)).trans (M.inside_outerEnd k)
  edge_crossing d hd := by
    obtain ⟨k, hk⟩ := M.edge_crossing d hd
    exact ⟨k, hk.imp_right fun h => h.trans (M.edge_innerEnd k).symm⟩

/-- The diagram cut along the circle has genus zero. -/
theorem isGenusZero_cut :
    IsGenusZero (cutRot D.rotPerm 4) ((circle M).cutPerm D.edgePerm_edgePerm) := by
  obtain ⟨χ, h1, h2, h3⟩ := M.exists_colouring
  refine (circle M).isGenusZero_cut D.edgePerm_edgePerm D.edge_ne D.isGenusZero h1 h2
    (fun k => (congrArg χ (M.edge_innerEnd k)).trans (h3 k)) fun k =>
      (M.sameFace k).imp (fun h => ?_) fun h hr => h ((D.rel_sup_iff _ _).1 hr)
  rwa [show D.edgePerm ((circle M).innerEnd k) = M.outerEnd k from M.edge_innerEnd k]

/-- The four ends of a tangle diagram in their order along the circle: SW, SE, NE, NW. -/
def point (p : Fin 2 ⊕ Fin 2) : ZMod 4 := boundaryEquiv 2 2 p

/-- The axis of the turn in the numbering of the ends of a tangle diagram. -/
theorem exists_axis : ∃ a : Fin 3, M.reverses = decide (a ≠ 2) ∧
    ∀ p, M.perm (point (turnEnd a p)) = point p := by
  rcases M.axis with ⟨h, hp⟩ | ⟨h, hp | hp⟩
  · exact ⟨2, h, hp ▸ (by decide : ∀ p, point (turnEnd 2 p) + 2 = point p)⟩
  · exact ⟨1, h, hp ▸ (by decide : ∀ p, 1 - point (turnEnd 1 p) = point p)⟩
  · exact ⟨0, h, hp ▸ (by decide : ∀ p, 3 - point (turnEnd 0 p) = point p)⟩

/-- The darts at the crossings on the two sides of a circle. -/
theorem bijective_sides {A B C : Type*} {inside : C → Bool} (s : A ≃ {c // inside c = false})
    (t : B ≃ {c // inside c = true}) :
    Function.Bijective (Sum.elim (fun x : A × ZMod 4 => ((s x.1 : C), x.2))
      fun y : B × ZMod 4 => ((t y.1 : C), y.2)) := by
  refine ⟨Function.Injective.sumElim (fun x y h => ?_) (fun x y h => ?_) fun x y h => ?_,
    fun d => ?_⟩
  · exact Prod.ext (s.injective (Subtype.ext (Prod.mk.inj h).1)) (Prod.mk.inj h).2
  · exact Prod.ext (t.injective (Subtype.ext (Prod.mk.inj h).1)) (Prod.mk.inj h).2
  · exact Bool.false_ne_true ((s x.1).2.symm.trans
      ((congrArg inside (Prod.mk.inj h).1).trans (t y.1).2))
  · rcases hd : inside d.1 with _ | _
    · exact ⟨.inl (s.symm ⟨d.1, hd⟩, d.2), by simp⟩
    · exact ⟨.inr (t.symm ⟨d.1, hd⟩, d.2), by simp⟩

include M in
/-- **A mutation in a disc** exchanges the union of two tangle diagrams for the union in which the
second one is turned about one of the three axes. -/
theorem exists_union : ∃ (a : Fin 3) (S T : TangleB.PD 2 2),
    (∀ p, ∃ x, S.edge (.inr p) = .inl x) ∧ (∀ p, ∃ y, T.edge (.inr p) = .inl y) ∧
      D.Iso (numerator (tangleSum S T)) ∧
        D'.Iso (numerator (tangleSum S (turnTangle a T))) := by
  obtain ⟨a, ha, hperm⟩ := exists_axis M
  obtain ⟨T, cT, hTl, hTo, hTe, hTend⟩ := exists_tangle (circle M) (inside := M.inside)
    (fun _ => rfl) (isGenusZero_cut M) true (boundaryEquiv 2 2) (by decide) 0
  obtain ⟨S, cS, hSl, hSo, hSe, hSend⟩ := exists_tangle (circle M) (inside := M.inside)
    (fun _ => rfl) (isGenusZero_cut M) false
    ((Equiv.sumCongr Fin.revPerm Fin.revPerm).trans (boundaryEquiv 2 2)) (by decide) D.loops
  have hS : ∀ p, ∃ x, S.edge (.inr p) = .inl x := fun p => (hSend p).imp fun _ h => h.1
  have hT : ∀ p, ∃ y, T.edge (.inr p) = .inl y := fun p => (hTend p).imp fun _ h => h.1
  let f : S.Crossing × ZMod 4 → D.Dart := fun x => ((cS x.1 : D.Crossing), x.2)
  let g : T.Crossing × ZMod 4 → D.Dart := fun y => ((cT y.1 : D.Crossing), y.2)
  have hfg : Function.Bijective (Sum.elim f g) := bijective_sides cS cT
  have hf : ∀ p x, S.edge (.inr (p.map Fin.rev Fin.rev)) = .inl x →
      f x = M.outerEnd (point p) := fun p x hx => by
    obtain ⟨x', hx', h⟩ := hSend (p.map Fin.rev Fin.rev)
    obtain rfl := Sum.inl_injective (hx.symm.trans hx')
    exact h.symm.trans ((M.edge_innerEnd _).trans (congrArg M.outerEnd ((by decide :
      ∀ p, point ((p.map Fin.rev Fin.rev).map Fin.rev Fin.rev) = point p) p)))
  have hg : ∀ p y, T.edge (.inr p) = .inl y → g y = M.innerEnd (point p) :=
    fun p y hy => by
      obtain ⟨y', hy', h⟩ := hTend p
      obtain rfl := Sum.inl_injective (hy.symm.trans hy')
      exact h.symm
  have hfo : ∀ x, D.isOver (f x) = S.isOver x := fun x => by
    rw [TangleB.PD.isOver, hSo]
    exact D.isOver_eq _ _
  refine ⟨a, S, T, hS, hT, ?_, ?_⟩
  · refine iso_union hS hT (by rw [hSl, hTl, add_zero]) f g hfg (fun _ => rfl) (fun _ => rfl) hfo
      (fun y => ?_) hSe hTe fun p x y hx hy => ?_
    · rw [TangleB.PD.isOver, hTo]
      exact D.isOver_eq _ _
    · rw [hf p x hx, hg p y hy, ← M.edge_innerEnd, D.edge_edge]
  · -- the darts of the turned tangle diagram
    let τ : T.Crossing × ZMod 4 → T.Crossing × ZMod 4 :=
      Prod.map id fun i => if a = 2 then i else -i
    have hτ : ∀ y, turnDart a (.inl y) = .inl (τ y) := fun _ => rfl
    have hττ : Function.Involutive τ := fun y =>
      Sum.inl_injective (turnDart_turnDart a (.inl y))
    have hturn : ∀ d y, (turnTangle a T).edge d = .inl y → T.edge (turnDart a d) = .inl (τ y) :=
      fun d y h => (turnDart_turnDart a _).symm.trans (congrArg (turnDart a) h)
    have hT' : ∀ p, ∃ y, (turnTangle a T).edge (.inr p) = .inl y := fun p =>
      (hT (turnEnd a p)).elim fun y hy => ⟨τ y, congrArg (turnDart a) hy⟩
    have hfg' : Function.Bijective (Sum.elim (M.dart ∘ f) (M.dart ∘ g ∘ τ)) := by
      rw [show Sum.elim (M.dart ∘ f) (M.dart ∘ g ∘ τ) = M.dart ∘ Sum.elim f g ∘ Sum.map id τ from
        funext fun d => by rcases d with d | d <;> rfl]
      exact M.dart.bijective.comp (hfg.comp (Function.bijective_id.sumMap hττ.bijective))
    have hgo : ∀ y : T.Crossing × ZMod 4, D'.isOver (M.dart (g (τ y))) =
        (decide (y.2 = 1 ∨ y.2 = 3) == if a = 2 then T.oddOver y.1 else !T.oddOver y.1) := by
      intro y
      have key : ∀ (i : ZMod 4) (o : Bool), ((decide (-i = 1 ∨ -i = 3) == o) != true) =
          (decide (i = 1 ∨ i = 3) == !o) := by decide
      rw [M.isOver_dart, (cT (τ y).1).2, Bool.true_and, ha, D.isOver_eq, hTo]
      show ((decide ((if a = 2 then y.2 else -y.2) = 1 ∨ (if a = 2 then y.2 else -y.2) = 3) ==
        D.oddOver (cT y.1)) != _) = _
      by_cases h2 : a = 2
      · simp [h2]
      · rw [decide_eq_true h2, if_neg h2, if_neg h2]
        exact key _ _
    refine iso_union hS hT' ?_ (M.dart ∘ f) (M.dart ∘ g ∘ τ) hfg' (fun x => ?_) (fun y => ?_)
      (fun x => ?_) (fun y => ?_) (fun x x' hx => ?_) (fun y y' hy => ?_) fun p x y hx hy => ?_
    · rw [M.loops_eq, ← hSl]
      exact (congrArg (S.loops + ·) hTl).symm
    · have h := M.dart_rot (f x)
      rwa [(cS x.1).2, Bool.false_and, if_neg Bool.false_ne_true] at h
    · show M.dart ((cT y.1 : D.Crossing), if a = 2 then y.2 + 1 else -(y.2 + 1)) =
        D'.rot (M.dart ((cT y.1 : D.Crossing), if a = 2 then y.2 else -y.2))
      have h := M.dart_rot ((cT y.1 : D.Crossing), if a = 2 then y.2 else -(y.2 + 1))
      rw [(cT y.1).2, Bool.true_and, ha] at h
      by_cases h2 : a = 2
      · rw [if_pos h2, if_neg (by simp [h2])] at h
        rw [if_pos h2, if_pos h2]
        exact h
      · rw [if_neg h2, if_pos (by simpa using h2)] at h
        rw [if_neg h2, if_neg h2, show D.rot ((cT y.1 : D.Crossing), -(y.2 + 1)) =
          ((cT y.1 : D.Crossing), -y.2) from Prod.ext rfl (by show _ + 1 = _; ring)] at *
        rw [h]
        exact Prod.ext rfl (sub_add_cancel _ _).symm
    · refine (M.isOver_dart (f x)).trans ?_
      rw [(cS x.1).2, hfo, Bool.false_and, Bool.bne_false]
    · exact hgo y
    · have h := M.edge_dart (f x)
      rw [hSe x x' hx] at h
      exact h ((cS x'.1).2.trans (cS x.1).2.symm)
    · have h := M.edge_dart (g (τ y))
      rw [hTe _ _ (hturn (.inl y) y' hy)] at h
      exact h ((cT (τ y').1).2.trans (cT (τ y).1).2.symm)
    · have h := M.edge_dart_innerEnd (point (turnEnd a p))
      rw [hperm, ← hf p x hx, ← hg _ _ (hturn (.inr p) y hy)] at h
      show D'.edge (M.dart (f x)) = M.dart (g (τ y))
      rw [← h, D'.edge_edge]

end Links5.DiagramMutation
