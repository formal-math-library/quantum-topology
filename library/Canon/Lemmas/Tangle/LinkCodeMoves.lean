import Canon.Lemmas.Tangle.CodeMoves
import Canon.Lemmas.Tangle.LinkCode
import Canon.Lemmas.Diagram.PlanarChain

/-!
# The moves of link codes as moves of tangle codes

A link code is a tangle code without end points.  This file shows that a chain of oriented
Reidemeister moves of planar link codes is a chain of moves of the tangle codes
(`Diagram.PD.PlanarChain.eqvGen_isCodeMove`).
-/

namespace Diagram

/-- Cutting a pair out of a pairing extended by points outside. -/
theorem detach_map_inl {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α → α) (a b : α) :
    detach (Sum.map e (id : β → β)) (Sum.inl a) (Sum.inl b) = Sum.map (detach e a b) id := by
  funext d
  rcases d with x | p
  · simp [detach, Sum.inl_injective.swap_apply]
  · simp [detach, Equiv.swap_apply_of_ne_of_ne]

namespace PD

/-- The tangle code of an oriented link code, with its directions. -/
private def rawPair (X : Σ D : PD, D.Orientation) :
    Σ R : TangleB.RawPD 0 0, R.Orientation :=
  ⟨(TangleB.PD.ofLinkCode X.1).toRaw,
    { out := Sum.elim X.2.out fun _ => false
      out_edge := by
        rintro (d | p)
        · exact X.2.out_edge d
        · exact isEmptyElim p
      out_opp := fun x => X.2.out_opp x
      loopDir := X.2.loopDir }⟩

variable {D D' : PD}

private theorem straightened_raw : ∀ cs : List D.Crossing,
    (TangleB.PD.ofLinkCode D).toRaw.straightened cs = Sum.map (D.straightened cs) id
  | [] => rfl
  | c :: cs => by
    show detach (detach ((TangleB.PD.ofLinkCode D).toRaw.straightened cs) _ _) _ _ = _
    rw [straightened_raw cs]
    exact (congrArg (detach · _ _) (detach_map_inl (D.straightened cs) (c, 0) (c, 2))).trans
      (detach_map_inl _ (c, 1) (c, 3))

private theorem closedStrands_raw : ∀ cs : List D.Crossing,
    (TangleB.PD.ofLinkCode D).toRaw.closedStrands cs = D.closedStrands cs
  | [] => rfl
  | c :: cs => by
    show (TangleB.PD.ofLinkCode D).toRaw.closedStrands cs + _ + _ = _
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (closedStrands_raw cs) (if_congr ?_ rfl rfl))
      (if_congr ?_ rfl rfl)
    · exact (Iff.of_eq (congrArg (· = Sum.inl (c, 2))
        (congrFun (straightened_raw cs) (Sum.inl (c, 0))))).trans Sum.inl_injective.eq_iff
    · exact (Iff.of_eq (congrArg (· = Sum.inl (c, 3)) (congrFun
        ((congrArg (detach · _ _) (straightened_raw cs)).trans
          (detach_map_inl (D.straightened cs) (c, 0) (c, 2))) (Sum.inl (c, 1))))).trans
        Sum.inl_injective.eq_iff

private theorem trianglePerm_inl {a b : ℕ} (R : TangleB.RawPD a b)
    (p q s x : R.Crossing × ZMod 4) :
    R.trianglePerm p q s (Sum.inl x) = Sum.inl (Equiv.swap (R.rot p) (R.opp q)
      (Equiv.swap (R.opp (R.rot p)) q (Equiv.swap (R.rot q) (R.opp s)
        (Equiv.swap (R.opp (R.rot q)) s (Equiv.swap (R.rot s) (R.opp p)
          (Equiv.swap (R.opp (R.rot s)) p x)))))) := by
  simp [TangleB.RawPD.trianglePerm, Sum.inl_injective.swap_apply]

private theorem trianglePerm_raw (p q s x : D.Dart) :
    (TangleB.PD.ofLinkCode D).toRaw.trianglePerm p q s (Sum.inl x) =
      Sum.inl (D.trianglePerm p q s x) := by
  refine (trianglePerm_inl (TangleB.PD.ofLinkCode D).toRaw p q s x).trans (congrArg Sum.inl ?_)
  simp only [TangleB.RawPD.rot, TangleB.RawPD.opp, trianglePerm, rot, opp, Equiv.Perm.mul_apply]
  rfl

private theorem isOver_raw (x : D.Crossing × ZMod 4) :
    (TangleB.PD.ofLinkCode D).toRaw.isOver x = D.isOver x :=
  (D.isOver_eq x.1 x.2).symm

private theorem erasesCarrying_raw {cs : List D'.Crossing} (dir' : D'.Dart → Bool)
    (dir : D.Dart → Bool) (h : D'.ErasesCarrying cs D dir' dir) :
    (TangleB.PD.ofLinkCode D').toRaw.ErasesCarrying cs (TangleB.PD.ofLinkCode D).toRaw
      (Sum.elim dir' fun _ => false) (Sum.elim dir fun _ => false) := by
  obtain ⟨f, r, ⟨hl, hf, hcs, he, ho⟩, hdir⟩ := h
  refine ⟨f, r, ⟨hl.trans (congrArg (D'.loops + ·) (closedStrands_raw cs).symm), hf, hcs, ?_,
    fun x => ?_⟩, ?_⟩
  · rintro (⟨c, i⟩ | p)
    · exact (congrFun (straightened_raw cs) _).trans (congrArg Sum.inl (he c i))
    · exact isEmptyElim p
  · exact (isOver_raw _).trans ((ho x.1 x.2).trans (isOver_raw x).symm)
  · rintro (⟨c, i⟩ | p)
    · exact hdir c i
    · exact isEmptyElim p

private theorem isoCarrying_raw (dir : D.Dart → Bool) (dir' : D'.Dart → Bool)
    (h : IsoCarrying D D' dir dir') :
    TangleB.RawPD.IsoCarrying (TangleB.PD.ofLinkCode D).toRaw (TangleB.PD.ofLinkCode D').toRaw
      (Sum.elim dir fun _ => false) (Sum.elim dir' fun _ => false) := by
  obtain ⟨hl, e, r, he, ho, hdir⟩ := h
  refine ⟨hl, e, r, ?_, fun x => ?_, ?_⟩
  · rintro (⟨c, i⟩ | p)
    · exact congrArg Sum.inl (he c i)
    · exact isEmptyElim p
  · exact (isOver_raw _).trans ((ho x.1 x.2).trans (isOver_raw x).symm)
  · rintro (⟨c, i⟩ | p)
    · exact hdir c i
    · exact isEmptyElim p

private theorem isCodeMove_rawPair {τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool}
    {X Y : Σ D : PD, D.Orientation} (h : IsOrientedMove τ X Y) :
    TangleB.RawPD.IsCodeMove (rawPair X) (rawPair Y) := by
  rcases τ with ⟨ccw, fo⟩ | ⟨par, fp⟩ | ⟨tm, tb, mb⟩
  · obtain ⟨d, hd, -, -, he⟩ := h
    exact Or.inr (Or.inl ⟨d, congrArg Sum.inl hd, erasesCarrying_raw _ _ he⟩)
  · obtain ⟨⟨p, q, hne, hp, hq, hop, hoq, -, -, he⟩, -⟩ := h
    exact Or.inr (Or.inr (Or.inl ⟨p, q, hne, congrArg Sum.inl hp, congrArg Sum.inl hq,
      (isOver_raw p).trans hop, (isOver_raw q).trans hoq, erasesCarrying_raw _ _ he⟩))
  · obtain ⟨p, q, s, h₁, h₂, h₃, e₁, e₂, e₃, hop, hos, -, -, -, hl, e, r, he, ho, hdir⟩ := h
    refine Or.inr (Or.inr (Or.inr ⟨p, q, s, h₁, h₂, h₃, congrArg Sum.inl e₁,
      congrArg Sum.inl e₂, congrArg Sum.inl e₃, (isOver_raw p).trans hop,
      (isOver_raw s).trans hos, hl, e, r, ?_, fun x => ?_, ?_⟩))
    · rintro (⟨c, i⟩ | z)
      · have hflip : ((TangleB.PD.ofLinkCode X.1).toRaw.flipTriangle p q s).edge (Sum.inl (c, i)) =
            Sum.inl (X.1.flipEdge p q s (c, i)) := by
          show (TangleB.PD.ofLinkCode X.1).toRaw.trianglePerm p q s
            (Sum.map X.1.edge id (((TangleB.PD.ofLinkCode X.1).toRaw.trianglePerm p q s).symm
              (Sum.inl (c, i)))) = _
          rw [show ((TangleB.PD.ofLinkCode X.1).toRaw.trianglePerm p q s).symm (Sum.inl (c, i)) =
              Sum.inl ((X.1.trianglePerm p q s).symm (c, i)) from
            (Equiv.symm_apply_eq _).2 (((trianglePerm_raw p q s _).trans
              (congrArg Sum.inl ((X.1.trianglePerm p q s).apply_symm_apply (c, i)))).symm)]
          exact trianglePerm_raw p q s _
        show _ = TangleB.RawPD.dartMap _ r
          (((TangleB.PD.ofLinkCode X.1).toRaw.flipTriangle p q s).edge (Sum.inl (c, i)))
        rw [hflip]
        exact congrArg Sum.inl (he c i)
      · exact isEmptyElim z
    · exact (isOver_raw _).trans ((ho x.1 x.2).trans (isOver_raw x).symm)
    · rintro (⟨c, i⟩ | z)
      · exact hdir c i
      · exact isEmptyElim z

/-- A chain through planar oriented link codes is a chain of code moves of their tangle codes,
with the directions carried along. -/
theorem PlanarChain.eqvGen_isCodeMove {D D' : PD} {o : D.Orientation} {o' : D'.Orientation}
    (ro : (TangleB.PD.ofLinkCode D).toRaw.Orientation)
    (ro' : (TangleB.PD.ofLinkCode D').toRaw.Orientation)
    (hro : ∀ d, ro.out (Sum.inl d) = o.out d) (hro' : ∀ d, ro'.out (Sum.inl d) = o'.out d)
    (h : PlanarChain ⟨D, o⟩ ⟨D', o'⟩) :
    Relation.EqvGen (TangleB.RawPD.IsCodeMove (a := 0) (b := 0))
      ⟨(TangleB.PD.ofLinkCode D).toRaw, ro⟩ ⟨(TangleB.PD.ofLinkCode D').toRaw, ro'⟩ := by
  have same : ∀ {E : PD} (p : E.Orientation) (r : (TangleB.PD.ofLinkCode E).toRaw.Orientation),
      (∀ d, r.out (Sum.inl d) = p.out d) →
      Relation.EqvGen (TangleB.RawPD.IsCodeMove (a := 0) (b := 0))
        ⟨(TangleB.PD.ofLinkCode E).toRaw, r⟩ (rawPair ⟨E, p⟩) := by
    intro E p r hr
    refine Relation.EqvGen.rel _ _ (Or.inl ?_)
    have key := isoCarrying_raw (D := E) (D' := E) p.out p.out
      ⟨rfl, Equiv.refl _, fun _ => 0, fun c i => by simp, fun c i => by simp,
        fun c i => by simp⟩
    have hr' : r.out = Sum.elim p.out fun _ => false := by
      funext d
      rcases d with d | z
      · exact hr d
      · exact isEmptyElim z
    show TangleB.RawPD.IsoCarrying (TangleB.PD.ofLinkCode E).toRaw (rawPair ⟨E, p⟩).1 r.out
      (rawPair ⟨E, p⟩).2.out
    rw [hr']
    exact key
  refine Relation.EqvGen.trans _ _ _ (same o ro hro)
    (Relation.EqvGen.trans _ _ _ ?_ (Relation.EqvGen.symm _ _ (same o' ro' hro')))
  generalize (⟨D', o'⟩ : Σ D : PD, D.Orientation) = Z at h ⊢
  induction h with
  | refl => exact Relation.EqvGen.refl _
  | tail _ hstep ih =>
    refine Relation.EqvGen.trans _ _ _ ih ?_
    obtain ⟨-, -, hiso | ⟨τ, hm | hm⟩⟩ := hstep
    · exact Relation.EqvGen.rel _ _ (Or.inl (isoCarrying_raw _ _ hiso))
    · exact Relation.EqvGen.rel _ _ (isCodeMove_rawPair hm)
    · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (isCodeMove_rawPair hm))

end PD

end Diagram
