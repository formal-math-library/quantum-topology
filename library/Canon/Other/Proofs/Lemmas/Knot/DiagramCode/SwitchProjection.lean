import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.Height
import Canon.Other.Proofs.Lemmas.Knot.SwitchSet

/-!
# Other heights over a projection

If the heights over the shadow of a projection are replaced, the code of the new link is the old
one with those crossings switched whose upper branch has become the lower one.
-/

noncomputable section

open scoped ContDiff

namespace Canon.LinkDiagram

variable {D : LinkDiagram} {L : Link}

lemma outSlot_switchSet (T : Finset (Fin D.numCrossings)) (d : Fin D.numCrossings) (b : Bool) :
    (D.switchSet T).outSlot d b + D.switchTurn T d = D.outSlot d (if d ∈ T then !b else b) := by
  by_cases h : d ∈ T
  · rcases hb : D.isPositive d <;> cases b <;>
      simp [outSlot, switchSet, switchTurn, hb, h]
  · simp [outSlot, switchSet, switchTurn, h]

lemma inSlot_switchSet (T : Finset (Fin D.numCrossings)) (d : Fin D.numCrossings) (b : Bool) :
    (D.switchSet T).inSlot d b + D.switchTurn T d = D.inSlot d (if d ∈ T then !b else b) := by
  by_cases h : d ∈ T
  · rcases hb : D.isPositive d <;> cases b <;>
      simp [inSlot, switchSet, switchTurn, hb, h]
  · simp [inSlot, switchSet, switchTurn, h]

/-- The branch of the switched diagram that comes from a branch of the old one. -/
def switchVisits (T : Finset (Fin D.numCrossings)) (x : Fin D.numCrossings × Bool) :
    Fin D.numCrossings × Bool :=
  (x.1, if x.1 ∈ T then !x.2 else x.2)

lemma switchVisits_involutive (T : Finset (Fin D.numCrossings)) :
    Function.Involutive (switchVisits T) := fun x => by
  by_cases h : x.1 ∈ T <;> simp [switchVisits, h]

/-- With the crossing data of a projection: the switched diagram is placed on the link with new
heights by the old branches. -/
theorem isProjectionVia_withHeight (hg : L.IsGeneric)
    {strand : Fin D.numCrossings × Bool → Fin L.numComponents × ℝ}
    (hinj : Function.Injective strand)
    (hrange : ∀ p, p ∈ Set.range strand ↔ p.2 ∈ Set.Ico (0 : ℝ) 1 ∧ L.IsDoublePoint p)
    (hcross : ∀ c, L.shadow (strand (c, true)).1 (strand (c, true)).2 =
        L.shadow (strand (c, false)).1 (strand (c, false)).2 ∧
      L.curve (strand (c, false)).1 (strand (c, false)).2 2 <
        L.curve (strand (c, true)).1 (strand (c, true)).2 2 ∧
      (D.isPositive c = true ↔
        0 < Link.planeCross (deriv (L.shadow (strand (c, true)).1) (strand (c, true)).2)
          (deriv (L.shadow (strand (c, false)).1) (strand (c, false)).2)))
    (hedge : ∀ c b, ∃ c' b', D.edge (c, D.outSlot c b) = (c', D.inSlot c' b') ∧
      (strand (c', b')).1 = (strand (c, b)).1 ∧
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ (∃ k : ℤ, (strand (c, b)).2 + δ = (strand (c', b')).2 + k) ∧
        ∀ u ∈ Set.Ioo (strand (c, b)).2 ((strand (c, b)).2 + δ),
          ¬ L.IsDoublePoint ((strand (c, b)).1, u))
    (hfree : D.numFreeCircles = Nat.card {i : Fin L.numComponents // ∀ x, (strand x).1 ≠ i})
    {f : Fin L.numComponents → ℝ → ℝ} {hf : ∀ i, ContDiff ℝ ∞ (f i)}
    {hp : ∀ i, Function.Periodic (f i) 1} {hsep : L.SeparatesDoublePoints f}
    (T : Finset (Fin D.numCrossings))
    (horder : ∀ c, f (strand (switchVisits T (c, false))).1 (strand (switchVisits T (c, false))).2 <
      f (strand (switchVisits T (c, true))).1 (strand (switchVisits T (c, true))).2) :
    (D.switchSet T).IsProjectionVia (L.withHeight hg f hf hp hsep)
      fun x => strand (switchVisits T x) := by
  have hmem : ∀ x, (strand x).2 ∈ Set.Ico (0 : ℝ) 1 ∧ L.IsDoublePoint (strand x) := fun x =>
    (hrange _).1 ⟨x, rfl⟩
  have hσ := switchVisits_involutive T
  refine ⟨hinj.comp hσ.injective,
    fun p => ?_, fun (d : Fin D.numCrossings) => ?_, fun (d : Fin D.numCrossings) b => ?_, ?_⟩
  · exact ((Iff.of_eq (congrArg (p ∈ ·) (hσ.surjective.range_comp strand))).trans
      (hrange p)).trans (and_congr_right fun _ => (Link.isDoublePoint_withHeight (L := L) p).symm)
  · obtain ⟨h₁, -, h₃⟩ := hcross d
    have h₂ := horder d
    simp only [switchVisits] at h₂ ⊢
    simp only [Link.shadow_withHeight, Link.withHeight_apply_two]
    rw [isPositive_switchSet]
    by_cases hd : d ∈ T
    · simp only [hd, if_true, Bool.not_true, Bool.not_false] at h₂ ⊢
      refine ⟨h₁.symm, h₂, ?_⟩
      have hne := hg.transverse (strand (d, true)) (strand (d, false)) (hmem _).1 (hmem _).1
        (hinj.ne fun h => by simpa using congrArg Prod.snd h) h₁
      have hanti : ∀ u v : ℝ × ℝ, Link.planeCross v u = -Link.planeCross u v :=
        fun u v => by simp [Link.planeCross]; ring
      rw [hanti, Left.neg_pos_iff, Bool.not_eq_true', ← Bool.not_eq_true, h₃, not_lt]
      exact ⟨fun h => lt_of_le_of_ne h hne, le_of_lt⟩
    · simp only [hd, if_false] at h₂ ⊢
      exact ⟨h₁, h₂, h₃⟩
  · obtain ⟨c', b', he, h₂⟩ := hedge d (switchVisits T (d, b)).2
    refine ⟨c', (switchVisits T (c', b')).2, ?_, ?_⟩
    · show (D.rotateSlots (D.switchTurn T)).symm
          (D.edge (D.rotateSlots (D.switchTurn T) (d, (D.switchSet T).outSlot d b))) =
        (c', (D.switchSet T).inSlot c' (switchVisits T (c', b')).2)
      rw [Equiv.symm_apply_eq]
      show D.edge (d, (D.switchSet T).outSlot d b + D.switchTurn T d) =
        (c', (D.switchSet T).inSlot c' (switchVisits T (c', b')).2 + D.switchTurn T c')
      refine ((congrArg (fun x => D.edge (d, x)) (outSlot_switchSet T d b)).trans he).trans ?_
      refine Prod.ext rfl ((inSlot_switchSet T c' _).trans (congrArg (D.inSlot c') ?_)).symm
      exact congrArg Prod.snd (hσ (c', b'))
    · have key : strand (switchVisits T (c', (switchVisits T (c', b')).2)) = strand (c', b') :=
        congrArg strand (hσ (c', b'))
      obtain ⟨e₁, δ, e₂, e₃, ⟨m, hm⟩, e₅⟩ := h₂
      exact ⟨(congrArg Prod.fst key).trans e₁, δ, e₂, e₃,
        ⟨m, hm.trans (congrArg (fun p => Prod.snd p + (m : ℝ)) key).symm⟩,
        fun u hu h => e₅ u hu ((Link.isDoublePoint_withHeight (L := L) _).1 h)⟩
  · exact hfree.trans (Nat.card_congr (Equiv.subtypeEquivRight fun k => hσ.surjective.forall))

/-- With the crossing data of a projection: the link with new heights projects to the diagram
switched at the crossings where the order of the branches has changed. -/
theorem isProjectionOf_withHeight (hg : L.IsGeneric)
    {strand : Fin D.numCrossings × Bool → Fin L.numComponents × ℝ}
    (hinj : Function.Injective strand)
    (hrange : ∀ p, p ∈ Set.range strand ↔ p.2 ∈ Set.Ico (0 : ℝ) 1 ∧ L.IsDoublePoint p)
    (hcross : ∀ c, L.shadow (strand (c, true)).1 (strand (c, true)).2 =
        L.shadow (strand (c, false)).1 (strand (c, false)).2 ∧
      L.curve (strand (c, false)).1 (strand (c, false)).2 2 <
        L.curve (strand (c, true)).1 (strand (c, true)).2 2 ∧
      (D.isPositive c = true ↔
        0 < Link.planeCross (deriv (L.shadow (strand (c, true)).1) (strand (c, true)).2)
          (deriv (L.shadow (strand (c, false)).1) (strand (c, false)).2)))
    (hedge : ∀ c b, ∃ c' b', D.edge (c, D.outSlot c b) = (c', D.inSlot c' b') ∧
      (strand (c', b')).1 = (strand (c, b)).1 ∧
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ (∃ k : ℤ, (strand (c, b)).2 + δ = (strand (c', b')).2 + k) ∧
        ∀ u ∈ Set.Ioo (strand (c, b)).2 ((strand (c, b)).2 + δ),
          ¬ L.IsDoublePoint ((strand (c, b)).1, u))
    (hfree : D.numFreeCircles = Nat.card {i : Fin L.numComponents // ∀ x, (strand x).1 ≠ i})
    {f : Fin L.numComponents → ℝ → ℝ} {hf : ∀ i, ContDiff ℝ ∞ (f i)}
    {hp : ∀ i, Function.Periodic (f i) 1} {hsep : L.SeparatesDoublePoints f}
    (T : Finset (Fin D.numCrossings))
    (horder : ∀ c, f (strand (switchVisits T (c, false))).1 (strand (switchVisits T (c, false))).2 <
      f (strand (switchVisits T (c, true))).1 (strand (switchVisits T (c, true))).2) :
    (D.switchSet T).IsProjectionOf (L.withHeight hg f hf hp hsep) :=
  ⟨Link.isGeneric_withHeight, _,
    isProjectionVia_withHeight hg hinj hrange hcross hedge hfree T horder⟩

end Canon.LinkDiagram
