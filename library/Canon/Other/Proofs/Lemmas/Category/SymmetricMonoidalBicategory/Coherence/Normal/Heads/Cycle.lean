import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Heads.Closed
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Heads.Defect

/-!
# Interchange of two removals where the pairs form a cycle

When the letters of the two removed pairs are paired with each other crosswise, the interchange has
a defect. Comparing the removals of three pairs in a cycle in all six orders shows that the square
of this defect is the defect itself, so the interchange is compatible with reduction.

## Main definitions

* `PairNormal.cycle`: two crossed pairs whose letters lead both removed pairs.

## Main results

* `PairNormal.compatibleAt_natEv_ev_cycle`: the interchange at a cycle.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M} {a b : O} {e : tensorObj (obj a) (obj b) ⟶ unit}
  {c : unit ⟶ tensorObj (obj a) (obj b)}
  {φ' : zigzagFst e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj a)}
  {φ : zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)}

namespace PairNormal

variable {K : List O}

/-- Two crossed pairs at the head whose letters stay at the head, in front of further pairs. -/
@[reducible]
def cycle (n : ℕ) (P : List Unit) (r₀ : SwapWord (pairList a b P) K) :
    PairNormal a b (a :: b :: a :: b :: K) :=
  crossed n P (.lift a (.lift b r₀))

/-- Two pairs whose first letters change places, behind which the letters stay in order. -/
@[reducible]
def reversedCycle (P : List Unit) (r₀ : SwapWord (pairList a b P) K) :
    SwapWord (a :: b :: a :: b :: pairList a b P) (a :: b :: a :: b :: K) :=
  .comp (.comp (.swap a b (a :: b :: pairList a b P))
      (.comp (.lift b (.swap a a (b :: pairList a b P))) (.swap b a (a :: b :: pairList a b P))))
    (.lift a (.lift b (.lift a (.lift b r₀))))

/-- Normal forms with one matching of letters are related. -/
theorem exists_related_of_position {L : List O} (n : ℕ) {P P' : List Unit}
    {w : SwapWord (pairList a b P) L} {w' : SwapWord (pairList a b P') L} (g : SwapWord P P')
    (h : ∀ i, (SwapWord.comp (g.double a b) w').position i = w.position i) :
    ∃ ρ, Related obj e c (⟨n, P, w⟩ : PairNormal a b L) ⟨n, P', w'⟩ ρ := by
  obtain ⟨m⟩ := SwapMove.nonempty_of_position_eq (funext h)
  exact ⟨_, .mk (.refl n) g m⟩

/-- A removal whose pairs cancel, as a step up to relatedness. -/
theorem exists_stepsUpTo_cancel {L L₀ L' : List O} {N : PairNormal a b L}
    {f : Layer (ElbowLayer a b) L L'} {pre : SwapWord L (a :: b :: L₀)} {post : SwapWord L₀ L'}
    (hf : f.shifted = .ev pre post) {n : ℕ} {P : List Unit}
    {r : SwapWord (a :: b :: pairList a b P) L₀} {K' : PairNormal a b L'}
    (h : ∃ ρ, Related obj e c (N.appendWord pre) (crossed n P r) ρ)
    (h' : ∃ ρ, Related obj e c ((⟨n, () :: P, r⟩ : PairNormal a b L₀).appendWord post) K' ρ) :
    ∃ η, StepsUpTo φ N f K' η := by
  obtain ⟨ρ, hρ⟩ := h
  obtain ⟨ρ', hρ'⟩ := h'
  have key : ∀ (s : ShiftedLayer a b L L'), s = .ev pre post →
      ∃ N' θ, Advances φ N s N' θ ∧ ∃ τ, Related obj e c N' K' τ := by
    rintro _ rfl
    exact ⟨_, _, .ev N pre post (.cancel hρ), _, hρ'⟩
  obtain ⟨N', θ, hA, τ, hτ⟩ := key f.shifted hf
  exact ⟨_, (Steps.mk hA).upTo.trans_related hτ⟩

variable (H : GaugeCoherent obj c) (hφ : CancelNatural φ) (hab : a ≠ b)

include H hφ hab in
/-- The interchange at a cycle has a defect at the cycle's closed normal form. -/
theorem exists_defectAt_cycle (d : ElbowIsos obj a b e c) (P : List Unit)
    (r₀ : SwapWord (pairList a b P) K) :
    ∃ χ, DefectAt φ (⟨1, P, r₀⟩ : PairNormal a b K) χ (cycle 0 P r₀)
      ((ElbowMove.natEv (.of (.ev K))).eval d) := by
  obtain ⟨η, hX⟩ := exists_stepsUpTo_cancel (φ := φ) (N := cycle 0 P r₀)
    (f := Layer.cons a (Layer.cons b (Layer.of (ElbowLayer.ev K)))) rfl
    (r := .lift a (.lift b r₀)) (K' := (⟨0, P, r₀⟩ : PairNormal a b K).addPair)
    (exists_related_of_position 0 (.swap () () P) fun i => by
      match i with
      | 0 | 1 | 2 | 3 => simp [SwapWord.position, Equiv.swap_apply_def]
      | i + 4 => simp [SwapWord.position, Equiv.swap_apply_def])
    (exists_related_of_position 0 (.id _) fun i => by
      match i with
      | 0 | 1 => simp [SwapWord.position]
      | i + 2 => simp [SwapWord.position])
  exact ⟨_, defectAt_of_upTo H hφ
    (.cons H hφ hab hX (.cons H hφ hab
      (stepsUpTo_ev_addPair H hφ hab (⟨0, P, r₀⟩ : PairNormal a b K)) (reducesUpTo_nil _)))
    (.cons H hφ hab
      (stepsUpTo_ev H hφ hab (Removes.cancel (φ := φ) (Related.refl (cycle 0 P r₀))))
      (.cons H hφ hab
        (stepsUpTo_ev_addPair H hφ hab (⟨0, P, r₀⟩ : PairNormal a b K)) (reducesUpTo_nil _)))⟩

include H hφ hab in
/-- Two removals interchange compatibly at a cycle without circles. -/
theorem compatibleAt_natEv_ev_cycle_zero (hR : RobustMoves φ (ElbowIsos.ofCusps φ' φ))
    (P : List Unit) (r₀ : SwapWord (pairList a b P) K) :
    CompatibleAt φ (cycle 0 P r₀)
      ((ElbowMove.natEv (.of (.ev K))).eval (ElbowIsos.ofCusps φ' φ)) := by
  let d := ElbowIsos.ofCusps φ' φ
  obtain ⟨χ, hχ⟩ := exists_defectAt_cycle H hφ hab d P r₀
  let W := (cycle (n := 0) P r₀).word
  let N : PairNormal a b (a :: b :: a :: b :: a :: b :: K) := crossed 0 (() :: P) W
  have h₁ : StepsUpTo φ N (.of (.ev (a :: b :: a :: b :: K))) (cycle 0 P r₀) _ :=
    stepsUpTo_ev H hφ hab (Removes.cancel (φ := φ) (Related.refl N))
  obtain ⟨η₂, h₂⟩ := exists_stepsUpTo_cancel (φ := φ) (N := N)
    (f := Layer.cons a (Layer.cons b (Layer.of (ElbowLayer.ev (a :: b :: K))))) rfl
    (n := 0) (P := () :: P) (r := reversedCycle P r₀) (K' := cycle 0 P r₀)
    (exists_related_of_position 0
      (.comp (.swap () () (() :: P)) (.lift () (.swap () () P))) fun i => by
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 => simp [N, W, SwapWord.position, Equiv.swap_apply_def]
      | i + 6 => simp [N, W, SwapWord.position, Equiv.swap_apply_def])
    (exists_related_of_position 0 (.swap () () P) fun i => by
      match i with
      | 0 | 1 | 2 | 3 => simp [SwapWord.position, Equiv.swap_apply_def]
      | i + 4 => simp [SwapWord.position, Equiv.swap_apply_def])
  obtain ⟨η₃, h₃⟩ := exists_stepsUpTo_cancel (φ := φ) (N := N)
    (f := Layer.cons a (Layer.cons b (Layer.cons a (Layer.cons b (Layer.of (ElbowLayer.ev K))))))
    rfl (n := 0) (P := () :: P) (r := W) (K' := cycle 0 P r₀)
    (exists_related_of_position 0
      (.comp (.lift () (.swap () () P)) (.swap () () (() :: P))) fun i => by
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 => simp [N, W, SwapWord.position, Equiv.swap_apply_def]
      | i + 6 => simp [N, W, SwapWord.position, Equiv.swap_apply_def])
    (exists_related_of_position 0 (.id _) fun i => by
      match i with
      | 0 | 1 | 2 | 3 => simp [W, SwapWord.position, Equiv.swap_apply_def]
      | i + 4 => simp [W, SwapWord.position, Equiv.swap_apply_def])
  have hK₁ : CompatibleAt φ N ((ElbowMove.natEv (.of (.ev (a :: b :: K)))).eval d) :=
    compatibleAt_natEv_ev_outsideSnd H hφ hab hR 0 (() :: P) W (j := 1)
      (by simp [W, SwapWord.position, Equiv.swap_apply_def])
  have hM : CompatibleAt φ N
      ((ElbowMove.natEv (.cons a (.cons b (.of (.ev K))))).eval d) := by
    refine compatibleAt_natEv_cons_cons H hφ hab hR N ?_
    obtain ⟨ρ, hρ⟩ := exists_related_of_position (obj := obj) (e := e) (c := c) 0
      (w := ((((N.appendWord (.lift a (.lift b (.lift a (.swap b a (b :: K)))))).appendWord
        (.lift a (.lift b (.lift a (.lift a (.swap b b K)))))).appendWord
          (.lift a (.lift b (.swap a a (b :: b :: K))))).appendWord
            (.lift a (.lift b (.lift a (.swap a b (b :: K)))))).word)
      (w' := (crossed 0 (() :: P) (reversedCycle P r₀)).word) (.id _) (fun i => by
        match i with
        | 0 | 1 | 2 | 3 | 4 | 5 => simp [N, W, SwapWord.position, Equiv.swap_apply_def]
        | i + 6 => simp [N, W, SwapWord.position, Equiv.swap_apply_def])
    exact CompatibleAt.of_related H hφ hab hρ
      (compatibleAt_natEv_ev_outsideFst H hφ hab hR 0 (() :: P) _ (j := 0)
        (by simp [SwapWord.position, Equiv.swap_apply_def]))
  have hL : CompatibleAt φ N
      ((ElbowMove.lift a (.lift b (.natEv (.of (.ev K))))).eval d) := by
    refine compatibleAt_lift_lift_natEv H hφ hab hR _ N
      (compatibleAt_natEv_cons_cons H hφ hab hR _ ?_)
    obtain ⟨ρ, hρ⟩ := exists_related_of_position (obj := obj) (e := e) (c := c) 0
      (w := ((((((((N.appendWord (.lift a (.swap b a (b :: a :: b :: K)))).appendWord
        (.lift a (.lift a (.swap b b (a :: b :: K))))).appendWord
          (.swap a a (b :: b :: a :: b :: K))).appendWord
            (.lift a (.swap a b (b :: a :: b :: K)))).appendWord
        (.lift a (.lift b (.lift a (.swap b a (b :: K)))))).appendWord
        (.lift a (.lift b (.lift a (.lift a (.swap b b K)))))).appendWord
          (.lift a (.lift b (.swap a a (b :: b :: K))))).appendWord
            (.lift a (.lift b (.lift a (.swap a b (b :: K)))))).word)
      (w' := (crossed 0 (() :: P) W).word)
      (.comp (.swap () () (() :: P)) (.lift () (.swap () () P))) (fun i => by
        match i with
        | 0 | 1 | 2 | 3 | 4 | 5 => simp [N, W, SwapWord.position, Equiv.swap_apply_def]
        | i + 6 => simp [N, W, SwapWord.position, Equiv.swap_apply_def])
    exact CompatibleAt.of_related H hφ hab hρ
      (compatibleAt_natEv_ev_outsideSnd H hφ hab hR 0 (() :: P) W (j := 1)
        (by simp [W, SwapWord.position, Equiv.swap_apply_def]))
  have hκ : evHeadPathIso obj e c (.single (.of (.ev K))) =
      (ElbowMove.natEv (.of (.ev K))).eval d := evHeadPathIso_single d _
  have hp : DefectAt φ _ χ N (evHeadPathIso obj e c
      (.cons (.cons a (.cons b (.of (.ev (a := a) (b := b) K)))) (.single (.of (.ev K))))) := by
    rw [evHeadPathIso_cons d, hκ]
    exact DefectAt.trans_compatible hab (DefectAt.prepend H hφ hab h₃ hχ)
      (CompatibleAt.append H hφ hab hM _)
  have hq : DefectAt φ _ χ N (evHeadPathIso obj e c
      (.cons (.of (.ev (a := a) (b := b) (a :: b :: K))) (.single (.of (.ev K))))) := by
    rw [evHeadPathIso_cons d, hκ]
    exact DefectAt.trans_compatible hab (DefectAt.prepend H hφ hab h₂ hχ)
      (CompatibleAt.append H hφ hab hK₁ _)
  have hl := CompatibleAt.trans_defectAt hab
    (CompatibleAt.append H hφ hab hL (.single (.of (.ev K)))) hq
  have hr := DefectAt.trans H hab (Nat.le_refl 1) hp (DefectAt.prepend H hφ hab h₁ hχ)
  have he := evHeadPathIso_natural ((ElbowMove.natEv (a := a) (b := b) (.of (.ev K))).eval d)
  simp only [ElbowMove.eval, Layers.liftIso, Iso.trans_assoc] at hl hr he
  rw [← he] at hr
  have hu := DefectAt.unique H hab (Nat.le_refl 1) hl hr
  have h1 : χ = Iso.refl _ := by
    ext
    rw [← cancel_epi χ.hom, Iso.refl_hom, Category.comp_id]
    exact (congrArg Iso.hom hu).symm
  exact DefectAt.compatibleAt (h1 ▸ hχ)

include H hφ hab in
/-- Two removals interchange compatibly at a cycle. -/
theorem compatibleAt_natEv_ev_cycle (hR : RobustMoves φ (ElbowIsos.ofCusps φ' φ))
    (n : ℕ) (P : List Unit) (r₀ : SwapWord (pairList a b P) K) :
    CompatibleAt φ (cycle n P r₀)
      ((ElbowMove.natEv (.of (.ev K))).eval (ElbowIsos.ofCusps φ' φ)) := by
  induction n with
  | zero => exact compatibleAt_natEv_ev_cycle_zero H hφ hab hR P r₀
  | succ n ih => exact compatibleAt_natEv_ev_addLoop H hφ hab hR ih

end PairNormal

end Canon.SymmetricMonoidalBicategoryData
