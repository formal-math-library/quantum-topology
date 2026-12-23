/-
The limit over the integers up to sign, when the canonical class of systems has the absolute signs.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.AbsoluteSteps
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.SmallVertices
import Canon.Lemmas.StatementNotions.SignedFloerLimit.Composites
import Canon.Lemmas.StatementNotions.SignedStepMap.SignChanges

/-!
# The canonical class and the absolute signs

Let the moves between diagrams of positive genus keep the systems of orientations with the absolute
signs, let the canonical systems be among these, and let loops of moves act on their groups by
signs.  Then the elements up to sign of the Floer homology over the integers are those of the group
of any one pair in the canonical class.  In genus zero nothing need be assumed.

## Main definition

* `StatementNotions.SignedFloerLimit.HasAbsoluteClass s`: the hypothesis.

## Main results

* `StatementNotions.SignedFloerLimit.surjective_of_hasAbsoluteClass`: one group has all elements.
* `StatementNotions.SignedFloerLimit.of_eq_of_iff_of_hasAbsoluteClass`: when two of them are the same.
* `StatementNotions.SignedFloerLimit.IsComposite.eq_refl_or_eq_neg_of_hasAbsoluteClass`: loops.
-/

open FloerAnalysis FurtherProofs.ContactClass RefinedNotions.SignedNaturality
open scoped Polynomial

namespace StatementNotions.SignedFloerLimit

variable {X : BasedThreeManifold} {s : X.SpinClass}

/-- What is known of the systems of orientations with the absolute signs, when no diagram has genus
zero. -/
structure HasAbsoluteClass (s : X.SpinClass) : Prop where
  /-- Loops of moves at a system with the absolute signs act by signs. -/
  loop : ∃ q : ∀ i j : (n : FloerVertex X .hat s) × n.diagram.Orientations,
    (integralGroup i.1 i.2 ≃ₗ[ℤ[X]] integralGroup j.1 j.2) → Prop, IsGroupoid q ∧
      (∀ {i j F}, IsSignedStepMap i.1 j.1 i.2 j.2 F → q i j F) ∧ ∀ {i F},
        (Nontrivial (integralGroup i.1 i.2) → IsAbsoluteFor s i.2) → q i i F →
          F = .refl _ _ ∨ F = .neg _
  /-- Moves keep the absolute signs. -/
  step {n n' : FloerVertex X .hat s} {o : n.diagram.Orientations} {o' : n'.diagram.Orientations}
    {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'} : Nontrivial (integralGroup n o) →
      IsSignedStepMap n n' o o' e → (IsAbsoluteFor s o ↔ IsAbsoluteFor s o')
  /-- Canonical systems have the absolute signs. -/
  canonical {n : FloerVertex X .hat s} {o : n.diagram.Orientations} :
    n.diagram.IsCanonicalOrientation o s → IsAbsoluteFor s o

variable {n n' : FloerVertex X .hat s} {o o₁ : n.diagram.Orientations}
  {o' : n'.diagram.Orientations}

/-- In the canonical class all systems have the absolute signs. -/
theorem HasAbsoluteClass.isAbsoluteFor (H : HasAbsoluteClass s) (h : IsInCanonicalClass n o)
    (h0 : Nontrivial (integralGroup n o)) : IsAbsoluteFor s o :=
  of_mem_reached (P := fun i : (n : FloerVertex X .hat s) × n.diagram.Orientations =>
      Nontrivial (integralGroup i.1 i.2) → IsAbsoluteFor s i.2)
    (fun _ hi _ => H.canonical hi) (fun {_ _ F} hF ih _ =>
      have := F.toEquiv.nontrivial
      (H.step this hF).1 (ih this)) h h0

/-- Systems with the absolute signs are joined by a change of signs. -/
theorem exists_isSignedStepMap_of_isAbsoluteFor (h : IsAbsoluteFor s o) (h₁ : IsAbsoluteFor s o₁) :
    ∃ e, IsSignedStepMap n n o o₁ e :=
  let ⟨_, hd⟩ := exists_differBySigns_of_isAbsoluteFor h h₁
  let ⟨e, he⟩ := hd.exists_equiv n.path .hat
  ⟨e, .signs _ hd e he⟩

/-- **Moves lead from every group to every vertex.** -/
theorem exists_isMoveComposite (n n' : FloerVertex X .hat s) (o : n.diagram.Orientations) :
    ∃ (o' : n'.diagram.Orientations) (e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'),
      IsMoveComposite n n' o o' e := by
  obtain ⟨o', e, he, -⟩ :=
    (joinsWindows_of_isEmpty (κ := Empty) (fun _ => Set.univ) (fun _ => Set.univ) n n').1 o
  exact ⟨o', e, he⟩

variable (H : (∀ n : FloerVertex X .hat s, 0 < n.diagram.genus) → HasAbsoluteClass s)
include H

/-- **Between groups with the absolute signs** there are composites of moves.  In genus zero nothing
is asked of the signs. -/
theorem exists_isMoveComposite_of_isAbsoluteFor
    (h : (∀ n : FloerVertex X .hat s, 0 < n.diagram.genus) → IsAbsoluteFor s o)
    (h' : (∀ n : FloerVertex X .hat s, 0 < n.diagram.genus) → IsAbsoluteFor s o')
    (h0 : Nontrivial (integralGroup n o)) : ∃ e, IsMoveComposite n n' o o' e := by
  by_cases hpos : ∀ n : FloerVertex X .hat s, 0 < n.diagram.genus
  · obtain ⟨o₁, e, he⟩ := exists_isMoveComposite n n' o
    have h₁ := (he.imp (P := fun i : (n : FloerVertex X .hat s) × n.diagram.Orientations =>
      Nontrivial (integralGroup i.1 i.2) ∧ IsAbsoluteFor s i.2) (fun {_ _ F} hF hi =>
        ⟨have := hi.1; F.symm.toEquiv.nontrivial, ((H hpos).step hi.1 hF).1 hi.2⟩) ⟨h0, h hpos⟩).2
    obtain ⟨F, hF⟩ := exists_isSignedStepMap_of_isAbsoluteFor h₁ (h' hpos)
    exact ⟨_, he.tail hF⟩
  · push Not at hpos
    obtain ⟨n₀, hn₀⟩ := hpos
    obtain ⟨o₁, e₁, h₁⟩ := exists_isMoveComposite n n₀ o
    obtain ⟨o₂, e₂, h₂⟩ := exists_isMoveComposite n' n₀ o'
    obtain ⟨n₁, -, hn₁⟩ := exists_isSignedStepMap_of_genus_eq_zero n₀ (Nat.le_zero.1 hn₀)
    obtain ⟨o₃⟩ := n₁.diagram.nonempty_orientations
    obtain ⟨F₁, hF₁⟩ := hn₁ o₁ o₃
    obtain ⟨F₂, hF₂⟩ := hn₁ o₂ o₃
    have c₁ : IsMoveComposite n n₁ o o₃ (e₁.trans F₁) := h₁.tail hF₁
    have c₂ : IsMoveComposite n' n₁ o' o₃ (e₂.trans F₂) := h₂.tail hF₂
    exact ⟨_, c₁.trans c₂.symm⟩

/-- **Between groups in the canonical class** there are composites of moves. -/
theorem exists_isMoveComposite_of_isInCanonicalClass (h : IsInCanonicalClass n o)
    (h' : IsInCanonicalClass n' o') (h0 : Nontrivial (integralGroup n o)) :
    ∃ e, IsMoveComposite n n' o o' e :=
  of_mem_reached (i := ⟨n', o'⟩) (P := fun i : (n : FloerVertex X .hat s) ×
      n.diagram.Orientations => ∃ e, IsMoveComposite n i.1 o i.2 e)
    (fun _ hi => exists_isMoveComposite_of_isAbsoluteFor H
      (fun hpos => (H hpos).isAbsoluteFor h h0) (fun hpos => (H hpos).canonical hi) h0)
    (fun hF ⟨_, he⟩ => ⟨_, he.tail hF⟩) h'

/-- **The group of one pair has all elements** of the limit. -/
theorem surjective_of_hasAbsoluteClass (h : IsInCanonicalClass n o) :
    Function.Surjective (of n o) := by
  rintro ⟨⟨n', o'⟩, x⟩
  change ∃ a, of n o a = of n' o' x
  by_cases hx : IsInCanonicalClass n' o' ∧ x ≠ 0
  · obtain ⟨e, he⟩ := exists_isMoveComposite_of_isInCanonicalClass H hx.1 h ⟨x, 0, hx.2⟩
    exact ⟨e x, he.of_eq x⟩
  · exact ⟨0, Quot.sound (.inr ⟨fun _ => rfl, fun h' => by_contra fun h0 => hx ⟨h', h0⟩⟩)⟩

/-- **Composites of moves** from one pair to itself are the identity or its negative. -/
theorem IsComposite.eq_refl_or_eq_neg_of_hasAbsoluteClass (h : IsInCanonicalClass n o)
    {F : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n o}
    (hF : IsComposite (A := fun p : (n : FloerVertex X .hat s) × n.diagram.Orientations =>
      integralGroup p.1 p.2) (fun p q => IsSignedStepMap p.1 q.1 p.2 q.2) ⟨n, o⟩ ⟨n, o⟩ F) :
    F = .refl _ _ ∨ F = .neg _ := by
  by_cases hpos : ∀ n : FloerVertex X .hat s, 0 < n.diagram.genus
  · obtain ⟨q, hq, hm, hl⟩ := (H hpos).loop
    exact hl (i := ⟨n, o⟩) ((H hpos).isAbsoluteFor h) (hF.mem hq hm)
  · push Not at hpos
    obtain ⟨n₀, hn₀⟩ := hpos
    exact RefinedNotions.SignedNaturality.eq_refl_or_eq_neg
      (subsingleton_spinGenerators (Nat.le_zero.1 hn₀)) F

/-- **Elements that are the same** are equal up to sign. -/
theorem of_eq_of_iff_of_hasAbsoluteClass (h : IsInCanonicalClass n o) {x y : integralGroup n o} :
    of n o x = of n o y ↔ y = x ∨ y = -x := by
  refine ⟨fun e => ?_, ?_⟩
  · rcases exists_or_of_eq (isGroupoid_isComposite fun h => .symm _ h)
      (fun h => IsComposite.refl.tail h) e with ⟨F, hF, rfl⟩ | ⟨hx, hy⟩
    · rcases hF.eq_refl_or_eq_neg_of_hasAbsoluteClass H h with rfl | rfl
      exacts [.inl rfl, .inr rfl]
    · exact .inl ((hy h).trans (hx h).symm)
  · rintro (rfl | rfl)
    exacts [rfl, (signedFloerLimit_of_neg o x).symm]

end StatementNotions.SignedFloerLimit
