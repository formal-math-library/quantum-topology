/-
Composites of moves between the Floer groups over the integers, with chosen signs.
-/
import Canon.Lemmas.StatementNotions.SignedFloerLimit.ChosenSigns
import Canon.Lemmas.StatementNotions.SignedFloerLimit.Composites

/-!
# Composites of moves with chosen signs

Composites of moves join the Floer groups over the integers of Heegaard pairs with systems of
orientations in the canonical class.  When they are unique up to sign, signs can be chosen for them
such that they form a transitive system.  `StatementNotions.SignedFloerLimit X s` is the group of this
system modulo `±1`.

## Main definition

* `StatementNotions.SignedFloerLimit.IsSignedSystem`: the composites of moves with chosen signs.

## Main results

* `StatementNotions.SignedFloerLimit.exists_isSignedSystem_of_forall`: signs can be chosen.
* `StatementNotions.SignedFloerLimit.IsSignedSystem.exists_equiv_of_forall`: the limit is the group of
  the system modulo signs.
-/

open FloerAnalysis
open scoped Polynomial

namespace StatementNotions.SignedFloerLimit

variable {X : BasedThreeManifold} {s : X.SpinClass}

/-- The Heegaard pairs with a system of orientations in the canonical class. -/
abbrev CanonicalPair (s : X.SpinClass) : Type 1 :=
  {p : (n : FloerVertex X .hat s) × n.diagram.Orientations // IsInCanonicalClass p.1 p.2}

/-- The Floer group over the integers of such a pair. -/
noncomputable abbrev CanonicalPair.group (p : CanonicalPair s) : ModuleCat ℤ[X] :=
  integralGroup p.1.1 p.1.2

/-- The composites of moves between the groups of two such pairs. -/
abbrev CanonicalPair.IsComposite (p q : CanonicalPair s) (F : p.group ≃ₗ[ℤ[X]] q.group) : Prop :=
  IsMoveComposite p.1.1 q.1.1 p.1.2 q.1.2 F

/-- Composites of moves with *chosen signs*: a transitive system of isomorphisms between the groups
of all pairs in the canonical class, each of which is a composite of moves.  Nothing is asked of the
isomorphisms between trivial groups. -/
structure IsSignedSystem (Φ : ∀ p q : CanonicalPair s, p.group ≃ₗ[ℤ[X]] q.group) : Prop where
  isTransitiveSystem : IsTransitiveSystem Φ
  isComposite (p q : CanonicalPair s) : Nontrivial p.group → p.IsComposite q (Φ p q)

/-- **Signs can be chosen** for the composites of moves so that they form a transitive system, if
composites join all groups that are not trivial and are unique up to sign. -/
theorem exists_isSignedSystem_of_forall
    (hj : ∀ p q : CanonicalPair s, Nontrivial p.group → ∃ F, p.IsComposite q F)
    (hl : ∀ (p : CanonicalPair s) F, p.IsComposite p F → F = .refl .. ∨ F = .neg _) :
    ∃ Φ : ∀ p q : CanonicalPair s, p.group ≃ₗ[ℤ[X]] q.group, IsSignedSystem Φ := by
  have hq : IsGroupoid (A := fun p : CanonicalPair s => p.group) (R := ℤ[X])
      fun p q F => Nontrivial p.group → p.IsComposite q F :=
    { refl := fun _ _ => .refl
      symm := fun {_ _ F} h h0 => (h F.toEquiv.nontrivial).symm
      trans := fun {_ _ _ F _} h h' h0 => (h h0).trans (h' F.symm.toEquiv.nontrivial) }
  obtain ⟨Φ, hΦ, hm, -⟩ := hq.exists_isTransitiveSystem (fun p q => by
    rcases subsingleton_or_nontrivial p.group with h0 | h0
    · rcases subsingleton_or_nontrivial q.group with h1 | h1
      · exact ⟨0, fun h => (not_subsingleton_iff_nontrivial.2 h h0).elim⟩
      · obtain ⟨F, -⟩ := hj q p h1
        exact (not_subsingleton_iff_nontrivial.2 F.symm.toEquiv.nontrivial h0).elim
    · exact (hj p q h0).imp fun _ h _ => h) fun {p F} hF => by
    rcases subsingleton_or_nontrivial p.group with h0 | h0
    · exact .inl (LinearEquiv.ext fun _ => Subsingleton.elim _ _)
    · exact hl p F (hF h0)
  exact ⟨Φ, hΦ, hm⟩

/-- **The limit is the group of the system modulo signs**, if only the sign is forgotten at one
pair. -/
theorem IsSignedSystem.exists_equiv_of_forall
    {Φ : ∀ p q : CanonicalPair s, p.group ≃ₗ[ℤ[X]] q.group} (h : IsSignedSystem Φ)
    {p₀ : CanonicalPair s}
    (h₀ : ∀ x y : p₀.group, of p₀.1.1 p₀.1.2 x = of p₀.1.1 p₀.1.2 y ↔ y = x ∨ y = -x) :
    ∃ e : MulAction.orbitRel.Quotient ℤˣ (compatibleFamilies Φ) ≃ SignedFloerLimit X s,
      ∀ (a : compatibleFamilies Φ) (p : CanonicalPair s), e ⟦a⟧ = of p.1.1 p.1.2 (a.1 p) := by
  have hk (a : compatibleFamilies Φ) (p : CanonicalPair s) :
      of p₀.1.1 p₀.1.2 (a.1 p₀) = of p.1.1 p.1.2 (a.1 p) := by
    rcases subsingleton_or_nontrivial p₀.group with h0 | h0
    · have := (Φ p₀ p).symm.toEquiv.subsingleton
      exact Quot.sound (.inr ⟨fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩)
    · rw [← a.2 p₀ p]
      exact ((h.isComposite p₀ p h0).of_eq _).symm
  have hb := (h.1.bijective_compatibleFamilies_apply p₀).1
  obtain ⟨e, he⟩ := exists_equiv_orbitRel
    (g := fun a : compatibleFamilies Φ => of p₀.1.1 p₀.1.2 (a.1 p₀)) (fun c => by
      obtain ⟨⟨⟨n, o⟩, x⟩, rfl⟩ := Quot.exists_rep c
      by_cases hn : IsInCanonicalClass n o
      · obtain ⟨a, ha⟩ := (h.1.bijective_compatibleFamilies_apply ⟨⟨n, o⟩, hn⟩).2 x
        exact ⟨a, (hk a ⟨⟨n, o⟩, hn⟩).trans (congrArg (of n o) ha)⟩
      · exact ⟨0, Quot.sound (.inr ⟨fun _ => rfl, fun h => (hn h).elim⟩)⟩) fun x y =>
    (h₀ _ _).trans (or_congr hb.eq_iff (hb.eq_iff (b := -x)))
  exact ⟨e, fun a p => (he a).trans (hk a p)⟩

end StatementNotions.SignedFloerLimit
