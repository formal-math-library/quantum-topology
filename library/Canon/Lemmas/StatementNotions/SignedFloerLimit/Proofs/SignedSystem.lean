/-
The Floer homology over the integers with its signs, as the group of a transitive system.
-/
import Canon.Lemmas.StatementNotions.SignedFloerLimit.Proofs.AbsoluteSystems
import Canon.Lemmas.StatementNotions.SignedFloerLimit.Proofs.OneGroup
import Canon.Lemmas.StatementNotions.SignedFloerLimit.SignedSystem

/-!
# The group of a transitive system, up to sign

Between the Floer groups over the integers of Heegaard pairs with systems of orientations in the
canonical class, composites of moves are unique up to sign.  So their signs can be chosen such that
they form a transitive system, whose group is `ĤF(Y, w, s; ℤ)`.  Another choice gives an isomorphic
group.  `StatementNotions.SignedFloerLimit X s` is this group modulo `±1`.

## Main results

* `StatementNotions.SignedFloerLimit.exists_isSignedSystem`: signs can be chosen.
* `StatementNotions.SignedFloerLimit.IsSignedSystem.exists_equiv`: the limit is the group of the
  system modulo signs.
* `StatementNotions.SignedFloerLimit.IsSignedSystem.exists_linearEquiv`: other choices.
-/

open FloerAnalysis
open scoped Polynomial

namespace StatementNotions.SignedFloerLimit

variable {X : BasedThreeManifold} {s : X.SpinClass}

/-- **Signs can be chosen** for the composites of moves so that they form a transitive system. -/
theorem exists_isSignedSystem (s : X.SpinClass) :
    ∃ Φ : ∀ p q : CanonicalPair s, p.group ≃ₗ[ℤ[X]] q.group, IsSignedSystem Φ :=
  exists_isSignedSystem_of_forall
    (fun p q => exists_isMoveComposite_of_isInCanonicalClass hasAbsoluteClass p.2 q.2)
    fun p _ => eq_refl_or_eq_neg_of_mem_reached p.2

namespace IsSignedSystem

variable {Φ Φ' : ∀ p q : CanonicalPair s, p.group ≃ₗ[ℤ[X]] q.group} (h : IsSignedSystem Φ)
include h

/-- **Every composite of moves** is in the system, or its negative is. -/
theorem eq_or_eq_trans_neg {p q : CanonicalPair s} {F : p.group ≃ₗ[ℤ[X]] q.group}
    (hF : p.IsComposite q F) : F = Φ p q ∨ F = (Φ p q).trans (.neg _) := by
  rcases subsingleton_or_nontrivial q.group with h0 | h0
  · exact .inl (LinearEquiv.ext fun _ => Subsingleton.elim _ _)
  refine (eq_refl_or_eq_neg_of_mem_reached q.2 ((h.isComposite q p h0).trans hF)).imp
    (fun e => ?_) fun e => ?_ <;>
  · refine LinearEquiv.ext fun x => ?_
    have := LinearEquiv.congr_fun e (Φ p q x)
    have h1 : Φ q p (Φ p q x) = x := (LinearEquiv.congr_fun (h.1.2 p q p) x).trans
      (LinearEquiv.congr_fun (h.1.1 p) x)
    simpa [h1] using this

/-- **The limit is the group of the system modulo signs**. -/
theorem exists_equiv :
    ∃ e : MulAction.orbitRel.Quotient ℤˣ (compatibleFamilies Φ) ≃ SignedFloerLimit X s,
      ∀ (a : compatibleFamilies Φ) (p : CanonicalPair s), e ⟦a⟧ = of p.1.1 p.1.2 (a.1 p) := by
  obtain ⟨n₀, o₀, h₀⟩ := RefinedNotions.exists_isCanonicalOrientation X .hat s
  exact h.exists_equiv_of_forall (p₀ := ⟨⟨n₀, o₀⟩, isInCanonicalClass h₀⟩) fun _ _ =>
    of_eq_of_iff_of_mem_reached (isInCanonicalClass h₀)

/-- **Other choices of the signs** give the same group, by an isomorphism that keeps the member of a
family at each pair up to a sign of the pair. -/
theorem exists_linearEquiv (h' : IsSignedSystem Φ') :
    ∃ e : compatibleFamilies Φ ≃ₗ[ℤ[X]] compatibleFamilies Φ',
      ∀ p : CanonicalPair s, (∀ a, (e a).1 p = a.1 p) ∨ ∀ a, (e a).1 p = -a.1 p :=
  exists_equiv_compatibleFamilies h.1 h'.1 fun p q => by
    rcases subsingleton_or_nontrivial p.group with h0 | h0
    · have := (Φ p q).symm.toEquiv.subsingleton
      exact .inl (LinearEquiv.ext fun _ => Subsingleton.elim _ _)
    · exact h.eq_or_eq_trans_neg (h'.isComposite p q h0)

end IsSignedSystem

end StatementNotions.SignedFloerLimit
