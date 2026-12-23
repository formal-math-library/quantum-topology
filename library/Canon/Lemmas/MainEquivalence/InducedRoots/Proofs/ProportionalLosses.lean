import Canon.Lemmas.MainEquivalence.ChainPoles.Proofs.LostWeights
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.TurnDegrees

/-!
# Degrees that are lost along proportional characters

If powers of two characters of a group agree, a chain of bundles over a field loses proportional
degrees along them.

## Main results

* `MainEquivalence.hasFibreDegree_groupLikeHom_pow`: the degrees for powers of a character.
* `MainEquivalence.losesDegree_of_pow_eq`: the statement.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  SatakeTheory.MainEquivalence SatakeTheory.Tori
open scoped TensorProduct

namespace MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- The degree of the line of a power of a character. -/
theorem hasFibreDegree_groupLikeHom_pow {S : Over (Spec (CommRingCat.of k))}
    (Q : SchemeTorsor (hopfGroup k H) (MonoidalCategory.tensorObj X S)) {g : GroupLike k H} {d : ℤ}
    (h : HasFibreDegree (characterTorsor (groupLikeHom g) Q).characterLine d) (n : ℕ) :
    HasFibreDegree (characterTorsor (groupLikeHom (g ^ n)) Q).characterLine (n * d) := by
  induction n with
  | zero => simpa using hasFibreDegree_groupLikeHom_one Q
  | succ n ih =>
    have h' := hasFibreDegree_groupLikeHom_mul Q ih h
    rw [← pow_succ] at h'
    rwa [Nat.cast_succ, add_one_mul]

variable {L : StackLine (bunStack X (hopfGroup k H))} {n s : ℕ} {e : Fin (n + 1) → Fin s}
  {W W' : FDComod.{u, u} k H} (hW₁ : Module.finrank k W = 1) {g g' : GroupLike k H}
  (hW : ∀ w : W, W.coact w = w ⊗ₜ[k] (g : H)) (hW₁' : Module.finrank k W' = 1)
  (hW' : ∀ w : W', W'.coact w = w ⊗ₜ[k] (g' : H)) {z : (labelsActionFibre L e).obj}
  (hz : IsField ((labelsActionFibre L e).p.obj z))

include hW₁ hW hW₁' hW' hz

/-- **A chain over a field loses proportional degrees** along proportional characters. -/
theorem losesDegree_of_pow_eq {a b : ℕ} (ha : a ≠ 0) (hg : g ^ a = g' ^ b) {d d' : ℤ}
    (hd : a * d = b * d') (h : losesDegree L e W' d' z) : losesDegree L e W d z := by
  have key {E : BunPoint X (hopfGroup k H)} (hE : IsField E.algebra) : ∃ q q' : ℤ,
      HasFibreDegree (E.torsor.associatedBundle W) q ∧
        HasFibreDegree (E.torsor.associatedBundle W') q' ∧ a * q = b * q' := by
    have := hE.isDomain
    obtain ⟨q, hq⟩ := exists_hasFibreDegree_of_isDomain (R := E.algebra)
      (characterTorsor (groupLikeHom g) E.torsor).isInvertible_characterLine
    obtain ⟨q', hq'⟩ := exists_hasFibreDegree_of_isDomain (R := E.algebra)
      (characterTorsor (groupLikeHom g') E.torsor).isInvertible_characterLine
    obtain ⟨i⟩ := nonempty_characterLine_iso_of_coact E.torsor hW₁ hW
    obtain ⟨i'⟩ := nonempty_characterLine_iso_of_coact E.torsor hW₁' hW'
    refine ⟨q, q', hq.of_iso i, hq'.of_iso i', ?_⟩
    exact HasFibreDegree.eq (SchemeTorsor.isInvertible_characterLine _)
      (⊥ : PrimeSpectrum E.algebra) (hg ▸ hasFibreDegree_groupLikeHom_pow E.torsor hq a)
        (hasFibreDegree_groupLikeHom_pow E.torsor hq' b)
  obtain ⟨q₁, q₁', h₁, h₁', e₁⟩ := key (E := ((labelsFirst L _).obj z).fst.point) hz
  obtain ⟨q₂, q₂', h₂, h₂', e₂⟩ := key (E := ((labelsLast L _).obj z).fst.point) hz
  have h₃ := (losesDegree_iff hW₁' hz h₂' h₁').1 h
  refine (losesDegree_iff hW₁ hz h₂ h₁).2
    (mul_left_cancel₀ (Nat.cast_ne_zero.2 ha : (a : ℤ) ≠ 0) ?_)
  rw [e₁, h₃, mul_add, mul_add, e₂, hd]

end MainEquivalence

end
