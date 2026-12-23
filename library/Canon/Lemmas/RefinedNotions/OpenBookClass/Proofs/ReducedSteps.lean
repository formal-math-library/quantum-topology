/-
Moves over the integers reduce to moves modulo two, and the classes of generators with them.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.ReducedTriangles
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.StripMoves
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.UnchangedMoves
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.SignedClasses
import Canon.Lemmas.StatementNotions.SignedFloerLimit.Proofs.AbsoluteSystems
import Canon.Lemmas.StatementNotions.SignedStepMap.Parity

/-!
# Moves over the integers reduce to moves

The isomorphism over the integers of every move reduces to a composite of maps of moves over the
field with two elements. So generators that have the same classes over the integers have the same
class modulo two. Systems of orientations with the absolute signs are joined by an isomorphism over
the integers that keeps the elements up to sign and reduces to one that keeps the elements.

## Main results

* `RefinedNotions.OpenBookClass.reducesToMoves_of_isSignedStepMap`: all moves.
* `RefinedNotions.OpenBookClass.floerLimit_eq_of_keepsClasses`: generators with the same classes.
* `RefinedNotions.OpenBookClass.exists_companion`: systems with the absolute signs.
-/

open FloerAnalysis HeegaardFloer StatementNotions StatementNotions.SignedFloerLimit
open RefinedNotions.SignedNaturality StatementNotions.StepParity
open FurtherProofs.ContactClass hiding integralGroup
open FurtherProofs.OpenBook (ShiftsParts)
open scoped Manifold ContDiff Polynomial

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {X : BasedThreeManifold} {s : X.SpinClass}

/-- The class of a generator over the integers reduces to its class modulo two. -/
theorem isModTwoReduction_of_isGeneratorClass {G : Type*} {c : G → G → ℤ → ℤ}
    {c₂ : G → G → ℤ → ZMod 2} {x : G} {a : levelHomology c Flavour.hat.levels}
    {g : levelHomology c₂ Flavour.hat.levels} (ha : IsGeneratorClass x a)
    (hg : IsGeneratorClass x g) : IsModTwoReduction a g := by
  obtain ⟨hx, rfl⟩ := ha
  obtain ⟨hx', rfl⟩ := hg
  exact ⟨⟨_, hx⟩, ⟨_, hx'⟩, rfl, by simp, rfl⟩

/-- The class of a generator whose class over the integers is zero. -/
theorem eq_zero_of_isGeneratorClass {n : FloerVertex X .hat s} {o : n.diagram.Orientations}
    {x : n.diagram.spinGenerators s} {a : integralGroup n o} {g : n.floerGroup}
    (ha : IsGeneratorClass x a) (hg : IsGeneratorClass x g) (h0 : a = 0) : g = 0 :=
  (FloerTheory.ContactClass.existsUnique_reducesModTwo_vertex n o 0).unique
    (h0 ▸ isModTwoReduction_of_isGeneratorClass ha hg) ⟨0, 0, rfl, by simp, rfl⟩

/-- The isomorphisms that keep the elements up to sign and the parity and reduce to moves form a
groupoid. -/
theorem isGroupoid_companions : IsGroupoid
    (A := fun p : (n : FloerVertex X .hat s) × n.diagram.Orientations => integralGroup p.1 p.2)
    fun i j e => (∀ c, of j.1 j.2 (e c) = of i.1 i.2 c) ∧ KeepsParts e.toLinearMap ∧
      ReducesToMoves e where
  refl i := ⟨fun _ => rfl, ShiftsParts.id fun _ _ => rfl, .refl i.2⟩
  symm {_ _ e} h := ⟨fun c => (h.1 _).symm.trans (congrArg _ (e.apply_symm_apply c)),
    ShiftsParts.symm h.2.1, h.2.2.symm⟩
  trans h h' := ⟨fun _ => (h'.1 _).trans (h.1 _), ShiftsParts.comp h'.2.1 h.2.1, h.2.2.trans h'.2.2⟩

/-- **Changes of the analytic choices** reduce to moves. -/
theorem reducesToMoves_of_isSignedPerturbation {n n' : FloerVertex X .hat s}
    {o : n.diagram.Orientations} {o' : n'.diagram.Orientations}
    {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'} (h : IsSignedPerturbation o o' e) :
    ReducesToMoves e := by
  induction h with
  | count _ e he => exact reducesToMoves_of_isSignedStripCount e he
  | @unchanged E K h small hw hE hK hw' hE' hK' o o' _ e he =>
    obtain ⟨F, V, hV, hrep, hc⟩ := small
    obtain ⟨m, hm, hi⟩ := exists_isMovesMap_of_areJoinedBySmallChanges
      (n := ⟨E 0, K 0, hw, hE, hK⟩) (n' := ⟨E 1, K 1, hw', hE', hK'⟩)
      ⟨E, K, h, F, V, hV, hrep, rfl, rfl, hc⟩ (hc.1 1 ⟨zero_le_one, le_rfl⟩).1
    exact ⟨m, hm, fun _ _ hg => isModTwoReduction_of_isInducedBySignedRelation he hi hg⟩
  | trans _ _ _ _ ih ih' => exact ih.trans ih'

/-- **All moves over the integers reduce to moves** modulo two. -/
theorem reducesToMoves_of_isSignedStepMap {n n' : FloerVertex X .hat s}
    {o : n.diagram.Orientations} {o' : n'.diagram.Orientations}
    {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'} (h : IsSignedStepMap n n' o o' e) :
    ReducesToMoves e := by
  induction h with
  | signs ε hε e he => exact reducesToMoves_of_signs he
  | diffeomorphism d hd h hh Φ hΦ ho e he => exact reducesToMoves_of_diffeomorphism hd hh he
  | perturbation e he => exact reducesToMoves_of_isSignedPerturbation he
  | upper σ e he => exact reducesToMoves_of_isSignedUpperMap σ he
  | lower σ e he => exact reducesToMoves_of_isSignedLowerMap σ he
  | stabilisation K hs hK ε J' stretched long m hm c hc e he =>
    exact reducesToMoves_of_stabilisation hs hK stretched long hm hc he
  | symm e _ ih => exact ih.symm

/-- **Elements that are the same** correspond under an isomorphism that reduces to moves, or both
count as zero. -/
theorem exists_reducesToMoves_or_of_eq {n n' : FloerVertex X .hat s} {o : n.diagram.Orientations}
    {o' : n'.diagram.Orientations} {a : integralGroup n o} {a' : integralGroup n' o'}
    (h : of n o a = of n' o' a') :
    (∃ e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o', ReducesToMoves e ∧ e a = a') ∨
      (IsInCanonicalClass n o → a = 0) ∧ (IsInCanonicalClass n' o' → a' = 0) :=
  exists_or_of_eq (q := fun _ _ e => ReducesToMoves e)
    ⟨fun i => .refl i.2, ReducesToMoves.symm, ReducesToMoves.trans⟩
    reducesToMoves_of_isSignedStepMap h

/-- A generator whose classes over the integers are classes of another one has the class of this
modulo two, or its class is zero. -/
theorem floerLimit_eq_or_eq_zero {n n' : FloerVertex X .hat s} {x : n.diagram.spinGenerators s}
    {x' : n'.diagram.spinGenerators s} (h : signedClasses n x ⊆ signedClasses n' x')
    (hx : ∀ o : n.diagram.Orientations, ∃ a : integralGroup n o, IsGeneratorClass x a)
    {g : n.floerGroup} {g' : n'.floerGroup} (hg : IsGeneratorClass x g)
    (hg' : IsGeneratorClass x' g') : FloerLimit.of n g = FloerLimit.of n' g' ∨ g = 0 := by
  obtain ⟨o, ho⟩ := exists_isInCanonicalClass n
  obtain ⟨a, ha⟩ := hx o
  by_cases h0 : a = 0
  · exact .inr (eq_zero_of_isGeneratorClass ha hg h0)
  obtain ⟨o', a', ha', he⟩ := h ⟨o, a, ha, rfl⟩
  rcases exists_reducesToMoves_or_of_eq he with ⟨e, ⟨m, hm, hr⟩, rfl⟩ | ⟨h1, -⟩
  · have h1 := (FloerTheory.ContactClass.existsUnique_reducesModTwo_vertex n' o' (e a)).unique
      (hr a g (isModTwoReduction_of_isGeneratorClass ha hg))
      (isModTwoReduction_of_isGeneratorClass ha' hg')
    exact .inl ((hm.floerLimit_of_apply g).symm.trans (congrArg _ h1))
  · exact absurd (h1 ho) h0

/-- **Generators with the same classes** over the integers have the same class modulo two. -/
theorem floerLimit_eq_of_keepsClasses {n n' : FloerVertex X .hat s} {x : n.diagram.Generator}
    {x' : n'.diagram.Generator} (h : KeepsClasses n x n' x') (hx : x ∈ n.diagram.spinGenerators s)
    (hx' : x' ∈ n'.diagram.spinGenerators s)
    (hc : ∀ o : n.diagram.Orientations, ∃ a : integralGroup n o,
      IsGeneratorClass (⟨x, hx⟩ : n.diagram.spinGenerators s) a)
    (hc' : ∀ o : n'.diagram.Orientations, ∃ a : integralGroup n' o,
      IsGeneratorClass (⟨x', hx'⟩ : n'.diagram.spinGenerators s) a)
    {g : n.floerGroup} {g' : n'.floerGroup}
    (hg : IsGeneratorClass (⟨x, hx⟩ : n.diagram.spinGenerators s) g)
    (hg' : IsGeneratorClass (⟨x', hx'⟩ : n'.diagram.spinGenerators s) g') :
    FloerLimit.of n g = FloerLimit.of n' g' := by
  obtain ⟨_, h⟩ := h hx
  rcases floerLimit_eq_or_eq_zero h.subset hc hg hg' with h1 | rfl
  · exact h1
  rcases floerLimit_eq_or_eq_zero h.superset hc' hg' hg with h1 | rfl
  · exact h1.symm
  · exact (map_zero (FloerLimit.of n)).trans (map_zero (FloerLimit.of n')).symm

/-- **Systems with the absolute signs are joined by moves**: an isomorphism of the groups over the
integers keeps the elements up to sign and the parity, and it reduces to an isomorphism modulo two
that keeps the elements. -/
theorem exists_companion (H : HasAbsoluteClass s) {n n' : FloerVertex X .hat s}
    {o : n.diagram.Orientations} {o' : n'.diagram.Orientations}
    (h0 : Nontrivial (integralGroup n o)) (h : IsAbsoluteFor s o) (h' : IsAbsoluteFor s o') :
    ∃ e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o', (∀ c, of n' o' (e c) = of n o c) ∧
      KeepsParts e.toLinearMap ∧ ∃ m : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup,
        (∀ x, FloerLimit.of n' (m x) = FloerLimit.of n x) ∧
          ∀ a g, IsModTwoReduction a g → IsModTwoReduction (e a) (m g) := by
  obtain ⟨e, he⟩ :=
    exists_isMoveComposite_of_isAbsoluteFor (fun _ => H) (fun _ => h) (fun _ => h') h0
  obtain ⟨hof, hk, m, hm, hr⟩ := he.mem isGroupoid_companions fun h =>
    ⟨fun _ => of_apply h, keepsParts_of_isSignedStepMap h, reducesToMoves_of_isSignedStepMap h⟩
  exact ⟨e, hof, hk, m, hm.floerLimit_of_apply, hr⟩

end RefinedNotions.OpenBookClass

end
