/-
The combinatorial integral of a link diagram is the same for all associators.
-/
import Canon.Lemmas.StandardForms.AssociatorIndependence.Bead
import Canon.Lemmas.StandardForms.AssociatorIndependence.Conjugation
import Canon.Lemmas.StandardForms.AssociatorIndependence.Reading
import Canon.Lemmas.StatementNotions.Kontsevich.TangleClosure
import Canon.Lemmas.StrandChord.TwistInduction

/-!
# The combinatorial integral and the choice of an associator

Two associators differ by the twist by a symmetric element on two strands, and the integrals of a
parenthesised tangle for the two are conjugate by elements of its outer words.  A link diagram has
empty outer words, so its integral is the same for all associators.  Nothing but the axioms of an
associator is used; in particular it need not be group-like.

## Main results

* `StatementNotions.CombinatorialKontsevich.combinatorialIntegral_eq`
-/

namespace StatementNotions.CombinatorialKontsevich

open StrandChord Kontsevich StandardForms.AssociatorIndependence

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ Φ' : CompletedChordAlgebra R (Fin 3)}

/-- The integral of a tangle diagram without end points is the same for all associators. -/
theorem tangleIntegral_eq (hΦ : IsAssociator R Φ) (hΦ' : IsAssociator R Φ') {c : ℕ}
    (T : TangleDiagram 1 1 0 c) : T.integral Φ' = T.integral Φ := by
  obtain ⟨F, hsym, h₀, h₁, rfl⟩ := exists_symmetric_twist R hΦ hΦ'
  obtain ⟨g, -, hg₁, hg₂⟩ := exists_bead F hsym h₀
  let P : Bundle R := ⟨F, g, hsym, h₀, h₁, hg₁, hg₂⟩
  let φ : (CompletedChordAlgebra R (Fin 3))ˣ := ⟨Φ, _, hΦ.mul_permute, hΦ.permute_mul⟩
  have h := T.integral_twisted P φ fun w hw =>
    (mk_glue_eq_of_isRotated Subtype.val_injective T.nodup_walk T.mem_walk_componentAt hw.arc
      hw.circle T.turnAt).symm
  rw [P.val_twisted, P.wordUnit_one, inv_one, Units.val_one] at h
  refine h.trans ?_
  show T.stackTop 1 (T.stackBottom 1 (T.glueClass T.walk _)) = T.glueClass T.walk _
  rw [T.stackBottom_glueClass (ρ := fun _ => none) fun _ p => p.elim0,
    T.stackTop_glueClass (ρ := fun _ => none) fun _ p => p.elim0, map_one, one_mul, mul_one]

/-- **The combinatorial integral of a link diagram is the same for all associators.** -/
theorem combinatorialIntegral_eq (hΦ : IsAssociator R Φ) (hΦ' : IsAssociator R Φ') {k : ℕ}
    (D : ParenthesizedDiagram k) : D.combinatorialIntegral Φ = D.combinatorialIntegral Φ' := by
  obtain ⟨T, hs, hw⟩ := exists_tangleDiagram D
  rw [← toCircles_integral D T hs hw, ← toCircles_integral D T hs hw, tangleIntegral_eq hΦ hΦ' T]

end StatementNotions.CombinatorialKontsevich
