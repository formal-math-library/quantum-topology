/-
Composites of the steps of the Floer groups over the integers, when some diagram is small.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.GroupSteps
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.JoinedMarks
import Canon.Lemmas.StatementNotions.StepMap.PointDiagram

/-!
# Manifolds with small diagrams

A hat complex over the integers with at most one generator has homology zero or `ℤ`, whose
automorphisms are the identity and its negative.  Moves join all diagrams of a based manifold, so
when one of them has at most one generator the Floer groups of all have no other automorphisms.
This is so when some diagram has genus zero.  All other groups are read in a theory of bends.

## Main results

* `RefinedNotions.SignedNaturality.eq_refl_or_eq_neg`: groups with few automorphisms.
* `RefinedNotions.SignedNaturality.exists_isGroupoid`: composites of steps up to sign.
-/

noncomputable section

open FloerAnalysis HeegaardFloer FurtherProofs.FloerNaturality StatementNotions
open StatementNotions.SignedFloerLimit
open FurtherProofs.ContactClass hiding integralGroup
open scoped Polynomial

namespace RefinedNotions.SignedNaturality

/-- **With at most one generator** the homology of a hat complex over the integers has no
automorphisms but the identity and its negative. -/
theorem eq_refl_or_eq_neg_of_subsingleton {G : Type*} (hG : Subsingleton G) {c : G → G → ℤ → ℤ}
    (F : levelHomology c Flavour.hat.levels ≃ₗ[ℤ[X]] levelHomology c Flavour.hat.levels) :
    F = .refl _ _ ∨ F = .neg _ := by
  have hv (x : G) (v : G × Flavour.hat.levels →₀ ℤ) : ∃ k : ℤ, v = k • hatChain x :=
    exists_eq_smul_hatChain (T := {x}) (fun p _ => Subsingleton.elim p.1 x) subset_rfl
  by_cases h0 : ∃ x : G, levelDifferential c Flavour.hat.levels (hatChain x) = 0
  · obtain ⟨x, hx⟩ := h0
    obtain ⟨a, ha⟩ := exists_hasClass hx
    have hs : Spans c Set.univ (hatChain x) :=
      (Set.eq_univ_of_forall fun y => Subsingleton.elim y x : {x} = Set.univ) ▸ spans_hatChain hx
    have key (h : levelHomology c Flavour.hat.levels) : ∃ k : ℤ, h = Polynomial.C k • a := by
      obtain ⟨v, h⟩ := exists_hasClass_of h
      obtain ⟨k, rfl⟩ := hv x v
      exact ⟨k, h.unique (ha.smul k)⟩
    refine ((restrictsTo_univ (ι := Unit) F).eq_or_eq_neg (i := ()) hs hs ha ha).imp
      (fun h => LinearEquiv.ext fun y => ?_) fun h => LinearEquiv.ext fun y => ?_
    all_goals
      obtain ⟨k, rfl⟩ := key y
      simp [h]
  · have key (h : levelHomology c Flavour.hat.levels) : h = 0 := by
      obtain ⟨v, h⟩ := exists_hasClass_of h
      obtain rfl : v = 0 := by
        by_contra hv0
        obtain ⟨p, -⟩ := Finsupp.ne_iff.1 hv0
        obtain ⟨k, rfl⟩ := hv p.1 v
        have h1 := h.cycle
        rw [map_smul] at h1
        exact h0 ⟨p.1, (smul_eq_zero.1 h1).resolve_left fun hk => hv0 (by rw [hk, zero_smul])⟩
      exact h.unique hasClass_zero
    exact .inl (LinearEquiv.ext fun y => (key _).trans (key _).symm)

variable {X : BasedThreeManifold} {s : X.SpinClass}

/-- **Automorphisms of the Floer groups** of a based manifold, when one of its diagrams has at most
one generator, are the identity and its negative. -/
theorem eq_refl_or_eq_neg {n₀ n : FloerVertex X .hat s}
    (h₀ : Subsingleton (n₀.diagram.spinGenerators s)) {o : n.diagram.Orientations}
    (F : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n o) : F = .refl _ _ ∨ F = .neg _ := by
  obtain ⟨o', e, -⟩ :=
    (joinsWindows_of_isEmpty (κ := Empty) (fun _ => Set.univ) (fun _ => Set.univ) n n₀).1 o
  have key (x) : e (F x) = ((e.symm.trans F).trans e) (e x) :=
    congrArg (fun y => e (F y)) (e.symm_apply_apply x).symm
  exact (eq_refl_or_eq_neg_of_subsingleton h₀ ((e.symm.trans F).trans e)).imp
    (fun h => LinearEquiv.ext fun x => e.injective ((key x).trans (LinearEquiv.congr_fun h (e x))))
    fun h => LinearEquiv.ext fun x => e.injective
      ((key x).trans ((LinearEquiv.congr_fun h (e x)).trans (map_neg e x).symm))

/-- **Composites of steps up to sign**: some groupoid of isomorphisms between the Floer groups over
the integers contains those of all steps, and from a group for a system with the absolute signs to
itself only the identity and its negative.  Nothing is asked of trivial groups. -/
theorem exists_isGroupoid {M : ModelTheory signedPairs SignedGroup.{0}}
    (hM : M.toBendTheory.TowersAgree)
    (G : (∀ n : FloerVertex X .hat s, 0 < n.diagram.genus) → GroupReading s M)
    (hstep : (∀ n : FloerVertex X .hat s, 0 < n.diagram.genus) →
      ∀ {n n' : FloerVertex X .hat s} {o : n.diagram.Orientations}
        {o' : n'.diagram.Orientations} {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'},
        Nontrivial (integralGroup n o) → IsSignedStepMap n n' o o' e →
          (IsAbsoluteFor s o ↔ IsAbsoluteFor s o')) :
    ∃ q : ∀ i j : (n : FloerVertex X .hat s) × n.diagram.Orientations,
      (integralGroup i.1 i.2 ≃ₗ[ℤ[X]] integralGroup j.1 j.2) → Prop, IsGroupoid q ∧
        (∀ {i j F}, IsSignedStepMap i.1 j.1 i.2 j.2 F → q i j F) ∧
          ∀ {i F}, (Nontrivial (integralGroup i.1 i.2) → IsAbsoluteFor s i.2) → q i i F →
            F = .refl _ _ ∨ F = .neg _ := by
  by_cases h : ∃ n : FloerVertex X .hat s, Subsingleton (n.diagram.spinGenerators s)
  · obtain ⟨n, h⟩ := h
    exact ⟨fun _ _ _ => True, ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩,
      fun _ => trivial, fun _ _ => eq_refl_or_eq_neg h _⟩
  · have hpos (n : FloerVertex X .hat s) : 0 < n.diagram.genus :=
      Nat.pos_of_ne_zero fun h0 => h ⟨n, subsingleton_spinGenerators h0⟩
    refine (G hpos).exists_isGroupoid (fun n => ?_) hM hpos (hstep hpos)
    by_contra h0
    exact h ⟨n, ((Set.not_nonempty_iff_eq_empty.1 h0).symm ▸ Set.subsingleton_empty).coe_sort⟩

end RefinedNotions.SignedNaturality
