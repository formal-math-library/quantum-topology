import Canon.Other.Proofs.Lemmas.FiniteType.SingularBraiding.Marking
import Canon.Other.Proofs.Lemmas.FiniteType.SingularBraiding.Word

/-!
# The resolutions of a singular knot on one braid word
-/

noncomputable section

namespace Canon

/-- A singular knot has a braid word, some letters named by double points, whose closure after
switching the letters named by the double points of negative sign is the resolution. -/
theorem SingularKnot.exists_switchedWord (S : SingularKnot) :
    ∃ (n : ℕ) (l : List (Fin (n - 1) × Option S.doublePoints × Bool)),
      ∀ (ε : S.doublePoints → ℤˣ) (k : KnotType), S.IsResolution ε k → ∃ K : Knot, K.type = k ∧
        (BraidGroup.ofWord
          (switchedWord l (Finset.univ.filter fun p => ε p = -1))).IsClosure K.1 := by
  classical
  obtain ⟨L, hL, hc, z, a, b, hz, -, hab, hpos, hinj, hres⟩ := S.exists_marking
  obtain ⟨n, w, -, c, -, -, -, hinjc, -, -, h⟩ :=
    SingularBraiding.exists_markedWord_of_marking L hL hc z hz a b hab hpos hinj one_pos
  refine ⟨n, List.ofFn fun i => ((w.get i).1,
    if h : ∃ p, c p = i then some h.choose else none, (w.get i).2), fun ε k hk => ?_⟩
  obtain ⟨f, hf, hp, hsep, K, hmk, hrest, hiso, hcl⟩ := h (Finset.univ.filter fun p => ε p = -1)
  refine ⟨K, hres ε k hk f hf hp hsep (fun p => (hmk p).trans ?_) hrest K hiso, ?_⟩
  · rcases Int.units_eq_one_or (ε p) with e | e <;> simp [e]
  suffices h : w.flipAt ((Finset.univ.filter fun p => ε p = -1).image c) = switchedWord
      (List.ofFn fun i => ((w.get i).1,
        if h : ∃ p, c p = i then some h.choose else none, (w.get i).2))
      (Finset.univ.filter fun p => ε p = -1) by
    exact h ▸ hcl
  rw [switchedWord, BraidWord.flipAt, List.map_ofFn]
  refine congrArg List.ofFn (funext fun i => Prod.ext rfl ?_)
  simp only [Function.comp]
  congr 1
  by_cases hi : ∃ p, c p = i
  · rw [dif_pos hi]
    conv_lhs => rw [← hi.choose_spec]
    simp [hinjc.eq_iff]
  · rw [dif_neg hi, Option.elim_none, decide_eq_false_iff_not, Finset.mem_image]
    exact fun ⟨p, _, e⟩ => hi ⟨p, e⟩

end Canon

end
