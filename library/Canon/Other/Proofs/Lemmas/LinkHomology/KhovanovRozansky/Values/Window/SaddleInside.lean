import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.SaddleStepColumn
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Absorb.PairNull
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Events.Morse

/-!
# The inside of a saddle is two pairs of exchanged arcs

Where inside a replacement are crossingless codes without circles that join four ends in two
ways, inside the first diagram are two arcs, and inside the second the two that exchange their
heads.

## Main results

* `LinkHomology.KhovanovRozansky.hasGenerator_of_exchange`;
* `LinkHomology.KhovanovRozansky.InnerTangle.exists_hasPair`;
* `LinkHomology.KhovanovRozansky.InnerTangle.exists_hasPair_of_exchange`.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

variable {b₀ : ℕ} {U U' : VirtualTangleDiagram b₀} [IsEmpty (Fin U.numCrossings)]
  [IsEmpty (Fin U'.numCrossings)] {n : ℕ}

/-- Two codes that join four ends in two ways have a generator in both directions. -/
lemma hasGenerator_of_exchange (hn : 1 ≤ n) (hin : U'.isInward = U.isInward) {i : Fin b₀}
    (hne : U'.stateOtherEnd ∅ i ≠ U.stateOtherEnd ∅ i)
    (hcover : ∀ x, x = i ∨ x = U.stateOtherEnd ∅ i ∨ x = U'.stateOtherEnd ∅ i ∨
      x = U.stateOtherEnd ∅ (U'.stateOtherEnd ∅ i)) :
    HasGenerator n U U' (U.numFreeCircles + U'.numFreeCircles - 1) ∧
      HasGenerator n U' U (U'.numFreeCircles + U.numFreeCircles - 1) := by
  simp only [stateOtherEnd_eq_boundaryPartner] at hne hcover
  refine ⟨hasGenerator_of_saddle hn hin (boundaryPartner_ne U' i) hne rfl
      fun x a b c d => absurd (hcover x) (by simp [a, b, c, d]),
    hasGenerator_of_saddle hn hin.symm (boundaryPartner_ne U i) hne.symm rfl
      fun x a b c d => ?_⟩
  -- the last of the four ends in either order
  have e : boundaryPartner U (boundaryPartner U' i) = boundaryPartner U' (boundaryPartner U i) := by
    rcases hcover (boundaryPartner U' (boundaryPartner U i)) with h | h | h | h
    · exact absurd (by rw [← boundaryPartner_partner U' (boundaryPartner U i), h]) hne
    · exact absurd h (boundaryPartner_ne U' _)
    · exact absurd (boundaryPartner_injective U' h) (boundaryPartner_ne U i)
    · exact h.symm
  exact absurd (hcover x) (by simp [a, b, c, d, e])

namespace InnerTangle

variable {D D' : LinkDiagram} {b : ℕ} {T T' : VirtualTangleDiagram b}
  {L : DiagramMatching D D'}

/-- A crossingless code of two edges puts two arcs inside. -/
theorem exists_hasPair (I : InnerTangle L (Marking.minimal T) (Marking.minimal T'))
    [IsEmpty (Fin T.numCrossings)] (hf : T.numFreeCircles = 0) {o : Fin 4 → Fin b}
    (hinj : Function.Injective o) (h₃ : T.isInward (o 3) = true) (h₁ : T.isInward (o 1) = true)
    (e₀ : boundaryPartner T (o 3) = o 0) (e₂ : boundaryPartner T (o 1) = o 2)
    (hcover : ∀ q, ∃ i, q = o i) :
    ∃ j, L.HasPair j (fun i => I.source.mark (.inr (o i))) := by
  have : IsEmpty (Fin T.numFreeCircles) := by rw [hf]; infer_instance
  have := isEmpty_minimal_internalMark T
  obtain ⟨e, he⟩ := Marking.exists_minimal_endArcs T hf
  let s : ∀ q, T.isInward q = true → {p : Fin b // isSource T (.inr p) = true ∧
      (T.edge (.inr p)).isRight} := fun q hq => ⟨q, hq, by rw [edge_inr]; rfl⟩
  have hget : ∀ q hq, L.marking.arcs.get (I.source.arc (e (s q hq))) =
      (X (I.source.mark (.inr (boundaryPartner T q))), X (I.source.mark (.inr q))) := fun q hq => by
    obtain ⟨q', hq', hget⟩ := he (s q hq)
    obtain rfl : boundaryPartner T q = q' := Sum.inr_injective ((edge_inr T q).symm.trans hq')
    rw [I.source.arcs_get_arc, hget]
    exact Prod.ext (I.source.eval_C_X _) (I.source.eval_C_X _)
  refine ⟨![I.source.arc (e (s (o 3) h₃)), I.source.arc (e (s (o 1) h₁))],
    fun c hc => ?_, fun m hm => ?_, fun r => ?_,
    fun i i' h => hinj (Sum.inr_injective (I.source.mark.injective h)), ?_, ?_⟩
  · obtain ⟨z, -⟩ := (I.crossings_eq_none_iff c).1 hc
    exact isEmptyElim z
  · obtain ⟨z, -⟩ := (I.marks_eq_none_iff m).1 hm
    exact isEmptyElim z
  · rw [I.arcs_eq_none_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨k, rfl⟩
      obtain ⟨⟨p, hp, hp'⟩, rfl⟩ := e.surjective k
      obtain ⟨i, rfl⟩ := hcover p
      have hp : T.isInward (o i) = true := hp
      fin_cases i
      · have := isInward_boundaryPartner T (o 3)
        rw [e₀, h₃] at this
        exact absurd (hp.symm.trans this) (by decide)
      · exact .inr rfl
      · have := isInward_boundaryPartner T (o 1)
        rw [e₂, h₁] at this
        exact absurd (hp.symm.trans this) (by decide)
      · exact .inl rfl
    · rintro (rfl | rfl) <;> exact ⟨_, rfl⟩
  · show L.marking.arcs.get (I.source.arc _) = _
    rw [hget _ h₃, e₀]
  · show L.marking.arcs.get (I.source.arc _) = _
    rw [hget _ h₁, e₂]

/-- Crossingless codes that join four ends in two ways put inside two arcs before and two after,
with exchanged heads. -/
theorem exists_hasPair_of_exchange (I : InnerTangle L (Marking.minimal T) (Marking.minimal T'))
    [IsEmpty (Fin T.numCrossings)] [IsEmpty (Fin T'.numCrossings)] (hf : T.numFreeCircles = 0)
    (hf' : T'.numFreeCircles = 0) (hin : T'.isInward = T.isInward) {i : Fin b}
    (hne : T'.stateOtherEnd ∅ i ≠ T.stateOtherEnd ∅ i)
    (hcover : ∀ x, x = i ∨ x = T.stateOtherEnd ∅ i ∨ x = T'.stateOtherEnd ∅ i ∨
      x = T.stateOtherEnd ∅ (T'.stateOtherEnd ∅ i)) :
    ∃ (o : Fin 4 → Fin b) (j : Fin 2 → Fin L.marking.arcs.length)
      (j' : Fin 2 → Fin L.marking'.arcs.length),
      L.HasPair j (fun k => I.source.mark (.inr (o k))) ∧
      L.symm.HasPair j' (fun k => I.target.mark (.inr (o (Equiv.swap 1 3 k)))) ∧
      ∀ k, I.target.mark (.inr (o k)) ∈ L.marks (I.source.mark (.inr (o k))) := by
  simp only [stateOtherEnd_eq_boundaryPartner] at hne hcover
  have hPP := boundaryPartner_partner T
  have hPP' := boundaryPartner_partner T'
  have hin' := isInward_boundaryPartner T
  have hin'' : ∀ q, T.isInward (boundaryPartner T' q) = !T.isInward q := fun q =>
    hin ▸ isInward_boundaryPartner T' q
  have hdiff : ∀ q, boundaryPartner T' q ≠ boundaryPartner T q := by
    intro q h
    rcases hcover q with rfl | rfl | rfl | rfl
    · exact hne h
    · rw [hPP] at h
      exact hne (by simpa [hPP'] using (congrArg (boundaryPartner T') h).symm)
    · rw [hPP'] at h
      exact hne (by simpa [hPP] using (congrArg (boundaryPartner T) h).symm)
    · rw [hPP] at h
      have := boundaryPartner_injective T' h
      exact hne (by simpa [hPP] using congrArg (boundaryPartner T) this)
  obtain ⟨q, hq⟩ : ∃ q, T.isInward q = true ∧ (q = i ∨ q = boundaryPartner T i) := by
    cases hi : T.isInward i
    · exact ⟨_, by rw [hin', hi]; rfl, .inr rfl⟩
    · exact ⟨i, hi, .inl rfl⟩
  let p := boundaryPartner T' (boundaryPartner T q)
  have hp : T.isInward p = true := by rw [hin'', hin', hq.1]; rfl
  let o : Fin 4 → Fin b := ![boundaryPartner T q, p, boundaryPartner T p, q]
  have hpq : p ≠ q := fun h => hdiff (boundaryPartner T q) (h.trans (hPP q).symm)
  have hcov : ∀ x, ∃ k, x = o k := by
    intro x
    have key : ∀ {y}, x = y → ∀ k, y = o k → ∃ k, x = o k := fun e k e' => ⟨k, e.trans e'⟩
    rcases hq.2 with rfl | rfl
    · have e : boundaryPartner T p = boundaryPartner T' q := by
        rcases hcover p with h | h | h | h
        · exact absurd h hpq
        · exact absurd h (boundaryPartner_ne T' _)
        · exact absurd (boundaryPartner_injective T' h) (boundaryPartner_ne T q)
        · rw [h, hPP]
      rcases hcover x with h | h | h | h
      · exact key h 3 rfl
      · exact key h 0 rfl
      · exact key h 2 e.symm
      · exact key h 1 (by rw [← e, hPP]; rfl)
    · have e : p = boundaryPartner T' i := by simp [p, hPP]
      rcases hcover x with h | h | h | h
      · exact key h 0 (by simp [o, hPP])
      · exact key h 3 rfl
      · exact key h 1 e.symm
      · exact key h 2 (by rw [← e]; rfl)
  have hsink : ∀ w, T.isInward w = true → T.isInward (boundaryPartner T w) = false :=
    fun w hw => by rw [hin', hw]; rfl
  have hs₀ := hsink q hq.1
  have hs₂ := hsink p hp
  have hinj : Function.Injective o := by
    intro k l h
    fin_cases k <;> fin_cases l <;> simp [o] at h ⊢ <;>
      first
        | exact hpq h
        | exact hpq h.symm
        | exact hpq (boundaryPartner_injective T h)
        | exact hpq (boundaryPartner_injective T h).symm
        | exact absurd (congrArg T.isInward h) (by simp [hs₀, hs₂, hq.1, hp])
  have hlast : boundaryPartner T' q = boundaryPartner T p := by
    obtain ⟨k, hk⟩ := hcov (boundaryPartner T' q)
    fin_cases k <;> simp [o] at hk
    · exact absurd hk (hdiff q)
    · exact absurd (congrArg T.isInward hk) (by simp [hin'', hq.1, hp])
    · exact hk
    · exact absurd hk (boundaryPartner_ne T' q)
  obtain ⟨j, hj⟩ := I.exists_hasPair hf hinj hq.1 hp rfl rfl hcov
  obtain ⟨j', hj'⟩ := I.symm.exists_hasPair hf' (o := fun k => o (Equiv.swap 1 3 k))
    (hinj.comp (Equiv.swap 1 3).injective) (hin.symm ▸ hp) (hin.symm ▸ hq.1)
    (hPP' (boundaryPartner T q)) hlast
    fun x => (hcov x).elim fun k hk => ⟨Equiv.swap 1 3 k, by rw [Equiv.swap_apply_self]; exact hk⟩
  exact ⟨o, j, j', hj, hj', fun k => I.boundary_mem _⟩

end InnerTangle

end Canon.LinkHomology.KhovanovRozansky

end
