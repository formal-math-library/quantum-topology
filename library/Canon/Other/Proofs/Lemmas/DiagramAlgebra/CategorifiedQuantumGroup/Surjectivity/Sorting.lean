import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Straightening

/-!
# Sorting signed sequences

By the decompositions of the pairs `E_i F_i` and `F_i E_i` and the isomorphisms of `E_i F_j` with
`F_j E_i`, every sequence is a summand of a sum of shifts of sequences with all upward strands to
the left of all downward strands and no longer than it.

## Main statements

* `Canon.CategorifiedQuantumGroup.isSummandOfSum_posNeg`
-/

noncomputable section

namespace Canon

variable {I X k : Type*} [AddCommGroup X] [CommRing k] {D : CartanDatum I}
  {R : RootDatum D X} {P : KLRParameters D k}

namespace CategorifiedQuantumGroup

open TwoPresentation SignedIndex

/-- `F_i E_j` is a summand of a sum of shifts of `E_j F_i` and of the empty sequence. -/
lemma isSummandOfSum_neg_pos_pair {lam mu : X} (i j : I)
    (M : (presentation R P).ShiftedPath lam mu) (hM : M.path = [neg i, pos j]) :
    IsSummandOfSum (fun N : (presentation R P).ShiftedPath lam mu =>
      (N.path = [pos j, neg i] ∧ N.shift = M.shift) ∨ N.path = []) M := by
  by_cases hij : i = j
  · subst hij
    exact isSummandOfSum_neg_pos i M hM
  obtain ⟨w, h, t⟩ := M
  cases hM
  refine isSummandOfSum_of_congr (ι := Unit)
    (fun _ => ⟨[pos j, neg i], by
      simp only [quiver_pathWeight, RootDatum.seqWeight_cons] at h ⊢
      rw [← h]
      abel, t⟩)
    (fun _ => (((P.t i j)⁻¹ : kˣ) : k) • crossFE k R i j) (fun _ => crossEF k R j i) (fun _ => ?_)
    (fun _ => ?_) (fun _ => Or.inl ⟨rfl, rfl⟩) ?_
  · exact Submodule.smul_mem _ _
      (by simpa [CartanDatum.dot, D.symmetrizable i j] using crossFE_mem (k := k) (R := R) lam i j)
  · simpa [CartanDatum.dot, D.symmetrizable i j] using crossEF_mem (k := k) (R := R) lam j i
  · show _ - _ ∈ _
    rw [Finset.univ_unique, Finset.sum_singleton, smul_mul_assoc,
      show (1 : (quiver R).DiagramAlgebra k) = (((P.t i j)⁻¹ : kˣ) : k) • ((P.t i j : k) • 1) by
        simp [smul_smul],
      ← smul_sub]
    exact Submodule.smul_mem _ _
      (congr_of_localRelation (LocalRelation.mixedFE (R := R) (P := P) lam hij))

/-- `F_i` before a sequence with the upward strands on the left descends to sequences of the latter
kind. -/
lemma isSummandOfSum_neg_cons (i : I) (q : List I) :
    ∀ (p : List I) {lam mu : X} (M : (presentation R P).ShiftedPath lam mu),
      M.path = neg i :: (p.map pos ++ q.map neg) →
      IsSummandOfSum (fun N : (presentation R P).ShiftedPath lam mu =>
        (∃ p' q' : List I, N.path = p'.map pos ++ q'.map neg) ∧ Descends N M) M
  | [], lam, mu, M, hM =>
    .of_mem ⟨⟨[], i :: q, by simpa using hM⟩, Or.inl ⟨rfl, rfl⟩⟩
  | j :: p, lam, mu, M, hM => by
    obtain ⟨A, B, hA, hB, rfl⟩ := ShiftedPath.eq_hcomp_of_path_eq_append (u := [neg i, pos j])
      (v := p.map pos ++ q.map neg) (by simpa using hM)
    refine ((isSummandOfSum_neg_pos_pair i j A hA).hcomp
      (.of_mem (s := fun N => N.path = B.path ∧ Descends N B) ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
      (r := fun N => (N.path = [pos j] ++ neg i :: B.path ∨ N.path = B.path) ∧
        Descends N (A.hcomp B)) ?_).trans ?_
    · rintro A' B' (⟨h, e⟩ | h) ⟨h', hd⟩
      · exact ⟨Or.inl (by simp [ShiftedPath.hcomp, h, h']),
          Descends.hcomp (Or.inl ⟨by simp [h, hA], e⟩) hd⟩
      · exact ⟨Or.inr (by simp [ShiftedPath.hcomp, h, h']),
          Descends.hcomp (Or.inr (by simp [h, hA])) hd⟩
    · rintro N ⟨h | h, hd⟩
      · obtain ⟨A', B', hA', hB', rfl⟩ := ShiftedPath.eq_hcomp_of_path_eq_append h
        refine (IsSummandOfSum.of_mem (s := fun N => N.path = A'.path ∧ Descends N A')
          ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩).hcomp
            (isSummandOfSum_neg_cons i q p B' (by rw [hB', hB])) ?_
        rintro A'' B'' ⟨h'', hd''⟩ ⟨⟨p', q', h'⟩, hd'⟩
        exact ⟨⟨j :: p', q', by simp [ShiftedPath.hcomp, h'', hA', h']⟩, (hd''.hcomp hd').trans hd⟩
      · exact .of_mem ⟨⟨p, q, h.trans hB⟩, hd⟩

/-- Every sequence is a summand of a sum of shifts of sequences with the upward strands to the left
of the downward ones, all of which descend from it. -/
theorem isSummandOfSum_posNeg {lam mu : X} (M : (presentation R P).ShiftedPath lam mu) :
    IsSummandOfSum (fun N : (presentation R P).ShiftedPath lam mu =>
      (∃ p q : List I, N.path = p.map pos ++ q.map neg) ∧ Descends N M) M := by
  suffices h : ∀ (w : SignedSequence I) {lam mu : X} (M : (presentation R P).ShiftedPath lam mu),
      M.path = w → IsSummandOfSum (fun N : (presentation R P).ShiftedPath lam mu =>
        (∃ p q : List I, N.path = p.map pos ++ q.map neg) ∧ Descends N M) M from h _ M rfl
  intro w
  induction w with
  | nil => exact fun M h => .of_mem ⟨⟨[], [], by simp [h]⟩, Or.inl ⟨rfl, rfl⟩⟩
  | cons s w ih =>
    intro lam mu M h
    obtain ⟨A, B, hA, hB, rfl⟩ := ShiftedPath.eq_hcomp_of_path_eq_append (u := [s]) (v := w) h
    refine ((IsSummandOfSum.of_mem (s := fun N => N.path = [s] ∧ Descends N A)
        ⟨hA, Or.inl ⟨rfl, rfl⟩⟩).hcomp (ih B hB)
      (r := fun N => (∃ p q : List I, N.path = s :: (p.map pos ++ q.map neg)) ∧
        Descends N (A.hcomp B)) ?_).trans ?_
    · rintro A' B' ⟨h', hd'⟩ ⟨⟨p, q, h''⟩, hd''⟩
      exact ⟨⟨p, q, by simp [ShiftedPath.hcomp, h', h'']⟩, hd'.hcomp hd''⟩
    · rintro N ⟨⟨p, q, hN⟩, hd⟩
      cases s with
      | pos j => exact .of_mem ⟨⟨j :: p, q, by simp [hN]⟩, hd⟩
      | neg i => exact (isSummandOfSum_neg_cons i q p N hN).mono fun N' h => ⟨h.1, h.2.trans hd⟩

end CategorifiedQuantumGroup

end Canon
