/-
Two theta graphs joined through a coupon: the combinatorial data that present the graph with `n`
edges from a source to a sink, numbered at the sink by a permutation, as the disjoint sum of two
such graphs in which the sink of the first and the source of the second are removed and the edges
are joined.  Used in the examples for the families of skein related graphs.
-/
import Canon.Lemmas.Skein.GraphNumbering
import Canon.Lemmas.Skein.HalfInterval

open unitInterval

namespace Skein

open SikoraGraph

/-- **Two theta graphs joined through a coupon.**  In the disjoint sum of two graphs with `n`
edges from a source to a sink remove the sink of the first and the source of the second, and
join the end of the edge `i` of the first to the beginning of the edge `τ i` of the second.  The
result is the graph with `n` edges from a source to a sink numbered at the sink by `τ`: the
vertices that remain, the edge and the parameter along it of every edge of the sum, with the
properties of a regluing that do not mention a map. -/
theorem exists_regluing_theta_sum {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    ∃ (vert : (thetaPerm τ).V ≃ {u : ((theta n).sum (theta n)).V //
        u ∉ ({.inr false, .inl true} : Set ((theta n).sum (theta n)).V)})
      (strand : ((theta n).sum (theta n)).E → (thetaPerm τ).E ⊕ (thetaPerm τ).L)
      (param : ((theta n).sum (theta n)).E → I → I)
      (loop : ((theta n).sum (theta n)).L → (thetaPerm τ).L),
      (∀ e, StrictMono (param e) ∧ Continuous (param e)) ∧ Function.Injective loop ∧
      (∀ e l, strand e ≠ .inr (loop l)) ∧
      (∀ a s, (∃ e t, strand e = a ∧ param e t = s) ∨ ∃ l, a = .inr (loop l)) ∧
      (∀ e e' t t', strand e = strand e' → param e t = param e' t' → 0 < t → t < 1 →
        e = e' ∧ t = t') ∧
      (∀ e e', strand e = strand e' →
        Relation.EqvGen (fun e e' ↦ ∃ i, e = .inl i ∧ e' = .inr (τ i)) e e') ∧
      (∀ e e', (∃ i, e = .inl i ∧ e' = .inr (τ i)) → strand e = strand e' ∧
        (param e 1 = param e' 0 ∨ (strand e).isRight ∧ param e 1 = 1 ∧ param e' 0 = 0)) ∧
      (∀ e, ((theta n).sum (theta n)).src e ∉
          ({.inr false, .inl true} : Set ((theta n).sum (theta n)).V) →
        ∃ a, strand e = .inl a ∧ param e 0 = 0 ∧
          (vert ((thetaPerm τ).src a)).1 = ((theta n).sum (theta n)).src e ∧
          (thetaPerm τ).incidenceIndex (a, false) =
            ((theta n).sum (theta n)).incidenceIndex (e, false)) ∧
      ∀ e, ((theta n).sum (theta n)).tgt e ∉
          ({.inr false, .inl true} : Set ((theta n).sum (theta n)).V) →
        ∃ a, strand e = .inl a ∧ param e 1 = 1 ∧
          (vert ((thetaPerm τ).tgt a)).1 = ((theta n).sum (theta n)).tgt e ∧
          (thetaPerm τ).incidenceIndex (a, true) =
            ((theta n).sum (theta n)).incidenceIndex (e, true) := by
  have hdel : ∀ u : Bool ⊕ Bool, u ∉ ({.inr false, .inl true} : Set (Bool ⊕ Bool)) ↔
      u = .inl false ∨ u = .inr true := by
    rintro ((_ | _) | (_ | _)) <;> simp
  let vert : Bool ≃ {u : Bool ⊕ Bool // u ∉ ({.inr false, .inl true} : Set (Bool ⊕ Bool))} :=
    ⟨fun b ↦ ⟨bif b then .inr true else .inl false, by cases b <;> simp⟩,
      fun u ↦ Sum.elim (fun _ ↦ false) (fun _ ↦ true) u.1, fun b ↦ by cases b <;> rfl,
      fun u ↦ by
        rcases u with ⟨u, hu⟩
        rcases (hdel u).1 hu with rfl | rfl <;> rfl⟩
  refine ⟨vert, Sum.elim (fun i ↦ .inl i) fun j ↦ .inl (τ.symm j),
    Sum.elim (fun _ ↦ lowerHalf) fun _ ↦ upperHalf, Sum.elim Empty.elim Empty.elim,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (i | j)
    · exact ⟨strictMono_lowerHalf, continuous_lowerHalf⟩
    · exact ⟨strictMono_upperHalf, continuous_upperHalf⟩
  · rintro (l | l) <;> exact l.elim
  · rintro e (l | l) <;> exact l.elim
  · rintro (a | a) s
    · rcases le_total (s : ℝ) (1 / 2) with hs | hs
      · obtain ⟨t, ht⟩ := exists_lowerHalf_eq hs
        exact Or.inl ⟨.inl a, t, rfl, ht⟩
      · obtain ⟨t, ht⟩ := exists_upperHalf_eq hs
        exact Or.inl ⟨.inr (τ a), t, congrArg Sum.inl (τ.symm_apply_apply a), ht⟩
    · exact a.elim
  · rintro (i | j) (i' | j') t t' he ht h0 h1
    · exact ⟨congrArg Sum.inl (Sum.inl_injective he), strictMono_lowerHalf.injective ht⟩
    · exact absurd (lowerHalf_eq_upperHalf ht).1 (ne_of_lt h1)
    · exact absurd (lowerHalf_eq_upperHalf ht.symm).2 (ne_of_gt h0)
    · exact ⟨congrArg Sum.inr (τ.symm.injective (Sum.inl_injective he)),
        strictMono_upperHalf.injective ht⟩
  · rintro (i | j) (i' | j') he
    · rw [show i = i' from Sum.inl_injective he]
      exact Relation.EqvGen.refl _
    · have h : j' = τ i :=
        ((congrArg τ (Sum.inl_injective he)).trans (τ.apply_symm_apply j')).symm
      exact Relation.EqvGen.rel _ _ ⟨i, rfl, congrArg Sum.inr h⟩
    · have h : j = τ i' :=
        ((congrArg τ (Sum.inl_injective he).symm).trans (τ.apply_symm_apply j)).symm
      exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨i', rfl, congrArg Sum.inr h⟩)
    · rw [show j = j' from τ.symm.injective (Sum.inl_injective he)]
      exact Relation.EqvGen.refl _
  · rintro _ _ ⟨i, rfl, rfl⟩
    exact ⟨(congrArg Sum.inl (τ.symm_apply_apply i)).symm, Or.inl lowerHalf_one⟩
  · rintro (i | j) h
    · exact ⟨i, rfl, lowerHalf_zero, rfl, rfl⟩
    · exact absurd (Set.mem_insert _ _) h
  · rintro (i | j) h
    · exact absurd (Set.mem_insert_of_mem _ rfl) h
    · exact ⟨τ.symm j, rfl, upperHalf_one, rfl,
        congrArg (fun k : Fin n ↦ (k : ℕ) + 1) (τ.apply_symm_apply j)⟩

end Skein
