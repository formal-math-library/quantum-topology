import Canon.Other.Proofs.Lemmas.Knot.VirtualDiagram.Complexity
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Erased visits that do not change intersection numbers

If each erased visit is next to its mate, or the erased visits come in neighbouring pairs of
opposite weights with neighbouring mates, then the straight passages cancel, and a cycle of the
smaller diagram has the same intersection numbers in both.
-/

noncomputable section

namespace Canon.PairedPoints

variable {Q : Type*} {G : PairedPoints Q} {τ : Equiv.Perm Q} {p : Q → Prop} [DecidablePred p]
  {hp : ∀ q, p (G.mate q) ↔ p q}

/-- A cycle takes one value at two neighbouring erased visits. -/
lemma apply_eq_of_next {a : Q →₀ ℚ} (ha : a ∈ (G.keep p hp).cycles τ) {x y : Q}
    (hy : ¬ p y) (h : τ x = y) : a y = a x := by
  rw [← (G.keep p hp).apply_symm_of_mem_cycles τ ha (q := y) (by simp [hy]), ← h,
    Equiv.symm_apply_apply]

/-- Erased visits next to their mates do not change intersection numbers. -/
theorem inter_keep_of_adjacent_mates (hadj : ∀ q, ¬ p q → τ q = G.mate q ∨ τ (G.mate q) = q)
    {a b : Q →₀ ℚ} (ha : a ∈ (G.keep p hp).cycles τ) (hb : b ∈ (G.keep p hp).cycles τ) :
    G.inter τ a b = (G.keep p hp).inter τ a b := by
  rw [G.inter_keep τ p hp ha hb, finsum_eq_zero_of_forall_eq_zero fun q => ?_, add_zero]
  by_cases h : p q
  · simp [h]
  · have h' : ¬ p (G.mate q) := by rwa [hp]
    rcases hadj q h with e | e
    · simp [h, passTerm, apply_eq_of_next ha h' e, apply_eq_of_next hb h' e, mul_comm]
    · simp [h, passTerm, ← apply_eq_of_next ha h e, ← apply_eq_of_next hb h e, mul_comm]

/-- Erased visits in neighbouring pairs of opposite weights, with neighbouring mates, do not change
intersection numbers. -/
theorem inter_keep_of_partner (π : Equiv.Perm Q)
    (hmate : ∀ q, G.mate (π q) = π (G.mate q)) (hπp : ∀ q, p (π q) ↔ p q)
    (hπ : ∀ q, ¬ p q → G.weight (π q) = -G.weight q ∧ (τ q = π q ∨ τ (π q) = q))
    {a b : Q →₀ ℚ} (ha : a ∈ (G.keep p hp).cycles τ) (hb : b ∈ (G.keep p hp).cycles τ) :
    G.inter τ a b = (G.keep p hp).inter τ a b := by
  set f : Q → ℚ := fun q => if p q then 0 else G.passTerm q a b with hf
  have hval : ∀ c ∈ (G.keep p hp).cycles τ, ∀ q, ¬ p q → c (π q) = c q := fun c hc q hq => by
    rcases (hπ q hq).2 with e | e
    · exact apply_eq_of_next hc (by rwa [hπp]) e
    · exact (apply_eq_of_next hc hq e).symm
  have hneg : ∀ q, f (π q) = -f q := fun q => by
    by_cases h : p q
    · simp [f, h, (hπp q).2 h]
    · have h' : ¬ p (G.mate q) := by rwa [hp]
      simp only [f, hπp, h, if_false, passTerm, hmate, (hπ q h).1, hval a ha q h, hval b hb q h,
        hval a ha _ h', hval b hb _ h']
      ring
  have : ∑ᶠ q, f q = 0 := by
    have h := finsum_comp_equiv π (f := f)
    rw [finsum_congr hneg, finsum_neg_distrib] at h
    linarith
  rw [G.inter_keep τ p hp ha hb, this, add_zero]

variable {P : Type*} {G G' : PairedPoints P} {τ : Equiv.Perm P}

/-- Erasing crossings without changing intersection numbers of cycles does not raise the rank. -/
theorem formRank_le_of_inter_eq [Finite P] (hle : G'.cycles τ ≤ G.cycles τ)
    (h : ∀ a ∈ G'.cycles τ, ∀ b ∈ G'.cycles τ, G.inter τ a b = G'.inter τ a b) :
    G'.formRank τ ≤ G.formRank τ :=
  finrank_range_le_of_factor (G.inter τ) _ _ (G'.cycles τ).subtype (G.cycles τ).subtype
    (fun a b => (h a a.2 b b.2).symm) (fun _ _ => rfl) (by simpa using hle)

/-- A diagram with fewer crossings has at least as many pieces. -/
theorem numPieces_le_of_le [Finite P] (h : G'.pieceSetoid τ ≤ G.pieceSetoid τ) :
    G.numPieces τ ≤ G'.numPieces τ :=
  Nat.card_le_card_of_surjective (Quotient.map' id fun _ _ hxy => h hxy)
    fun x => Quotient.inductionOn' x fun q => ⟨Quotient.mk'' q, rfl⟩

/-- Two points joined in the larger diagram but not in the smaller one cost a piece. -/
theorem numPieces_lt_of_le [Finite P] (h : G'.pieceSetoid τ ≤ G.pieceSetoid τ) {x y : P}
    (hxy : G.pieceSetoid τ x y) (hne : ¬ G'.pieceSetoid τ x y) :
    G.numPieces τ < G'.numPieces τ := by
  have := Fintype.ofFinite (Quotient (G'.pieceSetoid τ))
  have := Fintype.ofFinite (Quotient (G.pieceSetoid τ))
  rw [numPieces, numPieces, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  refine Fintype.card_lt_of_surjective_not_injective
    (Quotient.map' id fun _ _ e => h e)
    (fun z => Quotient.inductionOn' z fun q => ⟨Quotient.mk'' q, rfl⟩) fun hinj => hne ?_
  exact Quotient.exact' (hinj (Quotient.sound' hxy))

/-- More pieces and no larger rank mean no larger complexity. -/
theorem complexity_le_of_le (hr : G'.formRank τ ≤ G.formRank τ)
    (hn : G.numPieces τ ≤ G'.numPieces τ) : G'.complexity τ ≤ G.complexity τ := by
  simp only [complexity, Prod.Lex.toLex_le_toLex]
  rcases hr.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, Nat.sub_le_sub_left hn _⟩

end Canon.PairedPoints
