/-
Closed discs from which a triangle is cut off.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Proofs.PolygonChains

/-!
# Closed discs from which a triangle is cut off

In the A∞ relations of the discs there are terms in which a triangle is glued to a smaller disc. If
the smaller disc is a cell of filling systems, then so is this term.

## Main results

* `StatementNotions.OpenModuli.Universal.exists_isCell_relationTerm`: a triangle glued to a cell.
-/

open CategoryTheory Simplicial ChainFactorization Set Manifold

universe u

noncomputable section

namespace StatementNotions.OpenModuli.Universal

open OrientedSimplicialSet OrientedCategory SurfaceFamily

variable {L : Type u} {K : Type u} [Field K] [CharZero K] {d : ℤ}

/-- The parts of the free boundary of a disc whose incoming boundaries are numbered in their
order. -/
theorem isPolygon_of_next {a : List (L × L)} {N : ℕ} (ha : a.length = N)
    {S : SurfaceFamily (openBoundary a) (openBoundary []) 0} [SimplyConnectedSpace S.carrier]
    (hS : ∀ k l, l.1 = (k.1 + 1) % N → S.next (.inl l) = .inl k) (w : ℕ → Bool → ℕ) :
    S.IsPolygon (endMarks (fun i s => (i + s.toNat) % N) w) := by
  subst ha
  have key : ∀ (k l : Fin a.length) s, l.1 = (k.1 + s.toNat) % a.length →
      S.side (.inl k) s = S.side (.inl l) false := by
    rintro k l (_ | _) h
    · rw [Fin.ext (h.trans (Nat.mod_eq_of_lt k.2))]
    · exact (next_eq_iff.1 (hS k l h)).symm
  refine ⟨inferInstance, ?_⟩
  rintro (k | k) (k' | k') s s' h
  · have hk : (k.1 + s.toNat) % a.length < a.length := Nat.mod_lt _ (k.1.zero_le.trans_lt k.2)
    exact (key k ⟨_, hk⟩ s rfl).trans (key k' ⟨_, hk⟩ s' h).symm
  exacts [k'.elim0, k.elim0, k.elim0]

/-- **A triangle cut off a closed disc**: if a shorter closed disc is a cell, then the term of the
A∞ relation in which it is glued to a triangle is a cell, too. -/
theorem exists_isCell_relationTerm (P : List L) (hP : 4 ≤ P.length) (hP' : P ≠ []) {r : ℕ}
    (h : r + 2 < P.length) (h₁ : outer P r 2 ≠ [])
    {Y : SurfaceFamily (openBoundary (ChainFactorization.arcs (outer P r 2) ++
      [((outer P r 2).getLast h₁, (outer P r 2).head h₁)])) (openBoundary []) 0}
    [SimplyConnectedSpace Y.carrier]
    (hY : ∀ k l, l.1 = (k.1 + 1) % (outer P r 2).length → Y.next (.inl l) = .inl k)
    {o : (orientationTheory L).Or Y} {c : (ofSSet (nerve (ULift.{u} Y.Fillings))).Chains K 0}
    (hc : closedDisc (contraction L K d).disc (outer P r 2) (length_outer P r 2 h hP) h₁ =
      (Y.allFillings o).chains (α := seqBoundary _) (β := seqBoundary _) K d c)
    {A : Y.Fillings} (hA : ∀ dim, HasSphericalLinks K dim → IsCell dim ⟨A⟩ c)
    {S : SurfaceFamily (openBoundary (ChainFactorization.arcs P ++
      [(P.getLast hP', P.head hP')])) (openBoundary []) 0}
    (hS : S.IsThick) [SimplyConnectedSpace S.carrier]
    (hS' : ∀ k l, l.1 = (k.1 + 1) % P.length → S.next (.inl l) = .inl k)
    (o' : (orientationTheory L).Or S) :
    ∃ (B : S.Fillings) (c' : (ofSSet (nerve (ULift.{u} S.Fillings))).Chains K 0),
      closing (contraction L K d).disc (p := P.head hP') (q := P.getLast hP')
        (relationTerm (contraction L K d).disc P (by omega) r 2 h le_rfl hP) =
          (S.allFillings o').chains (α := seqBoundary _) (β := seqBoundary _) K d c' ∧
        ∀ dim, HasSphericalLinks K dim → IsCell dim ⟨B⟩ c' := by
  have e₁ := length_outer_eq P h one_le_two
  have e₂ := length_block_eq P h
  have ha : ∀ (Q : List L) (x : L × L), Q ≠ [] →
      (ChainFactorization.arcs Q ++ [x]).length = Q.length := fun Q x hQ => by
    have := List.length_pos_iff.2 hQ
    simp [ChainFactorization.arcs]
    omega
  have hr : (ChainFactorization.arcs (P.take (r + 1))).length = r := by
    simp [ChainFactorization.arcs]
    omega
  obtain ⟨dim, hdim⟩ := Y.exists_dim K
  let ρ (j : ℕ) : ℕ := if j ≤ r then j else j + 1
  let v (i : ℕ) (s : Bool) : ℕ := r + (i + s.toNat)
  let v' (_ : ℕ) (s : Bool) : ℕ := r + 2 * s.toNat
  let w (i : ℕ) (s : Bool) : ℕ := ρ ((i + s.toNat) % (outer P r 2).length)
  have hρ : Function.Injective ρ := fun i j hij => by
    simp only [ρ] at hij
    split_ifs at hij <;> omega
  have h1 : IsPolygonChain c w w (closedDisc (contraction L K d).disc (outer P r 2)
      (length_outer P r 2 h hP) h₁) := by
    refine ⟨(show 2 ≤ (outer P r 2).length by omega).trans_eq (ha _ _ h₁).symm, Y.allFillings o,
      (isPolygon_of_next (ha _ _ h₁) hY fun _ _ => 0).congr ?_,
        ⟨fun h => h, fun {k B} hB _ => ⟨⟨B, hB⟩, rfl⟩⟩, hc⟩
    rintro (k | k) s (k' | k') s' h'
    exacts [hρ h', k'.elim0, k.elim0, k.elim0]
  have h2 : IsVertex v v' ((contraction L K d).disc (.mult (block P r 2)
      (length_block P r 2 h le_rfl))) :=
    ((isVertex_mult (K := K) (d := d) e₂ e₂.ge).map (add_right_injective r)).of_agree
      (.of_eq ((contraction L K d).mult_of_length_eq e₂))
  have ha₂ : (ChainFactorization.arcs (block P r 2)).length = 2 := by
    simp [ChainFactorization.arcs, e₂]
  have h3 := (IsPolygonChain.between_comp (b := ChainFactorization.arcs (P.take (r + 1)))
    (ha₂.ge.trans' one_le_two) ha₂.le h2 (h1.of_agree (agree_same_comp
      (arcs_outer_close P h h₁ hP') _)) ?_).of_agree
        (closing_relationTerm _ P (by omega) hP' h le_rfl hP h₁)
  · have hm : ∀ i < P.length, ∀ s, betweenMarks (ChainFactorization.arcs (P.take (r + 1))).length
        (ChainFactorization.arcs (block P r 2)).length v w i s = (i + s.toNat) % P.length := by
      intro i hi s
      have hs := Bool.toNat_le s
      rw [hr, ha₂]
      simp only [betweenMarks]
      split_ifs with h4 h5
      · simp only [w, ρ]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), if_pos (by omega)]
      · simp only [v]
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      · simp only [w, ρ, e₁]
        obtain h6 | h6 := (show i + s.toNat ≤ P.length by omega).eq_or_lt
        · rw [h6, Nat.mod_self, show i - 2 + 1 + s.toNat = P.length + 1 - 2 by omega, Nat.mod_self,
            if_pos r.zero_le]
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), if_neg (by omega)]
          omega
    refine h3.exists_isCell hS ((isPolygon_of_next (ha _ _ hP') hS' fun _ _ => 0).congr ?_) ?_ o'
      hdim (hA dim hdim)
    · rintro (k | k) s (k' | k') s' h'
      · exact (hm _ (k.2.trans_eq (ha _ _ hP')) s).symm.trans
          (h'.trans (hm _ (k'.2.trans_eq (ha _ _ hP')) s'))
      exacts [k'.elim0, k.elim0, k.elim0]
    · rintro (k | k)
      · have hk := k.2.trans_eq (ha _ _ hP')
        have hl : (k.1 + (P.length - 1)) % P.length < P.length := Nat.mod_lt _ (by omega)
        refine ⟨.inl ⟨_, hl.trans_eq (ha _ _ hP').symm⟩, (hm _ hk false).trans
          (Eq.trans ?_ (hm _ hl true).symm)⟩
        show (k.1 + 0) % P.length = ((k.1 + (P.length - 1)) % P.length + 1) % P.length
        rw [Nat.mod_add_mod, add_assoc, Nat.sub_add_cancel (by omega), Nat.add_mod_right, add_zero]
      · exact k.elim0
  · rintro k s (⟨i, hi⟩ | k') s' h'
    · have hm : endMarks v v' k s = r ∨ endMarks v v' k s = r + 1 ∨ endMarks v v' k s = r + 2 := by
        have hs := Bool.toNat_le s
        rcases k with k | k
        · have hk : k.1 < 2 := k.2.trans_eq ha₂
          have : endMarks v v' (.inl k : Fin _ ⊕ Fin 1) s = r + (k.1 + s.toNat) := rfl
          omega
        · cases s
          exacts [.inl rfl, .inr (.inr rfl)]
      have hm' : endMarks v v' k s ≠ r + 1 := by
        rw [h']
        show ρ _ ≠ _
        simp only [ρ]
        split_ifs <;> omega
      have h4 : ∀ t, w (ChainFactorization.arcs (P.take (r + 1))).length t = v' 0 t := by
        intro t
        simp only [w, v', ρ, hr, e₁]
        have ht := Bool.toNat_le t
        rw [Nat.mod_eq_of_lt (by omega)]
        split_ifs <;> omega
      obtain h5 | h5 := (or_left_comm.1 hm).resolve_left hm'
      · exact ⟨false, h5.symm, (h4 false).trans h5.symm⟩
      · exact ⟨true, h5.symm, (h4 true).trans h5.symm⟩
    · exact k'.elim0

end StatementNotions.OpenModuli.Universal
