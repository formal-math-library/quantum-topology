import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Deformation.Reparam

/-!
# Chords of curves under an injection of the components

An injection of the names of the components carries the chords of the curves it picks out to
chords of all curves, with the ends listed in the order of the new names. Weights are kept, and
the sorted ends on a picked component are the images of the old ones.
-/

noncomputable section

open Set Function

namespace Canon.Kontsevich

open FiniteType

variable {n n' m : ℕ} {δ : Fin n' → ℝ → EuclideanSpace ℝ (Fin 3)} (ι : Fin n → Fin n')

/-- A point of the parameter space with its component renamed. -/
def relabelEnd (a : Fin n × ℝ) : Fin n' × ℝ := (ι a.1, a.2)

open scoped Classical in
/-- A chord with its components renamed, its ends listed in the order of the new names. -/
def relabelChord (c : (Fin n × ℝ) × (Fin n × ℝ)) : (Fin n' × ℝ) × (Fin n' × ℝ) :=
  if IsOrdered (relabelEnd ι c.1, relabelEnd ι c.2) then (relabelEnd ι c.1, relabelEnd ι c.2)
  else (relabelEnd ι c.2, relabelEnd ι c.1)

variable {ι}

/-- An injection of the names is injective on points. -/
lemma relabelEnd_injective (hι : Injective ι) : Injective (relabelEnd ι) :=
  hι.prodMap injective_id

/-- A chord at a level goes to a chord at that level. -/
lemma relabelChord_mem (hι : Injective ι) {t : ℝ} {c : (Fin n × ℝ) × (Fin n × ℝ)}
    (hc : c ∈ chordsAt (fun i => δ (ι i)) t) : relabelChord ι c ∈ chordsAt δ t := by
  obtain ⟨h1, h2, e1, e2, ho⟩ := hc
  have hne : relabelEnd ι c.1 ≠ relabelEnd ι c.2 := fun he => by
    have := relabelEnd_injective hι he
    rcases ho with h | ⟨-, h⟩ <;> simp [this] at h
  unfold relabelChord
  split_ifs with h
  · exact ⟨h1, h2, e1, e2, h⟩
  · exact ⟨h2, h1, e2, e1, isOrdered_swap hne h⟩

/-- Ordered chords are told apart by their images. -/
lemma injOn_relabelChord (hι : Injective ι) :
    InjOn (relabelChord ι) {c | IsOrdered c} := by
  intro c hc d hd he
  have hi := relabelEnd_injective hι
  have key : (c.1 = d.1 ∧ c.2 = d.2) ∨ (c.1 = d.2 ∧ c.2 = d.1) := by
    unfold relabelChord at he
    split_ifs at he <;> simp only [Prod.mk.injEq, hi.eq_iff] at he
    exacts [.inl he, .inr he, .inr ⟨he.2, he.1⟩, .inl ⟨he.2, he.1⟩]
  rcases key with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact Prod.ext e1 e2
  · have hsw : IsOrdered (d.2, d.1) := by rw [← e1, ← e2]; exact hc
    exact absurd hd hsw.not_swap

/-- A chord at a level between renamed components is the image of one at that level. -/
lemma exists_relabelChord_eq {t : ℝ} {d : (Fin n' × ℝ) × (Fin n' × ℝ)}
    (hd : d ∈ chordsAt δ t) {a b : Fin n} (ha : ι a = d.1.1) (hb : ι b = d.2.1) :
    ∃ c ∈ chordsAt (fun i => δ (ι i)) t, relabelChord ι c = d := by
  obtain ⟨⟨x, s⟩, ⟨y, r⟩⟩ := d
  simp only at ha hb
  subst ha hb
  obtain ⟨h1, h2, e1, e2, ho⟩ := hd
  have hne : (a, s) ≠ (b, r) := fun he => by
    simp only [Prod.mk.injEq] at he
    rcases ho with h | ⟨-, h⟩
    · exact h.ne (congrArg ι he.1)
    · exact h.ne he.2
  have ho' : IsOrdered ((ι a, s), (ι b, r)) := ho
  by_cases h : IsOrdered ((a, s), (b, r))
  · exact ⟨((a, s), (b, r)), ⟨h1, h2, e1, e2, h⟩, if_pos ho'⟩
  · exact ⟨((b, r), (a, s)), ⟨h2, h1, e2, e1, isOrdered_swap hne h⟩, if_neg ho'.not_swap⟩

variable (ι)

/-- The weight of a pairing does not depend on the names of the components. -/
lemma pairingWeight_relabel (P : Fin m → (Fin n × ℝ) × (Fin n × ℝ)) :
    pairingWeight δ (relabelChord ι ∘ P) = pairingWeight (fun i => δ (ι i)) P := by
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [comp_apply, relabelChord, chordRate]
  split_ifs with h
  · rfl
  · rw [← neg_sub (branchDeriv δ (relabelEnd ι (P j).1)),
      ← neg_sub (positionAt δ (relabelEnd ι (P j).1)), neg_div_neg_eq,
      mul_comm (downSign δ _) (downSign δ _)]
    rfl

open scoped Classical in
/-- The end of a renamed chord that comes from a given end. -/
def relabelSide (P : Fin m → (Fin n × ℝ) × (Fin n × ℝ)) (a : Fin m × Bool) : Fin m × Bool :=
  (a.1, if IsOrdered (relabelEnd ι (P a.1).1, relabelEnd ι (P a.1).2) then a.2 else !a.2)

/-- Twice the swap of ends is nothing. -/
lemma relabelSide_involutive (P : Fin m → (Fin n × ℝ) × (Fin n × ℝ)) :
    Involutive (relabelSide ι P) := fun a => by
  by_cases h : IsOrdered (relabelEnd ι (P a.1).1, relabelEnd ι (P a.1).2) <;>
    simp [relabelSide, h]

/-- The renamed chord has the renamed ends. -/
lemma endpoints_relabelSide (P : Fin m → (Fin n × ℝ) × (Fin n × ℝ)) (a : Fin m × Bool) :
    endpoints (relabelChord ι ∘ P) (relabelSide ι P a) = relabelEnd ι (endpoints P a) := by
  obtain ⟨j, b⟩ := a
  by_cases h : IsOrdered (relabelEnd ι (P j).1, relabelEnd ι (P j).2) <;> cases b <;>
    simp [relabelSide, endpoints, relabelChord, h]

variable {ι}

/-- On a picked component the sorted ends are the images of the old ones. -/
lemma sortedEnds_relabel (hι : Injective ι) {m' : ℕ} {P : Fin m → (Fin n × ℝ) × (Fin n × ℝ)}
    {Q : Fin m' → (Fin n' × ℝ) × (Fin n' × ℝ)} (hP : Injective (endpoints P))
    (hQ : Injective (endpoints Q)) {g : Fin m × Bool → Fin m' × Bool}
    (hg : ∀ a, endpoints Q (g a) = relabelEnd ι (endpoints P a)) (i : Fin n)
    (hsurj : ∀ b, (endpoints Q b).1 = ι i → ∃ a, g a = b) :
    sortedEnds Q (.inl (ι i)) = (sortedEnds P (.inl i)).map g := by
  refine sortedEnds_eq hQ _ (fun b => ?_) (List.pairwise_map.2 ?_)
  · rw [List.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [hg]
      simp [relabelEnd, Sum.inl_injective (mem_sortedEnds.1 ha)]
    · intro hb
      obtain ⟨a, rfl⟩ := hsurj b (Sum.inl_injective hb)
      rw [hg] at hb
      exact ⟨a, mem_sortedEnds.2 (congrArg Sum.inl (hι (Sum.inl_injective hb))), rfl⟩
  · exact (pairwise_sortedEnds hP _).imp fun {a b} h => by rw [hg, hg]; exact h

end Canon.Kontsevich
