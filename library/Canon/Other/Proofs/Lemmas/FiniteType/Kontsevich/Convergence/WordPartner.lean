import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Convergence.RateBound

/-!
# The partner of a short chord

A chord between the two arcs at a critical point is killed by the one-term relation unless the end
of another chord lies between it and the critical point. Such a chord is nearer the critical value,
so in a word of non-zero class every singularity of order one comes with a nearer level.

## Main results

* `Canon.Kontsevich.hasIsolatedChord_of_forall_mem_Icc`: a chord with all ends on one side.
* `Canon.Kontsevich.IsCriticalMesh.exists_nearer`: the nearer level.
-/

noncomputable section

open Set Function

namespace Canon.Kontsevich

open FiniteType

variable {n m : ℕ}

/-- A chord of a pairing is isolated if all ends on its circle lie between its own two ends. -/
lemma hasIsolatedChord_of_forall_mem_Icc {P : Fin m → (Fin n × ℝ) × (Fin n × ℝ)}
    (hP : Injective (endpoints P)) (j : Fin m) (hc : (P j).1.1 = (P j).2.1)
    (h : ∀ e, (endpoints P e).1 = (P j).1.1 →
      (endpoints P e).2 ∈ Icc (P j).1.2 (P j).2.2) :
    (pairingDiagram P).HasIsolatedChord := by
  classical
  refine ChordDiagram.hasIsolatedChord_mk.2 ⟨j, Sum.inl (P j).1.1, ?_⟩
  set x : (Skeleton.circles n).Component := Sum.inl (P j).1.1 with hx
  have hp := pairwise_sortedEnds hP x
  have h1 : (j, false) ∈ sortedEnds P x := mem_sortedEnds.2 rfl
  have h2 : (j, true) ∈ sortedEnds P x := mem_sortedEnds.2 (by simp [endpoints, hx, hc])
  have hmem : ∀ e ∈ sortedEnds P x, (endpoints P e).2 ∈ Icc (P j).1.2 (P j).2.2 := fun e he =>
    h e (Sum.inl_injective (mem_sortedEnds.1 he))
  obtain ⟨a, r, har⟩ : ∃ a r, sortedEnds P x = a :: r := by
    cases hs : sortedEnds P x with
    | nil => simp [hs] at h1
    | cons a r => exact ⟨a, r, rfl⟩
  have ha : a = (j, false) := by
    rw [har] at h1 hp
    refine ((List.mem_cons.1 h1).resolve_right fun h' => ?_).symm
    exact absurd ((List.pairwise_cons.1 hp).1 _ h') (not_lt.2 (hmem a (by simp [har])).1)
  subst ha
  have hr : (j, true) ∈ r := by simpa [har] using h2
  obtain ⟨v, s, rfl⟩ := List.append_of_mem hr
  have hs : s = [] := List.eq_nil_iff_forall_not_mem.2 fun e he => by
    rw [har] at hp
    have := (List.pairwise_cons.1 (List.pairwise_append.1 (List.pairwise_cons.1 hp).2).2.1).1 e he
    exact absurd this (not_lt.2 (hmem e (by simp [har, he])).2)
  subst hs
  refine ⟨[], [], v.map Prod.fst, ?_, by simp⟩
  show (pairingWord P).word x ~r _
  rw [pairingWord_word, har]
  simpa using (List.isRotated_append (l := j :: v.map Prod.fst) (l' := [j]))

namespace Mesh

variable (M : Mesh n)

/-- Successors on a circle are distinct for distinct arcs. -/
lemma next_injective : Injective M.next := by
  rintro ⟨i, k⟩ ⟨i', l⟩ h
  obtain rfl : i = i' := congrArg Sigma.fst h
  have h' : ((k : ℕ) + 1) % M.num i = ((l : ℕ) + 1) % M.num i := by
    simpa [next, Fin.ext_iff] using h
  refine congrArg (Sigma.mk i) (Fin.ext ?_)
  have hk : (k : ℕ) + 1 < M.num i ∨ (k : ℕ) + 1 = M.num i :=
    (Nat.succ_le_of_lt k.isLt).lt_or_eq
  have hl : (l : ℕ) + 1 < M.num i ∨ (l : ℕ) + 1 = M.num i :=
    (Nat.succ_le_of_lt l.isLt).lt_or_eq
  rcases hk with hk | hk <;> rcases hl with hl | hl <;>
    first
    | (rw [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hl] at h'; omega)
    | (rw [Nat.mod_eq_of_lt hk, hl, Nat.mod_self] at h'; omega)
    | (rw [hk, Nat.mod_self, Nat.mod_eq_of_lt hl] at h'; omega)
    | omega

/-- Of a pair of arcs that share an end, the second follows the first or they are the last and
the first of a circle. -/
lemma cases_of_mem_shared {p : M.Pair} {q : M.Arc} (hq : q ∈ M.shared p) :
    p.1.1.1 = p.1.2.1 ∧
      ((q = M.next p.1.1 ∧ q = p.1.2 ∧ (p.1.2.2 : ℕ) = p.1.1.2 + 1) ∨
        (q = p.1.1 ∧ q = M.next p.1.2 ∧ (p.1.1.2 : ℕ) = 0 ∧
          (p.1.2.2 : ℕ) + 1 = M.num p.1.2.1)) := by
  obtain ⟨h1, h2⟩ : M.Meets q p.1.1 ∧ M.Meets q p.1.2 := by simpa [shared] using hq
  obtain ⟨⟨b, b'⟩, hbb⟩ := p
  have hne : b ≠ b' := Pair.fst_ne_snd M ⟨(b, b'), hbb⟩
  simp only at h1 h2 ⊢
  rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2
  · exact absurd h2 hne
  · obtain ⟨i', l⟩ := b'
    subst h2
    refine ⟨rfl, .inr ⟨rfl, rfl, ?_⟩⟩
    have := l.isLt
    rcases hbb with hbb | ⟨-, hbb⟩
    · exact absurd hbb (lt_irrefl _)
    · rcases (Nat.succ_le_of_lt l.isLt).lt_or_eq with hl | hl
      · have hl' : (l : ℕ) + 1 < M.num i' := hl
        simp [next, Nat.mod_eq_of_lt hl'] at hbb
      · exact ⟨by simp [next, show (l : ℕ) + 1 = M.num i' from hl], hl⟩
  · obtain ⟨i, k⟩ := b
    subst h2
    refine ⟨rfl, .inl ⟨rfl, rfl, ?_⟩⟩
    rcases hbb with hbb | ⟨-, hbb⟩
    · exact absurd hbb (lt_irrefl _)
    · rcases (Nat.succ_le_of_lt k.isLt).lt_or_eq with hk | hk
      · exact Nat.mod_eq_of_lt hk
      · simp [next, show (k : ℕ) + 1 = M.num i from hk] at hbb
  · exact absurd (M.next_injective h2) hne

end Mesh

namespace IsCriticalMesh

variable {M : Mesh n} {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} {t : Fin m → ℝ}

/-- Of two levels on an arc, the one met later is nearer the value at the end of the arc. -/
lemma abs_sub_next_lt (h : IsCriticalMesh M γ) (ht : StrictAnti t) {b : M.Arc} {j k : Fin m}
    (hj : t j ∈ Ioo (M.bottom γ b) (M.top γ b)) (hk : t k ∈ Ioo (M.bottom γ b) (M.top γ b))
    (hlt : (M.wordPoint (M.GoesUp γ) j b).2 < (M.wordPoint (M.GoesUp γ) k b).2) :
    |t k - M.value γ (M.next b)| < |t j - M.value γ (M.next b)| := by
  rw [← M.height_stop h.periodic b]
  simp only [Mesh.bottom, Mesh.top, mem_Ioo] at hj hk
  rcases (M.wordPoint_lt_iff _ _ _ _).1 hlt with ⟨hu, hjk⟩ | ⟨hu, hjk⟩
  · unfold Mesh.GoesUp at hu
    rw [min_eq_left hu.le, max_eq_right hu.le] at hj hk
    rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
    linarith [ht hjk]
  · unfold Mesh.GoesUp at hu
    rw [min_eq_right (not_lt.1 hu), max_eq_left (not_lt.1 hu)] at hj hk
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
    linarith [ht hjk]

/-- Of two levels on an arc, the one met earlier is nearer the value at the start of the arc. -/
lemma abs_sub_value_lt (ht : StrictAnti t) {b : M.Arc} {j k : Fin m}
    (hj : t j ∈ Ioo (M.bottom γ b) (M.top γ b)) (hk : t k ∈ Ioo (M.bottom γ b) (M.top γ b))
    (hlt : (M.wordPoint (M.GoesUp γ) k b).2 < (M.wordPoint (M.GoesUp γ) j b).2) :
    |t k - M.value γ b| < |t j - M.value γ b| := by
  simp only [Mesh.bottom, Mesh.top, mem_Ioo] at hj hk
  unfold Mesh.value
  rcases (M.wordPoint_lt_iff _ _ _ _).1 hlt with ⟨hu, hjk⟩ | ⟨hu, hjk⟩
  · unfold Mesh.GoesUp at hu
    rw [min_eq_left hu.le, max_eq_right hu.le] at hj hk
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
    linarith [ht hjk]
  · unfold Mesh.GoesUp at hu
    rw [min_eq_right (not_lt.1 hu), max_eq_left (not_lt.1 hu)] at hj hk
    rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
    linarith [ht hjk]

/-- In a word of non-zero class, whenever the two arcs of a letter share an end, a letter on an arc
at that end has a level nearer the value there. -/
theorem exists_nearer (h : IsCriticalMesh M γ) {c : Fin m → M.Pair}
    (hc : M.wordClass (M.GoesUp γ) c ≠ 0) (ht : StrictAnti t)
    (htc : ∀ j, t j ∈ M.pairLevels γ (c j)) {j : Fin m} {q : M.Arc} (hq : q ∈ M.shared (c j)) :
    ∃ k, (M.Meets q (c k).1.1 ∨ M.Meets q (c k).1.2) ∧
      |t k - M.value γ q| < |t j - M.value γ q| := by
  by_contra hno
  apply hc
  set up := M.GoesUp γ
  rw [Mesh.wordClass, ChordSpace.satisfiesOneTerm_ofDiagram ℂ _ ?_, smul_zero]
  have hP := M.wordPairing_injective up c
  obtain ⟨hi, hcases⟩ := M.cases_of_mem_shared hq
  have hb := mem_endArc htc (j, false)
  have hb' := mem_endArc htc (j, true)
  -- an end on an arc at the critical point lies on the far side of the chord
  have hfar : ∀ e, M.Meets q (M.endArc c e) →
      ¬|t e.1 - M.value γ q| < |t j - M.value γ q| := by
    rintro ⟨k, s⟩ hm hlt
    refine hno ⟨k, ?_, hlt⟩
    cases s
    exacts [.inl hm, .inr hm]
  rcases hcases with ⟨hqn, hqb, hsucc⟩ | ⟨hqb, hqn, hfirst, hlast⟩
  · refine hasIsolatedChord_pairingDiagram hP j hi ?_ fun i hij => ?_
    · show (M.wordPoint up j (c j).1.1).2 < (M.wordPoint up j (c j).1.2).2
      revert hi hsucc
      generalize (c j).1.1 = b, (c j).1.2 = b'
      obtain ⟨i₀, k⟩ := b
      obtain ⟨i', l⟩ := b'
      intro hi hsucc
      obtain rfl : i₀ = i' := hi
      exact M.lt_of_precedes (Fin.lt_def.2 (by simp only at hsucc; omega))
        (M.wordPoint_mem ..) (M.wordPoint_mem ..)
    suffices hnone : ∀ e : Fin m × Bool, ¬((endpoints (M.wordPairing up c) e).1 = (c j).1.1.1 ∧
        (endpoints (M.wordPairing up c) e).2 ∈
          Ioo (M.wordPoint up j (c j).1.1).2 (M.wordPoint up j (c j).1.2).2) by
      exact iff_of_false (hnone (i, false)) (hnone (i, true))
    rintro e ⟨he1, he2⟩
    rw [M.endpoints_wordPairing] at he1 he2
    have he := mem_endArc htc e
    have hfar := hfar e
    change t j ∈ Ioo (M.bottom γ (c j).1.1) (M.top γ (c j).1.1) at hb
    change t j ∈ Ioo (M.bottom γ (c j).1.2) (M.top γ (c j).1.2) at hb'
    revert he1 he2 hsucc hqn hqb hb hb' hi
    generalize (c j).1.1 = b, (c j).1.2 = b'
    generalize M.endArc c e = d at *
    obtain ⟨i₀, k⟩ := b
    obtain ⟨i', l⟩ := b'
    obtain ⟨i'', r⟩ := d
    intro hi hqn hqb hsucc he1 he2 hb hb'
    obtain rfl : i₀ = i' := hi
    obtain rfl : i'' = i₀ := he1
    simp only at hsucc
    rcases lt_trichotomy (r : ℕ) k with hr | hr | hr
    · exact absurd (M.lt_of_precedes (Fin.lt_def.2 hr) (M.wordPoint_mem up e.1 _)
        (M.wordPoint_mem up j _)) (not_lt.2 he2.1.le)
    · obtain rfl : r = k := Fin.ext hr
      subst hqn
      exact hfar (.inr rfl) (h.abs_sub_next_lt ht hb he he2.1)
    rcases lt_trichotomy (r : ℕ) l with hr' | hr' | hr'
    · omega
    · obtain rfl : r = l := Fin.ext hr'
      subst hqb
      exact hfar (.inl rfl) (abs_sub_value_lt ht hb' he he2.2)
    · exact absurd (M.lt_of_precedes (Fin.lt_def.2 hr') (M.wordPoint_mem up j _)
        (M.wordPoint_mem up e.1 _)) (not_lt.2 he2.2.le)
  · refine hasIsolatedChord_of_forall_mem_Icc hP j hi fun e he1 => ?_
    rw [M.endpoints_wordPairing] at he1 ⊢
    have he := mem_endArc htc e
    have hfar := hfar e
    change t j ∈ Ioo (M.bottom γ (c j).1.1) (M.top γ (c j).1.1) at hb
    change t j ∈ Ioo (M.bottom γ (c j).1.2) (M.top γ (c j).1.2) at hb'
    show (M.wordPoint up e.1 (M.endArc c e)).2 ∈
      Icc (M.wordPoint up j (c j).1.1).2 (M.wordPoint up j (c j).1.2).2
    change (M.endArc c e).1 = (c j).1.1.1 at he1
    revert he1 hfirst hlast hqn hqb hb hb' hi
    generalize (c j).1.1 = b, (c j).1.2 = b'
    generalize M.endArc c e = d at *
    obtain ⟨i₀, k⟩ := b
    obtain ⟨i', l⟩ := b'
    obtain ⟨i'', r⟩ := d
    intro hi hqb hqn hfirst hlast hb hb' he1
    obtain rfl : i₀ = i' := hi
    obtain rfl : i'' = i₀ := he1
    simp only at hfirst hlast
    constructor <;> refine not_lt.1 fun hlt => ?_
    · rcases (hfirst ▸ Nat.zero_le (r : ℕ) : (k : ℕ) ≤ r).lt_or_eq with hr | hr
      · exact absurd hlt (M.lt_of_precedes (Fin.lt_def.2 hr) (M.wordPoint_mem up j _)
          (M.wordPoint_mem up e.1 _)).not_gt
      · obtain rfl : r = k := Fin.ext hr.symm
        subst hqb
        exact hfar (.inl rfl) (abs_sub_value_lt ht hb he hlt)
    · have hrl : (r : ℕ) ≤ l := by have := r.isLt; omega
      rcases hrl.lt_or_eq with hr | hr
      · exact absurd hlt (M.lt_of_precedes (Fin.lt_def.2 hr) (M.wordPoint_mem up e.1 _)
          (M.wordPoint_mem up j _)).not_gt
      · obtain rfl : r = l := Fin.ext hr
        subst hqn
        exact hfar (.inr rfl) (h.abs_sub_next_lt ht hb' he hlt)

end IsCriticalMesh

end Canon.Kontsevich
