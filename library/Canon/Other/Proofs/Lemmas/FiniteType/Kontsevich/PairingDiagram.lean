import Canon.Other.Proofs.FiniteType.Kontsevich.Integral

/-!
# Reading the diagram of a pairing

How the order of the parameters of the end points determines the chord word of a pairing, and a
criterion for a chord of a pairing to be isolated.
-/

noncomputable section

open Set

namespace Canon.Kontsevich

open FiniteType

variable {n m : ℕ} {P : Fin m → (Fin n × ℝ) × (Fin n × ℝ)}

variable (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) in
lemma heightAt_endpoints {t : Fin m → ℝ} {P : Fin m → (Fin n × ℝ) × (Fin n × ℝ)}
    (hP : P ∈ pairings γ t) (e : Fin m × Bool) : heightAt γ (endpoints P e) = t e.1 := by
  unfold endpoints
  split
  · exact (hP e.1).2.2.2.1
  · exact (hP e.1).2.2.1

variable (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) in
lemma endpoints_injective {t : Fin m → ℝ} (ht : Function.Injective t)
    {P : Fin m → (Fin n × ℝ) × (Fin n × ℝ)} (hP : P ∈ pairings γ t) :
    Function.Injective (endpoints P) := by
  rintro ⟨i, b⟩ ⟨j, b'⟩ h
  have hij : i = j := ht (by
    simpa [heightAt_endpoints γ hP] using congrArg (heightAt γ) h)
  subst hij
  refine Prod.ext rfl ?_
  by_contra hb
  have hne : (P i).1 ≠ (P i).2 := fun he => by
    rcases (hP i).2.2.2.2 with h1 | ⟨-, h2⟩
    · rw [he] at h1; exact lt_irrefl _ h1
    · rw [he] at h2; exact lt_irrefl _ h2
  cases b <;> cases b' <;> simp_all [endpoints]

open scoped Classical in
/-- The ends of a pairing on one curve, sorted by the parameter. -/
def sortedEnds (P : Fin m → (Fin n × ℝ) × (Fin n × ℝ)) (x : (Skeleton.circles n).Component) :
    List (Fin m × Bool) :=
  (Finset.univ.filter fun e => Sum.inl (endpoints P e).1 = x).toList.mergeSort
    fun a b => decide ((endpoints P a).2 ≤ (endpoints P b).2)

lemma pairingWord_word (P : Fin m → (Fin n × ℝ) × (Fin n × ℝ))
    (x : (Skeleton.circles n).Component) :
    (pairingWord P).word x = (sortedEnds P x).map Prod.fst := rfl

lemma mem_sortedEnds {x : (Skeleton.circles n).Component} {e : Fin m × Bool} :
    e ∈ sortedEnds P x ↔ Sum.inl (endpoints P e).1 = x := by
  classical
  simp [sortedEnds]

lemma nodup_sortedEnds (x : (Skeleton.circles n).Component) : (sortedEnds P x).Nodup := by
  classical
  exact (List.mergeSort_perm _ _).nodup_iff.2 (Finset.nodup_toList _)

lemma pairwise_sortedEnds (hP : Function.Injective (endpoints P))
    (x : (Skeleton.circles n).Component) :
    (sortedEnds P x).Pairwise fun a b => (endpoints P a).2 < (endpoints P b).2 := by
  have hle : (sortedEnds P x).Pairwise fun a b => (endpoints P a).2 ≤ (endpoints P b).2 := by
    simpa [sortedEnds] using List.pairwise_mergeSort
      (le := fun a b : Fin m × Bool => decide ((endpoints P a).2 ≤ (endpoints P b).2))
      (fun a b c h h' => by simp at h h' ⊢; linarith) (fun a b => by simp [le_total]) _
  have hne : (sortedEnds P x).Pairwise (· ≠ ·) := nodup_sortedEnds x
  refine (hle.and hne).imp_of_mem fun {a b} ha hb h => lt_of_le_of_ne h.1 fun he => h.2 (hP ?_)
  exact Prod.ext (Sum.inl_injective ((mem_sortedEnds.1 ha).trans (mem_sortedEnds.1 hb).symm)) he

/-- The sorted list of ends is the only increasing list with the right members. -/
lemma sortedEnds_eq (hP : Function.Injective (endpoints P))
    (x : (Skeleton.circles n).Component) {L : List (Fin m × Bool)}
    (hL : ∀ e, e ∈ L ↔ Sum.inl (endpoints P e).1 = x)
    (hs : L.Pairwise fun a b => (endpoints P a).2 < (endpoints P b).2) :
    sortedEnds P x = L := by
  have hp : (sortedEnds P x).Perm L :=
    (List.perm_ext_iff_of_nodup (nodup_sortedEnds x) (hs.imp fun h he => by simp [he] at h)).2
      fun e => mem_sortedEnds.trans (hL e).symm
  exact hp.eq_of_pairwise (fun a b _ _ h h' => absurd h (lt_asymm h'))
    (pairwise_sortedEnds hP x) hs

/-- If both ends of a chord lie on one curve and every other chord has both or neither of its ends
between them, the sorted names of the ends show an isolated chord. -/
lemma exists_sortedEnds_split (hP : Function.Injective (endpoints P)) (j : Fin m)
    (hc : (P j).1.1 = (P j).2.1) (hlt : (P j).1.2 < (P j).2.2)
    (h : ∀ i ≠ j,
      ((P i).1.1 = (P j).1.1 ∧ (P i).1.2 ∈ Ioo (P j).1.2 (P j).2.2) ↔
        ((P i).2.1 = (P j).1.1 ∧ (P i).2.2 ∈ Ioo (P j).1.2 (P j).2.2)) :
    ∃ u v s, (sortedEnds P (.inl (P j).1.1)).map Prod.fst = u ++ [j] ++ v ++ [j] ++ s ∧
      ∀ b ∈ v, v.count b = 2 := by
  classical
  set x : (Skeleton.circles n).Component := Sum.inl (P j).1.1 with hx
  have h1 : (j, false) ∈ sortedEnds P x := mem_sortedEnds.2 rfl
  have h2 : (j, true) ∈ sortedEnds P x := mem_sortedEnds.2 (by simp [endpoints, hx, hc])
  have hp := pairwise_sortedEnds hP x
  have hn := nodup_sortedEnds (P := P) x
  obtain ⟨u, r, hur⟩ := List.append_of_mem h1
  rw [hur] at h2 hp hn
  have h2r : (j, true) ∈ r := by
    rcases List.mem_append.1 h2 with h' | h'
    · have := (List.pairwise_append.1 hp).2.2 _ h' _ List.mem_cons_self
      simp [endpoints] at this
      linarith
    · exact (List.mem_cons.1 h').resolve_left (by simp)
  obtain ⟨v, s, hrs⟩ := List.append_of_mem h2r
  subst hrs
  have hv : ∀ e : Fin m × Bool, e ∈ v ↔ (endpoints P e).1 = (P j).1.1 ∧
      (endpoints P e).2 ∈ Ioo (P j).1.2 (P j).2.2 := by
    intro e
    obtain ⟨hpu, hpr, hcross⟩ := List.pairwise_append.1 hp
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.1 hpr
    obtain ⟨hpv, hps, hvs⟩ := List.pairwise_append.1 htail
    constructor
    · intro he
      have hm : e ∈ sortedEnds P x := by rw [hur]; simp [he]
      refine ⟨Sum.inl_injective (mem_sortedEnds.1 hm), ?_, ?_⟩
      · exact hhead e (by simp [he])
      · exact hvs e he _ List.mem_cons_self
    · rintro ⟨hec, hlo, hhi⟩
      have hm : e ∈ sortedEnds P x := mem_sortedEnds.2 (by rw [hec])
      rw [hur] at hm
      rcases List.mem_append.1 hm with h' | h'
      · exact absurd (hcross e h' _ List.mem_cons_self) (not_lt.2 hlo.le)
      rcases List.mem_cons.1 h' with rfl | h'
      · simp [endpoints] at hlo
      rcases List.mem_append.1 h' with h' | h'
      · exact h'
      rcases List.mem_cons.1 h' with rfl | h'
      · simp [endpoints] at hhi
      · exact absurd ((List.pairwise_cons.1 hps).1 e h') (not_lt.2 hhi.le)
  refine ⟨u.map Prod.fst, v.map Prod.fst, s.map Prod.fst,
    by rw [hur]; simp [List.append_assoc], ?_⟩
  intro b hb
  obtain ⟨⟨i, c⟩, he, rfl⟩ := List.mem_map.1 hb
  have hij : i ≠ j := by
    rintro rfl
    cases c <;> simp [hv, endpoints] at he
  have hboth : ∀ c', (i, c') ∈ v := by
    intro c'
    rw [hv] at he ⊢
    cases c <;> cases c' <;> simp [endpoints] at he ⊢ <;>
      first | exact he | exact (h i hij).1 he | exact (h i hij).2 he
  have hnv : v.Nodup :=
    ((List.nodup_append.1 hn).2.1.of_cons).sublist (List.sublist_append_left v _)
  rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (hnv.filter _)]
  trans ({(i, false), (i, true)} : Finset (Fin m × Bool)).card
  · congr 1
    ext ⟨i', c'⟩
    simp only [List.mem_toFinset, List.mem_filter, Finset.mem_insert, Finset.mem_singleton,
      Function.comp, beq_iff_eq]
    constructor
    · rintro ⟨-, rfl⟩; cases c' <;> simp
    · rintro (h' | h') <;> rw [Prod.mk.injEq] at h' <;> obtain ⟨rfl, rfl⟩ := h' <;>
        exact ⟨hboth _, rfl⟩
  · simp

/-- A chord of a pairing is isolated if both its ends lie on one curve and every other chord has
both or neither of its ends on the arc between them. -/
lemma hasIsolatedChord_pairingDiagram (hP : Function.Injective (endpoints P)) (j : Fin m)
    (hc : (P j).1.1 = (P j).2.1) (hlt : (P j).1.2 < (P j).2.2)
    (h : ∀ i ≠ j,
      ((P i).1.1 = (P j).1.1 ∧ (P i).1.2 ∈ Ioo (P j).1.2 (P j).2.2) ↔
        ((P i).2.1 = (P j).1.1 ∧ (P i).2.2 ∈ Ioo (P j).1.2 (P j).2.2)) :
    (pairingDiagram P).HasIsolatedChord :=
  let ⟨u, v, s, he, hv⟩ := exists_sortedEnds_split hP j hc hlt h
  ChordDiagram.hasIsolatedChord_mk.2
    ⟨j, Sum.inl (P j).1.1, u, v, s, .of_eq ((pairingWord_word P _).trans he), hv⟩

end Canon.Kontsevich
