import Canon.Other.Proofs.Lemmas.KnotPolynomial.KauffmanExistence.Intersection

/-!
# Joining a simple circle to a higher or lower one

A circle without a crossing of its own that is joined to another circle by a smoothing is climbed
in one piece between the two halves of the passage of the other circle.
-/

open Finset Function

namespace Canon

namespace UnorientedDiagram

variable (D : UnorientedDiagram)

/-- The circle `P` put at the level `t` among the heights `hK` of the others. -/
def levelHeight (P : Finset (Fin D.numCrossings × Fin 4)) (hK : Fin D.numCrossings × Fin 4 → ℕ)
    (t : ℕ) (y : Fin D.numCrossings × Fin 4) : ℕ :=
  if y ∈ P then 2 * t else 2 * hK y + 1

variable {D} {π : Fin D.numCrossings → Fin 3} {P : Finset (Fin D.numCrossings × Fin 4)}
  {hK : Fin D.numCrossings × Fin 4 → ℕ} {c : Fin D.numCrossings}

/-- The climb round a circle through a smoothed crossing, inserted at the passage of the other
circle there. -/
theorem exists_merged (hD : D.IsPlanar) (hP : D.IsCircleUnion π P)
    (hconn : ∀ x ∈ P, ∀ y ∈ P, D.resolveSetoid π x y)
    (hsimple : ∀ d, π d = 2 → ¬ ((d, 0) ∈ P ∧ (d, 1) ∈ P))
    (hhK : D.IsUnimodalOn π Pᶜ hK) {v w : Fin 4} (hvw : v = 0 ∧ w = 1 ∨ v = 1 ∧ w = 0)
    (hc : π c = 2) (hv : (c, v) ∈ P) (hw : (c, w) ∉ P) {j : Fin 3} (hj : j ≠ 2) :
    ∃ G, D.IsUnimodalOn (update π c j) univ G ∧ ∀ d, π d = 2 → d ≠ c →
      D.heightPattern G d = D.heightPattern (D.levelHeight P hK (hK (c, w))) d := by
  classical
  set t := hK (c, w) with ht
  set B := Pᶜ.filter (hK · < t) with hB
  have hopp : ∀ u, D.resolve π (c, u) = (c, u + 2) := fun u => by
    simp only [UnorientedDiagram.resolve, hc, Prod.mk.injEq, true_and]
    revert u; decide
  have hPc : ∀ u, (c, u) ∈ P ↔ u = v ∨ u = v + 2 := fun u => by
    have hv2 : (c, v + 2) ∈ P := hopp v ▸ (hP _ hv).2
    have h22 : ∀ q : Fin 4, q + 2 + 2 = q := by decide
    have hw2 : (c, w + 2) ∉ P := fun h => hw (by
      have := (hP _ h).2; rwa [hopp, h22] at this)
    rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases u <;> simp_all
  have hKc : ∀ u, (c, u) ∉ P → hK (c, u) = t := fun u hu => by
    have hK2 : hK (c, w + 2) = t := by rw [← hopp, hhK.resolve _ (by simpa using hw)]
    rw [hPc] at hu
    rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases u <;> simp_all [t]
  have hKne : ∀ {y : Fin D.numCrossings × Fin 4}, y.1 ≠ c → y ∉ P → hK y ≠ t := fun {y} hy hyP e =>
    hy (by rcases hhK.eq_or (c, w) (by simpa using hw) y (by simpa using hyP) e.symm with
      rfl | rfl <;> rfl)
  obtain ⟨qb, hqb, hqb'⟩ : ∃ qb, (c, qb) ∉ P ∧ (D.edge (c, qb) ∈ B ∨ D.cutCard B = 0) := by
    by_contra hno
    push Not at hno
    set β := Pᶜ.filter (hK · = t) with hβ
    have hd : Disjoint B β := disjoint_left.2 fun y h h' => by simp [hB, hβ] at h h'; omega
    have hsum := cutCard_union hd fun y hy hy' => by
      simp only [hβ, mem_filter, mem_compl] at hy'
      have : (D.edge y).1 = c := by by_contra h; exact hKne h hy'.1 hy'.2
      have e : D.edge y = (c, (D.edge y).2) := Prod.ext this rfl
      refine (hno (D.edge y).2 (e ▸ hy'.1)).1 ?_
      rw [← e, D.edge_edge]
      exact hy
    have e : B ∪ β = Pᶜ.filter (hK · < t + 1) := by
      ext y
      simp only [hB, hβ, mem_union, mem_filter]
      refine ⟨?_, fun ⟨h1, h2⟩ => ?_⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨h1, by omega⟩
      · rcases Nat.lt_or_ge (hK y) t with h | h
        exacts [Or.inl ⟨h1, h⟩, Or.inr ⟨h1, by omega⟩]
    rw [e] at hsum
    have hcut := hhK.cut (t + 1)
    have hB0 : D.cutCard B ≠ 0 := (hno w hw).2
    have hmemβ : ∀ y, y ∈ β ↔ y.1 = c ∧ y ∉ P := fun y => by
      simp only [hβ, mem_filter, mem_compl]
      refine ⟨fun ⟨h1, h2⟩ => ⟨by_contra fun h => hKne h h1 h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, ?_⟩⟩
      obtain ⟨d, u⟩ := y
      obtain rfl : d = c := h1
      exact hKc u h2
    have hβr : ∀ y ∈ β, D.resolve π y ∈ β := fun y hy => (hmemβ _).2
      ⟨((hmemβ y).1 hy).1, fun h => ((hmemβ y).1 hy).2 (hP.resolve_mem.1 h)⟩
    -- a closed straight passage would meet `P` once
    by_cases hcl : D.cutCard β = 0
    · obtain ⟨col, hcol⟩ := D.exists_isOrientation π
      have hz := sum_crossingSign_eq_zero hD hcol hP
        (B := β) (fun y hy => ⟨cutCard_eq_zero.1 hcl y hy, hβr y hy⟩)
        (disjoint_right.2 fun y hy => ((hmemβ y).1 hy).2)
        (o := fun d => decide ((d, (0 : Fin 4)) ∈ P))
        (fun d _ h _ => by simpa using ((hmemβ _).1 h).2) (fun d _ _ h => by simpa using h)
      rw [show (univ.filter fun d : Fin D.numCrossings => π d = 2 ∧
        ((d, (0 : Fin 4)) ∈ β ∧ (d, (1 : Fin 4)) ∈ P ∨ (d, (1 : Fin 4)) ∈ β ∧
          (d, (0 : Fin 4)) ∈ P)) = {c} from ?_, sum_singleton] at hz
      · unfold crossingSign at hz
        split at hz <;> simp at hz
      ext d
      simp only [mem_filter, mem_univ, true_and, mem_singleton, hmemβ]
      refine ⟨fun ⟨_, h⟩ => by rcases h with h | h <;> exact h.1.1, ?_⟩
      rintro rfl
      rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨hc, Or.inr ⟨⟨rfl, hw⟩, hv⟩⟩, ⟨hc, Or.inl ⟨⟨rfl, hw⟩, hv⟩⟩]
    · obtain ⟨y, hy, hy'⟩ : ∃ y ∈ β, D.edge y ∉ β := by
        by_contra h; push Not at h; exact hcl (cutCard_eq_zero.2 h)
      have h2 := two_le_cutCard (π := π) hβr hy hy' (.rel _ _ (Or.inl rfl))
      have hB2 : 0 < D.cutCard B := Nat.pos_of_ne_zero hB0
      omega
  set pa := pairing j qb with hpa
  have hpaP : (c, pa) ∈ P := by
    rw [hPc] at hqb ⊢
    have : ∀ (j : Fin 3) (v q : Fin 4), j ≠ 2 → (v = 0 ∨ v = 1) → ¬ (q = v ∨ q = v + 2) →
        pairing j q = v ∨ pairing j q = v + 2 := by decide
    exact this j v qb hj (by rcases hvw with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp) hqb
  have hxP : (c, pa + 2) ∈ P := hopp pa ▸ (hP _ hpaP).2
  have hxr : D.resolve π (c, pa + 2) = (c, pa) := by
    rw [← hopp, D.resolve_involutive π]
  obtain ⟨P', hP', hP'c, hxP', hrel, hh', hfirst, hlast, hsecond, -⟩ :=
    exists_isUnimodalOn_circle π (c, pa + 2)
  obtain rfl : P' = P := Finset.Subset.antisymm
    (fun y hy => (hP.mem_iff_of_rel (hrel y hy)).1 hxP)
    fun y hy => (hP'c.mem_iff_of_rel (hconn _ hxP y hy)).1 hxP'
  rw [hxr] at hsecond
  have hfst : ∀ y ∈ P', y.1 ≠ c → hP' (c, pa + 2) < hP' y := fun y hy hyc =>
    (hfirst y hy).lt_of_ne fun e => hyc (by
      rcases hh'.eq_or _ hxP' y hy e with rfl | rfl <;> rfl)
  set N := P'.sup hP' + 1 with hN
  let L : Fin 4 → Bool := fun u => decide (u = qb ∨ u = pa)
  let G : Fin D.numCrossings × Fin 4 → ℕ := fun y =>
    if y.1 = c then if L y.2 then t else t + N + 1
    else if y ∈ P' then t + 1 + hP' y else if hK y < t then hK y else hK y + N + 1
  have hNb : ∀ y ∈ P', hP' y < N := fun y hy => by have := le_sup (f := hP') hy; omega
  have hG1 : ∀ {y : Fin D.numCrossings × Fin 4}, y.1 ≠ c → y ∈ P' → G y = t + 1 + hP' y :=
    fun h h' => by simp [G, h, h']
  have hG2 : ∀ {y : Fin D.numCrossings × Fin 4}, y.1 ≠ c → y ∉ P' →
      G y = if hK y < t then hK y else hK y + N + 1 := fun h h' => by simp [G, h, h']
  have hG0 : ∀ u, G (c, u) = if L u then t else t + N + 1 := fun u => by simp [G]
  refine ⟨G, ⟨fun y _ => ?_, fun y _ y' _ he => ?_, fun m => ?_⟩, fun d hd hdc => ?_⟩
  · obtain ⟨d, u⟩ := y
    by_cases hd : d = c
    · subst hd
      have hdec : ∀ (j : Fin 3) (q u : Fin 4),
          (pairing j u = q ∨ pairing j u = pairing j q) ↔ (u = q ∨ u = pairing j q) := by decide
      have hL : L (pairing j u) = L u := decide_eq_decide.2 (hdec j qb u)
      simp [UnorientedDiagram.resolve, hG0, hL]
    · have hr : D.resolve (update π c j) (d, u) = D.resolve π (d, u) := by
        simp [UnorientedDiagram.resolve, hd]
      rw [hr]
      by_cases hu : (d, u) ∈ P'
      · rw [hG1 hd hu, hG1 hd (hP.resolve_mem.2 hu), hh'.resolve _ hu]
      · rw [hG2 hd hu, hG2 (y := D.resolve π (d, u)) hd (fun h => hu (hP.resolve_mem.1 h)),
          hhK.resolve _ (by simpa using hu)]
  · obtain ⟨d, u⟩ := y
    obtain ⟨d', u'⟩ := y'
    have hout : ∀ {y : Fin D.numCrossings × Fin 4}, y.1 ≠ c → ∀ u, G y ≠ G (c, u) :=
        fun {y} hy u => by
      rw [hG0]
      by_cases hyP : y ∈ P'
      · have := hNb y hyP; rw [hG1 hy hyP]; split <;> omega
      · have := hKne hy hyP; rw [hG2 hy hyP]; split <;> split <;> omega
    by_cases hd : d = c <;> by_cases hd' : d' = c
    · subst hd hd'
      rw [hG0, hG0] at he
      have hL : L u = L u' := by
        cases e₁ : L u <;> cases e₂ : L u' <;> simp [e₁, e₂] at he ⊢ <;> omega
      have hdec : ∀ (j : Fin 3) (q u u' : Fin 4),
          ((u = q ∨ u = pairing j q) ↔ (u' = q ∨ u' = pairing j q)) →
            u' = u ∨ u' = pairing j u := by decide
      simpa [UnorientedDiagram.resolve] using hdec j qb u u' (decide_eq_decide.1 hL)
    · subst hd; exact absurd he.symm (hout hd' u)
    · subst hd'; exact absurd he (hout hd u')
    · have hr : D.resolve (update π c j) (d, u) = D.resolve π (d, u) := by
        simp [UnorientedDiagram.resolve, hd]
      rw [hr]
      by_cases hu : (d, u) ∈ P' <;> by_cases hu' : (d', u') ∈ P'
      · rw [hG1 hd hu, hG1 hd' hu'] at he
        exact hh'.eq_or _ hu _ hu' (by omega)
      · rw [hG1 hd hu, hG2 hd' hu'] at he
        have := hNb _ hu
        split at he <;> omega
      · rw [hG2 hd hu, hG1 hd' hu'] at he
        have := hNb _ hu'
        split at he <;> omega
      · rw [hG2 hd hu, hG2 hd' hu'] at he
        exact hhK.eq_or _ (by simpa using hu) _ (by simpa using hu') (by split_ifs at he <;> omega)
  · rcases le_or_gt m t with hm | hm
    · have e : univ.filter (G · < m) = P'ᶜ.filter (hK · < m) := by
        ext ⟨d, u⟩
        simp only [mem_filter, mem_univ, true_and, mem_compl]
        by_cases hd : d = c
        · subst hd
          rw [hG0]
          constructor
          · intro h; split at h <;> omega
          · rintro ⟨h1, h2⟩; rw [hKc u h1] at h2; omega
        · by_cases hu : (d, u) ∈ P'
          · simp [hG1 hd hu, hu]; omega
          · simp [hG2 hd hu, hu]; split <;> omega
      rw [e]; exact hhK.cut m
    rcases lt_or_ge (t + N + 1) m with hm' | hm'
    · have e : univ.filter (G · < m) = P' ∪ P'ᶜ.filter (hK · < m - N - 1) := by
        ext ⟨d, u⟩
        simp only [mem_filter, mem_univ, true_and, mem_compl, mem_union]
        by_cases hd : d = c
        · subst hd
          rw [hG0]
          by_cases hu : (d, u) ∈ P'
          · simp [hu]; split <;> omega
          · simp [hu, hKc u hu]; split <;> omega
        · by_cases hu : (d, u) ∈ P'
          · have := hNb _ hu; simp [hG1 hd hu, hu]; omega
          · simp [hG2 hd hu, hu]; split <;> omega
      rw [e, cutCard_union_of_closed ((disjoint_compl_right).mono_right (filter_subset _ _))
        fun y hy => (hP y hy).1]
      exact hhK.cut _
    set S := P'.filter fun y => y.1 ≠ c ∧ hP' y < m - t - 1 with hS
    have e : univ.filter (G · < m) = insert (c, qb) B ∪ insert (c, pa) S := by
      ext ⟨d, u⟩
      simp only [hB, hS, mem_filter, mem_univ, true_and, mem_compl, mem_union, mem_insert,
        Prod.mk.injEq]
      by_cases hd : d = c
      · subst hd
        rw [hG0]
        simp only [true_and, L, decide_eq_true_eq]
        split
        next h => exact ⟨fun _ => by tauto, fun _ => by omega⟩
        next h =>
          refine ⟨fun _ => by omega, ?_⟩
          rintro ((h' | ⟨h1, h2⟩) | (h' | ⟨-, h', -⟩))
          exacts [absurd (Or.inl h') h, by rw [hKc u h1] at h2; omega, absurd (Or.inr h') h,
            absurd rfl h']
      · simp only [hd, false_and, false_or, ne_eq]
        by_cases hu : (d, u) ∈ P'
        · simp [hG1 hd hu, hu]; omega
        · simp [hG2 hd hu, hu]; split <;> omega
    have hd₂ : Disjoint (insert (c, qb) B) (insert (c, pa) S) :=
      disjoint_of_subset_left (u := P'ᶜ)
        (insert_subset (by simpa using hqb) (filter_subset _ _))
        (disjoint_compl_left.mono_right (insert_subset hpaP (filter_subset _ _)))
    have hPE : ∀ y, y ∉ P' → D.edge y ∉ P' := fun y hy h => hy (hP.edge_mem.1 h)
    rw [e, cutCard_union hd₂ fun y hy h => hPE y
      (by rcases mem_insert.1 hy with rfl | h'; exacts [hqb, mem_compl.1 (mem_filter.1 h').1])
      (by rcases mem_insert.1 h with h' | h'; exacts [h' ▸ hpaP, (mem_filter.1 h').1])]
    have hd₃ : Disjoint ({(c, qb)} : Finset (Fin D.numCrossings × Fin 4)) B :=
      disjoint_singleton_left.2 fun h => by
        have := (mem_filter.1 h).2; rw [hKc qb hqb] at this; omega
    have hone : D.cutCard {(c, qb)} ≤ 1 := (cutCard_le_card _).trans (card_singleton _).le
    have hB1 : D.cutCard (insert (c, qb) B) ≤ 1 := by
      rw [insert_eq]
      rcases hqb' with h | h
      · have := cutCard_union_add_two_le hd₃ (mem_singleton_self _) h
        have : D.cutCard B ≤ 2 := hhK.cut t
        omega
      · rw [union_comm, cutCard_union_of_closed hd₃.symm (cutCard_eq_zero.1 h)]
        exact hone
    have hS1 : D.cutCard (insert (c, pa) S) ≤ 1 := by
      rcases S.eq_empty_or_nonempty with hS0 | ⟨z, hz⟩
      · rw [hS0]; exact (cutCard_le_card _).trans (card_singleton _).le
      obtain ⟨hzP, hzc, hzm⟩ := mem_filter.1 hz
      have hne : ∀ {y}, y ∈ P' → y.1 = c → y = (c, pa) ∨ y = (c, pa + 2) := fun {y} hy hyc => by
        obtain ⟨d, u⟩ := y
        obtain rfl : d = c := hyc
        have : ∀ v u q : Fin 4, (u = v ∨ u = v + 2) → (q = v ∨ q = v + 2) →
            u = q ∨ u = q + 2 := by decide
        rcases this v u pa ((hPc u).1 hy) ((hPc pa).1 hpaP) with e | e <;> simp [e]
      have hEpa : (D.edge (c, pa)).1 ≠ c := fun h => by
        rcases hne (hP _ hpaP).1 h with e | e
        · exact D.edge_ne _ e
        have hα : D.IsCircleUnion π {(c, pa), (c, pa + 2)} := fun y hy => by
          simp only [mem_insert, mem_singleton] at hy ⊢
          rcases hy with rfl | rfl
          · exact ⟨Or.inr e, Or.inr (hopp pa)⟩
          · exact ⟨Or.inl (by rw [← e, D.edge_edge]), Or.inl hxr⟩
        have := (hα.mem_iff_of_rel (hconn _ hpaP z hzP)).1 (by simp)
        simp only [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl <;> exact hzc rfl
      have hpaS : D.edge (c, pa) ∈ S := by
        refine mem_filter.2 ⟨(hP _ hpaP).1, hEpa, lt_of_le_of_lt (hsecond z hzP ?_ ?_) hzm⟩ <;>
          exact fun h => hzc (by rw [h])
      set Lw := P'.filter (hP' · < m - t - 1) with hLw
      have hxLw : (c, pa + 2) ∈ Lw := mem_filter.2 ⟨hxP, lt_of_le_of_lt (hfirst z hzP) hzm⟩
      have hSLw : S ⊆ Lw := fun y hy => mem_filter.2
        ⟨(mem_filter.1 hy).1, (mem_filter.1 hy).2.2⟩
      have hsplit : ∀ y ∈ Lw, y ∈ insert (c, pa) S ∨ y = (c, pa + 2) := fun y hy => by
        obtain ⟨hyP, hym⟩ := mem_filter.1 hy
        by_cases hyc : y.1 = c
        · rcases hne hyP hyc with rfl | rfl
          exacts [Or.inl (mem_insert_self _ _), Or.inr rfl]
        · exact Or.inl (mem_insert_of_mem (mem_filter.2 ⟨hyP, hyc, hym⟩))
      have hleave : ∀ y, y ∈ insert (c, pa) S → D.edge y ∉ insert (c, pa) S →
          y ∈ S ∧ (D.edge y ∉ Lw ∨ y = D.edge (c, pa + 2)) := fun y hy hy' => by
        rcases mem_insert.1 hy with rfl | hyS
        · exact absurd (mem_insert_of_mem hpaS) hy'
        · refine ⟨hyS, ?_⟩
          by_contra hno
          push Not at hno
          rcases hsplit _ hno.1 with h | h
          · exact hy' h
          · exact hno.2 (by rw [← h, D.edge_edge])
      by_cases hEx : D.edge (c, pa + 2) ∈ Lw
      · have hall : ∀ y ∈ P', y ∈ Lw := fun y hy =>
          mem_filter.2 ⟨hy, lt_of_le_of_lt (hlast y hy) (mem_filter.1 hEx).2⟩
        refine (card_le_card (t := {D.edge (c, pa + 2)}) fun y hy => ?_).trans (card_singleton _).le
        obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
        obtain ⟨hyS, h | h⟩ := hleave y hy1 hy2
        · exact absurd (hall _ (hP _ (mem_filter.1 hyS).1).1) h
        · exact mem_singleton.2 h
      · have hx : (c, pa + 2) ∈ Lw.filter fun y => D.edge y ∉ Lw := mem_filter.2 ⟨hxLw, hEx⟩
        have hsub : (insert (c, pa) S).filter (fun y => D.edge y ∉ insert (c, pa) S) ⊆
            (Lw.filter fun y => D.edge y ∉ Lw).erase (c, pa + 2) := fun y hy => by
          obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
          obtain ⟨hyS, h | h⟩ := hleave y hy1 hy2
          · exact mem_erase.2 ⟨fun e => (mem_filter.1 hyS).2.1 (by rw [e]),
              mem_filter.2 ⟨hSLw hyS, h⟩⟩
          · exact absurd (h ▸ hSLw hyS) hEx
        have h1 := card_le_card hsub
        rw [card_erase_of_mem hx] at h1
        have h2 : D.cutCard Lw ≤ 2 := hh'.cut _
        change (Lw.filter fun y => D.edge y ∉ Lw).card ≤ 2 at h2
        change ((insert (c, pa) S).filter fun y => D.edge y ∉ insert (c, pa) S).card ≤ 1
        omega
    omega
  · simp only [heightPattern, levelHeight]
    have e0 : G (d, 0) = _ := if_neg hdc
    have e1 : G (d, 1) = _ := if_neg hdc
    refine decide_eq_decide.2 ?_
    rw [e0, e1]
    by_cases h0 : (d, 0) ∈ P' <;> by_cases h1 : (d, 1) ∈ P'
    · exact absurd ⟨h0, h1⟩ (hsimple d hd)
    all_goals
      simp only [h0, h1, if_true, if_false]
    · have := hKne (y := (d, 1)) hdc h1
      have := hNb _ h0
      split <;> omega
    · have := hKne (y := (d, 0)) hdc h0
      have := hNb _ h1
      split <;> omega
    · have := hKne (y := (d, 0)) hdc h0
      have := hKne (y := (d, 1)) hdc h1
      split <;> split <;> omega

end UnorientedDiagram

end Canon
