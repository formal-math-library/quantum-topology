import Canon.Other.Proofs.Knot.Diagram.Reidemeister
import Canon.Other.Proofs.Lemmas.Knot.Erasure
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.Triangle
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.Value

/-!
# Invariance of the skein value under the Reidemeister moves

The crossings removed by a first or second move are ascending along some traversal whatever
happens elsewhere, so they may be replaced by markers and left out. The third move is a slide of
a triangle of the state. Hence the skein value of planar codes is invariant under oriented
Reidemeister equivalence.
-/

noncomputable section

namespace Canon

namespace SkeinState

variable {X : Type*} [Finite X] {σ : Equiv.Perm (X × Bool)} {P : Finset X} {o : X → Bool}

/-- Crossings whose lower visits follow one another are ascending along some traversal. -/
lemma exists_isAscending_of_isPath {v w : X × Bool} {l : List (X × Bool)}
    (hl : IsPath σ v l w) (hnd : l.Nodup) (hP : ∀ x ∈ P, (x, !o x) ∈ l)
    (hunder : ∀ a ∈ l, a.2 = !o a.1) : ∃ ts, IsTraversal σ ts ∧ IsAscending P o ts.flatten := by
  rcases eq_or_ne l [] with rfl | hne
  · obtain ⟨ts, hts⟩ := exists_isTraversal σ
    exact ⟨ts, hts, List.pairwise_iff_forall_sublist.2 fun {a b} _ _ ha =>
      absurd (hP _ ha) (by simp)⟩
  obtain ⟨r, hb, hbn⟩ := exists_block_extending hl hne hnd
  obtain ⟨R, hts⟩ := exists_isTraversal_append (ts := [l ++ r]) (by simpa using hb)
    (by simpa using hbn)
  refine ⟨[l ++ r] ++ R, hts, ?_⟩
  have hflat : ([l ++ r] ++ R).flatten = l ++ (r ++ R.flatten) := by simp
  have hnd' := hts.nodup
  rw [hflat] at hnd' ⊢
  have hover : ∀ b ∈ r ++ R.flatten, b.1 ∈ P → o b.1 = b.2 := fun b hb hbP => by
    by_contra hne'
    obtain ⟨x, c⟩ := b
    obtain rfl : c = !o x := Bool.eq_not.2 (Ne.symm hne')
    exact (List.nodup_append.1 hnd').2.2 _ (hP x hbP) _ hb rfl
  refine List.pairwise_append.2 ⟨?_, ?_, fun a _ b hb he ha => ?_⟩
  · exact (hnd.imp_of_mem fun {a b} ha hb hne he _ =>
      absurd (Prod.ext he (by rw [hunder a ha, hunder b hb, he])) hne)
  · exact hnd'.of_append_right.imp_of_mem fun {a b} _ hb _ he ha => by
      rw [he] at ha ⊢; exact hover b hb ha
  · rw [he] at ha ⊢; exact hover b hb ha

end SkeinState

namespace LinkDiagram

open SkeinState (IsPath IsTraversal IsAscending IsFlat IsReturn FirstHit)

variable {R : Type*} [CommRing R] {v : Rˣ} {z : R} {g : ℕ → R}
  (hg : ∀ c, 1 ≤ c → z * g (c + 1) = ((↑v⁻¹ : R) - v) * g c)

/-- The value of a planar code may be computed with its crossings renamed. -/
lemma skeinValue_eq_skeinFunction {D : LinkDiagram} (hD : D.IsPlanar) {m : ℕ}
    (e : Fin D.numCrossings ≃ Fin m) {σ : Equiv.Perm (Fin m × Bool)}
    (hσ : ∀ w, σ (Prod.map e id w) = Prod.map e id (D.visitPerm w)) {o : Fin m → Bool}
    (ho : ∀ c, o (e c) = D.upperVisit c) :
    IsFlat σ Finset.univ ∧
      skeinFunction hg m D.numFreeCircles σ Finset.univ o = skeinValue hg D := by
  classical
  have hflat := D.isFlat_visitPerm hD
  have hret : IsReturn σ D.visitPerm e := fun w => ⟨[], hσ w, by simp⟩
  have hmap : (Finset.univ : Finset (Fin D.numCrossings)).map ⟨e, e.injective⟩ = Finset.univ :=
    Finset.eq_univ_iff_forall.2 fun x => Finset.mem_map.2 ⟨e.symm x, by simp, by simp⟩
  have hS : IsFlat σ Finset.univ := hmap ▸ IsFlat.of_isReturn hret e.injective hflat
  refine ⟨hS, ?_⟩
  have hcard : (Finset.univ : Finset (Fin D.numCrossings)).card ≤ m := by
    simpa using (Fintype.card_congr e).le
  have := (isSkeinFunction_skeinFunction hg m D.numFreeCircles).eq_of_isReturn
    (isSkeinFunction_skeinFunction hg D.numCrossings D.numFreeCircles) e.injective
    (E := []) (fun k => by simp) (by simp) (by simp) (by simp)
    (fun a _ => ⟨(e.symm a.1, a.2), [], by simp [IsPath, Prod.map], by simp⟩) hret
    (hmap.symm ▸ hS) hflat hcard (by simp) o
  rw [hmap, show o ∘ e = D.upperVisit from funext ho] at this
  exact this

section Erasure

variable {D D' : LinkDiagram} {S : Finset (Fin D.numCrossings)}
  {e : Fin D'.numCrossings → Fin D.numCrossings}

/-- A path through crossings of `S` alone joins its ends inside `S`. -/
lemma throughSetoid_of_isPath {a b : Fin D.numCrossings × Bool}
    {l : List (Fin D.numCrossings × Bool)} (hl : IsPath D.visitPerm a l b)
    (hS : ∀ u ∈ l, u.1 ∈ S) : D.throughSetoid S (D.visitIn a) (D.visitIn b) := by
  induction l generalizing a with
  | nil =>
    obtain rfl : a = b := hl
    exact .refl _
  | cons u l ih =>
    obtain ⟨rfl, hl⟩ := hl
    refine .trans _ _ _ ?_ (ih hl fun c hc => hS c (List.mem_cons_of_mem u hc))
    refine .trans _ (D.visitOut u) _ (.rel _ _ (Or.inr ?_))
      (.rel _ _ (Or.inl (D.visitIn_visitPerm u).symm))
    rw [UnorientedDiagram.passThrough,
      if_pos (show (D.visitIn u).1 ∈ S from hS u (List.mem_cons_self ..)), visitOut_eq_opposite]

/-- Erasure follows the strands. -/
lemma isReturn_of_isErasure (he : D.IsErasure S D'.toUnorientedDiagram e)
    (hs : ∀ x, D'.isPositive x = D.isPositive (e x)) :
    IsReturn D.visitPerm D'.visitPerm e := by
  intro w
  obtain ⟨u, hu⟩ := SkeinState.exists_firstHit_of_sameCycle (ι := e) (u := w)
    (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl D.visitPerm (Prod.map e id w)))
  suffices D'.visitPerm w = u by rwa [this]
  obtain ⟨l, hl, hav⟩ := hu
  have hthrough : D.throughSetoid S (D.visitOut (Prod.map e id w))
      (D.visitIn (Prod.map e id u)) := by
    refine .trans _ _ _ (.rel _ _ (Or.inl (D.visitIn_visitPerm _).symm))
      (throughSetoid_of_isPath hl fun a ha => ?_)
    by_contra hc
    exact hav a ha ((he.mem_range _).2 hc)
  have hin : Prod.map e id (D'.visitIn u) = D.visitIn (Prod.map e id u) := by
    simp [visitIn, inSlot, hs]
  have hout : Prod.map e id (D'.visitOut w) = D.visitOut (Prod.map e id w) := by
    simp [visitOut, outSlot, hs]
  have hedge : D'.edge (D'.visitOut w) = D'.visitIn u :=
    he.edge_eq (fun h => by
      simpa [isOutgoing_visitIn, isOutgoing_visitOut] using congrArg D'.isOutgoing h)
      (by rwa [hin, hout])
  show D'.slotVisit (D'.edge (D'.visitOut w)) = u
  rw [hedge, slotVisit_visitIn]

/-- Crossings that are ascending along some traversal whatever the other crossings do may be
erased. -/
theorem skeinValue_eq_of_isErasure (he : D.IsErasure S D'.toUnorientedDiagram e)
    (hs : ∀ x, D'.isPositive x = D.isPositive (e x)) (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    (hT : ∀ σ : Equiv.Perm (Fin D.numCrossings × Bool),
      (∀ w : Fin D.numCrossings × Bool, w.1 ∈ S → σ w = D.visitPerm w) →
      ∃ ts, IsTraversal σ ts ∧ IsAscending S D.upperVisit ts.flatten) :
    skeinValue hg D = skeinValue hg D' := by
  classical
  have hret := isReturn_of_isErasure he hs
  have hflat := D.isFlat_visitPerm hD
  have hflat' := D'.isFlat_visitPerm hD'
  have hmap : (Finset.univ : Finset (Fin D'.numCrossings)).map ⟨e, he.injective⟩ = Sᶜ := by
    ext c
    simpa using he.mem_range c
  have hU : IsFlat D.visitPerm Sᶜ := hmap ▸ IsFlat.of_isReturn hret he.injective hflat'
  have hF := isSkeinFunction_skeinFunction hg D.numCrossings D.numFreeCircles
  have hcomp : Finset.univ \ Sᶜ = S := by simp [Finset.compl_eq_univ_sdiff]
  rw [skeinValue, hF.eq_deaden hflat hU (Finset.subset_univ _) (by simp) (fun σ hσ => by
    rw [hcomp]
    exact hT σ fun w hw => hσ w (by simpa using hw))]
  obtain ⟨E, hE, hnd, hav, hhit⟩ := hret.exists_avoiding
  have hcount := hret.numCycles_eq he.injective hE hnd hav hhit
  have hcomps := he.numComponents_eq
  rw [D.numComponents_eq_numCycles, D'.numComponents_eq_numCycles] at hcomps
  have := hF.eq_of_isReturn
    (isSkeinFunction_skeinFunction hg D'.numCrossings D'.numFreeCircles) he.injective
    (fun k => congrArg g (show k + E.length + D.numFreeCircles = k + D'.numFreeCircles by omega))
    hE hnd hav hhit hret (hmap.symm ▸ hU) hflat'
    (by simpa using (Fintype.card_le_of_injective e he.injective)) (by simp) D.upperVisit
  rw [hmap] at this
  rw [this, show D.upperVisit ∘ e = D'.upperVisit from funext fun x => by
    simp [upperVisit, hs]]
  rfl

end Erasure

variable {D D' : LinkDiagram}

/-- An even slot belongs to the lower visit of its crossing. -/
lemma slotVisit_of_even {x : Fin D.numCrossings × Fin 4} (h : (x.2 : ℕ) % 2 = 0) :
    D.slotVisit x = (x.1, !D.upperVisit x.1) := by
  simp [slotVisit, upperVisit, h]

/-- An odd slot belongs to the upper visit of its crossing. -/
lemma slotVisit_of_odd {x : Fin D.numCrossings × Fin 4} (h : (x.2 : ℕ) % 2 = 1) :
    D.slotVisit x = (x.1, D.upperVisit x.1) := by
  simp [slotVisit, upperVisit, h]

/-- Of the visits at the two ends of an edge one follows the other. -/
lemma visitPerm_of_edge {x y : Fin D.numCrossings × Fin 4} (h : D.edge x = y) :
    D.visitPerm (D.slotVisit x) = D.slotVisit y ∨ D.visitPerm (D.slotVisit y) = D.slotVisit x := by
  cases hx : D.isOutgoing x
  · refine Or.inr ?_
    rw [D.visitPerm_slotVisit (by rw [← h, isOutgoing_edge, hx]; rfl), ← h, D.edge_edge]
  · exact Or.inl (by rw [D.visitPerm_slotVisit hx, h])

/-- The skein value does not change under isomorphism. -/
theorem skeinValue_eq_of_isIso (h : D.IsIso D') (hD : D.IsPlanar) :
    skeinValue hg D = skeinValue hg D' := by
  obtain ⟨hfree, φ, hsign, hedge⟩ := h
  have hvisit : ∀ x, D'.slotVisit (Prod.map φ id x) = Prod.map φ id (D.slotVisit x) := fun x => by
    simp [slotVisit, hsign]
  have hout : ∀ w, D'.visitOut (Prod.map φ id w) = Prod.map φ id (D.visitOut w) := fun w => by
    simp [visitOut, outSlot, hsign]
  have h := (skeinValue_eq_skeinFunction hg hD φ (σ := D'.visitPerm) (o := D'.upperVisit)
    (fun w => ?_) fun c => by simp [upperVisit, hsign]).2
  · rw [hfree] at h
    exact h.symm
  show D'.slotVisit (D'.edge (D'.visitOut (Prod.map φ id w))) = _
  rw [hout, ← hedge, hvisit]
  rfl

/-- The skein value does not change under the first move. -/
theorem skeinValue_eq_of_isReidemeisterOne (h : D.IsReidemeisterOne D') (hD : D.IsPlanar)
    (hD' : D'.IsPlanar) : skeinValue hg D = skeinValue hg D' := by
  obtain ⟨c, s, e, -, he, hs⟩ := h
  refine skeinValue_eq_of_isErasure hg he hs hD hD' fun σ _ =>
    SkeinState.exists_isAscending_of_isPath (l := [(c, !D.upperVisit c)])
      (v := (c, !D.upperVisit c)) ⟨rfl, rfl⟩ (List.nodup_singleton _) ?_ ?_ <;> simp

/-- The skein value does not change under the second move. -/
theorem skeinValue_eq_of_isReidemeisterTwo (h : D.IsReidemeisterTwo D') (hD : D.IsPlanar)
    (hD' : D'.IsPlanar) : skeinValue hg D = skeinValue hg D' := by
  obtain ⟨c, d, s, t, e, ⟨hcd, h₁, h₂, hpar⟩, he, hs⟩ := h
  obtain ⟨r, q, hr, hq, hrq⟩ : ∃ r q : Fin 4, (r : ℕ) % 2 = 0 ∧ (q : ℕ) % 2 = 0 ∧
      D.edge (c, r) = (d, q) := by
    rcases Nat.mod_two_eq_zero_or_one (s : ℕ) with hs₀ | hs₁
    · exact ⟨s, t, hs₀, hpar ▸ hs₀, h₁⟩
    · refine ⟨s + 3, t + 1, ?_, ?_, h₂⟩
      · clear h₁ h₂ hpar; revert s; decide
      · have ht₁ : (t : ℕ) % 2 = 1 := hpar ▸ hs₁
        clear h₁ h₂ hpar; revert t; decide
  have hvc := D.slotVisit_of_even (x := (c, r)) hr
  have hvd := D.slotVisit_of_even (x := (d, q)) hq
  refine skeinValue_eq_of_isErasure hg he hs hD hD' fun σ hσ => ?_
  rcases visitPerm_of_edge hrq with hst | hst <;> rw [hvc, hvd] at hst
  · refine SkeinState.exists_isAscending_of_isPath
      (l := [(c, !D.upperVisit c), (d, !D.upperVisit d)]) (v := (c, !D.upperVisit c))
      ⟨rfl, ((hσ _ (by simp)).trans hst).symm, rfl⟩ (by simp [hcd]) ?_ ?_ <;> simp
  · refine SkeinState.exists_isAscending_of_isPath
      (l := [(d, !D.upperVisit d), (c, !D.upperVisit c)]) (v := (d, !D.upperVisit d))
      ⟨rfl, ((hσ _ (by simp)).trans hst).symm, rfl⟩ (by simp [hcd.symm]) ?_ ?_ <;> simp

/-- Two slots belong to the same visit exactly when they are equal or opposite. -/
lemma slotVisit_eq_iff {x y : Fin D.numCrossings × Fin 4} :
    D.slotVisit x = D.slotVisit y ↔ x = y ∨ x = D.opposite y := by
  obtain ⟨c, s⟩ := x
  obtain ⟨d, t⟩ := y
  rcases eq_or_ne c d with rfl | hcd
  · cases hP : D.isPositive c <;>
      simp [slotVisit, hP, UnorientedDiagram.opposite] <;> revert s t <;> decide
  · simp [slotVisit, UnorientedDiagram.opposite, hcd]

/-- Sliding the ends at one side of a triangle exchanges two visits and keeps the directions. -/
lemma slide_side {a b : Fin D.numCrossings} (hab : a ≠ b) {s t : Fin 4}
    (h : D.edge (a, s) = (b, t)) (x : Fin D.numCrossings × Fin 4) :
    D.slotVisit (Equiv.swap (a, s + 2) (b, t) (Equiv.swap (a, s) (b, t + 2) x)) =
        Equiv.swap (D.slotVisit (a, s)) (D.slotVisit (b, t)) (D.slotVisit x) ∧
      D.isOutgoing (Equiv.swap (a, s + 2) (b, t) (Equiv.swap (a, s) (b, t + 2) x)) =
        D.isOutgoing x := by
  have hout : D.isOutgoing (b, t) = !D.isOutgoing (a, s) := by rw [← h, isOutgoing_edge]
  have oa : D.isOutgoing (a, s + 2) = !D.isOutgoing (a, s) := isOutgoing_opposite D (a, s)
  have ob : D.isOutgoing (b, t + 2) = !D.isOutgoing (b, t) := isOutgoing_opposite D (b, t)
  have va : D.slotVisit (a, s + 2) = D.slotVisit (a, s) := D.slotVisit_opposite (a, s)
  have vb : D.slotVisit (b, t + 2) = D.slotVisit (b, t) := D.slotVisit_opposite (b, t)
  have hs : ∀ r : Fin 4, r + 2 ≠ r := by decide
  by_cases hA : x = (a, s) ∨ x = (a, s + 2)
  · rcases hA with rfl | rfl
    · simp [Equiv.swap_apply_def, hab.symm, hs, vb, ob, hout]
    · simp [Equiv.swap_apply_def, hab, hs, va, oa, hout]
  by_cases hB : x = (b, t) ∨ x = (b, t + 2)
  · have hne : D.slotVisit (b, t) ≠ D.slotVisit (a, s) := fun e =>
      hab (congrArg Prod.fst e).symm
    rcases hB with rfl | rfl
    · simp [Equiv.swap_apply_def, hab.symm, (hs t).symm, va, oa, hout]
    · simp [Equiv.swap_apply_def, hab, vb, ob, hout]
  simp only [not_or] at hA hB
  have hna : D.slotVisit x ≠ D.slotVisit (a, s) := fun e =>
    (slotVisit_eq_iff.1 e).elim hA.1 hA.2
  have hnb : D.slotVisit x ≠ D.slotVisit (b, t) := fun e =>
    (slotVisit_eq_iff.1 e).elim hB.1 hB.2
  rw [Equiv.swap_apply_of_ne_of_ne hA.1 hB.2, Equiv.swap_apply_of_ne_of_ne hA.2 hB.1,
    Equiv.swap_apply_of_ne_of_ne hna hnb]
  exact ⟨rfl, rfl⟩

/-- The skein value does not change under the third move. -/
theorem skeinValue_eq_of_isReidemeisterThree (h : D.IsReidemeisterThree D') (hD : D.IsPlanar)
    (hD' : D'.IsPlanar) : skeinValue hg D = skeinValue hg D' := by
  obtain ⟨hfree, a, b, c, s, t, u, e, ⟨hab, hbc, hca, h₁, h₂, h₃, hs, ht⟩, hsign, hedge⟩ := h
  set o := D.upperVisit
  have hpar : ∀ r : Fin 4, ((r : ℕ) % 2 = 1 → ((r + 1 : Fin 4) : ℕ) % 2 = 0 ∧
      ((r + 3 : Fin 4) : ℕ) % 2 = 0) ∧ ((r : ℕ) % 2 = 0 → ((r + 1 : Fin 4) : ℕ) % 2 = 1) := by
    decide
  have ht₁ := ((hpar t).1 ht).1
  have hs₃ := ((hpar s).1 hs).2
  have vA : D.slotVisit (a, s) = (a, o a) := slotVisit_of_odd hs
  have vB : D.slotVisit (b, t) = (b, o b) := slotVisit_of_odd ht
  have vB' : D.slotVisit (b, t + 1) = (b, !o b) := slotVisit_of_even ht₁
  have vA' : D.slotVisit (a, s + 3) = (a, !o a) := slotVisit_of_even hs₃
  have a₁ := visitPerm_of_edge h₁
  have a₂ := visitPerm_of_edge h₂
  have a₃ := visitPerm_of_edge h₃
  rw [vA, vB] at a₁
  rw [vB'] at a₂
  rw [vA'] at a₃
  obtain ⟨p, q, r, hpq, hqr, hrp, hπ, hT, hM, hB⟩ : ∃ p q r, p ≠ q ∧ q ≠ r ∧ r ≠ p ∧
      (∀ w, SkeinState.slidePerm p q r o w =
        Equiv.swap (a, o a) (b, o b) (Equiv.swap (b, !o b) (D.slotVisit (c, u))
          (Equiv.swap (D.slotVisit (c, u + 1)) (a, !o a) w))) ∧
      (D.visitPerm (p, o p) = (q, o q) ∨ D.visitPerm (q, o q) = (p, o p)) ∧
      (D.visitPerm (p, !o p) = (r, o r) ∨ D.visitPerm (r, o r) = (p, !o p)) ∧
      (D.visitPerm (q, !o q) = (r, !o r) ∨ D.visitPerm (r, !o r) = (q, !o q)) := by
    rcases Nat.mod_two_eq_zero_or_one (u : ℕ) with hu | hu
    · have hu₁ := (hpar u).2 hu
      rw [slotVisit_of_even (x := (c, u)) hu] at a₂ ⊢
      rw [slotVisit_of_odd (x := (c, u + 1)) hu₁] at a₃ ⊢
      refine ⟨a, b, c, hab, hbc, hca, fun w => ?_, a₁, a₃.symm, a₂⟩
      rw [SkeinState.slidePerm, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        Equiv.swap_comm (c, o c)]
      congr 1
      rw [(Equiv.swap (b, !o b) (c, !o c)).injective.map_swap,
        Equiv.swap_apply_of_ne_of_ne (a := ((b, !o b) : Fin D.numCrossings × Bool))
          (x := (a, !o a)) (by simp [hab]) (by simp [hca.symm]),
        Equiv.swap_apply_of_ne_of_ne (a := ((b, !o b) : Fin D.numCrossings × Bool))
          (x := (c, o c)) (by simp [hbc.symm]) (by simp)]
    · have hu₁ := ((hpar u).1 hu).1
      rw [slotVisit_of_odd (x := (c, u)) hu] at a₂ ⊢
      rw [slotVisit_of_even (x := (c, u + 1)) hu₁] at a₃ ⊢
      refine ⟨b, a, c, hab.symm, hca.symm, hbc.symm, fun w => ?_, a₁.symm, a₂, a₃.symm⟩
      rw [SkeinState.slidePerm, Equiv.swap_comm (b, o b), Equiv.swap_comm (a, !o a) (c, !o c)]
      rfl
  have e₁ : ∀ r : Fin 4, r + 1 + 2 = r + 3 ∧ r + 3 + 2 = r + 1 := by decide
  have hτ : ∀ x, D.slotVisit (D.triangleSlide a b c s t u x) =
        SkeinState.slidePerm p q r o (D.slotVisit x) ∧
      D.isOutgoing (D.triangleSlide a b c s t u x) = D.isOutgoing x := fun x => by
    have S₁ := slide_side hab h₁
    have S₂ := slide_side hbc h₂
    have S₃ := slide_side hca h₃
    simp only [e₁] at S₂ S₃
    simp only [UnorientedDiagram.triangleSlide, Equiv.Perm.mul_apply]
    rw [(S₁ _).1, (S₁ _).2, (S₂ _).1, (S₂ _).2, (S₃ _).1, (S₃ _).2, hπ, vA, vB, vB', vA']
    exact ⟨rfl, rfl⟩
  set π := SkeinState.slidePerm p q r o
  have hππ : ∀ w, π (π w) = w := SkeinState.slidePerm_slidePerm hpq hqr hrp
  have hvisit : ∀ x, D'.slotVisit (Prod.map e id x) = Prod.map e id (D.slotVisit x) := fun x => by
    simp [slotVisit, hsign]
  have hout : ∀ w, D'.visitOut (Prod.map e id w) = Prod.map e id (D.visitOut w) := fun w => by
    simp [visitOut, outSlot, hsign]
  have hconj : ∀ w, D'.visitPerm (Prod.map e id (π w)) = Prod.map e id (π (D.visitPerm w)) := by
    intro w
    have hx : D.visitOut (π w) = D.triangleSlide a b c s t u (D.visitOut w) := by
      have e₂ := (hτ (D.visitOut w)).1
      rw [slotVisit_visitOut] at e₂
      rw [← e₂, D.visitOut_slotVisit (by rw [(hτ _).2, isOutgoing_visitOut])]
    show D'.slotVisit (D'.edge (D'.visitOut (Prod.map e id (π w)))) = _
    rw [hout, hx, ← hedge, hvisit, (hτ _).1]
    rfl
  let σ' : Equiv.Perm (Fin D.numCrossings × Bool) := π * D.visitPerm * π
  have hσ' : ∀ w, σ' (π w) = π (D.visitPerm w) := fun w => by simp [σ', hππ]
  have hσ'' : ∀ w, σ' (Prod.map e.symm id w) = Prod.map e.symm id (D'.visitPerm w) := fun w => by
    have h := congrArg (Prod.map e.symm id) (hconj (π (Prod.map e.symm id w)))
    simp only [hππ, Prod.map_map, Equiv.symm_comp_self, Equiv.self_comp_symm,
      Function.comp_id, Prod.map_id, id] at h
    simpa [σ'] using h.symm
  obtain ⟨hflat', hval⟩ := skeinValue_eq_skeinFunction hg hD' e.symm hσ'' (o := o) fun d => by
    show (!D.isPositive (e.symm d)) = !D'.isPositive d
    rw [← hsign, e.apply_symm_apply]
  rw [← hval, hfree]
  exact (isSkeinFunction_skeinFunction hg D.numCrossings D.numFreeCircles).eq_of_slide
    hpq hqr hrp hσ' (D.isFlat_visitPerm hD) hflat' (by simp) hT hM hB

/-- The skein value of planar codes is invariant under Reidemeister equivalence. -/
theorem skeinValue_eq_of_reidemeisterEquiv (h : D.ReidemeisterEquiv D') :
    (D.IsPlanar ↔ D'.IsPlanar) ∧ (D.IsPlanar → skeinValue hg D = skeinValue hg D') := by
  induction h with
  | rel x y r =>
    rcases r with h | ⟨x', y', h₁, h₂, hx', hy', hR⟩
    · exact ⟨h.toUnoriented.isPlanar_iff, skeinValue_eq_of_isIso hg h⟩
    · have hx := h₁.toUnoriented.isPlanar_iff.2 hx'
      have hy := h₂.toUnoriented.isPlanar_iff.2 hy'
      refine ⟨iff_of_true hx hy, fun _ => ?_⟩
      rw [skeinValue_eq_of_isIso hg h₁ hx, skeinValue_eq_of_isIso hg h₂ hy]
      rcases hR with (h | h | h) | (h | h | h)
      · exact skeinValue_eq_of_isReidemeisterOne hg h hx' hy'
      · exact skeinValue_eq_of_isReidemeisterTwo hg h hx' hy'
      · exact skeinValue_eq_of_isReidemeisterThree hg h hx' hy'
      · exact (skeinValue_eq_of_isReidemeisterOne hg h hy' hx').symm
      · exact (skeinValue_eq_of_isReidemeisterTwo hg h hy' hx').symm
      · exact (skeinValue_eq_of_isReidemeisterThree hg h hy' hx').symm
  | refl x => exact ⟨Iff.rfl, fun _ => rfl⟩
  | symm x y _ ih => exact ⟨ih.1.symm, fun hy => (ih.2 (ih.1.2 hy)).symm⟩
  | trans x y z _ _ ih₁ ih₂ =>
    exact ⟨ih₁.1.trans ih₂.1, fun hx => (ih₁.2 hx).trans (ih₂.2 (ih₁.1.1 hx))⟩

end LinkDiagram

end Canon
