/-
Removing the loop edges at a material vertex.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.FullFaces

/-!
# Loop edges at a vertex

At a vertex without full faces a tetrahedron has at most two corners, so at most one loop edge.  A
2–3 move across a face through a loop edge lowers the number of such corner pairs.  Where there is
no such move the edge has degree one; thickening its tetrahedron gives it degree three and a 3–2
move removes it.  So it is enough to relate the positions at material vertices that meet every
tetrahedron once.
-/

open Equiv

namespace TetrahedralGluing

variable {σ σ' τ : Type}

/-- The two ends, two corners of one tetrahedron, are both at the vertex. -/
def IsLoopPair (K : TetrahedralGluing σ) (w : K.EndPair) (x : σ × Fin 4 × Fin 4) : Prop :=
  K.cornerClass (x.1, x.2.1) = w ∧ K.cornerClass (x.1, x.2.2) = w ∧ x.2.1 ≠ x.2.2

/-- The number of loop pairs at a vertex. -/
noncomputable def loopCount (K : TetrahedralGluing σ) (w : K.EndPair) : ℕ :=
  Nat.card {x // K.IsLoopPair w x}

/-- No tetrahedron has three corners at the vertex. -/
def IsThin (K : TetrahedralGluing σ) (w : K.EndPair) : Prop :=
  ∀ t i j k, K.cornerClass (t, i) = w → K.cornerClass (t, j) = w → K.cornerClass (t, k) = w →
    i = j ∨ i = k ∨ j = k

/-- No tetrahedron has two corners at the vertex. -/
def IsSimpleVertex (K : TetrahedralGluing σ) (w : K.EndPair) : Prop :=
  ∀ t i j, K.cornerClass (t, i) = w → K.cornerClass (t, j) = w → i = j

/-- A vertex without full faces is thin. -/
theorem isThin_of_forall_not_isFullFace {K : TetrahedralGluing σ} {w : K.EndPair}
    (h : ∀ f, ¬K.IsFullFace w f) : K.IsThin w := by
  intro t i j k hi hj hk
  by_contra hne
  push Not at hne
  obtain ⟨l, hl⟩ : ∃ l : Fin 4, ∀ m, m ≠ l → m = i ∨ m = j ∨ m = k := by
    have key : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
        ∃ l, ∀ m, m ≠ l → m = i ∨ m = j ∨ m = k := by decide
    exact key i j k hne.1 hne.2.1 hne.2.2
  refine h (t, l) fun m hm => ?_
  rcases hl m hm with rfl | rfl | rfl <;> assumption

/-- Two other corners of the tetrahedron of a loop pair at a thin vertex. -/
theorem IsThin.exists_others {K : TetrahedralGluing σ} {w : K.EndPair} (hth : K.IsThin w)
    {t : σ} {i j : Fin 4} (hx : K.IsLoopPair w (t, i, j)) :
    ∃ k l, k ≠ l ∧ k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j ∧ K.cornerClass (t, k) ≠ w ∧
      K.cornerClass (t, l) ≠ w ∧ ∀ m, m = i ∨ m = j ∨ m = k ∨ m = l := by
  have key : ∀ i j : Fin 4, i ≠ j →
      ∃ k l : Fin 4, k ≠ l ∧ k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j ∧
        ∀ m, m = i ∨ m = j ∨ m = k ∨ m = l := by decide
  obtain ⟨k, l, h1, h2, h3, h4, h5, h6⟩ := key i j hx.2.2
  refine ⟨k, l, h1, h2, h3, h4, h5, fun h => ?_, fun h => ?_, h6⟩
  · rcases hth t i j k hx.1 hx.2.1 h with e | e | e
    exacts [hx.2.2 e, h2 e.symm, h3 e.symm]
  · rcases hth t i j l hx.1 hx.2.1 h with e | e | e
    exacts [hx.2.2 e, h4 e.symm, h5 e.symm]

section Relabel

variable (K : TetrahedralGluing σ) (e : σ ≃ σ') (π : σ → Perm (Fin 4)) (w : K.EndPair)

/-- Relabelling keeps thin vertices thin. -/
theorem isThin_relabel : (K.relabel e π).IsThin (K.relabelEndPair e π w) ↔ K.IsThin w := by
  refine ⟨fun h t i j k hi hj hk => ?_, fun h t i j k hi hj hk => ?_⟩
  · refine (h (e t) (π t i) (π t j) (π t k) ?_ ?_ ?_).imp (fun h => (π t).injective h)
      (Or.imp (fun h => (π t).injective h) fun h => (π t).injective h)
    all_goals rw [cornerClass_relabel (c := (t, _))]
    exacts [congrArg _ hi, congrArg _ hj, congrArg _ hk]
  · obtain ⟨t, rfl⟩ := e.surjective t
    obtain ⟨i, rfl⟩ := (π t).surjective i
    obtain ⟨j, rfl⟩ := (π t).surjective j
    obtain ⟨k, rfl⟩ := (π t).surjective k
    rw [cornerClass_relabel (c := (t, _))] at hi hj hk
    exact (h t i j k ((K.relabelEndPair e π).injective hi) ((K.relabelEndPair e π).injective hj)
      ((K.relabelEndPair e π).injective hk)).imp (congrArg _) (Or.imp (congrArg _) (congrArg _))

/-- Relabelling carries loop pairs to loop pairs. -/
theorem isLoopPair_relabel (x : σ × Fin 4 × Fin 4) :
    (K.relabel e π).IsLoopPair (K.relabelEndPair e π w) (pairMap e π x) ↔ K.IsLoopPair w x :=
  and_congr ((K.relabelEndPair e π).apply_eq_iff_eq (x := K.cornerClass (x.1, x.2.1)) (y := w))
    (and_congr ((K.relabelEndPair e π).apply_eq_iff_eq (x := K.cornerClass (x.1, x.2.2)) (y := w))
      (π x.1).injective.ne_iff)

/-- Relabelling keeps the number of loop pairs. -/
theorem loopCount_relabel :
    (K.relabel e π).loopCount (K.relabelEndPair e π w) = K.loopCount w := by
  let c : σ × Fin 4 × Fin 4 ≃ σ' × Fin 4 × Fin 4 :=
    { toFun := pairMap e π
      invFun := fun x =>
        (e.symm x.1, (π (e.symm x.1))⁻¹ x.2.1, (π (e.symm x.1))⁻¹ x.2.2)
      left_inv := fun x => by simp [pairMap]
      right_inv := fun x => by simp [pairMap] }
  exact (Nat.card_congr (c.subtypeEquiv fun x => (K.isLoopPair_relabel e π w x).symm)).symm

end Relabel

section Assemble

variable {α α' B ι : Type} [DecidableEq α] {P : Patch α B} {Q : Patch α' B}
  {Rep : Patch.Replacement P Q ι} (C : Context τ B) (hm : Rep.merged = [])

omit [DecidableEq α] in
/-- The loop pairs split between the surroundings and the patch. -/
theorem loopCount_sum [Finite τ] [Finite α] (K : TetrahedralGluing (τ ⊕ α)) (w : K.EndPair) :
    K.loopCount w = Nat.card {x : τ × Fin 4 × Fin 4 // K.IsLoopPair w (.inl x.1, x.2)} +
      Nat.card {x : α × Fin 4 × Fin 4 // K.IsLoopPair w (.inr x.1, x.2)} := by
  rw [← Nat.card_sum]
  exact Nat.card_congr (((Equiv.sumProdDistrib τ α (Fin 4 × Fin 4)).subtypeEquiv (p := fun x =>
    K.IsLoopPair w x) (q := Sum.elim (fun x => K.IsLoopPair w (.inl x.1, x.2))
      fun x => K.IsLoopPair w (.inr x.1, x.2)) fun ⟨t, p⟩ => by rcases t with t | t <;> rfl).trans
    Equiv.subtypeSum)

/-- The vertex at a corner of the new patch is that at its label. -/
theorem cornerClass_label (T : Patch.Replacement.Tally Rep) (d : α' × Fin 4) {r : α × Fin 4}
    (h : T.label d = some r) :
    (Q.assemble C).cornerClass (.inr d.1, d.2) =
      Rep.oldClass C ((P.assemble C).cornerClass (.inr r.1, r.2)) :=
  ((T.label_near d r h).innerPair_eq C).symm

include hm in
/-- Off the patch the loop pairs are those of before. -/
theorem isLoopPair_inl (w : (P.assemble C).EndPair) (x : τ × Fin 4 × Fin 4) :
    (Q.assemble C).IsLoopPair (Rep.oldClass C w) (.inl x.1, x.2) ↔
      (P.assemble C).IsLoopPair w (.inl x.1, x.2) := by
  have hinj := Rep.oldClass_injective C hm
  have hc : ∀ c : τ × Fin 4, (Q.assemble C).cornerClass (.inl c.1, c.2) =
      Rep.oldClass C ((P.assemble C).cornerClass (.inl c.1, c.2)) := fun _ => rfl
  simp only [IsLoopPair, hc (x.1, _), hinj.eq_iff]

include hm in
/-- A thin vertex stays thin when the new tetrahedra have no three corners there. -/
theorem IsThin.replace {w : (P.assemble C).EndPair} (h : (P.assemble C).IsThin w)
    (hnew : ∀ (t : α') (i j k : Fin 4),
      (Q.assemble C).cornerClass (.inr t, i) = Rep.oldClass C w →
      (Q.assemble C).cornerClass (.inr t, j) = Rep.oldClass C w →
      (Q.assemble C).cornerClass (.inr t, k) = Rep.oldClass C w → i = j ∨ i = k ∨ j = k) :
    (Q.assemble C).IsThin (Rep.oldClass C w) := by
  rintro (t | t) i j k hi hj hk
  · exact h (.inl t) i j k (Rep.oldClass_injective C hm hi) (Rep.oldClass_injective C hm hj)
      (Rep.oldClass_injective C hm hk)
  · exact hnew t i j k hi hj hk

end Assemble

open Patch

variable {R : ∀ ⦃σ : Type⦄, TetrahedralGluing σ → σ × Fin 4 × Fin 4 → σ × Fin 4 × Fin 4 → Prop}

/-- A 2–3 move across a face through a loop edge lowers the number of loop pairs. -/
theorem move_at_loop [Finite τ] (C : Context τ (Fin 2 × Fin 3))
    {w : (twoBipyramid.assemble C).EndPair} (hth : (twoBipyramid.assemble C).IsThin w)
    (h0 : (twoBipyramid.assemble C).cornerClass (.inr 0, 0) = w)
    (h1 : (twoBipyramid.assemble C).cornerClass (.inr 0, 1) = w) :
    (threeBipyramid.assemble C).IsThin (bipyramidReplacement.oldClass C w) ∧
      (threeBipyramid.assemble C).loopCount (bipyramidReplacement.oldClass C w) <
        (twoBipyramid.assemble C).loopCount w := by
  classical
  have := Fintype.ofFinite τ
  have same : ∀ c : Fin 4, c ≠ 3 → (twoBipyramid.assemble C).cornerClass (.inr 1, c) =
      (twoBipyramid.assemble C).cornerClass (.inr 0, c) := by
    intro c hc
    have key : ∀ c : Fin 4, c ≠ 3 → twoBipyramid.InnerNear 2 (1, c, c) (0, c, c) := by
      decide +kernel
    exact (key c hc).innerPair_eq C
  have off : ∀ (i : Fin 2) (c : Fin 4), c = 2 ∨ c = 3 →
      (twoBipyramid.assemble C).cornerClass (.inr i, c) ≠ w := by
    intro i c hc hw
    rcases hth (.inr i) 0 1 c (by fin_cases i; exacts [h0, (same 0 (by decide)).trans h0])
      (by fin_cases i; exacts [h1, (same 1 (by decide)).trans h1]) hw with e | e | e <;>
      rcases hc with rfl | rfl <;> simp at e
  have lab : ∀ (k : Fin 3) (c : Fin 4), (threeBipyramid.assemble C).cornerClass (.inr k, c) =
      bipyramidReplacement.oldClass C w → (c = 0 ∨ c = 1) ∧ c ≠ k.castSucc := by
    intro k c h
    by_contra hc
    have key : ∀ (k : Fin 3) (c : Fin 4), ¬((c = 0 ∨ c = 1) ∧ c ≠ k.castSucc) →
        ∃ r : Fin 2 × Fin 4, bipyramidTally.label (k, c) = some r ∧ (r.2 = 2 ∨ r.2 = 3) := by
      decide +kernel
    obtain ⟨r, hr, hr'⟩ := key k c hc
    rw [cornerClass_label C bipyramidTally (k, c) hr] at h
    exact off _ _ hr' (bipyramidReplacement.oldClass_injective C rfl h)
  refine ⟨hth.replace C rfl fun k a b c ha hb hc => ?_, ?_⟩
  · have key : ∀ a b c : Fin 4, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) → (c = 0 ∨ c = 1) →
        a = b ∨ a = c ∨ b = c := by decide
    exact key a b c (lab k a ha).1 (lab k b hb).1 (lab k c hc).1
  rw [loopCount_sum, loopCount_sum]
  simp only [Nat.card_eq_fintype_card]
  refine add_lt_add_of_le_of_lt (le_of_eq (Fintype.card_congr
    (Equiv.subtypeEquivRight (isLoopPair_inl C rfl w)))) ?_
  let φ : {x : Fin 3 × Fin 4 × Fin 4 //
        (threeBipyramid.assemble C).IsLoopPair (bipyramidReplacement.oldClass C w)
          (.inr x.1, x.2)} →
      {x : Fin 2 × Fin 4 × Fin 4 // (twoBipyramid.assemble C).IsLoopPair w (.inr x.1, x.2)} :=
    fun x => ⟨(0, x.1.2), by
      obtain ⟨⟨k, i, j⟩, hi, hj, hne⟩ := x
      refine ⟨?_, ?_, hne⟩
      · rcases (lab k i hi).1 with rfl | rfl <;> assumption
      · rcases (lab k j hj).1 with rfl | rfl <;> assumption⟩
  have hφ : Function.Injective φ := by
    rintro ⟨⟨k, i, j⟩, hi, hj, hne⟩ ⟨⟨k', i', j'⟩, hi', hj', hne'⟩ h
    simp only [φ, Subtype.mk.injEq, Prod.mk.injEq, true_and] at h
    obtain ⟨rfl, rfl⟩ := h
    have key : ∀ (k k' : Fin 3) (i j : Fin 4), (i = 0 ∨ i = 1) → (j = 0 ∨ j = 1) → i ≠ j →
        i ≠ k.castSucc → j ≠ k.castSucc → i ≠ k'.castSucc → j ≠ k'.castSucc → k = k' := by
      decide +kernel
    obtain rfl := key k k' i j (lab k i hi).1 (lab k j hj).1 hne (lab k i hi).2 (lab k j hj).2
      (lab k' i hi').2 (lab k' j hj').2
    rfl
  refine Fintype.card_lt_of_injective_of_notMem φ hφ (b := ⟨(1, 0, 1),
    (same 0 (by decide)).trans h0, (same 1 (by decide)).trans h1, by simp⟩) ?_
  rintro ⟨x, hx⟩
  simp [φ, Subtype.ext_iff] at hx

/-- Faces `1` and `3` of the thickened tetrahedron glued to each other by exchanging the labels
make three tetrahedra around the edge `02`. -/
theorem exists_relabel_thick_eq_threeBipyramid (C : Context τ (Fin 4))
    (hC : C.partner (.inr 1) = .inr 3) (hC' : C.map (.inr 1) = 1) :
    ∃ C' : Context τ (Fin 2 × Fin 3),
      (thickTetrahedron.assemble C).relabel (Equiv.refl _)
          (Sum.elim (fun _ => 1) ![swap 0 3 * swap 2 3, swap 0 3 * swap 2 3 * swap 1 2,
            swap 0 3 * swap 1 3]) =
        threeBipyramid.assemble C' := by
  refine threeBipyramid.exists_eq_assemble _ fun i g hi => ?_
  obtain ⟨k, l, hkl, rfl, rfl, hmap⟩ : ∃ k l : Fin 3, k ≠ l ∧ i = (k, l.castSucc) ∧
      g = (l, k.castSucc) ∧ threeBipyramid.map (.inl i) = swap k.castSucc l.castSucc := by
    have key : ∀ i g, threeBipyramid.partner (.inl i) = .inl g →
        ∃ k l : Fin 3, k ≠ l ∧ i = (k, l.castSucc) ∧ g = (l, k.castSucc) ∧
          threeBipyramid.map (.inl i) = swap k.castSucc l.castSucc := by
      decide +kernel
    exact key i g hi
  rw [hmap]
  let p : Fin 3 → Perm (Fin 4) :=
    ![swap 0 3 * swap 2 3, swap 0 3 * swap 2 3 * swap 1 2, swap 0 3 * swap 1 3]
  suffices h : (thickTetrahedron.assemble C).partner (.inr k, (p k)⁻¹ l.castSucc) =
        (.inr l, (p l)⁻¹ k.castSucc) ∧
      (thickTetrahedron.assemble C).vertexMap (.inr k, (p k)⁻¹ l.castSucc) =
        (p l)⁻¹ * swap k.castSucc l.castSucc * p k by
    obtain ⟨h1, h2⟩ := h
    simp only [relabel, Equiv.refl_symm, Equiv.refl_apply, Sum.elim_inr]
    change _ ∧ _
    rw [h1, h2]
    simp only [Sum.elim_inr]
    refine ⟨Prod.ext rfl (Equiv.apply_symm_apply _ _), ?_⟩
    simp [p, mul_assoc]
  have key : ∀ k l : Fin 3, k ≠ l →
      (thickTetrahedron.partner (.inl (k, (p k)⁻¹ l.castSucc)) =
          .inl (l, (p l)⁻¹ k.castSucc) ∧
        thickTetrahedron.map (.inl (k, (p k)⁻¹ l.castSucc)) =
          (p l)⁻¹ * swap k.castSucc l.castSucc * p k) ∨
      (k = 0 ∧ l = 2) ∨ (k = 2 ∧ l = 0) := by
    decide +kernel
  rcases key k l hkl with ⟨h1, h2⟩ | h
  · obtain ⟨k1, k2⟩ := thickTetrahedron.assemble_inner C h1
    exact ⟨k1, k2.trans h2⟩
  obtain ⟨e1, e2⟩ := thickTetrahedron.assemble_embed C (.inr 1)
  obtain ⟨d1, d2⟩ := thickTetrahedron.assemble_embed C (.inr 3)
  have hC3 : C.partner (.inr 3) = .inr 1 := by rw [← hC, C.partner_partner]
  have hC3' : C.map (.inr 3) = 1 := by rw [← hC, C.map_partner, hC', inv_one]
  rw [hC] at e1 e2
  rw [hC'] at e2
  rw [hC3] at d1 d2
  rw [hC3'] at d2
  have he : (thickTetrahedron.embed (τ := τ) (.inr 1)) = ((.inr 2, 1), swap 1 3) ∧
      (thickTetrahedron.embed (τ := τ) (.inr 3)) = ((.inr 0, 3), 1) := by
    have k : thickTetrahedron.portFace 1 = (2, 1) ∧ thickTetrahedron.map (.inr 1) = swap 1 3 ∧
        thickTetrahedron.portFace 3 = (0, 3) ∧ thickTetrahedron.map (.inr 3) = 1 := by
      decide +kernel
    simp [embed, k.1, k.2.1, k.2.2.1, k.2.2.2]
  rw [he.1, he.2] at e1 e2 d1 d2
  have hp : (p 0)⁻¹ (Fin.castSucc 2) = 3 ∧ (p 2)⁻¹ (Fin.castSucc 0) = 1 ∧
      1 * 1 * (swap (1 : Fin 4) 3)⁻¹ =
        (p 0)⁻¹ * swap (Fin.castSucc (2 : Fin 3)) (Fin.castSucc 0) * p 2 ∧
      swap (1 : Fin 4) 3 * 1 * 1⁻¹ =
        (p 2)⁻¹ * swap (Fin.castSucc (0 : Fin 3)) (Fin.castSucc 2) * p 0 := by
    decide +kernel
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [hp.1, hp.2.1]
    exact ⟨d1, d2.trans hp.2.2.2⟩
  · rw [hp.1, hp.2.1]
    exact ⟨e1, e2.trans hp.2.2.1⟩

/-- Thickening the tetrahedron of a loop edge of degree one and a 3–2 move around that edge
lower the number of loop pairs. -/
theorem IsPositionRelation.allPositionsRelated_of_degree_one (hR : IsPositionRelation R) [Finite τ]
    [Nonempty τ] (C : Context τ (Fin 4)) (hC : C.partner (.inr 1) = .inr 3)
    (hC' : C.map (.inr 1) = 1) {w : (tetrahedron.assemble C).EndPair}
    (hm : (tetrahedron.assemble C).IsMaterial w) (hth : (tetrahedron.assemble C).IsThin w)
    (h0 : (tetrahedron.assemble C).cornerClass (.inr 0, 0) = w)
    (h2 : (tetrahedron.assemble C).cornerClass (.inr 0, 2) = w)
    (ih : ∀ (L : TetrahedralGluing (τ ⊕ Fin 2)) (v : L.EndPair), L.IsMaterial v → L.IsThin v →
      L.loopCount v < (tetrahedron.assemble C).loopCount w → AllPositionsRelated R L v) :
    AllPositionsRelated R (tetrahedron.assemble C) w := by
  classical
  have := Fintype.ofFinite τ
  have hinj := thickReplacement.oldClass_injective C rfl
  have hc : ∀ c : Fin 4, (tetrahedron.assemble C).cornerClass (.inr 0, c) = w ↔ c = 0 ∨ c = 2 := by
    refine fun c => ⟨fun h => ?_, ?_⟩
    · rcases hth (.inr 0) 0 2 c h0 h2 h with e | e | e
      · simp at e
      · exact .inl e.symm
      · exact .inr e.symm
    · rintro (rfl | rfl) <;> assumption
  have hthick : ∀ (k : Fin 3) (c : Fin 4), (thickTetrahedron.assemble C).cornerClass (.inr k, c) =
      thickReplacement.oldClass C w ↔ c = 0 ∨ c = 2 := fun k c => by
    rw [cornerClass_label C thickTally (k, c) rfl, hinj.eq_iff]
    exact hc c
  refine allPositionsRelated_of_carry C rfl (fun x y hx hy => (hR.thicken C x y hx hy).2) ?_
  obtain ⟨C', hC3⟩ := exists_relabel_thick_eq_threeBipyramid C hC hC'
  set π : τ ⊕ Fin 3 → Perm (Fin 4) :=
    Sum.elim (fun _ => 1) ![swap 0 3 * swap 2 3, swap 0 3 * swap 2 3 * swap 1 2,
      swap 0 3 * swap 1 3] with hπ
  refine hR.allPositionsRelated_relabel (e := Equiv.refl _) (π := π) ?_
  have hm' := (hm.replace C rfl thickTally thickTally_surplus).relabel (Equiv.refl _) π
  have hcl3 : ∀ (k : Fin 3) (c : Fin 4),
      ((thickTetrahedron.assemble C).relabel (Equiv.refl _) π).cornerClass (.inr k, c) =
        (thickTetrahedron.assemble C).relabelEndPair (Equiv.refl _) π
          (thickReplacement.oldClass C w) ↔ c = 3 ∨ c = k.castSucc := by
    intro k c
    obtain ⟨d, rfl⟩ := (π (.inr k)).surjective c
    have he := cornerClass_relabel (thickTetrahedron.assemble C) (Equiv.refl _) π
      ((Sum.inr k : τ ⊕ Fin 3), d)
    simp only [Equiv.refl_apply] at he
    rw [he, EmbeddingLike.apply_eq_iff_eq, hthick]
    have key : ∀ (k : Fin 3) (d : Fin 4), (d = 0 ∨ d = 2) ↔
        ((![swap 0 3 * swap 2 3, swap 0 3 * swap 2 3 * swap 1 2,
            swap 0 3 * swap 1 3] : Fin 3 → Perm (Fin 4)) k d = 3 ∨
          (![swap 0 3 * swap 2 3, swap 0 3 * swap 2 3 * swap 1 2,
            swap 0 3 * swap 1 3] : Fin 3 → Perm (Fin 4)) k d = k.castSucc) := by
      decide +kernel
    exact key k d
  have hinl : ∀ c : τ × Fin 4,
      ((thickTetrahedron.assemble C).relabel (Equiv.refl _) π).cornerClass (.inl c.1, c.2) =
        (thickTetrahedron.assemble C).relabelEndPair (Equiv.refl _) π
          (thickReplacement.oldClass C w) ↔
        (tetrahedron.assemble C).cornerClass (.inl c.1, c.2) = w := by
    intro c
    have he := cornerClass_relabel (thickTetrahedron.assemble C) (Equiv.refl _) π
      ((Sum.inl c.1 : τ ⊕ Fin 3), c.2)
    simp only [Equiv.refl_apply] at he
    refine (Iff.of_eq (congrArg (· = _) he)).trans
      ((EmbeddingLike.apply_eq_iff_eq _).trans ?_)
    change thickReplacement.oldClass C ((tetrahedron.assemble C).cornerClass (.inl c.1, c.2)) =
      _ ↔ _
    exact hinj.eq_iff
  revert hm' hcl3 hinl
  generalize (thickTetrahedron.assemble C).relabelEndPair (Equiv.refl _) π
    (thickReplacement.oldClass C w) = w3
  revert w3
  rw [hC3]
  intro w3 hm' hcl3 hinl
  obtain ⟨v, hv, rfl⟩ := hm'.exists_replace C' rfl bipyramidTally bipyramidTally_surplus
    (by decide +kernel)
  have hinj' := bipyramidReplacement.oldClass_injective C' rfl
  refine hR.allPositionsRelated_move_back C' ((hcl3 0 3).2 (.inl rfl))
    ((hcl3 0 0).2 (.inr rfl)) ?_
  have htwo : ∀ (i : Fin 2) (c : Fin 4),
      (twoBipyramid.assemble C').cornerClass (.inr i, c) = v → c = 3 := by
    intro i c h
    have h' := congrArg (bipyramidReplacement.oldClass C') h
    rw [← (cornerClass_carry C' (.inr i, c, c)).1] at h'
    have key : ∀ (i : Fin 2) (c : Fin 4), c ≠ 3 →
        (bipyramidReplacement.fwd (i, c, c)).2.1 ≠ 3 ∧
          (bipyramidReplacement.fwd (i, c, c)).2.1 ≠
            (bipyramidReplacement.fwd (i, c, c)).1.castSucc := by
      decide +kernel
    by_contra hne
    rcases (hcl3 _ _).1 h' with e | e
    exacts [(key i c hne).1 e, (key i c hne).2 e]
  have hout : ∀ c : τ × Fin 4, (twoBipyramid.assemble C').cornerClass (.inl c.1, c.2) = v ↔
      (tetrahedron.assemble C).cornerClass (.inl c.1, c.2) = w := fun c =>
    hinj'.eq_iff.symm.trans (hinl c)
  refine ih _ v hv ?_ ?_
  · rintro (t | t) i j k hi hj hk
    · exact hth (.inl t) i j k ((hout (t, i)).1 hi) ((hout (t, j)).1 hj) ((hout (t, k)).1 hk)
    · exact .inl ((htwo t i hi).trans (htwo t j hj).symm)
  rw [loopCount_sum, loopCount_sum]
  refine add_lt_add_of_le_of_lt (le_of_eq (Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_))) ?_
  · simp only [IsLoopPair, hout (x.1, _)]
  · rw [Nat.card_eq_zero.2 (.inl ⟨fun ⟨x, hi, hj, hne⟩ =>
      hne ((htwo _ _ hi).trans (htwo _ _ hj).symm)⟩)]
    exact Nat.card_pos_iff.2 ⟨⟨⟨(0, 0, 2), h0, h2, by simp⟩⟩, inferInstance⟩

/-- It is enough to relate the positions at material vertices that meet every tetrahedron
once. -/
theorem IsPositionRelation.of_isSimpleVertex (hR : IsPositionRelation R)
    (base : ∀ ⦃σ : Type⦄ [Finite σ] [Nontrivial σ] (K : TetrahedralGluing σ) (w : K.EndPair),
      K.IsMaterial w → K.IsSimpleVertex w → AllPositionsRelated R K w)
    [Finite σ] [Nontrivial σ] (K : TetrahedralGluing σ) (w : K.EndPair) (hw : K.IsMaterial w) :
    AllPositionsRelated R K w := by
  refine hR.of_noFullFace ?_ K w hw
  intro σ _ _ K w hw hff
  have hth := isThin_of_forall_not_isFullFace hff
  clear hff
  induction hn : K.loopCount w using Nat.strong_induction_on generalizing σ with
  | _ n ih =>
    by_cases hs : K.IsSimpleVertex w
    · exact base K w hw hs
    simp only [IsSimpleVertex] at hs
    push Not at hs
    obtain ⟨t, i, j, hi, hj, hij⟩ := hs
    obtain ⟨k, l, hkl, hki, hkj, hli, hlj, hk, hl, hall⟩ :=
      hth.exists_others (t := t) (i := i) (j := j) ⟨hi, hj, hij⟩
    by_cases hY : (K.partner (t, k)).1 = t
    · -- the edge has degree one
      obtain ⟨b, hb⟩ : ∃ b, K.partner (t, k) = (t, b) := ⟨_, Prod.ext hY rfl⟩
      have hin : ∀ a, k ≠ a → K.cornerClass (t, K.vertexMap (t, k) a) = K.cornerClass (t, a) := by
        intro a ha
        have := K.cornerClass_map (t := t) ha
        rwa [hb] at this
      have hset : ∀ a, K.cornerClass (t, a) = w → a = i ∨ a = j := fun a ha => by
        rcases hall a with e | e | e | e
        exacts [.inl e, .inr e, absurd (e ▸ ha) hk, absurd (e ▸ ha) hl]
      have hmk : K.vertexMap (t, k) k = b := by rw [K.vertexMap_self, hb]
      have hmij : K.vertexMap (t, k) i = i ∧ K.vertexMap (t, k) j = j := by
        rcases hset _ ((hin i hki).trans hi) with e | e <;>
          rcases hset _ ((hin j hkj).trans hj) with e' | e'
        · exact absurd ((K.vertexMap (t, k)).injective (e.trans e'.symm)) hij
        · exact ⟨e, e'⟩
        · refine absurd ?_ (hw.noReversedEdge t i j hij)
          have := K.endPair_map (t := t) hki hkj
          rw [hb, e, e'] at this
          exact this.symm
        · exact absurd ((K.vertexMap (t, k)).injective (e.trans e'.symm)) hij
      obtain rfl : b = l := by
        rcases hall b with e | e | e | e
        · exact absurd ((K.vertexMap (t, k)).injective ((hmk.trans e).trans hmij.1.symm)) hki
        · exact absurd ((K.vertexMap (t, k)).injective ((hmk.trans e).trans hmij.2.symm)) hkj
        · exact absurd (hb.trans (congrArg _ e)) (K.partner_ne (t, k))
        · exact e
      obtain ⟨ρ, hρi, hρk, hρj, hρl⟩ : ∃ ρ : Perm (Fin 4), ρ i = 0 ∧ ρ k = 1 ∧ ρ j = 2 ∧
          ρ b = 3 := by
        have key : ∀ i j k b : Fin 4, i ≠ j → k ≠ b → k ≠ i → k ≠ j → b ≠ i → b ≠ j →
            ∃ ρ : Perm (Fin 4), ρ i = 0 ∧ ρ k = 1 ∧ ρ j = 2 ∧ ρ b = 3 := by decide +kernel
        exact key i j k b hij hkl hki hkj hli hlj
      obtain ⟨τ, e, π, C, hC, e0, p0, -⟩ := K.exists_relabel_eq_tetrahedron t ρ
      have hσ : Finite (τ ⊕ Fin 1) := Finite.of_equiv _ e
      have : Finite τ := Finite.of_injective _ (Sum.inl_injective (β := Fin 1))
      have : Nonempty τ := by
        obtain ⟨s, hs⟩ := exists_ne t
        rcases h : e s with s' | z
        · exact ⟨s'⟩
        · exact absurd (e.injective (h.trans ((congrArg Sum.inr (Subsingleton.elim z 0)).trans
            e0.symm))) hs
      refine hR.allPositionsRelated_relabel (e := e) (π := π) ?_
      have hfold : (K.relabel e π).partner (.inr 0, 1) = (.inr 0, 3) ∧
          (K.relabel e π).vertexMap (.inr 0, 1) = swap 1 3 := by
        have hs : e.symm (.inr 0) = t := e.symm_apply_eq.2 e0.symm
        have hρ1 : ρ⁻¹ 1 = k := Perm.inv_eq_iff_eq.2 hρk.symm
        simp only [TetrahedralGluing.relabel, hs, p0, hρ1, hb, e0, hρl, true_and]
        refine Equiv.ext fun c => ?_
        obtain ⟨a, rfl⟩ := ρ.surjective c
        have hmb : K.vertexMap (t, k) b = k := by
          obtain ⟨z, hz⟩ := (K.vertexMap (t, k)).surjective k
          rcases hall z with rfl | rfl | rfl | rfl
          · exact absurd (hmij.1.symm.trans hz) (Ne.symm hki)
          · exact absurd (hmij.2.symm.trans hz) (Ne.symm hkj)
          · exact absurd (hmk.symm.trans hz) (Ne.symm hkl)
          · exact hz
        simp only [Perm.mul_apply, Perm.coe_inv, Equiv.symm_apply_apply]
        rcases hall a with rfl | rfl | rfl | rfl <;>
          simp [hmij.1, hmij.2, hmk, hmb, hρi, hρk, hρj, hρl, Equiv.swap_apply_def]
      have hcl : ∀ a, (K.relabel e π).cornerClass (.inr 0, ρ a) =
          K.relabelEndPair e π (K.cornerClass (t, a)) := fun a => by
        rw [← cornerClass_relabel, e0, p0]
      have hm := hw.relabel e π
      have hth' := (K.isThin_relabel e π w).2 hth
      have hc0 : (K.relabel e π).cornerClass (.inr 0, 0) = K.relabelEndPair e π w := by
        rw [← hρi, hcl, hi]
      have hc2 : (K.relabel e π).cornerClass (.inr 0, 2) = K.relabelEndPair e π w := by
        rw [← hρj, hcl, hj]
      have hcount := K.loopCount_relabel e π w
      revert hm hth' hc0 hc2 hfold hcount
      generalize K.relabelEndPair e π w = w'
      revert w'
      rw [hC]
      intro w' hfold hm hth' hc0 hc2 hcount
      obtain ⟨hp, hv⟩ := hfold
      have hT : tetrahedron.embed (τ := τ) (.inr 1) = ((.inr 0, 1), swap 1 3) ∧
          tetrahedron.embed (τ := τ) (.inr 3) = ((.inr 0, 3), 1) := by
        have key : tetrahedron.portFace 1 = (0, 1) ∧ tetrahedron.map (.inr 1) = swap 1 3 ∧
            tetrahedron.portFace 3 = (0, 3) ∧ tetrahedron.map (.inr 3) = 1 := by decide +kernel
        simp [Patch.embed, key.1, key.2.1, key.2.2.1, key.2.2.2]
      obtain ⟨a1, a2⟩ := tetrahedron.assemble_embed C (.inr 1)
      rw [hT.1] at a1 a2
      have hC1 : C.partner (.inr 1) = .inr 3 := by
        have h := congrArg (fun f => tetrahedron.classify f) (a1.symm.trans hp)
        simp only [classify_embed] at h
        rw [show ((.inr 0, 3) : (τ ⊕ Fin 1) × Fin 4) = (tetrahedron.embed (τ := τ) (.inr 3)).1
          from by rw [hT.2], classify_embed] at h
        simp only [Sum.inl.injEq, Prod.mk.injEq] at h
        exact h.1
      rw [hC1, hT.2, hv] at a2
      refine hR.allPositionsRelated_of_degree_one C hC1 ?_ hm hth' hc0 hc2 fun L v hv hth2 hlt => ?_
      · simpa using a2.symm
      · have : Nontrivial (τ ⊕ Fin 2) := Sum.inr_injective.nontrivial
        exact ih _ (by rw [← hn, ← hcount]; exact hlt) L v hv hth2 rfl
    · obtain ⟨ρ, hρi, hρj, hρk⟩ : ∃ ρ : Perm (Fin 4), ρ i = 0 ∧ ρ j = 1 ∧ ρ k = 3 := by
        have key : ∀ i j k : Fin 4, i ≠ j → k ≠ i → k ≠ j →
            ∃ ρ : Perm (Fin 4), ρ i = 0 ∧ ρ j = 1 ∧ ρ k = 3 := by decide +kernel
        exact key i j k hij hki hkj
      obtain ⟨τ, e, π, C, hC, e0, p0, -, -⟩ := K.exists_relabel_eq_twoBipyramid k hY ρ hρk
      have hσ : Finite (τ ⊕ Fin 2) := Finite.of_equiv _ e
      have : Finite τ := Finite.of_injective _ (Sum.inl_injective (β := Fin 2))
      refine hR.allPositionsRelated_relabel (e := e) (π := π) ?_
      have hcl : ∀ a, (K.relabel e π).cornerClass (.inr 0, ρ a) =
          K.relabelEndPair e π (K.cornerClass (t, a)) := fun a => by
        rw [← cornerClass_relabel, e0, p0]
      have hm := hw.relabel e π
      have hth' := (K.isThin_relabel e π w).2 hth
      have hc0 : (K.relabel e π).cornerClass (.inr 0, 0) = K.relabelEndPair e π w := by
        rw [← hρi, hcl, hi]
      have hc1 : (K.relabel e π).cornerClass (.inr 0, 1) = K.relabelEndPair e π w := by
        rw [← hρj, hcl, hj]
      have hcount := K.loopCount_relabel e π w
      revert hm hth' hc0 hc1 hcount
      generalize K.relabelEndPair e π w = w'
      revert w'
      rw [hC]
      intro w' hm hth' hc0 hc1 hcount
      obtain ⟨hthin, hlt⟩ := move_at_loop C hth' hc0 hc1
      have : Nontrivial (τ ⊕ Fin 3) := Sum.inr_injective.nontrivial
      exact hR.allPositionsRelated_move C (ih _ (by rw [← hn, ← hcount]; exact hlt) _ _
        (hm.replace C rfl bipyramidTally bipyramidTally_surplus) hthin rfl)

end TetrahedralGluing
