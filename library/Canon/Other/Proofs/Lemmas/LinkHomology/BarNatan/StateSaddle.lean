import Canon.Other.Proofs.LinkHomology.BarNatan.State

/-!
# Saddles between neighbouring states of a planar tangle code

Cut the union of two neighbouring states at the crossing where they differ. The four slots there
and the boundary points are joined in pairs by stubs, and the checkerboard colouring only lets a
stub join neighbouring slots. So the piece through the crossing is two circles and one, a circle
and an arc and one arc, or two pairs of arcs: in each case a disc or a pair of pants.
-/

namespace Canon.UnorientedVirtualTangleDiagram

open Sum BarNatan

variable {b : ℕ} {D : UnorientedVirtualTangleDiagram b} {B B' : Finset (Fin D.numCrossings)}
  {a : Fin D.numCrossings}

/-- Two states differ at the crossing `a` only. -/
def DiffersAt (B B' : Finset (Fin D.numCrossings)) (a : Fin D.numCrossings) : Prop :=
  (∀ c, c ≠ a → (c ∈ B ↔ c ∈ B')) ∧ ¬(a ∈ B ↔ a ∈ B')

theorem DiffersAt.symm (h : DiffersAt B B' a) : DiffersAt B' B a :=
  ⟨fun c hc => (h.1 c hc).symm, fun h' => h.2 h'.symm⟩

theorem differsAt_insert (ha : a ∉ B) : DiffersAt B (insert a B) a :=
  ⟨fun c hc => by simp [hc], by simp [ha]⟩

theorem DiffersAt.smoothPartner_eq (h : DiffersAt B B' a) {x : D.Place}
    (hx : ∀ s, x ≠ inl (a, s)) : D.smoothPartner B x = D.smoothPartner B' x := by
  rcases x with ⟨c, s⟩ | i
  · have hc : c ≠ a := fun e => hx s (by rw [e])
    simp [smoothPartner, h.1 c hc]
  · rfl

variable (D B a) in
/-- The smoothing away from `a`, which stops at the slots of `a`. -/
def offPartner (x : D.Place) : D.Place :=
  if ∃ s, x = inl (a, s) then x else D.smoothPartner B x

theorem smoothPartner_slot (B : Finset (Fin D.numCrossings)) (a : Fin D.numCrossings) (s : Fin 4) :
    ∃ t, D.smoothPartner B (inl (a, s)) = inl (a, t) :=
  ⟨_, rfl⟩

theorem offPartner_involutive : Function.Involutive (D.offPartner B a) := by
  intro x
  by_cases hx : ∃ s, x = inl (a, s)
  · simp [offPartner, hx]
  · have h : ¬∃ s, D.smoothPartner B x = inl (a, s) := by
      rintro ⟨s, hs⟩
      obtain ⟨t, ht⟩ := smoothPartner_slot B a s
      exact hx ⟨t, by rw [← D.smoothPartner_involutive B x, hs, ht]⟩
    simp only [offPartner, hx, if_false, h, D.smoothPartner_involutive B x]

theorem offPartner_eq_self_iff {x : D.Place} :
    D.offPartner B a x = x ↔ (∃ s, x = inl (a, s)) ∨ ∃ i, x = inr i := by
  by_cases hx : ∃ s, x = inl (a, s)
  · simp [offPartner, hx]
  · simp only [offPartner, hx, if_false, false_or, D.smoothPartner_eq_self_iff]

theorem offPartner_congr (h : DiffersAt B B' a) : D.offPartner B a = D.offPartner B' a := by
  funext x
  by_cases hx : ∃ s, x = inl (a, s)
  · simp [offPartner, hx]
  · simp only [offPartner, hx, if_false]
    exact h.smoothPartner_eq fun s e => hx ⟨s, e⟩

variable (D B a) in
/-- The partition into stubs: paths that stop at the slots of `a`. -/
abbrev stubSetoid : Setoid D.Place :=
  generatedSetoid D.edge (D.offPartner B a)

theorem stubSetoid_le : D.stubSetoid B a ≤ D.stateSetoid B := by
  refine Setoid.eqvGen_le ?_
  rintro x y (rfl | rfl)
  · exact .rel _ _ (.inl rfl)
  · by_cases hx : ∃ s, x = inl (a, s)
    · simp [offPartner, hx]
    · simp only [offPartner, hx, if_false]
      exact .rel _ _ (.inr rfl)

theorem stubSetoid_congr (h : DiffersAt B B' a) : D.stubSetoid B a = D.stubSetoid B' a := by
  simp [stubSetoid, offPartner_congr h]

/-- A stub that starts at a slot of `a` or at a boundary point has one other end. -/
theorem existsUnique_stubEnd {x : D.Place} (hx : D.offPartner B a x = x) :
    ∃! y, y ≠ x ∧ D.offPartner B a y = y ∧ D.stubSetoid B a x y := by
  obtain ⟨y, ⟨hne, hend, hy⟩, huniq⟩ := Gluing.existsUnique_end (p := D.edge) D.edge_edge
    offPartner_involutive (fun z h => absurd h (D.edge_ne z)) (x := x) (.inr hx)
  exact ⟨y, ⟨hne, hend.resolve_left (D.edge_ne y), hy⟩,
    fun z hz => huniq z ⟨hz.1, .inr hz.2.1, hz.2.2⟩⟩

theorem eq_of_stub {x y z : D.Place} (hx : D.offPartner B a x = x) (hy : D.offPartner B a y = y)
    (hz : D.offPartner B a z = z) (hxy : D.stubSetoid B a x y) (hxz : D.stubSetoid B a x z)
    (hyx : y ≠ x) : z = x ∨ z = y :=
  (em (z = x)).imp_right fun h =>
    (existsUnique_stubEnd hx).unique ⟨h, hz, hxz⟩ ⟨hyx, hy, hxy⟩

/-- The two ends of a stub have different colours. -/
theorem colour_stubEnd_ne {col : D.Place → Bool} (hturn : ∀ x, col (D.turn x) = !col x)
    (hedge : ∀ x, col (D.edge x) = !col x) {x y : D.Place} (hx : D.offPartner B a x = x)
    (hy : D.offPartner B a y = y) (hne : y ≠ x) (hxy : D.stubSetoid B a x y) :
    col x ≠ col y := by
  classical
  intro heq
  let u : D.Place → ℤ := fun z => if col z then 1 else -1
  have hu : ∀ z w, col w = !col z → u z + u w = 0 := fun z w h => by
    simp only [u, h]
    cases col z <;> simp
  let S : Finset D.Place := {z | D.stubSetoid B a x z}
  have hS : ∀ z, z ∈ S ↔ D.stubSetoid B a x z := fun z => by simp [S]
  have h₁ : ∑ z ∈ S, u z = 0 :=
    Finset.sum_involution (fun z _ => D.edge z) (fun z _ => hu z _ (hedge z))
      (fun z _ _ => D.edge_ne z)
      (fun z hz => (hS _).2 (.trans _ _ _ ((hS z).1 hz) (.rel _ _ (.inl rfl))))
      fun z _ => D.edge_edge z
  have h₂ : ∑ z ∈ S \ {x, y}, u z = 0 := by
    have hnot : ∀ z ∈ S \ {x, y}, D.offPartner B a z ≠ z := by
      intro z hz hfix
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, hS] at hz
      exact hz.2 (eq_of_stub hx hy hfix hxy hz.1 hne)
    refine Finset.sum_involution (fun z _ => D.offPartner B a z) (fun z hz => hu z _ ?_)
      (fun z hz _ => hnot z hz) (fun z hz => ?_) fun z _ => offPartner_involutive z
    · have hzs := hnot z hz
      rw [Ne, offPartner_eq_self_iff, not_or] at hzs
      simp only [offPartner, hzs.1, if_false]
      rcases z with ⟨c, s⟩ | i
      · have ht : D.smoothPartner B (inl (c, s)) = D.turn (inl (c, s)) ∨
            D.turn (D.smoothPartner B (inl (c, s))) = inl (c, s) := by
          by_cases hc : c ∈ B <;>
            simp only [smoothPartner, turn, hc, if_true, if_false, inl.injEq, Prod.mk.injEq,
              true_and] <;>
            clear hz hzs <;> revert s <;> decide
        rcases ht with ht | ht
        · rw [ht, hturn]
        · have h := hturn (D.smoothPartner B (inl (c, s)))
          rw [ht] at h
          rw [h, Bool.not_not]
      · exact absurd ⟨i, rfl⟩ hzs.2
    · simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, hS] at hz ⊢
      refine ⟨.trans _ _ _ hz.1 (.rel _ _ (.inr rfl)), fun h => hz.2 ?_⟩
      rcases h with h | h
      · left; rw [← offPartner_involutive (B := B) (a := a) z, h, hx]
      · right; rw [← offPartner_involutive (B := B) (a := a) z, h, hy]
  have hsub : ({x, y} : Finset D.Place) ⊆ S := by
    simp [Finset.insert_subset_iff, hS, hxy]
  rw [← Finset.sum_sdiff hsub, h₂, zero_add, Finset.sum_pair hne.symm] at h₁
  simp only [u, heq] at h₁
  cases hc : col y <;> simp [hc] at h₁

/-- Stubs at a crossing of a planar code either join two neighbouring slots or all run to the
boundary. -/
theorem IsPlanar.stub_cases (hD : D.IsPlanar) (B : Finset (Fin D.numCrossings))
    (a : Fin D.numCrossings) :
    (∃ s, D.stubSetoid B a (inl (a, s)) (inl (a, s + 1))) ∨
      ∀ s, ∃ i, D.stubSetoid B a (inl (a, s)) (inr i) := by
  obtain ⟨col, hturn, hedge⟩ := hD.exists_colouring
  refine or_iff_not_imp_left.2 fun hno s => ?_
  have hfix : ∀ t, D.offPartner B a (inl (a, t)) = inl (a, t) := fun t =>
    offPartner_eq_self_iff.2 (.inl ⟨t, rfl⟩)
  obtain ⟨y, ⟨hne, hy, hsy⟩, -⟩ := existsUnique_stubEnd (hfix s)
  obtain ⟨t, rfl⟩ | ⟨i, rfl⟩ := offPartner_eq_self_iff.1 hy
  · have hcol := colour_stubEnd_ne hturn hedge (hfix s) (hfix t) hne hsy
    have h₁ : ∀ u : Fin 4, col (inl (a, u + 1)) = !col (inl (a, u)) := fun u =>
      hturn (inl (a, u))
    have hts : t ≠ s := fun h => hne (by rw [h])
    have h4 : ∀ u v : Fin 4, v ≠ u → v = u + 1 ∨ u = v + 1 ∨ v = u + 1 + 1 := by decide
    rcases h4 s t hts with rfl | rfl | rfl
    · exact absurd ⟨s, hsy⟩ hno
    · exact absurd ⟨t, .symm _ _ hsy⟩ hno
    · simp [h₁] at hcol
  · exact ⟨i, hsy⟩

/-- A class of stubs that avoids the slots of `a` is a class of the state. -/
theorem stateSetoid_iff_stub {x y : D.Place}
    (hx : ∀ s, ¬D.stubSetoid B a x (inl (a, s))) :
    D.stateSetoid B x y ↔ D.stubSetoid B a x y := by
  refine ⟨fun h => ?_, fun h => stubSetoid_le h⟩
  have key : ∀ u v, D.stateSetoid B u v →
      (D.stubSetoid B a x u ↔ D.stubSetoid B a x v) := by
    intro u v h
    induction h with
    | rel u v h =>
      have hstep : ∀ w, D.stubSetoid B a x w →
          D.stubSetoid B a x (D.edge w) ∧ D.stubSetoid B a x (D.smoothPartner B w) := by
        intro w hw
        refine ⟨.trans _ _ _ hw (.rel _ _ (.inl rfl)), .trans _ _ _ hw (.rel _ _ (.inr ?_))⟩
        exact if_neg fun ⟨s, hs⟩ => hx s (hs ▸ hw)
      rcases h with rfl | rfl
      · exact ⟨fun hu => (hstep u hu).1, fun hv => by simpa [D.edge_edge] using (hstep _ hv).1⟩
      · exact ⟨fun hu => (hstep u hu).2,
          fun hv => by simpa [D.smoothPartner_involutive B u] using (hstep _ hv).2⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact (key x y h).1 (.refl _)

section Adjacent

variable {s : Fin 4}

/-- If a stub closes up the arc of `B` at two slots, that circle is the class of the stub. -/
theorem stateSetoid_iff_stub_of_closed
    (hp : D.smoothPartner B (inl (a, s)) = inl (a, s + 1))
    (hstub : D.stubSetoid B a (inl (a, s)) (inl (a, s + 1))) {y : D.Place} :
    D.stateSetoid B (inl (a, s)) y ↔ D.stubSetoid B a (inl (a, s)) y := by
  refine ⟨fun h => ?_, fun h => stubSetoid_le h⟩
  have hfix : ∀ t, D.offPartner B a (inl (a, t)) = inl (a, t) := fun t =>
    offPartner_eq_self_iff.2 (.inl ⟨t, rfl⟩)
  have hstep : ∀ w, D.stubSetoid B a (inl (a, s)) w →
      D.stubSetoid B a (inl (a, s)) (D.edge w) ∧
        D.stubSetoid B a (inl (a, s)) (D.smoothPartner B w) := by
    intro w hw
    refine ⟨.trans _ _ _ hw (.rel _ _ (.inl rfl)), ?_⟩
    by_cases hws : ∃ t, w = inl (a, t)
    · obtain ⟨t, rfl⟩ := hws
      rcases eq_of_stub (hfix s) (hfix (s + 1)) (hfix t) hstub hw (by simp) with e | e <;>
        rw [e]
      · rw [hp]; exact hstub
      · rw [← hp, D.smoothPartner_involutive B]
    · exact .trans _ _ _ hw (.rel _ _ (.inr (if_neg hws)))
  have key : ∀ u v, D.stateSetoid B u v →
      (D.stubSetoid B a (inl (a, s)) u ↔ D.stubSetoid B a (inl (a, s)) v) := by
    intro u v h
    induction h with
    | rel u v h =>
      rcases h with rfl | rfl
      · exact ⟨fun hu => (hstep u hu).1, fun hv => by simpa [D.edge_edge] using (hstep _ hv).1⟩
      · exact ⟨fun hu => (hstep u hu).2,
          fun hv => by simpa [D.smoothPartner_involutive B u] using (hstep _ hv).2⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact (key _ y h).1 (.refl _)

end Adjacent

/-- Every class of a state at a slot of `a` contains one of two opposite slots. -/
theorem smoothPartner_slots (B : Finset (Fin D.numCrossings)) (a : Fin D.numCrossings) :
    ∀ s t : Fin 4, D.smoothPartner B (inl (a, s)) = inl (a, s + 1) →
      D.smoothPartner B (inl (a, s + 1 + 1)) = inl (a, s + 1 + 1 + 1) ∧
      (t = s ∨ t = s + 1 ∨ t = s + 1 + 1 ∨ t = s + 1 + 1 + 1) := by
  intro s t
  by_cases h : a ∈ B <;>
    simp only [smoothPartner, h, if_true, if_false, inl.injEq, Prod.mk.injEq, true_and] <;>
    revert s t <;> decide

theorem smoothPartner_slots_symm (h : DiffersAt B B' a) :
    ∀ s : Fin 4, D.smoothPartner B (inl (a, s)) = inl (a, s + 1) →
      D.smoothPartner B' (inl (a, s)) = inl (a, s + 1 + 1 + 1) ∧
        D.smoothPartner B' (inl (a, s + 1)) = inl (a, s + 1 + 1) := by
  intro s
  have h2 := h.2
  by_cases hB : a ∈ B <;> by_cases hB' : a ∈ B' <;> (try tauto) <;>
    simp only [smoothPartner, hB, hB', if_true, if_false, inl.injEq, Prod.mk.injEq, true_and] <;>
    revert s <;> decide

theorem exists_pairing (h : DiffersAt B B' a) (s : Fin 4) :
    D.smoothPartner B (inl (a, s)) = inl (a, s + 1) ∨
      D.smoothPartner B' (inl (a, s)) = inl (a, s + 1) := by
  have h2 := h.2
  by_cases hB : a ∈ B <;> by_cases hB' : a ∈ B' <;> (try tauto) <;>
    simp only [smoothPartner, hB, hB', if_true, if_false, inl.injEq, Prod.mk.injEq, true_and] <;>
    revert s <;> decide

end Canon.UnorientedVirtualTangleDiagram
