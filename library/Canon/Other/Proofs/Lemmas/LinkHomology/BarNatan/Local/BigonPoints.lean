import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.ClosedPoints

/-!
# The points of a bigon

In a piece with a bigon between `c` and `d` the small circle at the state `c` runs through four
slots and no others. Each of them has, on its components at the states `d` and `cd`, a slot off
that circle, and points off the circle keep their arcs from `c` to `cd`.

## Main results

* `Canon.UnorientedVirtualTangleDiagram.IsBigon.rename_of_arc`;
* `Canon.UnorientedVirtualTangleDiagram.IsBigon.exists_offCircle`;
* `Canon.UnorientedVirtualTangleDiagram.IsBigon.isEmpty_circle_insert`.
-/

noncomputable section

namespace Canon.UnorientedVirtualTangleDiagram.IsBigon

open BarNatan BarNatan.Smoothing Sum

variable {n : ℕ} {P : UnorientedVirtualTangleDiagram n} {c d : Fin P.numCrossings} {s t : Fin 4}

/-- The four slots of the small circle. -/
private def circlePlaces (c d : Fin P.numCrossings) (s t : Fin 4) : Finset P.Place :=
  {inl (c, s), inl (c, s + 3), inl (d, t), inl (d, t + 1)}

private theorem rel_edge {B : Finset (Fin P.numCrossings)} (x : P.Place) :
    P.stateSetoid B x (P.edge x) :=
  .rel _ _ (.inl rfl)

private theorem rel_pair {B : Finset (Fin P.numCrossings)} (a : Fin P.numCrossings) (r r' : Fin 4)
    (h : (if a ∈ B then ![3, 2, 1, 0] r else ![1, 0, 3, 2] r) = r') :
    P.stateSetoid B (inl (a, r)) (inl (a, r')) :=
  .rel _ _ (.inr (by simp [smoothPartner, h]))

variable (hk : P.IsBigon c d s t) (hs : (s : ℕ) % 2 = 0)

include hk hs

omit hs in
private theorem even_right (hs : (s : ℕ) % 2 = 0) : (t : ℕ) % 2 = 0 :=
  hk.2.2.2 ▸ hs

/-- The points off the small circle keep their paths when `d` gets the `1`-smoothing. -/
theorem stateSetoid_le :
    P.stateSetoid {c} ≤ P.stateSetoid (insert d ({c} : Finset (Fin P.numCrossings))) := by
  have ht := even_right hk hs
  have hc : c ∈ insert d ({c} : Finset (Fin P.numCrossings)) := by simp
  have hd : d ∈ insert d ({c} : Finset (Fin P.numCrossings)) := by simp
  have e₁ := (by decide : ∀ s : Fin 4, (s : ℕ) % 2 = 0 → ![3, 2, 1, 0] s = s + 3) s hs
  have e₂ := (by decide : ∀ t : Fin 4, (t : ℕ) % 2 = 0 →
    ![3, 2, 1, 0] t = t + 3 ∧ ![3, 2, 1, 0] (t + 1) = t + 2) t ht
  let r := P.stateSetoid (insert d ({c} : Finset (Fin P.numCrossings)))
  have hcs : r (inl (d, t)) (inl (c, s)) := r.symm' (hk.2.1 ▸ rel_edge _)
  have h₁ : r (inl (d, t)) (inl (d, t + 1)) :=
    r.trans' hcs (r.trans' (rel_pair c s (s + 3) (by rw [if_pos hc, e₁]))
      (hk.2.2.1 ▸ rel_edge _))
  have hall : ∀ q, r (inl (d, t)) (inl (d, q)) := fun q => by
    have h₃ : r (inl (d, t)) (inl (d, t + 3)) := rel_pair d t (t + 3) (by rw [if_pos hd, e₂.1])
    have h₂ : r (inl (d, t)) (inl (d, t + 2)) :=
      r.trans' h₁ (rel_pair d (t + 1) (t + 2) (by rw [if_pos hd, e₂.2]))
    have := (by decide : ∀ q t : Fin 4, q = t ∨ q = t + 1 ∨ q = t + 2 ∨ q = t + 3) q t
    rcases this with rfl | rfl | rfl | rfl
    exacts [r.refl' _, h₁, h₂, h₃]
  refine Setoid.eqvGen_le ?_
  rintro x y (rfl | rfl)
  · exact rel_edge x
  · rcases x with ⟨a, q⟩ | o
    · by_cases had : a = d
      · subst had
        exact r.trans' (r.symm' (hall q)) (hall _)
      · exact rel_pair a q _ (by simp [had])
    · exact Setoid.refl' _ _

/-- The small circle runs through its four slots only. -/
private theorem mem_circlePlaces_of_rel {x : P.Place}
    (h : P.stateSetoid {c} (inl (c, s)) x) : x ∈ circlePlaces c d s t := by
  have ht := even_right hk hs
  have hdc : d ∉ ({c} : Finset (Fin P.numCrossings)) := by simpa using Ne.symm hk.1
  have e₁ := (by decide : ∀ s : Fin 4, (s : ℕ) % 2 = 0 →
    ![3, 2, 1, 0] s = s + 3 ∧ ![3, 2, 1, 0] (s + 3) = s) s hs
  have e₂ := (by decide : ∀ t : Fin 4, (t : ℕ) % 2 = 0 →
    ![1, 0, 3, 2] t = t + 1 ∧ ![1, 0, 3, 2] (t + 1) = t) t ht
  have hedge : ∀ x ∈ circlePlaces c d s t, P.edge x ∈ circlePlaces c d s t := by
    have h₁ := P.edge_edge (inl (c, s))
    have h₂ := P.edge_edge (inl (c, s + 3))
    rw [hk.2.1] at h₁
    rw [hk.2.2.1] at h₂
    simp only [circlePlaces, Finset.mem_insert, Finset.mem_singleton]
    rintro _ (rfl | rfl | rfl | rfl) <;> simp [hk.2.1, hk.2.2.1, h₁, h₂]
  have hpair : ∀ x ∈ circlePlaces c d s t, P.smoothPartner {c} x ∈ circlePlaces c d s t := by
    simp only [circlePlaces, Finset.mem_insert, Finset.mem_singleton]
    rintro _ (rfl | rfl | rfl | rfl) <;> simp [smoothPartner, hdc, e₁.1, e₁.2, e₂.1, e₂.2]
  have hle : P.stateSetoid {c} ≤ Setoid.ker fun x => x ∈ circlePlaces c d s t := by
    refine Setoid.eqvGen_le ?_
    rintro x y (rfl | rfl)
    · exact propext ⟨hedge x, fun h => by simpa [P.edge_edge] using hedge _ h⟩
    · exact propext ⟨hpair x, fun h => by simpa [P.smoothPartner_involutive _ x] using hpair _ h⟩
  exact (iff_of_eq (Setoid.ker_def.1 (hle h))).1 (by simp [circlePlaces])

/-- A slot off the small circle with the same paths at `d` and at `cd`. -/
private theorem exists_place_off (x : P.Place) :
    ∃ y, P.stateSetoid {d} x y ∧
      P.stateSetoid (insert d ({c} : Finset (Fin P.numCrossings))) x y ∧
      ¬ P.stateSetoid {c} (inl (c, s)) y := by
  by_cases hx : P.stateSetoid {c} (inl (c, s)) x
  swap
  · exact ⟨x, .refl _, .refl _, hx⟩
  have ht := even_right hk hs
  have e := (by decide : ∀ t : Fin 4, (t : ℕ) % 2 = 0 → ![3, 2, 1, 0] t = t + 3 ∧
    ![3, 2, 1, 0] (t + 1) = t + 2 ∧ t + 3 ≠ t ∧ t + 3 ≠ t + 1 ∧ t + 2 ≠ t ∧ t + 2 ≠ t + 1) t ht
  have hoff : ∀ q, q ≠ t → q ≠ t + 1 → ¬ P.stateSetoid {c} (inl (c, s)) (inl (d, q)) :=
    fun q h h' hr => by
      have := mem_circlePlaces_of_rel hk hs hr
      simp [circlePlaces, Ne.symm hk.1, h, h'] at this
  have key : ∀ B : Finset (Fin P.numCrossings), d ∈ B →
      P.stateSetoid B (inl (d, t)) (inl (d, t + 3)) ∧
      P.stateSetoid B (inl (c, s)) (inl (d, t + 3)) ∧
      P.stateSetoid B (inl (d, t + 1)) (inl (d, t + 2)) ∧
      P.stateSetoid B (inl (c, s + 3)) (inl (d, t + 2)) := fun B hB => by
    have h₃ : P.stateSetoid B (inl (d, t)) (inl (d, t + 3)) :=
      rel_pair d t _ (by rw [if_pos hB, e.1])
    have h₂ : P.stateSetoid B (inl (d, t + 1)) (inl (d, t + 2)) :=
      rel_pair d (t + 1) _ (by rw [if_pos hB, e.2.1])
    exact ⟨h₃, Setoid.trans' _ (hk.2.1 ▸ rel_edge _) h₃, h₂,
      Setoid.trans' _ (hk.2.2.1 ▸ rel_edge _) h₂⟩
  have hd₁ := key {d} (Finset.mem_singleton_self d)
  have hd₂ := key (insert d {c}) (Finset.mem_insert_self _ _)
  have hmem := mem_circlePlaces_of_rel hk hs hx
  simp only [circlePlaces, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact ⟨_, hd₁.2.1, hd₂.2.1, hoff _ e.2.2.1 e.2.2.2.1⟩
  · exact ⟨_, hd₁.2.2.2, hd₂.2.2.2, hoff _ e.2.2.2.2.1 e.2.2.2.2.2⟩
  · exact ⟨_, hd₁.1, hd₂.1, hoff _ e.2.2.1 e.2.2.2.1⟩
  · exact ⟨_, hd₁.2.2.1, hd₂.2.2.1, hoff _ e.2.2.2.2.1 e.2.2.2.2.2⟩

/-- The component of the corner slot at `c` is a circle. -/
theorem exists_smallCircle (h₁ : P.IsPlanar) {B : Finset (Fin P.numCrossings)} (hB : B = {c}) :
    ∃ K, stateComponent h₁ B (inl (inl (c, s))) = circleComponent K := by
  subst hB
  refine ⟨_, stateComponent_of_circle h₁ _ fun o ho => ?_⟩
  simpa [circlePlaces] using mem_circlePlaces_of_rel hk hs ho

variable (h₁ : P.IsPlanar)

/-- If the edges at all other slots lead to the boundary, there is no circle at `cd`. -/
theorem isEmpty_circle_insert (hfree : P.numFreeCircles = 0)
    (hout : ∀ x, x ≠ (c, s) → x ≠ (c, s + 3) → x ≠ (d, t) → x ≠ (d, t + 1) →
      ∃ o, P.edge (inl x) = inr o) :
    IsEmpty (stateSmoothing h₁ (insert d ({c} : Finset (Fin P.numCrossings)))).Circle := by
  have ht := even_right hk hs
  set B : Finset (Fin P.numCrossings) := insert d {c}
  have hd : d ∈ B := Finset.mem_insert_self _ _
  have e := (by decide : ∀ t : Fin 4, (t : ℕ) % 2 = 0 → ![3, 2, 1, 0] t = t + 3 ∧
    ![3, 2, 1, 0] (t + 1) = t + 2 ∧ t + 3 ≠ t ∧ t + 3 ≠ t + 1 ∧ t + 2 ≠ t ∧ t + 2 ≠ t + 1) t ht
  have hrim : ∀ {x}, (∃ o, P.edge (inl x) = inr o) → ∃ o, P.stateSetoid B (inl x) (inr o) :=
    fun ⟨o, ho⟩ => ⟨o, ho ▸ rel_edge _⟩
  have hne := hk.1.symm
  obtain ⟨o₃, ho₃⟩ := hrim (hout (d, t + 3) (by simp [hne]) (by simp [hne])
    (by simp [e.2.2.1]) (by simp [e.2.2.2.1]))
  obtain ⟨o₂, ho₂⟩ := hrim (hout (d, t + 2) (by simp [hne]) (by simp [hne])
    (by simp [e.2.2.2.2.1]) (by simp [e.2.2.2.2.2]))
  have hdt : P.stateSetoid B (inl (d, t)) (inr o₃) :=
    .trans _ _ _ (rel_pair d t _ (by rw [if_pos hd, e.1])) ho₃
  have hdt₁ : P.stateSetoid B (inl (d, t + 1)) (inr o₂) :=
    .trans _ _ _ (rel_pair d (t + 1) _ (by rw [if_pos hd, e.2.1])) ho₂
  refine ⟨fun K => ?_⟩
  rcases K with ⟨K, hK⟩ | f
  swap
  · exact f.isLt.not_ge (hfree.le.trans (Nat.zero_le _))
  obtain ⟨x, -, hx⟩ := mem_circleSet_iff.1 hK
  rcases x with x | o
  swap
  · exact hx o (.refl _)
  by_cases h₀ : x = (c, s)
  · exact hx o₃ (h₀ ▸ .trans _ _ _ (hk.2.1 ▸ rel_edge _) hdt)
  by_cases h₃ : x = (c, s + 3)
  · exact hx o₂ (h₃ ▸ .trans _ _ _ (hk.2.2.1 ▸ rel_edge _) hdt₁)
  by_cases h₄ : x = (d, t)
  · exact hx o₃ (h₄ ▸ hdt)
  by_cases h₅ : x = (d, t + 1)
  · exact hx o₂ (h₅ ▸ hdt₁)
  obtain ⟨o, ho⟩ := hrim (hout x h₀ h₃ h₄ h₅)
  exact hx o ho

variable {B' B₂ : Finset (Fin P.numCrossings)}
  [IsEmpty (stateSmoothing h₁ B₂).Circle] (hB' : B' = {c}) (hB₂ : B₂ = insert d {c})
  (g : (stateSmoothing h₁ B₂).Circle → (stateSmoothing h₁ B').Circle)
  (hmg : (stateSmoothing h₁ B').matching = (stateSmoothing h₁ B₂).matching)

include hB' hB₂

/-- A point on an arc at `c` is on that arc at `cd`. -/
theorem rename_of_arc (w : P.Spot)
    (h : ∃ κ, Component.rename g hmg κ = stateComponent h₁ B' w) :
    Component.rename g hmg (stateComponent h₁ B₂ w) = stateComponent h₁ B' w := by
  rcases w with x | f
  swap
  · exact (‹IsEmpty (stateSmoothing h₁ B₂).Circle›.false (inr f)).elim
  by_cases hx : ∃ o, P.stateSetoid B' x (inr o)
  · obtain ⟨o, ho⟩ := hx
    have ho₂ : P.stateSetoid B₂ x (inr o) := by
      subst hB' hB₂
      exact stateSetoid_le hk hs ho
    rw [stateComponent_of_rim h₁ B₂ ho₂, stateComponent_of_rim h₁ B' ho]
    rfl
  · obtain ⟨κ, hκ⟩ := h
    rw [stateComponent_of_circle h₁ B' (not_exists.1 hx)] at hκ
    induction κ using Quot.ind with
    | mk z =>
      rcases z with z | o
      · exact (‹IsEmpty (stateSmoothing h₁ B₂).Circle›.false z).elim
      · exact absurd hκ.symm (circleComponent_ne_endComponent _ o)

/-- Each point has one off the small circle with its components at `d` and at `cd`. -/
theorem exists_offCircle [Subsingleton (stateSmoothing h₁ B').Circle]
    {Bₛ : Finset (Fin P.numCrossings)} (hBₛ : Bₛ = {d}) (w : P.Spot) :
    ∃ w', stateComponent h₁ Bₛ w' = stateComponent h₁ Bₛ w ∧
      stateComponent h₁ B₂ w' = stateComponent h₁ B₂ w ∧
      Component.rename g hmg (stateComponent h₁ B₂ w') = stateComponent h₁ B' w' := by
  rcases w with x | f
  swap
  · exact (‹IsEmpty (stateSmoothing h₁ B₂).Circle›.false (inr f)).elim
  subst hB' hB₂ hBₛ
  obtain ⟨y, hy₁, hy₂, hy⟩ := exists_place_off hk hs x
  refine ⟨inl y, (stateComponent_eq_of_stateSetoid h₁ _ hy₁).symm,
    (stateComponent_eq_of_stateSetoid h₁ _ hy₂).symm,
    rename_of_arc hk hs h₁ rfl rfl g hmg _ ?_⟩
  by_cases hr : ∃ o, P.stateSetoid {c} y (inr o)
  · obtain ⟨o, ho⟩ := hr
    exact ⟨endComponent o, (stateComponent_of_rim h₁ _ ho).symm⟩
  · refine absurd ?_ hy
    have hcs : ∀ o, ¬ P.stateSetoid {c} (inl (c, s)) (inr o) := fun o ho => by
      simpa [circlePlaces] using mem_circlePlaces_of_rel hk hs ho
    have : closureUnder P.edge (P.smoothPartner {c}) (inl (c, s)) =
        closureUnder P.edge (P.smoothPartner {c}) y := congrArg Subtype.val (inl_injective
      (@Subsingleton.elim _ ‹Subsingleton (stateSmoothing h₁ {c}).Circle›
      (inl ⟨closureUnder P.edge (P.smoothPartner {c}) (inl (c, s)),
        mem_circleSet_iff.2 ⟨_, rfl, hcs⟩⟩ : (stateSmoothing h₁ {c}).Circle)
      (inl ⟨closureUnder P.edge (P.smoothPartner {c}) y,
        mem_circleSet_iff.2 ⟨_, rfl, not_exists.1 hr⟩⟩)))
    exact (mem_closureUnder_iff P.edge.injective (P.smoothPartner_involutive _).injective).1
      (this ▸ (mem_closureUnder_iff P.edge.injective
        (P.smoothPartner_involutive {c}).injective).2 (Setoid.refl' _ y))

end Canon.UnorientedVirtualTangleDiagram.IsBigon

end
