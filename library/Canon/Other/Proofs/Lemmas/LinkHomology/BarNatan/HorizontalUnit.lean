import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.HorizontalGluing

/-!
# Filling the holes with product cobordisms

The curtains and cylinders in the holes glue with those over the diagram to the product cobordism
of the filled smoothing.
-/

namespace Canon.ArcCode

open Sum BarNatan BarNatan.ComponentData

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} (D : ArcCode k l) {S : ∀ i, Smoothing (k i)}

variable (S) in
/-- The product component that a label belongs to: a circle, or a path or loop of marked points. -/
noncomputable def productNode :
    D.FillLabel S S → ((Σ i, (S i).Circle) ⊕ Fin D.numFreeCircles) ⊕ Finset (Point k l) :=
  let node : (D.fillSmoothing S).Circle →
      ((Σ i, (S i).Circle) ⊕ Fin D.numFreeCircles) ⊕ Finset (Point k l) :=
    Sum.elim (fun c => inl (inl c)) (Sum.elim (fun C => inr (D.loopPoints S C))
      fun c => inl (inr c))
  Sum.elim (Sum.elim node (Sum.elim node fun o => inr (orbitSet [holePartner S, D.arc] (inr o))))
    fun x => inr (orbitSet [holePartner S, D.arc] (inl x))

theorem productNode_pointLabel (x : Point k l) :
    D.productNode S (D.pointLabel S S x) = inr (orbitSet [holePartner S, D.arc] x) := by
  rcases x with x | o <;> rfl

/-- The pieces glued for product cobordisms in the holes have no degree or dots, have boundary,
and each lies in one product component. -/
theorem productPiece {p : ComponentData (D.FillLabel S S)}
    (hp : p ∈ D.gluingPieces fun i => Cobordism.id (S i)) :
    (p.degree = 0 ∧ p.dots = 0) ∧ p.boundary.Nonempty ∧
      ∀ a ∈ p.boundary, ∀ b ∈ p.boundary, D.productNode S a = D.productNode S b := by
  suffices (p.degree = 0 ∧ p.dots = 0) ∧ p.boundary.Nonempty ∧
      ∃ v, ∀ a ∈ p.boundary, D.productNode S a = v by
    obtain ⟨h₁, h₂, v, hv⟩ := this
    exact ⟨h₁, h₂, fun a ha b hb => (hv a ha).trans (hv b hb).symm⟩
  rcases Multiset.mem_add.1 hp with hp | hp
  · obtain ⟨i, -, hp⟩ := Multiset.mem_bind.1 hp
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
    simp only [Cobordism.id_components, Cobordism.idComponents, Multiset.mem_add,
      Multiset.mem_map] at hq
    rcases hq with ⟨c, -, rfl⟩ | ⟨j, -, rfl⟩
    · refine ⟨⟨rfl, rfl⟩, Finset.Nonempty.image ⟨inl c, Finset.mem_insert_self _ _⟩ _,
        inl (inl ⟨i, c⟩), fun a ha => ?_⟩
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
      rcases Finset.mem_insert.1 hb with rfl | hb
      · rfl
      · rw [Finset.mem_singleton.1 hb]
        rfl
    · refine ⟨⟨rfl, rfl⟩, Finset.Nonempty.image ⟨inr (inr j), Finset.mem_insert_self _ _⟩ _,
        inr (orbitSet [holePartner S, D.arc] (inl ⟨i, j⟩)), fun a ha => ?_⟩
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
      rcases Finset.mem_insert.1 hb with rfl | hb
      · rfl
      · rw [Finset.mem_singleton.1 hb]
        exact congrArg inr (orbitSet_apply (l := [holePartner S, D.arc]) List.mem_cons_self
          (inl ⟨i, j⟩ : Point k l))
  · rcases D.mem_joiningPieces.1 hp with ⟨x, rfl⟩ | ⟨c, rfl⟩ | ⟨C, rfl⟩ | ⟨C, rfl⟩
    · refine ⟨⟨rfl, rfl⟩, Finset.Nonempty.image ⟨x, Finset.mem_insert_self _ _⟩ _,
        inr (orbitSet [holePartner S, D.arc] x), fun a ha => ?_⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ha
      rw [productNode_pointLabel]
      rcases Finset.mem_insert.1 hy with rfl | hy
      · rfl
      · rw [Finset.mem_singleton.1 hy, orbitSet_apply (by simp)]
    · refine ⟨⟨rfl, rfl⟩, Finset.insert_nonempty _ _, inl (inr c), fun a ha => ?_⟩
      rcases Finset.mem_insert.1 ha with rfl | ha
      · rfl
      · rw [Finset.mem_singleton.1 ha]
        rfl
    all_goals
      refine ⟨⟨rfl, rfl⟩, Finset.insert_nonempty _ _, inr (D.loopPoints S C), fun a ha => ?_⟩
      rcases Finset.mem_insert.1 ha with rfl | ha
      · rfl
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ha
        rw [productNode_pointLabel, ← loopPoints_eq_orbitSet hy]

/-- Product cobordisms in the holes give the product cobordism of the filled smoothing. -/
theorem fillComponents_id :
    D.fillComponents S S (fun i => Cobordism.idComponents (S i)) =
      Cobordism.idComponents (D.fillSmoothing S) := by
  set f := fun i => Cobordism.id (S i) with hf
  change D.fillComponents S S (fun i => (f i).components) = _
  set X := D.gluingPieces f with hX
  have hnonempty : ∀ Q ∈ amalgamate X, ∃ a, inl a ∈ Q.boundary := by
    intro Q hQ
    obtain ⟨b, hb⟩ := nonempty_of_mem_amalgamate (fun p hp => (D.productPiece hp).2.1) hQ
    rcases b with a | x
    · exact ⟨a, hb⟩
    · have hx : inl x ∈ D.componentPoints Q := D.mem_componentPoints.2 hb
      by_cases h : ∀ o, inr o ∉ orbitSet [holePartner S, D.arc] (inl x : Point k l)
      · obtain ⟨C, hC⟩ := exists_loopPoints_eq h
        exact ⟨_, (D.loopAtom_mem_iff_left hQ (hC ▸ mem_orbitSet_self)).2 hx⟩
      · simp only [not_forall, not_not] at h
        obtain ⟨o, ho⟩ := h
        exact ⟨_, D.mem_componentPoints.1 (D.orbitSet_subset_componentPoints hQ (.inl rfl) hx ho)⟩
  refine eq_of_forall_mem (D.countP_fillComponents f)
    Cobordism.countP_idComponents ?_ ?_ ?_
  · intro p hp
    obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.1 hp
    obtain ⟨a, ha⟩ := hnonempty Q hQ
    exact ⟨a, (mem_comap_boundary _).2 ha⟩
  · intro p hp
    simp only [Cobordism.idComponents, Multiset.mem_add, Multiset.mem_map] at hp
    rcases hp with ⟨c, -, rfl⟩ | ⟨i, -, rfl⟩ <;> exact Finset.insert_nonempty _ _
  intro p hp
  obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.1 hp
  obtain ⟨hdeg, hdots⟩ := degree_dots_of_mem_amalgamate (fun p hp => (D.productPiece hp).1) hQ
  have hlabel : ∀ {a b}, a ∈ Q.boundary → b ∈ Q.boundary →
      D.productNode S a = D.productNode S b :=
    fun ha hb => label_eq_of_mem_amalgamate (D.productNode S)
      (fun p hp => (D.productPiece hp).2.2) hQ ha hb
  -- the two copies of a circle are together
  have hboth : ∀ c, (inl (inl c) ∈ Q.boundary ↔ inl (inr (inl c)) ∈ Q.boundary) := by
    rintro (⟨i, c⟩ | C | c)
    · have hm : (Cobordism.cylinder c).map (D.holeLabel S S i) ∈ X :=
        Multiset.mem_add.2 (.inl (Multiset.mem_bind.2 ⟨i, by simp, Multiset.mem_map_of_mem _
          (Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _ (Finset.mem_univ c))))⟩))
      have h₁ : inl (inl (inl ⟨i, c⟩)) ∈
          ((Cobordism.cylinder c).map (D.holeLabel S S i)).boundary :=
        Finset.mem_image.2 ⟨inl c, Finset.mem_insert_self _ _, rfl⟩
      have h₂ : inl (inr (inl (inl ⟨i, c⟩))) ∈
          ((Cobordism.cylinder c).map (D.holeLabel S S i)).boundary :=
        Finset.mem_image.2 ⟨inr (inl c), Finset.mem_insert.2 (.inr (Finset.mem_singleton_self _)),
          rfl⟩
      exact ⟨mem_boundary_of_share hQ hm h₁ h₂, mem_boundary_of_share hQ hm h₂ h₁⟩
    · obtain ⟨x, hx⟩ := loopPoints_nonempty C
      exact (D.loopAtom_mem_iff_left hQ hx).trans (D.loopAtom_mem_iff_right hQ hx).symm
    · have hm : (⟨{inl (inl (inr (inr c))), inl (inr (inl (inr (inr c))))}, 0, 0⟩ :
          ComponentData (D.FillLabel S S)) ∈ X :=
        Multiset.mem_add.2 (.inr (D.mem_joiningPieces.2 (.inr (.inl ⟨c, rfl⟩))))
      exact ⟨mem_boundary_of_share hQ hm (Finset.mem_insert_self _ _)
          (Finset.mem_insert.2 (.inr (Finset.mem_singleton_self _))),
        mem_boundary_of_share hQ hm (Finset.mem_insert.2 (.inr (Finset.mem_singleton_self _)))
          (Finset.mem_insert_self _ _)⟩
  have hnode : ∀ c c' : (D.fillSmoothing S).Circle,
      D.productNode S (inl (inl c)) = D.productNode S (inl (inl c')) → c = c' := by
    rintro (c | C | c) (c' | C' | c') h <;> simp [productNode] at h <;>
      first
      | rw [h]
      | exact congrArg (fun C => inr (inl C)) (loopPoints_injective h)
  have hrim : ∀ (c : (D.fillSmoothing S).Circle) o,
      D.productNode S (inl (inl c)) ≠ D.productNode S (inl (inr (inr o))) := by
    rintro (c | C | c) o h <;> simp [productNode] at h
    exact inr_notMem_loopPoints C o (h ▸ mem_orbitSet_self)
  have hcircle : ∀ c, inl (inl c) ∈ Q.boundary →
      Q.comap inl = Cobordism.cylinder (S := D.fillSmoothing S) c := by
    intro c hc
    refine ComponentData.ext (Finset.ext fun a => ?_) hdeg hdots
    rw [mem_comap_boundary]
    simp only [Cobordism.cylinder, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro ha
      rcases a with c' | c' | o
      · exact .inl (congrArg inl (hnode _ _ (hlabel ha hc)))
      · have h := hlabel ha hc
        exact .inr (congrArg (inr ∘ inl) (hnode c' c h))
      · exact absurd (hlabel hc ha) (hrim c o)
    · rintro (rfl | rfl)
      exacts [hc, (hboth c).1 hc]
  simp only [Cobordism.idComponents, Multiset.mem_add, Multiset.mem_map]
  obtain ⟨a, ha⟩ := hnonempty Q hQ
  rcases a with c | c | o
  · exact .inl ⟨c, Finset.mem_univ c, (hcircle c ha).symm⟩
  · exact .inl ⟨c, Finset.mem_univ c, (hcircle c ((hboth c).2 ha)).symm⟩
  · refine .inr ⟨min o ((D.fillSmoothing S).arc o), ?_, ?_⟩
    · simp only [Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases lt_or_gt_of_ne ((D.fillSmoothing S).arc_ne o) with h | h
      · rw [min_eq_right h.le, Smoothing.arc_arc]
        exact h
      · rwa [min_eq_left h.le]
    refine ComponentData.ext (Finset.ext fun a => ?_) hdeg.symm hdots.symm
    rw [mem_comap_boundary]
    have hpair : ({inr (inr (min o ((D.fillSmoothing S).arc o))),
        inr (inr ((D.fillSmoothing S).arc (min o ((D.fillSmoothing S).arc o))))} :
          Finset (Atom (D.fillSmoothing S) (D.fillSmoothing S))) =
        {inr (inr o), inr (inr ((D.fillSmoothing S).arc o))} := by
      rcases min_choice o ((D.fillSmoothing S).arc o) with h | h <;> rw [h]
      rw [Smoothing.arc_arc, Finset.pair_comm]
    simp only [Cobordism.curtain, hpair, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact ha
      · exact D.mem_componentPoints.1
          (D.rimPartner_mem_componentPoints hQ (.inl rfl)
            ((D.mem_componentPoints (x := inr o)).2 ha))
    · intro ha'
      rcases a with c | c | o'
      · exact absurd (hlabel ha' ha) (hrim c o)
      · exact absurd (hlabel ha' ha) (hrim c o)
      · have h := hlabel ha ha'
        simp only [productNode, Sum.elim_inl, Sum.elim_inr, inr.injEq] at h
        rcases (D.eqvGen_inr_iff S).1 (orbitSet_eq_iff.1 h) with e | e
        · exact .inl (by rw [e])
        · exact .inr (by rw [e]; rfl)

end Canon.ArcCode
