import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.HorizontalGluing

/-!
# Stacking and filling commute

Filling the holes with stacked cobordisms gives the stack of the two filled cobordisms.
-/

namespace Canon.ArcCode

open Sum BarNatan BarNatan.ComponentData

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} (D : ArcCode k l) (S T U : ∀ i, Smoothing (k i))

/-- The labels of two stacked filled diagrams, with one copy of each segment over a hole point. -/
abbrev MergedLabel : Type :=
  ((D.fillSmoothing S).Circle ⊕ ((D.fillSmoothing T).Circle ⊕
    ((D.fillSmoothing U).Circle ⊕ Fin l))) ⊕
    Σ i, Fin (k i)

/-- The labels of two stacked filled diagrams, with a segment on each level over a hole point. -/
abbrev StackedLabel : Type :=
  ((D.fillSmoothing S).Circle ⊕ ((D.fillSmoothing T).Circle ⊕
    ((D.fillSmoothing U).Circle ⊕ Fin l))) ⊕
    ((Σ i, Fin (k i)) ⊕ Σ i, Fin (k i))

set_option synthInstance.maxSize 1024 in
instance : DecidableEq ((D.fillSmoothing S).Circle ⊕
    ((D.fillSmoothing T).Circle ⊕ ((D.fillSmoothing U).Circle ⊕ Fin l))) :=
  inferInstance

instance : DecidableEq (D.MergedLabel S T U) :=
  inferInstance

instance : DecidableEq (D.StackedLabel S T U) :=
  inferInstance

/-- The labels of the lower level. -/
def lowerLift : D.FillLabel S T → D.StackedLabel S T U :=
  Sum.map Cobordism.lowerIncl inl

/-- The labels of the upper level. -/
def upperLift : D.FillLabel T U → D.StackedLabel S T U :=
  Sum.map Cobordism.upperIncl inr

/-- The labels that survive, with the segments over hole points. -/
def outerLift : D.FillLabel S U → D.MergedLabel S T U :=
  Sum.map Cobordism.outerIncl id

/-- The labels of two stacked cobordisms in a hole. -/
def stackLift (i : Fin d) :
    (S i).Circle ⊕ ((T i).Circle ⊕ ((U i).Circle ⊕ Fin (k i))) → D.MergedLabel S T U :=
  Sum.elim (fun c => inl (inl (inl ⟨i, c⟩)))
    (Sum.elim (fun c => inl (inr (inl (inl ⟨i, c⟩))))
      (Sum.elim (fun c => inl (inr (inr (inl (inl ⟨i, c⟩))))) fun x => inr ⟨i, x⟩))

/-- A hole point of a loop. -/
theorem exists_inl_mem_loopPoints (C : D.HoleLoop T) : ∃ x, inl x ∈ D.loopPoints T C := by
  obtain ⟨x | o, hx⟩ := loopPoints_nonempty C
  · exact ⟨x, hx⟩
  · exact absurd hx (inr_notMem_loopPoints C o)

/-- Merge the two levels over the holes, send a middle loop to a point on it and a middle closed
arc to the lower one. -/
noncomputable def mergeLevels : D.StackedLabel S T U → D.MergedLabel S T U :=
  Sum.elim
    (Sum.elim (fun c => inl (inl c))
      (Sum.elim
        (Sum.elim (fun c => inl (inr (inl (inl c))))
          (Sum.elim (fun C => inr (D.exists_inl_mem_loopPoints T C).choose)
            fun c => inl (inl (inr (inr c)))))
        fun a => inl (inr (inr a))))
    (Sum.elim inr inr)

variable {S T U} (f : ∀ i, Cobordism (S i) (T i)) (g : ∀ i, Cobordism (T i) (U i))

/-- The pieces of the two filled cobordisms on the labels of the stack. -/
abbrev stackedPieces : Multiset (ComponentData (D.StackedLabel S T U)) :=
  (D.gluingPieces f).map (ComponentData.map (D.lowerLift S T U)) +
    (D.gluingPieces g).map (ComponentData.map (D.upperLift S T U))

theorem countP_amalgamate_comp_le (a : (D.fillSmoothing T).Circle) :
    ((Finset.univ : Finset (Fin d)).val.bind fun i =>
      (amalgamate ((f i).components.map (ComponentData.map Cobordism.lowerIncl) +
        (g i).components.map (ComponentData.map Cobordism.upperIncl))).map
        (ComponentData.map (D.stackLift S T U i))).countP
      (fun p => inl (inr (inl a)) ∈ p.boundary) ≤ 1 := by
  rw [countP_bind, Finset.sum_map_val]
  simp only [Multiset.countP_map, ← Multiset.countP_eq_card_filter]
  rcases a with ⟨i, c⟩ | a
  · rw [Finset.sum_eq_single i]
    · refine le_trans (le_of_eq (Multiset.countP_congr rfl fun q _ => propext ⟨fun h => ?_,
        fun h => ?_⟩)) (isSeparated_amalgamate _ (inr (inl c)))
      · obtain ⟨b, hb, e⟩ := Finset.mem_image.1 h
        rcases b with b | b | b | b <;> cases e
        exact hb
      · exact Finset.mem_image.2 ⟨_, h, rfl⟩
    · intro j _ hj
      rw [Multiset.countP_eq_zero]
      intro q _ h
      obtain ⟨b, -, e⟩ := Finset.mem_image.1 h
      rcases b with b | b | b | b <;> cases e
      exact hj rfl
    · simp
  · refine le_of_eq_of_le (Finset.sum_eq_zero fun j _ => ?_) zero_le_one
    rw [Multiset.countP_eq_zero]
    intro q _ h
    obtain ⟨b, -, e⟩ := Finset.mem_image.1 h
    rcases b with b | b | b | b <;> cases e

theorem mergeLevels_comp_lowerLift_holeLabel (i : Fin d) :
    D.mergeLevels S T U ∘ D.lowerLift S T U ∘ D.holeLabel S T i =
      D.stackLift S T U i ∘ Cobordism.lowerIncl := by
  funext a
  rcases a with a | a | a <;> rfl

theorem mergeLevels_comp_upperLift_holeLabel (i : Fin d) :
    D.mergeLevels S T U ∘ D.upperLift S T U ∘ D.holeLabel T U i =
      D.stackLift S T U i ∘ Cobordism.upperIncl := by
  funext a
  rcases a with a | a | a <;> rfl

theorem mergeLevels_lowerLift_pointLabel (x : Point k l) :
    D.mergeLevels S T U (D.lowerLift S T U (D.pointLabel S T x)) =
      D.outerLift S T U (D.pointLabel S U x) := by
  rcases x with x | o <;> rfl

theorem mergeLevels_upperLift_pointLabel (x : Point k l) :
    D.mergeLevels S T U (D.upperLift S T U (D.pointLabel T U x)) =
      D.outerLift S T U (D.pointLabel S U x) := by
  rcases x with x | o <;> rfl

/-- In a stack, the two segments over a point lie on one component. -/
theorem gluedTogether_levels (x : Point k l) :
    GluedTogether (D.stackedPieces f g) (D.upperLift S T U (D.pointLabel T U x))
      (D.lowerLift S T U (D.pointLabel S T x)) := by
  have hlow : ∀ {a b}, Relation.EqvGen (Step [holePartner T, D.arc]) a b →
      GluedTogether (D.stackedPieces f g) (D.lowerLift S T U (D.pointLabel S T a))
        (D.lowerLift S T U (D.pointLabel S T b)) := by
    refine fun {a b} h => GluedTogether.of_eqvGen
      (fun y => D.lowerLift S T U (D.pointLabel S T y)) (fun σ hσ y => ?_) h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
    rcases hσ with rfl | rfl
    · rcases y with ⟨i, j⟩ | o
      · obtain ⟨q, hq, hb, hmem⟩ := D.exists_piece_of_hole f i (inr (inr j))
        obtain ⟨hcl, -⟩ := (f i).isSurface q hq
        refine .of_mem (Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _ hmem)))
          (Finset.mem_image.2 ⟨_, Finset.mem_image.2 ⟨_, hb, rfl⟩, rfl⟩)
          (Finset.mem_image.2 ⟨_, Finset.mem_image.2 ⟨inr (inr ((T i).arc j)),
            by simpa [walls] using (hcl j (by simpa [walls] using hb)).2, rfl⟩, rfl⟩)
      · exact fun _ _ => Iff.rfl
    · obtain ⟨p, hp, h₁, h₂⟩ := D.exists_piece_of_point f y
      exact .of_mem (Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _ hp)))
        (Finset.mem_image_of_mem _ h₁) (Finset.mem_image_of_mem _ h₂)
  have hupp : ∀ {a b}, Relation.EqvGen (Step [holePartner T, D.arc]) a b →
      GluedTogether (D.stackedPieces f g) (D.upperLift S T U (D.pointLabel T U a))
        (D.upperLift S T U (D.pointLabel T U b)) := by
    refine fun {a b} h => GluedTogether.of_eqvGen
      (fun y => D.upperLift S T U (D.pointLabel T U y)) (fun σ hσ y => ?_) h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
    rcases hσ with rfl | rfl
    · rcases y with ⟨i, j⟩ | o
      · obtain ⟨q, hq, hb, hmem⟩ := D.exists_piece_of_hole g i (inr (inr j))
        obtain ⟨hcl, -⟩ := (g i).isSurface q hq
        refine .of_mem (Multiset.mem_add.2 (.inr (Multiset.mem_map_of_mem _ hmem)))
          (Finset.mem_image.2 ⟨_, Finset.mem_image.2 ⟨_, hb, rfl⟩, rfl⟩)
          (Finset.mem_image.2 ⟨_, Finset.mem_image.2 ⟨inr (inr ((T i).arc j)),
            by simpa [walls] using (hcl j (by simpa [walls] using hb)).1, rfl⟩, rfl⟩)
      · exact fun _ _ => Iff.rfl
    · obtain ⟨p, hp, h₁, h₂⟩ := D.exists_piece_of_point g y
      exact .of_mem (Multiset.mem_add.2 (.inr (Multiset.mem_map_of_mem _ hp)))
        (Finset.mem_image_of_mem _ h₁) (Finset.mem_image_of_mem _ h₂)
  by_cases h : ∀ o, inr o ∉ orbitSet [holePartner T, D.arc] x
  · obtain ⟨C, hC⟩ := exists_loopPoints_eq h
    have hx : x ∈ D.loopPoints T C := hC ▸ mem_orbitSet_self
    intro Q hQ
    have e₁ : GluedTogether (D.stackedPieces f g) (D.upperLift S T U (D.pointLabel T U x))
        (inl (inr (inl (inr (inl C))))) :=
      .of_mem (Multiset.mem_add.2 (.inr (Multiset.mem_map_of_mem _ (Multiset.mem_add.2
          (.inr (D.mem_joiningPieces.2 (.inr (.inr (.inl ⟨C, rfl⟩)))))))))
        (Finset.mem_image.2 ⟨_, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx), rfl⟩)
        (Finset.mem_image.2 ⟨_, Finset.mem_insert_self _ _, rfl⟩)
    have e₂ : GluedTogether (D.stackedPieces f g) (D.lowerLift S T U (D.pointLabel S T x))
        (inl (inr (inl (inr (inl C))))) :=
      .of_mem (Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _ (Multiset.mem_add.2
          (.inr (D.mem_joiningPieces.2 (.inr (.inr (.inr ⟨C, rfl⟩)))))))))
        (Finset.mem_image.2 ⟨_, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx), rfl⟩)
        (Finset.mem_image.2 ⟨_, Finset.mem_insert_self _ _, rfl⟩)
    exact (e₁ Q hQ).trans (e₂ Q hQ).symm
  · simp only [not_forall, not_not] at h
    obtain ⟨o, ho⟩ := h
    intro Q hQ
    exact (hupp (mem_orbitSet.1 ho) Q hQ).trans (hlow (mem_orbitSet.1 ho) Q hQ).symm

/-- Each label of a stack lies on one component with its merged label. -/
theorem gluedTogether_mergeLevels (a : D.StackedLabel S T U) :
    GluedTogether (D.stackedPieces f g) a (Sum.map id inl (D.mergeLevels S T U a)) := by
  rcases a with (c | (c | C | c) | a) | x | x
  any_goals exact fun _ _ => Iff.rfl
  · exact .of_mem (Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _ (Multiset.mem_add.2
        (.inr (D.mem_joiningPieces.2 (.inr (.inr (.inr ⟨C, rfl⟩)))))))))
      (Finset.mem_image.2 ⟨_, Finset.mem_insert_self _ _, rfl⟩)
      (Finset.mem_image.2 ⟨_, Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (D.exists_inl_mem_loopPoints T C).choose_spec), rfl⟩)
  · exact .of_mem (Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _ (Multiset.mem_add.2
        (.inr (D.mem_joiningPieces.2 (.inr (.inl ⟨c, rfl⟩))))))))
      (Finset.mem_image.2 ⟨_, Finset.mem_insert.2 (.inr (Finset.mem_singleton_self _)), rfl⟩)
      (Finset.mem_image.2 ⟨_, Finset.mem_insert_self _ _, rfl⟩)
  · exact D.gluedTogether_levels f g (inl x)

/-- The stack of two filled cobordisms, with the middle level merged before forgetting it. -/
theorem compComponents_fillComponents_eq :
    Cobordism.compComponents (D.fillComponents S T fun i => (f i).components)
        (D.fillComponents T U fun i => (g i).components) =
      (amalgamate ((D.stackedPieces f g).map (ComponentData.map (D.mergeLevels S T U)))).map
        (comap (inl ∘ Cobordism.outerIncl (T := D.fillSmoothing T))) := by
  have hlow : ∀ p : ComponentData (D.FillLabel S T),
      (p.comap inl).map (Cobordism.lowerIncl (U := D.fillSmoothing U)) =
        (p.map (D.lowerLift S T U)).comap inl :=
    map_comap_of_pullback inl (fun _ => rfl) fun c b e => by
      rcases c with c | c <;> cases e
      exact ⟨c, rfl, rfl⟩
  have hupp : ∀ p : ComponentData (D.FillLabel T U),
      (p.comap inl).map (Cobordism.upperIncl (S := D.fillSmoothing S)) =
        (p.map (D.upperLift S T U)).comap inl :=
    map_comap_of_pullback inl (fun _ => rfl) fun c b e => by
      rcases c with c | c <;> cases e
      exact ⟨c, rfl, rfl⟩
  have hF : amalgamate ((amalgamate (D.gluingPieces f)).map
      (ComponentData.map (D.lowerLift S T U)) +
      (amalgamate (D.gluingPieces g)).map (ComponentData.map (D.upperLift S T U))) =
      amalgamate (D.stackedPieces f g) := by
    rw [amalgamate_map_amalgamate_add, add_comm, amalgamate_map_amalgamate_add, add_comm]
  have hforget : ∀ a : D.StackedLabel S T U, a ∉ Set.range inl →
      ((amalgamate (D.gluingPieces f)).map (ComponentData.map (D.lowerLift S T U)) +
        (amalgamate (D.gluingPieces g)).map (ComponentData.map (D.upperLift S T U))).countP
        (fun p => a ∈ p.boundary) ≤ 1 := by
    rintro (a | x | x) ha
    · exact absurd ⟨a, rfl⟩ ha
    all_goals
      rw [Multiset.countP_add, Multiset.countP_map, Multiset.countP_map,
        ← Multiset.countP_eq_card_filter, ← Multiset.countP_eq_card_filter]
    · rw [(Multiset.countP_eq_zero (s := amalgamate (D.gluingPieces g))).2
          fun q _ h => ?_, add_zero]
      · refine le_trans (le_of_eq (Multiset.countP_congr rfl fun q _ => propext ⟨fun h => ?_,
          fun h => ?_⟩)) (isSeparated_amalgamate (D.gluingPieces f) (inr x))
        · obtain ⟨b, hb, e⟩ := Finset.mem_image.1 h
          rcases b with b | b <;> cases e
          exact hb
        · exact Finset.mem_image.2 ⟨_, h, rfl⟩
      · obtain ⟨b, -, e⟩ := Finset.mem_image.1 h
        rcases b with b | b <;> cases e
    · rw [(Multiset.countP_eq_zero (s := amalgamate (D.gluingPieces f))).2
          fun q _ h => ?_, zero_add]
      · refine le_trans (le_of_eq (Multiset.countP_congr rfl fun q _ => propext ⟨fun h => ?_,
          fun h => ?_⟩)) (isSeparated_amalgamate (D.gluingPieces g) (inr x))
        · obtain ⟨b, hb, e⟩ := Finset.mem_image.1 h
          rcases b with b | b <;> cases e
          exact hb
        · exact Finset.mem_image.2 ⟨_, h, rfl⟩
      · obtain ⟨b, -, e⟩ := Finset.mem_image.1 h
        rcases b with b | b <;> cases e
  have e₁ : ((amalgamate (D.gluingPieces f)).map (comap inl)).map
      (ComponentData.map (Cobordism.lowerIncl (S := D.fillSmoothing S) (T := D.fillSmoothing T)
        (U := D.fillSmoothing U))) =
      ((amalgamate (D.gluingPieces f)).map (ComponentData.map (D.lowerLift S T U))).map
        (comap inl) := by
    simp only [Multiset.map_map]
    exact Multiset.map_congr rfl fun p _ => hlow p
  have e₂ : ((amalgamate (D.gluingPieces g)).map (comap inl)).map
      (ComponentData.map (Cobordism.upperIncl (S := D.fillSmoothing S) (T := D.fillSmoothing T)
        (U := D.fillSmoothing U))) =
      ((amalgamate (D.gluingPieces g)).map (ComponentData.map (D.upperLift S T U))).map
        (comap inl) := by
    simp only [Multiset.map_map]
    exact Multiset.map_congr rfl fun p _ => hupp p
  rw [amalgamate_map_of_forall]
  · show (amalgamate (((amalgamate (D.gluingPieces f)).map (comap inl)).map
        (ComponentData.map (Cobordism.lowerIncl (S := D.fillSmoothing S) (T := D.fillSmoothing T)
        (U := D.fillSmoothing U))) +
      ((amalgamate (D.gluingPieces g)).map (comap inl)).map
        (ComponentData.map (Cobordism.upperIncl (S := D.fillSmoothing S) (T := D.fillSmoothing T)
        (U := D.fillSmoothing U))))).map
          (comap (Cobordism.outerIncl (S := D.fillSmoothing S) (T := D.fillSmoothing T)
            (U := D.fillSmoothing U))) = _
    rw [e₁, e₂, ← Multiset.map_add, amalgamate_map_comap_of_forgotten _ hforget, hF,
      Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun Q hQ => ?_
    simp only [Function.comp_apply, comap_comap]
    refine ComponentData.ext (Finset.ext fun a => ?_) rfl rfl
    simp only [mem_comap_boundary, map_boundary, Finset.mem_image]
    have hfix : D.mergeLevels S T U (inl (Cobordism.outerIncl a)) =
        inl (Cobordism.outerIncl a) := by
      rcases a with a | a | a <;> rfl
    refine ⟨fun h => ⟨_, h, hfix⟩, fun ⟨b, hb, e⟩ => ?_⟩
    have := (D.gluedTogether_mergeLevels f g b Q hQ).1 hb
    rw [e] at this
    exact this
  · intro Q hQ Q' hQ' a ha b hb e
    have h₁ := (D.gluedTogether_mergeLevels f g a Q hQ).1 ha
    rw [e] at h₁
    exact (D.gluedTogether_mergeLevels f g b Q hQ).2 h₁

/-- The pieces in the holes of two stacked cobordisms, on the merged labels. -/
abbrev mergedHolePieces : Multiset (ComponentData (D.MergedLabel S T U)) :=
  (Finset.univ : Finset (Fin d)).val.bind fun i =>
    ((f i).components.map (ComponentData.map Cobordism.lowerIncl) +
      (g i).components.map (ComponentData.map Cobordism.upperIncl)).map
      (ComponentData.map (D.stackLift S T U i))

/-- Filling the holes with stacks, on the merged labels. -/
theorem fillComponents_comp_eq :
    D.fillComponents S U (fun i => Cobordism.compComponents (f i).components (g i).components) =
      (amalgamate (D.mergedHolePieces f g +
        (D.joiningPieces S U).map (ComponentData.map (D.outerLift S T U)))).map
        (comap (inl ∘ Cobordism.outerIncl (T := D.fillSmoothing T))) := by
  have hκ : Function.Injective (D.outerLift S T U) :=
    (Function.injective_id.sumMap inr_injective).sumMap Function.injective_id
  have hpull : ∀ i (p : ComponentData ((S i).Circle ⊕ ((T i).Circle ⊕ ((U i).Circle ⊕ Fin (k i))))),
      (p.comap (Cobordism.outerIncl (T := T i))).map (D.holeLabel S U i) =
      (p.map (D.stackLift S T U i)).comap (D.outerLift S T U) := fun i =>
    map_comap_of_pullback _ (fun x => by rcases x with x | x | x <;> rfl) fun c b e => by
      rcases c with c | c | c | c <;> rcases b with (b | b | b) | b <;> cases e
      exacts [⟨inl c, rfl, rfl⟩, ⟨inr (inl c), rfl, rfl⟩, ⟨inr (inr c), rfl, rfl⟩]
  set Y := (D.joiningPieces S U).map (ComponentData.map (D.outerLift S T U)) with hY
  have hJ : D.joiningPieces S U = Y.map (comap (D.outerLift S T U)) := by
    rw [hY, Multiset.map_map]
    exact ((Multiset.map_congr rfl fun p _ => comap_map _ hκ).trans (Multiset.map_id' _)).symm
  rw [fillComponents]
  set Z := (Finset.univ : Finset (Fin d)).val.bind fun i =>
    (amalgamate ((f i).components.map (ComponentData.map Cobordism.lowerIncl) +
      (g i).components.map (ComponentData.map Cobordism.upperIncl))).map
      (ComponentData.map (D.stackLift S T U i)) with hZdef
  have hZ : D.holePieces S U (fun i => Cobordism.compComponents (f i).components (g i).components) =
      Z.map (comap (D.outerLift S T U)) := by
    simp only [holePieces, hZdef, Multiset.map_bind, Cobordism.compComponents, Multiset.map_map,
      Function.comp_def, hpull]
  have hforget : ∀ a, a ∉ Set.range (D.outerLift S T U) →
      (Z + Y).countP (fun p => a ∈ p.boundary) ≤ 1 := by
    rintro ((a | a | a) | a) ha
    case inl.inr.inl =>
      rw [Multiset.countP_add, Multiset.countP_eq_zero (s := Y) |>.2 fun q hq h => ?_, add_zero]
      · exact D.countP_amalgamate_comp_le f g a
      · obtain ⟨p, -, rfl⟩ := Multiset.mem_map.1 hq
        obtain ⟨b, -, e⟩ := Finset.mem_image.1 h
        exact ha ⟨b, e⟩
    · exact absurd ⟨inl (inl a), rfl⟩ ha
    · exact absurd ⟨inl (inr a), rfl⟩ ha
    · exact absurd ⟨inr a, rfl⟩ ha
  rw [hZ, hJ, ← Multiset.map_add, amalgamate_map_comap_of_forgotten _ hforget, hZdef,
    amalgamate_bind_amalgamate, Multiset.map_map]
  exact Multiset.map_congr rfl fun p _ => comap_comap _ _ _

/-- Filling the holes with stacked cobordisms gives the stack of the filled cobordisms. -/
theorem fillComponents_comp :
    D.fillComponents S U (fun i => Cobordism.compComponents (f i).components (g i).components) =
      Cobordism.compComponents (D.fillComponents S T fun i => (f i).components)
        (D.fillComponents T U fun i => (g i).components) := by
  rw [compComponents_fillComponents_eq, fillComponents_comp_eq]
  congr 1
  set H := D.mergedHolePieces f g with hH
  set Jl := ((D.joiningPieces S T).map (ComponentData.map (D.lowerLift S T U))).map
    (ComponentData.map (D.mergeLevels S T U)) with hJl
  set Ju := ((D.joiningPieces T U).map (ComponentData.map (D.upperLift S T U))).map
    (ComponentData.map (D.mergeLevels S T U)) with hJu
  set Jo := (D.joiningPieces S U).map (ComponentData.map (D.outerLift S T U)) with hJo
  have hsplit : (D.stackedPieces f g).map (ComponentData.map (D.mergeLevels S T U)) =
      (Jl + Ju) + H := by
    simp only [hJl, hJu, hH, stackedPieces, gluingPieces, mergedHolePieces, holePieces,
      Multiset.map_add, Multiset.map_bind, Multiset.bind_add]
    have e₁ : ∀ i (F : Multiset (ComponentData (Atom (S i) (T i)))),
        ((F.map (ComponentData.map (D.holeLabel S T i))).map
          (ComponentData.map (D.lowerLift S T U))).map (ComponentData.map (D.mergeLevels S T U)) =
        (F.map (ComponentData.map Cobordism.lowerIncl)).map
          (ComponentData.map (D.stackLift S T U i)) := fun i F => by
      simp only [Multiset.map_map]
      refine Multiset.map_congr rfl fun p _ => ?_
      simp only [Function.comp_apply, ComponentData.map_map]
      rw [← mergeLevels_comp_lowerLift_holeLabel]
    have e₂ : ∀ i (F : Multiset (ComponentData (Atom (T i) (U i)))),
        ((F.map (ComponentData.map (D.holeLabel T U i))).map
          (ComponentData.map (D.upperLift S T U))).map (ComponentData.map (D.mergeLevels S T U)) =
        (F.map (ComponentData.map Cobordism.upperIncl)).map
          (ComponentData.map (D.stackLift S T U i)) := fun i F => by
      simp only [Multiset.map_map]
      refine Multiset.map_congr rfl fun p _ => ?_
      simp only [Function.comp_apply, ComponentData.map_map]
      rw [← mergeLevels_comp_upperLift_holeLabel]
    simp only [e₁, e₂]
    abel
  rw [hsplit]
  have hzero : ∀ {S' T' : ∀ i, Smoothing (k i)} (L : D.FillLabel S' T' → D.MergedLabel S T U)
      (p : ComponentData (D.FillLabel S' T')), p ∈ D.joiningPieces S' T' →
      (p.map L).degree = 0 ∧ (p.map L).dots = 0 ∧ (p.map L).boundary.Nonempty := by
    intro S' T' L p hp
    rcases D.mem_joiningPieces.1 hp with ⟨x, rfl⟩ | ⟨c, rfl⟩ | ⟨C, rfl⟩ | ⟨C, rfl⟩
    · exact ⟨rfl, rfl, Finset.Nonempty.image
        (Finset.Nonempty.image ⟨x, Finset.mem_insert_self _ _⟩ _) _⟩
    all_goals exact ⟨rfl, rfl, Finset.Nonempty.image (Finset.insert_nonempty _ _) _⟩
  let pt : Point k l → D.MergedLabel S T U := fun x => D.outerLift S T U (D.pointLabel S U x)
  have hlow : ∀ p ∈ D.joiningPieces S T,
      (p.map (D.lowerLift S T U)).map (D.mergeLevels S T U) ∈ Jl + Ju + H := fun p hp =>
    Multiset.mem_add.2 (.inl (Multiset.mem_add.2
      (.inl (Multiset.mem_map_of_mem _ (Multiset.mem_map_of_mem _ hp)))))
  have hupp : ∀ p ∈ D.joiningPieces T U,
      (p.map (D.upperLift S T U)).map (D.mergeLevels S T U) ∈ Jl + Ju + H := fun p hp =>
    Multiset.mem_add.2 (.inl (Multiset.mem_add.2
      (.inr (Multiset.mem_map_of_mem _ (Multiset.mem_map_of_mem _ hp)))))
  have hout : ∀ p ∈ D.joiningPieces S U, p.map (D.outerLift S T U) ∈ H + Jo := fun p hp =>
    Multiset.mem_add.2 (.inr (Multiset.mem_map_of_mem _ hp))
  have eCurtain : ∀ x, ((⟨({x, D.arc x} : Finset (Point k l)).image (D.pointLabel S T), 0, 0⟩ :
      ComponentData (D.FillLabel S T)).map (D.lowerLift S T U)).map (D.mergeLevels S T U) =
      (⟨({x, D.arc x} : Finset (Point k l)).image (D.pointLabel S U), 0, 0⟩ :
        ComponentData (D.FillLabel S U)).map (D.outerLift S T U) := fun x =>
    ComponentData.ext (by simp [mergeLevels_lowerLift_pointLabel]) rfl rfl
  have eCurtain' : ∀ x, ((⟨({x, D.arc x} : Finset (Point k l)).image (D.pointLabel T U), 0, 0⟩ :
      ComponentData (D.FillLabel T U)).map (D.upperLift S T U)).map (D.mergeLevels S T U) =
      (⟨({x, D.arc x} : Finset (Point k l)).image (D.pointLabel S U), 0, 0⟩ :
        ComponentData (D.FillLabel S U)).map (D.outerLift S T U) := fun x =>
    ComponentData.ext (by simp [mergeLevels_upperLift_pointLabel]) rfl rfl
  have eLoop : ∀ C, ((⟨insert (inl (inl (inr (inl C))))
      ((D.loopPoints S C).image (D.pointLabel S T)), 0, 0⟩ :
      ComponentData (D.FillLabel S T)).map (D.lowerLift S T U)).map (D.mergeLevels S T U) =
      (⟨insert (inl (inl (inr (inl C)))) ((D.loopPoints S C).image (D.pointLabel S U)), 0, 0⟩ :
        ComponentData (D.FillLabel S U)).map (D.outerLift S T U) := fun C => by
    refine ComponentData.ext ?_ rfl rfl
    simp only [map_boundary, Finset.image_insert, Finset.image_image, Function.comp_def,
      mergeLevels_lowerLift_pointLabel]
    rfl
  have eLoop' : ∀ C, ((⟨insert (inl (inr (inl (inr (inl C)))))
      ((D.loopPoints U C).image (D.pointLabel T U)), 0, 0⟩ :
      ComponentData (D.FillLabel T U)).map (D.upperLift S T U)).map (D.mergeLevels S T U) =
      (⟨insert (inl (inr (inl (inr (inl C)))))
          ((D.loopPoints U C).image (D.pointLabel S U)), 0, 0⟩ :
        ComponentData (D.FillLabel S U)).map (D.outerLift S T U) := fun C => by
    refine ComponentData.ext ?_ rfl rfl
    simp only [map_boundary, Finset.image_insert, Finset.image_image, Function.comp_def,
      mergeLevels_upperLift_pointLabel]
    rfl
  have eCircle : ∀ c, ((⟨{inl (inl (inr (inr c))), inl (inr (inl (inr (inr c))))}, 0, 0⟩ :
      ComponentData (D.FillLabel T U)).map (D.upperLift S T U)).map (D.mergeLevels S T U) =
      (⟨{inl (inl (inr (inr c))), inl (inr (inl (inr (inr c))))}, 0, 0⟩ :
        ComponentData (D.FillLabel S U)).map (D.outerLift S T U) := fun c => by
    refine ComponentData.ext ?_ rfl rfl
    simp only [map_boundary, Finset.image_insert, Finset.image_singleton]
    rfl
  have h₁ : amalgamate (Jo + (Jl + Ju + H)) = amalgamate (Jl + Ju + H) := by
    refine amalgamate_add_of_forall_subset fun q hq => ?_
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hq
    obtain ⟨hd, hd', hne⟩ := hzero (D.outerLift S T U) p hp
    refine ⟨hd, hd', hne, exists_subset_of_mem ?_ hne⟩
    rcases D.mem_joiningPieces.1 hp with ⟨x, rfl⟩ | ⟨c, rfl⟩ | ⟨C, rfl⟩ | ⟨C, rfl⟩
    · exact eCurtain x ▸ hlow _ (D.mem_joiningPieces.2 (.inl ⟨x, rfl⟩))
    · exact eCircle c ▸ hupp _ (D.mem_joiningPieces.2 (.inr (.inl ⟨c, rfl⟩)))
    · exact eLoop C ▸ hlow _ (D.mem_joiningPieces.2 (.inr (.inr (.inl ⟨C, rfl⟩))))
    · exact eLoop' C ▸ hupp _ (D.mem_joiningPieces.2 (.inr (.inr (.inr ⟨C, rfl⟩))))
  have h₂ : amalgamate (Jl + Ju + (H + Jo)) = amalgamate (H + Jo) := by
    have hT : ∀ {a b}, Relation.EqvGen (Step [holePartner T, D.arc]) a b →
        GluedTogether (H + Jo) (pt a) (pt b) := by
      refine fun {a b} h => GluedTogether.of_eqvGen pt (fun σ hσ y => ?_) h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
      rcases hσ with rfl | rfl
      · rcases y with ⟨i, j⟩ | o
        · obtain ⟨q, hq, hb⟩ := Multiset.countP_pos.1
            (by rw [(f i).countP_eq_one (inr (inr j))]; exact Nat.one_pos)
          obtain ⟨hcl, -⟩ := (f i).isSurface q hq
          refine .of_mem (Multiset.mem_add.2 (.inl (Multiset.mem_bind.2 ⟨i, by simp,
            Multiset.mem_map_of_mem _ (Multiset.mem_add.2
              (.inl (Multiset.mem_map_of_mem _ hq)))⟩))) ?_ ?_
          · exact Finset.mem_image.2 ⟨_, Finset.mem_image.2 ⟨_, hb, rfl⟩, rfl⟩
          · exact Finset.mem_image.2 ⟨_, Finset.mem_image.2 ⟨inr (inr ((T i).arc j)),
              by simpa [walls] using (hcl j (by simpa [walls] using hb)).2, rfl⟩, rfl⟩
        · exact fun _ _ => Iff.rfl
      · exact .of_mem (hout _ (D.mem_joiningPieces.2 (.inl ⟨y, rfl⟩)))
          (Finset.mem_image.2 ⟨_, Finset.mem_image.2 ⟨y, Finset.mem_insert_self _ _, rfl⟩, rfl⟩)
          (Finset.mem_image.2 ⟨_, Finset.mem_image.2
            ⟨D.arc y, Finset.mem_insert.2 (.inr (Finset.mem_singleton_self _)), rfl⟩, rfl⟩)
    have hloop : ∀ C, ∃ Q ∈ amalgamate (H + Jo), ∀ b, (∃ x ∈ D.loopPoints T C, pt x = b) →
        b ∈ Q.boundary := by
      intro C
      obtain ⟨x, hx⟩ := loopPoints_nonempty C
      obtain ⟨Q, hQ, hxQ⟩ := (exists_mem_amalgamate_iff (X := H + Jo) (a := pt x)).2
        ⟨_, hout _ (D.mem_joiningPieces.2 (.inl ⟨x, rfl⟩)),
          Finset.mem_image.2 ⟨_, Finset.mem_image.2 ⟨x, Finset.mem_insert_self _ _, rfl⟩, rfl⟩⟩
      refine ⟨Q, hQ, fun b hb => ?_⟩
      obtain ⟨y, hy, rfl⟩ := hb
      rw [loopPoints_eq_orbitSet hx] at hy
      exact (hT (mem_orbitSet.1 hy) Q hQ).1 hxQ
    refine amalgamate_add_of_forall_subset fun q hq => ?_
    rcases Multiset.mem_add.1 hq with hq | hq <;>
      obtain ⟨_, hp', rfl⟩ := Multiset.mem_map.1 hq <;>
      obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hp'
    · rw [ComponentData.map_map]
      obtain ⟨hd, hd', hne⟩ := hzero (D.mergeLevels S T U ∘ D.lowerLift S T U) p hp
      refine ⟨hd, hd', hne, ?_⟩
      rw [← ComponentData.map_map] at hne ⊢
      rcases D.mem_joiningPieces.1 hp with ⟨x, rfl⟩ | ⟨c, rfl⟩ | ⟨C, rfl⟩ | ⟨C, rfl⟩
      · rw [eCurtain] at hne ⊢
        exact exists_subset_of_mem (hout _ (D.mem_joiningPieces.2 (.inl ⟨x, rfl⟩))) hne
      · obtain ⟨Q, hQ, hsub⟩ := exists_subset_of_mem
          (hout _ (D.mem_joiningPieces.2 (.inr (.inl ⟨c, rfl⟩))))
          (Finset.Nonempty.image (Finset.insert_nonempty _ _) _)
        refine ⟨Q, hQ, fun b hb => hsub ?_⟩
        simp only [map_boundary, Finset.image_insert, Finset.image_singleton] at hb ⊢
        rcases Finset.mem_insert.1 hb with rfl | hb
        · exact Finset.mem_insert_self _ _
        · rw [Finset.mem_singleton.1 hb]
          exact Finset.mem_insert_self _ _
      · rw [eLoop] at hne ⊢
        exact exists_subset_of_mem
          (hout _ (D.mem_joiningPieces.2 (.inr (.inr (.inl ⟨C, rfl⟩))))) hne
      · obtain ⟨Q, hQ, h⟩ := hloop C
        refine ⟨Q, hQ, fun b hb => h b ?_⟩
        simp only [map_boundary, Finset.image_insert, Finset.image_image, Finset.mem_insert,
          Finset.mem_image, Function.comp_apply, mergeLevels_lowerLift_pointLabel] at hb
        rcases hb with rfl | ⟨y, hy, rfl⟩
        · exact ⟨_, (D.exists_inl_mem_loopPoints T C).choose_spec, rfl⟩
        · exact ⟨y, hy, rfl⟩
    · rw [ComponentData.map_map]
      obtain ⟨hd, hd', hne⟩ := hzero (D.mergeLevels S T U ∘ D.upperLift S T U) p hp
      refine ⟨hd, hd', hne, ?_⟩
      rw [← ComponentData.map_map] at hne ⊢
      rcases D.mem_joiningPieces.1 hp with ⟨x, rfl⟩ | ⟨c, rfl⟩ | ⟨C, rfl⟩ | ⟨C, rfl⟩
      · rw [eCurtain'] at hne ⊢
        exact exists_subset_of_mem (hout _ (D.mem_joiningPieces.2 (.inl ⟨x, rfl⟩))) hne
      · rw [eCircle] at hne ⊢
        exact exists_subset_of_mem (hout _ (D.mem_joiningPieces.2 (.inr (.inl ⟨c, rfl⟩)))) hne
      · obtain ⟨Q, hQ, h⟩ := hloop C
        refine ⟨Q, hQ, fun b hb => h b ?_⟩
        simp only [map_boundary, Finset.image_insert, Finset.image_image, Finset.mem_insert,
          Finset.mem_image, Function.comp_apply, mergeLevels_upperLift_pointLabel] at hb
        rcases hb with rfl | ⟨y, hy, rfl⟩
        · exact ⟨_, (D.exists_inl_mem_loopPoints T C).choose_spec, rfl⟩
        · exact ⟨y, hy, rfl⟩
      · rw [eLoop'] at hne ⊢
        exact exists_subset_of_mem
          (hout _ (D.mem_joiningPieces.2 (.inr (.inr (.inr ⟨C, rfl⟩))))) hne
  calc amalgamate (H + Jo) = amalgamate (Jl + Ju + (H + Jo)) := h₂.symm
    _ = amalgamate (Jo + (Jl + Ju + H)) := by congr 1; abel
    _ = amalgamate (Jl + Ju + H) := h₁

end Canon.ArcCode
