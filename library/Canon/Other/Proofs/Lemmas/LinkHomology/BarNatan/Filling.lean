import Canon.Other.Proofs.LinkHomology.BarNatan.SideBySide

/-!
# Filling extra circles with local pictures

Stacking a cobordism onto a picture placed beside a product cobordism glues the picture directly
onto the components of the cobordism.
-/

namespace Canon.BarNatan

open ComponentData Sum

section comap

variable {A A' : Type*} [DecidableEq A] [DecidableEq A'] [Fintype A'] {f : A' → A}

/-- Pulling back along a surjection commutes with gluing. -/
lemma amalgamate_map_comap_of_surjective (hf : Function.Surjective f)
    (X : Multiset (ComponentData A)) :
    amalgamate (X.map (comap f)) = (amalgamate X).map (comap f) := by
  induction X using Multiset.induction with
  | empty => rfl
  | cons p X ih =>
    simp only [amalgamate] at ih
    simp only [amalgamate, Multiset.map_cons, Multiset.foldr_cons, ih]
    rw [map_comap_insertComponent f fun a _ => hf a]

end comap

namespace Cobordism

variable {n : ℕ} {S T : Smoothing n} {C : Type} [Fintype C] [DecidableEq C]

/-- The labels of a cobordism that survive when the circles `C` are filled. -/
def keepIncl : Atom S T → Atom S (T.addCircles C) :=
  Sum.map id (Sum.map inl id)

lemma keepIncl_injective :
    Function.Injective (keepIncl : Atom S T → Atom S (T.addCircles C)) :=
  Function.injective_id.sumMap (inl_injective.sumMap Function.injective_id)

/-- The labels of a local picture among those of the cobordism that it fills. -/
def pictureIncl : Atom (Smoothing.ofCircles C) Smoothing.empty → Atom S (T.addCircles C) :=
  Sum.elim (fun c => inr (inl (inr c))) (Sum.elim Fin.elim0 fun i => i.elim0)

/-- The map that forgets on which side of a product cobordism a label lies. -/
def squash : S.Circle ⊕ ((T.addCircles C).Circle ⊕ (T.Circle ⊕ Fin n)) →
    Atom S (T.addCircles C) :=
  Sum.map id (Sum.elim inl (Sum.map inl id))

/-- Gluing a picture into a cobordism by stacking. -/
theorem fill_components (X : Cobordism S (T.addCircles C))
    (P : Cobordism (Smoothing.ofCircles C) Smoothing.empty) :
    (X.comp (sideBySide (Cobordism.id T) P)).components =
      (amalgamate (X.components + P.components.map (ComponentData.map pictureIncl))).map
        (ComponentData.comap keepIncl) := by
  let ρ := squash (S := S) (T := T) (C := C)
  have hρ : Function.Surjective ρ := by
    rintro (s | t | i)
    exacts [⟨inl s, rfl⟩, ⟨inr (inl t), rfl⟩, ⟨inr (inr (inr i)), rfl⟩]
  have hρk : ρ ∘ (outerIncl (T := T.addCircles C) : Atom S T → _) = keepIncl := by
    funext a; rcases a with a | a | a <;> rfl
  have hpic : (P.components.map (ComponentData.map (atomMap (S := T.addCircles C) (T := T) inr
      Fin.elim0 Fin.elim0))).map (ComponentData.map (upperIncl (S := S))) =
      (P.components.map (ComponentData.map pictureIncl)).map (comap ρ) := by
    simp only [Multiset.map_map]
    refine Multiset.map_congr rfl fun p _ => ?_
    simp only [Function.comp_apply]
    refine ComponentData.ext (Finset.ext fun a => ?_) rfl rfl
    simp only [map_boundary, mem_comap_boundary, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨b, hb, by rcases b with b | b | b <;> first | rfl | exact b.elim0⟩
    · rintro ⟨b, hb, e⟩
      refine ⟨_, ⟨b, hb, rfl⟩, ?_⟩
      rcases b with b | b | b
      · rcases a with a | (a | a) | a | a <;> simp [ρ, squash, pictureIncl] at e
        simp [atomMap, upperIncl, e]
      all_goals exact b.elim0
  have hlow : amalgamate (X.components.map (ComponentData.map (lowerIncl (U := T))) +
      ((Cobordism.id T).components.map (ComponentData.map (atomMap inl id id))).map
        (ComponentData.map (upperIncl (S := S)))) = X.components.map (comap ρ) := by
    rw [amalgamate_add]
    set F := X.components.map (ComponentData.map (lowerIncl (U := T))) with hF
    have hFsep : IsSeparated F := fun a => by
      rw [hF, Multiset.countP_map, ← Multiset.countP_eq_card_filter]
      rcases a with c | c | c | i
      · simpa [lowerIncl] using (X.countP_eq_one (inl c)).le
      · simpa [lowerIncl] using (X.countP_eq_one (inr (inl c))).le
      · simp [lowerIncl]
      · simpa [lowerIncl] using (X.countP_eq_one (inr (inr i))).le
    have hmeet : ∀ q ∈ X.components, ∀ i : Fin n,
        (inr (inr (T.arc i)) ∈ q.boundary ↔ inr (inr i) ∈ q.boundary) := by
      intro q hq i
      obtain ⟨h, -⟩ := X.isSurface q hq
      simp only [walls, Finset.mem_toRight] at h
      exact ⟨fun hi => by simpa [show (T.addCircles C).arc = T.arc from rfl, T.arc_arc] using
          (h _ hi).2, fun hi => (h _ hi).2⟩
    rw [hFsep.amalgamate_eq, id_components, foldr_insertComponent_eq_map]
    · rw [hF, Multiset.map_map]
      refine Multiset.map_congr rfl fun r hr => ?_
      simp only [Function.comp_apply]
      set E := ((idComponents T).map (ComponentData.map (atomMap (S := T.addCircles C) (T := T)
        inl id id))).map (ComponentData.map (upperIncl (S := S))) with hE
      have hzero : ∀ p ∈ E, p.degree = 0 ∧ p.dots = 0 := by
        simp only [hE, idComponents, Multiset.mem_map, Multiset.mem_add]
        rintro _ ⟨_, ⟨_, (⟨c, -, rfl⟩ | ⟨i, -, rfl⟩), rfl⟩, rfl⟩ <;> exact ⟨rfl, rfl⟩
      refine ComponentData.ext (Finset.ext fun a => ?_) ?_ ?_
      · simp only [add_boundary, Finset.mem_union, mem_boundary_sum, Multiset.mem_filter,
          mem_comap_boundary, map_boundary, Finset.mem_image]
        constructor
        · rintro (⟨b, hb, rfl⟩ | ⟨p, ⟨hp, hm⟩, ha⟩)
          · rcases b with b | b | b <;> simpa [ρ, squash, lowerIncl] using hb
          · simp only [hE, idComponents, Multiset.mem_map, Multiset.mem_add] at hp
            obtain ⟨_, ⟨_, (⟨c, -, rfl⟩ | ⟨i, -, rfl⟩), rfl⟩, rfl⟩ := hp
            · have hm' : inr (inl (inl c)) ∈ r.boundary := by
                simpa [meets_iff, cylinder, atomMap, lowerIncl, upperIncl] using hm
              rcases a with a | a | a | a <;>
                simp [cylinder, atomMap, upperIncl] at ha <;> subst ha <;>
                simpa [ρ, squash] using hm'
            · have hm' : inr (inr i) ∈ r.boundary ∨ inr (inr (T.arc i)) ∈ r.boundary := by
                simpa [meets_iff, curtain, atomMap, lowerIncl, upperIncl] using hm
              rcases a with a | a | a | a <;> simp [curtain, atomMap, upperIncl] at ha
              show inr (inr a) ∈ r.boundary
              rcases ha with rfl | rfl <;> rcases hm' with hm' | hm'
              exacts [hm', (hmeet r hr _).1 hm', (hmeet r hr _).2 hm', hm']
        · intro ha
          rcases a with a | a | t | a
          · exact .inl ⟨inl a, ha, rfl⟩
          · exact .inl ⟨inr (inl a), ha, rfl⟩
          · refine .inr ⟨((cylinder t).map (atomMap (S := T.addCircles C) (T := T) inl id id)).map
              (upperIncl (S := S)), ⟨?_, ?_⟩, by simp [cylinder, atomMap, upperIncl]⟩
            · exact Multiset.mem_map_of_mem _ (Multiset.mem_map_of_mem _
                (Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _ (Finset.mem_univ t)))))
            · have ha' : inr (inl (inl t)) ∈ r.boundary := ha
              simp [meets_iff, cylinder, atomMap, lowerIncl, upperIncl, ha']
          · exact .inl ⟨inr (inr a), ha, rfl⟩
      · have : ∀ G : Multiset (ComponentData _), G ≤ E → G.sum.degree = 0 := fun G hG => by
          rw [degree_sum]
          exact Multiset.sum_eq_zero (by
            simpa using fun q hq => (hzero q (Multiset.mem_of_le hG hq)).1)
        simp [this _ (Multiset.filter_le _ _)]
      · have : ∀ G : Multiset (ComponentData _), G ≤ E → G.sum.dots = 0 := fun G hG => by
          rw [dots_sum]
          exact Multiset.sum_eq_zero (by
            simpa using fun q hq => (hzero q (Multiset.mem_of_le hG hq)).2)
        simp [this _ (Multiset.filter_le _ _)]
    · intro a
      rw [Multiset.map_map, Multiset.countP_map, ← Multiset.countP_eq_card_filter]
      have := (Cobordism.id T).countP_eq_one
      rcases a with c | (c | c) | c | i
      · simp [upperIncl, atomMap]
      · simpa [upperIncl, atomMap] using (this (inl c)).le
      · simp [upperIncl, atomMap]
      · simpa [upperIncl, atomMap] using (this (inr (inl c))).le
      · simpa [upperIncl, atomMap] using (this (inr (inr i))).le
    · simp only [idComponents, Multiset.mem_map, Multiset.mem_add]
      rintro _ ⟨_, ⟨_, (⟨c, -, rfl⟩ | ⟨i, -, rfl⟩), rfl⟩, rfl⟩
      · rw [hF, Multiset.countP_map, ← Multiset.countP_eq_card_filter]
        refine Eq.trans (Multiset.countP_congr rfl fun q _ => ?_)
          (X.countP_eq_one (inr (inl (inl c))))
        simp [meets_iff, cylinder, atomMap, lowerIncl, upperIncl]
      · rw [hF, Multiset.countP_map, ← Multiset.countP_eq_card_filter]
        refine Eq.trans (Multiset.countP_congr rfl fun q hq => ?_)
          (X.countP_eq_one (inr (inr i)))
        simp [meets_iff, curtain, atomMap, lowerIncl, upperIncl, hmeet q hq i]
  rw [comp_components]
  simp only [sideBySide, compComponents, Multiset.map_add]
  rw [← add_assoc, ← amalgamate_amalgamate_add, hlow, hpic, ← Multiset.map_add,
    amalgamate_map_comap_of_surjective hρ, Multiset.map_map]
  refine Multiset.map_congr rfl fun p _ => ?_
  simp only [Function.comp_apply, comap_comap, hρk]

end Cobordism

end Canon.BarNatan
