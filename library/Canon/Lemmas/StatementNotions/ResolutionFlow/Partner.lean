/-
The morphisms of a Khovanov flow category depend on the labels of the configuration only.
-/
import Canon.Lemmas.StatementNotions.ResolutionFlow.Khovanov
import Canon.Lemmas.StatementNotions.ResolutionFlow.Relabel

/-!
# Morphisms between generators with the same configuration

Let two pairs of Khovanov generators lie over the same two states, with the same labels on the
circles that meet the crossings at which the states differ.  Then the spaces of morphisms between
them in a Khovanov flow category are homeomorphic, in a way that respects composition.

## Main definitions

* `StatementNotions.ResolutionFlow.IsPartner Y Y' X X' z z'`: the generators `z` and `z'` between two
  pairs of generators have the same labels on the circles of the configuration.

## Main results

* `StatementNotions.ResolutionFlow.isMatching_isPartner`: this relation is a matching.
-/

open CategoryTheory Burnside Diagram KhovanovB

namespace StatementNotions.ResolutionFlow

variable {D : PD} {v u : D.State} {Y Y' Y'' : D.Circle v → Bool} {X X' X'' : D.Circle u → Bool}

/-- The generator `z` between `Y` and `X` and the generator `z'` between `Y'` and `X'` lie over one
state and have the same labels on the circles that meet the crossings at which the states `v` and
`u` differ. -/
inductive IsPartner (Y Y' : D.Circle v → Bool) (X X' : D.Circle u → Bool) :
    EnhancedState D → EnhancedState D → Prop
  | mk {w : D.State} {Z Z' : D.Circle w → Bool} (h₁ : Precedes ⟨v, Y⟩ ⟨w, Z⟩)
      (h₂ : Precedes ⟨w, Z⟩ ⟨u, X⟩) (h₁' : Precedes ⟨v, Y'⟩ ⟨w, Z'⟩)
      (h₂' : Precedes ⟨w, Z'⟩ ⟨u, X'⟩) (h : ∀ C : CutCircle D v u w, Z' C.1 = Z C.1) :
      IsPartner Y Y' X X' ⟨w, Z⟩ ⟨w, Z'⟩

namespace IsPartner

variable {z z' z'' : EnhancedState D}

/-- The relation is symmetric. -/
theorem symm (h : IsPartner Y Y' X X' z z') : IsPartner Y' Y X' X z' z := by
  obtain ⟨h₁, h₂, h₁', h₂', h⟩ := h
  exact .mk h₁' h₂' h₁ h₂ fun C => (h C).symm

/-- Two partners of one generator are partners. -/
theorem trans_left (h : IsPartner Y Y' X X' z z') (h' : IsPartner Y Y'' X X'' z z'') :
    IsPartner Y' Y'' X' X'' z' z'' := by
  obtain ⟨-, -, h₁, h₂, h⟩ := h
  obtain ⟨-, -, h₁', h₂', h'⟩ := h'
  exact .mk h₁ h₂ h₁' h₂' fun C => (h' C).trans (h C).symm

/-- Partners lie over one state. -/
theorem state_eq (h : IsPartner Y Y' X X' z z') : z.state = z'.state := by
  obtain ⟨-, -, -, -, -⟩ := h
  rfl

/-- The partner is obtained by changing the labels of the other circles. -/
theorem eq_relabel (h : IsPartner Y Y' X X' z z') :
    z' = ⟨z.state, relabel u Y' z.label⟩ := by
  classical
  obtain ⟨h₁, h₂, h₁', h₂', h⟩ := h
  rename_i w Z Z'
  refine congrArg (EnhancedState.mk w) (funext fun C => ?_)
  obtain ⟨e, rfl⟩ := D.circleOf_surjective w C
  have hw := state_eq_of_le h₁.state_le h₂.state_le
  rw [relabel_circleOf hw]
  split_ifs with he
  · exact h ⟨_, isCut_of_isCut hw he⟩
  · exact h₁'.label_eq (fun _ => le_rfl) h₂'.state_le he

/-- A generator has at most one partner. -/
theorem right_unique (h : IsPartner Y Y' X X' z z') (h' : IsPartner Y Y' X X' z z'') : z' = z'' :=
  h.eq_relabel.trans h'.eq_relabel.symm

/-- A generator with a partner follows the first generator. -/
theorem precedes_left (h : IsPartner Y Y' X X' z z') : Precedes ⟨v, Y⟩ z := by
  obtain ⟨h, -, -, -, -⟩ := h
  exact h

/-- A generator with a partner precedes the second generator. -/
theorem precedes_right (h : IsPartner Y Y' X X' z z') : Precedes z ⟨u, X⟩ := by
  obtain ⟨-, h, -, -, -⟩ := h
  exact h

/-- The state of a generator lies between the two states. -/
theorem state_le (h : IsPartner Y Y' X X' z z') (c : D.Crossing) :
    v c ≤ z.state c ∧ z.state c ≤ u c :=
  ⟨h.precedes_left.state_le c, h.precedes_right.state_le c⟩

/-- The steps between generators are steps between their partners. -/
theorem differentialCoeff_ne_zero {t t' : EnhancedState D} (hz : IsPartner Y Y' X X' z z')
    (ht : IsPartner Y Y' X X' t t') (h : differentialCoeff D t z ≠ 0) :
    differentialCoeff D t' z' ≠ 0 := by
  rw [hz.eq_relabel, ht.eq_relabel]
  exact differentialCoeff_relabel h (fun c => (hz.state_le c).1) (fun c => (ht.state_le c).2) Y'

end IsPartner

/-- Every generator between the first two has a partner. -/
theorem exists_isPartner (h : Precedes ⟨v, Y'⟩ ⟨u, X'⟩)
    (hY : ∀ C : CutCircle D v u v, Y' C.1 = Y C.1) (hX : ∀ C : CutCircle D v u u, X' C.1 = X C.1)
    {z : EnhancedState D} (h₁ : Precedes ⟨v, Y⟩ z) (h₂ : Precedes z ⟨u, X⟩) :
    ∃ z', IsPartner Y Y' X X' z z' := by
  obtain ⟨Z', ⟨hZ, h₁', h₂'⟩, -⟩ := existsUnique_relabel h₁ h₂ h hY hX
  exact ⟨_, .mk h₁ h₂ h₁' h₂' hZ⟩

/-- Partners with respect to two pairs of generators are partners with respect to two pairs around
them. -/
theorem IsPartner.mono {v₁ u₁ : D.State} {Y₁ Y₁' : D.Circle v₁ → Bool} {X₁ X₁' : D.Circle u₁ → Bool}
    (h : IsPartner Y Y' X X' ⟨v₁, Y₁⟩ ⟨v₁, Y₁'⟩) (h' : IsPartner Y Y' X X' ⟨u₁, X₁⟩ ⟨u₁, X₁'⟩)
    {z z' : EnhancedState D} (hz : IsPartner Y₁ Y₁' X₁ X₁' z z') : IsPartner Y Y' X X' z z' := by
  obtain ⟨h₁, h₂, h₁', h₂', hw⟩ := hz
  cases h with | mk k₁ k₂ k₁' k₂' kv =>
  cases h' with | mk l₁ l₂ l₁' l₂' lv =>
  refine .mk (k₁.trans h₁) (h₂.trans l₂) (k₁'.trans h₁') (h₂'.trans l₂') ?_
  rintro ⟨C, hC⟩
  rename_i w Z Z'
  obtain ⟨e, rfl⟩ := D.circleOf_surjective w C
  have hv₁ := state_eq_of_le h₁.state_le h₂.state_le
  by_cases he : IsCut v₁ u₁ (D.circleOf v₁ e)
  · exact hw ⟨_, isCut_of_isCut hv₁ he⟩
  · have e₁ := h₁.label_eq (fun _ => le_rfl) h₂.state_le he
    have e₂ := h₁'.label_eq (fun _ => le_rfl) h₂'.state_le he
    refine e₂.trans (Eq.trans (kv ⟨_, isCut_of_isCut (fun c hc => ?_) hC⟩) e₁.symm)
    exact (state_eq_of_le k₁.state_le k₂.state_le c hc).trans (state_eq_of_le
      (Precedes.state_le (k₁.trans h₁)) (Precedes.state_le (h₂.trans l₂)) c hc).symm

variable {o : D.Orientation} {C : Type} [Category.{0} C] [∀ x y : C, TopologicalSpace (x ⟶ y)]
  {P : C ⥤ CubeFlowCategory.{0} D.numCrossings}

section Matching

variable {J : Set ℤ} {e : C ≃ KhovanovGenerator D o J}

/-- Along a morphism the generators decrease. -/
theorem precedes_of_hom (h : IsKhovanovFlowCategory D o J P e) {x y : C} (f : x ⟶ y) :
    Precedes (e y).1 (e x).1 := by
  have := h.isTopologicalCategory
  obtain ⟨q, hq⟩ : ∃ q, vertexOf P x = q := ⟨_, rfl⟩
  induction q using Cube.induction_vertex generalizing x with
  | h q ih =>
    by_cases hxy : vertexOf P x = vertexOf P y
    · obtain rfl : y = x := (Sigma.mk.inj (h.eq_id f (cube_ext hxy))).1
      exact .refl
    · obtain ⟨m, hm, hmy⟩ := Cube.exists_isEdge_of_ne (P.map f).1.1 hxy
      obtain ⟨z, k, l, hz, -⟩ := (h.isCubicalCover.isFactorising fun hxy =>
        (h.hom_of_isEdge hxy).1).exists_comp (component f) hm.hom ⟨⟨hmy⟩⟩
      obtain ⟨k, -⟩ := component_surjective k
      obtain ⟨l, -⟩ := component_surjective l
      rw [← hz] at hm
      exact (ih _ (hq ▸ hm.lt) l rfl).tail ((h.hom_of_isEdge hm).2.1 ⟨k⟩)

/-- Partners lie over one vertex. -/
theorem vertexOf_eq_of_isPartner (h : IsKhovanovFlowCategory D o J P e) {x x' : C}
    (hx : IsPartner Y Y' X X' (e x).1 (e x').1) : vertexOf P x = vertexOf P x' := by
  rw [h.vertexOf_eq, h.vertexOf_eq, hx.state_eq]

/-- If two composites along the two sides of a face lie in one component, then so do the composites
between the partners. -/
theorem joined_of_isPartner (h : IsKhovanovFlowCategory D o J P e) {x z w y x' z' w' y' : C}
    (hx : IsPartner Y Y' X X' (e x).1 (e x').1) (hz : IsPartner Y Y' X X' (e z).1 (e z').1)
    (hw : IsPartner Y Y' X X' (e w).1 (e w').1) (hy : IsPartner Y Y' X X' (e y).1 (e y').1)
    (hxz : Cube.IsEdge (vertexOf P x) (vertexOf P z))
    (hzy : Cube.IsEdge (vertexOf P z) (vertexOf P y))
    (hxw : Cube.IsEdge (vertexOf P x) (vertexOf P w))
    (hwy : Cube.IsEdge (vertexOf P w) (vertexOf P y)) (hzw : vertexOf P z ≠ vertexOf P w)
    {k : x ⟶ z} {l : z ⟶ y} {m : x ⟶ w} {p : w ⟶ y} {k' : x' ⟶ z'} {l' : z' ⟶ y'} {m' : x' ⟶ w'}
    {p' : w' ⟶ y'} (H : joined C (k ≫ l) (m ≫ p)) : joined C (k' ≫ l') (m' ≫ p') := by
  obtain ⟨a, b, hab, ha, hb, hsz, hsw, hsx⟩ := h.exists_face hxz hzy hxw hwy hzw
  obtain ⟨r, hr⟩ := exists_eq_mk hsz
  obtain ⟨t, ht⟩ := exists_eq_mk hsw
  rw [h.joined_iff D.isPlanar hab ha hb hsx hr ht rfl] at H
  have ez := hz.eq_relabel
  have ew := hw.eq_relabel
  rw [hr] at ez
  rw [ht] at ew
  rw [h.joined_iff D.isPlanar hab ha hb (hx.state_eq ▸ hsx) ez ew hy.eq_relabel, hx.eq_relabel]
  exact isFlowInterval_relabel H (fun c => (hy.state_le c).1) (fun c => (hx.state_le c).2) Y'

end Matching

variable {e : C ≃ KhovanovGenerator D o Set.univ}

/-- An object between two objects with partners has a partner. -/
theorem exists_isPartner_of_hom (h : IsKhovanovFlowCategory D o Set.univ P e)
    (hp : Precedes ⟨v, Y'⟩ ⟨u, X'⟩) (hY : ∀ C : CutCircle D v u v, Y' C.1 = Y C.1)
    (hX : ∀ C : CutCircle D v u u, X' C.1 = X C.1) {x y z x' y' : C}
    (hx : IsPartner Y Y' X X' (e x).1 (e x').1) (hy : IsPartner Y Y' X X' (e y).1 (e y').1)
    (k : x ⟶ z) (l : z ⟶ y) : ∃ z', IsPartner Y Y' X X' (e z).1 (e z').1 := by
  obtain ⟨z', hz⟩ := exists_isPartner hp hY hX (hy.precedes_left.trans (precedes_of_hom h l))
    ((precedes_of_hom h k).trans hx.precedes_right)
  exact ⟨e.symm ⟨z', trivial⟩, by rwa [e.apply_symm_apply]⟩

/-- The edges between partners agree. -/
theorem nonempty_hom_of_isPartner (h : IsKhovanovFlowCategory D o Set.univ P e) {x y x' y' : C}
    (hx : IsPartner Y Y' X X' (e x).1 (e x').1) (hy : IsPartner Y Y' X X' (e y).1 (e y').1)
    (hxy : Cube.IsEdge (vertexOf P x) (vertexOf P y)) (hf : Nonempty (x ⟶ y)) :
    Nonempty (x' ⟶ y') := by
  refine (h.hom_of_isEdge ?_).2.2 (hy.differentialCoeff_ne_zero hx ((h.hom_of_isEdge hxy).2.1 hf))
  rwa [← vertexOf_eq_of_isPartner h hx, ← vertexOf_eq_of_isPartner h hy]

/-- **The morphisms depend on the configuration only**: the generators between two are matched with
the generators between two others that have the same labels on the circles of the configuration. -/
theorem isMatching_isPartner (h : IsKhovanovFlowCategory D o Set.univ P e)
    (hp : Precedes ⟨v, Y⟩ ⟨u, X⟩) (hp' : Precedes ⟨v, Y'⟩ ⟨u, X'⟩)
    (hY : ∀ C : CutCircle D v u v, Y' C.1 = Y C.1)
    (hX : ∀ C : CutCircle D v u u, X' C.1 = X C.1) :
    IsMatching (joined C) (joined C) (vertexOf P) (vertexOf P) fun z z' =>
      IsPartner Y Y' X X' (e z).1 (e z').1 where
  vertex_eq hx := vertexOf_eq_of_isPartner h hx
  left_unique hx hy := e.injective (Subtype.ext (hx.symm.right_unique hy.symm))
  right_unique hx hy := e.injective (Subtype.ext (hx.right_unique hy))
  exists_right hx hy := exists_isPartner_of_hom h hp' hY hX hx hy
  exists_left hx hy k l :=
    (exists_isPartner_of_hom h hp (fun C => (hY C).symm) (fun C => (hX C).symm) hx.symm hy.symm k
      l).imp fun _ h => h.symm
  nonempty_iff hx hy hxy := by
    refine ⟨nonempty_hom_of_isPartner h hx hy hxy, nonempty_hom_of_isPartner h hx.symm hy.symm ?_⟩
    rwa [← vertexOf_eq_of_isPartner h hx, ← vertexOf_eq_of_isPartner h hy]
  comp_iff hx hz hw hy h₁ h₂ h₃ h₄ hne k l m p k' l' m' p' := by
    refine ⟨joined_of_isPartner h hx hz hw hy h₁ h₂ h₃ h₄ hne, ?_⟩
    rw [vertexOf_eq_of_isPartner h hx, vertexOf_eq_of_isPartner h hz] at h₁
    rw [vertexOf_eq_of_isPartner h hz, vertexOf_eq_of_isPartner h hy] at h₂
    rw [vertexOf_eq_of_isPartner h hx, vertexOf_eq_of_isPartner h hw] at h₃
    rw [vertexOf_eq_of_isPartner h hw, vertexOf_eq_of_isPartner h hy] at h₄
    rw [vertexOf_eq_of_isPartner h hz, vertexOf_eq_of_isPartner h hw] at hne
    exact joined_of_isPartner h hx.symm hz.symm hw.symm hy.symm h₁ h₂ h₃ h₄ hne

end StatementNotions.ResolutionFlow
