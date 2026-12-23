import Canon.Other.Proofs.LinkHomology.BarNatan.SideBySide

/-!
# Product cobordisms that rename circles

Two smoothings with the same arcs whose circles correspond are joined by product cobordisms,
inverse to each other, which carry cobordisms to their relabelled copies.
-/

namespace Canon.BarNatan.Cobordism

open ComponentData Sum

variable {n : ℕ} {S T S' T' : Smoothing n}

theorem arc_eq_of_matching (hm : T.matching = S.matching) (i : Fin n) : T.arc i = S.arc i := by
  show Smoothing.otherEnd T.matching i = Smoothing.otherEnd S.matching i
  rw [hm]

theorem idComponents_map (ε : S.Circle ≃ T.Circle) (hm : T.matching = S.matching) :
    idComponents T =
      (idComponents S).map (ComponentData.map (atomMap (S := T) (T := T) ε ε id)) := by
  simp only [idComponents, Multiset.map_add, Multiset.map_map]
  congr 1
  · rw [← Finset.univ_map_equiv_to_embedding ε, Finset.map_val, Multiset.map_map]
    exact Multiset.map_congr rfl fun c _ =>
      ComponentData.ext (by simp [cylinder, atomMap]) rfl rfl
  · simp only [arc_eq_of_matching hm]
    exact Multiset.map_congr rfl fun i _ =>
      ComponentData.ext (by simp [curtain, atomMap, arc_eq_of_matching hm]) rfl rfl

/-- The product cobordism that renames the circles along `ε`. -/
def relabel (ε : S.Circle ≃ T.Circle) (hm : T.matching = S.matching) : Cobordism S T where
  components := (idComponents S).map (ComponentData.map (atomMap (S := S) (T := T) id ε id))
  countP_eq_one a := by
    obtain ⟨a, rfl⟩ : ∃ b, atomMap (S := S) (T := T) id ε id b = a := by
      rcases a with c | c | i
      exacts [⟨inl c, rfl⟩, ⟨inr (inl (ε.symm c)), by simp [atomMap]⟩, ⟨inr (inr i), rfl⟩]
    exact countP_map_atomMap Function.injective_id ε.injective Function.injective_id
      (Cobordism.id S) a
  isSurface p hp := by
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
    exact (isSurface_idComponents hq).map Function.injective_id ε.injective Function.injective_id
      (fun _ => rfl) fun i => arc_eq_of_matching hm i

theorem relabel_components (ε : S.Circle ≃ T.Circle) (hm : T.matching = S.matching) :
    (relabel ε hm).components =
      (idComponents S).map (ComponentData.map (atomMap (S := S) (T := T) id ε id)) :=
  rfl

theorem compComponents_id_left (f : Cobordism S T) :
    compComponents (idComponents S) f.components = f.components :=
  congrArg Cobordism.components (id_comp f)

theorem compComponents_id_right (f : Cobordism S T) :
    compComponents f.components (idComponents T) = f.components :=
  congrArg Cobordism.components (comp_id f)

/-- A relabelled copy of a cobordism agrees with it up to the renaming cylinders. -/
theorem relabel_comp_eq (ε : S.Circle ≃ S'.Circle) (hm : S'.matching = S.matching)
    (ε' : T.Circle ≃ T'.Circle) (hm' : T'.matching = T.matching) (f : Cobordism S T)
    (g : Cobordism S' T')
    (hg : g.components =
    f.components.map (ComponentData.map (atomMap (S := S') (T := T') ε ε' id))) :
    (relabel ε hm).comp g = f.comp (relabel ε' hm') := by
  apply Cobordism.ext
  rw [comp_components, comp_components, hg, relabel_components, relabel_components,
    compComponents_map Function.injective_id ε.injective ε'.injective Function.injective_id,
    compComponents_id_left]
  have hid :
      f.components = f.components.map (ComponentData.map (atomMap (S := S) (T := T) id id id)) := by
    conv_lhs => rw [← Multiset.map_id' f.components]
    refine Multiset.map_congr rfl fun p _ => ComponentData.ext ?_ rfl rfl
    simp [atomMap]
  conv_rhs => rw [hid]
  rw [compComponents_map Function.injective_id Function.injective_id ε'.injective
    Function.injective_id, compComponents_id_right]

/-- Renaming and renaming back is the product cobordism. -/
theorem relabel_comp_symm (ε : S.Circle ≃ T.Circle) (hm : T.matching = S.matching) :
    (relabel ε hm).comp (relabel ε.symm hm.symm) = Cobordism.id S := by
  apply Cobordism.ext
  rw [comp_components, relabel_components, relabel_components, idComponents_map ε hm,
    Multiset.map_map]
  have hmap : (ComponentData.map (atomMap (S := T) (T := S) (S' := T) (T' := T) id ε.symm id) ∘
      ComponentData.map (atomMap (S := T) (T := T) (S' := S) (T' := S) ε ε id)) =
      ComponentData.map (atomMap (S := T) (T := S) (S' := S) (T' := S) ε id id) := by
    funext p
    rw [Function.comp_apply, ComponentData.map_map]
    congr 1
    funext a
    rcases a with c | c | i <;> simp [atomMap]
  rw [hmap, compComponents_map Function.injective_id ε.injective Function.injective_id
    Function.injective_id]
  rw [show compComponents (idComponents S) (idComponents S) = idComponents S from
    compComponents_id_left (Cobordism.id S), id_components]
  conv_rhs => rw [← Multiset.map_id' (idComponents S)]
  exact Multiset.map_congr rfl fun p _ => ComponentData.ext (by simp [atomMap]) rfl rfl

/-- Renaming twice is renaming by the composite. -/
theorem relabel_comp_relabel (ε : S.Circle ≃ T.Circle) (hm : T.matching = S.matching)
    (δ : T.Circle ≃ S'.Circle) (hn : S'.matching = T.matching) :
    (relabel ε hm).comp (relabel δ hn) = relabel (ε.trans δ) (hn.trans hm) := by
  refine (relabel_comp_eq ε hm (ε.trans δ) (hn.trans hm) (Cobordism.id S) (relabel δ hn) ?_).trans
    (id_comp _)
  rw [relabel_components, id_components, idComponents_map ε hm, Multiset.map_map]
  refine Multiset.map_congr rfl fun p _ => ?_
  rw [Function.comp_apply, ComponentData.map_map]
  congr 1
  funext a
  rcases a with c | c | i <;> rfl

theorem idComponents_addCircles (S : Smoothing n) (C : Type) [Fintype C] [DecidableEq C] :
    idComponents (S.addCircles C) =
      (idComponents S).map (ComponentData.map (atomMap inl inl id)) +
        (idComponents (Smoothing.ofCircles C)).map
          (ComponentData.map (atomMap inr inr Fin.elim0)) := by
  simp only [idComponents, Multiset.map_add, Multiset.map_map]
  rw [show (Finset.univ : Finset (S.Circle ⊕ C)).val =
    (Finset.univ : Finset S.Circle).val.map inl + (Finset.univ : Finset C).val.map inr from rfl]
  simp only [Multiset.map_add, Multiset.map_map, Finset.univ_eq_empty (α := Fin 0),
    Finset.filter_empty, Finset.empty_val, Multiset.map_zero, add_zero]
  rw [add_right_comm]
  congr 2
  all_goals
    refine Multiset.map_congr rfl fun x _ => ComponentData.ext ?_ rfl rfl
    simp [curtain, atomMap, show (S.addCircles C).arc = S.arc from rfl]

/-- Renaming beside further circles is renaming. -/
theorem relabel_addCircles (ε : S.Circle ≃ T.Circle) (hm : T.matching = S.matching) (C : Type)
    [Fintype C] [DecidableEq C] :
    (relabel ε hm).addCircles C =
      relabel (S := S.addCircles C) (T := T.addCircles C) (ε.sumCongr (Equiv.refl C)) hm := by
  refine Cobordism.ext ?_
  rw [relabel_components, idComponents_addCircles, Multiset.map_add, Multiset.map_map,
    Multiset.map_map]
  show (relabel ε hm).components.map _ + _ = _
  rw [relabel_components, Multiset.map_map]
  congr 1 <;> refine Multiset.map_congr rfl fun p _ => ?_ <;>
    simp only [Function.comp_apply, ComponentData.map_map]
  · congr 1
    funext a
    rcases a with c | c | i <;> rfl
  · congr 1
    funext a
    rcases a with c | c | i
    · rfl
    · rfl
    · exact i.elim0

end Canon.BarNatan.Cobordism
