import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.HorizontalInterchange
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.HorizontalUnit
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Filling
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Relabel
import Canon.Other.Proofs.LinkHomology.BarNatan.ArcDiagramCobordism

/-!
# Laws of the cobordisms of a filled arc diagram

Filling respects products and stacking, keeps cobordisms without dots, and a local picture glued
into the cobordism of one hole is glued into the filled cobordism.
-/

namespace Canon.ArcCode

open Sum BarNatan BarNatan.ComponentData

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} (D : ArcCode k l) {S T U : ∀ i, Smoothing (k i)}

set_option synthInstance.maxSize 1024 in
instance (C : Type) [Fintype C] [DecidableEq C] :
    DecidableEq (Atom (D.fillSmoothing S) ((D.fillSmoothing T).addCircles C)) :=
  inferInstance

theorem fillCobordism_id (S : ∀ i, Smoothing (k i)) :
    D.fillCobordism (fun i => Cobordism.id (S i)) = Cobordism.id (D.fillSmoothing S) :=
  Cobordism.ext D.fillComponents_id

theorem fillCobordism_comp (f : ∀ i, Cobordism (S i) (T i)) (g : ∀ i, Cobordism (T i) (U i)) :
    D.fillCobordism (fun i => (f i).comp (g i)) = (D.fillCobordism f).comp (D.fillCobordism g) :=
  Cobordism.ext (D.fillComponents_comp f g)

theorem isUndotted_fillCobordism {f : ∀ i, Cobordism (S i) (T i)} (hf : ∀ i, (f i).IsUndotted) :
    (D.fillCobordism f).IsUndotted := by
  intro p hp
  obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.1 hp
  obtain ⟨P, hP, rfl, -, -⟩ := exists_pieces_of_mem_amalgamate hQ
  rw [ComponentData.comap_dots, Cobordism.dots_sum]
  refine Multiset.sum_eq_zero fun z hz => ?_
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hz
  rcases Multiset.mem_add.1 (Multiset.mem_of_le hP hx) with hx | hx
  · obtain ⟨i, -, hx⟩ := Multiset.mem_bind.1 hx
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
    exact hf i y hy
  · rcases D.mem_joiningPieces.1 hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl

theorem comp_relabel_components {n : ℕ} {S T T' : Smoothing n} (f : Cobordism S T)
    (ε : T.Circle ≃ T'.Circle) (hm : T'.matching = T.matching) :
    (f.comp (Cobordism.relabel ε hm)).components =
      f.components.map (ComponentData.map (atomMap (S := S) (T := T') id ε id)) := by
  have hid :
      f.components = f.components.map (ComponentData.map (atomMap (S := S) (T := T) id id id)) := by
    conv_lhs => rw [← Multiset.map_id' f.components]
    refine Multiset.map_congr rfl fun p _ => ComponentData.ext ?_ rfl rfl
    simp [atomMap]
  rw [Cobordism.comp_components, Cobordism.relabel_components]
  conv_lhs => rw [hid]
  rw [Cobordism.compComponents_map Function.injective_id Function.injective_id ε.injective
    Function.injective_id, Cobordism.compComponents_id_right]

/-- Further circles in the target of one hole, gathered outside the other circles. -/
def extraCircleEquiv (T : ∀ i, Smoothing (k i)) (i : Fin d) (m : ℕ) :
    (D.fillSmoothing fun j => (T j).addCircles {_c : Fin m // j = i}).Circle ≃
      (D.fillSmoothing T).Circle ⊕ Fin m where
  toFun := Sum.elim
    (fun x => Sum.elim (fun c => inl (inl ⟨x.1, c⟩)) (fun c => inr c.1) x.2)
    (Sum.elim (fun C => inl (inr (inl C))) fun c => inl (inr (inr c)))
  invFun := Sum.elim
    (Sum.elim (fun x => inl ⟨x.1, inl x.2⟩)
      (Sum.elim (fun C => inr (inl C)) fun c => inr (inr c)))
    fun c => inl ⟨i, inr ⟨c, rfl⟩⟩
  left_inv := by
    rintro (⟨j, c | ⟨c, rfl⟩⟩ | C | c) <;> rfl
  right_inv := by
    rintro ((⟨j, c⟩ | C | c) | c) <;> rfl

theorem holePieces_eq_add (F : ∀ i, Multiset (ComponentData (Atom (S i) (T i)))) (i : Fin d) :
    D.holePieces S T F = (F i).map (ComponentData.map (D.holeLabel S T i)) +
      (Finset.univ.erase i).val.bind fun j => (F j).map
        (ComponentData.map (D.holeLabel S T j)) := by
  rw [holePieces, ← Multiset.cons_bind i _ fun j => (F j).map
      (ComponentData.map (D.holeLabel S T j)),
    Finset.erase_val, Multiset.cons_erase (Finset.mem_univ_val i)]

/-- The joining pieces of a target with further circles in its holes are those of the target, read
among the labels with these circles gathered outside. -/
theorem joiningPieces_addCircles (i : Fin d) (m : ℕ) :
    (D.joiningPieces S fun j => (T j).addCircles {_c : Fin m // j = i}).map
        (ComponentData.map (Sum.map (atomMap (S := D.fillSmoothing S)
          (T := (D.fillSmoothing T).addCircles (Fin m)) id (D.extraCircleEquiv T i m) id) id)) =
      (D.joiningPieces S T).map (ComponentData.map
        (Sum.map (Cobordism.keepIncl (C := Fin m)) id)) := by
  have hpt : ∀ x, Sum.map (atomMap (S := D.fillSmoothing S)
      (T := (D.fillSmoothing T).addCircles (Fin m)) id (D.extraCircleEquiv T i m) id) id
        (D.pointLabel S (fun j => (T j).addCircles {_c : Fin m // j = i}) x) =
      Sum.map (Cobordism.keepIncl (C := Fin m)) id (D.pointLabel S T x) := by
    rintro (x | x) <;> rfl
  simp only [joiningPieces, Multiset.map_add, Multiset.map_map, Function.comp_def]
  congr 1
  · congr 1
    · congr 1
      refine Multiset.map_congr rfl fun e _ => ComponentData.ext ?_ rfl rfl
      simp [Finset.image_image, Function.comp_def, hpt]
    · refine Multiset.map_congr rfl fun C _ => ComponentData.ext ?_ rfl rfl
      simp only [map_boundary, Finset.image_insert, Finset.image_image, Function.comp_def, hpt]
      rfl
  · refine Multiset.map_congr rfl fun C _ => ComponentData.ext ?_ rfl rfl
    simp only [map_boundary, Finset.image_insert, Finset.image_image, Function.comp_def, hpt]
    rfl

/-- Gluing a local picture into the cobordism of one hole is gluing it into a fixed cobordism of
the filled diagrams. -/
theorem exists_fillCobordism_update_comp (g : ∀ j, Cobordism (S j) (T j)) (i : Fin d) {m : ℕ}
    (X : Cobordism (S i) ((T i).addCircles (Fin m))) :
    ∃ Y : Cobordism (D.fillSmoothing S) ((D.fillSmoothing T).addCircles (Fin m)),
      ∀ P : Cobordism (Smoothing.ofCircles (Fin m)) Smoothing.empty,
        D.fillCobordism (Function.update g i
            (X.comp (Cobordism.sideBySide (Cobordism.id (T i)) P))) =
          Y.comp (Cobordism.sideBySide (Cobordism.id (D.fillSmoothing T)) P) := by
  classical
  let T' : ∀ j, Smoothing (k j) := fun j => (T j).addCircles {_c : Fin m // j = i}
  let ei : ((T i).addCircles (Fin m)).Circle ≃ (T' i).Circle :=
    (Equiv.refl _).sumCongr (Equiv.subtypeUnivEquiv fun _ => rfl).symm
  let ej : ∀ j, j ≠ i → (T j).Circle ≃ (T' j).Circle := fun j hj =>
    haveI : IsEmpty {_c : Fin m // j = i} := ⟨fun c => hj c.2⟩
    (Equiv.sumEmpty _ _).symm
  let h : ∀ j, Cobordism (S j) (T' j) := fun j =>
    if hj : j = i then
      hj ▸ (show Cobordism (S i) (T' i) from X.comp (Cobordism.relabel ei rfl))
    else (g j).comp (Cobordism.relabel (ej j hj) rfl)
  have hm : ((D.fillSmoothing T).addCircles (Fin m)).matching = (D.fillSmoothing T').matching :=
    rfl
  refine ⟨(D.fillCobordism h).comp (Cobordism.relabel (D.extraCircleEquiv T i m) hm),
    fun P => Cobordism.ext ?_⟩
  let Big := Atom (D.fillSmoothing S) ((D.fillSmoothing T).addCircles (Fin m)) ⊕ Σ i, Fin (k i)
  let J : D.FillLabel S T → Big := Sum.map Cobordism.keepIncl id
  let α : Atom (D.fillSmoothing S) (D.fillSmoothing T') →
      Atom (D.fillSmoothing S) ((D.fillSmoothing T).addCircles (Fin m)) :=
    atomMap id (D.extraCircleEquiv T i m) id
  let ψ : D.FillLabel S T' → Big := Sum.map α id
  let κ : Atom (S i) ((T i).addCircles (Fin m)) → Big :=
    Sum.elim (fun c => inl (inl (inl ⟨i, c⟩)))
      (Sum.elim (Sum.elim (fun c => inl (inr (inl (inl (inl ⟨i, c⟩)))))
        (fun e => inl (inr (inl (inr e))))) fun x => inr ⟨i, x⟩)
  have hα : Function.Injective α := Function.injective_id.sumMap
    ((D.extraCircleEquiv T i m).injective.sumMap Function.injective_id)
  have hψ : Function.Injective ψ := hα.sumMap Function.injective_id
  have hJ : Function.Injective J := Cobordism.keepIncl_injective.sumMap Function.injective_id
  set Zi := X.components + P.components.map (ComponentData.map Cobordism.pictureIncl) with hZi
  set R := ((Finset.univ.erase i).val.bind fun j =>
      ((g j).components.map (ComponentData.map (D.holeLabel S T j)))) + D.joiningPieces S T with hR
  -- the side of the hole
  have hleft : (D.fillCobordism (Function.update g i
      (X.comp (Cobordism.sideBySide (Cobordism.id (T i)) P)))).components =
      (amalgamate (Zi.map (ComponentData.map κ) + R.map (ComponentData.map J))).map
        (comap (inl ∘ Cobordism.keepIncl)) := by
    rw [fillCobordism_components, fillComponents, D.holePieces_eq_add _ i, Function.update_self,
      Multiset.bind_congr (g := fun j => (g j).components.map
        (ComponentData.map (D.holeLabel S T j)))
        (fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_def.2 hj))]),
      add_assoc, ← hR, Cobordism.fill_components, ← hZi, Multiset.map_map]
    rw [show (amalgamate Zi).map (ComponentData.map (D.holeLabel S T i) ∘
        comap Cobordism.keepIncl) = ((amalgamate Zi).map (ComponentData.map κ)).map (comap J) by
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun p _ => map_comap_of_pullback _ ?_ ?_ p
      · rintro (c | c | x) <;> rfl
      · rintro (c | (c | e) | x) (((⟨i', c'⟩ | c') | (⟨i', c'⟩ | c') | o) | ⟨i', x'⟩) h' <;>
          cases h'
        exacts [⟨inl c, rfl, rfl⟩, ⟨inr (inl c), rfl, rfl⟩, ⟨inr (inr x), rfl, rfl⟩]]
    conv_lhs => rw [show R = (R.map (ComponentData.map J)).map (comap J) by
      simp [Multiset.map_map, comap_map J hJ]]
    rw [← Multiset.map_add,
      amalgamate_map_comap_of_forgotten J, amalgamate_map_amalgamate_add, Multiset.map_map]
    · refine Multiset.map_congr rfl fun p _ => ?_
      simp only [Function.comp_apply, comap_comap]
      congr 1
    · intro a ha
      rw [Multiset.countP_add, Multiset.countP_map, Multiset.countP_map,
        show (R.filter fun p => a ∈ (p.map J).boundary) = 0 from Multiset.filter_eq_nil.2
          fun p _ h' => ha ((Finset.mem_image.1 h').imp fun b hb => hb.2),
        Multiset.card_zero, add_zero, ← Multiset.countP_eq_card_filter]
      have hκ : Function.Injective κ := by
        rintro (c | (c | e) | x) (c' | (c' | e') | x') e'' <;> cases e'' <;> rfl
      by_cases hb : ∃ b, κ b = a
      · obtain ⟨b, rfl⟩ := hb
        simpa [hκ.eq_iff] using isSeparated_amalgamate Zi b
      · exact le_of_eq_of_le (Multiset.countP_eq_zero.2 fun p _ h' =>
          hb ((Finset.mem_image.1 h').imp fun b hb => hb.2)) zero_le_one
  -- the side of the big disc
  rw [hleft, Cobordism.fill_components, comp_relabel_components, fillCobordism_components,
    fillComponents, Multiset.map_map]
  set V := D.holePieces S T' (fun j => (h j).components) + D.joiningPieces S T'
  rw [show (amalgamate V).map (ComponentData.map α ∘ comap inl) =
      ((amalgamate V).map (ComponentData.map ψ)).map (comap inl) by
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun p _ =>
      map_comap_of_pullback inl (g := α) (h := ψ) (f' := inl) (fun _ => rfl) ?_ p
    rintro (c | c) b e <;> cases e
    exact ⟨c, rfl, rfl⟩]
  rw [show P.components.map (ComponentData.map Cobordism.pictureIncl) =
      ((P.components.map (ComponentData.map Cobordism.pictureIncl)).map
        (ComponentData.map (inl : _ → Big))).map (comap inl) by
    simp [Multiset.map_map, comap_map _ inl_injective]]
  rw [← Multiset.map_add, amalgamate_map_comap_of_forgotten inl, amalgamate_map_amalgamate_add,
    Multiset.map_map]
  · have hV : V.map (ComponentData.map ψ) +
        (P.components.map (ComponentData.map Cobordism.pictureIncl)).map
          (ComponentData.map (inl : _ → Big)) =
        Zi.map (ComponentData.map κ) + R.map (ComponentData.map J) := by
      have hhi : (h i).components.map (ComponentData.map (D.holeLabel S T' i)) =
          X.components.map (ComponentData.map
            (D.holeLabel S T' i ∘ atomMap (S := S i) (T := T' i) id ei id)) := by
        simp only [h, dif_pos, comp_relabel_components, Multiset.map_map, Function.comp_def,
          ComponentData.map_map]
      have hhj : ∀ j ∈ (Finset.univ.erase i).val,
          ((h j).components.map (ComponentData.map (D.holeLabel S T' j))).map
            (ComponentData.map ψ) =
            ((g j).components.map (ComponentData.map (D.holeLabel S T j))).map
              (ComponentData.map J) := by
        intro j hj
        have hj' := Finset.ne_of_mem_erase (Finset.mem_def.2 hj)
        simp only [h, dif_neg hj', comp_relabel_components, Multiset.map_map, Function.comp_def,
          ComponentData.map_map]
        refine Multiset.map_congr rfl fun p _ => congrArg (fun f => p.map f) (funext ?_)
        rintro (c | c | x) <;> rfl
      simp only [V, R, hZi, D.holePieces_eq_add _ i, Multiset.map_add, hhi,
        D.joiningPieces_addCircles, J, ψ, α, T', Multiset.map_bind]
      rw [Multiset.bind_congr hhj]
      simp only [J, Multiset.map_map, Function.comp_def, ComponentData.map_map]
      rw [show (P.components.map fun p => p.map fun x => (inl (Cobordism.pictureIncl x) : Big)) =
        P.components.map fun p => p.map fun x => κ (Cobordism.pictureIncl x) from
          Multiset.map_congr rfl fun p _ => congrArg (fun f => p.map f) (funext fun x => by
            rcases x with c | c | o
            exacts [rfl, c.elim0, o.elim0])]
      rw [show (X.components.map fun p => p.map fun x =>
          ψ (D.holeLabel S T' i (atomMap (S := S i) (T := T' i) id ei id x))) =
          X.components.map fun p => p.map fun x => κ x from
          Multiset.map_congr rfl fun p _ => congrArg (fun f => p.map f) (funext fun x => by
            rcases x with c | (c | c) | o <;> rfl)]
      abel
    rw [hV]
    exact Multiset.map_congr rfl fun p _ => (comap_comap _ _ _).symm
  · rintro (c | x) ha
    · exact absurd ⟨c, rfl⟩ ha
    · rw [Multiset.countP_add, Multiset.countP_map, Multiset.countP_map,
        show ((P.components.map (ComponentData.map Cobordism.pictureIncl)).filter
          fun p => (inr x : Big) ∈ (p.map inl).boundary) = 0 from Multiset.filter_eq_nil.2
            fun p _ h' => by simp at h',
        Multiset.card_zero, add_zero, ← Multiset.countP_eq_card_filter]
      exact le_of_eq_of_le (Multiset.countP_congr rfl fun p _ => by
        simp [ψ]) (isSeparated_amalgamate V (inr x))

end Canon.ArcCode
