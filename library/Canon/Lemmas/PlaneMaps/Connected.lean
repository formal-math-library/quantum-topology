/-
The vertices of a connected drawing.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Picture.Sphere
import Canon.Lemmas.PlaneMaps.Fresh

/-!
# The vertices of a connected drawing

In a connected drawing every collection of some but not all vertices has an edge that leaves it.

## Main results

* `CategoryTheory.PivotalCategoryB.IsConnectedDrawing.nodesConnected`
-/

open CategoryTheory MonoidalCategory StringDiagram BordismPresentation.StringNets

universe w t v u z

namespace CategoryTheory.PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {L : Type t}
  {obj : L → C} {X : Type w} {K : X → SignedCoupon obj} {E : Type z}

/-- The names at the vertices. -/
private abbrev names (s : Multiset (NamedVertex obj E)) : Multiset E :=
  s.bind fun v => ((v.1.map _root_.Prod.snd : List E) : Multiset E)

/-- **In a connected drawing** every collection of some but not all vertices has an edge that leaves
it. -/
theorem IsConnectedDrawing.nodesConnected {D : drawingRow K [] ⟶ drawingRow K []}
    (hD : IsConnectedDrawing K D) {T : List (NamedVertex obj E ⊕ E)} (h : HasNames K D [] [] T)
    (hn : (vertexEnds T).Nodup) :
    NodesConnected (fun v : NamedVertex obj E => v.1)
      (verticesOf T : Multiset (NamedVertex obj E)) := by
  classical
  intro t ht h₀ h₁
  by_contra hc
  obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.1 ht
  -- every name at the vertices of `t` is there twice
  have h₂ : ∀ e ∈ names t, 2 ≤ (names t).count e := by
    intro e he
    obtain ⟨v, hv, he'⟩ := Multiset.mem_bind.1 he
    obtain ⟨t', rfl⟩ := Multiset.exists_cons_of_mem hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 he')
    obtain ⟨Y, Z, hYZ⟩ := List.append_of_mem hx
    have h₃ : x.2 ∈ pictureKeys (fun v : NamedVertex obj E => v.1) t' (Y ++ Z) := by
      by_contra h₃
      exact hc ⟨v, t', Y, Z, x, rfl, hYZ, h₃⟩
    have h₄ : names (v ::ₘ t') =
        x.2 ::ₘ pictureKeys (fun v : NamedVertex obj E => v.1) t' (Y ++ Z) := by
      have h₅ : ((v.1.map _root_.Prod.snd : List E) : Multiset E) =
          x.2 ::ₘ ((Y ++ Z).map _root_.Prod.snd : List E) := by
        rw [Multiset.cons_coe, Multiset.coe_eq_coe, hYZ]
        exact List.perm_middle.map _root_.Prod.snd
      rw [names, Multiset.cons_bind, h₅, pictureKeys, Multiset.cons_add, add_comm]
    rw [h₄, Multiset.count_cons_self]
    exact Nat.succ_le_succ (Multiset.one_le_count_iff_mem.2 h₃)
  -- so it is not at the other vertices
  have h₃ : ∀ e ∈ names t, e ∉ names u := by
    intro e he he'
    have h₄ : (names (t + u)).count e ≤ 2 := by
      rw [← hu, names, ← map_snd_vertexEnds, Multiset.coe_count, count_map_snd]
      exact add_le_add (List.nodup_iff_count_le_one.1 hn _) (List.nodup_iff_count_le_one.1 hn _)
    have h₅ : names (t + u) = names t + names u := Multiset.add_bind _ _ _
    rw [h₅, Multiset.count_add] at h₄
    have := h₂ e he
    have := Multiset.one_le_count_iff_mem.2 he'
    omega
  have h₄ : ∀ v : NamedVertex obj E, v ∈ t + u ↔ .inl v ∈ T := by
    intro v
    rw [← hu, Multiset.mem_coe, mem_verticesOf]
  -- the names at `t` are coloured true and the others false
  have ht' : ∀ v ∈ t, ∀ i ∈ pieceNames (renamePiece (fun e => decide (e ∈ names t)) (.inl v)),
      i = true := by
    intro v hv i hi
    rw [pieceNames_renamePiece] at hi
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hi
    exact decide_eq_true (Multiset.mem_bind.2 ⟨v, hv, he⟩)
  have hu' : ∀ v ∈ u, ∀ i ∈ pieceNames (renamePiece (fun e => decide (e ∈ names t)) (.inl v)),
      i = false := by
    intro v hv i hi
    rw [pieceNames_renamePiece] at hi
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hi
    exact decide_eq_false fun h => h₃ e h (Multiset.mem_bind.2 ⟨v, hv, he⟩)
  obtain ⟨i, hi⟩ := hD _ (h.rename fun e => decide (e ∈ names t)) (by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    obtain v | e := q
    · rcases Multiset.mem_add.1 ((h₄ v).2 hq) with hv | hv
      · exact fun i hi j hj => (ht' v hv i hi).trans (ht' v hv j hj).symm
      · exact fun i hi j hj => (hu' v hv i hi).trans (hu' v hv j hj).symm
    · simp [renamePiece, pieceNames])
  obtain ⟨v, hv⟩ := Multiset.exists_mem_of_ne_zero h₀
  obtain ⟨w, hw⟩ := Multiset.exists_mem_of_ne_zero (s := u) (by
    rintro rfl
    exact h₁ (by simpa using hu.symm))
  have hvT := hi _ (List.mem_map_of_mem ((h₄ v).1 (Multiset.mem_add.2 (.inl hv))))
  have hwT := hi _ (List.mem_map_of_mem ((h₄ w).1 (Multiset.mem_add.2 (.inr hw))))
  have h₅ : 2 ≤ (T.map (renamePiece fun e => decide (e ∈ names t))).length := by
    rw [List.length_map]
    refine le_trans ?_ (List.length_filterMap_le Sum.getLeft? T)
    have h₆ : Multiset.card (verticesOf T : Multiset (NamedVertex obj E)) = _ := congrArg _ hu
    rw [Multiset.coe_card, Multiset.card_add] at h₆
    have := Multiset.card_pos_iff_exists_mem.2 ⟨v, hv⟩
    have := Multiset.card_pos_iff_exists_mem.2 ⟨w, hw⟩
    exact le_of_le_of_eq (by omega) h₆.symm
  by_cases h₇ : pieceNames (renamePiece (fun e => decide (e ∈ names t)) (.inl v)) = []
  · rw [hvT.2 h₇] at h₅
    simp at h₅
  by_cases h₈ : pieceNames (renamePiece (fun e => decide (e ∈ names t)) (.inl w)) = []
  · rw [hwT.2 h₈] at h₅
    simp at h₅
  obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ h₇
  obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil _ h₈
  exact Bool.noConfusion ((ht' v hv j hj).symm.trans ((hvT.1 j hj).trans ((hwT.1 k hk).symm.trans
    (hu' w hw k hk))))

end CategoryTheory.PivotalCategoryB
