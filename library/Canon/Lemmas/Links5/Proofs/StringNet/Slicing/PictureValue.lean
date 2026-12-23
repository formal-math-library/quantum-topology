/-
The value of a sliced picture.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.Slicing.LowerVertex

/-!
# The value of a sliced picture

A graph that is a sliced picture in a disc has there the value of the picture.

## Main results

* `Links5.StringNet.exists_isBottomValue`: the value.
-/

open CategoryTheory MonoidalCategory Set
open scoped Manifold

namespace Links5.StringNet

open BordismPresentation.StringNet BordismPresentation.StringNets
open Canon.StringNet (SlicedNet)
open Canon.StringNet.SlicedNet (Segment endSegment abscissa middlePoint eventPoint passing outgoing)

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The place of an event in its slice. -/
theorem exists_half_eq (l r p q : ℕ) : ∃ z ∈ openUnitSquare, half z = eventPoint l r p q := by
  refine ⟨⟨(eventPoint l r p q).re, 1 / 2⟩, ⟨(Collar.eventPoint_mem l r p q).1, ?_⟩, ?_⟩
  · constructor <;> norm_num
  · rw [half_apply]
    apply Complex.ext
    · rfl
    · norm_num [eventPoint]

/-- A slice with a vertex. -/
theorem isBelow_vertex (l r : List (C × Bool)) (N : SlicedNet C (l ++ r)) (m : List (C × Bool))
    (f : 𝟙_ C ⟶ Canon.endsObject id m) {p : ℂ} (hp : p ∈ openUnitSquare)
    (he : half p = eventPoint l.length r.length 0 m.length) :
    IsBelow (.vertex l r N m f) N (lowLegs l [] m r p) := by
  refine ⟨(isSlice_strands l [] m r hp).isDrawing, fun s => ?_, fun z => exists_top_iff,
    fun w₀ hw₀ => List.mem_append_left _ (List.mem_map_of_mem hw₀), fun w hw => ?_⟩
  · rw [exists_lowLegs_iff, he]
    simp only [SlicedNet.segments, List.mem_append, List.mem_map, List.mem_ofFn, or_assoc,
      eq_comm (b := s)]
    refine or_congr_right (or_congr_right ?_)
    constructor
    · rintro ⟨i, rfl⟩
      exact .inl ⟨i, i.2, rfl⟩
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, -⟩)
      · exact ⟨⟨i, hi⟩, rfl⟩
      · exact absurd hi (Nat.not_lt_zero i)
  · rcases List.mem_append.1 hw with h | h
    · obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.1 h
      exact .inl ⟨w₀, hw₀, rfl⟩
    · exact .inr ⟨p, hp, by rw [List.mem_singleton.1 h, he]⟩

/-- A slice with a turn below. -/
theorem isBelow_birth (l r : List (C × Bool)) (N : SlicedNet C (l ++ r)) (a : C × Bool) {p : ℂ}
    (hp : p ∈ openUnitSquare) (he : half p = eventPoint l.length r.length 0 2) :
    IsBelow (.birth l r N a) N (lowLegs l [] [a, opposite a] r p) := by
  refine ⟨(isSlice_strands l [] [a, opposite a] r hp).isDrawing, fun s => ?_,
    fun z => exists_top_iff, fun w₀ hw₀ => List.mem_map_of_mem hw₀, fun w hw => ?_⟩
  · rw [exists_lowLegs_iff, he]
    simp only [SlicedNet.segments, List.mem_append, List.mem_map, List.mem_ofFn, or_assoc,
      eq_comm (b := s)]
    refine or_congr_right (or_congr_right ?_)
    constructor
    · rintro ⟨i, rfl⟩
      exact .inl ⟨i, i.2, rfl⟩
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, -⟩)
      · exact ⟨⟨i, hi⟩, rfl⟩
      · exact absurd hi (Nat.not_lt_zero i)
  · obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.1 hw
    exact .inl ⟨w₀, hw₀, rfl⟩

/-- A slice with a turn above. -/
theorem isBelow_death (l r : List (C × Bool)) (a : C × Bool)
    (N : SlicedNet C (l ++ ([a, opposite a] ++ r))) {p : ℂ} (hp : p ∈ openUnitSquare)
    (he : half p = eventPoint l.length r.length 2 0) :
    IsBelow (.death l r a N) N (lowLegs l [a, opposite a] [] r p) := by
  refine ⟨(isSlice_strands l [a, opposite a] [] r hp).isDrawing, fun s => ?_,
    fun z => exists_top_iff, fun w₀ hw₀ => List.mem_map_of_mem hw₀, fun w hw => ?_⟩
  · rw [exists_lowLegs_iff, he]
    simp only [SlicedNet.segments, List.mem_append, List.mem_map, List.mem_ofFn, or_assoc,
      eq_comm (b := s)]
    refine or_congr_right (or_congr_right ?_)
    constructor
    · rintro ⟨i, rfl⟩
      exact .inr ⟨i, i.2, rfl⟩
    · rintro (⟨i, hi, -⟩ | ⟨i, hi, rfl⟩)
      · exact absurd hi (Nat.not_lt_zero i)
      · exact ⟨⟨i, hi⟩, rfl⟩
  · obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.1 hw
    exact .inl ⟨w₀, hw₀, rfl⟩

/-- The colour of a vertex of a picture. -/
theorem eq_comp_toEnds {L m : List (C × Bool)} (e : L = m) {φ : 𝟙_ C ⟶ lineObj L}
    {f : 𝟙_ C ⟶ Canon.endsObject id m}
    (h : (φ ≫ toEnds L) ≫ eqToHom (congrArg (Canon.endsObject id) e) = f) :
    f = (φ ≫ castLine e) ≫ toEnds m := by
  subst e
  simpa using h.symm

variable [PivotalCategoryB C] {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U U' : Set S} {g : ℂ → S}

attribute [local instance] PivotalCategoryB.toOther

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- The lower half of a disc is a disc. -/
theorem isEmbeddedDisc_half (hg : IsEmbeddedDisc σ U g) : IsEmbeddedDisc σ U (g ∘ half) := by
  refine isEmbeddedDisc_comp_affine hg (stretchIm (1 / 2) 0) ?_ fun z hz => half_mem hz
  rw [det_eq_cross]
  simp [stretchIm, cross]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- The colours of strands. -/
theorem map_colour_strands (N M k j : ℕ) (L : List (C × Bool)) :
    ((strands N M k j L).map Prod.fst).map Leg.colour = L :=
  List.ext_getElem (by simp [strands]) (by simp [strands])

theorem squeeze_eq : SlicedNet.squeeze = stretchIm (1 / 2) (1 / 2) := by
  funext z
  rw [stretchIm_apply, SlicedNet.squeeze]
  congr 1
  ring

/-- **The value of a sliced picture.** -/
theorem exists_isBottomValue [T2Space S] (hC : IsUnitCentral C) (G : ColouredGraph C σ U')
    {L : List (C × Bool)} (N : SlicedNet C L) {g : ℂ → S} (hd : IsEmbeddedDisc σ U g)
    (hp : (topData G.toGraphData).Presents g N) :
    ∃ c, N.value = c ≫ toEnds L ∧ IsBottomValue G.toGraphData g L c := by
  induction N generalizing g with
  | empty =>
    have he : Disjoint G.support (g '' unitSquare) := by
      rw [disjoint_left]
      rintro x (⟨v, rfl⟩ | hx) hxQ
      · obtain ⟨w, hw, -⟩ := hp.vertex_mem v hxQ
        exact List.not_mem_nil hw
      · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 hx
        obtain ⟨s, hs, -⟩ := hp.edge_mem e t ht hxQ
        exact List.not_mem_nil hs
    refine ⟨𝟙 _, (Category.id_comp _).symm, [], [], [], [], ⟨.nil, .nil, .nil, .nil, by simp,
      by simp, by simp, by simp⟩, rfl, rfl, rfl, rfl, ?_⟩
    simpa using HasValue.empty (C := C) he
  | vertex l r N m f ih =>
    obtain ⟨p, hp1, he⟩ := exists_half_eq l.length r.length 0 m.length
    have H := isBelow_vertex l r N m f hp1 he
    obtain ⟨c, hc, hb⟩ := ih (isEmbeddedDisc_squeeze hd) (H.presents hd.injOn hp)
    obtain ⟨v, hv⟩ := hp.vertex _ (List.mem_append_right _ (List.mem_singleton_self _))
    have hone : ∀ w, G.vertex w ∈ (g ∘ half) '' unitSquare → w = v := by
      intro w hw
      obtain ⟨w', hw', e⟩ := exists_mem_vertices (N₀ := N) (P := fun w' => w'.point =
        eventPoint l.length r.length 0 m.length) hd.injOn hp (fun w' hw' => by
          rcases List.mem_append.1 hw' with h | h
          · obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.1 h
            exact .inl ⟨w₀, hw₀, rfl⟩
          · exact .inr (by rw [List.mem_singleton.1 h])) hw
      exact G.vertex_injective (e.trans ((congrArg g hw').trans hv.1.symm))
    have hg := forall₂_isGermLeg hp1 he hv
    obtain ⟨hvp, hm, hf, -⟩ := hv
    have hM := H.isMadeOf hd.injOn hp
    have key := (isSlice_strands l [] m r hp1).isSquareValue_vertex hC G (isEmbeddedDisc_half hd)
      hM (hvp.trans (congrArg g he.symm)) hone hg (map_colour_strands _ _ _ _ l)
      (map_colour_strands _ _ _ _ r) hm
    rw [squeeze_eq] at hb
    have := IsBottomValue.slice G hd key hb
    have hf' : f = (G.vertexColour v ≫ castLine hm) ≫ toEnds m := eq_comp_toEnds hm hf
    refine ⟨_, ?_, this⟩
    rw [hf']
    exact value_vertex l r N m hc _
  | birth l r N a ih =>
    obtain ⟨p, hp1, he⟩ := exists_half_eq l.length r.length 0 2
    have H := isBelow_birth l r N a hp1 he
    obtain ⟨c, hc, hb⟩ := ih (isEmbeddedDisc_squeeze hd) (H.presents hd.injOn hp)
    have hnone : ∀ v, G.vertex v ∉ (g ∘ half) '' unitSquare := fun v hv => by
      obtain ⟨_, h, _⟩ := exists_mem_vertices (N₀ := N) (P := fun _ => False) hd.injOn hp
        (fun w hw => .inl ((List.mem_map.1 hw).imp fun _ h => ⟨h.1, h.2.symm⟩)) hv
      exact h
    have hM := H.isMadeOf hd.injOn hp
    rw [squeeze_eq] at hb
    have key := (isSlice_strands l [] [a, opposite a] r hp1).isSquareValue_birth hC G
      (isEmbeddedDisc_half hd) hM hnone (opposite_opposite a).symm (map_colour_strands _ _ _ _ l)
      (map_colour_strands _ _ _ _ r)
    refine ⟨_, value_birth l r N a hc, IsBottomValue.slice G hd ?_ hb⟩
    obtain ⟨X, _ | _⟩ := a
    · have hu : linePairing.unit (X, true) = turnOn (X, false) := Category.comp_id _
      exact hu ▸ key
    · have hu : linePairing.unit (X, false) = turnOn (X, true) := Category.comp_id _
      exact hu ▸ key
  | death l r a N ih =>
    obtain ⟨p, hp1, he⟩ := exists_half_eq l.length r.length 2 0
    have H := isBelow_death l r a N hp1 he
    obtain ⟨c, hc, hb⟩ := ih (isEmbeddedDisc_squeeze hd) (H.presents hd.injOn hp)
    have hnone : ∀ v, G.vertex v ∉ (g ∘ half) '' unitSquare := fun v hv => by
      obtain ⟨_, h, _⟩ := exists_mem_vertices (N₀ := N) (P := fun _ => False) hd.injOn hp
        (fun w hw => .inl ((List.mem_map.1 hw).imp fun _ h => ⟨h.1, h.2.symm⟩)) hv
      exact h
    have hM := H.isMadeOf hd.injOn hp
    rw [squeeze_eq] at hb
    have key := (isSlice_strands l [a, opposite a] [] r hp1).isSquareValue_death hC G
      (isEmbeddedDisc_half hd) hM hnone (opposite_opposite _).symm (map_colour_strands _ _ _ _ l)
      (map_colour_strands _ _ _ _ r)
    refine ⟨_, value_death l r a N hc, IsBottomValue.slice G hd ?_ hb⟩
    obtain ⟨X, _ | _⟩ := a
    · exact key
    · exact key

end Links5.StringNet
