/-
A bubble is pressed flat by a deformation of the space.
-/
import Canon.Lemmas.SpineCalculus.Moves.Bubble.Triangulation
import Canon.SpineCalculus.HMoves

/-!
# Pressing a bubble flat

The two tents of a bubble are pressed onto their common face by a deformation of the space which is
supported inside the two tetrahedra at the face and runs through homeomorphisms until its end.

## Main results

* `SpineCalculus.crushesTo_bubbleTri`: the triangulation with the bubble crushes to the old one.
-/

noncomputable section

open TuraevViro
open scoped unitInterval

namespace SpineCalculus

open Bubble

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} (hT : T.IsQuasiRegular)
  (f : T.Face)

open Classical in
/-- The coordinates pressed by the part `r`. -/
def bubblePress (r : ℝ) (t : T.Tet) : (Fin 4 → ℝ) → Fin 4 → ℝ :=
  if h : ∃ b, bubbleBase f b = t then crush (bubbleApex f h.choose) r else id

/-- Pressed coordinates lie in the tetrahedron. -/
theorem bubblePress_mem (r : I) (t : T.Tet) {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) :
    bubblePress f r t x ∈ stdSimplex ℝ (Fin 4) := by
  unfold bubblePress
  split_ifs
  exacts [crush_mem hx _ r.2.1 r.2.2, hx]

/-- Pressing is continuous in both arguments. -/
theorem continuous_bubblePress (t : T.Tet) :
    Continuous fun p : ℝ × (Fin 4 → ℝ) => bubblePress f p.1 t p.2 := by
  unfold bubblePress
  split_ifs
  exacts [continuous_crush _, continuous_snd]

/-- Nothing moves on the boundary of a tetrahedron. -/
theorem bubblePress_eq_self (r : ℝ) (t : T.Tet) {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4))
    {i : Fin 4} (hi : x i = 0) : bubblePress f r t x = x := by
  unfold bubblePress
  split_ifs
  exacts [crush_eq_self hx _ _ hi, rfl]

/-- Before the end inner points stay inner. -/
theorem bubblePress_pos (r : I) (hr : r < 1) (t : T.Tet) {x : Fin 4 → ℝ} (hx : ∀ i, 0 < x i)
    (i : Fin 4) : 0 < bubblePress f r t x i := by
  unfold bubblePress
  split_ifs
  exacts [crush_pos hx _ r.2.1 hr i, hx i]

/-- Before the end pressing is injective. -/
theorem bubblePress_injective (r : I) (hr : r < 1) (t : T.Tet) {x y : Fin 4 → ℝ}
    (h : bubblePress f r t x = bubblePress f r t y) : x = y := by
  unfold bubblePress at h
  split_ifs at h
  exacts [crush_injOn _ r.2.1 hr h, h]

/-- Pressing covers each tetrahedron. -/
theorem exists_bubblePress_eq (r : I) (t : T.Tet) {w : Fin 4 → ℝ}
    (hw : w ∈ stdSimplex ℝ (Fin 4)) :
    ∃ y ∈ stdSimplex ℝ (Fin 4), bubblePress f r t y = w := by
  unfold bubblePress
  split_ifs
  exacts [exists_crush_eq _ r.2.1 hw, ⟨w, hw, rfl⟩]

include hT in
/-- Pressing completely brings the pushed tetrahedra back. -/
theorem bubblePress_one_coord (t : T.Tet) {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) :
    bubblePress f 1 t (bubbleCoord f (.inl t) x) = x := by
  by_cases h : ∃ b, bubbleBase f b = t
  · obtain ⟨b, rfl⟩ := h
    have h : ∃ c, bubbleBase f c = bubbleBase f b := ⟨b, rfl⟩
    rw [bubbleCoord_base hT, bubblePress, dif_pos h, bubbleBase_injective hT f h.choose_spec]
    exact crush_one_lift hx _
  · rw [bubbleCoord_other f fun b hb => h ⟨b, hb⟩, bubblePress, dif_neg h]
    rfl

/-- The point of the space pressed by the part `r`. -/
def bubblePressMap (r : I) (t : T.Tet) (x : stdSimplex ℝ (Fin 4)) : M :=
  tetMap hT t ⟨bubblePress f r t x.1, bubblePress_mem f r t x.2⟩

/-- Pressing respects the gluing. -/
theorem bubblePressMap_glue (r : I) (g : T.Face) (x y : stdSimplex ℝ (Fin 4))
    (hx : (x : Fin 4 → ℝ) (T.side (g, false)).2 = 0) (hy : (y : Fin 4 → ℝ) = x ∘ (T.perm g).symm) :
    bubblePressMap hT f r (T.side (g, false)).1 x =
      bubblePressMap hT f r (T.side (g, true)).1 y := by
  have hy0 : (y : Fin 4 → ℝ) (T.side (g, true)).2 = 0 := by
    rw [hy, Function.comp_apply, ← T.perm_apex g, Equiv.symm_apply_apply, hx]
  have h1 : (⟨_, bubblePress_mem f r (T.side (g, false)).1 x.2⟩ : stdSimplex ℝ (Fin 4)) = x :=
    Subtype.ext (bubblePress_eq_self f r _ x.2 hx)
  have h2 : (⟨_, bubblePress_mem f r (T.side (g, true)).1 y.2⟩ : stdSimplex ℝ (Fin 4)) = y :=
    Subtype.ext (bubblePress_eq_self f r _ y.2 hy0)
  rw [bubblePressMap, bubblePressMap, h1, h2]
  exact (tetMap_perm hT g hx hy).symm

/-- A point with positive pressed coordinates is pressed from one point only. -/
theorem eq_of_bubblePressMap_eq (r : I) (hr : r < 1) {t u : T.Tet} {x y : stdSimplex ℝ (Fin 4)}
    (h : bubblePressMap hT f r t x = bubblePressMap hT f r u y) :
    tetMap hT t x = tetMap hT u y := by
  have key : ∀ {t u : T.Tet} {x y : stdSimplex ℝ (Fin 4)}, (∀ i, 0 < (x : Fin 4 → ℝ) i) →
      bubblePressMap hT f r t x = bubblePressMap hT f r u y → t = u ∧ x = y := by
    intro t u x y hx h
    obtain ⟨rfl, h'⟩ := eq_of_tetMap_eq_of_forall_ne_zero hT
      (fun i => (bubblePress_pos f r hr t hx i).ne') h
    exact ⟨rfl, Subtype.ext (bubblePress_injective f r hr t (congrArg Subtype.val h'))⟩
  by_cases hx : ∀ i, 0 < (x : Fin 4 → ℝ) i
  · obtain ⟨rfl, rfl⟩ := key hx h
    rfl
  by_cases hy : ∀ i, 0 < (y : Fin 4 → ℝ) i
  · obtain ⟨rfl, rfl⟩ := key hy h.symm
    rfl
  push Not at hx hy
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  have h1 : (⟨_, bubblePress_mem f r t x.2⟩ : stdSimplex ℝ (Fin 4)) = x :=
    Subtype.ext (bubblePress_eq_self f r t x.2 (le_antisymm hi (x.2.1 i)))
  have h2 : (⟨_, bubblePress_mem f r u y.2⟩ : stdSimplex ℝ (Fin 4)) = y :=
    Subtype.ext (bubblePress_eq_self f r u y.2 (le_antisymm hj (y.2.1 j)))
  rwa [bubblePressMap, bubblePressMap, h1, h2] at h

variable [T2Space M]

/-- The deformation that presses the bubble flat. -/
def bubbleDeformation : C(I × M, M) :=
  ⟨fun p => descend hT (bubblePressMap hT f p.1) p.2,
    continuous_descend_family hT (fun r => bubblePressMap_glue hT f r) fun t =>
      (continuous_tetMap hT t).comp (((continuous_bubblePress f t).comp
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))).subtype_mk _)⟩

/-- The deformation at a point with given coordinates. -/
theorem bubbleDeformation_tetMap (r : I) (t : T.Tet) (x : stdSimplex ℝ (Fin 4)) :
    bubbleDeformation hT f (r, tetMap hT t x) = bubblePressMap hT f r t x :=
  descend_tetMap hT (bubblePressMap_glue hT f r) t x

/-- The deformation starts at the identity. -/
theorem bubbleDeformation_zero (p : M) : bubbleDeformation hT f (0, p) = p := by
  obtain ⟨t, x, rfl⟩ := exists_tetMap_eq hT p
  rw [bubbleDeformation_tetMap]
  refine congrArg (tetMap hT t) (Subtype.ext ?_)
  show bubblePress f (0 : ℝ) t x.1 = x.1
  unfold bubblePress
  split_ifs
  · simp [crush]
  · rfl

/-- Before its end the deformation is a homeomorphism. -/
theorem isHomeomorph_bubbleDeformation (r : I) (hr : r < 1) :
    IsHomeomorph fun p => bubbleDeformation hT f (r, p) := by
  have : CompactSpace (GluedSpace T.side T.perm T.ideal) := compactSpace_gluedSpace _ _ _
  have : CompactSpace M := T.homeo.compactSpace
  refine isHomeomorph_iff_continuous_bijective.2
    ⟨(bubbleDeformation hT f).continuous.comp (continuous_const.prodMk continuous_id), ?_, ?_⟩
  · intro p q h
    obtain ⟨t, x, rfl⟩ := exists_tetMap_eq hT p
    obtain ⟨u, y, rfl⟩ := exists_tetMap_eq hT q
    simp only [bubbleDeformation_tetMap] at h
    exact eq_of_bubblePressMap_eq hT f r hr h
  · intro p
    obtain ⟨t, x, rfl⟩ := exists_tetMap_eq hT p
    obtain ⟨y, hy, hyx⟩ := exists_bubblePress_eq f r t x.2
    exact ⟨tetMap hT t ⟨y, hy⟩, (bubbleDeformation_tetMap hT f r t _).trans
      (congrArg (tetMap hT t) (Subtype.ext hyx))⟩

/-- The triangulation with the bubble crushes to the old one. -/
theorem crushesTo_bubbleTri : CrushesTo (bubbleTri hT f) T fun t => .inl t := by
  refine ⟨bubbleDeformation hT f, bubbleDeformation_zero hT f,
    isHomeomorph_bubbleDeformation hT f, fun t p p' h => ?_⟩
  rw [bubbleTri_tetrahedronMap, bubbleTetMap, bubbleDeformation_tetMap]
  refine congrArg (T.tetrahedronMap t) (Subtype.ext ?_)
  show bubblePress f 1 t (bubbleCoord f (.inl t) p'.1) = p.1
  rw [h]
  exact bubblePress_one_coord hT f t p.2.1

end SpineCalculus

end
