/-
A bubble inserted at a face of a triangulated space.
-/
import Canon.Lemmas.SpineCalculus.Moves.Bubble.Coordinates
import Canon.Lemmas.SpineCalculus.Moves.CellMaps
import Canon.Lemmas.ThreeDIndex.Gluing
import Canon.SpineCalculus.BubbleMove

/-!
# A bubble at a face

A face of a quasi-regular triangulation of a space is replaced by two tetrahedra, one in the tent
over each of its sides; the two adjacent tetrahedra are pushed onto the outsides of the tents and
all others stay. Each new tetrahedron is numbered as the tetrahedron over whose side it lies, the
new vertex taking the name of the opposite vertex.

## Main definitions

* `SpineCalculus.bubbleTri`: the triangulation of the same space with the bubble.
* `SpineCalculus.bubbleMove`: the bubble move to it, from either side of the face.

## Main results

* `SpineCalculus.bubbleTri_tetrahedronMap`: the maps of its tetrahedra.
* `SpineCalculus.isQuasiRegular_bubbleTri`: it is quasi-regular.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus

namespace Bubble

/-- Renaming commutes with the map into the tent. -/
theorem tent_comp_perm (g : Equiv.Perm (Fin 4)) (a : Fin 4) (x : Fin 4 → ℝ) :
    tent (g a) (x ∘ g.symm) = tent a x ∘ g.symm := by
  simp [tent, offMin_comp_perm, shift_comp_perm]

/-- Renaming commutes with the inverse of the map into the tent. -/
theorem untent_comp_perm (g : Equiv.Perm (Fin 4)) (a : Fin 4) (x : Fin 4 → ℝ) :
    untent (g a) (x ∘ g.symm) = untent a x ∘ g.symm := by
  simp [untent, offMin_comp_perm, shift_comp_perm]

end Bubble

open Bubble

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} (hT : T.IsQuasiRegular)
  (f : T.Face)

/-- The tetrahedron on one of the two sides of the face. -/
abbrev bubbleBase (b : Bool) : T.Tet :=
  (T.side (f, b)).1

/-- Its vertex opposite to the face. -/
abbrev bubbleApex (b : Bool) : Fin 4 :=
  (T.side (f, b)).2

include hT in
/-- The two tetrahedra at the face are different. -/
theorem bubbleBase_injective : Function.Injective (bubbleBase f) := by
  intro b c h
  by_contra hne
  refine otherSide_fst_ne hT (T.side (f, b)) ?_
  cases b <;> cases c <;> simp_all [bubbleBase]

/-- The faces after the bubble: the others, the two outer and the three inner faces. -/
abbrev BubbleFace : Type :=
  {g : T.Face // g ≠ f} ⊕ (Bool ⊕ {o : Fin 4 // o ≠ bubbleApex f false})

/-- The two sides of each face after the bubble. -/
def bubbleSideFun : BubbleFace f × Bool → (T.Tet ⊕ Bool) × Fin 4
  | (.inl g, c) => (.inl (T.side (g.1, c)).1, (T.side (g.1, c)).2)
  | (.inr (.inl b), false) => (.inl (bubbleBase f b), bubbleApex f b)
  | (.inr (.inl b), true) => (.inr b, bubbleApex f b)
  | (.inr (.inr o), false) => (.inr false, o.1)
  | (.inr (.inr o), true) => (.inr true, T.perm f o.1)

/-- Every side lies on exactly one face after the bubble. -/
theorem bubbleSideFun_bijective : Function.Bijective (bubbleSideFun f) := by
  classical
  refine ⟨?_, ?_⟩
  · have hap : ∀ o : {o : Fin 4 // o ≠ bubbleApex f false}, T.perm f o.1 ≠ bubbleApex f true :=
      fun o h => o.2 ((T.perm f).injective (h.trans (T.perm_apex f).symm))
    rintro ⟨g | b | o, c⟩ ⟨g' | b' | o', c'⟩ h
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      obtain ⟨h3, h4⟩ := Prod.ext_iff.1 (T.side.injective (Prod.ext (Sum.inl_injective h1) h2))
      exact Prod.ext (congrArg Sum.inl (Subtype.ext h3)) h4
    · cases c'
      · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
        exact absurd (congrArg Prod.fst (T.side.injective
          (Prod.ext (Sum.inl_injective h1) h2 : T.side (g.1, c) = T.side (f, b')))) g.2
      · simp [bubbleSideFun] at h
    · cases c' <;> simp [bubbleSideFun] at h
    · cases c
      · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
        exact absurd (congrArg Prod.fst (T.side.injective
          (Prod.ext (Sum.inl_injective h1) h2 : T.side (f, b) = T.side (g'.1, c')))).symm g'.2
      · simp [bubbleSideFun] at h
    · cases c <;> cases c' <;> simp [bubbleSideFun] at h
      · obtain rfl : b = b' := congrArg Prod.snd (T.side.injective (Prod.ext h.1 h.2))
        rfl
      · obtain ⟨rfl, -⟩ := h
        rfl
    · cases c <;> cases c' <;> simp [bubbleSideFun] at h
      · obtain ⟨rfl, h⟩ := h
        exact absurd h.symm o'.2
      · obtain ⟨rfl, h⟩ := h
        exact absurd h.symm (hap o')
    · cases c <;> simp [bubbleSideFun] at h
    · cases c <;> cases c' <;> simp [bubbleSideFun] at h
      · obtain ⟨rfl, h⟩ := h
        exact absurd h o.2
      · obtain ⟨rfl, h⟩ := h
        exact absurd h (hap o)
    · cases c <;> cases c' <;> simp [bubbleSideFun] at h
      · obtain rfl : o = o' := Subtype.ext h
        rfl
      · obtain rfl : o = o' := Subtype.ext h
        rfl
  · rintro ⟨t | b, a⟩
    · obtain ⟨⟨g, c⟩, hg⟩ := T.side.surjective (t, a)
      obtain rfl | hne := eq_or_ne g f
      · exact ⟨(.inr (.inl c), false), by simp [bubbleSideFun, bubbleBase, bubbleApex, hg]⟩
      · exact ⟨(.inl ⟨g, hne⟩, c), by simp [bubbleSideFun, hg]⟩
    · rcases eq_or_ne a (bubbleApex f b) with rfl | hne
      · exact ⟨(.inr (.inl b), true), rfl⟩
      · cases b
        · exact ⟨(.inr (.inr ⟨a, hne⟩), false), rfl⟩
        · refine ⟨(.inr (.inr ⟨(T.perm f).symm a, fun h => hne ?_⟩), true), by simp [bubbleSideFun]⟩
          rw [Equiv.symm_apply_eq] at h
          exact h.trans (T.perm_apex f)

/-- The sides after the bubble, each once. -/
def bubbleSideEquiv : BubbleFace f × Bool ≃ (T.Tet ⊕ Bool) × Fin 4 :=
  Equiv.ofBijective _ (bubbleSideFun_bijective f)

/-- The gluing maps after the bubble. -/
def bubblePerm : BubbleFace f → Equiv.Perm (Fin 4)
  | .inl g => T.perm g.1
  | .inr (.inl _) => 1
  | .inr (.inr _) => T.perm f

/-- The gluing maps carry apex to apex. -/
theorem bubblePerm_apex (g : BubbleFace f) :
    bubblePerm f g (bubbleSideEquiv f (g, false)).2 = (bubbleSideEquiv f (g, true)).2 := by
  rcases g with g | b | o
  · exact T.perm_apex g.1
  · rfl
  · rfl

open Classical in
/-- The coordinates in the old tetrahedron of a point of a tetrahedron after the bubble. -/
def bubbleCoord : T.Tet ⊕ Bool → (Fin 4 → ℝ) → Fin 4 → ℝ
  | .inl t => if h : ∃ b, bubbleBase f b = t then lift (bubbleApex f h.choose) else id
  | .inr b => tent (bubbleApex f b)

/-- The old tetrahedron in which a tetrahedron after the bubble lies. -/
def bubbleHome : T.Tet ⊕ Bool → T.Tet
  | .inl t => t
  | .inr b => bubbleBase f b

include hT in
/-- The two tetrahedra at the face are pushed. -/
theorem bubbleCoord_base (b : Bool) :
    bubbleCoord f (.inl (bubbleBase f b)) = lift (bubbleApex f b) := by
  have h : ∃ c, bubbleBase f c = bubbleBase f b := ⟨b, rfl⟩
  simp only [bubbleCoord, dif_pos h, bubbleBase_injective hT f h.choose_spec]

/-- The other tetrahedra stay. -/
theorem bubbleCoord_other {t : T.Tet} (h : ∀ b, bubbleBase f b ≠ t) :
    bubbleCoord f (.inl t) = id :=
  dif_neg fun ⟨b, hb⟩ => h b hb

/-- The coordinates lie in the tetrahedron. -/
theorem bubbleCoord_mem {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) (u : T.Tet ⊕ Bool) :
    bubbleCoord f u x ∈ stdSimplex ℝ (Fin 4) := by
  rcases u with t | b
  · simp only [bubbleCoord]
    split_ifs
    exacts [lift_mem hx _, hx]
  · exact tent_mem hx _

/-- The coordinates are continuous. -/
theorem continuous_bubbleCoord (u : T.Tet ⊕ Bool) : Continuous (bubbleCoord f u) := by
  rcases u with t | b
  · simp only [bubbleCoord]
    split_ifs
    exacts [continuous_lift _, continuous_id]
  · exact continuous_tent _

/-- Different points of a tetrahedron have different coordinates. -/
theorem bubbleCoord_injective (u : T.Tet ⊕ Bool) : Function.Injective (bubbleCoord f u) := by
  rcases u with t | b
  · simp only [bubbleCoord]
    split_ifs
    exacts [lift_injective _, Function.injective_id]
  · exact tent_injective _

include hT in
/-- Nothing moves on the sides outside the face. -/
theorem bubbleCoord_eq_self {t : T.Tet} {o : Fin 4} (h : ∀ b, (t, o) ≠ T.side (f, b))
    {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) (ho : x o = 0) :
    bubbleCoord f (.inl t) x = x := by
  by_cases hb : ∃ b, bubbleBase f b = t
  · obtain ⟨b, rfl⟩ := hb
    rw [bubbleCoord_base hT]
    exact lift_eq_self hx (fun he => h b (Prod.ext rfl he)) ho
  · rw [bubbleCoord_other f fun b hb' => hb ⟨b, hb'⟩]
    rfl

/-- The map of a tetrahedron after the bubble. -/
def bubbleTetMap (u : T.Tet ⊕ Bool) (x : stdSimplex ℝ (Fin 4)) : M :=
  tetMap hT (bubbleHome f u) ⟨bubbleCoord f u x.1, bubbleCoord_mem f x.2 u⟩

/-- The point after the bubble with given coordinates. -/
abbrev bubblePoint (u : T.Tet ⊕ Bool) (x : stdSimplex ℝ (Fin 4)) :
    GluedSpace (bubbleSideEquiv f) (bubblePerm f) fun _ _ => False :=
  gluedMk (bubbleSideEquiv f) (bubblePerm f) u x

/-- A pushed side is glued to the new tetrahedron in its tent. -/
theorem bubblePoint_outer (b : Bool) (x : stdSimplex ℝ (Fin 4))
    (hx : (x : Fin 4 → ℝ) (bubbleApex f b) = 0) :
    bubblePoint f (.inr b) x = bubblePoint f (.inl (bubbleBase f b)) x :=
  gluedMk_perm (bubbleSideEquiv f) (bubblePerm f) (.inr (.inl b)) hx rfl

open Classical in
/-- The point after the bubble at given coordinates in one of the two tetrahedra at the face. -/
def bubblePullAt (b : Bool) (y : stdSimplex ℝ (Fin 4)) :
    GluedSpace (bubbleSideEquiv f) (bubblePerm f) fun _ _ => False :=
  if hy : (y : Fin 4 → ℝ) (bubbleApex f b) ≤ offMin (bubbleApex f b) y then
    bubblePoint f (.inr b) ⟨_, untent_mem y.2 hy⟩
  else bubblePoint f (.inl (bubbleBase f b)) ⟨_, unlift_mem y.2 (le_of_not_ge hy)⟩

open Classical in
/-- The point after the bubble at given coordinates in an old tetrahedron. -/
def bubblePull (t : T.Tet) (y : stdSimplex ℝ (Fin 4)) :
    GluedSpace (bubbleSideEquiv f) (bubblePerm f) fun _ _ => False :=
  if h : ∃ b, bubbleBase f b = t then bubblePullAt f h.choose y else bubblePoint f (.inl t) y

include hT in
/-- Inside a tent the point lies in the new tetrahedron. -/
theorem bubblePull_tent (b : Bool) (y : stdSimplex ℝ (Fin 4))
    (hy : (y : Fin 4 → ℝ) (bubbleApex f b) ≤ offMin (bubbleApex f b) y) :
    bubblePull f (bubbleBase f b) y = bubblePoint f (.inr b) ⟨_, untent_mem y.2 hy⟩ := by
  have h : ∃ c, bubbleBase f c = bubbleBase f b := ⟨b, rfl⟩
  rw [bubblePull, dif_pos h, bubbleBase_injective hT f h.choose_spec, bubblePullAt, dif_pos hy]

include hT in
/-- Outside the tent the point lies in the pushed tetrahedron. -/
theorem bubblePull_outside (b : Bool) (y : stdSimplex ℝ (Fin 4))
    (hy : ¬(y : Fin 4 → ℝ) (bubbleApex f b) ≤ offMin (bubbleApex f b) y) :
    bubblePull f (bubbleBase f b) y =
      bubblePoint f (.inl (bubbleBase f b)) ⟨_, unlift_mem y.2 (le_of_not_ge hy)⟩ := by
  have h : ∃ c, bubbleBase f c = bubbleBase f b := ⟨b, rfl⟩
  rw [bubblePull, dif_pos h, bubbleBase_injective hT f h.choose_spec, bubblePullAt, dif_neg hy]

include hT in
/-- On the sides outside the face the point keeps its coordinates. -/
theorem bubblePull_eq_self {t : T.Tet} {o : Fin 4} (h : ∀ b, (t, o) ≠ T.side (f, b))
    (y : stdSimplex ℝ (Fin 4)) (ho : (y : Fin 4 → ℝ) o = 0) :
    bubblePull f t y = bubblePoint f (.inl t) y := by
  by_cases hb : ∃ b, bubbleBase f b = t
  · obtain ⟨b, rfl⟩ := hb
    have hm : offMin (bubbleApex f b) y.1 = 0 :=
      offMin_eq_zero y.2 (fun he => h b (Prod.ext rfl he)) ho
    by_cases hy : (y : Fin 4 → ℝ) (bubbleApex f b) ≤ offMin (bubbleApex f b) y
    · have ha : y.1 (bubbleApex f b) = 0 := le_antisymm (hy.trans_eq hm) (y.2.1 _)
      rw [bubblePull_tent hT f b y hy, ← bubblePoint_outer f b y ha]
      exact congrArg (bubblePoint f _) (Subtype.ext (by simp [untent, hm, ha]))
    · rw [bubblePull_outside hT f b y hy]
      exact congrArg (bubblePoint f _) (Subtype.ext (by simp [unlift, hm]))
  · exact dif_neg hb

/-- No side of another face is a side of the face of the bubble. -/
theorem ne_bubble_side {g : T.Face} (hg : g ≠ f) (c b : Bool) :
    ((T.side (g, c)).1, (T.side (g, c)).2) ≠ T.side (f, b) :=
  fun h => hg (congrArg Prod.fst (T.side.injective h))

include hT in
/-- The point after the bubble respects the old gluing. -/
theorem bubblePull_glue (g : T.Face) (x y : stdSimplex ℝ (Fin 4))
    (hx : (x : Fin 4 → ℝ) (T.side (g, false)).2 = 0) (hy : (y : Fin 4 → ℝ) = x ∘ (T.perm g).symm) :
    bubblePull f (T.side (g, false)).1 x = bubblePull f (T.side (g, true)).1 y := by
  have hy0 : (y : Fin 4 → ℝ) (T.side (g, true)).2 = 0 := by
    rw [hy, Function.comp_apply, ← T.perm_apex g, Equiv.symm_apply_apply, hx]
  rcases eq_or_ne g f with rfl | hg
  · have h1 : (x : Fin 4 → ℝ) (bubbleApex g false) ≤ offMin (bubbleApex g false) x :=
      hx.trans_le (offMin_nonneg x.2 _)
    have h2 : (y : Fin 4 → ℝ) (bubbleApex g true) ≤ offMin (bubbleApex g true) y :=
      hy0.trans_le (offMin_nonneg y.2 _)
    rw [bubblePull_tent hT g false x h1, bubblePull_tent hT g true y h2]
    obtain ⟨o, ho, ho'⟩ := exists_offMin_eq (bubbleApex g false) x.1
    refine (gluedMk_perm (bubbleSideEquiv g) (bubblePerm g) (.inr (.inr ⟨o, ho⟩)) ?_ ?_).symm
    · show untent (bubbleApex g false) x.1 o = 0
      simp only [untent, shift_of_ne ho, ho']
      rw [show x.1 (bubbleApex g false) = 0 from hx]
      ring
    · show untent (bubbleApex g true) y.1 = untent (bubbleApex g false) x.1 ∘ (T.perm g).symm
      rw [← untent_comp_perm, T.perm_apex]
      exact congrArg _ hy
  · rw [bubblePull_eq_self hT f (ne_bubble_side f hg false) x hx,
      bubblePull_eq_self hT f (ne_bubble_side f hg true) y hy0]
    exact (gluedMk_perm (bubbleSideEquiv f) (bubblePerm f) (.inl ⟨g, hg⟩) hx hy).symm

include hT in
/-- The point of the old coordinates of a point after the bubble is that point. -/
theorem bubblePull_coord (u : T.Tet ⊕ Bool) (x : stdSimplex ℝ (Fin 4)) :
    bubblePull f (bubbleHome f u) ⟨_, bubbleCoord_mem f x.2 u⟩ = bubblePoint f u x := by
  rcases u with t | b
  · show bubblePull f t _ = _
    by_cases hb : ∃ b, bubbleBase f b = t
    · obtain ⟨b, rfl⟩ := hb
      set a := bubbleApex f b
      have he := bubbleCoord_base hT f b
      obtain ⟨h1, h2⟩ := offMin_lift_le a x.1
      by_cases hy : bubbleCoord f (.inl (bubbleBase f b)) x.1 a ≤
          offMin a (bubbleCoord f (.inl (bubbleBase f b)) x.1)
      · rw [bubblePull_tent hT f b _ hy]
        have ha : x.1 a = 0 := by
          rw [he, h1, h2] at hy
          exact le_antisymm (by linarith) (x.2.1 a)
        rw [← bubblePoint_outer f b x ha]
        refine congrArg (bubblePoint f _) (Subtype.ext ?_)
        show untent a (bubbleCoord f (Sum.inl (bubbleBase f b)) x.1) = x.1
        rw [he, ← tent_eq_lift ha, untent_tent]
      · rw [bubblePull_outside hT f b _ hy]
        refine congrArg (bubblePoint f _) (Subtype.ext ?_)
        show unlift a (bubbleCoord f (Sum.inl (bubbleBase f b)) x.1) = x.1
        rw [he, unlift_lift]
    · unfold bubblePull
      rw [dif_neg hb]
      refine congrArg (bubblePoint f _) (Subtype.ext ?_)
      show bubbleCoord f (.inl t) x.1 = x.1
      rw [bubbleCoord_other f fun b hb' => hb ⟨b, hb'⟩]
      rfl
  · show bubblePull f (bubbleBase f b) _ = _
    have hy : tent (bubbleApex f b) x.1 (bubbleApex f b) ≤
        offMin (bubbleApex f b) (tent (bubbleApex f b) x.1) := by
      obtain ⟨h1, h2⟩ := le_offMin_tent (bubbleApex f b) x.1
      linarith [x.2.1 (bubbleApex f b)]
    rw [bubblePull_tent hT f b _ hy]
    exact congrArg (bubblePoint f _) (Subtype.ext (untent_tent _ _))

variable [T2Space M]

/-- The triangulation of the same space with a bubble at the face. -/
@[reducible]
def bubbleTri : GluedTetrahedra M :=
  letI : Fintype (BubbleFace f) := Fintype.ofFinite _
  gluedOfMaps (bubbleSideEquiv f) (bubblePerm f) (bubblePerm_apex f) (bubbleTetMap hT f)
    (fun u => (continuous_tetMap hT _).comp
      (((continuous_bubbleCoord f u).comp continuous_subtype_val).subtype_mk _))
    (fun g x y hx hy => by
      have hy0 : (y : Fin 4 → ℝ) (bubbleSideEquiv f (g, true)).2 = 0 := by
        rw [hy, Function.comp_apply, ← bubblePerm_apex f g, Equiv.symm_apply_apply, hx]
      rcases g with g | b | o
      · refine (tetMap_perm hT g.1 ?_ ?_).symm
        · show bubbleCoord f (Sum.inl (T.side (g.1, false)).1) x.1 (T.side (g.1, false)).2 = 0
          rw [bubbleCoord_eq_self hT f (ne_bubble_side f g.2 false) x.2 hx]
          exact hx
        · show bubbleCoord f (Sum.inl (T.side (g.1, true)).1) y.1 =
            bubbleCoord f (Sum.inl (T.side (g.1, false)).1) x.1 ∘ (T.perm g.1).symm
          rw [bubbleCoord_eq_self hT f (ne_bubble_side f g.2 false) x.2 hx,
            bubbleCoord_eq_self hT f (ne_bubble_side f g.2 true) y.2 hy0]
          exact hy
      · refine congrArg (tetMap hT (bubbleBase f b)) (Subtype.ext ?_)
        show bubbleCoord f (.inl (bubbleBase f b)) x.1 = tent (bubbleApex f b) y.1
        rw [bubbleCoord_base hT, show y.1 = x.1 from hy, tent_eq_lift]
        exact hx
      · refine (tetMap_perm hT f ?_ ?_).symm
        · exact tent_apply_self x.2 o.2 hx
        · show tent (bubbleApex f true) y.1 = tent (bubbleApex f false) x.1 ∘ (T.perm f).symm
          rw [← tent_comp_perm, T.perm_apex]
          exact congrArg _ hy)
    (fun p => by
      obtain ⟨t, y, rfl⟩ := exists_tetMap_eq hT p
      by_cases hb : ∃ b, bubbleBase f b = t
      · obtain ⟨b, rfl⟩ := hb
        by_cases hy : (y : Fin 4 → ℝ) (bubbleApex f b) ≤ offMin (bubbleApex f b) y
        · exact ⟨.inr b, ⟨_, untent_mem y.2 hy⟩,
            congrArg (tetMap hT _) (Subtype.ext (tent_untent _ _))⟩
        · refine ⟨.inl (bubbleBase f b), ⟨_, unlift_mem y.2 (le_of_not_ge hy)⟩,
            congrArg (tetMap hT _) (Subtype.ext ?_)⟩
          show bubbleCoord f (Sum.inl (bubbleBase f b)) (unlift (bubbleApex f b) y.1) = y.1
          rw [bubbleCoord_base hT, lift_unlift]
      · refine ⟨.inl t, y, congrArg (tetMap hT _) (Subtype.ext ?_)⟩
        show bubbleCoord f (Sum.inl t) y.1 = y.1
        rw [bubbleCoord_other f fun b hb' => hb ⟨b, hb'⟩]
        rfl)
    (fun u v x y h => by
      show bubblePoint f u x = bubblePoint f v y
      rw [← bubblePull_coord hT f u x, ← bubblePull_coord hT f v y,
        ← descend_tetMap hT (bubblePull_glue hT f) (bubbleHome f u) _,
        ← descend_tetMap hT (bubblePull_glue hT f) (bubbleHome f v) _]
      exact congrArg _ h)

/-- The maps of the tetrahedra after the bubble. -/
theorem bubbleTri_tetrahedronMap (u : (bubbleTri hT f).Tet)
    (x : TuraevViro.truncatedTetrahedron ((bubbleTri hT f).ideal u)) :
    (bubbleTri hT f).tetrahedronMap u x = bubbleTetMap hT f u ⟨x.1, x.2.1⟩ :=
  rfl

/-- With the bubble the triangulation is quasi-regular. -/
theorem isQuasiRegular_bubbleTri : (bubbleTri hT f).IsQuasiRegular :=
  ⟨fun _ _ h => h, fun u _ _ h => Subtype.ext (bubbleCoord_injective f u
    (congrArg Subtype.val (tetMap_injective hT _ h)))⟩

/-- The gluing after the bubble at each side of a face. -/
theorem bubbleTri_neighbourSide (g : BubbleFace f) (c : Bool) :
    (bubbleTri hT f).neighbourSide (bubbleSideFun f (g, c)).1 (bubbleSideFun f (g, c)).2 =
        bubbleSideFun f (g, !c) ∧
      (bubbleTri hT f).gluingPerm (bubbleSideFun f (g, c)).1 (bubbleSideFun f (g, c)).2 =
        if c then (bubblePerm f g).symm else bubblePerm f g := by
  cases c
  · exact ⟨neighbourSide_side_false (bubbleTri hT f) g,
      (gluingPerm_side_false (bubbleTri hT f) g).trans (if_neg Bool.false_ne_true).symm⟩
  · exact ⟨neighbourSide_side_true (bubbleTri hT f) g,
      (gluingPerm_side_true (bubbleTri hT f) g).trans (if_pos rfl).symm⟩

/-- The old tetrahedra are those that are not new. -/
def bubbleKeep (b₀ : Bool) :
    T.Tet ≃ {u : T.Tet ⊕ Bool // u ∉ Set.range ![Sum.inr b₀, Sum.inr (!b₀)]} where
  toFun t := ⟨.inl t, fun ⟨i, hi⟩ => by fin_cases i <;> simp at hi⟩
  invFun
    | ⟨.inl t, _⟩ => t
    | ⟨.inr b, h⟩ => absurd (by cases b <;> cases b₀ <;> simp) h
  left_inv _ := rfl
  right_inv := by
    rintro ⟨t | b, h⟩
    · rfl
    · exact absurd (by cases b <;> cases b₀ <;> simp) h

/-- The bubble move to the triangulation with the bubble, from a chosen side of the face and with
chosen names of its vertices. -/
def bubbleMove (b₀ : Bool) (g : Equiv.Perm (Fin 4)) (hg : g 3 = bubbleApex f b₀) :
    BubbleMove T (bubbleTri hT f) where
  pillow := ![Sum.inr b₀, Sum.inr (!b₀)]
  pillow_injective i j h := by fin_cases i <;> fin_cases j <;> simp_all
  keep := bubbleKeep b₀
  label := ![g, T.gluingPerm (bubbleBase f b₀) (bubbleApex f b₀) * g]
  outerSide := T.side (f, b₀)
  outerMap := g
  outerMap_apex := hg
  glue_inner o ho := by
    have hne : g o ≠ bubbleApex f b₀ := fun h => ho (g.injective (h.trans hg.symm))
    cases b₀
    · obtain ⟨h1, h2⟩ := bubbleTri_neighbourSide hT f (.inr (.inr ⟨g o, hne⟩)) false
      simpa [bubbleSideFun, bubblePerm, bubbleBase, bubbleApex, gluingPerm_side_false,
        mul_assoc] using And.intro h1 h2
    · have hne' : (T.perm f).symm (g o) ≠ bubbleApex f false := fun h => hne (by
        rw [Equiv.symm_apply_eq] at h
        exact h.trans (T.perm_apex f))
      obtain ⟨h1, h2⟩ := bubbleTri_neighbourSide hT f (.inr (.inr ⟨_, hne'⟩)) true
      simpa [bubbleSideFun, bubblePerm, bubbleBase, bubbleApex, gluingPerm_side_true,
        mul_assoc] using And.intro h1 h2
  glue_first := by
    obtain ⟨h1, h2⟩ := bubbleTri_neighbourSide hT f (.inr (.inl b₀)) false
    refine ⟨?_, ?_⟩
    · refine h1.trans ?_
      simp [bubbleSideFun, hg]
    · refine h2.trans ?_
      simp [bubblePerm]
  glue_second := by
    obtain ⟨h1, h2⟩ := bubbleTri_neighbourSide hT f (.inr (.inl !b₀)) false
    have hn : T.neighbourSide (bubbleBase f b₀) (bubbleApex f b₀) = T.side (f, !b₀) := by
      cases b₀
      · exact neighbourSide_side_false T f
      · exact neighbourSide_side_true T f
    refine ⟨?_, ?_⟩
    · rw [hn]
      refine h1.trans (Prod.ext rfl ?_)
      show bubbleApex f (!b₀) = T.gluingPerm (bubbleBase f b₀) (bubbleApex f b₀) (g 3)
      rw [hg, gluingPerm_apply_self, hn]
    · rw [hn]
      refine h2.trans ?_
      simp [bubblePerm, bubbleBase, bubbleApex, mul_assoc]
  glue_keep t a h h' := by
    obtain ⟨⟨f', c⟩, hf⟩ := T.side.surjective (t, a)
    have hne : f' ≠ f := by
      rintro rfl
      rcases Bool.eq_or_eq_not c b₀ with rfl | rfl
      · exact h hf.symm
      · refine h' (hf.symm.trans ?_)
        cases b₀
        · exact (neighbourSide_side_false T f').symm
        · exact (neighbourSide_side_true T f').symm
    obtain ⟨h1, h2⟩ := bubbleTri_neighbourSide hT f (.inl ⟨f', hne⟩) c
    obtain ⟨rfl, rfl⟩ : (T.side (f', c)).1 = t ∧ (T.side (f', c)).2 = a := by simp [hf]
    cases c
    · rw [neighbourSide_side_false, gluingPerm_side_false]
      exact ⟨h1, h2⟩
    · rw [neighbourSide_side_true, gluingPerm_side_true]
      exact ⟨h1, h2⟩
  ideal_keep t a := iff_of_false (fun h => h) (hT.1 t a)
  ideal_centre h := h

end SpineCalculus

end
