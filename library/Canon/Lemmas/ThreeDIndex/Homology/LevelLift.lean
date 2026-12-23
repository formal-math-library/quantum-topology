/-
Level lifts of curves to cyclic covers of dart surfaces.
-/
import Canon.Lemmas.ThreeDIndex.Homology.DartSurface
import Canon.Lemmas.ThreeDIndex.Homology.LevelSelect
import Mathlib.Data.List.GetD
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Lifting curves at one level

Curves on a dart surface give it a height that changes by one across every crossing, hence cyclic
covers.  A system of curves that fits the same height lifts at one level of the cover, every arc
exactly once, and linked arcs have adjacent pieces on corresponding sides.  So a component whose
flux is no combination of vertex links gives the cycles wanted for the count of regions in the
cover.
-/

noncomputable section

open Finset

namespace TuraevViro.DartSurface

open LevelSelect

variable {D Δ V : Type*} {K : DartSurface D Δ V}

/-- The crossings with the side of a dart of arcs listed at the corners. -/
def sideList (K : DartSurface D Δ V) {α : Type*} (flip : α → α) (L : D → List α) (s : D) :
    List α :=
  L (K.next s) ++ (L (K.next (K.next s))).reverse.map flip

/-- Reversing an arc with a weight. -/
def negItem (a : Bool × ℤ) : Bool × ℤ :=
  (!a.1, -a.2)

/-- Curves on a dart surface: the directions of the arcs at every corner, fitting along the glued
sides. -/
structure Curves (K : DartSurface D Δ V) where
  /-- The directions of the arcs at a corner, from the corner outwards. -/
  arcs : D → List Bool
  /-- Glued sides are crossed alike. -/
  arcs_glue : ∀ s, K.sideList not arcs (K.glue s) = (K.sideList not arcs s).reverse.map not

namespace Curves

/-- The signed number of arcs at a corner. -/
def turn (A : K.Curves) (s : D) : ℤ :=
  descent id (A.arcs s)

/-- The descent along a side. -/
theorem descent_sideList {α : Type*} (dir : α → Bool) (flip : α → α)
    (hflip : ∀ a, dir (flip a) = !dir a) (L : D → List α) (s : D) :
    descent dir (K.sideList flip L s) =
      descent dir (L (K.next s)) - descent dir (L (K.next (K.next s))) := by
  rw [sideList, descent_append, descent_reverse dir flip hflip]
  ring

/-- The flux out of one side is the flux into the other. -/
theorem turn_glue (A : K.Curves) (s : D) :
    A.turn (K.next (K.glue s)) - A.turn (K.next (K.next (K.glue s))) =
      -(A.turn (K.next s) - A.turn (K.next (K.next s))) := by
  simp only [turn, ← descent_sideList (K := K) id not (fun _ => rfl)]
  rw [A.arcs_glue, descent_reverse id not fun _ => rfl]

/-- The difference of the heights of the triangles at the two sides of a dart. -/
def height (A : K.Curves) (s : D) : ℤ :=
  A.turn (K.next s) - A.turn (K.next (K.next (K.glue s)))

/-- The height changes back across the glued side. -/
theorem height_glue (A : K.Curves) (s : D) : A.height (K.glue s) = -A.height s := by
  have := A.turn_glue s
  simp only [height, K.glue_glue]
  omega

/-- The numbers of arcs. -/
def counts (A : K.Curves) : K.ArcCounts where
  len s := (A.arcs s).length
  len_glue s := by
    have := congrArg List.length (A.arcs_glue s)
    simp [sideList] at this
    omega

/-- A side has as many crossings as its list is long. -/
theorem length_sideList (A : K.Curves) (s : D) :
    (K.sideList not A.arcs s).length = A.counts.sideLen s := by
  simp [sideList, ArcCounts.sideLen, counts]

/-- The cyclic cover with the heights of the curves. -/
def cover (A : K.Curves) (N : ℕ) : DartSurface (D × ZMod N) (Δ × ZMod N) (V × ZMod N) where
  next := K.next.prodCongr (Equiv.refl _)
  glue x := (K.glue x.1, x.2 + (A.height x.1 : ℤ))
  tri x := (K.tri x.1, x.2)
  vert x := (K.vert x.1, x.2 + (A.turn x.1 : ℤ))
  next_three x := Prod.ext (K.next_three _) rfl
  next_ne x h := K.next_ne _ (congrArg Prod.fst h)
  glue_glue x := Prod.ext (K.glue_glue _) (by simp [A.height_glue])
  glue_ne x h := K.glue_ne _ (congrArg Prod.fst h)
  tri_next x := Prod.ext (K.tri_next _) rfl
  tri_surjective := fun ⟨t, n⟩ => by
    obtain ⟨s, rfl⟩ := K.tri_surjective t
    exact ⟨(s, n), rfl⟩
  eq_of_tri_eq := by
    rintro ⟨a, n⟩ ⟨b, n'⟩ h
    obtain ⟨h1, rfl⟩ := Prod.mk.inj h
    rcases K.eq_of_tri_eq a b h1 with rfl | rfl | rfl
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
  vert_glue x := Prod.ext (K.vert_glue _) (by
    show x.2 + (A.height x.1 : ℤ) + (A.turn (K.next (K.next (K.glue x.1))) : ℤ) =
      x.2 + (A.turn (K.next x.1) : ℤ)
    simp [height]
    ring)
  vert_surjective := fun ⟨v, h⟩ => by
    obtain ⟨s, rfl⟩ := K.vert_surjective v
    exact ⟨(s, h - (A.turn s : ℤ)), by simp⟩
  vert_connected := by
    have key : ∀ a b,
        Relation.EqvGen (fun x y => y = K.next (K.next (K.glue (K.next (K.next x))))) a b →
          ∀ n : ZMod N, Relation.EqvGen
            (fun x y : D × ZMod N => y =
              (K.next (K.next (K.glue (K.next (K.next x.1)))),
                x.2 + (A.height (K.next (K.next x.1)) : ℤ)))
            (a, n) (b, n + (A.turn a : ℤ) - (A.turn b : ℤ)) := by
      intro a b h
      induction h with
      | rel a b h =>
        subst h
        intro n
        refine .rel _ _ (Prod.ext rfl ?_)
        simp [height, K.next_three]
        ring
      | refl a => intro n; simpa using Relation.EqvGen.refl (a, n)
      | symm a b _ ih =>
        intro n
        have := (ih (n + (A.turn b : ℤ) - (A.turn a : ℤ))).symm
        simpa [sub_add_cancel, add_sub_cancel_right] using this
      | trans a b c _ _ ih ih' =>
        intro n
        have h2 := ih' (n + (A.turn a : ℤ) - (A.turn b : ℤ))
        rw [sub_add_cancel] at h2
        exact (ih n).trans _ _ _ h2
    rintro ⟨a, n⟩ ⟨b, n'⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have := key a b (K.vert_connected a b h1) n
    rwa [h2, add_sub_cancel_right] at this

end Curves

/-- The offsets `o` of the triangles fit arcs to the height of the curves. -/
def IsShift {α : Type*} (A : K.Curves) (dir : α → Bool) (o : Δ → ℤ) (L : D → List α) : Prop :=
  ∀ s, A.height s = o (K.tri s) + descent dir (L (K.next s)) - o (K.tri (K.glue s)) -
    descent dir (L (K.next (K.next (K.glue s))))

variable {N : ℕ} (A : K.Curves)

/-- The height at a corner, read with the offsets and the arcs. -/
def cornerHeight {α : Type*} (dir : α → Bool) (o : Δ → ℤ) (L : D → List α) (x : D × ZMod N) :
    ZMod N :=
  x.2 + (o (K.tri x.1) : ℤ) + (descent dir (L x.1) : ℤ)

/-- The lift of arcs at the level `m`. -/
def lift {α : Type*} (dir : α → Bool) (o : Δ → ℤ) (m : ZMod N) (L : D → List α) (x : D × ZMod N) :
    List α :=
  select dir m (cornerHeight (K := K) dir o L x) (L x.1)

/-- The crossings of a lifted side are those of the side at the level. -/
theorem sideList_lift {α : Type*} (dir : α → Bool) (flip : α → α)
    (hflip : ∀ a, dir (flip a) = !dir a) (o : Δ → ℤ) (m : ZMod N) (L : D → List α)
    (x : D × ZMod N) :
    (A.cover N).sideList flip (lift (K := K) dir o m L) x =
      select dir m (cornerHeight (K := K) dir o L (K.next x.1, x.2)) (K.sideList flip L x.1) := by
  simp only [sideList]
  rw [select_append, select_reverse dir flip hflip]
  show lift (K := K) dir o m L (K.next x.1, x.2) ++
    (lift (K := K) dir o m L (K.next (K.next x.1), x.2)).reverse.map flip = _
  simp [lift, cornerHeight, K.tri_next]

/-- Lifts of fitting arcs fit. -/
theorem sideList_lift_glue {α : Type*} (dir : α → Bool) (flip : α → α)
    (hflip : ∀ a, dir (flip a) = !dir a) {o : Δ → ℤ} (m : ZMod N) {L : D → List α}
    (ho : IsShift A dir o L)
    (hL : ∀ s, K.sideList flip L (K.glue s) = (K.sideList flip L s).reverse.map flip)
    (x : D × ZMod N) :
    (A.cover N).sideList flip (lift (K := K) dir o m L) ((A.cover N).glue x) =
      ((A.cover N).sideList flip (lift (K := K) dir o m L) x).reverse.map flip := by
  have h := Curves.descent_sideList (K := K) dir flip hflip L (K.glue x.1)
  rw [hL, descent_reverse dir flip hflip, Curves.descent_sideList (K := K) dir flip hflip] at h
  rw [sideList_lift A dir flip hflip, sideList_lift A dir flip hflip]
  show select dir m (cornerHeight (K := K) dir o L (K.next (K.glue x.1), x.2 + (A.height x.1 : ℤ)))
    (K.sideList flip L (K.glue x.1)) = _
  rw [hL, select_reverse dir flip hflip, Curves.descent_sideList (K := K) dir flip hflip]
  congr 3
  simp only [cornerHeight, K.tri_next, ho x.1]
  have h' := congrArg (fun z : ℤ => (z : ZMod N)) h
  push_cast at h' ⊢
  linear_combination -h'

section Component

variable (B : K.Curves)

/-- The arc of a crossing: its corner and its position. -/
def crossingArc (s : D) (j : ℕ) : D × ℕ :=
  if j < (B.arcs (K.next s)).length then (K.next s, j)
  else (K.next (K.next s), B.counts.sideLen s - 1 - j)

/-- Two arcs end at one crossing. -/
def ArcStep (a b : D × ℕ) : Prop :=
  ∃ s j, j < B.counts.sideLen s ∧ crossingArc B s j = a ∧
    crossingArc B (K.glue s) (B.counts.sideLen s - 1 - j) = b

open Classical in
/-- The signs of the arcs on the component of `a`, positive for the direction `ε`. -/
def componentWeight (a : D × ℕ) (ε : Bool) (s : D) (i : ℕ) (b : Bool) : ℤ :=
  if Relation.EqvGen (ArcStep B) a (s, i) then (if b = ε then 1 else -1) else 0

/-- The arcs with their weights on the component of `a`. -/
def weightedArcs (a : D × ℕ) (ε : Bool) (s : D) : List (Bool × ℤ) :=
  (B.arcs s).mapIdx fun i b => (b, componentWeight B a ε s i b)

/-- Forgetting the weights gives the arcs. -/
theorem map_weightedArcs (a : D × ℕ) (ε : Bool) (s : D) :
    (weightedArcs B a ε s).map Prod.fst = B.arcs s := by
  exact List.ext_getElem (by simp [weightedArcs]) (by simp [weightedArcs])

/-- The descent of weighted arcs is the turning. -/
theorem descent_weightedArcs (a : D × ℕ) (ε : Bool) (s : D) :
    descent Prod.fst (weightedArcs B a ε s) = B.turn s := by
  rw [Curves.turn, ← map_weightedArcs B a ε s]
  simp [descent, List.map_map, Function.comp_def]

/-- A crossing has the direction of its arc seen from the triangle and that arc's weight. -/
theorem getElem_sideList_weightedArcs (a : D × ℕ) (ε : Bool) (s : D) (j : ℕ)
    (hj : j < (K.sideList negItem (weightedArcs B a ε) s).length) :
    (K.sideList negItem (weightedArcs B a ε) s)[j] =
      ((K.sideList not B.arcs s)[j]'(by simpa [sideList, weightedArcs] using hj),
        componentWeight B a ε (crossingArc B s j).1 (crossingArc B s j).2
          ((K.sideList not B.arcs s)[j]'(by simpa [sideList, weightedArcs] using hj))) := by
  simp only [sideList, weightedArcs, List.length_append, List.length_map, List.length_reverse,
    List.length_mapIdx] at hj
  simp only [sideList]
  by_cases h : j < (B.arcs (K.next s)).length
  · rw [List.getElem_append_left (by simpa [weightedArcs] using h), List.getElem_append_left h]
    simp [weightedArcs, crossingArc, h]
  · rw [List.getElem_append_right (by simpa [weightedArcs] using not_lt.1 h),
      List.getElem_append_right (not_lt.1 h)]
    simp only [weightedArcs, List.getElem_map, List.getElem_reverse, List.length_mapIdx,
      List.getElem_mapIdx, crossingArc, if_neg h, negItem]
    have e : B.counts.sideLen s - 1 - j =
        (B.arcs (K.next (K.next s))).length - 1 - (j - (B.arcs (K.next s)).length) := by
      simp only [ArcCounts.sideLen, Curves.counts]
      omega
    simp only [e, componentWeight]
    refine Prod.ext rfl ?_
    cases (B.arcs (K.next (K.next s)))[(B.arcs (K.next (K.next s))).length - 1 -
      (j - (B.arcs (K.next s)).length)] <;> cases ε <;> split_ifs <;> simp_all

/-- The weights of a component fit. -/
theorem weightedArcs_glue (a : D × ℕ) (ε : Bool) (s : D) :
    K.sideList negItem (weightedArcs B a ε) (K.glue s) =
      (K.sideList negItem (weightedArcs B a ε) s).reverse.map negItem := by
  have hl : ∀ r, (K.sideList negItem (weightedArcs B a ε) r).length = B.counts.sideLen r :=
    fun r => by simp [sideList, weightedArcs, ArcCounts.sideLen, Curves.counts]
  refine List.ext_getElem (by simp [hl, ArcCounts.sideLen_glue]) fun j hj hj' => ?_
  rw [List.getElem_map, List.getElem_reverse, getElem_sideList_weightedArcs,
    getElem_sideList_weightedArcs]
  simp only [hl, negItem]
  rw [hl] at hj
  have hj0 : j < B.counts.sideLen s := by rwa [ArcCounts.sideLen_glue] at hj
  have he : B.counts.sideLen s - 1 - (B.counts.sideLen s - 1 - j) = j := by omega
  have hb : (K.sideList not B.arcs (K.glue s))[j]'(by rw [B.length_sideList]; exact hj) =
      !(K.sideList not B.arcs s)[B.counts.sideLen s - 1 - j]'(by
        rw [B.length_sideList]; omega) := by
    simp only [List.getElem_of_eq (B.arcs_glue s), List.getElem_map, List.getElem_reverse,
      B.length_sideList]
  have hlink : Relation.EqvGen (ArcStep B) a (crossingArc B (K.glue s) j) ↔
      Relation.EqvGen (ArcStep B) a (crossingArc B s (B.counts.sideLen s - 1 - j)) := by
    have hs : ArcStep B (crossingArc B s (B.counts.sideLen s - 1 - j))
        (crossingArc B (K.glue s) j) := ⟨s, _, by omega, rfl, by rw [he]⟩
    exact ⟨fun h => h.trans _ _ _ (.symm _ _ (.rel _ _ hs)),
      fun h => h.trans _ _ _ (.rel _ _ hs)⟩
  refine Prod.ext hb ?_
  simp only [componentWeight, Prod.mk.eta, hb, hlink]
  cases (K.sideList not B.arcs s)[B.counts.sideLen s - 1 - j]'(by
    rw [B.length_sideList]; omega) <;> cases ε <;> split_ifs <;> simp_all

/-- The signed crossings of a component with a side. -/
def componentFlux (a : D × ℕ) (ε : Bool) (s : D) : ℤ :=
  ((K.sideList negItem (weightedArcs B a ε) s).map Prod.snd).sum

end Component

/-- The flux of the link of a vertex. -/
def linkFlux (K : DartSurface D Δ V) [DecidableEq V] (v : V) (s : D) : ℚ :=
  (if K.vert (K.next s) = v then 1 else 0) - if K.vert (K.next (K.next s)) = v then 1 else 0

section Embedded

variable (B : K.Curves) (o : Δ → ℤ) (m : ZMod N) (U : (A.cover N).Curves)

/-- Where the lift of the arcs of `B` meets a triangle, the curves `U` are that lift. -/
def IsEmbedded : Prop :=
  ∀ x y, (A.cover N).tri y = (A.cover N).tri x →
    lift (K := K) id o m B.arcs x ≠ [] → U.arcs y = lift (K := K) id o m B.arcs y

/-- The copy at which the arc is lifted. -/
def arcCopy (a : D × ℕ) : ZMod N :=
  m + (if (B.arcs a.1).getD a.2 true then 1 else 0) - (o (K.tri a.1) : ℤ) - (B.turn a.1 : ℤ) +
    (descent id ((B.arcs a.1).take a.2) : ℤ)

/-- The position of the lifted arc. -/
def arcPos (a : D × ℕ) : ℕ :=
  selectPos id m (cornerHeight (K := K) id o B.arcs (a.1, arcCopy B o m a)) (B.arcs a.1) a.2

/-- The piece beside a lifted arc, on the left when its direction is `ε`. -/
def arcSide (ε : Bool) (a : D × ℕ) : U.counts.Piece :=
  U.counts.gap (a.1, arcCopy B o m a)
    (arcPos B o m a + if (B.arcs a.1).getD a.2 true = ε then 0 else 1)

variable {A B o m U}

/-- A lifted weighted list forgets to the lifted list. -/
theorem map_lift_weightedArcs (a : D × ℕ) (ε : Bool) (x : D × ZMod N) :
    (lift (K := K) Prod.fst o m (weightedArcs B a ε) x).map Prod.fst =
      lift (K := K) id o m B.arcs x := by
  simp only [lift, cornerHeight, descent_weightedArcs]
  rw [← select_map Prod.fst id Prod.fst (fun _ => rfl), map_weightedArcs]
  rfl

variable (hU : IsEmbedded A B o m U) (ho : IsShift A id o B.arcs)

include hU in
/-- Where a lifted side is crossed, the side in `U` has the same crossings. -/
theorem sideLen_eq_of_ne_nil {x : D × ZMod N}
    (h : select id m (cornerHeight (K := K) id o B.arcs (K.next x.1, x.2))
      (K.sideList not B.arcs x.1) ≠ []) :
    U.arcs ((A.cover N).next x) = lift (K := K) id o m B.arcs (K.next x.1, x.2) ∧
    U.arcs ((A.cover N).next ((A.cover N).next x)) =
      lift (K := K) id o m B.arcs (K.next (K.next x.1), x.2) ∧
    U.counts.sideLen x = (select id m (cornerHeight (K := K) id o B.arcs (K.next x.1, x.2))
      (K.sideList not B.arcs x.1)).length := by
  rw [← sideList_lift A id not (fun _ => rfl)] at h ⊢
  obtain ⟨z, hz, hne⟩ : ∃ z, (A.cover N).tri z = (A.cover N).tri x ∧
      lift (K := K) id o m B.arcs z ≠ [] := by
    by_contra! hall
    refine h ?_
    simp only [sideList]
    rw [hall _ ((A.cover N).tri_next x),
      hall _ (((A.cover N).tri_next _).trans ((A.cover N).tri_next x))]
    rfl
  have e1 := hU z ((A.cover N).next x) (((A.cover N).tri_next x).trans hz.symm) hne
  have e2 := hU z ((A.cover N).next ((A.cover N).next x))
    ((((A.cover N).tri_next _).trans ((A.cover N).tri_next x)).trans hz.symm) hne
  refine ⟨e1, e2, ?_⟩
  simp [sideList, ArcCounts.sideLen, Curves.counts, e1, e2]

include hU in
/-- The piece beside a lifted crossing is the piece beside its arc. -/
theorem pieceAt_eq_arcSide (ε : Bool) {x : D × ZMod N} {j : ℕ}
    (hj : j < (K.sideList not B.arcs x.1).length)
    (hc : Crosses m (cornerHeight (K := K) id o B.arcs (K.next x.1, x.2) -
      (descent id ((K.sideList not B.arcs x.1).take j) : ℤ)) (K.sideList not B.arcs x.1)[j]) :
    U.counts.pieceAt x
        (selectPos id m (cornerHeight (K := K) id o B.arcs (K.next x.1, x.2))
          (K.sideList not B.arcs x.1) j +
          if (K.sideList not B.arcs x.1)[j] = ε then 0 else 1) =
      arcSide A B o m U ε (crossingArc B x.1 j) := by
  obtain ⟨s, n⟩ := x
  have hsel := getElem?_selectPos id hj (h := cornerHeight (K := K) id o B.arcs (K.next s, n)) hc
  have hlt := (List.getElem?_eq_some_iff.1 hsel).1
  obtain ⟨e1, e2, e3⟩ := sideLen_eq_of_ne_nil hU (x := (s, n))
    (fun h => by simp [h] at hlt)
  simp only at e1 e2 e3 hc hsel hlt hj ⊢
  by_cases h : j < (B.arcs (K.next s)).length
  · have hget : (K.sideList not B.arcs s)[j] = (B.arcs (K.next s))[j] := by
      simp [sideList, List.getElem_append_left h]
    have htake : (K.sideList not B.arcs s).take j = (B.arcs (K.next s)).take j := by
      rw [sideList, List.take_append_of_le_length h.le]
    have hpos : selectPos id m (cornerHeight (K := K) id o B.arcs (K.next s, n))
        (K.sideList not B.arcs s) j =
        selectPos id m (cornerHeight (K := K) id o B.arcs (K.next s, n)) (B.arcs (K.next s)) j := by
      rw [selectPos, selectPos, htake]
    rw [hget, htake] at hc
    have hcopy : arcCopy B o m (K.next s, j) = n := by
      have hc' : n + (o (K.tri (K.next s)) : ℤ) + (B.turn (K.next s) : ℤ) -
          (descent id ((B.arcs (K.next s)).take j) : ℤ) =
            m + if (B.arcs (K.next s))[j] then 1 else 0 := hc
      simp only [arcCopy, List.getD_eq_getElem _ _ h]
      linear_combination -hc'
    have hlt' := (List.getElem?_eq_some_iff.1 (getElem?_selectPos id h hc)).1
    have hlen : U.counts.len ((A.cover N).next (s, n)) =
        (lift (K := K) id o m B.arcs (K.next s, n)).length := congrArg List.length e1
    rw [crossingArc, if_pos h, arcSide, arcPos, hcopy, hget, hpos, List.getD_eq_getElem _ _ h,
      U.counts.pieceAt_of_le (by
        rw [hlen]
        show _ ≤ (select id m (cornerHeight (K := K) id o B.arcs (K.next s, n))
          (B.arcs (K.next s))).length
        split_ifs <;> omega)]
    rfl
  · set i := (B.arcs (K.next (K.next s))).length - 1 - (j - (B.arcs (K.next s)).length) with hi
    have hjl : j < (B.arcs (K.next s)).length + (B.arcs (K.next (K.next s))).length := by
      simpa [sideList] using hj
    have hil : i < (B.arcs (K.next (K.next s))).length := by omega
    have harc : crossingArc B s j = (K.next (K.next s), i) := by
      rw [crossingArc, if_neg h]
      simp only [ArcCounts.sideLen, Curves.counts]
      congr 1
      omega
    have hget : (K.sideList not B.arcs s)[j] = !(B.arcs (K.next (K.next s)))[i] := by
      simp only [sideList]
      rw [List.getElem_append_right (not_lt.1 h)]
      simp [hi]
    have hji : j = (B.arcs (K.next s)).length +
        ((B.arcs (K.next (K.next s))).length - 1 - i) := by omega
    have htake : (K.sideList not B.arcs s).take j = B.arcs (K.next s) ++
        ((B.arcs (K.next (K.next s))).reverse.map not).take
          ((B.arcs (K.next (K.next s))).length - 1 - i) := by
      rw [sideList, hji, List.take_append, List.take_of_length_le (by omega)]
      simp
    have hh : cornerHeight (K := K) id o B.arcs (K.next s, n) -
          (descent id (B.arcs (K.next s)) : ℤ) +
          (descent id (B.arcs (K.next (K.next s))) : ℤ) =
        cornerHeight (K := K) id o B.arcs (K.next (K.next s), n) := by
      simp [cornerHeight, K.tri_next]
    rw [hget, htake, descent_append, Int.cast_add, ← sub_sub] at hc
    have hc' := (crosses_reverse id not (fun _ => rfl) hil).1 hc
    have hrev := selectPos_reverse id not (fun _ => rfl) hil hc'
    rw [hh] at hc' hrev
    have hcopy : arcCopy B o m (K.next (K.next s), i) = n := by
      have hc'' : n + (o (K.tri (K.next (K.next s))) : ℤ) + (B.turn (K.next (K.next s)) : ℤ) -
          (descent id ((B.arcs (K.next (K.next s))).take i) : ℤ) =
            m + if (B.arcs (K.next (K.next s)))[i] then 1 else 0 := hc'
      simp only [arcCopy, List.getD_eq_getElem _ _ hil]
      linear_combination -hc''
    have hlen1 : U.counts.len ((A.cover N).next (s, n)) =
        (lift (K := K) id o m B.arcs (K.next s, n)).length := congrArg List.length e1
    have hlen2 : U.counts.len ((A.cover N).next ((A.cover N).next (s, n))) =
        (lift (K := K) id o m B.arcs (K.next (K.next s), n)).length := congrArg List.length e2
    have hpos : selectPos id m (cornerHeight (K := K) id o B.arcs (K.next s, n))
        (K.sideList not B.arcs s) j =
        (lift (K := K) id o m B.arcs (K.next s, n)).length +
          selectPos id m (cornerHeight (K := K) id o B.arcs (K.next s, n) -
            (descent id (B.arcs (K.next s)) : ℤ))
            ((B.arcs (K.next (K.next s))).reverse.map not)
            ((B.arcs (K.next (K.next s))).length - 1 - i) := by
      rw [selectPos, htake, select_append, List.length_append]
      rfl
    rw [harc, arcSide, arcPos, hcopy, hget, hpos, List.getD_eq_getElem _ _ hil,
      U.counts.pieceAt_of_ge (by rw [hlen1]; omega)]
    change U.counts.gap (K.next (K.next s), n) _ = _
    congr 1
    simp only [ArcCounts.sideLen, hlen1, hlen2]
    simp only [lift] at hrev ⊢
    simp only [List.map_reverse] at hrev ⊢
    cases (B.arcs (K.next (K.next s)))[i] <;> cases ε <;> simp <;> omega

include hU ho in
/-- Linked arcs have adjacent pieces on corresponding sides. -/
theorem adj_arcSide (ε : Bool) {a b : D × ℕ} (hab : ArcStep B a b) :
    U.counts.Adj (arcSide A B o m U ε a) (arcSide A B o m U ε b) := by
  obtain ⟨s, j, hj, rfl, rfl⟩ := hab
  have hjl : j < (K.sideList not B.arcs s).length := by rwa [B.length_sideList]
  set n : ZMod N := m + (if (K.sideList not B.arcs s)[j] then 1 else 0) -
    (o (K.tri (K.next s)) : ℤ) - (descent id (B.arcs (K.next s)) : ℤ) +
      (descent id ((K.sideList not B.arcs s).take j) : ℤ) with hn
  have hc : Crosses m (cornerHeight (K := K) id o B.arcs (K.next s, n) -
      (descent id ((K.sideList not B.arcs s).take j) : ℤ)) (K.sideList not B.arcs s)[j] := by
    simp only [Crosses, cornerHeight, hn]
    ring
  set k := selectPos id m (cornerHeight (K := K) id o B.arcs (K.next s, n))
      (K.sideList not B.arcs s) j +
    if (K.sideList not B.arcs s)[j] = ε then 0 else 1
  have hsel := getElem?_selectPos id hjl hc
  have hlt := (List.getElem?_eq_some_iff.1 hsel).1
  obtain ⟨-, -, e3⟩ := sideLen_eq_of_ne_nil hU (x := (s, n)) (fun h => by simp [h] at hlt)
  simp only at e3
  have hk : k ≤ U.counts.sideLen (s, n) := by
    rw [e3]
    simp only [k]
    split_ifs <;> omega
  refine ⟨⟨(s, n), ⟨k, by omega⟩⟩, pieceAt_eq_arcSide hU ε (x := (s, n)) hjl hc, ?_⟩
  show U.counts.pieceAt (K.glue s, n + (A.height s : ZMod N)) (U.counts.sideLen (s, n) - k) = _
  have hfit := B.arcs_glue s
  have hlen : (K.sideList not B.arcs (K.glue s)).length = (K.sideList not B.arcs s).length := by
    simp [hfit]
  have hj' : B.counts.sideLen s - 1 - j < (K.sideList not B.arcs (K.glue s)).length := by
    rw [hlen, B.length_sideList]; omega
  have hget : (K.sideList not B.arcs (K.glue s))[B.counts.sideLen s - 1 - j] =
      !(K.sideList not B.arcs s)[j] := by
    simp only [List.getElem_of_eq hfit, List.getElem_map, List.getElem_reverse, B.length_sideList]
    congr 2
    omega
  have hh : cornerHeight (K := K) id o B.arcs (K.next (K.glue s), n + (A.height s : ZMod N)) +
      (descent id (K.sideList not B.arcs s) : ℤ) =
        cornerHeight (K := K) id o B.arcs (K.next s, n) := by
    have h' := Curves.descent_sideList (K := K) id not (fun _ => rfl) B.arcs (K.glue s)
    rw [hfit, descent_reverse id not (fun _ => rfl),
      Curves.descent_sideList (K := K) id not (fun _ => rfl)] at h'
    simp only [cornerHeight, K.tri_next, ho s,
      Curves.descent_sideList (K := K) id not (fun _ => rfl)]
    have h'' := congrArg (fun z : ℤ => (z : ZMod N)) h'
    push_cast at h'' ⊢
    linear_combination -h''
  have hc₀ := hc
  rw [← hh] at hc₀
  have hc' : Crosses m
      (cornerHeight (K := K) id o B.arcs (K.next (K.glue s), n + (A.height s : ZMod N)) -
      (descent id ((K.sideList not B.arcs (K.glue s)).take (B.counts.sideLen s - 1 - j)) : ℤ))
      (K.sideList not B.arcs (K.glue s))[B.counts.sideLen s - 1 - j] := by
    rw [hget, hfit, ← B.length_sideList]
    exact (crosses_reverse id not (fun _ => rfl) hjl).2 hc₀
  have hrev := selectPos_reverse id not (fun _ => rfl) hjl hc₀
  rw [hh, ← hfit, B.length_sideList] at hrev
  rw [← pieceAt_eq_arcSide hU ε (x := ((K.glue s, n + (A.height s : ZMod N)) : D × ZMod N))
    hj' hc', hget]
  congr 1
  rw [e3]
  simp only [k]
  cases (K.sideList not B.arcs s)[j] <;> cases ε <;> simp <;> omega

include hU ho in
/-- Arcs on one component have pieces in one region on corresponding sides. -/
theorem eqvGen_arcSide (ε : Bool) {a b : D × ℕ} (hab : Relation.EqvGen (ArcStep B) a b) :
    Relation.EqvGen U.counts.Adj (arcSide A B o m U ε a) (arcSide A B o m U ε b) := by
  induction hab with
  | rel a b h => exact .rel _ _ (adj_arcSide hU ho ε h)
  | refl => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'

end Embedded

end TuraevViro.DartSurface

end
