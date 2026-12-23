import Canon.Lemmas.Tangle.ProductWords
import Canon.Lemmas.Tangle.EndInvariants
import Canon.Lemmas.Tangle.MapImage
import Canon.Lemmas.Tangle.Components
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.LocallyFinite

/-!
# Colourings of tangles

A colouring of a tangle by a set `S` of colours is a function on the points of space that is
constant along every arc and every closed curve of the tangle (`TangleB.IsColouring`). Reading
the colours of the end points of a face from left to right, together with their signs, gives
the coloured word of the face (`TangleB.ptWord`).

* `TangleB.faceEnds`: the end points of a face, listed from left to right.
* `TangleB.ptWord_eq_map`: the coloured word of a face from any list of its end points.
* `TangleB.IsColouring.continuousOn`, `TangleB.isColouring_of_continuousOn`: the colourings
  are the functions that are continuous on the image of the tangle, for the discrete topology
  on the colours.
* `TangleB.ptCol`: the colouring given by colours of the arcs.
-/

open Set

namespace TangleB

variable {a c : ℕ} {S : Type*}

/-! ### Colourings -/

/-- `T.IsColouring κ`: the function `κ` on the points of space is constant along every arc and
along every closed curve of the tangle `T`. -/
def IsColouring (T : TangleB a c) (κ : ℝ × ℝ × ℝ → S) : Prop :=
  (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, κ (T.arc i t) = κ (T.arc i 0)) ∧
    ∀ j t, κ (T.circle j t) = κ (T.circle j 0)

/-- A colouring composed with a map of colours is a colouring. -/
theorem IsColouring.comp {S' : Type*} {T : TangleB a c} {κ : ℝ × ℝ × ℝ → S}
    (h : T.IsColouring κ) (f : S → S') : T.IsColouring (f ∘ κ) :=
  ⟨fun i t ht => congrArg f (h.1 i t ht), fun j t => congrArg f (h.2 j t)⟩

/-- A function that agrees with a colouring on the image of the tangle is a colouring. -/
theorem IsColouring.congr {T : TangleB a c} {κ κ' : ℝ × ℝ × ℝ → S} (h : T.IsColouring κ)
    (e : ∀ p ∈ T.carrier, κ' p = κ p) : T.IsColouring κ' := by
  refine ⟨fun i t ht => ?_, fun j t => ?_⟩
  · rw [e _ (T.arc_mem_carrier i ht), e _ (T.arc_mem_carrier i (left_mem_Icc.2 zero_le_one))]
    exact h.1 i t ht
  · rw [e _ (T.circle_mem_carrier j t), e _ (T.circle_mem_carrier j 0)]
    exact h.2 j t

/-- The image of an arc is closed. -/
theorem isClosed_image_arc (T : TangleB a c) (i : Fin a) :
    IsClosed (T.arc i '' Icc (0 : ℝ) 1) :=
  (isCompact_Icc.image (T.arc_contDiff i).continuous).isClosed

/-- The image of a closed curve is closed. -/
theorem isClosed_range_circle (T : TangleB a c) (j : Fin c) : IsClosed (range (T.circle j)) :=
  ((T.circle_periodic j).compact_of_continuous one_ne_zero
    (T.circle_contDiff j).continuous).isClosed

/-- A colouring is continuous on the image of the tangle, for the discrete topology on the
colours. -/
theorem IsColouring.continuousOn [TopologicalSpace S] {T : TangleB a c}
    {κ : ℝ × ℝ × ℝ → S} (h : T.IsColouring κ) : ContinuousOn κ T.carrier := by
  have harc : ∀ i, ContinuousOn κ (T.arc i '' Icc (0 : ℝ) 1) := by
    intro i
    refine (continuousOn_const (c := κ (T.arc i 0))).congr ?_
    rintro _ ⟨t, ht, rfl⟩
    exact h.1 i t ht
  have hcirc : ∀ j, ContinuousOn κ (range (T.circle j)) := by
    intro j
    refine (continuousOn_const (c := κ (T.circle j 0))).congr ?_
    rintro _ ⟨t, rfl⟩
    exact h.2 j t
  exact ((locallyFinite_of_finite _).continuousOn_iUnion T.isClosed_image_arc
    harc).union_of_isClosed
    ((locallyFinite_of_finite _).continuousOn_iUnion T.isClosed_range_circle hcirc)
    (isClosed_iUnion_of_finite T.isClosed_image_arc)
    (isClosed_iUnion_of_finite T.isClosed_range_circle)

/-- A function that is continuous on the image of a tangle, for the discrete topology on the
colours, is a colouring. -/
theorem isColouring_of_continuousOn [TopologicalSpace S] [DiscreteTopology S]
    {T : TangleB a c} {κ : ℝ × ℝ × ℝ → S} (h : ContinuousOn κ T.carrier) :
    T.IsColouring κ := by
  refine ⟨fun i t ht => ?_, fun j t => ?_⟩
  · have hpre : IsPreconnected (T.arc i '' Icc (0 : ℝ) 1) :=
      isPreconnected_Icc.image _ (T.arc_contDiff i).continuous.continuousOn
    have hsub : T.arc i '' Icc (0 : ℝ) 1 ⊆ T.carrier := by
      rintro _ ⟨s, hs, rfl⟩
      exact T.arc_mem_carrier i hs
    exact hpre.constant (h.mono hsub) ⟨t, ht, rfl⟩ ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩
  · have hpre : IsPreconnected (range (T.circle j)) :=
      isPreconnected_range (T.circle_contDiff j).continuous
    have hsub : range (T.circle j) ⊆ T.carrier := by
      rintro _ ⟨s, rfl⟩
      exact T.circle_mem_carrier j s
    exact hpre.constant (h.mono hsub) ⟨t, rfl⟩ ⟨0, rfl⟩

/-! ### The colouring given by colours of the arcs -/

open Classical in
/-- The colouring of the points of space given by colours of the arcs of a tangle: a point of
an arc gets the colour of the arc, and every other point the colour `d`. -/
noncomputable def ptCol (T : TangleB a c) (col : Fin a → S) (d : S) (p : ℝ × ℝ × ℝ) : S :=
  if h : ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, T.arc i t = p then col h.choose else d

/-- The colour of a point of an arc is the colour of the arc. -/
theorem ptCol_arc (T : TangleB a c) (col : Fin a → S) (d : S) (i : Fin a) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : T.ptCol col d (T.arc i t) = col i := by
  have h : ∃ i', ∃ t' ∈ Icc (0 : ℝ) 1, T.arc i' t' = T.arc i t := ⟨i, t, ht, rfl⟩
  unfold ptCol
  rw [dif_pos h]
  obtain ⟨t', ht', e⟩ := h.choose_spec
  rw [(T.arc_injective _ _ t' ht' t ht e).1]

/-- The colour of a point of a closed curve is the colour `d`. -/
theorem ptCol_circle (T : TangleB a c) (col : Fin a → S) (d : S) (j : Fin c) (t : ℝ) :
    T.ptCol col d (T.circle j t) = d := by
  unfold ptCol
  rw [dif_neg]
  rintro ⟨i, t', ht', e⟩
  exact T.arc_ne_circle i j t' ht' t e

/-- Colours of the arcs give a colouring. -/
theorem isColouring_ptCol (T : TangleB a c) (col : Fin a → S) (d : S) :
    T.IsColouring (T.ptCol col d) :=
  ⟨fun i t ht => by rw [T.ptCol_arc col d i ht, T.ptCol_arc col d i (left_mem_Icc.2 zero_le_one)],
    fun j t => by rw [T.ptCol_circle, T.ptCol_circle]⟩

/-! ### The end points of a face -/

/-- The end points of a face of the box (the top face for `top = true`), listed from left to
right. -/
noncomputable def faceEnds (T : TangleB a c) (top : Bool) : List (Fin a × Bool) :=
  (T.exists_list_faceWord top).choose

/-- The list of the end points of a face consists of the end points on that face. -/
theorem mem_faceEnds (T : TangleB a c) (top : Bool) (e : Fin a × Bool) :
    e ∈ T.faceEnds top ↔ (T.IsTopEnd e ↔ top = true) :=
  (T.exists_list_faceWord top).choose_spec.1 e

/-- The list of the end points of a face is ordered from left to right. -/
theorem pairwise_faceEnds (T : TangleB a c) (top : Bool) :
    (T.faceEnds top).Pairwise fun e e' => (T.endPoint e).1 < (T.endPoint e').1 :=
  (T.exists_list_faceWord top).choose_spec.2

/-- A list of the end points of a face from left to right is the list `faceEnds`. -/
theorem eq_faceEnds (T : TangleB a c) (top : Bool) {L : List (Fin a × Bool)}
    (hmem : ∀ e, e ∈ L ↔ (T.IsTopEnd e ↔ top = true))
    (hsorted : L.Pairwise fun e e' => (T.endPoint e).1 < (T.endPoint e').1) :
    L = T.faceEnds top := by
  have : Std.Irrefl fun e e' : Fin a × Bool => (T.endPoint e).1 < (T.endPoint e').1 :=
    ⟨fun _ => lt_irrefl _⟩
  have : Std.Antisymm fun e e' : Fin a × Bool => (T.endPoint e).1 < (T.endPoint e').1 :=
    ⟨fun _ _ h h' => absurd h (lt_asymm h')⟩
  exact List.Subset.antisymm_of_pairwise hsorted (T.pairwise_faceEnds top)
    (fun e he => (T.mem_faceEnds top e).2 ((hmem e).1 he))
    (fun e he => (hmem e).2 ((T.mem_faceEnds top e).1 he))

/-- Every end point is in the list of the end points of its face. -/
theorem mem_faceEnds_decide (T : TangleB a c) (e : Fin a × Bool) :
    open Classical in e ∈ T.faceEnds (decide (T.IsTopEnd e)) := by
  classical
  rw [mem_faceEnds]
  simp

/-- An end point on a face is the point of that face with its first coordinate. -/
theorem endPoint_eq_of_face (T : TangleB a c) {e : Fin a × Bool} {top : Bool}
    (h : T.IsTopEnd e ↔ top = true) :
    T.endPoint e = ((T.endPoint e).1, 0, if top = true then T.height else 0) := by
  obtain ⟨-, -, hy, -⟩ := T.endPoint_mem_endLines e
  refine Prod.ext rfl (Prod.ext hy ?_)
  by_cases ht : top = true
  · rw [if_pos ht]
    exact h.2 ht
  · rw [if_neg ht]
    exact (T.not_isTopEnd_iff e).1 fun h' => ht (h.1 h')

/-- The end points are points of the tangle. -/
theorem endPoint_mem_carrier' (T : TangleB a c) (e : Fin a × Bool) :
    T.endPoint e ∈ T.carrier := by
  obtain ⟨i, b⟩ := e
  exact T.arc_mem_carrier i (by cases b <;> simp)

/-! ### The coloured word of a face -/

/-- The coloured word of a face of the box for a function `κ` on the points of space: the
colours `κ` of the end points of the face with their signs, from left to right. -/
noncomputable def ptWord (T : TangleB a c) (κ : ℝ × ℝ × ℝ → S) (top : Bool) : List (S × Bool) :=
  (T.faceEnds top).map fun e => (κ (T.endPoint e), T.endSign e)

/-- The signs of the coloured word of a face form the word of the face. -/
theorem ptWord_map_snd (T : TangleB a c) (κ : ℝ × ℝ × ℝ → S) (top : Bool) :
    (T.ptWord κ top).map Prod.snd = T.faceWord top := by
  rw [T.faceWord_eq_map top (T.mem_faceEnds top) (T.pairwise_faceEnds top), ptWord, List.map_map]
  rfl

/-- The coloured word of a face depends only on the colours of the points of the tangle. -/
theorem ptWord_congr (T : TangleB a c) {κ κ' : ℝ × ℝ × ℝ → S}
    (h : ∀ p ∈ T.carrier, κ p = κ' p) (top : Bool) : T.ptWord κ top = T.ptWord κ' top := by
  unfold ptWord
  refine List.map_congr_left fun e _ => ?_
  rw [h _ (T.endPoint_mem_carrier' e)]

/-- The coloured word of a face for a composite with a map of colours. -/
theorem ptWord_comp {S' : Type*} (T : TangleB a c) (κ : ℝ × ℝ × ℝ → S) (f : S → S')
    (top : Bool) : T.ptWord (f ∘ κ) top = (T.ptWord κ top).map (Prod.map f id) := by
  unfold ptWord
  rw [List.map_map]
  rfl

/-- The coloured word of a face is read off any list of pairs `(x, s)` that is strictly
increasing in `x` and consists of the pairs for which an arc starts or ends, according to the
sign `s`, at the point of the face with first coordinate `x`. -/
theorem ptWord_eq_map (T : TangleB a c) (κ : ℝ × ℝ × ℝ → S) (top : Bool) {L : List (ℝ × Bool)}
    (hsorted : L.Pairwise fun p q => p.1 < q.1)
    (hmem : ∀ x s, (x, s) ∈ L ↔
      ∃ i, T.arc i (if s = top then 0 else 1) = (x, 0, if top = true then T.height else 0)) :
    T.ptWord κ top = L.map fun p => (κ (p.1, 0, if top = true then T.height else 0), p.2) := by
  have : Std.Irrefl fun p q : ℝ × Bool => p.1 < q.1 := ⟨fun _ => lt_irrefl _⟩
  have : Std.Antisymm fun p q : ℝ × Bool => p.1 < q.1 :=
    ⟨fun _ _ h h' => absurd h (lt_asymm h')⟩
  have hm' : ∀ x s, (x, s) ∈ (T.faceEnds top).map (fun e => ((T.endPoint e).1, T.endSign e)) ↔
      ∃ i, T.arc i (if s = top then 0 else 1) = (x, 0, if top = true then T.height else 0) := by
    intro x s
    rw [← T.exists_end_iff_exists_arc top x s]
    simp only [List.mem_map, mem_faceEnds, Prod.mk.injEq]
  have hL : (T.faceEnds top).map (fun e => ((T.endPoint e).1, T.endSign e)) = L := by
    refine List.Subset.antisymm_of_pairwise ?_ hsorted ?_ ?_
    · rw [List.pairwise_map]
      exact T.pairwise_faceEnds top
    · rintro ⟨x, s⟩ hp
      exact (hmem x s).2 ((hm' x s).1 hp)
    · rintro ⟨x, s⟩ hp
      exact (hm' x s).2 ((hmem x s).1 hp)
  rw [← hL, List.map_map]
  unfold ptWord
  refine List.map_congr_left fun e he => ?_
  have hface := (T.mem_faceEnds top e).1 he
  show (κ (T.endPoint e), T.endSign e) = (κ ((T.endPoint e).1, 0, _), T.endSign e)
  rw [← T.endPoint_eq_of_face hface]

end TangleB
