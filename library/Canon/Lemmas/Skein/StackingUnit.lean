/-
The straight edge is a unit of the stacking product of relative graphs: the stacking products of
the straight edge and `f`, in either order, have the class of `f`.  The class of a relative graph
does not change when the heights of its points change by a map of the unit interval that fixes
`0` and `1`; the map of a stacking product on its edges.  Used by the tests of the relative graph
algebra.
-/
import Canon.Lemmas.Skein.GraphSlide
import Canon.Lemmas.Skein.ThroughStrand

universe u

open unitInterval

noncomputable section

namespace Skein

open SikoraGraph CellMap

variable {X : Type u} [TopologicalSpace X] {x₀ : X} {n : ℕ}

/-- The point between `t` and `p` of the unit interval at the time `s`. -/
def heightMix (s t p : I) : I := Set.projIcc 0 1 zero_le_one ((1 - (s : ℝ)) * t + s * p)

/-- At the parameter `0` the mixed height is the first height. -/
theorem heightMix_zero (t p : I) : heightMix 0 t p = t := by
  simp [heightMix]

/-- At the parameter `1` the mixed height is the second height. -/
theorem heightMix_one (t p : I) : heightMix 1 t p = p := by
  simp [heightMix]

/-- Mixing a height with itself gives that height. -/
theorem heightMix_self (s t : I) : heightMix s t t = t := by
  have h : (1 - (s : ℝ)) * t + s * t = t := by ring
  simp [heightMix, h]

/-- The mixed height is continuous in the parameter and the two heights. -/
theorem continuous_heightMix : Continuous fun x : I × I × I ↦ heightMix x.1 x.2.1 x.2.2 := by
  unfold heightMix
  fun_prop

/-- The map of the unit interval that is constant on `[0, 1/2]` and stretches `[1/2, 1]` to the
unit interval. -/
def stretchUpper : C(I, I) :=
  ⟨fun t ↦ Set.projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1), by fun_prop⟩

/-- The map of the unit interval that stretches `[0, 1/2]` to the unit interval and is constant
on `[1/2, 1]`. -/
def stretchLower : C(I, I) :=
  ⟨fun t ↦ Set.projIcc 0 1 zero_le_one (2 * (t : ℝ)), by fun_prop⟩

/-- Stretching the upper half of the unit interval undoes the compression into the upper half. -/
theorem stretchUpper_upperHalf (t : I) : stretchUpper (upperHalf t) = t := by
  have h : 2 * (upperHalf t : ℝ) - 1 = t := by
    rw [coe_upperHalf]
    ring
  exact (congrArg (Set.projIcc 0 1 zero_le_one) h).trans (Set.projIcc_val zero_le_one t)

/-- Stretching the upper half of the unit interval sends the lower half to `0`. -/
theorem stretchUpper_lowerHalf (t : I) : stretchUpper (lowerHalf t) = 0 := by
  have h : 2 * (lowerHalf t : ℝ) - 1 ≤ 0 := by
    rw [coe_lowerHalf]
    linarith [t.2.2]
  exact Set.projIcc_of_le_left zero_le_one h

/-- Stretching the lower half of the unit interval undoes the compression into the lower half. -/
theorem stretchLower_lowerHalf (t : I) : stretchLower (lowerHalf t) = t := by
  have h : 2 * (lowerHalf t : ℝ) = t := by
    rw [coe_lowerHalf]
    ring
  exact (congrArg (Set.projIcc 0 1 zero_le_one) h).trans (Set.projIcc_val zero_le_one t)

/-- Stretching the lower half of the unit interval sends the upper half to `1`. -/
theorem stretchLower_upperHalf (t : I) : stretchLower (upperHalf t) = 1 := by
  have h : 1 ≤ 2 * (upperHalf t : ℝ) := by
    rw [coe_upperHalf]
    linarith [t.2.1]
  exact Set.projIcc_of_right_le zero_le_one h

/-- Stretching the upper half of the unit interval fixes `0`. -/
theorem stretchUpper_zero : stretchUpper 0 = 0 :=
  (congrArg stretchUpper lowerHalf_zero.symm).trans (stretchUpper_lowerHalf 0)

/-- Stretching the upper half of the unit interval fixes `1`. -/
theorem stretchUpper_one : stretchUpper 1 = 1 :=
  (congrArg stretchUpper upperHalf_one.symm).trans (stretchUpper_upperHalf 1)

/-- Stretching the lower half of the unit interval fixes `0`. -/
theorem stretchLower_zero : stretchLower 0 = 0 :=
  (congrArg stretchLower lowerHalf_zero.symm).trans (stretchLower_lowerHalf 0)

/-- Stretching the lower half of the unit interval fixes `1`. -/
theorem stretchLower_one : stretchLower 1 = 1 :=
  (congrArg stretchLower upperHalf_one.symm).trans (stretchLower_upperHalf 1)

namespace RelGraphRep

/-- The class of a relative graph does not change when the heights of its points change by a map
of the unit interval that fixes `0` and `1`. -/
theorem mk_withMap_heightMap (f : RelGraphRep X x₀ n) (c : C(I, I)) (hc0 : c 0 = 0)
    (hc1 : c 1 = 1) (hs : (heightMap c).comp f.map (f.graph.vertex f.s) = (x₀, 0))
    (ht : (heightMap c).comp f.map (f.graph.vertex f.t) = (x₀, 1)) :
    (Quot.mk _ (f.withMap ((heightMap c).comp f.map) hs ht) : RelGraphIn X x₀ n) =
      Quot.mk _ f := by
  refine Quot.sound ⟨Iso.refl f.graph, ?_⟩
  rw [comp_refl_realize]
  refine ⟨⟨⟨⟨fun q : I × f.graph.Realization ↦
      ((f.map q.2).1, heightMix q.1 (f.map q.2).2 (c (f.map q.2).2)), ?_⟩, ?_, ?_⟩, ?_⟩⟩
  · exact (continuous_fst.comp (f.map.continuous.comp continuous_snd)).prodMk
      (continuous_heightMix.comp (continuous_fst.prodMk
        ((continuous_snd.comp (f.map.continuous.comp continuous_snd)).prodMk
          (c.continuous.comp (continuous_snd.comp (f.map.continuous.comp continuous_snd))))))
  · intro z
    exact Prod.ext rfl (heightMix_zero _ _)
  · intro z
    exact Prod.ext rfl (heightMix_one _ _)
  · rintro r z (rfl | rfl)
    · refine Prod.ext rfl ?_
      change heightMix r (f.map (f.graph.vertex f.s)).2 (c (f.map (f.graph.vertex f.s)).2) =
        (f.map (f.graph.vertex f.s)).2
      rw [f.map_s]
      exact (congrArg (heightMix r 0) hc0).trans (heightMix_self r 0)
    · refine Prod.ext rfl ?_
      change heightMix r (f.map (f.graph.vertex f.t)).2 (c (f.map (f.graph.vertex f.t)).2) =
        (f.map (f.graph.vertex f.t)).2
      rw [f.map_t]
      exact (congrArg (heightMix r 1) hc1).trans (heightMix_self r 1)

/-- Two relative graphs have the same class if an isomorphism of their graphs carries the map of
the first, with the heights changed by a map of the unit interval that fixes `0` and `1`, to the
map of the second up to a reparametrisation of every edge that fixes its two ends. -/
theorem mk_eq_of_height_reparam {h h' : RelGraphRep X x₀ n} (φ : Iso h'.graph h.graph)
    (c : C(I, I)) (hc0 : c 0 = 0) (hc1 : c 1 = 1)
    (ρ : h'.graph.E → C(I, I)) (hρ0 : ∀ a, ρ a 0 = 0) (hρ1 : ∀ a, ρ a 1 = 1)
    (hV : ∀ v, heightMap c (h'.map (h'.graph.vertex v)) = h.map (h.graph.vertex (φ.V v)))
    (hE : ∀ a u, heightMap c (h'.map (h'.graph.cellPoint (.inl a) u)) =
      h.map (h.graph.cellPoint (.inl (φ.E a)) (ρ a u)))
    (hL : ∀ l u, heightMap c (h'.map (h'.graph.cellPoint (.inr l) u)) =
      h.map (h.graph.cellPoint (.inr (φ.L l)) u)) :
    (Quot.mk _ h' : RelGraphIn X x₀ n) = Quot.mk _ h := by
  have hs : (heightMap c).comp h'.map (h'.graph.vertex h'.s) = (x₀, 0) := by
    change heightMap c (h'.map (h'.graph.vertex h'.s)) = (x₀, 0)
    rw [h'.map_s]
    exact congrArg (Prod.mk x₀) hc0
  have ht : (heightMap c).comp h'.map (h'.graph.vertex h'.t) = (x₀, 1) := by
    change heightMap c (h'.map (h'.graph.vertex h'.t)) = (x₀, 1)
    rw [h'.map_t]
    exact congrArg (Prod.mk x₀) hc1
  exact (mk_withMap_heightMap h' c hc0 hc1 hs ht).symm.trans
    (mk_eq_of_reparam (h := h) (h' := h'.withMap ((heightMap c).comp h'.map) hs ht) φ ρ hρ0 hρ1
      hV hE hL)

variable (f g : RelGraphRep X x₀ n)

/-- The first edge of a relative graph has the number `1` at the source. -/
theorem incidenceIndex_firstEdge : f.graph.incidenceIndex (f.firstEdge, false) = 1 := by
  have hS : {h : f.graph.E × Bool | (bif h.2 then f.graph.tgt h.1 else f.graph.src h.1) = f.s} =
      {(f.firstEdge, false)} := by
    ext ⟨e, b⟩
    cases b
    · exact ⟨fun h ↦ Prod.ext (eq_firstEdge h) rfl,
        fun h ↦ (congrArg (fun p : f.graph.E × Bool ↦ f.graph.src p.1) h).trans f.src_firstEdge⟩
    · exact ⟨fun h ↦ absurd h (f.isGnPrime.source.2 e),
        fun h ↦ absurd (congrArg Prod.snd h) (by simp)⟩
  have h := (f.graph.incidenceIndex_bijOn f.s).mapsTo
    (show (f.firstEdge, false) ∈ {h : f.graph.E × Bool |
      (bif h.2 then f.graph.tgt h.1 else f.graph.src h.1) = f.s} from f.src_firstEdge)
  rw [hS, Set.ncard_singleton] at h
  exact le_antisymm h.2 h.1

/-- The last edge of a relative graph has the number `1` at the sink. -/
theorem incidenceIndex_lastEdge : f.graph.incidenceIndex (f.lastEdge, true) = 1 := by
  have hS : {h : f.graph.E × Bool | (bif h.2 then f.graph.tgt h.1 else f.graph.src h.1) = f.t} =
      {(f.lastEdge, true)} := by
    ext ⟨e, b⟩
    cases b
    · exact ⟨fun h ↦ absurd h (f.isGnPrime.sink.2 e),
        fun h ↦ absurd (congrArg Prod.snd h) (by simp)⟩
    · exact ⟨fun h ↦ Prod.ext (eq_lastEdge h) rfl,
        fun h ↦ (congrArg (fun p : f.graph.E × Bool ↦ f.graph.tgt p.1) h).trans f.tgt_lastEdge⟩
  have h := (f.graph.incidenceIndex_bijOn f.t).mapsTo
    (show (f.lastEdge, true) ∈ {h : f.graph.E × Bool |
      (bif h.2 then f.graph.tgt h.1 else f.graph.src h.1) = f.t} from f.tgt_lastEdge)
  rw [hS, Set.ncard_singleton] at h
  exact le_antisymm h.2 h.1

/-! ### The map of the stacking product on its edges -/

/-- The compression `(x, t) ↦ (x, t / 2)` of `X × [0, 1]` into `X × [0, 1/2]`. -/
abbrev lowerMap : C(X × I, X × I) := heightMap ⟨lowerHalf, continuous_lowerHalf⟩

/-- The compression `(x, t) ↦ (x, t / 2 + 1 / 2)` of `X × [0, 1]` into `X × [1/2, 1]`. -/
abbrev upperMap : C(X × I, X × I) := heightMap ⟨upperHalf, continuous_upperHalf⟩

/-- On an edge of `f` other than its last edge, the map of the stacking product is the compressed
map of `f`. -/
theorem stack_map_edge_inl {a : f.graph.E} (ha : a ≠ f.lastEdge)
    (h' : (.inl a : f.graph.E ⊕ g.graph.E) ≠ .inr g.firstEdge) (u : I) :
    (f.stack g).map ((f.stack g).graph.cellPoint (.inl ⟨.inl a, h'⟩) u) =
      lowerMap (f.map (f.graph.cellPoint (.inl a) u)) :=
  (if_neg fun H ↦ ha (Sum.inl_injective H) :
    f.joinEdgeMap g (f.stackSumMap g) (f.stackSumMap_mid g) ⟨.inl a, h'⟩ u = _)

/-- On an edge of `g` other than its first edge, the map of the stacking product is the
compressed map of `g`. -/
theorem stack_map_edge_inr (b : g.graph.E)
    (h' : (.inr b : f.graph.E ⊕ g.graph.E) ≠ .inr g.firstEdge) (u : I) :
    (f.stack g).map ((f.stack g).graph.cellPoint (.inl ⟨.inr b, h'⟩) u) =
      upperMap (g.map (g.graph.cellPoint (.inl b) u)) :=
  (if_neg fun H ↦ Sum.inr_ne_inl H :
    f.joinEdgeMap g (f.stackSumMap g) (f.stackSumMap_mid g) ⟨.inr b, h'⟩ u = _)

variable {f g} in
/-- On the first half of the joined edge of the stacking product, the map of the stacking product
is the compressed map of the last edge of `f`. -/
theorem stack_map_edge_lowerHalf {e : (f.stackGraph g).E} (he : e.1 = .inl f.lastEdge) (t : I) :
    (f.stack g).map ((f.stack g).graph.cellPoint (.inl e) (lowerHalf t)) =
      lowerMap (f.map (f.graph.cellPoint (.inl f.lastEdge) t)) :=
  (if_pos he : f.joinEdgeMap g (f.stackSumMap g) (f.stackSumMap_mid g) e (lowerHalf t) = _).trans
    (f.joinPath_lowerHalf g _ _ t)

variable {f g} in
/-- On the second half of the joined edge of the stacking product, the map of the stacking
product is the compressed map of the first edge of `g`. -/
theorem stack_map_edge_upperHalf {e : (f.stackGraph g).E} (he : e.1 = .inl f.lastEdge) (t : I) :
    (f.stack g).map ((f.stack g).graph.cellPoint (.inl e) (upperHalf t)) =
      upperMap (g.map (g.graph.cellPoint (.inl g.firstEdge) t)) :=
  (if_pos he : f.joinEdgeMap g (f.stackSumMap g) (f.stackSumMap_mid g) e (upperHalf t) = _).trans
    (f.joinPath_upperHalf g _ _ t)

/-! ### The first and the last edge of the stacking product -/

/-- The first edge of the stacking product is the first edge of the first graph. -/
theorem firstEdge_stack_val :
    ((f.stack g).firstEdge : (f.stackGraph g).E).1 = .inl f.firstEdge :=
  congrArg Subtype.val (f.firstEdge_stack g)

/-- The last edge of the stacking product is the last edge of the second graph, if this is not
its first edge. -/
theorem lastEdge_stack_val_of_ne (hg : g.firstEdge ≠ g.lastEdge) :
    ((f.stack g).lastEdge : (f.stackGraph g).E).1 = .inr g.lastEdge := by
  have he : (.inr g.lastEdge : f.graph.E ⊕ g.graph.E) ≠ .inr g.firstEdge :=
    fun H ↦ hg (Sum.inr_injective H).symm
  exact congrArg Subtype.val (eq_lastEdge (f := f.stack g)
    (e := (⟨.inr g.lastEdge, he⟩ : (f.stackGraph g).E))
    (Subtype.ext ((congrArg (f.endVertex g true)
      (f.stackEdge_true_of_ne g (e := ⟨.inr g.lastEdge, he⟩) fun H ↦ Sum.inr_ne_inl H)).trans
        (congrArg Sum.inr g.tgt_lastEdge)))).symm

/-- The last edge of the stacking product is the joined edge, if the first edge of the second
graph is its last edge. -/
theorem lastEdge_stack_val_of_eq (hg : g.firstEdge = g.lastEdge) :
    ((f.stack g).lastEdge : (f.stackGraph g).E).1 = .inl f.lastEdge :=
  congrArg Subtype.val (eq_lastEdge (f := f.stack g)
    (e := (⟨.inl f.lastEdge, Sum.inl_ne_inr⟩ : (f.stackGraph g).E))
    (Subtype.ext ((congrArg (f.endVertex g true)
      (f.stackEdge_true_of_eq g (e := ⟨.inl f.lastEdge, Sum.inl_ne_inr⟩) rfl)).trans
        (congrArg Sum.inr ((congrArg g.graph.tgt hg).trans g.tgt_lastEdge))))).symm

/-- An edge of `f` other than its last edge is not the last edge of the stacking product. -/
theorem lastEdge_stack_val_ne_inl {a : f.graph.E} (ha : a ≠ f.lastEdge) :
    ((f.stack g).lastEdge : (f.stackGraph g).E).1 ≠ .inl a := by
  intro H
  by_cases hg : g.firstEdge = g.lastEdge
  · exact ha (Sum.inl_injective (H.symm.trans (f.lastEdge_stack_val_of_eq g hg)))
  · exact Sum.inl_ne_inr (H.symm.trans (f.lastEdge_stack_val_of_ne g hg))

/-- An edge of `g` other than its last edge is not the last edge of the stacking product. -/
theorem lastEdge_stack_val_ne_inr {b : g.graph.E} (hb : b ≠ g.lastEdge) :
    ((f.stack g).lastEdge : (f.stackGraph g).E).1 ≠ .inr b := by
  intro H
  by_cases hg : g.firstEdge = g.lastEdge
  · exact Sum.inr_ne_inl (H.symm.trans (f.lastEdge_stack_val_of_eq g hg))
  · exact hb (Sum.inr_injective (H.symm.trans (f.lastEdge_stack_val_of_ne g hg)))

/-- The beginning of an edge goes to the image of the vertex where the edge begins. -/
theorem map_cellPoint_zero (e : f.graph.E) :
    f.map (f.graph.cellPoint (.inl e) 0) = f.map (f.graph.vertex (f.graph.src e)) :=
  congrArg f.map (Quot.sound (Glue.src e))

/-- The end of an edge goes to the image of the vertex where the edge ends. -/
theorem map_cellPoint_one (e : f.graph.E) :
    f.map (f.graph.cellPoint (.inl e) 1) = f.map (f.graph.vertex (f.graph.tgt e)) :=
  congrArg f.map (Quot.sound (Glue.tgt e))

/-! ### The straight edge below a relative graph -/

/-- The vertices of the stacking product of the straight edge and `f` are the vertices of `f`. -/
def straightStackVert : ((straight x₀ n).stackGraph f).V ≃ f.graph.V :=
  Equiv.ofBijective (fun u ↦ Sum.elim (fun _ ↦ f.s) id u.1) <| by
    constructor
    · rintro ⟨b | v, hu⟩ ⟨b' | v', hu'⟩ h
      · cases b
        · cases b'
          · rfl
          · exact absurd (Or.inl rfl) hu'
        · exact absurd (Or.inl rfl) hu
      · exact absurd (Or.inr (congrArg Sum.inr h.symm)) hu'
      · exact absurd (Or.inr (congrArg Sum.inr h)) hu
      · exact Subtype.ext (congrArg Sum.inr h)
    · intro v
      by_cases h : v = f.s
      · exact ⟨⟨.inl false, (straight x₀ n).inl_s_notMem f⟩, h.symm⟩
      · exact ⟨⟨.inr v, fun h' ↦ h'.elim (fun h'' ↦ Sum.inr_ne_inl h'')
          fun h'' ↦ h (Sum.inr_injective h'')⟩, rfl⟩

/-- The edges of the stacking product of the straight edge and `f` are the edges of `f`, the
straight edge being the beginning of the first edge of `f`. -/
def straightStackEdge : ((straight x₀ n).stackGraph f).E ≃ f.graph.E :=
  Equiv.ofBijective (fun e ↦ Sum.elim (fun _ ↦ f.firstEdge) id e.1) <| by
    constructor
    · rintro ⟨⟨⟩ | e, he⟩ ⟨⟨⟩ | e', he'⟩ h
      · rfl
      · exact absurd (congrArg Sum.inr h.symm) he'
      · exact absurd (congrArg Sum.inr h) he
      · exact Subtype.ext (congrArg Sum.inr h)
    · intro e
      by_cases h : e = f.firstEdge
      · exact ⟨⟨.inl (), Sum.inl_ne_inr⟩, h.symm⟩
      · exact ⟨⟨.inr e, fun h' ↦ h (Sum.inr_injective h')⟩, rfl⟩

/-- The graph of the stacking product of the straight edge and `f` is the graph of `f`. -/
def straightStackIso : Iso ((straight x₀ n).stackGraph f) f.graph where
  V := straightStackVert f
  E := straightStackEdge f
  L := Equiv.emptySum Empty f.graph.L
  src_comm := by
    rintro ⟨⟨⟩ | e, he⟩
    · exact f.src_firstEdge
    · rfl
  tgt_comm := by
    rintro ⟨⟨⟩ | e, he⟩
    · exact congrArg (fun w ↦ Sum.elim (fun _ ↦ f.s) id ((straight x₀ n).endVertex f true w))
        ((straight x₀ n).stackEdge_true_of_eq f (e := ⟨.inl (), he⟩) rfl).symm
    · exact congrArg (fun w ↦ Sum.elim (fun _ ↦ f.s) id ((straight x₀ n).endVertex f true w))
        ((straight x₀ n).stackEdge_true_of_ne f (e := ⟨.inr e, he⟩) fun H ↦
          Sum.inr_ne_inl H).symm
  index_comm := by
    rintro ⟨⟨⟨⟩ | e, he⟩, b⟩
    · cases b
      · exact f.incidenceIndex_firstEdge
      · exact congrArg (fun w ↦ (interval.sum f.graph).incidenceIndex (w, true))
          ((straight x₀ n).stackEdge_true_of_eq f (e := ⟨.inl (), he⟩) rfl).symm
    · cases b
      · rfl
      · exact congrArg (fun w ↦ (interval.sum f.graph).incidenceIndex (w, true))
          ((straight x₀ n).stackEdge_true_of_ne f (e := ⟨.inr e, he⟩) fun H ↦
            Sum.inr_ne_inl H).symm

/-- **The straight edge is a left unit of the stacking product**: the stacking product of the
straight edge and `f` has the class of `f`. -/
theorem mk_straight_stack :
    (Quot.mk _ ((straight x₀ n).stack f) : RelGraphIn X x₀ n) = Quot.mk _ f := by
  refine mk_eq_of_height_reparam (h := f) (h' := (straight x₀ n).stack f) (straightStackIso f)
    stretchUpper stretchUpper_zero stretchUpper_one
    (fun a ↦ Sum.elim (fun _ ↦ stretchUpper) (fun _ ↦ ContinuousMap.id I) a.1) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨⟩ | e, he⟩
    · exact stretchUpper_zero
    · rfl
  · rintro ⟨⟨⟩ | e, he⟩
    · exact stretchUpper_one
    · rfl
  · rintro ⟨b | v, hv⟩
    · cases b
      · exact (Prod.ext rfl (stretchUpper_lowerHalf 0) :
          heightMap stretchUpper (lowerMap ((x₀, 0) : X × I)) = (x₀, 0)).trans f.map_s.symm
      · exact absurd (Or.inl rfl) hv
    · exact Prod.ext rfl (stretchUpper_upperHalf _)
  · rintro ⟨⟨⟩ | e, he⟩ u
    · rcases le_total (u : ℝ) (1 / 2) with hu | hu
      · obtain ⟨t, rfl⟩ := exists_lowerHalf_eq hu
        refine (congrArg (heightMap stretchUpper)
          (stack_map_edge_lowerHalf (f := straight x₀ n) (g := f) (e := ⟨.inl (), he⟩) rfl
            t)).trans ?_
        refine (Prod.ext rfl (stretchUpper_lowerHalf t) :
          heightMap stretchUpper (lowerMap ((x₀, t) : X × I)) = (x₀, 0)).trans ?_
        refine Eq.trans ?_ (congrArg (fun s ↦ f.map (f.graph.cellPoint (.inl f.firstEdge) s))
          (stretchUpper_lowerHalf t).symm)
        rw [f.map_cellPoint_zero, f.src_firstEdge, f.map_s]
      · obtain ⟨t, rfl⟩ := exists_upperHalf_eq hu
        refine (congrArg (heightMap stretchUpper)
          (stack_map_edge_upperHalf (f := straight x₀ n) (g := f) (e := ⟨.inl (), he⟩) rfl
            t)).trans ?_
        refine (Prod.ext rfl (stretchUpper_upperHalf _) :
          heightMap stretchUpper (upperMap (f.map (f.graph.cellPoint (.inl f.firstEdge) t))) =
            f.map (f.graph.cellPoint (.inl f.firstEdge) t)).trans ?_
        exact congrArg (fun s ↦ f.map (f.graph.cellPoint (.inl f.firstEdge) s))
          (stretchUpper_upperHalf t).symm
    · refine (congrArg (heightMap stretchUpper)
        ((straight x₀ n).stack_map_edge_inr f e he u)).trans ?_
      exact Prod.ext rfl (stretchUpper_upperHalf _)
  · rintro (l | l) u
    · exact l.elim
    · exact Prod.ext rfl (stretchUpper_upperHalf _)

/-! ### The straight edge above a relative graph -/

/-- The vertices of the stacking product of `f` and the straight edge are the vertices of `f`. -/
def stackStraightVert : (f.stackGraph (straight x₀ n)).V ≃ f.graph.V :=
  Equiv.ofBijective (fun u ↦ Sum.elim id (fun _ ↦ f.t) u.1) <| by
    constructor
    · rintro ⟨v | b, hu⟩ ⟨v' | b', hu'⟩ h
      · exact Subtype.ext (congrArg Sum.inl h)
      · exact absurd (Or.inl (congrArg Sum.inl h)) hu
      · exact absurd (Or.inl (congrArg Sum.inl h.symm)) hu'
      · cases b
        · exact absurd (Or.inr rfl) hu
        · cases b'
          · exact absurd (Or.inr rfl) hu'
          · rfl
    · intro v
      by_cases h : v = f.t
      · exact ⟨⟨.inr true, f.inr_t_notMem (straight x₀ n)⟩, h.symm⟩
      · exact ⟨⟨.inl v, fun h' ↦ h'.elim (fun h'' ↦ h (Sum.inl_injective h''))
          fun h'' ↦ Sum.inl_ne_inr h''⟩, rfl⟩

/-- The edges of the stacking product of `f` and the straight edge are the edges of `f`, the
straight edge being the end of the last edge of `f`. -/
def stackStraightEdge : (f.stackGraph (straight x₀ n)).E ≃ f.graph.E :=
  Equiv.ofBijective (fun e ↦ Sum.elim id (fun _ ↦ f.lastEdge) e.1) <| by
    constructor
    · rintro ⟨e | ⟨⟩, he⟩ ⟨e' | ⟨⟩, he'⟩ h
      · exact Subtype.ext (congrArg Sum.inl h)
      · exact absurd rfl he'
      · exact absurd rfl he
      · rfl
    · exact fun e ↦ ⟨⟨.inl e, Sum.inl_ne_inr⟩, rfl⟩

/-- The graph of the stacking product of `f` and the straight edge is the graph of `f`. -/
def stackStraightIso : Iso (f.stackGraph (straight x₀ n)) f.graph where
  V := stackStraightVert f
  E := stackStraightEdge f
  L := Equiv.sumEmpty f.graph.L Empty
  src_comm := by
    rintro ⟨e | ⟨⟩, he⟩
    · rfl
    · exact absurd rfl he
  tgt_comm := by
    rintro ⟨e | ⟨⟩, he⟩
    · by_cases h : e = f.lastEdge
      · subst h
        exact f.tgt_lastEdge.trans (congrArg
          (fun w ↦ Sum.elim id (fun _ ↦ f.t) (f.endVertex (straight x₀ n) true w))
          (f.stackEdge_true_of_eq (straight x₀ n) (e := ⟨.inl f.lastEdge, he⟩) rfl).symm)
      · exact congrArg (fun w ↦ Sum.elim id (fun _ ↦ f.t) (f.endVertex (straight x₀ n) true w))
          (f.stackEdge_true_of_ne (straight x₀ n) (e := ⟨.inl e, he⟩) fun H ↦
            h (Sum.inl_injective H)).symm
    · exact absurd rfl he
  index_comm := by
    rintro ⟨⟨e | ⟨⟩, he⟩, b⟩
    · cases b
      · rfl
      · by_cases h : e = f.lastEdge
        · subst h
          exact f.incidenceIndex_lastEdge.trans (congrArg
            (fun w ↦ (f.graph.sum interval).incidenceIndex (w, true))
            (f.stackEdge_true_of_eq (straight x₀ n) (e := ⟨.inl f.lastEdge, he⟩) rfl).symm)
        · exact congrArg (fun w ↦ (f.graph.sum interval).incidenceIndex (w, true))
            (f.stackEdge_true_of_ne (straight x₀ n) (e := ⟨.inl e, he⟩) fun H ↦
              h (Sum.inl_injective H)).symm
    · exact absurd rfl he

/-- **The straight edge is a right unit of the stacking product**: the stacking product of `f`
and the straight edge has the class of `f`. -/
theorem mk_stack_straight :
    (Quot.mk _ (f.stack (straight x₀ n)) : RelGraphIn X x₀ n) = Quot.mk _ f := by
  classical
  refine mk_eq_of_height_reparam (h := f) (h' := f.stack (straight x₀ n)) (stackStraightIso f)
    stretchLower stretchLower_zero stretchLower_one
    (fun a ↦ if a.1 = .inl f.lastEdge then stretchLower else ContinuousMap.id I) ?_ ?_ ?_ ?_ ?_
  · intro a
    by_cases h : a.1 = .inl f.lastEdge
    · exact (congrArg (fun r : C(I, I) ↦ r 0) (if_pos h)).trans stretchLower_zero
    · exact congrArg (fun r : C(I, I) ↦ r 0) (if_neg h)
  · intro a
    by_cases h : a.1 = .inl f.lastEdge
    · exact (congrArg (fun r : C(I, I) ↦ r 1) (if_pos h)).trans stretchLower_one
    · exact congrArg (fun r : C(I, I) ↦ r 1) (if_neg h)
  · rintro ⟨v | b, hv⟩
    · exact Prod.ext rfl (stretchLower_lowerHalf _)
    · cases b
      · exact absurd (Or.inr rfl) hv
      · exact (Prod.ext rfl (stretchLower_upperHalf 1) :
          heightMap stretchLower (upperMap ((x₀, 1) : X × I)) = (x₀, 1)).trans f.map_t.symm
  · rintro ⟨e | ⟨⟩, he⟩ u
    · by_cases h : e = f.lastEdge
      · subst h
        have hρ : ∀ s : I, (if (⟨.inl f.lastEdge, he⟩ : (f.stackGraph (straight x₀ n)).E).1 =
            .inl f.lastEdge then stretchLower else ContinuousMap.id I) s = stretchLower s :=
          fun s ↦ congrArg (fun r : C(I, I) ↦ r s) (if_pos rfl)
        rcases le_total (u : ℝ) (1 / 2) with hu | hu
        · obtain ⟨t, rfl⟩ := exists_lowerHalf_eq hu
          refine (congrArg (heightMap stretchLower)
            (stack_map_edge_lowerHalf (f := f) (g := straight x₀ n)
              (e := ⟨.inl f.lastEdge, he⟩) rfl t)).trans ?_
          refine (Prod.ext rfl (stretchLower_lowerHalf _) :
            heightMap stretchLower (lowerMap (f.map (f.graph.cellPoint (.inl f.lastEdge) t))) =
              f.map (f.graph.cellPoint (.inl f.lastEdge) t)).trans ?_
          exact congrArg (fun s ↦ f.map (f.graph.cellPoint (.inl f.lastEdge) s))
            ((hρ _).trans (stretchLower_lowerHalf t)).symm
        · obtain ⟨t, rfl⟩ := exists_upperHalf_eq hu
          refine (congrArg (heightMap stretchLower)
            (stack_map_edge_upperHalf (f := f) (g := straight x₀ n)
              (e := ⟨.inl f.lastEdge, he⟩) rfl t)).trans ?_
          refine (Prod.ext rfl (stretchLower_upperHalf t) :
            heightMap stretchLower (upperMap ((x₀, t) : X × I)) = (x₀, 1)).trans ?_
          refine Eq.trans ?_ (congrArg (fun s ↦ f.map (f.graph.cellPoint (.inl f.lastEdge) s))
            ((hρ _).trans (stretchLower_upperHalf t)).symm)
          rw [f.map_cellPoint_one, f.tgt_lastEdge, f.map_t]
      · have hρ : ∀ s : I, (if (⟨.inl e, he⟩ : (f.stackGraph (straight x₀ n)).E).1 =
            .inl f.lastEdge then stretchLower else ContinuousMap.id I) s = s :=
          fun s ↦ congrArg (fun r : C(I, I) ↦ r s) (if_neg fun H ↦ h (Sum.inl_injective H))
        refine (congrArg (heightMap stretchLower)
          (f.stack_map_edge_inl (straight x₀ n) h he u)).trans ?_
        refine (Prod.ext rfl (stretchLower_lowerHalf _) :
          heightMap stretchLower (lowerMap (f.map (f.graph.cellPoint (.inl e) u))) =
            f.map (f.graph.cellPoint (.inl e) u)).trans ?_
        exact congrArg (fun s ↦ f.map (f.graph.cellPoint (.inl e) s)) (hρ u).symm
    · exact absurd rfl he
  · rintro (l | l) u
    · exact Prod.ext rfl (stretchLower_lowerHalf _)
    · exact l.elim

end RelGraphRep

end Skein

end
