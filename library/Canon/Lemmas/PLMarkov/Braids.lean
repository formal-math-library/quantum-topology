/-
The labelled braids of positive polygonal links and the relation of the labelled Markov theorem.
-/
import Canon.Lemmas.Braid.ConfLoop.CarrierHolonomy
import Canon.Lemmas.Braid.ConfLoop.LabelledHolonomy
import Canon.Lemmas.Braid.PolyAngle
import Canon.Lemmas.PLMarkov.Bridge
import Canon.Lemmas.PLMarkov.Defs

/-!
# The braids of positive polygonal links

A polygonal link all of whose edges run counterclockwise around the vertical axis is a closed
braid: the half-planes bounded by the axis cut it into strands, whose holonomy over a full turn
is the braid of the link (`Braid.Braids`).  The components of a polygonal link are numbered, so
the braid becomes a labelled braid (`Braid.LBraids`): every slot is labelled by the number of
the component through the point of the slot in the half-plane at the angle `0`.  This file shows
that the labelled braid exists and is unique, and that the labelled braids of two polygonal
links joined by a continuous family of systems of closed curves winding around the axis are
labelled Markov equivalent.  It then introduces the relation between positive embedded polygonal
links that the proof of the labelled Markov theorem needs.

## Main definitions

* `PolyLink.componentCarrier P i`: the point set of the component `i` of a polygonal link.
* `Braid.LBraids P x`: the labelled braid `x` is the labelled braid of the polygonal link `P`.
* `Braid.LBraidsConjEquiv P P'`: the labelled braids of `P` and `P'` are conjugate.
* `Braid.LBraidsMarkovEquiv P P'`: the polygonal links `P` and `P'` are embedded and positive,
  and their labelled braids are labelled Markov equivalent.

## Main results

* `Braid.exists_lBraids`: a positive embedded polygonal link with at least one component has a
  labelled braid, and `Braid.LBraids.unique`: it has only one.
* `Braid.LBraids.lConjEquiv_of_family`: the labelled braids of two polygonal links whose
  components are the two ends of a continuous family of winding systems of curves are conjugate.
* `Braid.IsStrands.lConjEquiv_of_shift`: the labelled braids read from two half-planes are
  conjugate.
* `Braid.LBraidsMarkovEquiv.refl`, `Braid.LBraidsMarkovEquiv.symm`,
  `Braid.LBraidsMarkovEquiv.trans`: the relation is a partial equivalence relation, whose domain
  consists of the positive embedded polygonal links.
* `Braid.LBraidsConjEquiv.of_rot`, `Braid.LBraidsConjEquiv.of_subdiv`,
  `Braid.LBraidsConjEquiv.of_slideStep`: rotations of the vertex lists, subdivisions and slides
  between positive links do not change the conjugacy class of the labelled braid.
* `Braid.LBraidsMarkovEquiv.markovRel`: the relation is a Markov relation as soon as it contains
  the stabilisations.
-/

open PolyLink Real Set

namespace PolyLink

variable {n : ℕ}

/-- The point set of the component `i` of a polygonal link: the union of its closed edges. -/
def componentCarrier (P : PolyLink n) (i : Fin n) : Set R3 :=
  {x | ∃ e ∈ edgeList (P i), x ∈ segment ℝ e.1 e.2}

/-- The point set of a polygonal link is the union of the point sets of its components. -/
theorem carrier_eq_iUnion_componentCarrier (P : PolyLink n) :
    P.carrier = ⋃ i, P.componentCarrier i := by
  ext x
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨e, ⟨i, he⟩, hx⟩
    exact ⟨i, e, he, hx⟩
  · rintro ⟨i, e, he, hx⟩
    exact ⟨e, ⟨i, he⟩, hx⟩

/-- The components of an embedded polygonal link are pairwise disjoint. -/
theorem Embedded.disjoint_componentCarrier {P : PolyLink n} (hP : P.Embedded) {i j : Fin n}
    (hij : i ≠ j) : Disjoint (P.componentCarrier i) (P.componentCarrier j) := by
  rw [Set.disjoint_left]
  rintro x ⟨e, he, hx⟩ ⟨e', he', hx'⟩
  have h1 := fst_mem_of_mem_edgeList he
  have h2 := snd_mem_of_mem_edgeList he
  have h1' := fst_mem_of_mem_edgeList he'
  have h2' := snd_mem_of_mem_edgeList he'
  have hne : e ≠ e' := fun hee => hP.disjoint i j hij e.1 h1 (hee ▸ h1')
  obtain ⟨hxe, hxe'⟩ := hP.inter e ⟨i, he⟩ e' ⟨j, he'⟩ hne x hx hx'
  have hxi : x ∈ P i := by
    rcases hxe with rfl | rfl
    · exact h1
    · exact h2
  have hxj : x ∈ P j := by
    rcases hxe' with rfl | rfl
    · exact h1'
    · exact h2'
  exact hP.disjoint i j hij x hxi hxj

/-- Changing the vertex list of one component does not change the other components. -/
theorem componentCarrier_update_of_ne (P : PolyLink n) {i j : Fin n} (hij : j ≠ i)
    (l : List R3) : componentCarrier (Function.update P i l) j = P.componentCarrier j := by
  unfold componentCarrier
  rw [Function.update_of_ne hij]

/-- Rotating the vertex lists does not change the components. -/
theorem componentCarrier_eq_of_rot {P P' : PolyLink n} (h : P.Rot P') (i : Fin n) :
    P.componentCarrier i = P'.componentCarrier i := by
  ext x
  constructor
  · rintro ⟨e, he, hx⟩
    exact ⟨e, (mem_edgeList_of_isRotated (h i)).1 he, hx⟩
  · rintro ⟨e, he, hx⟩
    exact ⟨e, (mem_edgeList_of_isRotated (h i)).2 he, hx⟩

/-- Subdividing an edge does not change the components. -/
theorem componentCarrier_insert_of_mem_segment {P : PolyLink n} {i : Fin n} {A B C : R3}
    {l : List R3} (h : (P i).IsRotated (A :: B :: l)) (hC : C ∈ segment ℝ A B) (j : Fin n) :
    componentCarrier (Function.update P i (A :: C :: B :: l)) j = P.componentCarrier j := by
  by_cases hji : j = i
  · subst hji
    have h1 : ∀ e, e ∈ edgeList (A :: C :: B :: l) ↔
        e = (A, C) ∨ e = (C, B) ∨ e ∈ (B :: l).zip (l ++ [A]) := fun e => by
      rw [edgeList_cons_cons_cons, List.mem_cons, List.mem_cons]
    have h2 : ∀ e, e ∈ edgeList (P j) ↔ e = (A, B) ∨ e ∈ (B :: l).zip (l ++ [A]) := fun e => by
      rw [mem_edgeList_of_isRotated h, edgeList_cons_cons, List.mem_cons]
    ext x
    unfold componentCarrier
    rw [Function.update_self]
    constructor
    · rintro ⟨e, he, hx⟩
      rcases (h1 e).1 he with rfl | rfl | he
      · exact ⟨(A, B), (h2 _).2 (Or.inl rfl), (segment_union_of_mem hC).subset (Or.inl hx)⟩
      · exact ⟨(A, B), (h2 _).2 (Or.inl rfl), (segment_union_of_mem hC).subset (Or.inr hx)⟩
      · exact ⟨e, (h2 e).2 (Or.inr he), hx⟩
    · rintro ⟨e, he, hx⟩
      rcases (h2 e).1 he with rfl | he
      · rcases (segment_union_of_mem hC).superset hx with hx | hx
        · exact ⟨(A, C), (h1 _).2 (Or.inl rfl), hx⟩
        · exact ⟨(C, B), (h1 _).2 (Or.inr (Or.inl rfl)), hx⟩
      · exact ⟨e, (h1 e).2 (Or.inr (Or.inr he)), hx⟩
  · exact componentCarrier_update_of_ne P hji _

end PolyLink

namespace Braid

variable {n : ℕ}

/-- A polygonal link that has a braid has at least one component. -/
theorem Braids.pos {P : PolyLink n} {x : Σ N, BraidGroup N} (hx : Braids P x) : 0 < n := by
  obtain ⟨m, r, z, g, hS, -, -⟩ := hx
  have h1 : ClosedBraid.cyl (r 0 0, z 0 0) 0 ∈ P.carrier :=
    (hS.mem_iff 0 (r 0 0) (z 0 0) (hS.radius_pos 0 0)).2 ⟨0, rfl, rfl⟩
  obtain ⟨e, ⟨i, -⟩, -⟩ := h1
  exact i.pos

/-- The path along a component of a polygonal link sweeps out the component. -/
theorem range_polyPath {P : PolyLink n} {i : Fin n} (hne : P i ≠ []) :
    range (polyPath P i) = P.componentCarrier i := by
  apply Set.Subset.antisymm
  · rintro x ⟨t, rfl⟩
    exact ⟨(vertexSeq (P i) ⌊(P i).length / (2 * π) * t⌋,
        vertexSeq (P i) (⌊(P i).length / (2 * π) * t⌋ + 1)), vertexSeq_mem_edgeList hne _,
      lineMap_mem_segment ℝ _ _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩
  · rintro x ⟨e, he, hxe⟩
    obtain ⟨j, rfl⟩ := exists_vertexSeq_of_mem_edgeList he
    rw [segment_eq_image_lineMap] at hxe
    obtain ⟨s, hs, rfl⟩ := hxe
    have hk : (0 : ℝ) < (P i).length := by exact_mod_cast List.length_pos_iff.2 hne
    have hpi : (2 * π) ≠ 0 := by positivity
    refine ⟨(j + s) * (2 * π) / (P i).length, ?_⟩
    have harg : ((P i).length : ℝ) / (2 * π) * ((j + s) * (2 * π) / (P i).length) = j + s := by
      field_simp
    rw [polyPath, harg,
      polyCurve_of_mem _ (j := j) (by linarith [hs.1]) (by linarith [hs.2]), add_sub_cancel_left]

/-- `LBraids P x` says that `x`, a braid `g` on `m + 1` strands with labelled slots, is the
labelled braid of the polygonal link `P` around the vertical axis: `g` is the holonomy over a
full turn of the strands into which the half-planes bounded by the axis cut the point set of
`P`, and every slot has the number of the component of `P` on which the strand of the point of
the slot at the angle `0` runs. -/
def LBraids (P : PolyLink n) (x : (N : ℕ) × BraidGroup N × (Fin N → Fin n)) : Prop :=
  ∃ (m : ℕ) (r z : Fin (m + 1) → ℝ → ℝ) (g : BraidGroup (m + 1)) (L : Fin (m + 1) → Fin n),
    IsStrands P.carrier r z ∧ Holonomy r z 0 (2 * π) g ∧
      (∀ a θ, ClosedBraid.cyl (r a θ, z a θ) θ ∈ P.componentCarrier (L a)) ∧
      x = lbraid r z 0 g L

/-- Forgetting the labels of the labelled braid of a polygonal link. -/
theorem LBraids.braids {P : PolyLink n} {x : (N : ℕ) × BraidGroup N × (Fin N → Fin n)}
    (hx : LBraids P x) : Braids P ⟨x.1, x.2.1⟩ := by
  obtain ⟨m, r, z, g, L, hS, hg, -, rfl⟩ := hx
  exact ⟨m, r, z, g, hS, hg, rfl⟩

/-- **An embedded polygonal link has at most one labelled braid.** -/
theorem LBraids.unique {P : PolyLink n} (hP : P.Embedded)
    {x y : (N : ℕ) × BraidGroup N × (Fin N → Fin n)} (hx : LBraids P x) (hy : LBraids P y) :
    x = y := by
  obtain ⟨m, r, z, g, L, hS, hg, hL, rfl⟩ := hx
  obtain ⟨m', r', z', g', L', hS', hg', hL', rfl⟩ := hy
  obtain rfl := hS.card_eq hS'
  obtain ⟨τ, hτ⟩ := hS.exists_perm hS'
  have h2 := hg.relabel τ
  have hr : r' = fun a => r (τ a) := funext fun a => funext fun θ => (hτ a θ).1
  have hz : z' = fun a => z (τ a) := funext fun a => funext fun θ => (hτ a θ).2
  rw [hr, hz] at hg'
  -- a strand lies on one component only
  have hL'' : L' = L ∘ τ := by
    funext a
    by_contra hne
    have h3 := hL' a 0
    rw [(hτ a 0).1, (hτ a 0).2] at h3
    exact Set.disjoint_left.1 (hP.disjoint_componentCarrier hne) h3 (hL (τ a) 0)
  have hpat : SamePattern (fun a => r a 0) (fun a => z a 0) (fun a => r a 0)
      (fun a => z a 0) := by
    intro a b hab
    by_contra hcon
    rw [not_or, not_lt, not_lt] at hcon
    have h4 := mul_self_eq_zero.1 (le_antisymm hcon.1 (mul_self_nonneg _))
    have h5 := mul_self_eq_zero.1 (le_antisymm hcon.2 (mul_self_nonneg _))
    exact hab (hS.injective 0 a b (sub_eq_zero.1 h4) (sub_eq_zero.1 h5))
  rw [hr, hz, hL'', ← h2.unique hg']
  exact (lbraid_relabel hpat τ g L).symm

/-- The labelled braid of a polygonal link depends only on the point sets of its components. -/
theorem LBraids.of_componentCarrier_eq {P P' : PolyLink n}
    (h : ∀ i, P.componentCarrier i = P'.componentCarrier i)
    {x : (N : ℕ) × BraidGroup N × (Fin N → Fin n)} (hx : LBraids P x) : LBraids P' x := by
  obtain ⟨m, r, z, g, L, hS, hg, hL, rfl⟩ := hx
  have hc : P.carrier = P'.carrier := by
    rw [carrier_eq_iUnion_componentCarrier, carrier_eq_iUnion_componentCarrier]
    exact iUnion_congr h
  exact ⟨m, r, z, g, L, hc ▸ hS, hg, fun a θ => h (L a) ▸ hL a θ, rfl⟩

/-- **The labelled holonomy of a winding system of curves that sweep out the components of a
polygonal link is the labelled braid of the polygonal link.** -/
theorem IsLHolonomyOf.lBraids {γ : Fin n → ℝ → R3} {m : ℕ} {g : BraidGroup (m + 1)}
    {lab : Fin (m + 1) → Fin n} (hg : IsLHolonomyOf γ g lab) (hw : IsWinding γ)
    {P : PolyLink n} (hP : ∀ c, range (γ c) = P.componentCarrier c) :
    LBraids P ⟨m + 1, g, lab⟩ := by
  obtain ⟨d, Θ, e, hΘ, hg, hlab⟩ := hg
  have hcar : (⋃ c, range (γ c)) = P.carrier := by
    rw [P.carrier_eq_iUnion_componentCarrier]
    exact Set.iUnion_congr hP
  refine ⟨m, _, _, g, fun a => (e.symm a).1, hcar ▸ hΘ.isStrands hw e, hg, fun a θ => ?_, ?_⟩
  · rw [← hP, ← hΘ.apply_strandParam_eq]
    exact Set.mem_range_self _
  · unfold lbraid
    congr 2
    funext j
    exact hlab j

/-- **A positive embedded polygonal link with at least one component has a labelled braid.** -/
theorem exists_lBraids {P : PolyLink n} (hn : 0 < n) (hP : P.Embedded) (hpos : P.Positive) :
    ∃ x, LBraids P x := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hw := isWinding_polyPath hP hpos
  obtain ⟨m, g, hg⟩ := hw.exists_isHolonomyOf
  obtain ⟨lab, hl⟩ := hg.exists_isLHolonomyOf
  have hne : ∀ i, P i ≠ [] := fun i => List.length_pos_iff.1 (by have := hP.three_le i; omega)
  exact ⟨_, hl.lBraids hw fun c => range_polyPath (hne c)⟩

/-- **The labelled braids of the two ends of a family are labelled Markov equivalent.**  Let
`Γ u`, for `u` in the unit interval, be a continuous family of systems of closed curves, one for
each number of a component, that wind around the vertical axis.  If the curve `c` of `Γ 0`
sweeps out the component `c` of the embedded polygonal link `P` and the curve `c` of `Γ 1`
sweeps out the component `c` of the embedded polygonal link `P'`, then the labelled braid of `P`
and the labelled braid of `P'` are conjugate. -/
theorem LBraids.lConjEquiv_of_family {P P' : PolyLink n} {Γ : ℝ → Fin n → ℝ → R3}
    (hΓ : ∀ c, Continuous fun p : ℝ × ℝ => Γ p.1 c p.2)
    (hw : ∀ u ∈ Icc (0 : ℝ) 1, IsWinding (Γ u))
    (h0 : ∀ c, range (Γ 0 c) = P.componentCarrier c)
    (h1 : ∀ c, range (Γ 1 c) = P'.componentCarrier c) (hP : P.Embedded) (hP' : P'.Embedded)
    {x y : (N : ℕ) × BraidGroup N × (Fin N → Fin n)} (hx : LBraids P x) (hy : LBraids P' y) :
    LConjEquiv x y := by
  have : Nonempty (Fin n) := by
    obtain ⟨m, r, z, g, L, -⟩ := hx
    exact ⟨L 0⟩
  have hw0 := hw 0 ⟨le_rfl, zero_le_one⟩
  have hw1 := hw 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨m, g, hg⟩ := hw0.exists_isHolonomyOf
  obtain ⟨m', g', hg'⟩ := hw1.exists_isHolonomyOf
  obtain ⟨lab, hl⟩ := hg.exists_isLHolonomyOf
  obtain ⟨lab', hl'⟩ := hg'.exists_isLHolonomyOf
  rw [hx.unique hP (hl.lBraids hw0 h0), hy.unique hP' (hl'.lBraids hw1 h1)]
  exact IsLHolonomyOf.lConjEquiv_of_family hΓ hw hl hl'

/-- **A slide of one vertex between two polygonal links with counterclockwise edges, through
embedded polygonal links, is a continuous family of winding systems of curves, the curve `c`
sweeping out the component `c` at either end.**  The family consists of the paths along the
components of the links of the slide. -/
theorem exists_family_of_slide_component {P : PolyLink n} {i : Fin n} {A V V' B : R3}
    {l : List R3} (h : (P i).IsRotated (A :: V :: B :: l))
    (hemb : ∀ τ ∈ Icc (0 : ℝ) 1,
      Embedded (Function.update P i (A :: AffineMap.lineMap V V' τ :: B :: l)))
    (hpos : ∀ e ∈ P.edges, 0 < cross2 e.1 e.2)
    (hpos' : ∀ e ∈ edges (Function.update P i (A :: V' :: B :: l)), 0 < cross2 e.1 e.2) :
    ∃ Γ : ℝ → Fin n → ℝ → R3, (∀ c, Continuous fun p : ℝ × ℝ => Γ p.1 c p.2) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, IsWinding (Γ u)) ∧ (∀ c, range (Γ 0 c) = P.componentCarrier c) ∧
      ∀ c, range (Γ 1 c) = componentCarrier (Function.update P i (A :: V' :: B :: l)) c := by
  have hne : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ c,
      Function.update P i (A :: AffineMap.lineMap V V' τ :: B :: l) c ≠ [] := fun τ hτ c =>
    List.length_pos_iff.1 (by have := (hemb τ hτ).three_le c; omega)
  have hAV : 0 < cross2 A V := hpos _ (mem_edges_of_isRotated h)
  have hVBm : (V, B) ∈ P.edges :=
    ⟨i, (mem_edgeList_of_isRotated h).2 (by rw [edgeList_cons_cons_cons]; simp)⟩
  have hVB : 0 < cross2 V B := hpos _ hVBm
  have hAVm : (A, V') ∈ edges (Function.update P i (A :: V' :: B :: l)) :=
    ⟨i, by rw [Function.update_self, edgeList_cons_cons_cons]; simp⟩
  have hVBm' : (V', B) ∈ edges (Function.update P i (A :: V' :: B :: l)) :=
    ⟨i, by rw [Function.update_self, edgeList_cons_cons_cons]; simp⟩
  have hAV' : 0 < cross2 A V' := hpos' _ hAVm
  have hV'B : 0 < cross2 V' B := hpos' _ hVBm'
  refine ⟨fun τ => polyPath (Function.update P i (A :: AffineMap.lineMap V V' τ :: B :: l)),
    fun c => ?_, fun τ hτ => ?_, fun c => ?_, fun c => ?_⟩
  · -- continuity
    have hW : Continuous fun p : ℝ × ℝ => AffineMap.lineMap V V' p.1 := by
      simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
      fun_prop
    exact continuous_polyPath_update P i A B l hW c continuous_snd
  · -- winding
    refine isWinding_polyPath (hemb τ hτ) fun e he => ?_
    rcases mem_edges_update_cons_cons_cons h _ he with rfl | rfl | he
    · rw [cross2_lineMap_right]
      rcases hτ.1.eq_or_lt with rfl | h0
      · simpa using hAV
      · have := mul_pos h0 hAV'
        have := mul_nonneg (sub_nonneg.2 hτ.2) hAV.le
        linarith
    · rw [cross2_lineMap_left]
      rcases hτ.1.eq_or_lt with rfl | h0
      · simpa using hVB
      · have := mul_pos h0 hV'B
        have := mul_nonneg (sub_nonneg.2 hτ.2) hVB.le
        linarith
    · exact hpos e he
  · -- at the beginning the vertex list of the component `i` is a rotation of that of `P`
    have h0 := range_polyPath (hne 0 (by simp) c)
    rw [AffineMap.lineMap_apply_zero] at h0
    have hrot : P.Rot (Function.update P i (A :: V :: B :: l)) := fun j => by
      by_cases hji : j = i
      · subst hji
        rw [Function.update_self]
        exact h
      · rw [Function.update_of_ne hji]
    beta_reduce
    rw [AffineMap.lineMap_apply_zero, h0]
    exact (componentCarrier_eq_of_rot hrot c).symm
  · have h1 := range_polyPath (hne 1 (by simp) c)
    rw [AffineMap.lineMap_apply_one] at h1
    beta_reduce
    rw [AffineMap.lineMap_apply_one]
    exact h1

/-- A slide between two positive polygonal links is a continuous family of winding systems of
curves, the curve `c` sweeping out the component `c` at either end. -/
theorem exists_family_of_slideStep_component {P P' : PolyLink n} (hpos : P.Positive)
    (hpos' : P'.Positive) (h : P.SlideStep P') :
    ∃ Γ : ℝ → Fin n → ℝ → R3, (∀ c, Continuous fun p : ℝ × ℝ => Γ p.1 c p.2) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, IsWinding (Γ u)) ∧ (∀ c, range (Γ 0 c) = P.componentCarrier c) ∧
      ∀ c, range (Γ 1 c) = P'.componentCarrier c := by
  obtain ⟨i, A, V, V', B, l, hrot, hemb, rfl⟩ := h
  exact exists_family_of_slide_component hrot hemb hpos hpos'

/-- **Turning the base angle, with labels.**  Labelled form of
`Braid.IsStrands.isConj_of_holonomy`: the holonomies over a full turn of the strands of a point
set from the angle `0` and from any angle `φ` are labelled Markov equivalent, for every
labelling of the strands that is compatible with the return of the strands after a full turn. -/
theorem IsStrands.lConjEquiv_of_shift {m : ℕ} {S : Set R3} {r z : Fin (m + 1) → ℝ → ℝ}
    (h : IsStrands S r z) {g g' : BraidGroup (m + 1)} {φ : ℝ}
    (hg : Holonomy r z 0 (2 * π) g)
    (hg' : Holonomy (fun a θ => r a (θ + φ)) (fun a θ => z a (θ + φ)) 0 (2 * π) g')
    {ι : Type*} (L : Fin (m + 1) → ι)
    (hL : ∀ a b, r a (2 * π) = r b 0 → z a (2 * π) = z b 0 → L a = L b) :
    LConjEquiv (lbraid r z 0 g L)
      (lbraid (fun a θ => r a (θ + φ)) (fun a θ => z a (θ + φ)) 0 g' L) := by
  have hpi : (0 : ℝ) < 2 * π := by positivity
  obtain ⟨τ, hτ⟩ := h.exists_perm_add_two_pi
  -- the labels do not change when a strand returns after a full turn
  have hLτ : L ∘ τ = L := by
    funext a
    have h1 := hτ a 0
    rw [zero_add] at h1
    exact (hL a (τ a) h1.1 h1.2).symm
  have hLτ' : L ∘ ⇑τ⁻¹ = L := by
    funext a
    have h1 := congrFun hLτ (τ⁻¹ a)
    simpa using h1.symm
  have hpat : ∀ ψ : ℝ, SamePattern (fun a => r a (0 + ψ)) (fun a => z a (0 + ψ))
      (fun a => r a (0 + ψ)) (fun a => z a (0 + ψ)) := by
    intro ψ a b hab
    by_contra hcon
    rw [not_or, not_lt, not_lt] at hcon
    have hr := mul_self_eq_zero.1 (le_antisymm hcon.1 (mul_self_nonneg _))
    have hz := mul_self_eq_zero.1 (le_antisymm hcon.2 (mul_self_nonneg _))
    exact hab (h.injective _ a b (sub_eq_zero.1 hr) (sub_eq_zero.1 hz))
  -- the claim for a base angle
  set P : ℝ → Prop := fun ψ => ∀ g₁ : BraidGroup (m + 1),
    Holonomy (fun a θ => r a (θ + ψ)) (fun a θ => z a (θ + ψ)) 0 (2 * π) g₁ →
      LConjEquiv (lbraid r z 0 g L)
        (lbraid (fun a θ => r a (θ + ψ)) (fun a θ => z a (θ + ψ)) 0 g₁ L) with hP
  -- base angles in the first turn
  have hfirst : ∀ ψ ∈ Icc 0 (2 * π), P ψ := by
    intro ψ hψ g₁ hg₁
    have h1 := hg₁.comp_add (-ψ)
    have hr : (fun a θ => r a (θ + -ψ + ψ)) = r := by
      funext a θ
      congr 1
      ring
    have hz : (fun a θ => z a (θ + -ψ + ψ)) = z := by
      funext a θ
      congr 1
      ring
    rw [hr, hz, sub_neg_eq_add, sub_neg_eq_add, zero_add, add_comm] at h1
    exact (Holonomy.slotConj_of_shift (fun a θ => (hτ a θ).1) (fun a θ => (hτ a θ).2) hψ hg
      h1).lConjEquiv L
  -- a full turn more or less
  have hrel : ∀ ψ : ℝ,
      (fun a θ => r a (θ + (ψ + 2 * π))) = fun a => (fun θ => r (τ a) (θ + ψ)) := by
    intro ψ
    funext a θ
    rw [← (hτ a (θ + ψ)).1]
    congr 1
    ring
  have hzel : ∀ ψ : ℝ,
      (fun a θ => z a (θ + (ψ + 2 * π))) = fun a => (fun θ => z (τ a) (θ + ψ)) := by
    intro ψ
    funext a θ
    rw [← (hτ a (θ + ψ)).2]
    congr 1
    ring
  have hstep : ∀ ψ : ℝ, P ψ ↔ P (ψ + 2 * π) := by
    intro ψ
    have key : ∀ g₁ : BraidGroup (m + 1),
        lbraid (fun a θ => r a (θ + (ψ + 2 * π))) (fun a θ => z a (θ + (ψ + 2 * π))) 0 g₁ L =
          lbraid (fun a θ => r a (θ + ψ)) (fun a θ => z a (θ + ψ)) 0 g₁ L := by
      intro g₁
      rw [hrel, hzel]
      have h2 := lbraid_relabel (r := fun a θ => r a (θ + ψ)) (z := fun a θ => z a (θ + ψ))
        (θ₀ := 0) (hpat ψ) τ g₁ (L ∘ ⇑τ⁻¹)
      have h3 : (L ∘ ⇑τ⁻¹) ∘ ⇑τ = L := by
        funext a
        simp
      rw [h3, hLτ'] at h2
      exact h2
    constructor
    · intro hψ g₁ hg₁
      rw [key]
      refine hψ g₁ ?_
      rw [hrel, hzel] at hg₁
      have h4 := hg₁.relabel τ⁻¹
      simpa using h4
    · intro hψ g₁ hg₁
      rw [← key]
      refine hψ g₁ ?_
      rw [hrel, hzel]
      exact hg₁.relabel τ
  -- reduce to a base angle in the first turn
  set k : ℤ := ⌊φ / (2 * π)⌋ with hk
  set φ₀ : ℝ := φ - k * (2 * π) with hφ₀
  have h0 : 0 ≤ φ₀ := by
    have h2 := (le_div_iff₀ hpi).1 (Int.floor_le (φ / (2 * π)))
    rw [hφ₀]
    linarith
  have h1 : φ₀ ≤ 2 * π := by
    have h2 := (div_lt_iff₀ hpi).1 (Int.lt_floor_add_one (φ / (2 * π)))
    rw [hφ₀]
    linarith
  have hall : ∀ j : ℤ, P (φ₀ + j * (2 * π)) := by
    intro j
    induction j using Int.induction_on with
    | zero => simpa using hfirst φ₀ ⟨h0, h1⟩
    | succ j ih =>
      have e1 : φ₀ + ((j : ℤ) + 1 : ℤ) * (2 * π) = φ₀ + j * (2 * π) + 2 * π := by
        push_cast; ring
      rw [e1]
      exact (hstep _).1 ih
    | pred j ih =>
      have e1 : φ₀ + ((-(j : ℤ) : ℤ) : ℝ) * (2 * π) =
          φ₀ + ((-(j : ℤ) - 1 : ℤ) : ℝ) * (2 * π) + 2 * π := by
        push_cast; ring
      rw [e1] at ih
      exact (hstep _).2 ih
  have hφ : φ = φ₀ + k * (2 * π) := by rw [hφ₀]; ring
  have h5 := hall k
  rw [← hφ] at h5
  exact h5 g' hg'

/-! ### The relation of the labelled Markov theorem -/

/-- The polygonal links `P` and `P'` are embedded and positive, and the labelled braid of `P` is
labelled Markov equivalent to the labelled braid of `P'`. -/
def LBraidsMarkovEquiv (P P' : PolyLink n) : Prop :=
  P.Embedded ∧ P.Positive ∧ P'.Embedded ∧ P'.Positive ∧
    ∀ x y, LBraids P x → LBraids P' y → LMarkovEquiv x y

/-- The polygonal links `P` and `P'` are embedded and positive, and their labelled braids are
conjugate. -/
def LBraidsConjEquiv (P P' : PolyLink n) : Prop :=
  P.Embedded ∧ P.Positive ∧ P'.Embedded ∧ P'.Positive ∧
    ∀ x y, LBraids P x → LBraids P' y → LConjEquiv x y

namespace LBraidsConjEquiv

variable {P P' : PolyLink n}

/-- Conjugate labelled braids are labelled Markov equivalent. -/
theorem lBraidsMarkovEquiv (h : LBraidsConjEquiv P P') : LBraidsMarkovEquiv P P' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun x y hx hy => (h.2.2.2.2 x y hx hy).lMarkovEquiv⟩

/-- Two positive embedded polygonal links with the same components are related. -/
theorem of_componentCarrier_eq (hP : P.Embedded) (hpos : P.Positive) (hP' : P'.Embedded)
    (hpos' : P'.Positive) (h : ∀ i, P.componentCarrier i = P'.componentCarrier i) :
    LBraidsConjEquiv P P' :=
  ⟨hP, hpos, hP', hpos', fun x _ hx hy =>
    (hx.of_componentCarrier_eq h).unique hP' hy ▸ LConjEquiv.refl x⟩

/-- Rotating the vertex lists of a positive embedded polygonal link gives a related link. -/
theorem of_rot (hP : P.Embedded) (hpos : P.Positive) (h : P.Rot P') :
    LBraidsConjEquiv P P' := by
  have he := edges_eq_of_isRotated h
  exact of_componentCarrier_eq hP hpos (hP.of_isRotated h) (fun e he' => hpos e (he ▸ he'))
    (componentCarrier_eq_of_rot h)

/-- Subdividing an edge of a positive embedded polygonal link gives a related link. -/
theorem of_subdiv (hP : P.Embedded) (hpos : P.Positive) (h : P.Subdiv P') :
    LBraidsConjEquiv P P' := by
  obtain ⟨i, A, B, C, l, hrot, hC, rfl⟩ := h
  have hAB : 0 < cross2 A B := hpos _ (mem_edges_of_isRotated hrot)
  refine of_componentCarrier_eq hP hpos (hP.insert_of_mem_openSegment hrot hC) (fun e he => ?_)
    (fun j => (componentCarrier_insert_of_mem_segment hrot
      (openSegment_subset_segment ℝ A B hC) j).symm)
  obtain ⟨s, hs0, hs1, rfl⟩ := mem_openSegment_iff.1 hC
  rcases (mem_edges_insert hP hrot _).1 he with rfl | rfl | ⟨he, -⟩
  · rw [cross2_line_right]
    exact mul_pos hs0 hAB
  · rw [cross2_line_left]
    exact mul_pos (by linarith) hAB
  · exact hpos e he

/-- A slide between positive polygonal links, through embedded polygonal links, gives a related
link. -/
theorem of_slideStep (hP : P.Embedded) (hpos : P.Positive) (hpos' : P'.Positive)
    (h : P.SlideStep P') : LBraidsConjEquiv P P' := by
  obtain ⟨Γ, hΓ, hw, h0, h1⟩ := exists_family_of_slideStep_component hpos hpos' h
  have hP' : P'.Embedded := by
    obtain ⟨i, A, V, V', B, l, hrot, hemb, rfl⟩ := h
    have h2 := hemb 1 ⟨zero_le_one, le_rfl⟩
    rwa [AffineMap.lineMap_apply_one] at h2
  exact ⟨hP, hpos, hP', hpos', fun x y hx hy =>
    hx.lConjEquiv_of_family hΓ hw h0 h1 hP hP' hy⟩

end LBraidsConjEquiv

namespace LBraidsMarkovEquiv

variable {P P' P'' : PolyLink n}

/-- A positive embedded polygonal link is related to itself. -/
theorem refl (hP : P.Embedded) (hpos : P.Positive) : LBraidsMarkovEquiv P P :=
  ⟨hP, hpos, hP, hpos, fun x _ hx hy => hx.unique hP hy ▸ LMarkovEquiv.refl x⟩

/-- The relation is symmetric. -/
theorem symm (h : LBraidsMarkovEquiv P P') : LBraidsMarkovEquiv P' P :=
  ⟨h.2.2.1, h.2.2.2.1, h.1, h.2.1, fun x y hx hy => (h.2.2.2.2 y x hy hx).symm⟩

/-- The relation is transitive: the link in the middle has a labelled braid. -/
theorem trans (h : LBraidsMarkovEquiv P P') (h' : LBraidsMarkovEquiv P' P'') :
    LBraidsMarkovEquiv P P'' := by
  refine ⟨h.1, h.2.1, h'.2.2.1, h'.2.2.2.1, fun x y hx hy => ?_⟩
  obtain ⟨w, hw⟩ := exists_lBraids hx.braids.pos h.2.2.1 h.2.2.2.1
  exact (h.2.2.2.2 x w hx hw).trans (h'.2.2.2.2 w y hw hy)

/-- **The relation of the labelled Markov theorem is a Markov relation as soon as it contains
the stabilisations.** -/
theorem markovRel
    (hstab : ∀ {P P₁ P₂ : PolyLink n}, P.Embedded → P.Positive → P.TriMove P₁ → P₁.Tooth P₂ →
      P₂.Positive → LBraidsMarkovEquiv P P₂) :
    MarkovRel (LBraidsMarkovEquiv (n := n)) where
  refl := refl
  symm := symm
  trans := trans
  rot := fun hP hpos h => (LBraidsConjEquiv.of_rot hP hpos h).lBraidsMarkovEquiv
  subdiv := fun hP hpos h => (LBraidsConjEquiv.of_subdiv hP hpos h).lBraidsMarkovEquiv
  slide := fun hP hpos hpos' h =>
    (LBraidsConjEquiv.of_slideStep hP hpos hpos' h).lBraidsMarkovEquiv
  stab := hstab

end LBraidsMarkovEquiv

end Braid
