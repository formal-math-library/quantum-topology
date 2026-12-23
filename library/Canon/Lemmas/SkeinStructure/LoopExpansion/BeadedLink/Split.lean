/-
Splitting of diagrams with marked edges.
-/
import Canon.Lemmas.Jacobi.SplitCopies
import Canon.Lemmas.Jacobi.SplitMap
import Canon.Lemmas.SkeinStructure.LoopExpansion.Beads.Iso
import Mathlib.Algebra.Order.Antidiag.Pi

/-!
# Splitting diagrams with marked edges

A colouring of a diagram with legs attached along its edges that is constant along the edges is
given by its restriction to the diagram, and the part of one colour is the part of the diagram
with the legs attached along its own edges.  So splitting commutes with expanding: the split sum
of a marked diagram is the sum, over the colourings of the diagram, of the products of the series
of the two marked parts.

## Main definitions

* `SkeinStructure.LoopExpansion.Beads.beadColour c n`: the colouring with the beads added.

## Main results

* `SkeinStructure.LoopExpansion.Beads.of_part_attach`: a part of a diagram with attached legs.
* `SkeinStructure.LoopExpansion.Beads.splitMap_expand`: the split sum of a marked diagram.
-/

noncomputable section

open Jacobi Jacobi.Diagram Jacobi.TangleDiagram

namespace SkeinStructure.LoopExpansion.Beads

variable {S : Type} {D : TangleDiagram S} {ι : Type*} [DecidableEq ι] (c : D.V ⊕ D.L → ι)
  (n : HalfEdge D.V D.L → ℕ)

/-- The colouring with every bead and its leg coloured as the half-edge that it follows. -/
def beadColour : (attach D n).V ⊕ (attach D n).L → ι
  | Sum.inl (Sum.inl v) => c (Sum.inl v)
  | Sum.inl (Sum.inr b) => c (vertexOf b.1)
  | Sum.inr (Sum.inl l) => c (Sum.inr l)
  | Sum.inr (Sum.inr b) => c (vertexOf b.1)

omit [DecidableEq ι] in
/-- An old half-edge keeps its colour. -/
theorem beadColour_oldHalf (h : HalfEdge D.V D.L) :
    beadColour c n (vertexOf (oldHalf n h)) = c (vertexOf h) := by
  rcases h with ⟨v, i⟩ | l <;> rfl

variable {c}

omit [DecidableEq ι] in
/-- What lies beyond the beads of a half-edge has its colour. -/
theorem beadColour_beyond (hc : D.IsNodeColoring c) (h : HalfEdge D.V D.L) :
    beadColour c n (vertexOf (beyond D.graph n h)) = c (vertexOf h) := by
  unfold beyond
  split_ifs
  · exact hc h
  · exact (beadColour_oldHalf c n _).trans (hc h)

omit [DecidableEq ι] in
/-- What is entered at a half-edge has its colour. -/
theorem beadColour_enter (hc : D.IsNodeColoring c) (h : HalfEdge D.V D.L) :
    beadColour c n (vertexOf (enter D.graph n h)) = c (vertexOf h) := by
  unfold enter
  split_ifs
  · rfl
  · exact hc h
  · exact (beadColour_oldHalf c n _).trans (hc h)

omit [DecidableEq ι] in
/-- The colouring with the beads added is constant along the edges. -/
theorem isNodeColoring_beadColour (hc : D.IsNodeColoring c) :
    (attach D n).IsNodeColoring (beadColour c n) := by
  suffices h : ∀ x : BeadedHalfEdge n,
      beadColour c n (vertexOf (attachFun D.graph n x)) = beadColour c n (vertexOf x) from h
  rintro (⟨v | ⟨h, i⟩, j⟩ | l | b)
  · exact beadColour_enter n hc (Sum.inl (v, j))
  · change _ = c (vertexOf h)
    fin_cases j
    · rfl
    · by_cases hi : i.1 + 1 < n h
      · simp only [attachFun, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, if_false, if_true,
          dif_pos hi]
        rfl
      · simp only [attachFun, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, if_false, if_true,
          dif_neg hi]
        exact beadColour_beyond n hc h
    · by_cases hi : 0 < i.1
      · simp only [attachFun, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, if_false, dif_pos hi]
        rfl
      · simp only [attachFun, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, if_false, dif_neg hi]
        exact beadColour_oldHalf c n h
  · exact beadColour_enter n hc (Sum.inr l)
  · rfl

variable {n}

omit [DecidableEq ι] in
/-- The two ends of an edge of the diagram with the legs attached have one colour. -/
theorem colour_attachFun {C : (attach D n).V ⊕ (attach D n).L → ι}
    (hC : (attach D n).IsNodeColoring C) (x : BeadedHalfEdge n) :
    C (vertexOf (attachFun D.graph n x)) = C (vertexOf x) :=
  hC x

omit [DecidableEq ι] in
/-- The beads of a half-edge have its colour. -/
theorem colour_bead {C : (attach D n).V ⊕ (attach D n).L → ι}
    (hC : (attach D n).IsNodeColoring C) (h : HalfEdge D.V D.L) :
    ∀ i (hi : i < n h), C (Sum.inl (Sum.inr ⟨h, ⟨i, hi⟩⟩)) = C (oldPlace n (vertexOf h))
  | 0, hi => by
    have e := colour_attachFun hC (Sum.inl (Sum.inr ⟨h, ⟨0, hi⟩⟩, 2))
    rw [attachFun_first D.graph n hi] at e
    exact e.symm.trans (congrArg C (vertexOf_oldHalf n h))
  | i + 1, hi => by
    refine Eq.trans ?_ (colour_bead hC h i (Nat.lt_of_succ_lt hi))
    have e := colour_attachFun hC (Sum.inl (Sum.inr ⟨h, ⟨i + 1, hi⟩⟩, 2))
    exact Eq.trans e.symm (by simp [attachFun, vertexOf])

omit [DecidableEq ι] in
/-- Every colouring of the diagram with the legs attached comes from the diagram. -/
theorem beadColour_comp_oldPlace {C : (attach D n).V ⊕ (attach D n).L → ι}
    (hC : (attach D n).IsNodeColoring C) :
    beadColour (fun a => C (oldPlace n a)) n = C := by
  funext a
  rcases a with (v | b) | (l | b)
  · rfl
  · exact (colour_bead hC b.1 b.2.1 b.2.2).symm
  · rfl
  · refine (colour_bead hC b.1 b.2.1 b.2.2).symm.trans ?_
    exact (hC (Sum.inl (Sum.inr b, 0))).symm

omit [DecidableEq ι] in
/-- The restriction of a colouring of the diagram with the legs attached colours components. -/
theorem isNodeColoring_comp_oldPlace {C : (attach D n).V ⊕ (attach D n).L → ι}
    (hC : (attach D n).IsNodeColoring C) : D.IsNodeColoring fun a => C (oldPlace n a) := by
  intro h
  have hb : C (vertexOf (beyond D.graph n h)) = C (oldPlace n (vertexOf (D.graph.pair h))) := by
    unfold beyond
    split_ifs
    · exact colour_bead hC _ _ _
    · exact congrArg C (vertexOf_oldHalf n _)
  refine hb.symm.trans ?_
  by_cases hh : 0 < n h
  · have e := colour_attachFun hC (Sum.inl (Sum.inr ⟨h, ⟨n h - 1, Nat.sub_lt hh Nat.one_pos⟩⟩, 1))
    rw [attachFun_last D.graph n hh] at e
    exact e.trans (colour_bead hC _ _ _)
  · have e := colour_attachFun hC (oldHalf n h)
    rw [attachFun_oldHalf] at e
    exact (congrArg (fun y => C (vertexOf y)) (dif_neg hh : enter D.graph n h = _)).symm.trans
      (e.trans (congrArg C (vertexOf_oldHalf n h)))

section part

variable (n) (hc : D.IsNodeColoring c) (i : ι)

/-- The half-edges of a part among those of the diagram. -/
abbrev partHalf : HalfEdge (D.part c hc i).V (D.part c hc i).L → HalfEdge D.V D.L :=
  D.partIncl fun a => c a = i

/-- The half-edges of a part have its colour. -/
theorem colour_partHalf (h : HalfEdge (D.part c hc i).V (D.part c hc i).L) :
    c (vertexOf (partHalf hc i h)) = i :=
  (congrArg c (D.vertexOf_partIncl (fun a => c a = i) h)).trans
    (D.partNode_mem (fun a => c a = i) _)

/-- Every half-edge of that colour is one of the part. -/
theorem exists_partHalf {h : HalfEdge D.V D.L} (hh : c (vertexOf h) = i) :
    ∃ h', partHalf hc i h' = h :=
  ⟨D.partEquiv (fun a => c a = i) ⟨h, hh⟩, by simp [partHalf, partIncl]⟩

/-- The vertices of a part with the legs attached, among those of the diagram. -/
def partVertex : (D.part c hc i).V ⊕ Bead (fun h => n (partHalf hc i h)) →
    {x : D.V ⊕ Bead n // beadColour c n (Sum.inl x) = i}
  | Sum.inl v => ⟨Sum.inl v.1, v.2⟩
  | Sum.inr b => ⟨Sum.inr ⟨partHalf hc i b.1, b.2⟩, colour_partHalf hc i b.1⟩

/-- The legs of a part with the legs attached, among those of the diagram. -/
def partLeg : (D.part c hc i).L ⊕ Bead (fun h => n (partHalf hc i h)) →
    {x : D.L ⊕ Bead n // beadColour c n (Sum.inr x) = i}
  | Sum.inl l => ⟨Sum.inl l.1, l.2⟩
  | Sum.inr b => ⟨Sum.inr ⟨partHalf hc i b.1, b.2⟩, colour_partHalf hc i b.1⟩

/-- The beads of a part are told apart by their images. -/
theorem partBead_injective : Function.Injective fun b : Bead (fun h => n (partHalf hc i h)) =>
    (⟨partHalf hc i b.1, b.2⟩ : Bead n) := by
  rintro ⟨h, j⟩ ⟨h', j'⟩ e
  obtain ⟨e1, e2⟩ := Sigma.mk.inj e
  obtain rfl := D.partIncl_injective _ e1
  exact Sigma.ext rfl e2

/-- The vertices correspond. -/
theorem bijective_partVertex : Function.Bijective (partVertex n hc i) := by
  constructor
  · rintro (v | b) (w | b') e <;> have e' := congrArg Subtype.val e
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl_injective e'))
    · exact absurd e' Sum.inl_ne_inr
    · exact absurd e' Sum.inr_ne_inl
    · exact congrArg Sum.inr (partBead_injective n hc i (Sum.inr_injective e'))
  · rintro ⟨v | ⟨h, j⟩, hx⟩
    · exact ⟨Sum.inl ⟨v, hx⟩, rfl⟩
    · obtain ⟨h', rfl⟩ := exists_partHalf hc i hx
      exact ⟨Sum.inr ⟨h', j⟩, rfl⟩

/-- The legs correspond. -/
theorem bijective_partLeg : Function.Bijective (partLeg n hc i) := by
  constructor
  · rintro (v | b) (w | b') e <;> have e' := congrArg Subtype.val e
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl_injective e'))
    · exact absurd e' Sum.inl_ne_inr
    · exact absurd e' Sum.inr_ne_inl
    · exact congrArg Sum.inr (partBead_injective n hc i (Sum.inr_injective e'))
  · rintro ⟨v | ⟨h, j⟩, hx⟩
    · exact ⟨Sum.inl ⟨v, hx⟩, rfl⟩
    · obtain ⟨h', rfl⟩ := exists_partHalf hc i hx
      exact ⟨Sum.inr ⟨h', j⟩, rfl⟩

variable (k : Type*) [CommRing k] (κ : S → SiteKind)

/-- **A part of a diagram with attached legs** is the part of the diagram with the legs attached
along its edges. -/
theorem of_part_attach :
    TangleSpace.of k (withColour κ)
        ((attach D n).part (beadColour c n) (isNodeColoring_beadColour n hc) i) =
      term k κ (D.part c hc i) (fun h => n (partHalf hc i h)) := by
  let e : HalfEdge (D.part c hc i).V (D.part c hc i).L → HalfEdge D.V D.L := partHalf hc i
  let F := Equiv.ofBijective _ (bijective_partVertex n hc i)
  let G := Equiv.ofBijective _ (bijective_partLeg n hc i)
  let P : (attach D n).V ⊕ (attach D n).L → Prop := fun a => beadColour c n a = i
  have hP : (attach D n).IsPart P := (isNodeColoring_beadColour n hc).isPart i
  have key : ∀ x, (attach D n).partIncl P (halfEdgeEquiv F G x) = embedHalf e n x := by
    rintro (⟨v | b, j⟩ | l | b) <;> rfl
  refine (TangleSpace.of_iso (Iso.of_pair (κ := withColour κ) (D := attach (D.part c hc i) _)
    (E := (attach D n).part (beadColour c n) (isNodeColoring_beadColour n hc) i) F G
    (fun x => ?_) fun s => ?_))
  · refine (attach D n).partIncl_injective P ?_
    refine ((attach D n).partIncl_restrictGraph_pair P hP _).trans ?_
    refine (congrArg (attachFun D.graph n) (key x)).trans ?_
    refine ((attachFun_natural e n (fun h => ?_) x).symm).trans (key _).symm
    exact (D.partIncl_restrictGraph_pair _ (hc.isPart i) h).symm
  · rcases s with _ | s
    · change List.Perm _ _
      refine (List.perm_ext_iff_of_nodup
        (((attach D n).part (beadColour c n) (isNodeColoring_beadColour n hc) i).legs_nodup none)
        (((attach (D.part c hc i) _).legs_nodup none).map G.injective)).2 fun a => ?_
      constructor <;> intro ha
      · obtain ⟨a', ha', haa⟩ := List.mem_filterMap.1 ha
        obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha'
        split_ifs at haa with hb
        cases haa
        obtain ⟨h', hh⟩ := exists_partHalf hc i hb
        obtain ⟨h, j⟩ := b
        subst hh
        exact List.mem_map.2 ⟨Sum.inr ⟨h', j⟩,
          List.mem_map_of_mem (Finset.mem_toList.2 (Finset.mem_univ _)), rfl⟩
      · obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
        obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha'
        exact List.mem_filterMap.2 ⟨Sum.inr ⟨partHalf hc i b.1, b.2⟩,
          List.mem_map_of_mem (Finset.mem_toList.2 (Finset.mem_univ _)),
          dif_pos (colour_partHalf hc i b.1)⟩
    · refine SiteKind.SameLegs.of_eq _ ?_
      change ((D.legs s).map Sum.inl).filterMap _ = List.map G
        (((D.legs s).filterMap _).map Sum.inl)
      refine List.filterMap_map.trans ((List.filterMap_congr fun a _ => ?_).trans
        (List.map_map.trans List.map_filterMap).symm)
      change (if h : c (Sum.inr a) = i then some _ else none) = Option.map _ _
      by_cases ha : c (Sum.inr a) = i
      · rw [dif_pos ha, dif_pos ha]
        rfl
      · rw [dif_neg ha, dif_neg ha]
        rfl

end part

section split

variable {M : Type*} [AddCommGroup M] {k : Type*} [CommRing k] [Module k M] {κ : S → SiteKind}
  (hκ : ∀ s, withColour κ s ≠ SiteKind.circledAsterisk)
  (β : TangleSpace k (withColour κ) →ₗ[k] TangleSpace k (withColour κ) →ₗ[k] M)

omit [DecidableEq ι] in
/-- The numbers of legs with sum `N` give the degree raised by `N`. -/
theorem degreeSet_eq_piAntidiag (D : TangleDiagram S) (N : ℕ) :
    degreeSet D (D.degree + N) = Finset.univ.piAntidiag N := by
  ext n
  rw [mem_degreeSet, Finset.mem_piAntidiag]
  simp

/-- The half-edges of a diagram are those of the two parts of a splitting. -/
def splitHalf {c : D.V ⊕ D.L → Fin 2} (hc : D.IsNodeColoring c) :
    HalfEdge (D.part c hc 0).V (D.part c hc 0).L ⊕ HalfEdge (D.part c hc 1).V (D.part c hc 1).L ≃
      HalfEdge D.V D.L :=
  Equiv.ofBijective (Sum.elim (partHalf hc 0) (partHalf hc 1))
    ⟨by
      rintro (a | a) (b | b) e
      · exact congrArg Sum.inl (D.partIncl_injective _ e)
      · exact absurd ((colour_partHalf hc 0 a).symm.trans
          ((congrArg (fun h => c (vertexOf h)) e).trans
          (colour_partHalf hc 1 b))) (by decide)
      · exact absurd ((colour_partHalf hc 1 a).symm.trans
          ((congrArg (fun h => c (vertexOf h)) e).trans
          (colour_partHalf hc 0 b))) (by decide)
      · exact congrArg Sum.inr (D.partIncl_injective _ e),
    fun h => by
      rcases (by omega : c (vertexOf h) = 0 ∨ c (vertexOf h) = 1) with hh | hh
      · obtain ⟨h', e⟩ := exists_partHalf hc 0 hh
        exact ⟨Sum.inl h', e⟩
      · obtain ⟨h', e⟩ := exists_partHalf hc 1 hh
        exact ⟨Sum.inr h', e⟩⟩

/-- The split sum of a diagram with attached legs runs over the colourings of the diagram. -/
theorem splitSum_attach (n : HalfEdge D.V D.L → ℕ) :
    splitSum β (attach D n) = ∑ c : D.V ⊕ D.L → Fin 2, if hc : D.IsNodeColoring c then
      β (term k κ (D.part c hc 0) fun h => n (partHalf hc 0 h))
        (term k κ (D.part c hc 1) fun h => n (partHalf hc 1 h)) else 0 := by
  classical
  symm
  unfold splitSum
  refine Finset.sum_of_injOn (fun c => beadColour c n) (fun c _ c' _ e => funext fun a => ?_)
    (fun _ _ => Finset.mem_univ _) (fun C _ hC => dif_neg fun hC' => hC ?_) fun c _ => ?_
  · rcases a with v | l
    · exact congrFun e (Sum.inl (Sum.inl v))
    · exact congrFun e (Sum.inr (Sum.inl l))
  · exact ⟨_, Finset.mem_univ _, beadColour_comp_oldPlace hC'⟩
  · by_cases hc : D.IsNodeColoring c
    · rw [dif_pos hc, dif_pos (isNodeColoring_beadColour n hc), of_part_attach n hc 0 k κ,
        of_part_attach n hc 1 k κ]
    · rw [dif_neg hc, dif_neg fun h => hc ?_]
      have e : c = fun a => beadColour c n (oldPlace n a) :=
        funext fun a => by rcases a with v | l <;> rfl
      rw [e]
      exact isNodeColoring_comp_oldPlace h

/-- **The split sum of a marked diagram.** -/
theorem splitMap_expand (f : HalfEdge D.V D.L → PowerSeries k) (N : ℕ) :
    TangleSpace.splitMap hκ β (expand k κ D f (D.degree + N)) =
      ∑ c : D.V ⊕ D.L → Fin 2, if hc : D.IsNodeColoring c then
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N,
          β (expand k κ (D.part c hc 0) (fun h => f (partHalf hc 0 h))
              ((D.part c hc 0).degree + p.1))
            (expand k κ (D.part c hc 1) (fun h => f (partHalf hc 1 h))
              ((D.part c hc 1).degree + p.2)) else 0 := by
  classical
  simp only [expand, degreeSet_eq_piAntidiag, map_sum, map_smul, term, TangleSpace.splitMap_of,
    splitSum_attach, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : D.IsNodeColoring c
  · simp only [dif_pos hc, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, smul_smul]
    let e := splitHalf hc
    let A := HalfEdge (D.part c hc 0).V (D.part c hc 0).L
    let B := HalfEdge (D.part c hc 1).V (D.part c hc 1).L
    let m0 : (HalfEdge D.V D.L → ℕ) → A → ℕ := fun n h => n (partHalf hc 0 h)
    let m1 : (HalfEdge D.V D.L → ℕ) → B → ℕ := fun n h => n (partHalf hc 1 h)
    have hsum : ∀ n : HalfEdge D.V D.L → ℕ, ∑ h, n h = ∑ h, m0 n h + ∑ h, m1 n h := fun n =>
      (Fintype.sum_equiv e (fun x => n (e x)) n fun _ => rfl).symm.trans (Fintype.sum_sum_type _)
    have hprod : ∀ n : HalfEdge D.V D.L → ℕ, ∏ h, PowerSeries.coeff (n h) (f h) =
        (∏ h, PowerSeries.coeff (m0 n h) (f (partHalf hc 0 h))) *
          ∏ h, PowerSeries.coeff (m1 n h) (f (partHalf hc 1 h)) := fun n =>
      (Fintype.prod_equiv e (fun x => PowerSeries.coeff (n (e x)) (f (e x)))
        (fun h => PowerSeries.coeff (n h) (f h)) fun _ => rfl).symm.trans (Fintype.prod_sum_type _)
    simp only [Finset.sum_sigma']
    refine Finset.sum_bij'
      (fun n _ => ⟨(∑ h, m0 n h, ∑ h, m1 n h), m1 n, m0 n⟩)
      (fun x _ h => Sum.elim x.2.2 x.2.1 (e.symm h)) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_piAntidiag, Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal,
        Finset.mem_univ, implies_true, and_true] at hn ⊢
      exact (hsum n).symm.trans hn
    · rintro ⟨⟨p, q⟩, b, a⟩ hx
      simp only [Finset.mem_piAntidiag, Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal,
        Finset.mem_univ, implies_true, and_true] at hx ⊢
      rw [Fintype.sum_equiv e.symm _ (Sum.elim a b) fun _ => rfl, Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      exact (congrArg₂ (· + ·) hx.2.2 hx.2.1).trans hx.1
    · intro n _
      funext h
      obtain ⟨x | x, rfl⟩ := e.surjective h <;> rw [e.symm_apply_apply] <;> rfl
    · rintro ⟨⟨p, q⟩, b, a⟩ hx
      simp only [Finset.mem_piAntidiag, Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal,
        Finset.mem_univ, implies_true, and_true] at hx
      have ha : m0 (fun h => Sum.elim a b (e.symm h)) = a :=
        funext fun h => congrArg (Sum.elim a b) (e.symm_apply_apply (Sum.inl h))
      have hb : m1 (fun h => Sum.elim a b (e.symm h)) = b :=
        funext fun h => congrArg (Sum.elim a b) (e.symm_apply_apply (Sum.inr h))
      simp only [ha, hb, hx.2.1, hx.2.2]
    · intro n _
      rw [hprod n]
      exact congrArg (· • _) (mul_comm _ _)
  · simp only [dif_neg hc, smul_zero, Finset.sum_const_zero]

end split

end SkeinStructure.LoopExpansion.Beads

end
