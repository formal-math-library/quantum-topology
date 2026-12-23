import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.SweptBranches

/-!
# A triangle slid over the strip of a bent arc

In two drawings of bent arcs a triangle with two corners on the top is slid over the strip. Then
the top has the side between these corners in both, the third corner is the same crossing of the
rest, and the switched crossings are in the same order along the axis, so that parities of places
and the sum of the signs are kept and the ends of the top go with the slide.

## Main definitions

* `Link.FarArc.IsSlidTriangle`.

## Main results

* `Link.FarArc.IsSlidTriangle.mem_switched_iff`,
  `Link.FarArc.IsSlidTriangle.mem_switched_iff_of_sin_ne`, `Link.FarArc.IsSlidTriangle.fst_lt_iff`;
* `Link.FarArc.IsSlidTriangle.oddPlace_eq`, `Link.FarArc.IsSlidTriangle.switchedWrithe_eq`,
  `Link.FarArc.IsSlidTriangle.isTopEnd`.
-/

noncomputable section

open Set
open scoped ContDiff
open Real (sin cos)

namespace Canon

open LinkHomology
open LinkDiagram (isUpper)

/-- Of the slots of one strand at a crossing one is opposite to the other. -/
theorem LinkDiagram.eq_or_eq_opposite {D : LinkDiagram} {x y : Fin D.numCrossings × Fin 4}
    (h₁ : x.1 = y.1) (h₂ : isUpper x = isUpper y) : x = y ∨ x = D.opposite y := by
  obtain ⟨c, s⟩ := x
  obtain ⟨c', t⟩ := y
  obtain rfl : c = c' := h₁
  have h : ∀ s t : Fin 4, (![false, true, false, true] : Fin 4 → Bool) s =
      (![false, true, false, true] : Fin 4 → Bool) t → s = t ∨ s = t + 2 := by decide
  exact (h s t h₂).imp (congrArg (Prod.mk c)) (congrArg (Prod.mk c))

namespace Link.FarArc

variable {L : Link} (F : L.FarArc)

/-- The drawings differ over `U` by the slide of a triangle of which `a` is the side between the
top's corners and `C` the third corner, with sides at `k₁` and `k₂` to the ends of `a`; after it
the sides are `a'` and those at the opposite slots. -/
structure IsSlidTriangle {D D' : LinkDiagram} {K K' : Link} (V : D.Drawing K)
    (V' : D'.Drawing K') (U : Set (ℝ × ℝ)) (e : Fin D.numCrossings ≃ Fin D'.numCrossings)
    (a : Fin D.numCrossings × Fin 4) (a' : Fin D'.numCrossings × Fin 4)
    (C : Fin D.numCrossings) (k₁ k₂ : Fin 4) : Prop where
  strip : ∀ p ∈ U, |p.1| < F.radius
  mem_fst : a.1 ∈ F.switched V
  mem_edge : (D.edge a).1 ∈ F.switched V
  notMem : C ∉ F.switched V
  ne : a.1 ≠ (D.edge a).1
  fst_eq : a'.1 = e a.1
  fst_edge_eq : (D'.edge a').1 = e (D.edge a).1
  isUpper_eq : isUpper a' = isUpper a
  isUpper_edge : isUpper (D'.edge a') = isUpper a'
  isOutgoing_eq : D'.isOutgoing a' = D.isOutgoing a
  fst_edge₁ : (D.edge (C, k₁)).1 = a.1
  fst_edge₂ : (D.edge (C, k₂)).1 = (D.edge a).1
  fst_slid₁ : (D'.edge (e C, k₁ + 2)).1 = e (D.edge a).1
  fst_slid₂ : (D'.edge (e C, k₂ + 2)).1 = e a.1
  isUpper_ne : isUpper (C, k₁) ≠ isUpper (C, k₂)
  isUpper_ne_side : isUpper (D.edge (C, k₁)) ≠ isUpper a
  isPositive_fst : D'.isPositive (e a.1) = D.isPositive (D.edge a).1
  isPositive_edge : D'.isPositive (e (D.edge a).1) = D.isPositive a.1
  isPositive_eq : ∀ c, c ≠ a.1 → c ≠ (D.edge a).1 → D'.isPositive (e c) = D.isPositive c
  outside : ∀ c, c ≠ a.1 → c ≠ (D.edge a).1 → c ≠ C →
    V.crossingPoint c ∉ closure U ∧ V'.crossingPoint (e c) = V.crossingPoint c
  mem_U : ∀ c ∈ [a.1, (D.edge a).1, C], V.crossingPoint c ∈ U ∧ V'.crossingPoint (e c) ∈ U
  inside : ∀ y ∈ [a, (C, k₁), (C, k₂)], V.EdgeInside y U
  inside' : ∀ y ∈ [a', (e C, k₁ + 2), (e C, k₂ + 2)], V'.EdgeInside y U
  only : ∀ j, V.EdgeInside (C, j) (closure U) → j = k₁ ∨ j = k₂
  only' : ∀ j, V'.EdgeInside (e C, j) (closure U) → j = k₁ + 2 ∨ j = k₂ + 2

namespace IsSlidTriangle

variable {F} {a₀ b₀ θ θ' : ℝ} {d d' : ℝ → ℝ} {hd : ContDiff ℝ ∞ d} {hf : F.Fits θ d}
  {hd' : ContDiff ℝ ∞ d'} {hf' : F.Fits θ' d'} {D D' : LinkDiagram}
  {V : D.Drawing (F.bentLink θ d hd hf)} {V' : D'.Drawing (F.bentLink θ' d' hd' hf')}
  {U : Set (ℝ × ℝ)} {e : Fin D.numCrossings ≃ Fin D'.numCrossings}
  {a : Fin D.numCrossings × Fin 4} {a' : Fin D'.numCrossings × Fin 4}
  {C : Fin D.numCrossings} {k₁ k₂ : Fin 4}
  (h : F.IsSlidTriangle V V' U e a a' C k₁ k₂) (hT : F.IsTurnPair a₀ b₀)
  (hs : 0 < sin θ) (hs' : 0 < sin θ')

include h

theorem ne_C_fst : C ≠ a.1 := fun e' => h.notMem (e' ▸ h.mem_fst)

theorem ne_C_edge : C ≠ (D.edge a).1 := fun e' => h.notMem (e' ▸ h.mem_edge)

section Corners

variable (hn : sin θ ≠ 0) (hn' : sin θ' ≠ 0) (hsgn : 0 < sin θ ↔ 0 < sin θ')

include hT hn

/-- The side between the two corners of the top is on the upper or on the lower strands, as the
top is. -/
theorem isUpper_side_eq : isUpper a = decide (0 < sin θ) := by
  have hC : ¬F.OnArc (L := L) (V.slotStrand (C, k₁)).1 (V.slotStrand (C, k₁)).2 := fun hc =>
    h.notMem ((F.mem_switched_iff_onArc V).2 ⟨_, hc⟩)
  rw [← F.onArc_side_iff V h.strip (x := (C, k₁)) (h.inside _ (by simp))
    (h.mem_U _ (by simp)).1 (h.fst_edge₁ ▸ (h.mem_U _ (by simp)).1),
    hT.onArc_strand_iff_of_sin_ne F V hn (h.strip _ (h.fst_edge₁ ▸ (h.mem_U _ (by simp)).1)).le,
    h.fst_edge₁] at hC
  simp only [h.mem_fst, true_and] at hC
  exact Bool.eq_not_of_ne h.isUpper_ne_side.symm |>.trans (Bool.eq_not_of_ne hC ▸ Bool.not_not _)

include hn' hsgn

/-- The third corner stays where it was, and the corners of the top stay corners of the top, also
where the arc is bent downwards. -/
theorem slid_corners : e a.1 ∈ F.switched V' ∧ e (D.edge a).1 ∈ F.switched V' ∧
    e C ∉ F.switched V' ∧ V'.crossingPoint (e C) = V.crossingPoint C := by
  have hA := h.mem_U a.1 (by simp)
  have hB := h.mem_U (D.edge a).1 (by simp)
  have hC := h.mem_U C (by simp)
  have harc : ∀ {y : Fin D'.numCrossings × Fin 4}, V'.EdgeInside y U →
      V'.crossingPoint y.1 ∈ U → V'.crossingPoint (D'.edge y).1 ∈ U →
      ((D'.edge y).1 ∈ F.switched V' ∧ isUpper (D'.edge y) = decide (0 < sin θ) ↔
        y.1 ∈ F.switched V' ∧ isUpper y = decide (0 < sin θ)) := fun {y} hy h₁ h₂ => by
    simp only [hsgn]
    rw [← hT.onArc_strand_iff_of_sin_ne F V' hn' (h.strip _ h₂).le,
      ← hT.onArc_strand_iff_of_sin_ne F V' hn' (h.strip _ h₁).le]
    exact F.onArc_side_iff V' h.strip hy h₁ h₂
  have htop := harc (h.inside' a' (by simp)) (h.fst_eq ▸ hA.2) (h.fst_edge_eq ▸ hB.2)
  rw [h.isUpper_edge, h.isUpper_eq, h.isUpper_side_eq hT hn, h.fst_eq, h.fst_edge_eq] at htop
  simp only [and_true] at htop
  -- the crossing of the rest that was at `C` is one of the three
  obtain ⟨c', hc'⟩ := F.exists_crossingPoint_eq V'
    (q := V.crossingPoint C) (by simpa [F.mem_switched] using h.notMem)
  obtain ⟨c, rfl⟩ := e.surjective c'
  have hcorner : c = a.1 ∨ c = (D.edge a).1 ∨ c = C := by
    by_contra hno
    push Not at hno
    obtain ⟨hout, heq⟩ := h.outside c hno.1 hno.2.1 hno.2.2
    rw [← heq, hc'] at hout
    exact hout (subset_closure hC.1)
  have hrest : e c ∉ F.switched V' := fun hsw => by
    rw [F.mem_switched_congr V V' hc'] at hsw
    exact h.notMem hsw
  suffices hsw : e a.1 ∈ F.switched V' by
    obtain rfl : c = C := by
      rcases hcorner with rfl | rfl | rfl
      exacts [absurd hsw hrest, absurd (htop.2 hsw) hrest, rfl]
    exact ⟨hsw, htop.2 hsw, hrest, hc'⟩
  by_contra hA'
  have hB' : e (D.edge a).1 ∉ F.switched V' := mt htop.1 hA'
  have hC' : e C ∉ F.switched V' := fun hsw => by
    have h₁ := harc (h.inside' (e C, k₁ + 2) (by simp)) hC.2 (h.fst_slid₁ ▸ hB.2)
    have h₂ := harc (h.inside' (e C, k₂ + 2) (by simp)) hC.2 (h.fst_slid₂ ▸ hA.2)
    rw [h.fst_slid₁] at h₁
    rw [h.fst_slid₂] at h₂
    have hne : ∀ (u : Bool) (s t : Fin 4),
        ![false, true, false, true] s ≠ ![false, true, false, true] t →
        ![false, true, false, true] (s + 2) = u ∨ ![false, true, false, true] (t + 2) = u := by
      decide
    rcases hne (decide (0 < sin θ)) k₁ k₂ h.isUpper_ne with hu | hu
    · exact hB' (h₁.2 ⟨hsw, hu⟩).1
    · exact hA' (h₂.2 ⟨hsw, hu⟩).1
  -- three crossings of the rest over `U` would be at the one place of `C`
  have hat : ∀ {z}, V'.crossingPoint (e z) ∈ U → e z ∉ F.switched V' → z = c := fun {z} hzU hz => by
    obtain ⟨z₀, hz₀⟩ := F.exists_crossingPoint_eq V
      (q := V'.crossingPoint (e z)) (by simpa [F.mem_switched] using hz)
    have hz₀C : z₀ = C := by
      by_contra hne
      have hsw : z₀ ∉ F.switched V := fun hh => hz ((F.mem_switched_congr V V' hz₀.symm).2 hh)
      refine (h.outside z₀ (fun e' => hsw (e' ▸ h.mem_fst)) (fun e' => hsw (e' ▸ h.mem_edge))
        hne).1 ?_
      rw [hz₀]
      exact subset_closure hzU
    exact e.injective (V'.crossingPoint_injective (hz₀.symm.trans (hz₀C ▸ hc'.symm)))
  exact h.ne ((hat hA.2 hA').trans (hat hB.2 hB').symm)

/-- The switched crossings correspond, also where the arc is bent downwards. -/
theorem mem_switched_iff_of_sin_ne (c : Fin D.numCrossings) :
    e c ∈ F.switched V' ↔ c ∈ F.switched V := by
  obtain ⟨hA, hB, hC, -⟩ := h.slid_corners hT hn hn' hsgn
  by_cases h₁ : c = a.1
  · exact h₁ ▸ iff_of_true hA h.mem_fst
  by_cases h₂ : c = (D.edge a).1
  · exact h₂ ▸ iff_of_true hB h.mem_edge
  by_cases h₃ : c = C
  · exact h₃ ▸ iff_of_false hC h.notMem
  exact F.mem_switched_congr V V' (h.outside c h₁ h₂ h₃).2

end Corners

include hT hs

/-- The side between the two corners of the top is of the top. -/
theorem isUpper_side : isUpper a = true :=
  (h.isUpper_side_eq hT hs.ne').trans (decide_eq_true hs)

include hs'

/-- The switched crossings correspond. -/
theorem mem_switched_iff (c : Fin D.numCrossings) : e c ∈ F.switched V' ↔ c ∈ F.switched V :=
  h.mem_switched_iff_of_sin_ne hT hs.ne' hs'.ne' (iff_of_true hs hs') c

/-- Where the two bends agree, a place on the axis is on one side of the triangles. -/
theorem fst_lt_iff_corners {r : ℝ} (hr : cos θ + d r = cos θ' + d' r) :
    ∀ c, c = a.1 ∨ c = (D.edge a).1 →
      ((r < (V.crossingPoint c).1 ↔ r < (V.crossingPoint C).1) ∧
        (r < (V'.crossingPoint (e c)).1 ↔ r < (V.crossingPoint C).1)) := by
  obtain ⟨hA, hB, hC, hpt⟩ := h.slid_corners hT hs.ne' hs'.ne' (iff_of_true hs hs')
  have hmono : ∀ {E : LinkDiagram} {K : Link} {W : E.Drawing K}
      {x : Fin E.numCrossings × Fin 4}, W.EdgeInside x U → W.EdgeInside x (closure U) :=
    fun hx p hp => subset_closure (hx p hp)
  have hout : ∀ k : Fin 4, D'.isOutgoing (e C, k + 2) = !D.isOutgoing (C, k) := fun k => by
    rw [← D.isOutgoing_opposite (C, k)]
    simp only [LinkDiagram.isOutgoing, UnorientedDiagram.opposite,
      h.isPositive_eq C h.ne_C_fst h.ne_C_edge]
  have hup : ∀ k : Fin 4, isUpper (e C, k + 2) = isUpper (C, k) := fun k =>
    (LinkDiagram.isUpper_opposite (C, k) : isUpper (C, k + 2) = _)
  have hslot : ∀ s : Fin 4, s + 2 ≠ s ∧ s + 2 + 2 = s := by decide
  have hopp : ∀ {k k'}, isUpper (C, k) ≠ isUpper (C, k') →
      (∀ j, V.EdgeInside (C, j) (closure U) → j = k ∨ j = k') →
      ¬V.EdgeInside (D.opposite (C, k)) U := fun {k k'} hne honly hin => by
    rcases honly _ (hmono hin) with e' | e'
    · exact (hslot k).1 e'
    · exact hne ((LinkDiagram.isUpper_opposite (C, k)).symm.trans
        (congrArg (fun j => isUpper (C, j)) e'))
  have hopp' : ∀ {k k'}, isUpper (C, k) ≠ isUpper (C, k') →
      (∀ j, V'.EdgeInside (e C, j) (closure U) → j = k + 2 ∨ j = k' + 2) →
      ¬V'.EdgeInside (D'.opposite (e C, k + 2)) U := fun {k k'} hne honly hin => by
    rcases honly _ (hmono hin) with e' | e' <;> rw [(hslot k).2] at e'
    · exact (hslot k).1 e'.symm
    · exact hne ((congrArg (fun j => isUpper (C, j)) e').trans
        (LinkDiagram.isUpper_opposite (C, k')))
  obtain ⟨u₁, v₁⟩ := hT.fst_lt_iff_of_branch F V V' hs hs' h.strip
    (x := (C, k₁)) (x' := (e C, k₁ + 2)) h.notMem hC hpt (h.mem_U C (by simp)).1 (hup k₁)
    (hout k₁) (h.inside _ (by simp)) (h.inside' _ (by simp)) (h.fst_edge₁ ▸ h.mem_fst)
    (h.fst_edge₁ ▸ (h.mem_U _ (by simp)).1) (h.fst_slid₁ ▸ hB)
    (h.fst_slid₁ ▸ (h.mem_U _ (by simp)).2) (hopp h.isUpper_ne h.only)
    (hopp' h.isUpper_ne h.only')
    (by rw [h.fst_slid₁, h.fst_edge₁]; exact h.isPositive_edge) hr
  obtain ⟨u₂, v₂⟩ := hT.fst_lt_iff_of_branch F V V' hs hs' h.strip
    (x := (C, k₂)) (x' := (e C, k₂ + 2)) h.notMem hC hpt (h.mem_U C (by simp)).1 (hup k₂)
    (hout k₂) (h.inside _ (by simp)) (h.inside' _ (by simp)) (h.fst_edge₂ ▸ h.mem_edge)
    (h.fst_edge₂ ▸ (h.mem_U _ (by simp)).1) (h.fst_slid₂ ▸ hA)
    (h.fst_slid₂ ▸ (h.mem_U _ (by simp)).2)
    (hopp h.isUpper_ne.symm fun j hj => (h.only j hj).symm)
    (hopp' h.isUpper_ne.symm fun j hj => (h.only' j hj).symm)
    (by rw [h.fst_slid₂, h.fst_edge₂]; exact h.isPositive_fst) hr
  simp only [h.fst_edge₁, h.fst_edge₂, h.fst_slid₁, h.fst_slid₂] at u₁ v₁ u₂ v₂
  rintro c (rfl | rfl)
  exacts [⟨u₁.symm, v₂.symm⟩, ⟨u₂.symm, v₁.symm⟩]

/-- The switched crossings keep their order along the axis. -/
theorem fst_lt_iff {c c' : Fin D.numCrossings} (hc : c ∈ F.switched V)
    (hc' : c' ∈ F.switched V) :
    (V'.crossingPoint (e c)).1 < (V'.crossingPoint (e c')).1 ↔
      (V.crossingPoint c).1 < (V.crossingPoint c').1 := by
  obtain ⟨hA, hB, -, -⟩ := h.slid_corners hT hs.ne' hs'.ne' (iff_of_true hs hs')
  have hpt : ∀ {z}, z ∈ F.switched V → z ≠ a.1 → z ≠ (D.edge a).1 →
      V'.crossingPoint (e z) = V.crossingPoint z :=
    fun hz h₁ h₂ => (h.outside _ h₁ h₂ fun e' => h.notMem (e' ▸ hz)).2
  -- a corner against another crossing
  have hmixed : ∀ {z k}, z ∈ F.switched V → z ≠ a.1 → z ≠ (D.edge a).1 →
      (k = a.1 ∨ k = (D.edge a).1) →
      ((V'.crossingPoint (e z)).1 < (V'.crossingPoint (e k)).1 ↔
        (V.crossingPoint z).1 < (V.crossingPoint k).1) ∧
      ((V'.crossingPoint (e k)).1 < (V'.crossingPoint (e z)).1 ↔
        (V.crossingPoint k).1 < (V.crossingPoint z).1) := by
    intro z k hz h₁ h₂ hk
    have hp := hpt hz h₁ h₂
    have hy := hT.eq_height_of_mem_switched V hz
    have hy' := hT.eq_height_of_mem_switched V' ((h.mem_switched_iff hT hs hs' z).2 hz)
    rw [hp, hy] at hy'
    obtain ⟨u, v⟩ := h.fst_lt_iff_corners hT hs hs' (r := (V.crossingPoint z).1)
      (mul_left_cancel₀ F.height_ne_zero hy') k hk
    have hmem : k ∈ F.switched V := by
      rcases hk with rfl | rfl
      exacts [h.mem_fst, h.mem_edge]
    have hzk : z ≠ k := by rcases hk with rfl | rfl <;> assumption
    have hne : (V.crossingPoint z).1 ≠ (V.crossingPoint k).1 := fun e' =>
      hzk (hT.crossingPoint_fst_injOn V hz hmem e')
    have hne' : (V'.crossingPoint (e z)).1 ≠ (V'.crossingPoint (e k)).1 := fun e' =>
      hzk (e.injective (hT.crossingPoint_fst_injOn V' ((h.mem_switched_iff hT hs hs' z).2 hz)
        ((h.mem_switched_iff hT hs hs' k).2 hmem) e'))
    rw [hp] at hne' ⊢
    refine ⟨v.trans u.symm, ?_⟩
    rw [← not_iff_not, not_lt, not_lt, hne'.le_iff_lt, hne.le_iff_lt]
    exact v.trans u.symm
  -- the two corners
  have hpair : ((V'.crossingPoint (e a.1)).1 < (V'.crossingPoint (e (D.edge a).1)).1 ↔
      (V.crossingPoint a.1).1 < (V.crossingPoint (D.edge a).1).1) ∧
      ((V'.crossingPoint (e (D.edge a).1)).1 < (V'.crossingPoint (e a.1)).1 ↔
      (V.crossingPoint (D.edge a).1).1 < (V.crossingPoint a.1).1) := by
    obtain ⟨-, hn⟩ := hT.isTopNext_of_side F V hs h.strip h.mem_fst (h.isUpper_side hT hs)
      (h.inside a (by simp))
    obtain ⟨-, hn'⟩ := hT.isTopNext_of_side F V' hs' h.strip (x := a')
      (h.fst_eq ▸ hA) (h.isUpper_eq.trans (h.isUpper_side hT hs)) (h.inside' a' (by simp))
    rw [h.isOutgoing_eq, h.fst_eq, h.fst_edge_eq] at hn'
    cases ho : D.isOutgoing a <;> rw [ho] at hn hn' <;>
      simp only [Bool.false_eq_true, if_false, if_true] at hn hn' <;>
      have l := (hT.topTime_lt_iff hs V hn.mem hn.mem').1 hn.lt <;>
      have l' := (hT.topTime_lt_iff hs' V' hn'.mem hn'.mem').1 hn'.lt <;>
      rcases mul_pos_iff.1 l with ⟨p₁, q₁⟩ | ⟨p₁, q₁⟩ <;>
      rcases mul_pos_iff.1 l' with ⟨p₂, q₂⟩ | ⟨p₂, q₂⟩ <;>
      constructor <;> constructor <;> intro hlt <;> linarith
  by_cases h₁ : c = a.1
  · by_cases h₂ : c' = a.1
    · subst h₁ h₂
      simp
    by_cases h₃ : c' = (D.edge a).1
    · subst h₁ h₃
      exact hpair.1
    exact (hmixed hc' h₂ h₃ (.inl h₁)).2
  by_cases h₁' : c = (D.edge a).1
  · by_cases h₂ : c' = a.1
    · subst h₁' h₂
      exact hpair.2
    by_cases h₃ : c' = (D.edge a).1
    · subst h₁' h₃
      simp
    exact (hmixed hc' h₂ h₃ (.inr h₁')).2
  by_cases h₂ : c' = a.1
  · exact (hmixed hc h₁ h₁' (.inl h₂)).1
  by_cases h₃ : c' = (D.edge a).1
  · exact (hmixed hc h₁ h₁' (.inr h₃)).1
  rw [hpt hc h₁ h₁', hpt hc' h₂ h₃]

/-- The switched crossings keep the parity of their places. -/
theorem oddPlace_eq {c : Fin D.numCrossings} (hc : c ∈ F.switched V) :
    F.oddPlace V' (e c) = F.oddPlace V c := by
  have hmap : F.switched V' = (F.switched V).map e.toEmbedding := by
    ext z
    rw [Finset.mem_map_equiv, ← h.mem_switched_iff hT hs hs', e.apply_symm_apply]
  refine decide_eq_decide.2 (Iff.of_eq (congrArg Odd ?_))
  rw [hmap, Finset.filter_map, Finset.card_map]
  exact congrArg Finset.card
    (Finset.filter_congr fun z hz => by simpa using h.fst_lt_iff hT hs hs' hz hc)

omit hs' in
/-- The two corners of the top are at places of both parities. -/
theorem oddPlace_ne : F.oddPlace V a.1 ≠ F.oddPlace V (D.edge a).1 := by
  obtain ⟨-, hn⟩ := hT.isTopNext_of_side F V hs h.strip h.mem_fst (h.isUpper_side hT hs)
    (h.inside a (by simp))
  cases ho : D.isOutgoing a <;> rw [ho] at hn
  exacts [(hT.oddPlace_ne_of_isTopNext hs V hn).symm, hT.oddPlace_ne_of_isTopNext hs V hn]

/-- The sum of the signs of the switched crossings is kept. -/
theorem switchedWrithe_eq : F.switchedWrithe V' = F.switchedWrithe V := by
  refine (Finset.sum_equiv ((Equiv.swap a.1 (D.edge a).1).trans e) (fun c => ?_) fun c _ => ?_).symm
  · rw [Equiv.trans_apply, h.mem_switched_iff hT hs hs']
    rcases eq_or_ne c a.1 with rfl | h₁
    · simp [h.mem_fst, h.mem_edge]
    rcases eq_or_ne c (D.edge a).1 with rfl | h₂
    · simp [h.mem_fst, h.mem_edge]
    rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  · rw [Equiv.trans_apply]
    rcases eq_or_ne c a.1 with rfl | h₁
    · rw [Equiv.swap_apply_left, h.isPositive_edge]
    rcases eq_or_ne c (D.edge a).1 with rfl | h₂
    · rw [Equiv.swap_apply_right, h.isPositive_fst]
    rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂, h.isPositive_eq c h₁ h₂]

/-- The ends of the top are off the sides of the triangles and go with the slide. -/
theorem isTopEnd {o : Bool} {p : MarkedPoint D.toUnorientedDiagram}
    {p' : MarkedPoint D'.toUnorientedDiagram} (hp : F.IsTopEnd V o p)
    (hp' : F.IsTopEnd V' o p') :
    ∃ y y', p = .inl y ∧ p' = .inl y' ∧
      (y = D.opposite a ∧ y' = D'.opposite a' ∨
        y = D.opposite (D.edge a) ∧ y' = D'.opposite (D'.edge a') ∨
        (y.1 ≠ a.1 ∧ y.1 ≠ (D.edge a).1 ∧ y.1 ≠ C) ∧ y' = (e y.1, y.2)) := by
  obtain ⟨c, hc, hext, rfl⟩ := hp
  obtain ⟨c', hc', hext', rfl⟩ := hp'
  obtain ⟨z, rfl⟩ := e.surjective c'
  have hz := (h.mem_switched_iff hT hs hs' z).1 hc'
  have hec := (h.mem_switched_iff hT hs hs' c).2 hc
  obtain rfl : z = c := by
    have hle : ∀ {u v}, u ∈ F.switched V → v ∈ F.switched V →
        F.topTime V' (e u) ≤ F.topTime V' (e v) → F.topTime V u ≤ F.topTime V v :=
      fun {u v} hu hv hle => not_lt.1 fun hlt => hle.not_gt
        ((hT.topTime_lt_iff_of_fst_lt_iff hs V hs' V' hv hu
          ((h.mem_switched_iff hT hs hs' v).2 hv) ((h.mem_switched_iff hT hs hs' u).2 hu)
          (h.fst_lt_iff hT hs hs' hv hu) (h.fst_lt_iff hT hs hs' hu hv)).2 hlt)
    refine hT.topTime_injOn hs V hz hc ?_
    have h₁ := hext z hz
    have h₂ := hext' (e c) hec
    cases o
    · exact le_antisymm (hle hz hc h₂) h₁
    · exact le_antisymm h₁ (hle hc hz h₂)
  -- an end of the top is not a slot of a side
  have hend : ∀ {E : LinkDiagram} {φ : ℝ} {f : ℝ → ℝ} {hf₁ : ContDiff ℝ ∞ f}
      {hf₂ : F.Fits φ f} {W : E.Drawing (F.bentLink φ f hf₁ hf₂)} {k : Fin E.numCrossings}
      {x : Fin E.numCrossings × Fin 4}, 0 < sin φ → k ∈ F.switched W →
      (∀ w ∈ F.switched W,
        if o then F.topTime W w ≤ F.topTime W k else F.topTime W k ≤ F.topTime W w) →
      W.EdgeInside x U → x.1 = k → isUpper x = true →
      (k, if o then E.outSlot k true else E.inSlot k true) = E.opposite x := by
    intro E φ f hf₁ hf₂ W k x hφ hk hmax hin hx hu
    refine (LinkDiagram.eq_or_eq_opposite (D := E) hx.symm (by
      rw [hu]; cases o <;> simp [LinkDiagram.isUpper_inSlot, LinkDiagram.isUpper_outSlot])
      ).resolve_left fun hk' => ?_
    rw [← hk'] at hin
    cases o
    · obtain ⟨w, hw, -⟩ := hT.exists_isTopNext_of_edgeInside_inSlot hφ W h.strip hk hin
      exact ((hmax w hw.mem).trans_lt' hw.lt).false
    · obtain ⟨w, hw, -⟩ := hT.exists_isTopNext_of_edgeInside hφ W h.strip hk hin
      exact ((hmax w hw.mem').trans_lt' hw.lt).false
  refine ⟨_, _, rfl, rfl, ?_⟩
  have hup := h.isUpper_side hT hs
  have hup' : isUpper a' = true := h.isUpper_eq.trans hup
  obtain ⟨⟨-, hupB⟩, -⟩ := hT.isTopNext_of_side F V hs h.strip h.mem_fst hup (h.inside a (by simp))
  rcases eq_or_ne z a.1 with rfl | h₁
  · exact .inl ⟨hend hs hz hext (h.inside a (by simp)) rfl hup,
      hend hs' hc' hext' (h.inside' a' (by simp)) h.fst_eq hup'⟩
  rcases eq_or_ne z (D.edge a).1 with rfl | h₂
  · exact .inr (.inl ⟨hend hs hz hext ((V.edgeInside_edge a U).2 (h.inside a (by simp))) rfl hupB,
      hend hs' hc' hext' ((V'.edgeInside_edge a' U).2 (h.inside' a' (by simp))) h.fst_edge_eq
        (h.isUpper_edge.trans hup')⟩)
  refine .inr (.inr ⟨⟨h₁, h₂, fun e' => h.notMem (e' ▸ hz)⟩, Prod.ext rfl ?_⟩)
  simp only [LinkDiagram.outSlot, LinkDiagram.inSlot, h.isPositive_eq z h₁ h₂]

end IsSlidTriangle

end Link.FarArc

end Canon

end
