import Canon.Other.Proofs.Knot.Diagram.Smoothing
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.ColouredProjection

/-!
# Coloured codes of a smoothing

A code of a smoothed crossing has the crossings of the code but one, some strands being run
backwards, and its edges are the runs through the smoothed crossing. When the colours are read on
the points of space and only strands of one colour take part in the smoothing, it has the colours
of the code, and its new free circles have that colour.

## Main result

* `Canon.LinkDiagram.exists_isBypassCode`
-/

noncomputable section

namespace Canon

variable {κ : Type}

namespace Link

/-- The colours of the points of space are constant on each component. -/
def IsColouredBy (L : Link) (χ : EuclideanSpace ℝ (Fin 3) → κ) : Prop :=
  ∀ i t, χ (L.curve i t) = χ (L.curve i 0)

/-- Each component of `L` of another colour than `k₀` is a component of `M` run forwards. -/
def KeepsColours (L M : Link) (χ : EuclideanSpace ℝ (Fin 3) → κ) (k₀ : κ) : Prop :=
  ∀ i, χ (L.curve i 0) ≠ k₀ →
    ∃ (j : Fin M.numComponents) (g : CircleReparam), ∀ t, M.curve j (g.toFun t) = L.curve i t

lemma KeepsColours.refl (L : Link) (χ : EuclideanSpace ℝ (Fin 3) → κ) (k₀ : κ) :
    L.KeepsColours L χ k₀ :=
  fun i _ => ⟨i, CircleReparam.id, fun _ => rfl⟩

/-- Of a colour other than `k₀`, a kept link has no more components without visits, as long as
the visits of the other link are at points of its own visits or of colour `k₀`. -/
lemma count_unvisited_le [DecidableEq κ] {L M : Link} {χ : EuclideanSpace ℝ (Fin 3) → κ} {k₀ : κ}
    (hM : M.IsColouredBy χ) (h : L.KeepsColours M χ k₀) {C C' : Type*}
    {v : C → Fin L.numComponents × ℝ} {w : C' → Fin M.numComponents × ℝ}
    (hvw : ∀ x, χ (M.curve (w x).1 (w x).2) = k₀ ∨
      ∃ y, L.curve (v y).1 (v y).2 = M.curve (w x).1 (w x).2)
    {k : κ} (hk : k ≠ k₀) :
    ((unvisited v).val.map fun i => χ (L.curve i 0)).count k ≤
      ((unvisited w).val.map fun i => χ (M.curve i 0)).count k := by
  simp only [Multiset.count_map, ← Finset.filter_val, ← Finset.card_def]
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  choose j g hg using h
  have hne : ∀ a : {i // i ∈ (unvisited v).filter fun i => k = χ (L.curve i 0)},
      χ (L.curve a.1 0) ≠ k₀ := fun a => by rw [← (Finset.mem_filter.1 a.2).2]; exact hk
  have hrange : ∀ a t, ∃ u, M.curve (j a.1 (hne a)) t = L.curve a.1 u := fun a t =>
    ⟨(g a.1 (hne a)).symm.toFun t,
      (congrArg (M.curve (j a.1 (hne a))) ((g a.1 (hne a)).toFun_symm t)).symm.trans
        (hg a.1 (hne a) _)⟩
  refine Fintype.card_le_of_injective (fun a => ⟨j a.1 (hne a), Finset.mem_filter.2 ⟨?_, ?_⟩⟩)
    fun a b hab => Subtype.ext ?_
  · refine mem_unvisited.2 fun x hx => ?_
    obtain ⟨u, hu⟩ := hrange a (w x).2
    rw [← hx] at hu
    rcases hvw x with h₀ | ⟨y, hy⟩
    · refine hk ?_
      rw [← h₀, hM, hx, ← hM _ ((g a.1 (hne a)).toFun 0), hg]
      exact (Finset.mem_filter.1 a.2).2
    · exact mem_unvisited.1 (Finset.mem_filter.1 a.2).1 y
        (L.eq_imp _ _ _ _ (hy.trans hu)).1
  · rw [← hM _ ((g a.1 (hne a)).toFun 0), hg]
    exact (Finset.mem_filter.1 a.2).2
  · obtain ⟨u, hu⟩ := hrange b ((g a.1 (hne a)).toFun 0)
    rw [← show j a.1 (hne a) = j b.1 (hne b) from congrArg Subtype.val hab, hg] at hu
    exact (L.eq_imp _ _ _ _ hu).1

end Link

namespace LinkDiagram

variable {D : LinkDiagram} {c : Fin D.numCrossings}

/-- The slot of a code without the crossing `c` at a slot away from `c`: a half-turn on at the
crossings whose lower strand is run backwards. -/
def movedSlot {E : LinkDiagram} (e : {d // d ≠ c} ≃ Fin E.numCrossings)
    (r : Fin D.numCrossings × Bool → Bool) (x : {x : Fin D.numCrossings × Fin 4 // x.1 ≠ c}) :
    Fin E.numCrossings × Fin 4 :=
  (e ⟨x.1.1, x.2⟩, x.1.2 + if r (x.1.1, false) then 2 else 0)

lemma isUpper_movedSlot {E : LinkDiagram} (e : {d // d ≠ c} ≃ Fin E.numCrossings)
    (r : Fin D.numCrossings × Bool → Bool) (x : {x : Fin D.numCrossings × Fin 4 // x.1 ≠ c}) :
    isUpper (movedSlot e r x) = isUpper x.1 := by
  obtain ⟨⟨d, s⟩, hd⟩ := x
  unfold isUpper movedSlot
  fin_cases s <;> cases r (d, false) <;> rfl

/-- The coloured code `E` is the coloured code `D` smoothed by `b` at `c`, the visits marked by
`r` being run backwards: its edges are the runs through the smoothed crossing, colours are kept,
only strands of colour `k₀` run backwards, and the new circles have colour `k₀`. -/
structure IsBypassCode (D E : LinkDiagram) [D.Colouring κ] [E.Colouring κ] (k₀ : κ)
    (c : Fin D.numCrossings) (b : Bool) (e : {d // d ≠ c} ≃ Fin E.numCrossings)
    (r : Fin D.numCrossings × Bool → Bool) : Prop where
  edge : ∀ x, E.edge (movedSlot e r x) = movedSlot e r (D.bypassPerm c b x)
  colour : ∀ x, E.colour (movedSlot e r x) = D.colour x.1
  sign : ∀ d, E.isPositive (e d) = (D.isPositive d.1 ^^ (r (d.1, true) ^^ r (d.1, false)))
  reversed : ∀ x : Fin D.numCrossings × Fin 4, x.1 ≠ c → r (x.1, isUpper x) = true →
    D.colour x = k₀
  circles : E.circleColours = D.circleColours + Multiset.replicate (D.loopsAt c b) k₀

/-- Multisets of one size that agree off one element are equal. -/
lemma eq_of_count_eq_of_card_eq [DecidableEq κ] {s t : Multiset κ} {k₀ : κ}
    (h : ∀ k, k ≠ k₀ → s.count k = t.count k) (hcard : s.card = t.card) : s = t := by
  have hoff : s.filter (fun k => ¬k = k₀) = t.filter fun k => ¬k = k₀ := by
    ext k
    by_cases hk : k = k₀
    · simp [hk]
    · simp [hk, h k hk]
  have key : ∀ u : Multiset κ,
      Multiset.replicate (u.count k₀) k₀ + u.filter (fun k => ¬k = k₀) = u := fun u => by
    rw [← Multiset.filter_eq', Multiset.filter_add_not (fun k => k = k₀)]
  have hs := congrArg Multiset.card (key s)
  have ht := congrArg Multiset.card (key t)
  rw [Multiset.card_add, Multiset.card_replicate] at hs ht
  rw [← key s, ← key t, hoff]
  congr 2
  rw [hoff] at hs
  omega

variable [D.Colouring κ]

/-- Let the code `D` of `L` be coloured by the colours of points, and let `M` have a code whose
crossings are those away from `c`, at the same points, and whose edges are the runs through the
smoothed crossing. If the components of other colours than `k₀` are common to the two links and
the strands at `c` have colour `k₀`, that code is coloured by the points as the smoothing. -/
theorem exists_isBypassCode {L M : Link} {χ : EuclideanSpace ℝ (Fin 3) → κ} {k₀ : κ}
    (hL : L.IsColouredBy χ) (hM : M.IsColouredBy χ) (hLM : L.KeepsColours M χ k₀)
    (hML : M.KeepsColours L χ k₀) {v : Fin D.numCrossings × Bool → Fin L.numComponents × ℝ}
    (hcol : ∀ x, D.colour x = χ (L.curve (v (x.1, isUpper x)).1 0))
    (hcirc : D.circleColours = (Link.unvisited v).val.map fun i => χ (L.curve i 0))
    (hc : ∀ o, χ (L.curve (v (c, o)).1 0) = k₀) {E : LinkDiagram} (hE : E.IsProjectionOf M)
    {w : Fin E.numCrossings × Bool → Fin M.numComponents × ℝ} (hw : M.IsCrossingList w)
    (hwE : E.FollowsOrder w)
    (hfreeM : E.numFreeCircles = Nat.card {i : Fin M.numComponents // ∀ x, (w x).1 ≠ i})
    (hsign : ∀ d, (E.isPositive d = true ↔ 0 < Link.planeCross
      (deriv (M.shadow (w (d, true)).1) (w (d, true)).2)
      (deriv (M.shadow (w (d, false)).1) (w (d, false)).2)))
    {b : Bool} {e : {d // d ≠ c} ≃ Fin E.numCrossings} {r : Fin D.numCrossings × Bool → Bool}
    (hfree : E.numFreeCircles = D.numFreeCircles + D.loopsAt c b)
    (hpt : ∀ d o, M.curve (w (e d, o)).1 (w (e d, o)).2 = L.curve (v (d.1, o)).1 (v (d.1, o)).2)
    (hedge : ∀ x, E.edge (movedSlot e r x) = movedSlot e r (D.bypassPerm c b x))
    (hpos : ∀ d, E.isPositive (e d) = (D.isPositive d.1 ^^ (r (d.1, true) ^^ r (d.1, false))))
    (hr : ∀ y : Fin D.numCrossings × Bool, y.1 ≠ c → r y = true →
      χ (L.curve (v y).1 0) = k₀) :
    ∃ _ : E.Colouring κ, E.IsColouredProjection M (fun i => χ (M.curve i 0)) ∧
      IsBypassCode D E k₀ c b e r := by
  classical
  obtain ⟨inst, hE', hc', hcirc'⟩ :=
    hE.exists_colouring_of_crossingList (fun i => χ (M.curve i 0)) hw hwE hfreeM hsign
  refine ⟨inst, hE', hedge, fun x => ?_, hpos, fun x hx h => by rw [hcol]; exact hr _ hx h, ?_⟩
  · rw [hc', hcol, isUpper_movedSlot, ← hL (v (x.1.1, isUpper x.1)).1 (v (x.1.1, isUpper x.1)).2,
      ← hM, ← hpt ⟨x.1.1, x.2⟩]
    rfl
  refine eq_of_count_eq_of_card_eq (k₀ := k₀) (fun k hk => ?_) ?_
  · rw [Multiset.count_add, Multiset.count_replicate, if_neg (Ne.symm hk), add_zero, hcirc, hcirc']
    refine le_antisymm (Link.count_unvisited_le hL hML (fun y => ?_) hk)
      (Link.count_unvisited_le hM hLM (fun y => .inr ⟨((e.symm y.1).1, y.2), ?_⟩) hk)
    · by_cases hy : y.1 = c
      · exact .inl (by rw [hL, show y = (c, y.2) from Prod.ext hy rfl]; exact hc _)
      · exact .inr ⟨(e ⟨y.1, hy⟩, y.2), hpt ⟨y.1, hy⟩ y.2⟩
    · rw [← hpt, e.apply_symm_apply]
  · rw [Multiset.card_add, Multiset.card_replicate, card_circleColours, card_circleColours, hfree]

end LinkDiagram

end Canon
