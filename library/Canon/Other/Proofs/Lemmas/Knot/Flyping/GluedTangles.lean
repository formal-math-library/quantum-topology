import Canon.Other.Proofs.Knot.Diagram.Flype
import Canon.Other.Proofs.Lemmas.Knot.DiagramIso
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SumLabelling

/-!
# Recognising a closure of tangles

A tangle code is fitted to a code of a diagram when every slot and end has a slot of the diagram
as its label, compatibly with the edges, and a height which is strictly monotone along every edge
that has an end, rising in the direction that the diagram gives to the label. Joining two ends of
one height, with labels the two ends of one edge, keeps a fitting and makes no free circle; so a
closure of fitted tangles is the diagram itself.

## Main results

* `Canon.UnorientedVirtualTangleDiagram.Fitting.isIso_numeratorClosure`
* `Canon.UnorientedVirtualTangleDiagram.Fitting.sum`
-/

namespace Canon.UnorientedVirtualTangleDiagram

open Sum Function

variable {b b' : ℕ} {D : UnorientedDiagram} {up : Fin D.numCrossings × Fin 4 → Prop}

/-- A label and a height at each place of a tangle code, compatible with the edges of `D` and
with the direction `up` on them. -/
structure Fitting (T : UnorientedVirtualTangleDiagram b) (D : UnorientedDiagram)
    (up : Fin D.numCrossings × Fin 4 → Prop) where
  /-- The slot of `D` at each place. -/
  label : T.Place → Fin D.numCrossings × Fin 4
  /-- The height of each place. -/
  height : T.Place → ℤ
  label_edge : ∀ x, label (T.edge x) = D.edge (label x)
  step : ∀ x, (∃ i, x = inr i ∨ T.edge x = inr i) →
    height x ≠ height (T.edge x) ∧ (height x < height (T.edge x) ↔ up (label x))

/-- The edges of a code with its ends renumbered, read before the renumbering. -/
theorem map_edge_renumberEnds (T : UnorientedVirtualTangleDiagram b) (σ : Fin b ≃ Fin b')
    (x : (Fin T.numCrossings × Fin 4) ⊕ Fin b') :
    Sum.map id σ.symm ((T.renumberEnds σ).edge x) = T.edge (Sum.map id σ.symm x) := by
  show Sum.map id σ.symm (Sum.map id σ (T.edge (Sum.map id σ.symm x))) = _
  rcases T.edge _ with c | j <;> simp

/-- The edges of two codes drawn apart, read in the two codes. -/
theorem symm_edge_juxtapose (T : UnorientedVirtualTangleDiagram b)
    (S : UnorientedVirtualTangleDiagram b')
    (x : (Fin (T.numCrossings + S.numCrossings) × Fin 4) ⊕ Fin (b + b')) :
    (juxtaposeEquiv _ _ b b').symm ((T.juxtapose S).edge x) =
      Sum.map T.edge S.edge ((juxtaposeEquiv _ _ b b').symm x) := by
  show (juxtaposeEquiv _ _ b b').symm (juxtaposeEquiv _ _ b b' _) = _
  rw [Equiv.symm_apply_apply]
  rfl

namespace Fitting

/-- Two places can be joined: they have one height and the labels of the two ends of one edge. -/
def Meets {T : UnorientedVirtualTangleDiagram b} {S : UnorientedVirtualTangleDiagram b'}
    (F : Fitting T D up) (G : Fitting S D up) (i : Fin b) (j : Fin b') : Prop :=
  G.height (inr j) = F.height (inr i) ∧ G.label (inr j) = D.edge (F.label (inr i))

/-- The direction of increasing level along the edges of a code. -/
abbrev Rising (D : UnorientedDiagram) (lev : Fin D.numCrossings × Fin 4 → ℤ)
    (z : Fin D.numCrossings × Fin 4) : Prop :=
  lev z < lev (D.edge z)

/-- A fitting for the direction of increasing level: it is enough that along every edge with an
end the level of the label lies weakly behind the height. -/
def ofLevel {T : UnorientedVirtualTangleDiagram b} (lev : Fin D.numCrossings × Fin 4 → ℤ)
    (label : T.Place → Fin D.numCrossings × Fin 4) (height : T.Place → ℤ)
    (label_edge : ∀ x, label (T.edge x) = D.edge (label x))
    (behind : ∀ x, (∃ i, x = inr i ∨ T.edge x = inr i) →
      lev (label x) ≤ height x ∧ height x < height (T.edge x) ∨
        height x ≤ lev (label x) ∧ height (T.edge x) < height x) :
    Fitting T D (Rising D lev) where
  label := label
  height := height
  label_edge := label_edge
  step x hx := by
    have h := behind x hx
    have h' := behind (T.edge x) (hx.imp fun i hi => by rw [T.edge_edge]; exact hi.symm)
    rw [T.edge_edge, label_edge] at h'
    refine ⟨fun e => by rw [e] at h; omega, ?_⟩
    show _ ↔ lev (label x) < lev (D.edge (label x))
    omega

/-- The tangle turned over is fitted with the same labels, read through the turn. -/
def turnOver {T : UnorientedVirtualTangleDiagram 4} (F : Fitting T D up) :
    Fitting T.turnOver D up where
  label x := F.label (Sum.map (fun z : Fin T.numCrossings × Fin 4 => (z.1, 1 - z.2)) Fin.rev x)
  height x := F.height (Sum.map (fun z : Fin T.numCrossings × Fin 4 => (z.1, 1 - z.2)) Fin.rev x)
  label_edge x := by
    refine (congrArg F.label ?_).trans (F.label_edge _)
    exact (Equiv.sumCongr (Equiv.prodCongr (Equiv.refl (Fin T.numCrossings)) (Equiv.subLeft 1))
      Fin.revPerm).apply_symm_apply _
  step x hx := by
    have e : Sum.map (fun z : Fin T.numCrossings × Fin 4 => (z.1, 1 - z.2)) Fin.rev
        (T.turnOver.edge x) =
        T.edge (Sum.map (fun z : Fin T.numCrossings × Fin 4 => (z.1, 1 - z.2)) Fin.rev x) :=
      (Equiv.sumCongr (Equiv.prodCongr (Equiv.refl (Fin T.numCrossings)) (Equiv.subLeft 1))
        Fin.revPerm).apply_symm_apply _
    obtain ⟨i, hi⟩ := hx
    let t := Sum.map (fun z : Fin T.numCrossings × Fin 4 => (z.1, 1 - z.2)) (Fin.rev (n := 4))
    have := F.step (t x) ⟨Fin.rev i,
      hi.imp (congrArg t) fun h => e.symm.trans (congrArg t h)⟩
    exact ⟨fun h => this.1 (h.trans (congrArg F.height e)),
      (iff_of_eq (congrArg (F.height (t x) < ·) (congrArg F.height e))).trans this.2⟩

/-- Joining two ends that meet keeps a fitting. -/
def joinLastEnds {J : UnorientedVirtualTangleDiagram (b + 2)} (F : Fitting J D up)
    (h : F.Meets F ⟨b, by omega⟩ ⟨b + 1, by omega⟩) : Fitting J.joinLastEnds D up where
  label x := F.label (keepEnds _ x)
  height x := F.height (keepEnds _ x)
  label_edge x := by
    refine (congrArg F.label (keepEnds_edge_joinLastEnds (J := J) x)).trans ?_
    show F.label (J.throughJoin x) = D.edge (F.label (keepEnds _ x))
    unfold throughJoin
    set k := keepEnds J.numCrossings x
    dsimp only
    split_ifs with h₁ h₂
    · rw [F.label_edge, h.2, D.edge_edge, ← h₁, F.label_edge]
    · have := congrArg D.edge h.2
      rw [D.edge_edge] at this
      rw [F.label_edge, ← this, D.edge_edge, ← h₂, F.label_edge]
    · exact F.label_edge k
  step x hx := by
    show F.height (keepEnds _ x) ≠ F.height (keepEnds _ (J.joinLastEnds.edge x)) ∧
      (F.height (keepEnds _ x) < F.height (keepEnds _ (J.joinLastEnds.edge x)) ↔
        up (F.label (keepEnds _ x)))
    have hk := keepEnds_edge_joinLastEnds (J := J) x
    obtain ⟨i, hi⟩ := hx
    have hi' : keepEnds _ x = inr (Fin.castAdd 2 i) ∨ J.throughJoin x = inr (Fin.castAdd 2 i) :=
      hi.imp (fun e => congrArg (keepEnds _) e) fun e => hk.symm.trans (congrArg (keepEnds _) e)
    suffices F.height (keepEnds _ x) ≠ F.height (J.throughJoin x) ∧
        (F.height (keepEnds _ x) < F.height (J.throughJoin x) ↔ up (F.label (keepEnds _ x))) by
      simpa only [← hk] using this
    unfold throughJoin at hi' ⊢
    set k := keepEnds J.numCrossings x
    dsimp only at hi' ⊢
    have through : ∀ p q : Fin (b + 2), J.edge k = inr p →
        F.height (inr q) = F.height (inr p) → F.label (inr q) = D.edge (F.label (inr p)) →
          F.height k ≠ F.height (J.edge (inr q)) ∧
            (F.height k < F.height (J.edge (inr q)) ↔ up (F.label k)) := by
      intro p q hp hh hl
      obtain ⟨s₁, s₂⟩ := F.step k ⟨p, .inr hp⟩
      obtain ⟨t₁, t₂⟩ := F.step (inr q) ⟨q, .inl rfl⟩
      have hq : F.label (inr q) = F.label k := by rw [hl, ← hp, F.label_edge, D.edge_edge]
      rw [hp] at s₁ s₂
      rw [hh] at t₁ t₂
      rw [hq] at t₂
      by_cases hu : up (F.label k) <;> simp only [hu, iff_true, iff_false, not_lt] at s₂ t₂ ⊢ <;>
        omega
    split_ifs at hi' ⊢ with h₁ h₂
    · exact through _ _ h₁ h.1 h.2
    · exact through _ _ h₂ h.1.symm (by rw [h.2, D.edge_edge])
    · exact F.step k ⟨_, hi'⟩

/-- Joining two ends that meet makes no free circle. -/
theorem numFreeCircles_joinLastEnds {J : UnorientedVirtualTangleDiagram (b + 2)}
    (F : Fitting J D up) (h : F.Meets F ⟨b, by omega⟩ ⟨b + 1, by omega⟩) :
    J.joinLastEnds.numFreeCircles = J.numFreeCircles := by
  show J.numFreeCircles + (if _ then 1 else 0) = _
  rw [if_neg fun e => (F.step (inr ⟨b, by omega⟩) ⟨_, .inl rfl⟩).1 (by rw [e, h.1]), add_zero]

/-- Renumbering the ends keeps a fitting. -/
def renumberEnds {T : UnorientedVirtualTangleDiagram b} (F : Fitting T D up) (σ : Fin b ≃ Fin b') :
    Fitting (T.renumberEnds σ) D up where
  label x := F.label (Sum.map id σ.symm x)
  height x := F.height (Sum.map id σ.symm x)
  label_edge x := (congrArg F.label (map_edge_renumberEnds T σ x)).trans (F.label_edge _)
  step x hx := by
    have e := map_edge_renumberEnds T σ x
    obtain ⟨i, hi⟩ := hx
    have := F.step (Sum.map id σ.symm x) ⟨σ.symm i, hi.imp (fun h => congrArg (Sum.map id σ.symm) h)
      fun h => e.symm.trans (congrArg (Sum.map id σ.symm) h)⟩
    exact ⟨fun h => this.1 (h.trans (congrArg F.height e)),
      (iff_of_eq (congrArg (fun z => F.height (Sum.map id σ.symm x) < z)
        (congrArg F.height e))).trans this.2⟩

/-- Two fitted tangles drawn apart are fitted. -/
def juxtapose {T : UnorientedVirtualTangleDiagram b} {S : UnorientedVirtualTangleDiagram b'}
    (F : Fitting T D up) (G : Fitting S D up) : Fitting (T.juxtapose S) D up where
  label x := Sum.elim F.label G.label ((juxtaposeEquiv _ _ b b').symm x)
  height x := Sum.elim F.height G.height ((juxtaposeEquiv _ _ b b').symm x)
  label_edge x := by
    refine (congrArg (Sum.elim F.label G.label) (symm_edge_juxtapose T S x)).trans ?_
    generalize (juxtaposeEquiv _ _ b b').symm x = y
    cases y <;> simp [F.label_edge, G.label_edge]
  step x hx := by
    have e := symm_edge_juxtapose T S x
    obtain ⟨i, hi⟩ := hx
    set ψ := (juxtaposeEquiv T.numCrossings S.numCrossings b b').symm
    have hi' : ψ x = ψ (inr i) ∨ Sum.map T.edge S.edge (ψ x) = ψ (inr i) :=
      hi.imp (congrArg ψ) fun h => e.symm.trans (congrArg ψ h)
    have hend : (∃ j, ψ (inr i) = inl (inr j)) ∨ ∃ j, ψ (inr i) = inr (inr j) := by
      refine Fin.addCases (fun j => .inl ⟨j, ?_⟩) (fun j => .inr ⟨j, ?_⟩) i <;>
        simp [ψ, juxtaposeEquiv]
    suffices Sum.elim F.height G.height (ψ x) ≠
          Sum.elim F.height G.height (Sum.map T.edge S.edge (ψ x)) ∧
        (Sum.elim F.height G.height (ψ x) < Sum.elim F.height G.height (Sum.map T.edge S.edge (ψ x))
          ↔ up (Sum.elim F.label G.label (ψ x))) by
      simpa only [← e] using this
    generalize ψ x = y at hi' ⊢
    rcases y with y | y <;> rcases hend with ⟨j, hj⟩ | ⟨j, hj⟩ <;> rw [hj] at hi' <;> simp at hi' ⊢
    · exact F.step y ⟨j, hi'⟩
    · exact G.step y ⟨j, hi'⟩

variable {T S : UnorientedVirtualTangleDiagram 4}

theorem meets_sumOrder (F : Fitting T D up) (G : Fitting S D up) {i j : Fin 4}
    (h : F.Meets G i j) :
    ((F.juxtapose G).renumberEnds sumOrder).Meets ((F.juxtapose G).renumberEnds sumOrder)
      (sumOrder (Fin.castAdd 4 i)) (sumOrder (Fin.natAdd 4 j)) := by
  have e₁ : (juxtaposeEquiv T.numCrossings S.numCrossings 4 4).symm
      (Sum.map id sumOrder.symm (inr (sumOrder (Fin.castAdd 4 i)))) = inl (inr i) := by
    rw [Sum.map_inr, Equiv.symm_apply_apply]
    exact (Equiv.symm_apply_eq _).2 rfl
  have e₂ : (juxtaposeEquiv T.numCrossings S.numCrossings 4 4).symm
      (Sum.map id sumOrder.symm (inr (sumOrder (Fin.natAdd 4 j)))) = inr (inr j) := by
    rw [Sum.map_inr, Equiv.symm_apply_apply]
    exact (Equiv.symm_apply_eq _).2 rfl
  exact ⟨(congrArg (Sum.elim F.height G.height) e₂).trans
      (h.1.trans (congrArg (Sum.elim F.height G.height) e₁).symm),
    (congrArg (Sum.elim F.label G.label) e₂).trans
      (h.2.trans (congrArg D.edge (congrArg (Sum.elim F.label G.label) e₁)).symm)⟩

/-- The second join of a sum. -/
theorem meets_sum_second (F : Fitting T D up) (G : Fitting S D up) (h : F.Meets G 2 3) :
    ((F.juxtapose G).renumberEnds sumOrder).Meets ((F.juxtapose G).renumberEnds sumOrder)
      ⟨6, by omega⟩ ⟨7, by omega⟩ := by
  have := meets_sumOrder F G h
  rwa [show sumOrder (Fin.castAdd 4 2) = ⟨6, by omega⟩ by decide,
    show sumOrder (Fin.natAdd 4 3) = ⟨7, by omega⟩ by decide] at this

/-- The first join of a sum, after the second. -/
theorem meets_sum_first (F : Fitting T D up) (G : Fitting S D up) (h : F.Meets G 1 0)
    (h' : F.Meets G 2 3) :
    (((F.juxtapose G).renumberEnds sumOrder).joinLastEnds (meets_sum_second F G h')).Meets
      (((F.juxtapose G).renumberEnds sumOrder).joinLastEnds (meets_sum_second F G h'))
      ⟨4, by omega⟩ ⟨5, by omega⟩ := by
  have := meets_sumOrder F G h
  rw [show sumOrder (Fin.castAdd 4 1) = Fin.castAdd 2 ⟨4, by omega⟩ by decide,
    show sumOrder (Fin.natAdd 4 0) = Fin.castAdd 2 ⟨5, by omega⟩ by decide] at this
  exact this

/-- The sum of two tangles that meet at their joins is fitted. -/
def sum (F : Fitting T D up) (G : Fitting S D up) (h : F.Meets G 1 0) (h' : F.Meets G 2 3) :
    Fitting (T.sum S) D up :=
  (((F.juxtapose G).renumberEnds sumOrder).joinLastEnds (meets_sum_second F G h')).joinLastEnds
    (meets_sum_first F G h h')

theorem sum_label_inl (F : Fitting T D up) (G : Fitting S D up) (h : F.Meets G 1 0)
    (h' : F.Meets G 2 3) (c : Fin (T.numCrossings + S.numCrossings)) (s : Fin 4) :
    (F.sum G h h').label (inl (c, s)) =
      Fin.addCases (fun a => F.label (inl (a, s))) (fun a => G.label (inl (a, s))) c := by
  refine Fin.addCases (fun a => ?_) (fun a => ?_) c
  · rw [Fin.addCases_left]
    show Sum.elim F.label G.label ((juxtaposeEquiv _ _ 4 4).symm (inl (Fin.castAdd _ a, s))) = _
    rw [show (juxtaposeEquiv T.numCrossings S.numCrossings 4 4).symm (inl (Fin.castAdd _ a, s)) =
      inl (inl (a, s)) from (Equiv.symm_apply_eq _).2 rfl]
    rfl
  · rw [Fin.addCases_right]
    show Sum.elim F.label G.label ((juxtaposeEquiv _ _ 4 4).symm (inl (Fin.natAdd _ a, s))) = _
    rw [show (juxtaposeEquiv T.numCrossings S.numCrossings 4 4).symm (inl (Fin.natAdd _ a, s)) =
      inr (inl (a, s)) from (Equiv.symm_apply_eq _).2 rfl]
    rfl

theorem numFreeCircles_sum (F : Fitting T D up) (G : Fitting S D up) (h : F.Meets G 1 0)
    (h' : F.Meets G 2 3) : (T.sum S).numFreeCircles = T.numFreeCircles + S.numFreeCircles :=
  (numFreeCircles_joinLastEnds _ (meets_sum_first F G h h')).trans
    (numFreeCircles_joinLastEnds _ (meets_sum_second F G h'))

/-- The numerator closure of a fitted tangle whose outer ends meet is the diagram, when the slots
of the tangle run through those of the diagram. -/
theorem isIso_numeratorClosure (F : Fitting T D up) (h : F.Meets F 2 3) (h' : F.Meets F 0 1)
    (hfree : T.numFreeCircles = D.numFreeCircles) (e : Fin T.numCrossings ≃ Fin D.numCrossings)
    (r : Fin T.numCrossings → Bool)
    (hslot : ∀ c s, F.label (inl (c, s)) = (e c, s + if r c then 2 else 0)) :
    D.IsIso T.numeratorClosure := by
  let F₁ : Fitting (T.joinLastEnds (b := 2)) D up := F.joinLastEnds (b := 2) h
  let F₂ : Fitting ((T.joinLastEnds (b := 2)).joinLastEnds (b := 0)) D up :=
    F₁.joinLastEnds (b := 0) h'
  refine UnorientedDiagram.IsIso.symm ⟨?_, e, r, fun x => ?_⟩
  · exact ((numFreeCircles_joinLastEnds F₁ h').trans (numFreeCircles_joinLastEnds F h)).trans
      hfree
  · have key : ∀ y, F₂.label y = F.label (keepEnds (b := 2) _ (keepEnds (b := 0) _ y)) :=
      fun _ => rfl
    have h1 := F₂.label_edge (inl x)
    rcases hy : ((T.joinLastEnds (b := 2)).joinLastEnds (b := 0)).edge (inl x) with y | i
    · rw [hy, key, key] at h1
      have : (T.numeratorClosure).edge x = y := by
        show Equiv.sumEmpty _ _ (((T.joinLastEnds (b := 2)).joinLastEnds (b := 0)).edge (inl x)) = y
        rw [hy]
        rfl
      rw [this]
      obtain ⟨c, s⟩ := x
      obtain ⟨c', s'⟩ := y
      exact (hslot c' s').symm.trans (h1.trans (congrArg D.edge (hslot c s)))
    · exact i.elim0

end Fitting

end Canon.UnorientedVirtualTangleDiagram
