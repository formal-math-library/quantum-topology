import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.Transport

/-!
# Drawings with a prescribed numbering

A link in general position whose crossings are listed has a drawing of a code in which the
crossings and the free circles are numbered in any given way.

## Main results

* `LinkDiagram.exists_numberedDrawing`;
* `LinkDiagram.Drawing.followsOrder_numbered`.
-/

noncomputable section

namespace Canon.LinkDiagram

variable {L : Link} {C : Type*} [Fintype C] {P : C × Bool → Fin L.numComponents × ℝ}

/-- Any numbering of the listed crossings, and of the components that meet none, is the numbering
of a drawing. -/
theorem exists_numberedDrawing (hg : L.IsGeneric) (hP : L.IsCrossingList P) {n m : ℕ}
    (e : Fin n ≃ C) (g : Fin m ≃ {i : Fin L.numComponents // ∀ x, (P x).1 ≠ i}) :
    ∃ (D : LinkDiagram) (V : D.Drawing L) (hn : D.numCrossings = n) (hm : D.numFreeCircles = m),
      (∀ x, SameParam (V.strand x) (P (e (Fin.cast hn x.1), x.2))) ∧
      ∀ k, ((V.freeCircle k).1 : Fin L.numComponents) = (g (Fin.cast hm k)).1 := by
  obtain ⟨D₀, hD₀⟩ := exists_isProjectionOf hg hP
  obtain ⟨V₀⟩ := hD₀.nonempty_drawing
  obtain ⟨e₀, he₀⟩ := V₀.isCrossingList.exists_equiv hP
  let σ : Fin n ≃ Fin D₀.numCrossings := e.trans e₀.symm
  let S : Fin n × Fin 4 ≃ Fin D₀.numCrossings × Fin 4 := σ.prodCongr (Equiv.refl _)
  let D : LinkDiagram :=
    { numCrossings := n
      numFreeCircles := m
      edge := (S.trans D₀.edge).trans S.symm
      edge_edge := fun x => by simp [D₀.edge_edge]
      edge_ne := fun x hx => D₀.edge_ne (S x)
        ((congrArg S hx).symm.trans (S.apply_symm_apply _)).symm
      isPositive := D₀.isPositive ∘ σ
      edge_outgoing := fun x => by
        have h := D₀.edge_outgoing (S x)
        have hS : ∀ y, S.symm y = (σ.symm y.1, y.2) := fun y => rfl
        simp only [isOutgoing, Function.comp_apply, Equiv.trans_apply, hS,
          Equiv.apply_symm_apply] at h ⊢
        exact h }
  have hfree : ∀ i, (∀ x, (P x).1 ≠ i) ↔ ∀ x, (V₀.strand x).1 ≠ i := fun i =>
    ⟨fun h x => (he₀ x).1 ▸ h _, fun h x => by
      have := (he₀ (e₀.symm x.1, x.2)).1
      simp only [Prod.map, Equiv.apply_symm_apply, id] at this
      exact this ▸ h _⟩
  let M : D.Relabelling D₀ :=
    { crossing := σ
      circle := (g.trans (Equiv.subtypeEquivRight hfree)).trans V₀.freeCircle.symm
      isPositive_eq := fun _ => rfl
      edge_eq := fun x => S.apply_symm_apply _ }
  refine ⟨D, V₀.pullback M, rfl, rfl, fun x => ?_, fun k => ?_⟩
  · have := he₀ (σ x.1, x.2)
    simp only [σ, Prod.map, Equiv.trans_apply, Equiv.apply_symm_apply, id] at this
    exact this
  · exact congrArg Subtype.val (V₀.freeCircle.apply_symm_apply _)

omit [Fintype C] in
/-- A drawing numbered by a list follows the order of the listed parameters. -/
theorem Drawing.followsOrder_numbered {D : LinkDiagram} (V : D.Drawing L)
    (hP : L.IsCrossingList P) (f : Fin D.numCrossings → C)
    (hV : ∀ x, SameParam (V.strand x) (P (f x.1, x.2))) :
    D.FollowsOrder (fun x => P (f x.1, x.2)) := by
  obtain ⟨e, he, -, -, hsame⟩ := exists_equiv_of_visits (IsProjectionVia.followsOrder
    ⟨V.injective, V.mem_range, fun c => ⟨V.meets c, V.higher c, V.positive c⟩, V.next, V.free⟩)
    V.isCrossingList V.free V.positive hP
  have hef : ∀ c, e c = f c := fun c => congrArg Prod.fst
    (hP.eq_of_sameParam (e c, true) (f c, true) ((hsame (c, true)).symm.trans (hV (c, true))))
  convert he using 2 with x
  simp [Prod.map, hef]

end Canon.LinkDiagram
