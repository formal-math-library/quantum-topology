import Canon.Lemmas.InfinityCat.CartesianEdgeDual
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.RefinedNotions.ModuleComparison.EdgeSquare

/-!
# Edges followed by invertible edges of a fibre

An edge of a quasicategory over `S` may be continued by an invertible edge of a fibre without a
change of its image in `S`.  Two coCartesian edges over one edge whose sources are joined by an
invertible edge of a fibre have targets joined by such an edge.

## Main results

* `RefinedNotions.isEdgeSquare_iff`: squares of edges, in the homotopy category.
* `RefinedNotions.exists_comp_vertical`, `RefinedNotions.exists_vertical_comparison`.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat
open SSet.Truncated (HomotopyCategory)

namespace RefinedNotions

variable {X S : SSet.{u}} [Quasicategory X]

/-- Squares of edges are commutative squares of the homotopy category. -/
theorem isEdgeSquare_iff {x y y' z : X _⦋0⦌} (e : Edge x y) (b : Edge y z) (a : Edge x y')
    (c : Edge y' z) : IsEdgeSquare e.edge b.edge a.edge c.edge ↔
      HomotopyCategory.homMk e.toTruncated ≫ HomotopyCategory.homMk b.toTruncated =
        HomotopyCategory.homMk a.toTruncated ≫ HomotopyCategory.homMk c.toTruncated := by
  refine ⟨fun ⟨t, t', h₂, h₀, h₁, h₂', h₀'⟩ => ?_, fun h => ?_⟩
  · have hs : X.δ 1 (X.δ 1 t) = x := by
      rw [← e.src_eq, ← h₂]
      exact δ_comp_δ_self_apply (i := (1 : Fin 2)) t
    have ht : X.δ 0 (X.δ 1 t) = z := by
      rw [← b.tgt_eq, ← h₀]
      exact (δ_comp_δ_self_apply (i := (0 : Fin 2)) t).symm
    let l : Edge x z := Edge.mk (X.δ 1 t) hs ht
    exact ((TwoCells.nonempty_compStruct_iff e b l).1 ⟨Edge.CompStruct.mk t h₂ h₀ rfl⟩).trans
      ((TwoCells.nonempty_compStruct_iff a c l).1 ⟨Edge.CompStruct.mk t' h₂' h₀' h₁⟩).symm
  · obtain ⟨l, hl⟩ := TwoCells.exists_homMk_eq
      (HomotopyCategory.homMk e.toTruncated ≫ HomotopyCategory.homMk b.toTruncated)
    obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff e b l).2 hl.symm
    obtain ⟨t'⟩ := (TwoCells.nonempty_compStruct_iff a c l).2 (h.symm.trans hl.symm)
    exact ⟨t.simplex, t'.simplex, t.d₂, t.d₀, t'.d₁.trans t.d₁.symm, t'.d₂, t'.d₀⟩

variable [Quasicategory S] {p : X ⟶ S}

omit [Quasicategory X] [Quasicategory S] in
/-- An edge followed by an edge of a fibre has a composite over the same edge of the base. -/
theorem exists_comp_fibre (hp : InnerFibration p) {x y z : X _⦋0⦌} (e : Edge x y) (v : Edge y z)
    (hv : p.app _ v.edge = S.σ 0 (p.app _ y)) :
    ∃ l : Edge x z, p.app _ l.edge = p.app _ e.edge ∧ Nonempty (Edge.CompStruct e v l) := by
  obtain ⟨t, ht₂, ht₀, htp⟩ := exists_triangle_over p e.edge v.edge
    (e.tgt_eq.trans v.src_eq.symm) (S.σ 1 (p.app _ e.edge)) (δ_comp_σ_succ_apply 1 _) (by
      rw [hv, show p.app _ y = S.δ 0 (p.app _ e.edge) by rw [← δ_naturality_apply, e.tgt_eq]]
      exact δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _)
  refine ⟨Edge.mk (X.δ 1 t) ?_ ?_, ?_, ⟨Edge.CompStruct.mk t ht₂ ht₀ rfl⟩⟩
  · rw [← e.src_eq, ← ht₂]
    exact δ_comp_δ_self_apply (i := (1 : Fin 2)) t
  · rw [← v.tgt_eq, ← ht₀]
    exact (δ_comp_δ_self_apply (i := (0 : Fin 2)) t).symm
  · refine (δ_naturality_apply p 1 t).trans ?_
    rw [htp]
    exact δ_comp_σ_self_apply (1 : Fin 2) _

/-- **Continuation by an invertible edge of a fibre**: the composite lies over the same edge of
the base and is coCartesian or Cartesian with the first one. -/
theorem exists_comp_vertical (hp : InnerFibration p) {x y z : X _⦋0⦌} (e : Edge x y)
    (v : Edge y z) (hv : p.app _ v.edge = S.σ 0 (p.app _ y)) (hi : X.IsInvertibleEdge v.edge) :
    ∃ l : Edge x z, p.app _ l.edge = p.app _ e.edge ∧
      HomotopyCategory.homMk e.toTruncated ≫ HomotopyCategory.homMk v.toTruncated =
        HomotopyCategory.homMk l.toTruncated ∧
      (IsCoCartesianEdge p e.edge → IsCoCartesianEdge p l.edge) ∧
      (SSet.IsCartesianEdge p e.edge → SSet.IsCartesianEdge p l.edge) := by
  obtain ⟨l, hl, ⟨t⟩⟩ := exists_comp_fibre hp e v hv
  refine ⟨l, hl, (TwoCells.nonempty_compStruct_iff e v l).1 ⟨t⟩, fun he => ?_, fun he => ?_⟩
  · exact t.d₁ ▸ IsCoCartesianEdge.long_of_triangle hp t.simplex (t.d₂.symm ▸ he)
      (t.d₀.symm ▸ isCoCartesianEdge_of_isInvertibleEdge hp v hi)
  · exact t.d₁ ▸ IsCartesianEdge.long_of_triangle hp t.simplex
      (t.d₀.symm ▸ isCartesianEdge_of_isInvertibleEdge hp v ((isInvertibleEdge_iff_edge v).2 hi))
      (t.d₂.symm ▸ he)

/-- **CoCartesian edges over one edge with equivalent sources have equivalent targets.** -/
theorem exists_vertical_comparison (hp : InnerFibration p) {a b a' b' : X _⦋0⦌} {c : Edge a b}
    {c' : Edge a' b'} (hc : IsCoCartesianEdge p c.edge) (hc' : IsCoCartesianEdge p c'.edge)
    (h : p.app _ c.edge = p.app _ c'.edge) (v : Edge a a')
    (hv : p.app _ v.edge = S.σ 0 (p.app _ a)) (hi : X.IsInvertibleEdge v.edge) :
    ∃ u : Edge b b', p.app _ u.edge = S.σ 0 (p.app _ b) ∧ X.IsInvertibleEdge u.edge ∧
      HomotopyCategory.homMk c.toTruncated ≫ HomotopyCategory.homMk u.toTruncated =
        HomotopyCategory.homMk v.toTruncated ≫ HomotopyCategory.homMk c'.toTruncated := by
  obtain ⟨t, ht₂, ht₀, htp⟩ := exists_triangle_over p v.edge c'.edge
    (v.tgt_eq.trans c'.src_eq.symm) (S.σ 0 (p.app _ c.edge)) (by
      rw [hv, show p.app _ a = S.δ 1 (p.app _ c.edge) by rw [← δ_naturality_apply, c.src_eq]]
      exact δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) _)
    ((δ_comp_σ_self_apply (0 : Fin 2) _).trans h)
  have hl : IsCoCartesianEdge p (X.δ 1 t) := IsCoCartesianEdge.long_of_triangle hp t
    (ht₂.symm ▸ isCoCartesianEdge_of_isInvertibleEdge hp v hi) (ht₀.symm ▸ hc')
  have hs : X.δ 1 (X.δ 1 t) = a := by
    rw [← v.src_eq, ← ht₂]
    exact δ_comp_δ_self_apply (i := (1 : Fin 2)) t
  have ht : X.δ 0 (X.δ 1 t) = b' := by
    rw [← c'.tgt_eq, ← ht₀]
    exact (δ_comp_δ_self_apply (i := (0 : Fin 2)) t).symm
  let l : Edge a b' := Edge.mk (X.δ 1 t) hs ht
  obtain ⟨r, hr₂, hr₁, hrp⟩ := hc.exists_two_simplex l.edge (l.src_eq.trans c.src_eq.symm)
    (S.σ 1 (p.app _ c.edge)) (δ_comp_σ_succ_apply 1 _) (by
      change _ = p.app _ (X.δ 1 t)
      rw [δ_naturality_apply, htp]
      exact (δ_comp_σ_self_apply (1 : Fin 2) _).trans (δ_comp_σ_succ_apply (0 : Fin 2) _).symm)
  let u : Edge b b' := Edge.mk (X.δ 0 r)
    (by
      rw [← c.tgt_eq, ← hr₂]
      exact (δ_comp_δ_apply (S := X) (i := (0 : Fin 2)) (j := 1) (by decide) r).symm)
    (by
      rw [← ht, ← show X.δ 1 r = X.δ 1 t from hr₁]
      exact δ_comp_δ_self_apply (i := (0 : Fin 2)) r)
  have hu : p.app _ u.edge = S.σ 0 (p.app _ b) := by
    change p.app _ (X.δ 0 r) = _
    rw [δ_naturality_apply, hrp,
      show p.app _ b = S.δ 0 (p.app _ c.edge) by rw [← δ_naturality_apply, c.tgt_eq]]
    exact δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _
  refine ⟨u, hu, ?_, ((TwoCells.nonempty_compStruct_iff c u l).1
    ⟨Edge.CompStruct.mk r hr₂ rfl hr₁⟩).trans ((TwoCells.nonempty_compStruct_iff v c' l).1
      ⟨Edge.CompStruct.mk t ht₂ ht₀ rfl⟩).symm⟩
  have hu' : IsCoCartesianEdge p u.edge :=
    IsCoCartesianEdge.second_of_triangle hp r (hr₂.symm ▸ hc) (hr₁.symm ▸ hl)
  exact hu'.invStruct_of_degenerate hu

end RefinedNotions
