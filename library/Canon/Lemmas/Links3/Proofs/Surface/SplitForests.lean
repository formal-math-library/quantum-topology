import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.BaseTrees
import Canon.Lemmas.Links3.Graph.ParentForest
import Canon.Lemmas.Links3.Proofs.Surface.FlagSurface
import Canon.Published3.Surface.DiamondCondition
import Canon.Published3.Surface.TreeCotree

/-!
# Corners and forests of surfaces given by flags

The proofs about towers of coverings use surfaces given by flags in which every face has one corner
alone at each of its vertices, and pairs of disjoint forests in the graph and the dual graph, given
by the edges to the parents.  These are the official diamond condition and the official tree–cotree
decompositions.

## Main results

* `Published3.Links.FlagSurface.hasUniqueCorners_iff`: the corners.
* `Published3.Links.FlagSurface.isTreeCotree_iff`: the forests.
-/

open scoped Graph

namespace Published3.Links.FlagSurface

open LowDimensionalTopology.Tower ParentForest

variable {Φ : Type} (B : Bundle.FlagSurface Φ)

/-- Two flags lie in one cell in the proofs exactly when they do so officially. -/
theorem cellOf_surface_eq_iff {k : Fin 3} {φ ψ : Φ} :
    (surface B).cellOf k φ = (surface B).cellOf k ψ ↔ B.cellOf k φ = B.cellOf k ψ :=
  (cellOf_eq_iff_sameCell B).trans B.cellOf_eq_iff.symm

/-- **Corners.**  Two flags with one vertex and one face are partners at the corner exactly when the
official surface satisfies the diamond condition for edges. -/
theorem hasUniqueCorners_iff : B.HasUniqueCorners ↔ (surface B).HasDiamonds 1 := by
  refine forall₂_congr fun φ ψ => ⟨fun h hj => h ?_ ?_, fun h h0 h2 => h fun j hj => ?_⟩
  · exact (cellOf_surface_eq_iff B).1 (hj 0 (by decide))
  · exact (cellOf_surface_eq_iff B).1 (hj 2 (by decide))
  · obtain rfl | rfl : j = 0 ∨ j = 2 := by omega
    · exact (cellOf_surface_eq_iff B).2 h0
    · exact (cellOf_surface_eq_iff B).2 h2

variable {B} {k : Fin 3} {G : Graph ((surface B).Cell k) ((surface B).Cell 1)}

/-- The edges to the parents in the proofs are the official ones. -/
theorem setOf_map_eq (par : B.Cell k → Option (B.Cell 1)) :
    {e | ∃ v, (par ((cellEquiv B k).symm v)).map (cellEquiv B 1) = some e} =
      cellEquiv B 1 '' {e | ∃ f, par f = some e} := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨v, hv⟩
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hv
    exact ⟨e, ⟨_, he⟩, rfl⟩
  · rintro _ ⟨e, ⟨f, hf⟩, rfl⟩
    exact ⟨cellEquiv B k f, by simp [hf]⟩

section

variable (hV : V(G) = Set.univ)
  (hG : ∀ e v w, G.IsLink e v w ↔ ∃ x, (surface B).switch k x ≠ x ∧ (surface B).cellOf 1 x = e ∧
    (surface B).cellOf k x = v ∧ (surface B).cellOf k ((surface B).switch k x) = w)

include hV hG

/-- The cells of two flags reach each other along the edges exactly when the flags lie in one
component. -/
theorem reachable_iff {φ ψ : Φ} :
    G.Reachable ((surface B).cellOf k φ) ((surface B).cellOf k ψ) ↔
      B.componentOf φ = B.componentOf ψ := by
  constructor
  · have key {v w : (surface B).Cell k} (h : Relation.ReflTransGen G.Adj v w) (φ ψ : Φ)
        (hφ : (surface B).cellOf k φ = v) (hψ : (surface B).cellOf k ψ = w) :
        B.componentOf φ = B.componentOf ψ := by
      induction h generalizing ψ with
      | refl => exact B.componentOf_eq ((cellOf_surface_eq_iff B).1 (hφ.trans hψ.symm))
      | tail _ hbc ih =>
        obtain ⟨e, he⟩ := hbc
        obtain ⟨x, -, -, hx, hx'⟩ := (hG _ _ _).1 he
        obtain ⟨j, hj⟩ := exists_ne k
        exact (ih x hx).trans ((B.componentOf_eq ((cellOf_surface_eq_iff B).1
          (Published3.FlagSurface.cellOf_switch hj.symm x).symm)).trans
          (B.componentOf_eq ((cellOf_surface_eq_iff B).1 (hx'.trans hψ.symm))))
    exact fun h => key h.2 φ ψ rfl rfl
  · have hV (v : (surface B).Cell k) : v ∈ V(G) := hV ▸ Set.mem_univ v
    have hstep (j : Fin 3) (x : Φ) : Relation.EqvGen G.Reachable ((surface B).cellOf k x)
        ((surface B).cellOf k ((surface B).switch j x)) := by
      by_cases hj : j = k
      · subst hj
        by_cases hx : (surface B).switch j x = x
        · exact hx.symm ▸ .refl _
        · exact .rel _ _ ((hG _ _ _).2 ⟨x, hx, rfl, rfl, rfl⟩).reachable
      · exact Published3.FlagSurface.cellOf_switch hj x ▸ .refl _
    intro h
    exact (Equivalence.eqvGen_iff ⟨fun v => .refl (hV v), .symm, .trans⟩).1
      (B.of_componentOf_eq (hstep 0) (hstep 1) (hstep 2) h)

/-- The conditions on the edges to the parents in the proofs are the official ones. -/
theorem isParent_iff {par : B.Cell k → Option (B.Cell 1)} {rank : B.Cell k → ℕ} :
    IsParent G (fun v => (par ((cellEquiv B k).symm v)).map (cellEquiv B 1))
        (fun v => rank ((cellEquiv B k).symm v)) ↔
      (∀ f e, par f = some e → ∃ φ, B.cellOf k φ = f ∧ B.cellOf 1 φ = e ∧
        rank (B.cellOf k ((surface B).switch k φ)) < rank f) ∧
      ∀ φ ψ, B.componentOf φ = B.componentOf ψ → par (B.cellOf k φ) = none →
        par (B.cellOf k ψ) = none → B.cellOf k φ = B.cellOf k ψ := by
  have hsymm (x : Φ) : (cellEquiv B k).symm ((surface B).cellOf k x) = B.cellOf k x :=
    (cellEquiv B k).symm_apply_apply (B.cellOf k x)
  refine ⟨fun h => ⟨fun f e hf => ?_, fun φ ψ hc hφ hψ => ?_⟩,
    fun ⟨h, h'⟩ => ⟨fun v e hv => ?_, fun u v huv hu hv => ?_⟩⟩
  · obtain ⟨w, hw, hr⟩ := h.exists_isLink (cellEquiv B k f) (cellEquiv B 1 e) (by simp [hf])
    obtain ⟨x, -, h1, h2, rfl⟩ := (hG _ _ _).1 hw
    refine ⟨x, (cellEquiv B k).injective h2, (cellEquiv B 1).injective h1, ?_⟩
    simpa [hsymm] using hr
  · exact (cellOf_surface_eq_iff B).1 (h.eq_of_reachable _ _ ((reachable_iff hV hG).2 hc)
      (by simp [hsymm, hφ]) (by simp [hsymm, hψ]))
  · obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hv
    obtain ⟨x, h1, rfl, hr⟩ := h _ _ he
    obtain rfl := (cellEquiv B k).eq_symm_apply.1 h1
    refine ⟨_, (hG _ _ _).2 ⟨x, fun hx => ?_, rfl, rfl, rfl⟩, ?_⟩
    · rw [hx, h1] at hr
      exact lt_irrefl _ hr
    · simpa [hsymm] using hr
  · obtain ⟨φ, rfl⟩ := Published3.FlagSurface.cellOf_surjective _ _ u
    obtain ⟨ψ, rfl⟩ := Published3.FlagSurface.cellOf_surjective _ _ v
    exact (cellOf_surface_eq_iff B).2 (h' φ ψ ((reachable_iff hV hG).1 huv)
      (by simpa [hsymm] using hu) (by simpa [hsymm] using hv))

/-- Every maximal forest is given by edges to parents as in the proofs. -/
theorem exists_parents [Finite Φ] {F : Graph ((surface B).Cell k) ((surface B).Cell 1)}
    (hF : Maximal (fun F => F ≤s G ∧ F.IsAcyclic) F) :
    ∃ (par : B.Cell k → Option (B.Cell 1)) (rank : B.Cell k → ℕ),
      E(F) = cellEquiv B 1 '' {e | ∃ f, par f = some e} ∧
      (∀ f e, par f = some e → ∃ φ, B.cellOf k φ = f ∧ B.cellOf 1 φ = e ∧
        rank (B.cellOf k ((surface B).switch k φ)) < rank f) ∧
      ∀ φ ψ, B.componentOf φ = B.componentOf ψ → par (B.cellOf k φ) = none →
        par (B.cellOf k ψ) = none → B.cellOf k φ = B.cellOf k ψ := by
  obtain ⟨p, r, h, hE⟩ := exists_isParent (Set.toFinite _) (Set.toFinite _) hV hF
  obtain ⟨par, rfl⟩ : ∃ par : B.Cell k → Option (B.Cell 1),
      p = fun v => (par ((cellEquiv B k).symm v)).map (cellEquiv B 1) :=
    ⟨fun f => (p (cellEquiv B k f)).map (cellEquiv B 1).symm, by simp⟩
  obtain ⟨rank, rfl⟩ : ∃ rank : B.Cell k → ℕ, r = fun v => rank ((cellEquiv B k).symm v) :=
    ⟨fun f => r (cellEquiv B k f), by simp⟩
  exact ⟨par, rank, hE.trans (setOf_map_eq par), (isParent_iff hV hG).1 h⟩

end

/-- **Forests.**  The tree–cotree decompositions of the official surface are exactly the pairs of
forests given by the edges to the parents. -/
theorem isTreeCotree_iff [Finite Φ] {T : Graph ((surface B).Cell 0) ((surface B).Cell 1)}
    {C : Graph ((surface B).Cell 2) ((surface B).Cell 1)} :
    (surface B).IsTreeCotree T C ↔ ∃ S : B.SplitForests,
      T = (surface B).graph.restrict (cellEquiv B 1 '' S.F) ∧
      C = (surface B).dualGraph.restrict (cellEquiv B 1 '' S.T) := by
  have h0 (e v w) : (surface B).graph.IsLink e v w ↔
      ∃ x, (surface B).switch 0 x ≠ x ∧ (surface B).cellOf 1 x = e ∧ (surface B).cellOf 0 x = v ∧
        (surface B).cellOf 0 ((surface B).switch 0 x) = w :=
    exists_congr fun x => (and_iff_right ((surface B).switch_zero_ne x)).symm
  have h2 (e v w) : (surface B).dualGraph.IsLink e v w ↔
      ∃ x, (surface B).switch 2 x ≠ x ∧ (surface B).cellOf 1 x = e ∧ (surface B).cellOf 2 x = v ∧
        (surface B).cellOf 2 ((surface B).switch 2 x) = w := Iff.rfl
  constructor
  · rintro ⟨hT, hC, hd⟩
    obtain ⟨par₀, rank₀, hE₀, parent₀, root₀⟩ := exists_parents rfl h0 hT
    obtain ⟨par₂, rank₂, hE₂, parent₂, root₂⟩ := exists_parents rfl h2 hC
    refine ⟨⟨{e | ∃ f, par₂ f = some e}, {e | ∃ v, par₀ v = some e}, rank₂, rank₀, par₂, par₀, ?_,
      ?_, fun _ => Iff.rfl, fun _ => Iff.rfl, parent₂, parent₀, root₂, root₀⟩,
      hT.prop.1.eq_restrict_edgeSet.trans (congrArg _ hE₀),
      hC.prop.1.eq_restrict_edgeSet.trans (congrArg _ hE₂)⟩
    · rw [hE₀, hE₂, Set.disjoint_image_iff (cellEquiv B 1).injective] at hd
      exact hd.symm
    · rintro φ ⟨f, hf⟩
      obtain ⟨x, rfl, hx, hr⟩ := parent₂ f _ hf
      exact B.sf_ne_of_cellOf_one hx fun h => hr.ne (congrArg (fun y => rank₂ (B.cellOf 2 y)) h)
  · rintro ⟨S, rfl, rfl⟩
    have hF : S.F = {e | ∃ v, S.par₀ v = some e} := Set.ext S.mem_F
    have hT : S.T = {e | ∃ f, S.par₂ f = some e} := Set.ext S.mem_T
    refine ⟨?_, ?_, ?_⟩
    · rw [hF, ← setOf_map_eq]
      exact maximal_restrict ((isParent_iff rfl h0).2 ⟨S.parent₀, S.root₀⟩)
    · rw [hT, ← setOf_map_eq]
      exact maximal_restrict ((isParent_iff rfl h2).2 ⟨S.parent₂, S.root₂⟩)
    · exact Set.disjoint_of_subset (fun _ h => h.2) (fun _ h => h.2)
        ((Set.disjoint_image_iff (cellEquiv B 1).injective).2 S.disjoint.symm)

end Published3.Links.FlagSurface
