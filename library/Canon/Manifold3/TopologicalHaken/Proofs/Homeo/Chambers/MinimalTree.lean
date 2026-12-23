/-
The tree of a rigid splitting has no smaller invariant subtree.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Splitting.Basic
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.TreePotential

/-!
# Invariant subtrees

In a tree with finitely many orbits of vertices and no leaf an invariant subtree is everything: a
vertex farthest from it would be a leaf.

## Main results

* `LowDimensionalTopology.Chambers.eq_univ_of_invariant`: an invariant subtree is everything.
-/

open Set SimpleGraph MulAction
open Canon.TreeSplitting (PreservesAdj)
open Canon.TreePotential (OnSide)

namespace LowDimensionalTopology.Chambers

variable {G : Type*} [Group G] {V : Type*} [MulAction G V] {T : SimpleGraph V}

/-- **An invariant subtree is everything** in a tree without leaves with finitely many orbits of
vertices. -/
theorem eq_univ_of_invariant (hT : T.IsTree) (hadj : PreservesAdj G T)
    (hfin : ∃ s : Set V, s.Finite ∧ ∀ x, ∃ g : G, g • x ∈ s)
    (hdeg : ∀ ⦃v a⦄, T.Adj v a → ∃ b, b ≠ a ∧ T.Adj v b) {W : Set V} (hne : W.Nonempty)
    (hinv : ∀ g : G, ∀ x ∈ W, g • x ∈ W)
    (hW : ∀ x ∈ W, ∀ y ∈ W, ∃ p : T.Walk x y, ∀ z ∈ p.support, z ∈ W) : W = univ := by
  by_contra hu
  obtain ⟨v₀, hv₀⟩ := (ne_univ_iff_exists_notMem W).1 hu
  obtain ⟨p, hp⟩ := hne
  -- a bound for the distance to the subtree
  obtain ⟨s, hs, hsg⟩ := hfin
  obtain ⟨N, hN⟩ : ∃ N, ∀ v : V, ∃ q ∈ W, T.dist q v ≤ N := by
    obtain ⟨N, hN⟩ := (hs.image fun x => T.dist p x).bddAbove
    refine ⟨N, fun v => ?_⟩
    obtain ⟨g, hg⟩ := hsg v
    refine ⟨g⁻¹ • p, hinv _ _ hp, ?_⟩
    rw [← Canon.TreePotential.dist_smul hT hadj g, smul_inv_smul]
    exact hN ⟨_, hg, rfl⟩
  -- vertices arbitrarily far from it
  have far : ∀ n : ℕ, ∃ v ∉ W, ∀ q ∈ W, n ≤ T.dist q v := by
    intro n
    induction n with
    | zero => exact ⟨v₀, hv₀, fun q _ => Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨v, hv, hn⟩ := ih
      have hnt : T.Reachable v p := hT.1.preconnected v p
      obtain ⟨w⟩ := hnt
      cases w with
      | nil => exact absurd hp hv
      | @cons _ a _ hva _ =>
        obtain ⟨b, hba, hvb⟩ := hdeg hva
        obtain ⟨c, hvc, hc⟩ : ∃ c, T.Adj v c ∧ OnSide T v c p := by
          rcases Canon.TreePotential.onSide_or hT hva p with ha | ha
          · exact ⟨a, hva, ha⟩
          rcases Canon.TreePotential.onSide_or hT hvb p with hb | hb
          · exact ⟨b, hvb, hb⟩
          exfalso
          have hab : OnSide T v b a := Canon.TreePotential.onSide_of_adj hT hvb hva
            (fun e => hba (Sym2.congr_right.1 e).symm) (Canon.TreePotential.onSide_self hvb)
          have := Canon.TreePotential.dist_eq_add hT hvb hab hb
          simp only [OnSide] at ha hb
          rw [SimpleGraph.dist_eq_one_iff_adj.2 hva.symm, T.dist_comm (u := a),
            T.dist_comm (u := v)] at this
          omega
        have along : ∀ {x y : V} (w : T.Walk x y), (∀ z ∈ w.support, z ∈ W) →
            OnSide T v c x → OnSide T v c y := by
          intro x y w
          induction w with
          | nil => exact fun _ hx => hx
          | @cons x y z hxy w ih =>
            refine fun hw hx => ih (fun z hz => hw z (List.mem_cons_of_mem _ hz)) ?_
            refine Canon.TreePotential.onSide_of_adj hT hvc hxy (fun e => ?_) hx
            rcases Sym2.eq_iff.1 e with ⟨rfl, -⟩ | ⟨-, rfl⟩
            · exact hv (hw _ List.mem_cons_self)
            · exact hv (hw _ (List.mem_cons_of_mem _ w.start_mem_support))
        have hside : ∀ q ∈ W, OnSide T v c q := fun q hq => by
          obtain ⟨w, hw⟩ := hW p hp q hq
          exact along w hw hc
        refine ⟨c, fun hcW => ?_, fun q hq => ?_⟩
        · have := hside c hcW
          simp [OnSide] at this
        · have := hside q hq
          simp only [OnSide] at this
          have := hn q hq
          omega
  obtain ⟨v, -, hv⟩ := far (N + 1)
  obtain ⟨q, hq, hqN⟩ := hN v
  have := hv q hq
  omega

universe u

variable {O : Type u} [Group O] {W : Type} [MulAction O W] {S : SimpleGraph W} {P : Subgroup O}
  {small : Set W} {fibre : W → O}

end LowDimensionalTopology.Chambers
