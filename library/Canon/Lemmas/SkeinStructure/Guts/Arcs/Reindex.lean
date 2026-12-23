/-
Blocks over finite index types.
-/
import Canon.Lemmas.SkeinStructure.Guts.Arcs.Blocks

/-!
# Blocks over finite index types

The data of blocks indexed by any finite types give blocks numbered in some order.

## Main results

* `SkeinStructure.Guts.exists_preBlocks_of_fintype`
-/

open Set Topology Metric
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts

/-- Blocks and pairs indexed by finite types, numbered. -/
theorem exists_preBlocks_of_fintype {X : Type*} [TopologicalSpace X] {P W : Set X} {ι κ : Type*}
    [Fintype ι] [Fintype κ] (blk : ι → C(closedBall (0 : ℂ) 1 × I, X)) (own : κ × Bool → ι)
    (fst lst : κ × Bool → ℝ) (flp : κ → Bool) (hne : ∀ j, fst j ≠ lst j)
    (hlt : ∀ j, |lst j - fst j| < 2 * π)
    (hdis : ∀ j j', j ≠ j' → own j = own j' →
      Disjoint (range (rimArc (fst j) (lst j))) (range (rimArc (fst j') (lst j'))))
    (hglue : ∀ j t u, blk (own j) (rimArc (fst j) (lst j) t, u) =
      blk (own (j.1, !j.2)) (rimArc (fst (j.1, !j.2)) (lst (j.1, !j.2)) t, turnHeight (flp j.1) u))
    (heq : ∀ r r' p p', blk r p = blk r' p' → (r = r' ∧ p = p') ∨
      ∃ j t, r = own j ∧ p.1 = rimArc (fst j) (lst j) t ∧ r' = own (j.1, !j.2) ∧
        p'.1 = rimArc (fst (j.1, !j.2)) (lst (j.1, !j.2)) t ∧ p'.2 = turnHeight (flp j.1) p.2)
    (hU : ⋃ r, range (blk r) = W) (hP : ∀ r p, blk r p ∈ P ↔ p.2 = 0 ∨ p.2 = 1)
    (mk : ι → Set (closedBall (0 : ℂ) 1))
    (hmk : ∀ r, ∀ z ∈ mk r, ‖(z : ℂ)‖ = 1 ∧
      ∀ j, own j = r → ∀ t : I, rimArc (fst j) (lst j) t = z → t = 0 ∨ t = 1)
    (hmc : ∀ r, IsClosed (mk r))
    (hin : ∀ r (z : closedBall (0 : ℂ) 1) u, (‖(z : ℂ)‖ < 1 ∨
      ∃ j t, own j = r ∧ t ≠ 0 ∧ t ≠ 1 ∧ rimArc (fst j) (lst j) t = z) →
        blk r (z, u) ∈ interior W)
    (hmm : ∀ r, ∀ z ∈ mk r, ∀ u, blk r (z, u) ∈ interior W ∩ TopManifold.boundary 3 X)
    (hout : ∀ r (z : closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 →
      (∀ j, own j = r → ∀ t : I, rimArc (fst j) (lst j) t = z → t = 0 ∨ t = 1) → z ∉ mk r →
      ∀ u, blk r (z, u) ∉ interior W) :
    ∃ (b k : ℕ) (B : PreBlocks P W b k) (e : Fin b ≃ ι) (e' : Fin k ≃ κ),
      (∀ r, B.block r = blk (e r)) ∧ (∀ j, e (B.owner j) = own (e' j.1, j.2)) ∧
      ∀ j, B.first j = fst (e' j.1, j.2) ∧ B.last j = lst (e' j.1, j.2) := by
  let e := (Fintype.equivFin ι).symm
  let e' := (Fintype.equivFin κ).symm
  let jj : Fin (Fintype.card κ) × Bool → κ × Bool := fun j => (e' j.1, j.2)
  have hjj : Function.Injective jj := fun j j' h =>
    Prod.ext (e'.injective (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2
  have hsurj : ∀ J, ∃ j, jj j = J := fun J => ⟨(e'.symm J.1, J.2), by simp [jj]⟩
  have hto : ∀ {r J}, e.symm (own J) = r → own J = e r := fun h => by
    rw [← h, Equiv.apply_symm_apply]
  refine ⟨_, _,
    { block := fun r => blk (e r)
      owner := fun j => e.symm (own (jj j))
      first := fun j => fst (jj j)
      last := fun j => lst (jj j)
      flip := fun k => flp (e' k)
      first_ne_last := fun j => hne _
      abs_sub_lt := fun j => hlt _
      disjoint_arcs := fun j j' h ho => hdis _ _ (hjj.ne h) (e.symm.injective ho)
      glue := fun j t u => by
        simp only [Equiv.apply_symm_apply]
        exact hglue (jj j) t u
      eq_of_block_eq := fun r r' p p' h => by
        rcases heq _ _ p p' h with ⟨he, hp⟩ | ⟨J, t, h1, h2, h3, h4, h5⟩
        · exact Or.inl ⟨e.injective he, hp⟩
        · obtain ⟨j, rfl⟩ := hsurj J
          exact Or.inr ⟨j, t, (e.symm_apply_eq.2 h1.symm).symm, h2,
            (e.symm_apply_eq.2 h3.symm).symm, h4, h5⟩
      iUnion_range := by
        rw [← hU]
        exact e.surjective.iUnion_comp fun r => range (blk r)
      mem_iff := fun r => hP (e r)
      marked := fun r => mk (e r)
      marked_subset := fun r z hz =>
        ⟨(hmk _ z hz).1, fun j hj => (hmk _ z hz).2 (jj j) (hto hj)⟩
      isClosed_marked := fun r => hmc _
      mem_interior := fun r z u h => hin _ z u
        (h.imp_right fun ⟨j, t, hj, h'⟩ => ⟨jj j, t, hto hj, h'⟩)
      marked_mem := fun r z hz => hmm _ z hz
      notMem_interior := fun r z hz harc hm => hout _ z hz (fun J hJ t ht => by
        obtain ⟨j, rfl⟩ := hsurj J
        exact harc j (e.symm_apply_eq.2 hJ) t ht) hm },
    e, e', fun r => rfl, fun j => e.apply_symm_apply _, fun j => ⟨rfl, rfl⟩⟩

end SkeinStructure.Guts

end
