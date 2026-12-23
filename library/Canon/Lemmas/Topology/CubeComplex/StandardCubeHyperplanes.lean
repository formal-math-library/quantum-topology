/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Topology.SpecialCubeComplex
import Canon.Lemmas.Topology.CubeComplex.StandardCube

/-!
# The hyperplanes of the standard cube

In the cube `[0,1]ᴺ` an edge is moved to every other edge of its direction by passing across
squares, so there is one hyperplane for each of the `N` directions, although there are
`N * 2ᴺ⁻¹` edges.  A single square does not do this as soon as `N ≥ 3`.
-/

noncomputable section

namespace CubeComplex.StandardCube

variable {N : ℕ}

/-- Moving an end across a square in another direction gives an opposite end. -/
theorem isOpposite_endOf_update (w : Fin N → Bool) {i j : Fin N} (hij : i ≠ j) :
    (complex N).IsOpposite (endOf w i) (endOf (Function.update w j (!w j)) i) := by
  classical
  have hcard : ({i, j} : Finset (Fin N)).card = 2 := Finset.card_pair hij
  set f := ({i, j} : Finset (Fin N)).orderEmbOfFin hcard with hf
  have hrange : Set.range f = {i, j} := by
    rw [hf, Finset.range_orderEmbOfFin, Finset.coe_pair]
  let e : Face N 2 := ⟨f, fun k => if ∃ l, f l = k then false else w k, fun l => if_pos ⟨l, rfl⟩⟩
  obtain ⟨p, hp⟩ : i ∈ Set.range f := hrange ▸ Or.inl rfl
  obtain ⟨q, hq⟩ : j ∈ Set.range f := hrange ▸ Or.inr rfl
  have hpq : p ≠ q := fun h => hij (by rw [← hp, ← hq, h])
  have hcorner : ∀ v : Fin N → Bool, (∀ k, k ∉ Set.range f → v k = w k) →
      cornerVertex e (fun l => v (f l)) = v := fun v hv => funext fun k => by
    by_cases hk : ∃ l, f l = k
    · obtain ⟨l, rfl⟩ := hk
      exact cornerVertex_free e _ l
    · rw [cornerVertex_fixed e _ fun l hl => hk ⟨l, hl⟩]
      exact (if_neg hk).trans (hv k hk).symm
  have hupd : (Function.update (fun l => w (f l)) q (!w (f q))) =
      fun l => Function.update w j (!w j) (f l) := funext fun l => by
    by_cases hl : l = q
    · subst hl
      simp [hq]
    · have : f l ≠ j := fun h => hl (f.injective (h.trans hq.symm))
      simp [hl, this]
  refine ⟨e, fun l => w (f l), p, q, hpq, (isEdgeAt_iff e _ p _).2 ?_,
    (isEdgeAt_iff e _ p _).2 ?_⟩
  · rw [hcorner w fun _ _ => rfl]
    exact congrArg (endOf w) hp.symm
  · rw [hupd, hcorner _ fun k hk =>
      Function.update_of_ne (fun h : k = j => hk (h ▸ ⟨q, hq⟩)) _ _]
    exact congrArg (endOf _) hp.symm

/-- Two ends of one direction with one value there are parallel. -/
theorem parallel_endOf (i : Fin N) (w v : Fin N → Bool) (h : w i = v i) :
    (complex N).Parallel (endOf w i) (endOf v i) := by
  classical
  induction hs : (Finset.univ.filter fun k => w k ≠ v k).card generalizing w with
  | zero =>
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hs
    obtain rfl : w = v := funext fun k => not_not.1 (hs (Finset.mem_univ k))
    exact Relation.EqvGen.refl _
  | succ n ih =>
    obtain ⟨j, hj⟩ : (Finset.univ.filter fun k => w k ≠ v k).Nonempty :=
      Finset.card_pos.1 (by omega)
    have hjne : w j ≠ v j := (Finset.mem_filter.1 hj).2
    have hij : i ≠ j := fun e => hjne (e ▸ h)
    refine Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.rel _ _ (isOpposite_endOf_update w hij)) (ih _ ?_ ?_)
    · rw [Function.update_of_ne hij]
      exact h
    · have heq : (Finset.univ.filter fun k => Function.update w j (!w j) k ≠ v k) =
          (Finset.univ.filter fun k => w k ≠ v k).erase j := by
        ext k
        by_cases hk : k = j
        · subst hk
          cases hw : w k <;> cases hv : v k <;> simp_all
        · simp [hk]
      rw [heq, Finset.card_erase_of_mem hj, hs]
      rfl

/-- All ends of one direction lie on one hyperplane, up to orientation. -/
theorem sameHyperplane_of_direction_eq {a b : (complex N).End} (h : direction a = direction b) :
    (complex N).SameHyperplane a b := by
  rw [← endOf_vertex a, ← endOf_vertex b, h]
  set i := direction b
  by_cases hv : vertex a i = vertex b i
  · exact Or.inl (parallel_endOf i _ _ hv)
  · refine Or.inr ?_
    have hrev : (endOf (vertex b) i).reverse =
        endOf (Function.update (vertex b) i (!vertex b i)) i := by
      refine Prod.ext (Face.ext rfl ?_) ?_
      · simp [End.reverse, endOf, Function.update_idem]
      · simp [End.reverse, endOf]
    rw [hrev]
    refine parallel_endOf i _ _ ?_
    cases ha : vertex a i <;> cases hb : vertex b i <;> simp_all

end CubeComplex.StandardCube

end
