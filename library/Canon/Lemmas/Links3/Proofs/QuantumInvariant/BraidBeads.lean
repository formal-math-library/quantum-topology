import Canon.Bridge.Proofs.Braid.Pure
import Canon.Lemmas.Links3.Braid.PermTraceMultilinear
import Canon.Lemmas.Links3.Proofs.QuantumInvariant.BeadStateValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BraidBeads.Diagram
import Canon.Published3.Braid.UniversalInvariant

/-!
# The beads of a braid word

`Canon.BraidBeads.strandBeads` names the strands of a braid by the points of any type and reads the
letters of the braid by their numbers, `Published3.braidBeads` numbers the strands by their places
at the top. For the R-matrix of a ribbon Hopf algebra both give the same element of the tensor
power, and so do the beads of one crossing. The value of a closed braid for a trace is that of a
linear form on the universal invariant of the closure.

## Main results

* `Published3.Links.BraidBeads.letterBeads_eq_crossingBeads`
* `Published3.Links.BraidBeads.strandBeads_eq_braidBeads`
* `Published3.Links.BraidBeads.closedWordValue_eq_of_draws`
-/

noncomputable section

open scoped TensorProduct
open Canon.BraidBeads Canon.BraidGroup

namespace Published3.Links.BraidBeads

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H} {v : H}
  (hv : Canon.IsRibbonElement R v) {ι : Type*} [DecidableEq ι] {n : ℕ}

/-- The R-matrix of a ribbon Hopf algebra as an invertible element. -/
abbrev rMatrix : (H ⊗[k] H)ˣ := hv.isUniversalRMatrix.isUnit.unit

/-- **Beads of a crossing agree.** Let `e` number the strands from 0. The beads of a letter on the
strands with the numbers `i` and `i + 1` are the beads of the crossing at the place `i`. -/
theorem letterBeads_eq_crossingBeads (e : Fin n ≃ ι) (a : Fin (n - 1) × Bool) :
    letterBeads hv a.2 (e (left a.1)) (e (right a.1)) =
      PiTensorProduct.reindex k (fun _ => H) e (crossingBeads (rMatrix hv) a) := by
  obtain ⟨i, o⟩ := a
  cases o
  · exact (rename_legs e (right i) (left i) _).symm
  · exact (rename_legs e (left i) (right i) _).symm

/-- **Beads of a braid agree.** Let `e` number the strands by their places at the top of a braid
word. The beads of the word on the named strands are the universal invariant of the word, its
factors named by `e`. -/
theorem strandBeads_eq_braidBeads (e : Fin n ≃ ι) (w : Braid.Word n) {ν : ℕ → ι}
    (hν : ∀ i : Fin n, ν i = e i) :
    strandBeads hv (w.map (Prod.map Fin.val id)) ν =
      PiTensorProduct.reindex k (fun _ => H) e (braidBeads (rMatrix hv) w) := by
  induction w generalizing e ν with
  | nil => exact (map_one (rename e)).symm
  | cons a w ih =>
    obtain ⟨i, o⟩ := a
    have h := ih ((_root_.Braid.BraidGroup.adjSwap n i).trans e)
      (ν := ν ∘ Equiv.swap (i : ℕ) (i + 1)) fun j => by
        rw [Equiv.trans_apply, ← hν]
        refine congrArg ν ?_
        simp only [_root_.Braid.adjSwap_eq_swap, Equiv.swap_apply_def, Fin.ext_iff, left, right]
        split_ifs <;> rfl
    change strandBeads hv _ (ν ∘ Equiv.swap (i : ℕ) (i + 1)) *
      letterBeads hv o (ν i) (ν (i + 1)) = _
    rw [h, braidBeads]
    refine Eq.trans ?_ (map_mul (rename e) _ _).symm
    refine congrArg₂ _ (PiTensorProduct.reindex_reindex ..).symm ?_
    refine Eq.trans ?_ (letterBeads_eq_crossingBeads hv e (i, o))
    exact congrArg₂ (letterBeads hv o) (hν (left i)) (hν (right i))

/-- The evaluation of beads along the cycles of the inverse of a permutation, later beads to the
left, is the trace monomial of the permutation. -/
theorem cycleTrace_inv_eq_permTrace [Fintype ι] {μ : H →ₗ[k] k}
    (hμ : ∀ x y, μ (x * y) = μ (y * x)) (σ : Equiv.Perm ι) (x : ⨂[k] _ : ι, H) :
    cycleTrace μ σ⁻¹ x = PiTensorProduct.lift (permTraceMultilinear μ hμ σ) x := by
  have hC : IsCycleList σ⁻¹ ((cycleList σ).map List.reverse) := by
    obtain ⟨hn, hm, he, hc⟩ := isCycleList_cycleList σ
    refine ⟨?_, fun p => ?_, fun l hl => ?_, fun l hl => ?_⟩
    · rw [List.nodup_flatten] at hn ⊢
      refine ⟨fun l hl => ?_, List.pairwise_map.2 (hn.2.imp fun h => by simpa using h)⟩
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl
      exact List.nodup_reverse.2 (hn.1 m hm)
    · obtain ⟨l, hl, hp⟩ := List.mem_flatten.1 (hm p)
      exact List.mem_flatten.2 ⟨_, List.mem_map_of_mem hl, List.mem_reverse.2 hp⟩
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl
      simpa using he m hm
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl
      obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil (he m hm)
      refine List.map_injective_iff.2 σ.injective ?_
      rw [List.map_rotate, List.map_reverse (f := σ), hc _ hm]
      simp [Function.comp_def]
  induction x using PiTensorProduct.induction_on with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | smul_tprod c f =>
    rw [map_smul, map_smul, hC.cycleTrace_eq hμ, PiTensorProduct.lift.tprod]
    congr 1
    change _ = InvariantTheory.permTrace μ hμ σ f
    rw [InvariantTheory.permTrace, listsValue, List.map_map, cycleList, List.map_map,
      ← Finset.prod_map_toList]
    refine congrArg List.prod (List.map_congr_left fun q _ => ?_)
    conv_rhs => rw [← Quotient.out_eq q]
    simp only [Function.comp_apply, listWord, List.map_reverse, List.reverse_reverse, orbitList,
      List.map_map]
    rfl

/-- The value of a closed braid word on at least one strand, for a trace `μ` on a ribbon Hopf
algebra, from the universal invariant of the braid: the inverse of the balanced element is put on
every strand, and `μ` is applied along the cycles of the permutation of the braid. -/
theorem closedWordValue_eq_permTrace [NeZero n] {μ : H →ₗ[k] k}
    (hμ : ∀ x y, μ (x * y) = μ (y * x)) (w : Braid.Word n) :
    closedWordValue hv μ w =
      PiTensorProduct.lift (permTraceMultilinear μ hμ (toPerm (ofWord w)))
        (closingBeads hv (Fin n) * braidBeads (rMatrix hv) w) := by
  rw [closedWordValue, cycleTrace_inv_eq_permTrace hμ]
  congr 2
  refine (strandBeads_eq_braidBeads hv (Equiv.refl _) w topName_val).trans ?_
  rw [PiTensorProduct.reindex_refl]
  rfl

section Closure

open Canon.SlicedTangle Diagram Sliced LinkBeads DirectedStrands

universe u₁ u₂

/-- **Values of closed braids agree.** Let the word `W` draw the closure of a braid word `w`, which
is read from the other side and closed up on its right. Then there is one starting point on each
component of `W` such that, for every trace `μ` on a ribbon Hopf algebra with balancing element `κ`,
the value of the closed word `w` is that of `f ⊗ ⋯ ⊗ f` on the universal invariant of the link drawn
by `W`. Here `f` is the linear form with the values `f (tr_q x) = μ (κ x)` on the quotient of the
universal quantum trace. -/
theorem closedWordValue_eq_of_draws {κ : Type*} {m : ℕ} {c : Fin (m + 1) → κ}
    {w : Canon.BraidWord (m + 1)} {W : List (List Elementary)}
    (h : Canon.BraidWord.topColours c (w.map (Prod.map Fin.rev _root_.id)) = c)
    (hW : Draws W ((closeUp (Canon.BraidWord.cutClosure c
      (w.map (Prod.map Fin.rev _root_.id)) h)).colourStrands fun _ => ())) :
    ∃ (n : ℕ) (g : Fin n → ℕ × Bool × ℕ), IsStart W g ∧
      ∀ {k : Type u₁} {H : Type u₂} [CommRing k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H} {v : H}
        (hv : Canon.IsRibbonElement R v) {μ : H →ₗ[k] k} (_ : ∀ x y, μ (x * y) = μ (y * x))
        {f : (H ⧸ adjointRelations k H) →ₗ[k] k}
        (_ : ∀ x, f (universalQuantumTrace k H x) = μ (Hopf.balancingElement k R v * x)),
        closedWordValue hv μ w =
          Hopf.piTensorForm k (fun _ => f) (universalLinkInvariant k R v W g) := by
  obtain ⟨g, hg, hval⟩ := BeadStateValue.value_eq_of_draws.{u₁, u₂} _ hW
  refine ⟨_, g, hg, fun {k H} _ _ _ {R v} hv {μ} hμ {f} hf => ?_⟩
  obtain ⟨f', hf', hlink⟩ := BeadStateValue.exists_form (SharedLemmasB.isRibbonElement_iff.1 hv) hμ
  obtain rfl : f' = f :=
    Submodule.linearMap_qext _ (LinearMap.ext fun x => (hf' x).trans (hf x).symm)
  rw [← value_closeUp_cutClosure hv μ hμ c w h,
    hval (Equiv.refl _) g (fun i => ((hg.isEnd i).orbit_closed hW.1).2.2.2.2) hv hμ, one_mul]
  exact (hlink hW.1 hg).symm

end Closure

end Published3.Links.BraidBeads

end
