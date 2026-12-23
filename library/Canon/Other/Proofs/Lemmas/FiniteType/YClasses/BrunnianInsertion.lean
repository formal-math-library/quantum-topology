import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.RealisationBrunnian
import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.BrunnianWindow
import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.DeepBraids
import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.SlotWindow
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.ClosureClassMoves

/-!
# Deep pure braids do not change the `Y_n`-class of a surgery braid

A Brunnian word of degree `n` inserted on the first strands of a closed braid with numbers is
surgery on a tree with `n` nodes, so it keeps the `Y_n`-class of the presented homology sphere.
Hence so does every pure braid of depth `n`.

## Main results

* `Canon.BraidGroup.ofClass_eq_of_mul_brunnianWord`
* `Canon.BraidGroup.apply_closureClass_mul_of_respects_ofClass`
-/

noncomputable section

namespace Canon.BraidGroup

open BraidWord (brunnianWord)
open scoped commutatorElement

variable {N n : ℕ}

/-- The Brunnian braid of positive degree on the first strands is a commutator of pure braids. -/
theorem inclusion_brunnianWord_mem_commutator (d : ℕ) (h : d + 1 + 2 ≤ N) :
    inclusion h (ofWord (brunnianWord (d + 1))) ∈
      ⁅pureBraidGroup N, pureBraidGroup N⁆ := by
  rw [SlicedTangle.ofWord_brunnianWord_succ, map_commutatorElement]
  exact Subgroup.commutator_mem_commutator
    (MonoidHom.mem_ker.2 (toPerm_inclusion _ _
      (toPerm_inclusion _ _ (BraidWord.toPerm_brunnianWord d))))
    (MonoidHom.mem_ker.2 (toPerm_inclusion _ _ (toPerm_natGen_sq _ _)))

/-- Inserting the Brunnian braid of degree `n` on the first strands keeps the `Y_n`-class. -/
theorem ofClass_eq_of_mul_brunnianWord (hn : 1 ≤ n) (h : n + 2 ≤ N) {β : BraidGroup N}
    {φ : Fin N → ℤ} {c c' : HomologySphereClass} (hc : IsClosureClass β φ c)
    (hc' : IsClosureClass (β * inclusion h (ofWord (brunnianWord n))) φ c') :
    SphereYClass.ofClass n c = SphereYClass.ofClass n c' := by
  obtain ⟨u, rfl⟩ := ofWord_surjective β
  obtain ⟨L, L', f, e, ε, U, hU, hbox, he, hm, ⟨v, hv, hm'⟩, hi⟩ :=
    BraidWord.exists_slotWindow h u (brunnianWord n) (BraidWord.toPerm_brunnianWord n)
  exact ofClass_eq_of_window hn le_rfl h (SlabTangle.isRealised_brunnianWord n) e hU hbox he hm hm'
    (fun i => (hi i).1) (fun i => (hi i).2.1) (fun i => (hi i).2.2) hc (hv ▸ hc')

/-- A function of the presented classes that sees only the `Y_n`-class does not change when a
pure braid of depth `n` is inserted. -/
theorem apply_closureClass_mul_of_respects_ofClass {X : Type*} (hn : 1 ≤ n)
    (F : (HomologySphereClass →₀ ℚ) → X)
    (hF : ∀ c c', SphereYClass.ofClass n c = SphereYClass.ofClass n c' →
      F (Finsupp.single c 1) = F (Finsupp.single c' 1))
    (β : BraidGroup N) {x : BraidGroup N} (hx : x ∈ (pureBraidGroup N).lowerCentralSeries n)
    (φ : Fin N → ℤ) : F (closureClass (β * x) φ) = F (closureClass β φ) := by
  refine apply_closureClass_mul_of_mem_lowerCentralSeries F (fun {M} h γ ψ => ?_) β hx φ
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have hiff := exists_isClosureClass_mul_iff (β := γ) (φ := ψ)
    (inclusion_brunnianWord_mem_commutator d h)
  by_cases hex : ∃ c, IsClosureClass γ ψ c
  · obtain ⟨c, hc⟩ := hex
    obtain ⟨c', hc'⟩ := hiff.2 ⟨c, hc⟩
    rw [hc.closureClass_eq, hc'.closureClass_eq]
    exact hF _ _ (ofClass_eq_of_mul_brunnianWord hn h hc hc').symm
  · rw [closureClass_of_not hex, closureClass_of_not (hiff.not.2 hex)]

end Canon.BraidGroup

end
