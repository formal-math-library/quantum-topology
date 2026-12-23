/-
All but finitely many points of a smooth curve are fixed by no nontrivial automorphism.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Compact.Connected
import Canon.Lemmas.StableMappingClass.Recon.Automorphisms
import Canon.Lemmas.StableMappingClass.Recon.Framed.VectorRigidity

/-!
# Points in general position

A smooth stable curve has finitely many automorphisms, and each other than the identity fixes
finitely many points, so off a finite set no point is a mark or is fixed by one of them.

## Main results

* `StableMappingClass.Recon.exists_finite_forall_fixed`.
-/

open Set Function StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {g n : ℕ}

/-- **Points in general position.**  Off a finite set containing the marks, an automorphism that
fixes a point is the identity. -/
theorem exists_finite_forall_fixed (hg : 2 < 2 * g + n) {C : StableNodalCurve g n}
    (hC : C.nodes = 0) :
    ∃ F : Set C.carrier, F.Finite ∧ range C.mark ⊆ F ∧
      ∀ e, IsNodalIso C C e → ∀ x ∉ F, e.toEquiv x = x → ∀ y, e.toEquiv y = y := by
  have := C.compactSpace
  have := connectedSpace_carrier_of_nodes_eq_zero C hC
  have := finite_automorphisms hg C
  refine ⟨range C.mark ∪ ⋃ σ : {σ : automorphisms C // σ ≠ 1},
      {x | (σ.1 : Equiv.Perm C.carrier) x = x},
    (finite_range _).union (finite_iUnion fun σ => ?_), subset_union_left, ?_⟩
  · obtain ⟨e, -, hσ⟩ := mem_automorphisms.1 σ.1.2
    have hne : e.toEquiv ≠ Equiv.refl C.carrier := fun h =>
      σ.2 (Subtype.ext (hσ.symm.trans h))
    rw [← hσ]
    exact (ncard_fixedPoints_le e hne).1
  · intro e he x hx hfix y
    by_contra hy
    refine hx (.inr (mem_iUnion.2 ⟨⟨⟨e.toEquiv, e, he, rfl⟩, fun h => hy ?_⟩, hfix⟩))
    exact Equiv.congr_fun (congrArg Subtype.val h) y

end StableMappingClass.Recon
