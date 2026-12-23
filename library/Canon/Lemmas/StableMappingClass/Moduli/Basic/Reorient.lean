/-
Stable curves with the branches of some nodes listed in the other order.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Basic.Isomorphism

/-!
# Listing branches in the other order

The branches of the nodes of a stable curve may be listed in either order: the curve so obtained has
the same class and the same nodes.

## Main definitions

* `reorient`: the curve with the branches of the chosen nodes exchanged.

## Main results

* `mk_reorient`, `nodePairs_reorient`.
-/

open Function Set Topology
open scoped Manifold

noncomputable section

namespace StableMappingClass.Moduli

variable {g n : ℕ} (C : StableNodalCurve g n) (σ : Fin C.nodes → Bool)

/-- A branch named in the new order. -/
def reorientEquiv : Fin C.nodes × Bool ≃ Fin C.nodes × Bool where
  toFun p := (p.1, xor p.2 (σ p.1))
  invFun p := (p.1, xor p.2 (σ p.1))
  left_inv p := by simp
  right_inv p := by simp

/-- A branch in the new order is the branch named by `reorientEquiv` in the old one. -/
theorem ite_swap_eq (p : Fin C.nodes × Bool) :
    (if p.2 then (if σ p.1 then (C.node p.1).swap else C.node p.1).2
      else (if σ p.1 then (C.node p.1).swap else C.node p.1).1) =
      if (reorientEquiv C σ p).2 then (C.node (reorientEquiv C σ p).1).2
      else (C.node (reorientEquiv C σ p).1).1 := by
  obtain ⟨k, b⟩ := p
  cases b <;> cases h : σ k <;> simp [reorientEquiv, h]

/-- **The curve with the branches of some nodes exchanged.** -/
def reorient : StableNodalCurve g n :=
  haveI := C.compactSpace
  { carrier := C.carrier
    nodes := C.nodes
    node := fun k => if σ k then (C.node k).swap else C.node k
    mark := C.mark
    injective_branch := fun p q h => by
      simp only [ite_swap_eq] at h
      exact (reorientEquiv C σ).injective (C.injective_branch h)
    injective_mark := C.injective_mark
    mark_ne_branch := fun i p => by
      rw [ite_swap_eq]
      exact C.mark_ne_branch i _
    connected := by
      have := C.connected
      have h : ∀ x y : C.carrier, (∃ k, C.node k = (x, y)) →
          (Quot.mk (fun x y => ∃ k, (if σ k then (C.node k).swap else C.node k) = (x, y)) x) =
            Quot.mk _ y := by
        rintro x y ⟨k, hk⟩
        cases hσ : σ k
        · exact Quot.sound ⟨k, by simp [hσ, hk]⟩
        · exact (Quot.sound ⟨k, by simp [hσ, hk]⟩).symm
      refine Surjective.connectedSpace (f := Quot.lift (Quot.mk _) h) ?_
        (continuous_quot_lift h continuous_quot_mk)
      intro z
      obtain ⟨x, rfl⟩ := Quot.exists_rep z
      exact ⟨Quot.mk _ x, rfl⟩
    genus_eq := C.genus_eq
    stable := fun x hx => (C.stable x hx).trans (Nat.add_le_add_left
      (Nat.card_congr ((reorientEquiv C σ).subtypeEquiv fun p => by
        rw [ite_swap_eq])).ge _) }

/-- It has the same class. -/
theorem mk_reorient :
    StableNodalCurve.Moduli.mk (reorient C σ) = StableNodalCurve.Moduli.mk C := by
  refine mk_eq_mk_iff.2 ⟨biholRefl C.carrier,
    isNodalIso_of_equiv (C := reorient C σ) (D := C) (Equiv.refl _) (fun k => ?_) fun _ => rfl⟩
  change C.node k = _ ∨ C.node k = _
  cases h : σ k
  · exact Or.inl (by simp [reorient, h, biholRefl]; rfl)
  · exact Or.inr (by simp [reorient, h, biholRefl]; rfl)

/-- It has the same nodes. -/
theorem nodePairs_reorient : (reorient C σ).nodePairs = C.nodePairs := by
  unfold StableNodalCurve.nodePairs
  refine congrArg range (funext fun k => ?_)
  cases h : σ k <;> simp [reorient, h, Sym2.eq_swap]

end StableMappingClass.Moduli
