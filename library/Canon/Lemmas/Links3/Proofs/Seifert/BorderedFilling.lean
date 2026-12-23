import Canon.Lemmas.Links3.Proofs.Seifert.BorderedGroup
import Canon.Published3.Seifert.DehnFilling

/-!
# Dehn fillings of Seifert fibre spaces with boundary

The isomorphism between the group of a Seifert fibre space with boundary in the proofs and the
official one respects the homomorphisms to the groups of the Dehn fillings.

## Main results

* `Published3.Links.SeifertBordered.toFilling_borderedGroupEquiv`
-/

namespace Published3.Links.SeifertBordered

open LowDimensionalTopology NormalSurfaces Seifert SeifertPresentation

variable {ε : Bool} {g n r : ℕ} (α : Fin r → ℕ) (β : Fin r → ℤ)

/-- The group of a Dehn filling, with the invariants `(P, B j)` at the cores of the solid tori. -/
def fillingGroupEquiv (ε : Bool) (g P : ℕ) (B : Fin n → ℤ) :
    SeifertClass.SeifertGroup ε g (SeifertBordered.fillOrders α n P) (Fin.append β B) 0 ≃*
      SeifertGroup ε g 0 (Fin.append (fun i => (α i, β i)) fun j => (P, B j)) :=
  presentedGroupCongr (Equiv.optionCongr (generatorEquiv g (r + n) ε)) <| by
    rw [normalClosure_image_seifertRels]
    refine congrArg (fun p => Subgroup.normalClosure (seifertRelators ε g 0 p)) (funext fun i => ?_)
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp [SeifertBordered.fillOrders]

/-- **Dehn fillings.** The isomorphisms respect the homomorphisms to the group of the Dehn filling
with the multiplicity `P` at every boundary torus. -/
theorem toFilling_borderedGroupEquiv (P : ℕ) (B : Fin n → ℤ)
    (x : SeifertBordered.BorderedGroup ε g n α β) :
    BorderedGroup.toFilling (fun i => (α i, β i)) (fun j => (P, B j))
        (borderedGroupEquiv α β ε g n x) =
      fillingGroupEquiv α β ε g P B (SeifertBordered.fill P B x) := by
  refine DFunLike.congr_fun (PresentedGroup.ext (φ := (BorderedGroup.toFilling
    (fun i => (α i, β i)) fun j => (P, B j)).comp (borderedGroupEquiv α β ε g n).toMonoidHom)
    (ψ := (fillingGroupEquiv α β ε g P B).toMonoidHom.comp (SeifertBordered.fill P B))
    fun y => ?_) x
  simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
    borderedGroupEquiv_of, SeifertBordered.fill_of, BorderedGroup.toFilling,
    PresentedGroup.toGroup.of]
  exact (presentedGroupCongr_of (Equiv.optionCongr (generatorEquiv g (r + n) ε)) _ y).symm

end Published3.Links.SeifertBordered
