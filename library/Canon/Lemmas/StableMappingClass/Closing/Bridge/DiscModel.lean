/-
The disc group of one hole as the stabiliser of the surface relator.
-/
import Canon.Lemmas.GroupTheory.SurfaceWordAutomorphisms
import Canon.Lemmas.StableMappingClass.Closing.NormalForm

/-!
# The disc group of one hole

With one hole the group of the holed surface is free on the handles and the loop of the hole is
the inverse of the surface relator, so the disc group is the stabiliser of the relator.

## Main results

* `StableMappingClass.Closing.exists_discEquiv`: a group acting faithfully as the stabiliser of
  the relator is the disc group of one hole.
-/

open Surface Surface.Johnson

noncomputable section

namespace StableMappingClass.Closing

variable {g : ℕ}

/-- The group of the surface with one hole is free on the handles. -/
def handleEquiv (g : ℕ) : FreeGroup (Fin g ⊕ Fin g) ≃* holedGroup g 0 :=
  FreeGroup.freeGroupCongr (Equiv.sumEmpty (Fin g ⊕ Fin g) (Fin 0)).symm

/-- The isomorphism is the inclusion of the handles. -/
@[simp]
theorem handleEquiv_apply (y : FreeGroup (Fin g ⊕ Fin g)) :
    handleEquiv g y = handleHom g 0 y := rfl

/-- The only loop is the inverse of the relator. -/
theorem circle_zero : circle g 0 0 = (handleHom g 0 (surfaceRelator g))⁻¹ := by
  rw [show (0 : Fin 1) = Fin.last 0 from rfl, circle, Fin.lastCases_last]
  simp [handleProd]

/-- A stabiliser element as a normalised framed automorphism. -/
def stabilizerToNormalised (g : ℕ) : wordStabilizer g →* normalisedAut g 0 0 :=
  MonoidHom.mk'
    (fun θ => ⟨⟨⟨fun _ => 1, MulAut.congr (handleEquiv g) θ.1⟩, fun j => by
      obtain rfl := Fin.fin_one_eq_zero j
      have h : θ.1 (surfaceRelator g) = surfaceRelator g := θ.2
      simp only [inv_one, one_mul, mul_one]
      rw [circle_zero, map_inv, ← handleEquiv_apply]
      change (handleEquiv g (θ.1 ((handleEquiv g).symm (handleEquiv g (surfaceRelator g)))))⁻¹ = _
      rw [MulEquiv.symm_apply_apply, h]⟩, rfl⟩)
    fun a b => by
      refine Subtype.ext (Subtype.ext (SemidirectProduct.ext ?_ ?_))
      · funext j
        simp
      · exact map_mul (MulAut.congr (handleEquiv g)) a.1 b.1

/-- The stabiliser of the relator is the group of normalised framed automorphisms. -/
theorem bijective_stabilizerToNormalised (g : ℕ) :
    Function.Bijective (stabilizerToNormalised g) := by
  refine ⟨fun a b h => Subtype.ext ((MulAut.congr (handleEquiv g)).injective
    (congrArg (fun s : normalisedAut g 0 0 => s.1.1.right) h)), fun s => ?_⟩
  refine ⟨⟨(MulAut.congr (handleEquiv g)).symm s.1.1.right, ?_⟩, Subtype.ext (Subtype.ext
    (SemidirectProduct.ext (funext fun j => ?_)
      ((MulAut.congr (handleEquiv g)).apply_symm_apply _)))⟩
  · change (handleEquiv g).symm (s.1.1.right (handleEquiv g (surfaceRelator g))) = surfaceRelator g
    have h := apply_circle_of_mem s.2
    rw [circle_zero, map_inv, inv_inj] at h
    rw [handleEquiv_apply, h, ← handleEquiv_apply, MulEquiv.symm_apply_apply]
  · obtain rfl := Fin.fin_one_eq_zero j
    exact (mem_normalisedAut.1 s.2).symm

/-- **The disc group of one hole from a faithful action**: a group acting faithfully on the free
group with the stabiliser of the relator as image is the disc group of one hole. -/
theorem exists_discEquiv {M : Type*} [Group M]
    (α : M →* MulAut (FreeGroup (Fin g ⊕ Fin g))) (hinj : Function.Injective α)
    (hrange : α.range = wordStabilizer g) :
    ∃ E : M ≃* discGroup g 0, ∀ x, ∃ s : framedAut g 0, E x = QuotientGroup.mk s ∧
      ∀ y, s.1.right (handleHom g 0 y) = handleHom g 0 (α x y) := by
  refine ⟨(((MonoidHom.ofInjective hinj).trans (MulEquiv.subgroupCongr hrange)).trans
    (MulEquiv.ofBijective _ (bijective_stabilizerToNormalised g))).trans (normalisedEquiv g 0 0),
    fun x => ⟨_, rfl, fun y => ?_⟩⟩
  change handleEquiv g (α x ((handleEquiv g).symm (handleHom g 0 y))) = _
  rw [← handleEquiv_apply, MulEquiv.symm_apply_apply, handleEquiv_apply]

end StableMappingClass.Closing
