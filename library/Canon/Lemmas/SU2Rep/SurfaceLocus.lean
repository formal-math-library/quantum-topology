/-
The irreducible locus of the representation space of a closed surface.
-/
import Canon.Lemmas.SU2Rep.Character
import Canon.Lemmas.SU2Rep.LocusTangent
import Canon.Lemmas.SU2Rep.StandardGenerators
import Canon.Lemmas.Surface.PointPush.CentreTrivial

/-!
# The irreducible locus of a closed surface

The fundamental group of a closed surface of genus `g` has standard generators; for `g ≥ 2` its
irreducible locus is dense.

## Main results

* `Surface.IsOfType.exists_isStandardGenerators`
* `SU2Rep.IsStandardGenerators.dense_irreducibleLocus`
-/

open Matrix Topology
open scoped Manifold ContDiff commutatorElement

namespace Surface

/-- The surface relator is the product of the commutators of the generators. -/
theorem surfaceRelator_eq_commutatorProd (g : ℕ) : surfaceRelator g =
    SU2Rep.commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j : Fin g ⊕ Fin g))
      (fun j : Fin g => FreeGroup.of (Sum.inr j)) g := by
  unfold SU2Rep.commutatorProd surfaceRelator
  rw [List.take_of_length_le (by simp)]

/-- **The fundamental group of a closed surface of genus `g` has standard generators.** -/
theorem IsOfType.exists_isStandardGenerators {S : Type*} [TopologicalSpace S] {g : ℕ}
    (h : IsOfType S g 0 0) (x : S) :
    ∃ a b : Fin g → FundamentalGroup S x, SU2Rep.IsStandardGenerators a b := by
  obtain ⟨f⟩ := h.nonempty_homotopyEquiv (isOfType_of_homeomorph_standard (Homeomorph.refl _)) rfl
  obtain ⟨e⟩ := nonempty_fundamentalGroup_standard_mulEquiv g (f x)
  rw [surfaceRelator_eq_commutatorProd] at e
  exact ⟨_, _, (SU2Rep.isStandardGenerators_presentedGroup g).map_mulEquiv
    ((FundamentalGroup.mulEquivOfHomotopyEquiv f x).trans e).symm⟩

end Surface

namespace SU2Rep

variable {Γ : Type*} [Group Γ] {g : ℕ} {a b : Fin g → Γ}

/-- **Density.** For genus at least two every class is a limit of irreducible classes. -/
theorem IsStandardGenerators.dense_irreducibleLocus (hab : IsStandardGenerators a b)
    (hg : 2 ≤ g) : Dense (irreducibleLocus Γ) := by
  set rels : Set (FreeGroup (Fin g ⊕ Fin g)) :=
    {commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j : Fin g ⊕ Fin g))
      (fun j : Fin g => FreeGroup.of (Sum.inr j : Fin g ⊕ Fin g)) g} with hrels
  obtain ⟨e, -, -⟩ := hab.exists_mulEquiv_surfaceGroup
  let _ := homTopology Γ
  let _ : TopologicalSpace (PresentedGroup rels →* specialUnitaryGroup (Fin 2) ℂ) :=
    TopologicalSpace.induced (fun ρ γ => ρ γ) inferInstance
  have hd := dense_setOf_not_commute_surfaceGroup hg (rels := rels) (by
    rw [hrels, ← Surface.surfaceRelator_eq_commutatorProd]
    rfl) ⟨rfl⟩
  let T : (PresentedGroup rels →* specialUnitaryGroup (Fin 2) ℂ) → RepSpace Γ :=
    fun ρ => RepSpace.mk (ρ.comp e.symm.toMonoidHom)
  have hc : Continuous T := by
    refine continuous_coinduced_rng.comp (continuous_iInf_rng.2 fun γ => continuous_induced_rng.2 ?_)
    exact (continuous_apply (e.symm γ)).comp continuous_induced_dom
  have hs : Function.Surjective T := fun c => by
    obtain ⟨ρ, rfl⟩ := Quotient.exists_rep c
    refine ⟨ρ.comp e.toMonoidHom, congrArg RepSpace.mk ?_⟩
    ext1 γ
    simp
  refine (hs.denseRange.dense_image hc hd).mono ?_
  rintro _ ⟨ρ, ⟨γ, δ, hne⟩, rfl⟩
  refine mk_mem_irreducibleLocus_iff.2 ((forall_invariant_iff_exists_not_commute _).2
    ⟨e γ, e δ, ?_⟩)
  simpa using hne

end SU2Rep
