/-
Fillings of commutators and the value of a two-cocycle on them.
-/
import Canon.Lemmas.StableMappingClass.Kappa.BoundaryTransfer
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# Fillings of commutators

An element of the commutator subgroup of a group mapping into the kernel of `p : U → G` bounds in
the induced bar complex.  A cocycle that is the differential of a function `q` on that group has
the value of `q` on such fillings, and, when the kernel has no second homology, on every filling.

## Main results

* `StableMappingClass.exists_filling_eval`: a filling with this value.
* `StableMappingClass.evalChain_eq_of_boundary`: any other has the same.
-/

universe u

open CategoryTheory Finsupp Rep groupCohomology

noncomputable section

namespace StableMappingClass

variable {k : Type u} [CommRing k] {U G F : Type u} [Group U] [Group G] [Group F] {p : U →* G}

/-- **A commutator is filled**, with the value of the potential. -/
theorem exists_filling_eval {ι : F →* U} (hι : ∀ a, p (ι a) = 1) {e : (Fin 2 → U) → k} {q : F → k}
    (hq : ∀ a b, e ![ι a, ι b] = q b - q (a * b) + q a) {w : F} (hw : w ∈ commutator F) :
    ∃ b, (inducedBarD k p 1).hom b = single ![ι w] (.single 1 1) ∧ evalChain e b = q w := by
  let Φ : ((Fin 2 → U) →₀ MonoidAlgebra k G) →ₗ[k]
      ((Fin 1 → U) →₀ MonoidAlgebra k G) × k :=
    LinearMap.prod (inducedBarD k p 1).hom.toLinearMap (evalChain e)
  let v : F → ((Fin 1 → U) →₀ MonoidAlgebra k G) × k :=
    fun a => (single ![ι a] (.single 1 1), q a)
  have hrel : ∀ a b, v a + v b - v (a * b) = Φ (single ![ι a, ι b] (.single 1 1)) := fun a b => by
    refine Prod.ext ?_ ?_
    · refine Eq.trans ?_ (inducedBarD_pair p (ι a) (ι b) 1 1).symm
      simp [v, hι, map_mul]
      abel
    · simp only [v, Φ, LinearMap.prod_apply, Function.prod, Prod.snd_sub, Prod.snd_add,
        evalChain_single, hq, one_mul]
      ring
  let f : F →* Multiplicative ((((Fin 1 → U) →₀ MonoidAlgebra k G) × k) ⧸ LinearMap.range Φ) :=
    MonoidHom.mk' (fun a => Multiplicative.ofAdd (Submodule.Quotient.mk (v a))) fun a b => by
      rw [← ofAdd_add, ← Submodule.Quotient.mk_add]
      refine congrArg Multiplicative.ofAdd ((Submodule.Quotient.eq _).2 ?_)
      exact ⟨-single ![ι a, ι b] (.single 1 1), by rw [map_neg, ← hrel, neg_sub]⟩
  obtain ⟨b, hb⟩ := (Submodule.Quotient.mk_eq_zero _).1
    (congrArg Multiplicative.toAdd
      (MonoidHom.mem_ker.1 (Abelianization.commutator_subset_ker f hw)))
  exact ⟨b, congrArg Prod.fst hb, congrArg Prod.snd hb⟩

/-- **All fillings have one value** when the kernel has no second homology. -/
theorem evalChain_eq_of_boundary (hp : Function.Surjective p)
    (hvan : Limits.IsZero (groupHomology (Rep.trivial k p.ker k) 2)) {e : (Fin 2 → U) → k}
    (he : inhomogeneousCochains.d (Rep.trivial k U k) 2 e = 0)
    {b b' : (Fin 2 → U) →₀ MonoidAlgebra k G}
    (h : (inducedBarD k p 1).hom b = (inducedBarD k p 1).hom b') :
    evalChain e b = evalChain e b' := by
  obtain ⟨c, hc⟩ := exists_inducedBarD_eq k p hp 1 hvan (c := b - b')
    (by rw [map_sub, h, sub_self])
  rw [← sub_eq_zero, ← map_sub, ← hc, evalChain_inducedBarD, he]
  exact evalChain_zero _

end StableMappingClass
