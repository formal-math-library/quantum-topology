/-
Homotopy invariance of the cohomology of simplicial sets.
-/
import Canon.Lemmas.StableMappingClass.Classifying.Cohomology
import Canon.Lemmas.StableMappingClass.Classifying.Nerve
import Canon.Lemmas.StableMappingClass.GroupCompletion.WeakEquivalence

/-!
# Invariance of cohomology

Homotopic maps of simplicial sets induce the same map in cohomology, and an isomorphism of groups
induces an isomorphism in the cohomology of the classifying spaces.

## Main results

* `StableMappingClass.Classifying.cohomologyMap_eq_of_homotopy`: homotopy invariance.
* `StableMappingClass.Classifying.bijective_cohomologyMap_comp_barMap`: composing with an
  isomorphism of groups keeps an isomorphism in cohomology.
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace StableMappingClass.Classifying

variable {k : Type u} [CommRing k] {X Y : SSet.{u}}

/-- **Homotopy invariance:** homotopic maps induce the same map in cohomology. -/
theorem cohomologyMap_eq_of_homotopy {f g : X ⟶ Y} (H : SSet.Homotopy f g) (n : ℕ) :
    cohomologyMap k f n = cohomologyMap k g n := by
  refine LinearMap.ext fun a => ?_
  obtain ⟨c, rfl⟩ := classOf_surjective a
  rw [cohomologyMap_classOf, cohomologyMap_classOf, eq_comm, classOf_eq_iff]
  have h := isCoboundary_pull_sub H (c := c.1) (mem_cocycles.1 c.2)
  cases n with
  | zero => exact (Submodule.mem_bot k).2 h
  | succ m => exact mem_coboundaries_succ.2 h

/-- Homotopic maps followed by one map induce the same map in cohomology. -/
theorem cohomologyMap_comp_eq_of_homotopy {Z : SSet.{u}} {f g : X ⟶ Y} (H : SSet.Homotopy f g)
    (h : Y ⟶ Z) (n : ℕ) : cohomologyMap k (f ≫ h) n = cohomologyMap k (g ≫ h) n :=
  LinearMap.ext fun a => by
    rw [cohomologyMap_comp, cohomologyMap_comp, cohomologyMap_eq_of_homotopy H]

variable {G H K : Type u} [Group G] [Group H] [Group K]

/-- The map of a composite of homomorphisms. -/
theorem barMap_comp (φ : G →* H) (ψ : H →* K) : barMap φ ≫ barMap ψ = barMap (ψ.comp φ) :=
  rfl

variable {L : Type u} [Group L] {Z : SSet.{u}} {f : X ⟶ barSSet G} {f' : Z ⟶ barSSet K}
  {v : X ⟶ Z} {φ : G →* K} {ψ : H →* L} {e : G →* H} {e' : K →* L}

/-- A commuting square of models stays one after a change of groups. -/
theorem comp_barMap_square (he : ψ.comp e = e'.comp φ) (hsq : f ≫ barMap φ = v ≫ f') :
    (f ≫ barMap e) ≫ barMap ψ = v ≫ f' ≫ barMap e' := by
  rw [Category.assoc, barMap_comp, he, ← barMap_comp, ← Category.assoc, hsq, Category.assoc]

/-- A square of models commuting up to homotopy commutes in cohomology after a change of
groups. -/
theorem cohomologyMap_model_natural (he : ψ.comp e = e'.comp φ)
    (h : Nonempty (SSet.Homotopy (f ≫ barMap φ) (v ≫ f'))) (n : ℕ) :
    cohomologyMap k (v ≫ f' ≫ barMap e') n = cohomologyMap k ((f ≫ barMap e) ≫ barMap ψ) n := by
  obtain ⟨H⟩ := h
  rw [Category.assoc f, barMap_comp e, he, ← barMap_comp, ← Category.assoc, ← Category.assoc]
  exact (cohomologyMap_comp_eq_of_homotopy H (barMap e') n).symm

/-- **An isomorphism of groups keeps an isomorphism in cohomology.** -/
theorem bijective_cohomologyMap_comp_barMap {n : ℕ}
    (hf : Function.Bijective (cohomologyMap k f n)) (e : G ≃* H) :
    Function.Bijective (cohomologyMap k (f ≫ barMap e.toMonoidHom) n) := by
  have he : Function.Bijective (cohomologyMap k (barMap e.toMonoidHom) n) := by
    refine Function.bijective_iff_has_inverse.2
      ⟨cohomologyMap k (barMap e.symm.toMonoidHom) n, fun a => ?_, fun a => ?_⟩ <;>
      obtain ⟨c, rfl⟩ := classOf_surjective a <;>
      refine congrArg classOf (Subtype.ext (funext fun s => congrArg c.1 (Subtype.ext
        (funext fun i => funext fun j => ?_)))) <;>
      first
        | exact e.apply_symm_apply _
        | exact e.symm_apply_apply _
  have h : ⇑(cohomologyMap k (f ≫ barMap e.toMonoidHom) n) =
      cohomologyMap k f n ∘ cohomologyMap k (barMap e.toMonoidHom) n :=
    funext (cohomologyMap_comp f _ n)
  rw [h]
  exact hf.comp he

end StableMappingClass.Classifying
