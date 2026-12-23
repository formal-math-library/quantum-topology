import Canon.Lemmas.Comodule.Dimension
import Canon.Lemmas.Comodule.Simple
import Canon.Lemmas.SatakeTheory.Existence.Representations.SmallSimpleClass
import Canon.Lemmas.TensorCat.SplitSimple

/-!
# A set of simple representations

When all finite-dimensional comodules are semisimple, a small set of simple comodules contains one
of each class, among them the trivial one, and all comodules are sums of these.

## Main results

* `FDComod.exists_simpleSystem`
-/

universe u

open CategoryTheory TensorCat MonoidalCategory

namespace FDComod

variable (k A : Type u) [Field k] [CommRing A] [HopfAlgebra k A]
  [IsSemisimple (FDComod.{u, u} k A)]

/-- **A set of simple comodules**, one in each class, with the trivial one. -/
theorem exists_simpleSystem : ∃ (Λ : Type u) (a : Λ ≃ SimpleClass (FDComod.{u, u} k A)) (l₀ : Λ),
    Nonempty ((a l₀).out ≅ 𝟙_ _) ∧ (∀ l, l ≠ l₀ → IsEmpty ((a l).out ≅ 𝟙_ _)) ∧
      ∀ U : FDComod.{u, u} k A, ∃ (n : ℕ) (s : Fin n → Λ) (j : ∀ i, (a (s i)).out ⟶ U)
        (q : ∀ i, U ⟶ (a (s i)).out), ∑ i, q i ≫ j i = 𝟙 U := by
  have : IsLocallyFinite k (FDComod.{u, u} k A) :=
    { abelian := ⟨inferInstance, rfl⟩
      finite_hom := fun M N => inferInstanceAs (Module.Finite k (FDComod.homSubmodule M N))
      hasFiniteLength := FDComod.hasFiniteLength }
  let a := (equivShrink.{u} (SimpleClass (FDComod.{u, u} k A))).symm
  let c : SimpleClass (FDComod.{u, u} k A) := SimpleClass.mk (𝟙_ _)
  refine ⟨_, a, a.symm c, ?_, fun l hl => ⟨fun e => hl ?_⟩, fun U => ?_⟩
  · rw [a.apply_symm_apply]
    exact SimpleClass.nonempty_out_mk_iso _
  · exact a.eq_symm_apply.2 (((SimpleClass.mk_out _).symm.trans
      ((SimpleClass.mk_eq_mk_iff _ _).2 ⟨e⟩)))
  · obtain ⟨d⟩ := nonempty_decomposition_out k U
    let e i : (a (a.symm (d.idx i))).out ≅ (d.idx i).out :=
      eqToIso (congrArg SimpleClass.out (a.apply_symm_apply _))
    exact ⟨d.n, fun i => a.symm (d.idx i), fun i => (e i).hom ≫ d.ι i, fun i => d.π i ≫ (e i).inv,
      by simpa using d.total⟩

end FDComod
