/-
Finite type of the intersection of two pieces of a cover.
-/
import Canon.Lemmas.SingularHomology.EulerAdditivity

/-!
# The intersection of two pieces of a cover

If a space and two sets whose interiors cover it have homology of finite type, then so has the
intersection of the two sets, by the Mayer–Vietoris sequence
`H_{n+1}(X) → H_n(U ∩ V) → H_n(U) ⊞ H_n(V)`.

## Main results

* `AlgebraicTopology.IsHomologyFinite.inter_of_cover`: the intersection is of finite type.
-/

open CategoryTheory Limits

noncomputable section

namespace AlgebraicTopology

open SingularHomology in
/-- If a space and two sets whose interiors cover it have homology of finite type, then so has
the intersection of the sets. -/
theorem IsHomologyFinite.inter_of_cover {X : Type} [TopologicalSpace X] {N : ℕ} {U V : Set X}
    (hUV : interior U ∪ interior V = Set.univ) (hX : IsHomologyFinite X N)
    (hU : IsHomologyFinite U N) (hV : IsHomologyFinite V N) :
    IsHomologyFinite ↥(U ∩ V) N := by
  let R : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
  let S := fun n => ShortComplex.mk _ _ (mayerVietorisδ_comp_lift R U V hUV n)
  have hex : ∀ n, Function.Exact (S n).f.hom (S n).g.hom := fun n =>
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      (mayerVietoris_exact₁ R U V hUV n)
  refine ⟨fun n => ?_, fun n hn => ?_⟩
  · have := hX.1 (n + 1)
    have := hU.1 n
    have := hV.1 n
    have : Module.Finite ℤ (S n).X₃ := (finite_biprod_and_finrank_biprod_of_finite _ _).1
    have := isNoetherian_of_range_eq_ker _ _ (hex n).linearMap_ker_eq.symm
    exact (inferInstance : Module.Finite ℤ (S n).X₂)
  · have := hX.2 (n + 1) (by omega)
    have := hU.2 n hn
    have := hV.2 n hn
    have : Subsingleton (S n).X₃ := ModuleCat.subsingleton_of_isZero
      ((biprod_isZero_iff _ _).2
        ⟨ModuleCat.isZero_of_subsingleton _, ModuleCat.isZero_of_subsingleton _⟩)
    refine subsingleton_of_forall_eq (0 : (S n).X₂) fun x => ?_
    obtain ⟨y, rfl⟩ := (hex n x).1 (Subsingleton.elim _ _)
    rw [Subsingleton.elim y 0, map_zero]

end AlgebraicTopology

end
