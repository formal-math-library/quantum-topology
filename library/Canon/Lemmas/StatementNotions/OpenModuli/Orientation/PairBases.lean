/-
Bases of the cohomology of pairs of spaces.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.PairLaws
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.Singular
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Bases of the cohomology of pairs of spaces

The cohomology of a pair of spaces in degrees zero and one has no torsion.  So it has bases if it is
finitely generated.

## Main statements

* `StatementNotions.OpenModuli.exists_bases`
-/

open AlgebraicTopology Set Function DetCohomology Module

universe u

namespace StatementNotions.OpenModuli

section Complexes

variable {M₀ M₁ : Type u} [AddCommGroup M₀] [AddCommGroup M₁] {d : M₀ →ₗ[ℤ] M₁}

theorem finite_ker_of_res (a : Res d) : Module.Finite ℤ (LinearMap.ker d) := by
  let f : LinearMap.ker a.1.cx.d.mulVecLin →ₗ[ℤ] LinearMap.ker d :=
    (a.1.ψ₀.comp (Submodule.subtype _)).codRestrict _ fun x => by
      have hx : a.1.cx.d.mulVec x.1 = 0 := x.2
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, a.1.comm, hx, map_zero]
  refine .of_surjective f fun m => ?_
  obtain ⟨x, hx, hxm⟩ := a.2.surj₀ m.1 m.2
  exact ⟨⟨x, hx⟩, Subtype.ext hxm⟩

theorem finite_quotient_of_res (a : Res d) : Module.Finite ℤ (M₁ ⧸ LinearMap.range d) := by
  refine .of_surjective ((LinearMap.range d).mkQ.comp a.1.ψ₁) fun m => ?_
  obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ m
  obtain ⟨y, n, rfl⟩ := a.2.surj₁ m
  exact ⟨y, (Submodule.Quotient.eq _).2 ⟨-n, by rw [map_neg]; abel⟩⟩

end Complexes

variable {S : Type u} [TopologicalSpace S] {A : Set S}

/-- The cohomology of a pair in degree `1` has no torsion. -/
instance : IsTorsionFree ℤ (relCocycles A ⧸ LinearMap.range (relCoboundary A)) := by
  refine .of_smul_eq_zero fun n x hx => or_iff_not_imp_left.2 fun hn => ?_
  obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨f, hf⟩ := (Submodule.Quotient.mk_eq_zero _).1 hx
  refine (Submodule.Quotient.mk_eq_zero _).2 ⟨⟨fun x => f.1 x / n, fun x hx => ?_⟩, Subtype.ext
    (funext fun x => funext fun y => funext fun p => ?_)⟩
  · exact (congrArg (· / n) (f.2 x hx)).trans (Int.zero_ediv n)
  · have h : f.1 y - f.1 x = n * c.1 _ _ p :=
      congrFun (congrFun (congrFun (congrArg Subtype.val hf) x) y) p
    change f.1 y / n - f.1 x / n = c.1 _ _ p
    rw [sub_eq_iff_eq_add'.1 h, Int.add_mul_ediv_left _ _ hn, add_sub_cancel_left]

instance : IsTorsionFree ℤ (relativeCohomology ℤ S ℤ A 0) :=
  (relH0Equiv A).injective.moduleIsTorsionFree _ (map_smul _)

instance : IsTorsionFree ℤ (relativeCohomology ℤ S ℤ A 1) :=
  (relH1Equiv A).injective.moduleIsTorsionFree _ (map_smul _)

theorem finite_relativeCohomology_zero (a : Res (relCoboundary A)) :
    Module.Finite ℤ (relativeCohomology ℤ S ℤ A 0) :=
  have := finite_ker_of_res a
  .equiv (relH0Equiv A).symm

theorem finite_relativeCohomology_one (a : Res (relCoboundary A)) :
    Module.Finite ℤ (relativeCohomology ℤ S ℤ A 1) :=
  have := finite_quotient_of_res a
  .equiv (relH1Equiv A).symm

theorem exists_bases (a : Res (relCoboundary A)) :
    ∃ m n, Nonempty (Basis (Fin m) ℤ (relativeCohomology ℤ S ℤ A 0)) ∧
      Nonempty (Basis (Fin n) ℤ (relativeCohomology ℤ S ℤ A 1)) := by
  have := finite_relativeCohomology_zero a
  have := finite_relativeCohomology_one a
  exact ⟨_, _, ⟨(basisOfFiniteTypeTorsionFree' (R := ℤ)).2⟩,
    ⟨(basisOfFiniteTypeTorsionFree' (R := ℤ)).2⟩⟩

end StatementNotions.OpenModuli
