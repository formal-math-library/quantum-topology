/-
A module over the dual numbers that is not projective.
-/
import Canon.Lemmas.TensorCat.FiniteModules.Semisimple
import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# A finitely generated module over the dual numbers that is not projective
-/

universe u

namespace TensorCat.FiniteModules

open CategoryTheory DualNumber

/-- Some finitely generated module over the dual numbers is no projective object: the residue
module `k[ε]/(ε)`, onto which the free module of rank one does not split. -/
theorem exists_not_projective_dualNumber (k : Type u) [Field k] :
    ∃ X : FGModuleCat.{u} (DualNumber k), ¬ Projective X := by
  let I : Submodule (DualNumber k) (DualNumber k) := Submodule.span (DualNumber k) {ε}
  refine ⟨FGModuleCat.of (DualNumber k) (DualNumber k ⧸ I), fun h => ?_⟩
  let π : FGModuleCat.of (DualNumber k) (DualNumber k) ⟶
      FGModuleCat.of (DualNumber k) (DualNumber k ⧸ I) := FGModuleCat.ofHom I.mkQ
  have : Epi π := ConcreteCategory.epi_of_surjective π I.mkQ_surjective
  obtain ⟨s, hs⟩ := h.factors (𝟙 _) π
  let x : DualNumber k := s.hom.hom (I.mkQ 1)
  have hx : I.mkQ x = I.mkQ 1 :=
    congrArg (fun f => f.hom.hom (I.mkQ 1)) hs
  have h0 : (ε : DualNumber k) * x = 0 := by
    have h1 : (ε : DualNumber k) • I.mkQ 1 = 0 := by
      rw [← map_smul, smul_eq_mul, mul_one, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.subset_span rfl
    rw [← smul_eq_mul]
    exact ((map_smul s.hom.hom ε _).symm.trans (congrArg _ h1)).trans (map_zero _)
  obtain ⟨y, hy⟩ := Submodule.mem_span_singleton.1
    ((Submodule.Quotient.eq I).1 hx)
  have hx1 : x = y * ε + 1 := by
    rw [smul_eq_mul] at hy
    rw [hy, sub_add_cancel]
  rw [hx1, mul_add, mul_one, mul_left_comm, eps_mul_eps, mul_zero, zero_add] at h0
  have h2 := congrArg TrivSqZeroExt.snd h0
  rw [snd_eps, TrivSqZeroExt.snd_zero] at h2
  exact one_ne_zero h2

end TensorCat.FiniteModules
