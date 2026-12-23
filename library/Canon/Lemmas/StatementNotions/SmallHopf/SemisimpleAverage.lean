/-
Averages of endomorphisms of the representations on which the radical acts by zero.
-/
import Canon.Hopf.Irreducible
import Canon.Lemmas.StatementNotions.SmallHopf.Average
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.Artinian.Module

/-!
# Averages on semisimple representations

The representations of a finite-dimensional Hopf algebra on which the radical acts by zero are
semisimple.  A central element that kills the irreducible representations with a nonzero average of
an endomorphism under an integral kills the averages on all of them.

## Main results

* `StatementNotions.SmallHopf.mul_conjMap_eq_zero`
-/

open Coalgebra ChainFactorization

noncomputable section

namespace StatementNotions.SmallHopf

universe u

variable {k H : Type*} [Field k] [Ring H]

/-- A simple module is an irreducible representation. -/
theorem isIrreducibleRep_lsmul [Algebra k H] {M : Type*} [AddCommGroup M] [Module k M] [Module H M]
    [IsScalarTower k H M] [IsSimpleModule H M] :
    Hopf.IsIrreducibleRep (Algebra.lsmul k k M : H →ₐ[k] Module.End k M) := by
  refine ⟨IsSimpleModule.nontrivial H M, fun W hW => ?_⟩
  let W' : Submodule H M := { W with smul_mem' := fun a w hw => hW a w hw }
  refine (eq_bot_or_eq_top W').imp (fun h => ?_) fun h => ?_
  · exact SetLike.coe_injective (congrArg (fun N : Submodule H M => (N : Set M)) h)
  · exact SetLike.coe_injective (congrArg (fun N : Submodule H M => (N : Set M)) h)

variable [HopfAlgebra k H] [Module.Finite k H]

/-- **Averages on semisimple representations**: a central element that kills the irreducible
representations with a nonzero average kills the averages on every representation on which the
radical acts by zero. -/
theorem mul_conjMap_eq_zero {t : H} (hr : Hopf.IsRightIntegral k t) {e : H}
    (he : ∀ h, e * h = h * e)
    (h : ∀ (M : Type u) [AddCommGroup M] [Module k M] (ρ : H →ₐ[k] Module.End k M),
      Hopf.IsIrreducibleRep ρ → (∃ f, conjMap ρ t f = 1) → ρ e = 0)
    {Q : Type u} [AddCommGroup Q] [Module k Q] (σ : H →ₐ[k] Module.End k Q)
    (hσ : ∀ a ∈ Ring.jacobson H, σ a = 0) (y : Module.End k Q) : σ e * conjMap σ t y = 0 := by
  let _ : Module H Q := Module.compHom Q σ.toRingHom
  have hsm (a : H) (x : Q) : a • x = σ a x := rfl
  have : IsScalarTower k H Q := ⟨fun c a x => by rw [hsm, hsm, map_smul, LinearMap.smul_apply]⟩
  have : IsArtinianRing H := IsArtinianRing.of_finite k H
  have : IsSemisimpleModule H Q := by
    have ht : Module.IsTorsionBySet H Q (Ring.jacobson H) := fun x a => by
      rw [hsm, hσ a a.2, LinearMap.zero_apply]
    let _ := ht.module
    exact ht.isSemisimpleModule_iff.1 inferInstance
  let c : Q →ₗ[H] Q :=
    { (σ e * conjMap σ t y) with
      map_smul' := fun a x => by
        have h1 := LinearMap.congr_fun (commute_conjMap σ hr y a) x
        have h2 := LinearMap.congr_fun (congrArg σ (he a)) (conjMap σ t y x)
        simp only [Module.End.mul_apply, map_mul] at h1 h2
        exact (congrArg (σ e) h1).trans h2 }
  have hcx (x : Q) : c x = σ e (conjMap σ t y x) := rfl
  by_contra hc
  obtain ⟨S, hS, hcS⟩ : ∃ S : Submodule H Q, IsSimpleModule H S ∧ c ∘ₗ S.subtype ≠ 0 := by
    by_contra! h1
    refine hc (LinearMap.ext fun x => ?_)
    have h2 : sSup {S : Submodule H Q | IsSimpleModule H S} ≤ LinearMap.ker c :=
      sSup_le fun S hS x hx => LinearMap.congr_fun (h1 S hS) ⟨x, hx⟩
    rw [IsSemisimpleModule.sSup_simples_eq_top] at h2
    exact h2 (Submodule.mem_top (x := x))
  obtain ⟨r, hr'⟩ := IsSemisimpleModule.extension_property (c ∘ₗ S.subtype)
    (LinearMap.injective_of_ne_zero hcS) LinearMap.id
  have h1 := h S (Algebra.lsmul k k S) isIrreducibleRep_lsmul
    ⟨r.restrictScalars k ∘ₗ (σ e * y) ∘ₗ S.subtype.restrictScalars k, LinearMap.ext fun x => ?_⟩
  · refine hcS (LinearMap.ext fun x => ?_)
    have h2 := LinearMap.congr_fun (commute_conjMap σ hr y e) (x : Q)
    have h3 : σ e x = 0 := congrArg Subtype.val (LinearMap.congr_fun h1 x)
    rw [Module.End.mul_apply, Module.End.mul_apply, h3, map_zero] at h2
    exact h2.symm
  · refine Eq.trans ?_ (LinearMap.congr_fun hr' x)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hcx, conjMap_apply _ _ _ _ (ℛ k t).eq,
      conjMap_apply _ _ _ _ (ℛ k t).eq, LinearMap.sum_apply, LinearMap.sum_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    set a := HopfAlgebra.antipode k ((ℛ k t).left i)
    set z := y (σ ((ℛ k t).right i) x)
    have h2 := LinearMap.congr_fun (congrArg σ (he a)) z
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply] at h2
    exact (r.map_smul a (σ e z)).symm.trans (congrArg r h2.symm)

end StatementNotions.SmallHopf

end
