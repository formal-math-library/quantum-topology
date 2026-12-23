/-
Direct summands of tilting modules, as retracts.
-/
import Canon.Lemmas.Hopf.FDRepBlocks
import Canon.Lemmas.Tilting.General.Summand
import Canon.Lemmas.Tilting.TiltingIso
import Mathlib.CategoryTheory.ObjectProperty.Retract

/-!
# Retracts of tilting modules

* `VerlindeSL.isStableUnderRetracts_isTilting`: for a Cartan datum of finite type the retracts of
  tilting modules are tilting modules, at every value of the parameter.
* `VerlindeSL.isTilting_pt`: a direct sum of two tilting modules, given as a bilimit bicone, is a
  tilting module.
-/

open CategoryTheory QuantumGroup Tilting Limits

universe u

namespace VerlindeSL

variable {I : Type*} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k] (ζ : kˣ)

/-- Retracts of tilting modules are tilting modules, for a Cartan datum of finite type. -/
theorem isStableUnderRetracts_isTilting (hC : C.IsFiniteType) :
    (isTilting C ζ).IsStableUnderRetracts where
  of_retract {N M} r hM := by
    have hri : ∀ x, r.r.1 (r.i.1 x) = x := fun x =>
      congrArg (fun f : N ⟶ N => f.1 x) r.retract
    let K := Hopf.FDRep.sub M (LinearMap.ker r.r.1) (Hopf.FDRep.isStable_ker r.r)
    let f : (Hopf.FDRep.prod N K).V →ₗ[k] M.V :=
      LinearMap.coprod r.i.1 (LinearMap.ker r.r.1).subtype
    have hf : Function.Bijective f := by
      refine ⟨(injective_iff_map_eq_zero f).2 fun ⟨x, y⟩ h => ?_, fun m =>
        ⟨(r.r.1 m, ⟨m - r.i.1 (r.r.1 m), by rw [LinearMap.mem_ker, map_sub, hri, sub_self]⟩), ?_⟩⟩
      · have h1 : r.i.1 x + y.1 = 0 := h
        have h2 := congrArg r.r.1 h1
        rw [map_add, hri, LinearMap.mem_ker.1 y.2, add_zero, map_zero] at h2
        rw [h2, map_zero, zero_add] at h1
        exact Prod.ext h2 (Subtype.ext h1)
      · exact add_sub_cancel _ _
    let e : Hopf.FDRep.prod N K ≅ M := Hopf.FDRep.isoOfLinearEquiv (LinearEquiv.ofBijective f hf)
      fun a => LinearMap.ext fun p => by
        change r.i.1 (N.ρ a p.1) + M.ρ a p.2.1 = M.ρ a (r.i.1 p.1 + p.2.1)
        rw [map_add, r.i.2.apply]
    exact (isTilting_of_prod C ζ hC (isTilting_of_iso C ζ e.symm hM)).1

/-- A direct sum of two tilting modules is a tilting module, for a Cartan datum of finite type. -/
theorem isTilting_pt (hC : C.IsFiniteType)
    {M N : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)} (b : BinaryBicone M N)
    (hb : b.IsBilimit) (hM : isTilting C ζ M) (hN : isTilting C ζ N) : isTilting C ζ b.pt :=
  isTilting_of_iso C ζ (hb.isLimit.conePointUniqueUpToIso
    (Hopf.FDRep.prodBiconeIsBilimit M N).isLimit).symm
    ((isTilting_prod_iff_of_isFiniteType C ζ hC M N).2 ⟨hM, hN⟩)

end VerlindeSL
