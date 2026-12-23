/-
The trace form on the tangent vectors that two commuting points fix.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.MaximalTorus
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.RootDatum.TraceForm
import Canon.Lemmas.Lie.TraceRigidity
import Canon.Lemmas.StatementNotions.CommutingPairs.Rigidity

/-!
# The Lie algebra that two commuting semisimple points fix

Let `G` be a connected reductive group over `ℂ` with commuting points `s` and `t` whose adjoint
actions are semisimple.  The trace form of a faithful representation is non-degenerate on the Lie
algebra of `G`, and `s` and `t` keep it, so it is non-degenerate on the tangent vectors that they
fix.  A Lie algebra with such a form is reductive: the brackets with the radical are orthogonal to
everything, since they act by zero on the irreducible representations.

## Main results

* `StatementNotions.CommutingPairs.traceForm_lie_eq_zero`: brackets with the radical.
* `StatementNotions.CommutingPairs.eq_zero_of_forall_traceForm`: the form on the fixed vectors.
* `StatementNotions.CommutingPairs.radical_fixedLie`: the radical of the fixed vectors.
-/

noncomputable section

open AffineGroup LieModule
open HopfAlgebra hiding Points

namespace StatementNotions.CommutingPairs

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] FDComod.lieActionLieRingModule FDComod.lieActionLieModule

/-- A bracket with an element of the radical is orthogonal to everything for the trace form. -/
theorem traceForm_lie_eq_zero {k L V : Type*} [Field k] [CharZero k] [IsAlgClosed k] [LieRing L]
    [LieAlgebra k L] [Module.Finite k L] [AddCommGroup V] [Module k V] [LieRingModule L V]
    [LieModule k L V] [Module.Finite k V] {y : L} (hy : y ∈ LieAlgebra.radical k L) (x z : L) :
    traceForm k L V ⁅x, y⁆ z = 0 := by
  induction hn : Module.finrank k V using Nat.strong_induction_on generalizing V with
  | _ n ih =>
    rcases subsingleton_or_nontrivial V with hV | hV
    · rw [traceForm_apply_apply, Subsingleton.elim (_ ∘ₗ _) 0, map_zero]
    obtain ⟨χ, hχ⟩ := exists_nontrivial_weightSpace_of_isSolvable k (LieAlgebra.radical k L) V
    let N : LieSubmodule k L V := weightSpaceOfIsLieTower k V χ
    have hN : ∀ v ∈ N, ∀ w (hw : w ∈ LieAlgebra.radical k L), ⁅w, v⁆ = χ ⟨w, hw⟩ • v :=
      fun v hv w hw ↦ (mem_weightSpace χ v).1 hv ⟨w, hw⟩
    have h0 : ∀ v ∈ N, ⁅⁅x, y⁆, v⁆ = 0 := fun v hv ↦ by
      rw [lie_lie, hN v hv y hy, hN _ (N.lie_mem hv) y hy, lie_smul, sub_self]
    have hlt : Module.finrank k (V ⧸ N.toSubmodule) < n := by
      have h1 := Submodule.finrank_quotient_add_finrank N.toSubmodule
      have h2 : Nontrivial N.toSubmodule := hχ
      have h3 := Module.finrank_pos (R := k) (M := N.toSubmodule)
      omega
    have hf : ∀ v ∈ N.toSubmodule, (toEnd k L V ⁅x, y⁆ ∘ₗ toEnd k L V z) v ∈ N.toSubmodule :=
      fun v hv ↦ N.lie_mem (N.lie_mem hv)
    have h1 : (toEnd k L V ⁅x, y⁆ ∘ₗ toEnd k L V z).restrict hf = 0 :=
      LinearMap.ext fun v ↦ Subtype.ext (h0 _ (N.lie_mem v.2))
    have h2 : N.toSubmodule.mapQ N.toSubmodule _ hf =
        toEnd k L (V ⧸ N) ⁅x, y⁆ ∘ₗ toEnd k L (V ⧸ N) z := Submodule.linearMap_qext _ rfl
    rw [traceForm_apply_apply, ← LinearMap.trace_restrict_add_trace_mapQ _ hf, h1, map_zero,
      zero_add, h2]
    exact ih _ hlt (V := V ⧸ N) rfl

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H]

open WithConv in
/-- The trace form pairs a tangent vector that a point fixes to zero with the differences that the
point makes. -/
theorem traceForm_adjoint_sub (M : FDComod ℂ H) (g : Points ℂ H ℂ) {ξ : PointDerivation ℂ H}
    (hg : PointDerivation.adjoint g.hom ξ = ξ) (ζ : PointDerivation ℂ H) :
    traceForm ℂ (PointDerivation ℂ H) M ξ (PointDerivation.adjoint g.hom ζ - ζ) = 0 := by
  let p : Module.End ℂ M := M.toRightComodule.convAction (toConv g.hom.toLinearMap)
  let q : Module.End ℂ M := M.toRightComodule.convAction (toConv (pointInv g.hom).toLinearMap)
  have hqp : q * p = 1 := by
    rw [← map_mul, ← AlgHom.toLinearMap_convMul (toConv (pointInv g.hom)) (toConv g.hom),
      show toConv (pointInv g.hom) * toConv g.hom = 1 from inv_mul_cancel (toConv g.hom),
      AlgHom.toLinearMap_convOne, map_one]
  have h (ζ : PointDerivation ℂ H) : FDComod.lieAction M (PointDerivation.adjoint g.hom ζ) =
      p * FDComod.lieAction M ζ * q := by
    change M.toRightComodule.convAction
        (toConv (PointDerivation.toForm ℂ H (PointDerivation.adjoint g.hom ζ))) =
      p * M.toRightComodule.convAction (toConv (PointDerivation.toForm ℂ H ζ)) * q
    rw [PointDerivation.toConv_toForm_adjoint, map_mul, map_mul]
  have hp : FDComod.lieAction M ξ * p = p * FDComod.lieAction M ξ := by
    have h1 := h ξ
    rw [hg] at h1
    nth_rw 1 [h1]
    rw [mul_assoc, hqp, mul_one]
  rw [map_sub, sub_eq_zero, traceForm_apply_apply, traceForm_apply_apply]
  change LinearMap.trace ℂ M (FDComod.lieAction M ξ *
      FDComod.lieAction M (PointDerivation.adjoint g.hom ζ)) =
    LinearMap.trace ℂ M (FDComod.lieAction M ξ * FDComod.lieAction M ζ)
  rw [h, ← mul_assoc, ← mul_assoc, hp, LinearMap.trace_mul_comm, ← mul_assoc, ← mul_assoc, hqp,
    one_mul]

variable [Algebra.FiniteType ℂ H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive ℂ H)
  {s t : Points ℂ H ℂ}
  (hst : Commute s t) (hs : Module.End.IsSemisimple (PointDerivation.adjoint (k := ℂ) s.hom))
  (ht : Module.End.IsSemisimple (PointDerivation.adjoint (k := ℂ) t.hom))

include hH hst hs ht

/-- **The trace form of a faithful representation is non-degenerate on the fixed vectors.** -/
theorem eq_zero_of_forall_traceForm {M : FDComod ℂ H}
    (hM : Algebra.adjoin ℂ (FDComod.coeffSpan M : Set H) = ⊤) {ξ : PointDerivation ℂ H}
    (hξ : ξ ∈ fixedLie s t)
    (h : ∀ η ∈ fixedLie s t, traceForm ℂ (PointDerivation ℂ H) M ξ η = 0) : ξ = 0 := by
  obtain ⟨X, _, _, _, φ, hφ, hmax⟩ := exists_minimal_isTorus_ker (k := ℂ) (H := H)
  refine hH.eq_zero_of_forall_traceForm hφ hM
    (fun _ ↦ hH.mem_range_torusLieHom_of_forall_lie_eq_zero hφ hmax) fun ζ ↦ ?_
  have hc : Commute (PointDerivation.adjoint (k := ℂ) s.hom - 1)
      (PointDerivation.adjoint (k := ℂ) t.hom - 1) :=
    ((hst.map (lieAdjointRepresentation ℂ H)).sub_left (Commute.one_left _)).sub_right
      (Commute.one_right _)
  have hs' : Module.End.IsSemisimple (PointDerivation.adjoint (k := ℂ) s.hom - 1) := by
    simpa using Module.End.isSemisimple_sub_algebraMap_iff (μ := (1 : ℂ)).2 hs
  have ht' : Module.End.IsSemisimple (PointDerivation.adjoint (k := ℂ) t.hom - 1) := by
    simpa using Module.End.isSemisimple_sub_algebraMap_iff (μ := (1 : ℂ)).2 ht
  have hp : LinearMap.ker (PointDerivation.adjoint (k := ℂ) s.hom - 1) ∈
      Module.End.invtSubmodule (PointDerivation.adjoint (k := ℂ) t.hom - 1) := fun x hx ↦ by
    rw [Submodule.mem_comap, LinearMap.mem_ker]
    exact (LinearMap.congr_fun hc x).trans (by
      rw [Module.End.mul_apply, LinearMap.mem_ker.1 hx, map_zero])
  obtain ⟨a, w, ha, rfl⟩ := exists_add_apply_eq hs' ζ
  obtain ⟨b, v, hb, h1⟩ := exists_add_apply_eq (ht'.restrict (hp := hp)) ⟨a, ha⟩
  have h2 : (b : PointDerivation ℂ H) + (PointDerivation.adjoint t.hom v.1 - v.1) = a :=
    congrArg Subtype.val h1
  have h3 : (b : PointDerivation ℂ H) ∈ fixedLie s t :=
    ⟨sub_eq_zero.1 b.2, sub_eq_zero.1 (congrArg Subtype.val hb)⟩
  rw [← h2, map_add, map_add, h _ h3, traceForm_adjoint_sub M t hξ.2, zero_add, zero_add]
  exact traceForm_adjoint_sub M s hξ.1 _

/-- **The radical of the Lie algebra of the fixed vectors is its centre.** -/
theorem radical_fixedLie :
    LieAlgebra.radical ℂ (fixedLie s t) = LieAlgebra.center ℂ (fixedLie s t) := by
  obtain ⟨M, hM⟩ := exists_comodule_adjoin_coeffSpan_eq_top (k := ℂ) (H := H)
  have : FiniteDimensional ℂ (PointDerivation ℂ H) :=
    FiniteDimensional.of_injective M.lieAction.toLinearMap (FDComod.lieAction_injective hM)
  refine le_antisymm (fun y hy ↦ (mem_maxTrivSubmodule ℂ _ _ y).2 fun x ↦ Subtype.ext ?_)
    (LieAlgebra.center_le_radical ℂ _)
  exact eq_zero_of_forall_traceForm hH hst hs ht hM (⁅x, y⁆ : fixedLie s t).2 fun z hz ↦
    traceForm_lie_eq_zero (V := M) hy x ⟨z, hz⟩

end StatementNotions.CommutingPairs

end
