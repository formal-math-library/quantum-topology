/-
The Lie algebra of the common kernel of the characters of a connected reductive group.
-/
import Canon.Lemmas.AffineGroup.AdjointDeterminant.Reductive
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.Integral
import Canon.Lemmas.SatakeCategory.DualGroup.Reductive
import Canon.Lemmas.ShortProofs.GoodLocus.ClassicalFiniteType
import Canon.Lemmas.StatementNotions.SurfaceRelations.Basic

/-!
# The kernel of the characters of a reductive group

Let `G` be a connected reductive group in characteristic zero.  Its Lie algebra is the direct sum of
its centre and the derived algebra.  A central element acts by a scalar on a simple comodule, and
its value at the determinant, which is a character, is the trace.  So the elements that kill the
characters are those of the derived algebra, which is semisimple.

## Main results

* `StatementNotions.SurfaceRelations.isActSemisimple_of_hasStableComplements`: all comodules are
  semisimple if the stable subspaces of the regular one have complements.
* `StatementNotions.SurfaceRelations.isKilling_characterKernel_of_isReductive`: the Killing form of
  the kernel of the characters is not degenerate.
* `StatementNotions.SurfaceRelations.isKilling_characterKernel`: the same for a root datum.
-/

noncomputable section

open HopfAlgebra RightComodule TensorProduct WithConv CategoryTheory

universe u

attribute [local instance 100] LieRing.ofAssociativeRing

namespace StatementNotions.SurfaceRelations

section Semisimple

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- All comodules are semisimple if the stable subspaces of the regular one have complements. -/
theorem isActSemisimple_of_hasStableComplements (hH : HasStableComplements k H)
    (M : FDComod k H) : FDComod.IsActSemisimple M := by
  let ι := {V : Submodule k H // Module.Finite k V ∧ (RightComodule.self k H).IsStable V}
  let W (V : ι) : FDComod k H :=
    have := V.2.1
    regularSubcomodule V.2.2
  refine FDComod.IsActSemisimple.of_coeffSpan_le W (fun ⟨V, hfin, hst⟩ N hN => ?_) M fun b _ => ?_
  · obtain ⟨C, hC, hinf, hsup⟩ := hH V (N.map V.subtype) hfin hst (by
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨z, hz⟩ :=
        FDComod.coact_mem_range_rTensor_subtype (regularSubcomodule hst) N hN ⟨v, hv⟩
      refine ⟨(((V.subtype.comp N.subtype).codRestrict (N.map V.subtype)
        fun x => Submodule.mem_map_of_mem x.2).rTensor H) z, ?_⟩
      rw [← LinearMap.rTensor_comp_apply, LinearMap.subtype_comp_codRestrict,
        LinearMap.rTensor_comp_apply, hz]
      exact rTensor_subtype_regularCoact hst v) (Submodule.map_subtype_le V N)
    have hmap : (C.comap V.subtype).map V.subtype = C := by
      rw [Submodule.map_comap_subtype, inf_eq_right.2 (le_sup_right.trans hsup.le)]
    refine ⟨C.comap V.subtype, ⟨disjoint_iff.2 ?_, codisjoint_iff.2 ?_⟩, fun φ w hw => ?_⟩
    · refine Submodule.map_injective_of_injective V.injective_subtype ?_
      rw [Submodule.map_inf _ V.injective_subtype, hmap, hinf, Submodule.map_bot]
    · refine Submodule.map_injective_of_injective V.injective_subtype ?_
      rw [Submodule.map_sup, hmap, hsup, Submodule.map_subtype_top]
    · obtain ⟨y, hy⟩ := hC _ hw
      rw [Submodule.mem_comap, Submodule.subtype_apply, coe_act_regularSubcomodule hst,
        show Coalgebra.comul (R := k) (w : H) = C.subtype.rTensor H y from hy.symm,
        RightComodule.rid_lTensor_rTensor]
      exact Submodule.coe_mem _
  · obtain ⟨V, hb, hfin, hst⟩ := (RightComodule.self k H).exists_finite_stable b
    refine Submodule.mem_iSup_of_mem ⟨V, hfin, hst⟩ ?_
    have h := FDComod.coeffMap_mem_coeffSpan (regularSubcomodule hst)
      (Coalgebra.counit ∘ₗ V.subtype) ⟨b, hb⟩
    rw [FDComod.coeffMap_apply, LinearMap.rTensor_comp_apply] at h
    have h₁ := rTensor_subtype_regularCoact hst ⟨b, hb⟩
    have h₂ : TensorProduct.lid k H
        (Coalgebra.counit.rTensor H (Coalgebra.comul (R := k) b)) = b := by simp
    rw [← h₂, ← h₁]
    exact h

end Semisimple

section Reductive

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]

/-- A central element of the Lie algebra of a reductive group is zero if it kills the characters. -/
theorem eq_zero_of_mem_center (hH : IsReductive k H) {c : PointDerivation k H}
    (hc : c ∈ LieAlgebra.center k (PointDerivation k H))
    (h : ∀ χ : H, IsGroupLikeElem k χ → PointDerivation.toForm k H c χ = 0) : c = 0 := by
  refine hH.eq_zero_of_forall_simple fun Z hZ => ?_
  obtain ⟨a, ha⟩ := hH.exists_lieAction_eq_smul_of_mem_center hc Z
  have h₁ : FDComod.lieAction Z c = a • LinearMap.id := LinearMap.ext ha
  have h₂ : LinearMap.trace k Z (FDComod.lieAction Z c) = 0 := by
    refine (trace_lieAction_eq_sum Z (Module.finBasis k Z) c).trans ?_
    rw [← toForm_det (FDComod.isComatrix_coeff Z _)]
    exact h _ (isGroupLikeElem_det (FDComod.isComatrix_coeff Z _))
  rw [h₁, map_smul, LinearMap.trace_id, smul_eq_mul] at h₂
  have h₃ : a = 0 := (mul_eq_zero.1 h₂).resolve_right
    (Nat.cast_ne_zero.2 (FDComod.finrank_ne_zero_of_simple Z))
  rw [h₁, h₃, zero_smul]

/-- The kernel of the characters of a reductive group has a non-degenerate Killing form. -/
theorem isKilling_characterKernel_of_isReductive (hH : IsReductive k H) :
    LieAlgebra.IsKilling k (characterKernel k H) := by
  let P := PointDerivation k H
  let d := LieAlgebra.derivedSeries k P 1
  have : LieAlgebra.HasTrivialRadical k d :=
    LieAlgebra.hasTrivialRadical_derivedSeries_of_radical_eq_center hH.radical_eq_center
  have hcompl := LieAlgebra.isCompl_center_derivedSeries_of_radical_eq_center hH.radical_eq_center
  let f : d →ₗ⁅k⁆ WithConv (H →ₗ[k] k) := (PointDerivation.toConvLieHom k H).comp d.incl
  have hf : Function.Injective f := fun x y hxy => Subtype.ext (Subtype.ext hxy)
  have hd {x : P} (hx : x ∈ d) {χ : H} (hχ : IsGroupLikeElem k χ) :
      PointDerivation.toForm k H x χ = 0 := by
    change x ∈ ⁅(⊤ : LieIdeal k P), (⊤ : LieIdeal k P)⁆ at hx
    rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨a, _⟩, ⟨b, _⟩, rfl⟩ := hx
      change LinearMap.mul' k k (TensorProduct.map (PointDerivation.toForm k H a)
          (PointDerivation.toForm k H b) (Coalgebra.comul χ)) -
        LinearMap.mul' k k (TensorProduct.map (PointDerivation.toForm k H b)
          (PointDerivation.toForm k H a) (Coalgebra.comul χ)) = 0
      rw [hχ.comul_eq_tmul_self, TensorProduct.map_tmul, TensorProduct.map_tmul,
        LinearMap.mul'_apply, LinearMap.mul'_apply, mul_comm, sub_self]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
    | smul a x _ hx => rw [map_smul, LinearMap.smul_apply, hx, smul_zero]
  have hr : f.range = characterKernel k H := by
    ext δ
    refine ⟨?_, fun hδ => ?_⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x.1.2, fun χ hχ => hd x.2 hχ⟩
    · let x : P := ⟨δ, hδ.1⟩
      obtain ⟨c, hc, y, hy, hxy⟩ := (LieSubmodule.mem_sup _ _ x).1
        (hcompl.sup_eq_top ▸ LieSubmodule.mem_top x)
      have h : c = 0 := eq_zero_of_mem_center hH hc fun χ hχ => by
        rw [eq_sub_of_add_eq hxy, map_sub, LinearMap.sub_apply, hd hy hχ, sub_zero]
        exact hδ.2 χ hχ
      rw [h, zero_add] at hxy
      exact ⟨⟨y, hy⟩, congrArg Subtype.val hxy⟩
  exact hr ▸ LieAlgebra.isKilling_of_equiv (LieEquiv.ofInjective f hf)

end Reductive

open QuantumGroup ChainFactorization ShortProofs.GoodLocus in
/-- **The kernel of the characters of a connected reductive group** has a non-degenerate Killing
form. -/
theorem isKilling_characterKernel {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ) :
    LieAlgebra.IsKilling ℂ (characterKernel ℂ (ClassicalFunctions G)) := by
  have := finiteType_classicalFunctions G
  have := isDomain_classicalFunctions G
  exact isKilling_characterKernel_of_isReductive (SatakeCategory.isReductive_of_isActSemisimple
    (isActSemisimple_of_hasStableComplements (hasStableComplements_classicalFunctions G)))

end StatementNotions.SurfaceRelations
