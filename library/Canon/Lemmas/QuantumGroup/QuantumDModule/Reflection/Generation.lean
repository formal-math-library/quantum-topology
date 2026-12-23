import Canon.Lemmas.FurtherTheory.QuantumDModule.EllipticBasis
import Canon.Lemmas.QuantumGroup.QuantumDModule.Reflection.Highest
import Canon.Lemmas.QuantumGroup.TypeOneAnnihilator

/-!
# The defining representation of `sl₂` generates

Every matrix coefficient of a module of type one of `U_t(sl₂)` is one of a power of the defining
representation, so the entries of the two canonical matrices of this representation generate
`D_q(SL₂)`.

## Main results

* `QuantumGroup.SlN.iSup_range_coefficient_tensorPower`: the matrix coefficients.
* `QuantumGroup.SlN.adjoin_entries_eq_top`: the entries generate.
-/

open TensorProduct Hopf Hopf.RibbonCompletion FurtherTheory

noncomputable section

namespace Hopf.RibbonCompletion

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U] {𝓡 : RibbonCompletion k U}
  {X : Type*} [Ring X] [Algebra k X] {c : ∀ W, 𝓡.category W → Module.End k W.V ⊗[k] X}

/-- An entry of `T s₁ T' t₂` is a combination of products of entries. -/
theorem entry_mem_of_legs {E F : Type*} [AddCommGroup E] [Module k E] [FiniteDimensional k E]
    [AddCommGroup F] [Module k F] [FiniteDimensional k F] {s : Module.End k E ⊗[k] X}
    {t : Module.End k F ⊗[k] X} {N : Submodule k X} (h : ∀ ω ψ, entry X ω s * entry X ψ t ∈ N)
    (G : Module.Dual k (Module.End k (E ⊗[k] F))) (T T' : Module.End k (E ⊗[k] F)) :
    entry X G (T ⊗ₜ[k] 1 * (firstLeg k E F X s * T' ⊗ₜ[k] 1 * secondLeg k E F X t)) ∈ N := by
  rw [eq_sum_entry s, eq_sum_entry t]
  simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
  refine sum_mem fun i _ => sum_mem fun j _ => ?_
  rw [firstLeg_tmul, secondLeg_tmul]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  exact N.smul_mem _ (h _ _)

/-- The entries of a fusion family at the powers of a module are in the algebra that the entries at
the module generate. -/
theorem IsFusionFamily.entry_tensorPower_mem (hc : 𝓡.IsFusionFamily c) {V : FDRep k U}
    (hV : 𝓡.category V) (n : ℕ) (ω : Module.Dual k (Module.End k (tensorPower V n).V)) :
    entry X ω (c (tensorPower V n) (tensorPower_mem 𝓡 hV n)) ∈
      Algebra.adjoin k (LinearMap.range (entries (c V hV)) : Set X) := by
  set A := Algebra.adjoin k (LinearMap.range (entries (c V hV)) : Set X)
  induction n with
  | zero =>
    have e : entry X ω (c (tensorPower V 0) (tensorPower_mem 𝓡 hV 0)) = ω 1 • (1 : X) :=
      congrArg (entry X ω) hc.trivial
    exact e ▸ A.smul_mem (one_mem A) _
  | succ n ih =>
    have hP := tensorPower_mem 𝓡 hV n
    have e : c ((tensorPower V n).tensor V) (𝓡.tensor_mem _ _ hP hV) =
        ((𝓡.rMatrix (tensorPower V n) V hP hV)⁻¹).val ⊗ₜ[k] (1 : X) *
          (firstLeg k (tensorPower V n).V V.V X (c _ hP) *
            (𝓡.rMatrix (tensorPower V n) V hP hV).val ⊗ₜ[k] 1 *
              secondLeg k (tensorPower V n).V V.V X (c V hV)) := by
      rw [hc.fusion, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, Units.inv_mul, one_mul,
        ← Algebra.TensorProduct.one_def, one_mul]
    have e' := entry_mem_of_legs (N := Subalgebra.toSubmodule A)
      (fun ω ψ => mul_mem (S := Subalgebra k X) (ih ω) (Algebra.subset_adjoin
        (LinearMap.mem_range_self (entries (c V hV)) ψ))) ω
      ((𝓡.rMatrix (tensorPower V n) V hP hV)⁻¹).val (𝓡.rMatrix (tensorPower V n) V hP hV).val
    exact (congrArg (entry X ω) e).symm ▸ e'

end Hopf.RibbonCompletion

namespace QuantumGroup.SlN

universe u

variable {k : Type u} [Field k] {q : kˣ} (hgen : ∀ r : ℕ, 0 < r → q ^ r ≠ 1)
  (hq : (q ^ (1 + 1)) ^ 2 ≠ 1) {𝓡 : RibbonCompletion k (Algebra 1 (q ^ (1 + 1)))}
  (h : IsStandard 1 q 𝓡)

include hgen in
/-- **The matrix coefficients of `U_t(sl₂)`** are those of the powers of the defining
representation. -/
theorem iSup_range_coefficient_tensorPower :
    ⨆ n, LinearMap.range (𝓡.coefficient (tensorPower (definingRep 1 q hq) n)
      (tensorPower_mem 𝓡 (category_definingRep h hq) n)) = ⊤ := by
  set N := ⨆ n, LinearMap.range (𝓡.coefficient (tensorPower (definingRep 1 q hq) n)
      (tensorPower_mem 𝓡 (category_definingRep h hq) n)) with hN
  have hC := CartanDatum.isFiniteType_typeA 1
  have hq' := pow_ne_one (m := 1) hgen
  have hχ := isTorusForm_torusForm (m := 1) hgen
  have hμ (i) : (CartanDatum.typeA 1).weightDatum.pairing i (fun _ => 2) =
      2 * ((CartanDatum.typeA 1).d i : ℤ) := by
    simp [CartanDatum.weightDatum, LatticeDatum.weightLattice, mul_comm]
  refine eq_top_iff.2 fun c _ => ?_
  obtain ⟨W, hW, ω, rfl⟩ := exists_coefficient c
  have hW' := (isTypeOne_iff W).1 ((h.1 W).1 hW)
  -- the coefficients at one vector
  have key : ∀ w : W.V, ∀ φ : Module.Dual k W.V,
      𝓡.coefficient W hW (φ ∘ₗ LinearMap.applyₗ w) ∈ N := fun w => by
    have hw : w ∈ Uq.wordSpan W.ρ (Uq.F k (q ^ (1 + 1)) (CartanDatum.typeA 1).weightDatum)
        (Uq.highestVectors (torusForm 1 q) W.ρ) :=
      (Uq.wordSpan_highest_eq_top hC hq' hχ hμ hW').ge trivial
    induction hw using Submodule.span_induction with
    | zero => exact fun φ => by rw [map_zero, LinearMap.comp_zero, map_zero]; exact zero_mem _
    | add v w _ _ hv hw =>
      exact fun φ => by rw [map_add, LinearMap.comp_add, map_add]; exact add_mem (hv φ) (hw φ)
    | smul r w _ hw =>
      exact fun φ => by rw [map_smul, LinearMap.comp_smul, map_smul]; exact N.smul_mem r (hw φ)
    | mem w hw =>
      obtain ⟨l, w, ⟨x, hx, hE⟩, rfl⟩ := hw
      intro φ
      rcases eq_or_ne w 0 with rfl | hw0
      · rw [map_zero, map_zero, LinearMap.comp_zero, map_zero]
        exact zero_mem _
      -- a highest weight vector of the same weight in a power
      have hx0 : 0 ≤ x 0 := by
        simpa [CartanDatum.weightDatum, LatticeDatum.weightLattice, CartanDatum.typeA,
          CartanDatum.ofSymm] using Uq.pairing_nonneg_of_highest hχ hC hq' hx hw0 hE 0
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hx0
      have hxn : x = fun _ => (n : ℤ) := funext fun i => Subsingleton.elim 0 i ▸ hn
      let P := tensorPower (definingRep (k := k) 1 q hq) n
      obtain ⟨v, hv0, hv⟩ : ∃ v : P.V, v ≠ 0 ∧ IsHighestVector 1 q P (fun _ => n) v :=
        exists_highest_tensorPower hgen hq n
      have hP : 𝓡.category P := tensorPower_mem 𝓡 (category_definingRep h hq) n
      obtain ⟨ψ, hψ⟩ : φ ∘ₗ LinearMap.applyₗ w ∘ₗ W.ρ.toLinearMap ∈
          LinearMap.range (LinearMap.applyₗ v ∘ₗ P.ρ.toLinearMap).dualMap := by
        rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
        intro u hu
        refine (congrArg φ ?_).trans (map_zero φ)
        exact Uq.apply_eq_zero_of_highest hC hq' hχ hμ ((isTypeOne_iff P).1 ((h.1 P).1 hP)) hW'
          (hxn ▸ (isWeightVector_iff _ _ _).1 hv.1) hv0 hv.2 hx hE
          (show P.ρ u v = 0 from hu)
      refine hN ▸ Submodule.mem_iSup_of_mem n ⟨ψ ∘ₗ LinearMap.applyₗ
        (P.ρ (l.map (Uq.F k (q ^ (1 + 1)) (CartanDatum.typeA 1).weightDatum)).prod v), ?_⟩
      refine Subtype.ext (LinearMap.ext fun u => ?_)
      have e := LinearMap.congr_fun hψ
        (u * (l.map (Uq.F k (q ^ (1 + 1)) (CartanDatum.typeA 1).weightDatum)).prod)
      simp only [LinearMap.comp_apply, LinearMap.dualMap_apply, AlgHom.toLinearMap_apply, map_mul]
        at e
      exact e
  -- a form is a sum of forms at one vector
  let b := Module.finBasis k W.V
  have e : ω = ∑ j, (ω ∘ₗ LinearMap.smulRightₗ (b.coord j)) ∘ₗ LinearMap.applyₗ (b j) := by
    refine LinearMap.ext fun f => ?_
    have hf : f = ∑ j, (b.coord j).smulRight (f (b j)) := LinearMap.ext fun v =>
      (congrArg f (b.sum_repr v).symm).trans (by simp [-Module.Basis.sum_repr])
    conv_lhs => rw [hf]
    simp
  rw [e, map_sum]
  exact sum_mem fun j _ => key (b j) _

include hgen in
/-- **The entries at the defining representation generate** all entries of a fusion family. -/
theorem entry_mem_adjoin {X : Type*} [Ring X] [_root_.Algebra k X]
    {c : ∀ W, 𝓡.category W → Module.End k W.V ⊗[k] X} (hc : 𝓡.IsFusionFamily c)
    (W : Hopf.FDRep k (Algebra 1 (q ^ (1 + 1)))) (hW : 𝓡.category W)
    (ω : Module.Dual k (Module.End k W.V)) :
    entry X ω (c W hW) ∈ Algebra.adjoin k
      (LinearMap.range (entries (c (definingRep 1 q hq) (category_definingRep h hq))) : Set X) := by
  set A := Algebra.adjoin k
    (LinearMap.range (entries (c (definingRep 1 q hq) (category_definingRep h hq))) : Set X)
  obtain ⟨F, hF⟩ := exists_linearMap_of_natural c hc.natural
  have hle : (⊤ : Submodule k 𝓡.coefficientSpace) ≤ (Subalgebra.toSubmodule A).comap F := by
    rw [← iSup_range_coefficient_tensorPower hgen hq h, iSup_le_iff]
    rintro n _ ⟨ψ, rfl⟩
    refine Submodule.mem_comap.2 ?_
    rw [hF]
    exact hc.entry_tensorPower_mem (category_definingRep h hq) n ψ
  exact hF W hW ω ▸ hle trivial

include hgen in
/-- **The entries of the two canonical matrices** at the defining representation generate
`D_q(SL₂)`. -/
theorem adjoin_entries_eq_top : Algebra.adjoin k
    (LinearMap.range (entries (EllipticDouble.matA 𝓡 (definingRep 1 q hq)
        (category_definingRep h hq))) ∪
      LinearMap.range (entries (EllipticDouble.matB 𝓡 (definingRep 1 q hq)
        (category_definingRep h hq))) : Set 𝓡.EllipticDouble) = ⊤ := by
  refine eq_top_iff.2 fun d _ => EllipticAction.double_induction 𝓡 (fun W hW ω => ?_)
    (fun W hW ω => ?_) (fun c => Subalgebra.algebraMap_mem _ c) (fun _ _ => add_mem)
    (fun _ _ => mul_mem) d
  · exact Algebra.adjoin_mono Set.subset_union_left
      (entry_mem_adjoin hgen hq h (EllipticDouble.isFusionFamily_matA 𝓡) W hW ω)
  · exact Algebra.adjoin_mono Set.subset_union_right
      (entry_mem_adjoin hgen hq h (EllipticDouble.isFusionFamily_matB 𝓡) W hW ω)

end QuantumGroup.SlN

end
