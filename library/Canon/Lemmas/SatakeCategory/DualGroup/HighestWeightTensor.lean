/-
Tensor products of semisimple comodules with highest weights.
-/
import Canon.Comodule.Monoidal
import Canon.Lemmas.Comodule.ActSemisimple
import Canon.Lemmas.Comodule.Dimension
import Canon.Lemmas.Comodule.Simple
import Canon.Lemmas.Comodule.Tannaka.FixedWeights
import Canon.Lemmas.SatakeCategory.DualGroup.FiniteType

/-!
# The unit and the top constituent of a tensor product

Let all comodules be semisimple and the simple ones be `L μ`, `μ` in a cone `D`, each with the
weight `μ` and all others in `μ - C` for a pointed monoid `C`. Then `L 0` is the trivial comodule
and `L (μ + ν)` is a subcomodule of `L μ ⊗ L ν`, as its only possible constituent with the weight
`μ + ν`. These are the inputs for finite type in the recognition of the dual group.

## Main results

* `SatakeCategory.exists_simple_hom_of_weight`: a simple subcomodule with a given weight.
* `SatakeCategory.exists_add_eq_of_weightSpace_tensorObj`: weights of a tensor product.
* `SatakeCategory.coeffSpan_top_zero_le`: `L 0` is trivial.
* `SatakeCategory.exists_injective_hom_tensorObj`: `L (μ + ν)` inside `L μ ⊗ L ν`.
-/

noncomputable section

open scoped TensorProduct

open CategoryTheory

universe u v w

namespace SatakeCategory

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [Bialgebra k H] {X : Type w}
  [AddCommGroup X] (φ : H →ₐc[k] AddMonoidAlgebra k X)

/-- A map of comodules takes weight vectors to weight vectors. -/
theorem map_mem_weightSpace {M N : FDComod k H} (g : M ⟶ N) {χ : X} {v : M}
    (hv : v ∈ FDComod.weightSpace φ M χ) :
    FDComod.Hom.toLinearMap g v ∈ FDComod.weightSpace φ N χ := by
  rw [FDComod.mem_weightSpace, FDComod.Hom.comm_apply, ← LinearMap.comp_apply,
    LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply,
    FDComod.mem_weightSpace.1 hv, LinearMap.rTensor_tmul]

/-- A vector whose projections are those of a vector of weight `χ` has weight `χ`. -/
theorem mem_weightSpace_of_act [DecidableEq X] {M : FDComod k H} {χ : X} {v : M}
    (h : ∀ ψ, FDComod.act (FDComod.weightFunctional φ ψ) M v = if χ = ψ then v else 0) :
    v ∈ FDComod.weightSpace φ M χ := by
  rw [FDComod.mem_weightSpace_iff_coeffs]
  ext ψ
  rw [FDComod.monoidAlgebraCoeffs_coact, h, Finsupp.single_apply]

/-- If all comodules are semisimple, a weight of a comodule is one of a simple subcomodule. -/
theorem exists_simple_hom_of_weight (hss : ∀ M : FDComod k H, FDComod.IsActSemisimple M)
    (M : FDComod k H) {χ : X} (hM : FDComod.weightSpace φ M χ ≠ ⊥) :
    ∃ (Z : FDComod k H) (s : Z ⟶ M), Simple Z ∧
      Function.Injective (FDComod.Hom.toLinearMap s) ∧ FDComod.weightSpace φ Z χ ≠ ⊥ := by
  classical
  induction hn : Module.finrank k M using Nat.strong_induction_on generalizing M with
  | _ n ih =>
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM
    have h0 : Module.finrank k M ≠ 0 := fun h0 => hv0 <| by
      have : Subsingleton M := Module.finrank_zero_iff.1 h0
      exact Subsingleton.elim _ _
    obtain ⟨Z, p, hZ, hp⟩ := FDComod.exists_simple_quotient M h0
    set q := FDComod.Hom.toLinearMap p
    set i := FDComod.Hom.toLinearMap (FDComod.kernelι p)
    have hrange : LinearMap.range i = LinearMap.ker q := FDComod.range_kernelι p
    by_cases hq : q v = 0
    · obtain ⟨w, hw⟩ : v ∈ LinearMap.range i := hrange ▸ hq
      have hw' : w ∈ FDComod.weightSpace φ (FDComod.kernel p) χ := by
        refine mem_weightSpace_of_act φ fun ψ => FDComod.kernelι_injective p ?_
        refine (LinearMap.congr_fun (FDComod.act_comm _ (FDComod.kernelι p)) w).trans ?_
        change FDComod.act _ M (i w) = i (if χ = ψ then w else 0)
        rw [hw, FDComod.act_weightFunctional_eq φ M hv, apply_ite i, map_zero, hw]
      have hadd := FDComod.finrank_of_shortExact (FDComod.shortExact_kernelι p hp)
      change Module.finrank k M = Module.finrank k (FDComod.kernel p) + Module.finrank k Z at hadd
      have hZ0 := FDComod.finrank_ne_zero_of_simple Z
      obtain ⟨Z', s, hZ', hs, hsw⟩ := ih _ (by omega) (FDComod.kernel p)
        ((Submodule.ne_bot_iff _).2 ⟨w, hw', fun h => hv0 (by rw [← hw, h, map_zero])⟩) rfl
      refine ⟨Z', s ≫ FDComod.kernelι p, hZ', ?_, hsw⟩
      rw [FDComod.toLinearMap_comp]
      exact (FDComod.kernelι_injective p).comp hs
    · obtain ⟨W', hW', hW'st⟩ := hss M (LinearMap.range i) fun ψ w hw =>
        FDComod.act_mem_range (FDComod.kernelι p) ψ hw
      rw [hrange] at hW'
      let r : W' →ₗ[k] Z := q.domRestrict W'
      have hr : Function.Bijective r := by
        refine ⟨(injective_iff_map_eq_zero r).2 fun x hx => Subtype.ext ?_, fun z => ?_⟩
        · exact Submodule.disjoint_def.1 hW'.disjoint x hx x.2
        · obtain ⟨m, rfl⟩ := hp z
          obtain ⟨a, ha, c, hc, rfl⟩ :=
            Submodule.mem_sup.1 (hW'.sup_eq_top.symm ▸ (Submodule.mem_top : m ∈ ⊤))
          refine ⟨⟨c, hc⟩, ?_⟩
          change q c = q (a + c)
          rw [map_add, LinearMap.mem_ker.1 ha, zero_add]
      let e := LinearEquiv.ofBijective r hr
      let s : Z →ₗ[k] M := W'.subtype ∘ₗ e.symm.toLinearMap
      have hqs : ∀ z, q (s z) = z := fun z => e.apply_symm_apply z
      have hs : s ∈ FDComod.homSubmodule Z M :=
        FDComod.mem_homSubmodule_of_forall_act_comm s fun ψ => LinearMap.ext fun z => by
          have hmem : FDComod.act ψ M (s z) ∈ W' := hW'st ψ _ (e.symm z).2
          change s (FDComod.act ψ Z z) = FDComod.act ψ M (s z)
          refine sub_eq_zero.1 (Submodule.disjoint_def.1 hW'.disjoint _ ?_
            (W'.sub_mem (e.symm _).2 hmem))
          rw [LinearMap.mem_ker, map_sub, hqs, sub_eq_zero]
          exact ((LinearMap.congr_fun (FDComod.act_comm ψ p) (s z)).trans
            (congrArg (FDComod.act ψ Z) (hqs z))).symm
      refine ⟨Z, FDComod.ofHom s hs, hZ, fun a b h => ?_,
        (Submodule.ne_bot_iff _).2 ⟨q v, map_mem_weightSpace φ p hv, hq⟩⟩
      rw [← hqs a, ← hqs b]
      exact congrArg q h

/-- A tensor product of weight vectors has the sum of the weights. -/
theorem tmul_mem_weightSpace {M N : FDComod k H} {χ ψ : X} {v : M} {w : N}
    (hv : v ∈ FDComod.weightSpace φ M χ) (hw : w ∈ FDComod.weightSpace φ N ψ) :
    v ⊗ₜ[k] w ∈ FDComod.weightSpace φ (FDComod.tensorObj M N) (χ + ψ) := by
  rw [FDComod.mem_weightSpace]
  change (φ : H →ₐ[k] AddMonoidAlgebra k X).toLinearMap.lTensor (M ⊗[k] N)
    (FDComod.mulTensor k M N H (M.coact v ⊗ₜ[k] N.coact w)) = _
  rw [← LinearMap.comp_apply, FDComod.lTensor_comp_mulTensor, LinearMap.comp_apply,
    TensorProduct.map_tmul]
  have hv' := FDComod.mem_weightSpace.1 hv
  have hw' := FDComod.mem_weightSpace.1 hw
  change (φ : H →ₐ[k] AddMonoidAlgebra k X).toLinearMap.lTensor M (M.coact v) = _ at hv'
  change (φ : H →ₐ[k] AddMonoidAlgebra k X).toLinearMap.lTensor N (N.coact w) = _ at hw'
  rw [hv', hw', FDComod.mulTensor_tmul, AddMonoidAlgebra.single_mul_single, one_mul]

/-- A weight of a tensor product is a sum of weights of the factors. -/
theorem exists_add_eq_of_weightSpace_tensorObj {M N : FDComod k H} {ρ : X}
    (h : FDComod.weightSpace φ (FDComod.tensorObj M N) ρ ≠ ⊥) :
    ∃ χ ψ, FDComod.weightSpace φ M χ ≠ ⊥ ∧ FDComod.weightSpace φ N ψ ≠ ⊥ ∧ χ + ψ = ρ := by
  classical
  by_contra hcon
  simp only [not_exists, not_and] at hcon
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  refine hz0 ?_
  have hzero : FDComod.act (FDComod.weightFunctional φ ρ) (FDComod.tensorObj M N) = 0 := by
    refine TensorProduct.ext' fun v w => ?_
    obtain ⟨f, hf, rfl⟩ := FDComod.exists_finsupp_weight φ M v
    obtain ⟨g, hg, rfl⟩ := FDComod.exists_finsupp_weight φ N w
    rw [Finsupp.sum, Finsupp.sum, TensorProduct.sum_tmul, map_sum, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun χ hχ => ?_
    rw [TensorProduct.tmul_sum, map_sum]
    refine Finset.sum_eq_zero fun ψ hψ => ?_
    refine (FDComod.act_weightFunctional_eq φ _ (tmul_mem_weightSpace φ (hf χ) (hg ψ)) ρ).trans
      (if_neg fun he => hcon χ ψ ?_ ?_ he)
    · exact (Submodule.ne_bot_iff _).2 ⟨f χ, hf χ, Finsupp.mem_support_iff.1 hχ⟩
    · exact (Submodule.ne_bot_iff _).2 ⟨g ψ, hg ψ, Finsupp.mem_support_iff.1 hψ⟩
  have h1 := FDComod.act_weightFunctional_eq φ _ hz ρ
  rw [if_pos rfl, hzero, LinearMap.zero_apply] at h1
  exact h1.symm

/-- The unit comodule has weight zero only. -/
theorem mem_weightSpace_unitObj_zero (c : k) :
    c ∈ FDComod.weightSpace φ (FDComod.unitObj k H) 0 := by
  rw [FDComod.mem_weightSpace]
  change φ.toCoalgHom.toLinearMap.lTensor k (c ⊗ₜ[k] (1 : H)) = _
  rw [LinearMap.lTensor_tmul]
  exact congrArg (c ⊗ₜ[k] ·) ((map_one (φ : H →ₐ[k] AddMonoidAlgebra k X)).trans
    AddMonoidAlgebra.one_def)

variable {C : AddSubmonoid X} (hC : ∀ x ∈ C, -x ∈ C → x = 0) {D : Set X} {L : X → FDComod k H}
  (htop : ∀ μ ∈ D, FDComod.weightSpace φ (L μ) μ ≠ ⊥)
  (hle : ∀ μ ∈ D, ∀ χ, FDComod.weightSpace φ (L μ) χ ≠ ⊥ → μ - χ ∈ C)
  (hall : ∀ Z : FDComod k H, Simple Z → ∃ μ ∈ D, Nonempty (Z ≅ L μ))

include hC htop hle hall in
/-- The member of top weight zero is trivial. -/
theorem coeffSpan_top_zero_le : FDComod.coeffSpan (L 0) ≤ Submodule.span k {1} := by
  have hU : Simple (FDComod.unitObj k H) :=
    FDComod.simple_of_finrank_eq_one _ (Module.finrank_self k)
  obtain ⟨μ, hμ, ⟨e⟩⟩ := hall _ hU
  have hμ0 : μ = 0 := by
    refine hC μ ?_ ?_
    · simpa using hle μ hμ 0 (FDComod.weightSpace_ne_bot_of_iso φ e
        ((Submodule.ne_bot_iff _).2 ⟨1, mem_weightSpace_unitObj_zero φ 1, one_ne_zero⟩))
    · obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (FDComod.weightSpace_ne_bot_of_iso φ e.symm (htop μ hμ))
      have : μ = 0 := by
        by_contra hne
        refine hc0 (Submodule.disjoint_def.1 ((FDComod.iSupIndep_weightSpace φ
          (FDComod.unitObj k H)).pairwiseDisjoint hne) c hc (mem_weightSpace_unitObj_zero φ c))
      rw [this, neg_zero]
      exact zero_mem C
  subst hμ0
  refine (coeffSpan_le_of_injective e.inv fun a b hab => ?_).trans ?_
  · have h := congrArg (FDComod.Hom.toLinearMap e.hom) hab
    rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← FDComod.toLinearMap_comp,
      e.inv_hom_id, FDComod.toLinearMap_id, LinearMap.id_apply, LinearMap.id_apply] at h
  · refine iSup_le fun ξ => ?_
    rintro _ ⟨c, rfl⟩
    rw [FDComod.coeffMap_apply]
    change TensorProduct.lid k H (ξ.rTensor H (c ⊗ₜ[k] (1 : H))) ∈ _
    rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self 1)

include hC htop hle hall in
/-- The member of top weight `μ + ν` lies in the tensor product of those of `μ` and `ν`. -/
theorem exists_injective_hom_tensorObj (hss : ∀ M : FDComod k H, FDComod.IsActSemisimple M)
    {μ ν : X} (hμ : μ ∈ D) (hν : ν ∈ D) :
    ∃ f : L (μ + ν) ⟶ FDComod.tensorObj (L μ) (L ν),
      Function.Injective (FDComod.Hom.toLinearMap f) := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (htop μ hμ)
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (htop ν hν)
  have hvw : v ⊗ₜ[k] w ≠ 0 := fun h => by
    obtain ⟨ξ, hξ⟩ := Module.Projective.exists_dual_ne_zero k hv0
    obtain ⟨ζ, hζ⟩ := Module.Projective.exists_dual_ne_zero k hw0
    exact mul_ne_zero hξ hζ <| by
      simpa using congrArg (LinearMap.mul' k k ∘ₗ TensorProduct.map ξ ζ) h
  obtain ⟨Z, s, hZ, hs, hZw⟩ := exists_simple_hom_of_weight φ hss
    (FDComod.tensorObj (L μ) (L ν))
    ((Submodule.ne_bot_iff _).2 ⟨_, tmul_mem_weightSpace φ hv hw, hvw⟩)
  obtain ⟨ρ, hρ, ⟨e⟩⟩ := hall Z hZ
  have hinj : Function.Injective (FDComod.Hom.toLinearMap (e.inv ≫ s)) := by
    intro a b hab
    rw [FDComod.toLinearMap_comp, LinearMap.comp_apply, LinearMap.comp_apply] at hab
    have h := congrArg (FDComod.Hom.toLinearMap e.hom) (hs hab)
    rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← FDComod.toLinearMap_comp,
      e.inv_hom_id, FDComod.toLinearMap_id, LinearMap.id_apply, LinearMap.id_apply] at h
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (htop ρ hρ)
  obtain ⟨χ, ψ, hχ, hψ, hsum⟩ := exists_add_eq_of_weightSpace_tensorObj φ
    ((Submodule.ne_bot_iff _).2 ⟨_, map_mem_weightSpace φ (e.inv ≫ s) hu,
      fun h => hu0 (hinj (h.trans (map_zero _).symm))⟩)
  have h1 := hle ρ hρ _ (FDComod.weightSpace_ne_bot_of_iso φ e hZw)
  have h2 : μ + ν - ρ ∈ C := by
    rw [← hsum, add_sub_add_comm]
    exact add_mem (hle μ hμ χ hχ) (hle ν hν ψ hψ)
  obtain rfl : ρ = μ + ν := eq_of_sub_eq_zero (hC _ h1 (by rw [neg_sub]; exact h2))
  exact ⟨e.inv ≫ s, hinj⟩

end SatakeCategory
