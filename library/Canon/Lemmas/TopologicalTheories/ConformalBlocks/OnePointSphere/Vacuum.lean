/-
The vacuum of the sphere with one point of weight zero and the operators of vector fields.
-/
import Canon.TopologicalTheories.ConformalBlocks.Vacua
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.OnePointSphere
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SphereForms

/-!
# The vacuum of the sphere with one point

A vacuum of the sphere with one point vanishes after a mode of index at most zero, so after
Sugawara's operators of index at most one, and so after the operator of every series without
terms of degree above two.

## Main results

* `LieAlgebra.Currents.apply_sugawara_eq_zero`: from modes to Sugawara's operators.
* `FarTopology.ConformalBlocks.OnePointSphere.apply_motionOperator_eq_zero`.
-/

open scoped TensorProduct Topology Manifold ContDiff
open Set Filter BordismB CFT LieAlgebra QuantumGroup FarTopology.RoundSphere

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.Currents

variable {k g M : Type*} [Field k] [CharZero k] [LieRing g] [LieAlgebra k g] [AddCommGroup M]
  [Module k M] {κ : LinearMap.BilinForm k g} {ℓ : k} (J : Currents κ ℓ M)
  {ι : Type*} [Fintype ι] [DecidableEq ι] (hκ : κ.Nondegenerate) (b : Module.Basis ι k g)

/-- A form which vanishes after all modes of index at most `0` vanishes after Sugawara's
operators of index at most `1`. -/
theorem apply_sugawara_eq_zero (hs : κ.IsSymm) (h : k) {φ : Module.Dual k M}
    (hφ : ∀ p ≤ (0 : ℤ), ∀ x v, φ (J.mode p x v) = 0) {n : ℤ} (hn : n ≤ 1) (v : M) :
    φ (J.sugawara hκ b hs h n v) = 0 := by
  obtain ⟨N, hN, hv⟩ := J.exists_bound v
  have hpair : ∀ p q : ℤ, p ≤ 0 → ∀ u, φ (J.pairMode hκ b p q u) = 0 := fun p q hp u => by
    simp [pairMode, LinearMap.sum_apply, Module.End.mul_apply, hφ p hp]
  have hord : ∀ p, φ (J.orderedPair hκ b n p v) = 0 := fun p => by
    rcases le_or_gt p 0 with hp | hp
    · have hc : orderConstant ι ℓ n p = 0 := if_neg fun h => (hp.not_gt h.2).elim
      simp [orderedPair, hc, hpair p (n - p) hp]
    · rw [orderedPair, J.pairMode_comm hκ b hs p (n - p), add_sub_cancel p n, add_sub_assoc,
        ← sub_smul, LinearMap.add_apply, map_add, hpair _ _ (by omega), zero_add,
        show (if n = 0 then (p : k) * (ℓ * Fintype.card ι) else 0) = orderConstant ι ℓ n p by
          simp [orderConstant, hp], sub_self, zero_smul, LinearMap.zero_apply, map_zero]
  rw [sugawara, LinearMap.smul_apply, map_smul,
    J.sugawaraSum_apply_eq_sum hκ b hs n hN hv le_rfl le_rfl, map_sum]
  simp [hord]

end LieAlgebra.Currents

namespace FarTopology.ConformalBlocks.OnePointSphere

attribute [local instance] RoundSphere.fact_finrank RoundSphere.chartedSpace

variable {N : ℕ} (hN : 2 ≤ N) {K : ℕ}

/-- A vacuum of the sphere with one point vanishes on a tensor one factor of which is the image
of a mode of index at most zero. -/
theorem apply_mode_eq_zero (l : surface.points → Weight N K)
    {Φ : Module.Dual ℂ (StateSpace hN l 0)} (hΦ : Φ ∈ vacua hN curve l)
    (u : ∀ i : PointIndex surface 0, slModule hN (pointWeight hN l i))
    [DecidableEq (PointIndex surface 0)] {p : ℤ} (hp : p ≤ 0) (x : SpecialLinear.sl (Fin N) ℂ)
    (v : slModule hN (pointWeight hN l default)) :
    Φ (PiTensorProduct.tprod ℂ (Function.update u default
      ((AffineLaurent.currents (slRep hN (pointWeight hN l default))
        (isSmoothModule_slRep hN _)).mode p x v))) = 0 := by
  obtain rfl : ‹DecidableEq (PointIndex surface 0)› = Classical.decEq _ := Subsingleton.elim _ _
  letI := Classical.decEq (PointIndex surface 0)
  refine (Submodule.mem_dualAnnihilator _).1 hΦ _ (Submodule.subset_span
    ⟨x, fun y : surface.surface.carrier => poleCoordinate neg y.1 ^ (-p).toNat,
      fun _ => HahnSeries.single p 1, PiTensorProduct.tprod ℂ (Function.update u default v),
      fun y hy => ?_, fun i => ?_, ?_⟩)
  · have hyn : y ∈ (poleChart neg).source :=
      SphereDifferentials.mem_wChart_source.2 fun e => hy ⟨default, e.symm⟩
    have h : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (poleChart neg) y := by
      have := RoundSphere.isManifold
      exact ((contMDiffOn_of_mem_maximalAtlas (poleChart_mem_maximalAtlas neg)).contMDiffAt
        ((poleChart neg).open_source.mem_nhds hyn)).mdifferentiableAt (by simp)
    exact (differentiableAt_id.pow (-p).toNat).mdifferentiableAt.comp y h
  · show LaurentSeries.IsExpansionAtZero (HahnSeries.single p 1)
      fun s => poleCoordinate neg (poleInverse pos s).1 ^ (-p).toNat
    refine (LaurentSeries.isExpansionAtZero_monomial p 1).of_eventuallyEq ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
    have hne : pos ≠ neg := fun h => by
      have := congrArg Subtype.val h
      norm_num [pos, neg] at this
    rw [(poleChart_change hne (mem_change_source hs)).2, one_mul]
    show s ^ p = _
    rw [inv_pow, ← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg, inv_inv]
  · rw [Fintype.sum_unique, PiTensorProduct.map_tprod]
    congr 1
    funext i
    obtain rfl := Unique.eq_default i
    simp only [Function.update_self]
    rfl

/-- A vacuum of the sphere with one point vanishes after the operator of series without terms of
degree above two. -/
theorem apply_motionOperator_eq_zero (l : surface.points → Weight N K)
    {Φ : Module.Dual ℂ (StateSpace hN l 0)} (hΦ : Φ ∈ vacua hN curve l)
    (ℓ : PointIndex surface 0 → LaurentSeries ℂ) (hℓ : ∀ k, 2 < k → (ℓ default).coeff k = 0)
    (T : StateSpace hN l 0) : Φ (motionOperator hN l ℓ T) = 0 := by
  classical
  induction T using PiTensorProduct.induction_on with
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | smul_tprod r u =>
    rw [map_smul, map_smul, motionOperator, Fintype.sum_unique, PiTensorProduct.map_tprod]
    set w := pointWeight hN l (default : PointIndex surface 0)
    let φ : Module.Dual ℂ (slModule hN w) :=
      Φ.comp ((PiTensorProduct.tprod ℂ).toLinearMap u default)
    have hL : ∀ n ≤ (1 : ℤ), ∀ v, φ (sugawaraOperator hN w n v) = 0 := fun n hn v =>
      have : NeZero N := ⟨by omega⟩
      (AffineLaurent.currents (slRep hN w) (isSmoothModule_slRep hN w)).apply_sugawara_eq_zero
        SpecialLinear.traceForm_nondegenerate _ (slTraceForm_isSymm N) _
        (fun p hp x z => apply_mode_eq_zero hN l hΦ u hp x z) hn v
    have hfield : φ (fieldOperator hN w (ℓ default) (u default)) = 0 := by
      obtain ⟨lo, hlo⟩ := LaurentSeries.exists_mem_orderFrom
        (HahnSeries.single (-1 : ℤ) (1 : ℂ) * ℓ default)
      obtain ⟨b, hb⟩ := exists_sugawaraOperator_apply_eq_zero hN w (u default)
      rw [fieldOperator, LinearMap.neg_apply,
        LaurentSeries.seriesOperator_apply_eq_sum _ hlo hb, map_neg, map_sum,
        Finset.sum_eq_zero fun n _ => ?_, neg_zero]
      rw [map_smul]
      rcases le_or_gt n 1 with hn | hn
      · rw [hL n hn, smul_zero]
      · rw [show n = n + 1 + -1 by ring, HahnSeries.coeff_single_mul_add, one_mul,
          hℓ _ (by omega), zero_smul]
    refine (congrArg (r • ·) ?_).trans (smul_zero r)
    refine Eq.trans ?_ hfield
    refine congrArg Φ (congrArg _ (funext fun i => ?_))
    obtain rfl := Unique.eq_default i
    simp only [Function.update_self]
    rfl

end FarTopology.ConformalBlocks.OnePointSphere

end
