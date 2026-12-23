import Canon.Other.Proofs.HopfAlgebra.TwistedIntegral
import Canon.Other.Proofs.Lemmas.HopfAlgebra.Hit
import Canon.Other.Proofs.Lemmas.HopfAlgebra.Integral
import Canon.Other.Proofs.Lemmas.HopfAlgebra.RibbonIntegral
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Trace

/-!
# Every finite-dimensional Hopf algebra has an integral pair

For `v` in `H` the traces of the maps `y ↦ f ⇀ (v S²(y))` are the values of functionals on a right
cointegral, and these cointegrals are not all zero, the identity of `H` at `S²` having trace one
after contraction. The same in the dual gives a non-zero right integral.

## Main results

* `Canon.exists_ne_zero_isRightCointegral`
* `Canon.IntegralPair.nonempty`
-/

noncomputable section

open scoped TensorProduct
open Coalgebra HopfAlgebra

namespace Canon

open DualHopf

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- The map `y ↦ f ⇀ (v S²(y))`, whose trace is the value of `f` on a cointegral. -/
def cointegralKernel (v : H) (f : DualHopf k H) : H →ₗ[k] H :=
  hitLeft f ∘ₗ LinearMap.mulLeft k v ∘ₗ antipode k ∘ₗ antipode k

/-- Moving a right multiplication out of the functional. -/
lemma cointegralKernel_mulRight (v h : H) (f : DualHopf k H) :
    cointegralKernel v (toDual.symm (toDual f ∘ₗ LinearMap.mulRight k h)) =
      ∑ i ∈ (ℛ k h).index, LinearMap.mulRight k (antipodeInv k H ((ℛ k h).left i)) ∘ₗ
        cointegralKernel v f ∘ₗ
          LinearMap.mulRight k (antipodeInv k H (antipodeInv k H ((ℛ k h).right i))) := by
  refine LinearMap.ext fun y => ?_
  set z := v * antipode k (antipode k y) with hz
  have hsq : ∀ w : H, v * antipode k (antipode k (y * antipodeInv k H (antipodeInv k H w))) =
      z * w := fun w => by
    rw [antipode_mul_antidistrib, antipode_mul_antidistrib, antipode_antipodeInv,
      antipode_antipodeInv, mul_assoc]
  simp only [cointegralKernel, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply, hsq, ← hz, hitLeft_apply,
    LinearEquiv.apply_symm_apply]
  -- expand the coproduct of a product
  have hexp : ∀ w : H, (∑ j ∈ (ℛ k (z * w)).index,
      toDual f ((ℛ k (z * w)).right j) • (ℛ k (z * w)).left j) =
      ∑ a ∈ (ℛ k z).index, ∑ b ∈ (ℛ k w).index,
        toDual f ((ℛ k z).right a * (ℛ k w).right b) • ((ℛ k z).left a * (ℛ k w).left b) := by
    intro w
    have e : comul (R := k) (z * w) = comul (R := k) z * comul (R := k) w :=
      Bialgebra.comul_mul z w
    rw [← (ℛ k (z * w)).eq, ← (ℛ k z).eq, ← (ℛ k w).eq, Finset.sum_mul_sum] at e
    have := congrArg (fun t => TensorProduct.rid k H ((toDual f).lTensor H t)) e
    simpa [map_sum] using this
  let F : H → H → H ⊗[k] (H ⊗[k] H) →ₗ[k] H := fun p q =>
    (TensorProduct.rid k H).toLinearMap ∘ₗ
      TensorProduct.map (LinearMap.mulLeft k p ∘ₗ LinearMap.mul' k H ∘ₗ
          (TensorProduct.comm k H H).toLinearMap ∘ₗ (antipodeInv k H).toLinearMap.rTensor H)
        (toDual f ∘ₗ LinearMap.mulLeft k q) ∘ₗ
      (TensorProduct.assoc k H H H).symm.toLinearMap
  have hF : ∀ p q a b c, F p q (a ⊗ₜ (b ⊗ₜ c)) =
      toDual f (q * c) • (p * (b * antipodeInv k H a)) := fun p q a b c => by simp [F]
  simp only [hexp, Finset.sum_mul, smul_mul_assoc, mul_assoc, ← hF]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Eq.trans ?_ (sum_coassoc (F ((ℛ k z).left a) ((ℛ k z).right a)) h)
  simp only [hF, ← Finset.smul_sum, ← Finset.mul_sum, sum_right_mul_antipodeInv_left,
    mul_smul_comm, mul_one, smul_smul, ← Finset.sum_smul]
  congr 1
  conv_lhs => rw [← Coalgebra.sum_counit_smul (ℛ k h)]
  simp [Finset.mul_sum, mul_comm]

/-- The value of a functional on the cointegral of `v`, as a trace. -/
def cointegralTrace (v : H) : DualHopf k H →ₗ[k] k where
  toFun f := LinearMap.trace k H (cointegralKernel v f)
  map_add' f g := by simp [cointegralKernel, LinearMap.add_comp]
  map_smul' c f := by simp [cointegralKernel, LinearMap.smul_comp]

/-- The cointegral of `v`. -/
def cointegralElement (v : H) : H :=
  (Module.evalEquiv k H).symm (cointegralTrace v ∘ₗ toDual.symm.toLinearMap)

/-- A functional on the cointegral of `v`. -/
lemma toDual_cointegralElement (v : H) (f : DualHopf k H) :
    toDual f (cointegralElement (k := k) v) = LinearMap.trace k H (cointegralKernel v f) := by
  rw [cointegralElement, Module.apply_evalEquiv_symm_apply]
  simp [cointegralTrace]
  rfl

/-- The cointegral of `v` is a right cointegral. -/
lemma isRightCointegral_cointegralElement (v : H) :
    IsRightCointegral k (cointegralElement (k := k) v) := fun h => by
  refine (Module.forall_dual_apply_eq_zero_iff k _).1 (fun φ => ?_) |> sub_eq_zero.1
  rw [map_sub, sub_eq_zero, map_smul]
  obtain ⟨f, rfl⟩ := toDual.surjective φ
  have h1 := toDual_cointegralElement v (toDual.symm (toDual f ∘ₗ LinearMap.mulRight k h))
  rw [LinearEquiv.apply_symm_apply] at h1
  refine h1.trans ?_
  rw [cointegralKernel_mulRight, map_sum]
  rw [Finset.sum_congr rfl fun i _ => LinearMap.trace_comp_comm' _ _]
  simp only [LinearMap.comp_assoc]
  rw [← map_sum, toDual_cointegralElement, ← map_smul]
  congr 1
  refine LinearMap.ext fun y => ?_
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulRight_apply, mul_assoc,
    ← antipodeInv_mul, LinearMap.smul_apply]
  rw [← map_sum, ← Finset.mul_sum, ← map_sum, sum_antipodeInv_right_mul_left, map_smul,
    antipodeInv_one, mul_smul_comm, mul_one, map_smul]

/-- Not all these cointegrals vanish. -/
lemma exists_cointegralElement_ne_zero : ∃ v : H, cointegralElement (k := k) v ≠ 0 := by
  classical
  by_contra! h0
  set b := Module.finBasis k H
  set S2 : H →ₗ[k] H := antipode k ∘ₗ antipode k
  have hz : ∀ (v : H) (f : DualHopf k H), LinearMap.trace k H (cointegralKernel v f) = 0 :=
    fun v f => by rw [← toDual_cointegralElement, h0, map_zero]
  let g : Fin (Module.finrank k H) → DualHopf k H := fun j =>
    toDual.symm (b.coord j ∘ₗ (antipodeInv k H).toLinearMap)
  have hsum : ∑ j, LinearMap.mulLeft k (b j) ∘ₗ hitLeft (g j) ∘ₗ S2 =
      (counit (R := k) (A := H)).smulRight (1 : H) := by
    refine LinearMap.ext fun y => ?_
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, hitLeft_apply,
      g, LinearEquiv.apply_symm_apply, LinearMap.smulRight_apply, Finset.mul_sum, mul_smul_comm]
    rw [Finset.sum_comm]
    simp only [← smul_mul_assoc, ← Finset.sum_mul, LinearEquiv.coe_coe, Module.Basis.coord_apply]
    simp only [b.sum_repr, sum_antipodeInv_right_mul_left, S2, LinearMap.comp_apply,
      counit_antipode]
  have h1 := congrArg (LinearMap.trace k H) hsum
  rw [map_sum, LinearMap.trace_smulRight, Bialgebra.counit_one] at h1
  refine zero_ne_one (α := k) (Eq.trans (Finset.sum_eq_zero fun j _ => ?_).symm h1)
  rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc]
  rw [← hz (antipode k (antipode k (b j))) (g j)]
  congr 1
  refine LinearMap.ext fun y => ?_
  simp [cointegralKernel, S2, antipode_mul_antidistrib]

/-- Every finite-dimensional Hopf algebra has a non-zero right cointegral. -/
theorem exists_ne_zero_isRightCointegral : ∃ e : H, IsRightCointegral k e ∧ e ≠ 0 :=
  let ⟨v, hv⟩ := exists_cointegralElement_ne_zero (k := k) (H := H)
  ⟨cointegralElement (k := k) v, isRightCointegral_cointegralElement v, hv⟩

/-- Every finite-dimensional Hopf algebra has an integral pair. -/
theorem IntegralPair.nonempty : Nonempty (IntegralPair k H) := by
  obtain ⟨f, hf, hf0⟩ := exists_ne_zero_isRightCointegral (k := k) (H := DualHopf k H)
  have hμ : IsRightIntegral (toDual f) := fun x => by
    refine (Module.forall_dual_apply_eq_zero_iff k _).1 (fun φ => ?_) |> sub_eq_zero.1
    rw [map_sub, sub_eq_zero, map_smul]
    obtain ⟨g, rfl⟩ := toDual.surjective φ
    have h := congrArg (fun t => toDual t x) (hf g)
    rw [toDual_mul f g (ℛ k x).eq] at h
    rw [← (ℛ k x).eq]
    rw [DualHopf.counit_eq, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_comm] at h
    simpa [map_sum] using h
  have hne : toDual f ∘ₗ antipode k ≠ 0 := fun h => hf0 <| toDual_ext fun x => by
    obtain ⟨y, rfl⟩ := (antipode_bijective (k := k) (H := H)).2 x
    simpa using LinearMap.congr_fun h y
  have hχ := hμ.comp_antipode
  refine ⟨⟨toDual f, antipode k (hχ.integralElement hne), hμ, fun h => ?_, ?_⟩⟩
  · obtain ⟨y, rfl⟩ := (antipode_bijective (k := k) (H := H)).2 h
    rw [← antipode_mul_antidistrib, hχ.mul_integralElement, map_smul, counit_antipode]
  · simpa using hχ.apply_mul_integralElement hne 1

end Canon

end
