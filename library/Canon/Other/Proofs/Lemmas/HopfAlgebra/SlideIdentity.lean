import Canon.Other.Proofs.Lemmas.HopfAlgebra.RMatrixSlide
import Canon.Other.Proofs.Lemmas.HopfAlgebra.RibbonIntegral

/-!
# The identities behind a slide over a circle

A functional `μ` is suited to a closed circle when its right hit is `μ` times the balanced element
`G` and its left hit `μ` times `G⁻¹`; the functional `χ (G⁻¹ ·)` of an ad-invariant left integral
is. For such a functional a circle and a parallel of it joined to a second circle at a crossing
give the circle and the second circle with one kink more.

## Main results

* `Canon.IsRibbonElement.rightHit_circleFunctional`,
  `Canon.IsRibbonElement.leftHit_circleFunctional`
* `Canon.IsRibbonElement.sum_slide_left`, `Canon.IsRibbonElement.sum_slide_right`
-/

noncomputable section

open scoped TensorProduct
open Coalgebra HopfAlgebra

namespace Canon

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H} {v : H}
  {s : Finset (H × H)}

namespace IsUniversalRMatrix

variable (hR : IsUniversalRMatrix R) (hs : R = ∑ i ∈ s, i.1 ⊗ₜ[k] i.2)

include hR hs

/-- `∑ Δ(aᵢ) (1 ⊗ S(aⱼ)) ⊗ bᵢ bⱼ = ∑ (aᵢ ⊗ 1) ⊗ bᵢ`. -/
lemma sum_comul_mul_one_tmul_antipode :
    ∑ i ∈ s, ∑ j ∈ s, (comul (R := k) i.1 * ((1 : H) ⊗ₜ[k] antipode k j.1)) ⊗ₜ[k] (i.2 * j.2) =
      ∑ i ∈ s, (i.1 ⊗ₜ[k] (1 : H)) ⊗ₜ[k] i.2 := by
  let F : H × H → (H ⊗[k] H) ⊗[k] H →ₗ[k] (H ⊗[k] H) ⊗[k] H := fun j => TensorProduct.map
    (LinearMap.mulRight k ((1 : H) ⊗ₜ[k] antipode k j.1)) (LinearMap.mulRight k j.2)
  let E : H × H → H ⊗[k] H →ₗ[k] (H ⊗[k] H) ⊗[k] H := fun i =>
    TensorProduct.map (TensorProduct.mk k H H i.1) (LinearMap.mulLeft k i.2)
  calc _ = ∑ j ∈ s, F j (∑ i ∈ s, comul (R := k) i.1 ⊗ₜ[k] i.2) := by
        rw [Finset.sum_comm]; simp [F, map_sum]
    _ = ∑ i ∈ s, E i (∑ l ∈ s, ∑ j ∈ s, (l.1 * antipode k j.1) ⊗ₜ[k] (l.2 * j.2)) := by
        rw [hR.sum_comul_tmul hs]
        simp only [F, E, map_sum, TensorProduct.map_tmul, LinearMap.mulRight_apply,
          LinearMap.mulLeft_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
          TensorProduct.mk_apply, ← mul_assoc]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := by
        rw [hR.sum_mul_antipode_tmul_mul hs, Algebra.TensorProduct.one_def]
        simp [E]

/-- `∑ Δ(aᵢ) (aⱼ ⊗ 1) ⊗ S(bⱼ) bᵢ = ∑ (1 ⊗ aᵢ) ⊗ bᵢ`. -/
lemma sum_comul_mul_tmul_one :
    ∑ i ∈ s, ∑ j ∈ s, (comul (R := k) i.1 * (j.1 ⊗ₜ[k] (1 : H))) ⊗ₜ[k] (antipode k j.2 * i.2) =
      ∑ i ∈ s, ((1 : H) ⊗ₜ[k] i.1) ⊗ₜ[k] i.2 := by
  let F : H × H → (H ⊗[k] H) ⊗[k] H →ₗ[k] (H ⊗[k] H) ⊗[k] H := fun j => TensorProduct.map
    (LinearMap.mulRight k (j.1 ⊗ₜ[k] (1 : H))) (LinearMap.mulLeft k (antipode k j.2))
  let E : H × H → H ⊗[k] H →ₗ[k] (H ⊗[k] H) ⊗[k] H := fun l =>
    TensorProduct.map ((TensorProduct.mk k H H).flip l.1) (LinearMap.mulRight k l.2)
  calc _ = ∑ j ∈ s, F j (∑ i ∈ s, comul (R := k) i.1 ⊗ₜ[k] i.2) := by
        rw [Finset.sum_comm]; simp [F, map_sum]
    _ = ∑ l ∈ s, E l (∑ i ∈ s, ∑ j ∈ s, (i.1 * j.1) ⊗ₜ[k] (antipode k j.2 * i.2)) := by
        rw [hR.sum_comul_tmul hs]
        simp only [F, E, map_sum, TensorProduct.map_tmul, LinearMap.mulRight_apply,
          LinearMap.mulLeft_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
          LinearMap.flip_apply, TensorProduct.mk_apply, ← mul_assoc]
        rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := by
        rw [hR.sum_mul_tmul_antipode_mul hs, Algebra.TensorProduct.one_def]
        simp [E]

end IsUniversalRMatrix

namespace IsRibbonElement

variable (hv : IsRibbonElement R v) (hs : R = ∑ i ∈ s, i.1 ⊗ₜ[k] i.2)

include hv hs

/-- `∑ bᵢ G⁻¹ S(aᵢ) = v`. -/
lemma sum_mul_antipode_balancedElement_mul :
    ∑ i ∈ s, i.2 * antipode k (balancedElement hv) * antipode k i.1 = v := by
  have hg := isPivotalElement_balancedElement hv
  set G := balancedElement hv
  let f : H ⊗[k] H →ₗ[k] H := LinearMap.mul' k H ∘ₗ (TensorProduct.comm k H H).toLinearMap ∘ₗ
    TensorProduct.map (LinearMap.mulLeft k (antipode k G) ∘ₗ antipode k) LinearMap.id
  have hf : ∀ a b : H, f (a ⊗ₜ[k] b) = b * antipode k G * antipode k a := fun a b => by
    simp [f, mul_assoc]
  have h := congrArg f hv.isUniversalRMatrix.map_antipode_antipode
  rw [hs] at h
  simp only [map_sum, TensorProduct.map_tmul, hf] at h
  rw [← h]
  have hS : ∀ x, antipode k G * antipode k (antipode k x) = x * antipode k G := fun x => by
    calc _ = antipode k G * (antipode k (antipode k x) * G) * antipode k G := by
          rw [mul_assoc, mul_assoc, hg.isGroupLikeElem.mul_antipode_cancel, mul_one]
      _ = _ := by
          rw [← hg.mul_eq, ← mul_assoc (antipode k G), hg.isGroupLikeElem.antipode_mul_cancel,
            one_mul]
  simp only [mul_assoc, hS]
  simp only [← mul_assoc]
  rw [← Finset.sum_mul, ← drinfeldElement_sum, ← hs, ← balancedElement_mul_ribbon hv,
    ← hv.mem_center, mul_assoc, hg.isGroupLikeElem.mul_antipode_cancel, mul_one]

/-- `G (∑ aᵢ S(bᵢ)) = v`. -/
lemma balancedElement_mul_sum_mul_antipode :
    balancedElement hv * ∑ i ∈ s, i.1 * antipode k i.2 = v := by
  have hg := isPivotalElement_balancedElement hv
  set G := balancedElement hv
  let f : H ⊗[k] H →ₗ[k] H := LinearMap.mul' k H ∘ₗ (antipode k).lTensor H
  have h := congrArg f hv.isUniversalRMatrix.map_antipode_antipode
  rw [hs] at h
  simp only [map_sum, TensorProduct.map_tmul, f, LinearMap.comp_apply, LinearMap.lTensor_tmul,
    LinearMap.mul'_apply, ← antipode_mul_antidistrib] at h
  rw [← h, ← map_sum, ← drinfeldElement_sum, ← hs, ← balancedElement_mul_ribbon hv,
    antipode_mul_antidistrib, hv.antipode_eq, ← mul_assoc, ← hv.mem_center, mul_assoc,
    hg.isGroupLikeElem.mul_antipode_cancel, mul_one]

variable {μ : H →ₗ[k] k}

/-- A circle with the first leg of a crossing beside a parallel of it that goes on into the second
leg: the circle, and the second one with a kink. -/
theorem sum_slide_left (hl : ∀ z, leftHit μ z = μ z • antipode k (balancedElement hv))
    (hμ : ∀ a b, μ (a * b) = μ (b * a)) (Z A : H) :
    ∑ i ∈ s, TensorProduct.lid k k (TensorProduct.map (μ ∘ₗ LinearMap.mulRight k i.1)
        (μ ∘ₗ LinearMap.mulRight k (A * i.2)) (comul (R := k) Z)) =
      ∑ i ∈ s, μ (Z * i.1) * μ (A * v * i.2) := by
  let B : H →ₗ[k] H ⊗[k] H →ₗ[k] k :=
    LinearMap.mk₂ k (fun b z => TensorProduct.lid k k
      (TensorProduct.map μ (μ ∘ₗ LinearMap.mulRight k (A * b)) (comul (R := k) Z * z)))
      (fun b b' z => by
        induction comul (R := k) Z * z using TensorProduct.induction_on with
        | zero => simp
        | tmul p q => simp [mul_add, mul_assoc]
        | add p q hp hq => simp only [map_add, hp, hq]; abel)
      (fun c b z => by
        induction comul (R := k) Z * z using TensorProduct.induction_on with
        | zero => simp
        | tmul p q => simp [mul_assoc, mul_left_comm]
        | add p q hp hq => simp only [map_add, hp, hq, smul_add])
      (fun b z z' => by simp [mul_add]) (fun c b z => by simp)
  let Φ : (H ⊗[k] H) ⊗[k] H →ₗ[k] k := TensorProduct.lift B.flip
  have h := congrArg Φ (hv.isUniversalRMatrix.sum_comul_mul_one_tmul_antipode hs)
  simp only [map_sum, Φ, TensorProduct.lift.tmul, LinearMap.flip_apply, B,
    LinearMap.mk₂_apply] at h
  have e₁ : ∀ (a b : H) (z : H ⊗[k] H), TensorProduct.lid k k
      (TensorProduct.map (μ ∘ₗ LinearMap.mulRight k a) (μ ∘ₗ LinearMap.mulRight k b) z) =
      TensorProduct.lid k k (TensorProduct.map μ (μ ∘ₗ LinearMap.mulRight k b)
        (z * (a ⊗ₜ[k] 1))) := fun a b z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp
    | add p q hp hq => simp [add_mul, hp, hq]
  have e₂ : ∀ (c y : H) (z : H ⊗[k] H), TensorProduct.lid k k
      (TensorProduct.map μ (μ ∘ₗ LinearMap.mulRight k y) (z * ((1 : H) ⊗ₜ[k] c))) =
      μ (TensorProduct.lid k H (μ.rTensor H z) * c * y) := fun c y z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp
    | add p q hp hq => simp [add_mul, hp, hq]
  simp only [← mul_assoc (comul (R := k) Z), ← Bialgebra.comul_mul, e₂] at h
  simp only [e₁, ← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hlh : ∀ z, TensorProduct.lid k H (μ.rTensor H (comul (R := k) z)) =
      μ z • antipode k (balancedElement hv) := hl
  simp only [hlh, smul_mul_assoc, map_smul, smul_eq_mul, ← Finset.mul_sum]
  refine congrArg _ ?_
  have hc : ∀ j : H × H,
      μ (antipode k (balancedElement hv) * antipode k j.1 * (A * (i.2 * j.2))) =
        μ (A * i.2 * (j.2 * antipode k (balancedElement hv) * antipode k j.1)) := fun j => by
    rw [hμ]; simp only [mul_assoc]
  simp only [hc, ← map_sum, ← Finset.mul_sum]
  rw [hv.sum_mul_antipode_balancedElement_mul hs, mul_assoc A v, hv.mem_center, mul_assoc]

/-- A parallel with the first leg of a crossing beside the circle that goes on into the second
leg: the parallel, and the second circle with a kink. -/
theorem sum_slide_right (hr : ∀ z, rightHit μ z = μ z • balancedElement hv)
    (Z A : H) :
    ∑ i ∈ s, TensorProduct.lid k k (TensorProduct.map (μ ∘ₗ LinearMap.mulRight k (i.2 * A))
        (μ ∘ₗ LinearMap.mulRight k i.1) (comul (R := k) Z)) =
      ∑ i ∈ s, μ (Z * i.1) * μ (v * i.2 * A) := by
  let B : H →ₗ[k] H ⊗[k] H →ₗ[k] k :=
    LinearMap.mk₂ k (fun b z => TensorProduct.lid k k
      (TensorProduct.map (μ ∘ₗ LinearMap.mulRight k (b * A)) μ (comul (R := k) Z * z)))
      (fun b b' z => by
        induction comul (R := k) Z * z using TensorProduct.induction_on with
        | zero => simp
        | tmul p q => simp [mul_add, add_mul, mul_assoc]
        | add p q hp hq => simp only [map_add, hp, hq]; abel)
      (fun c b z => by
        induction comul (R := k) Z * z using TensorProduct.induction_on with
        | zero => simp
        | tmul p q => simp [mul_assoc]
        | add p q hp hq => simp only [map_add, hp, hq, smul_add])
      (fun b z z' => by simp [mul_add]) (fun c b z => by simp)
  let Φ : (H ⊗[k] H) ⊗[k] H →ₗ[k] k := TensorProduct.lift B.flip
  have h := congrArg Φ (hv.isUniversalRMatrix.sum_comul_mul_tmul_one hs)
  simp only [map_sum, Φ, TensorProduct.lift.tmul, LinearMap.flip_apply, B,
    LinearMap.mk₂_apply] at h
  have e₁ : ∀ (a b : H) (z : H ⊗[k] H), TensorProduct.lid k k
      (TensorProduct.map (μ ∘ₗ LinearMap.mulRight k b) (μ ∘ₗ LinearMap.mulRight k a) z) =
      TensorProduct.lid k k (TensorProduct.map (μ ∘ₗ LinearMap.mulRight k b) μ
        (z * ((1 : H) ⊗ₜ[k] a))) := fun a b z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp
    | add p q hp hq => simp [add_mul, hp, hq]
  have e₂ : ∀ (c y : H) (z : H ⊗[k] H), TensorProduct.lid k k
      (TensorProduct.map (μ ∘ₗ LinearMap.mulRight k y) μ (z * (c ⊗ₜ[k] (1 : H)))) =
      μ (TensorProduct.rid k H (μ.lTensor H z) * c * y) := fun c y z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp [mul_comm]
    | add p q hp hq => simp [add_mul, hp, hq]
  simp only [← mul_assoc (comul (R := k) Z), ← Bialgebra.comul_mul, e₂] at h
  simp only [e₁, ← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hrh : ∀ z, TensorProduct.rid k H (μ.lTensor H (comul (R := k) z)) =
      μ z • balancedElement hv := hr
  simp only [hrh, smul_mul_assoc, map_smul, smul_eq_mul, ← Finset.mul_sum]
  refine congrArg _ ?_
  simp only [← map_sum]
  refine congrArg μ ?_
  simp only [← mul_assoc, ← Finset.sum_mul]
  congr 2
  simp only [mul_assoc _ _ (antipode k _)]
  rw [← Finset.mul_sum, hv.balancedElement_mul_sum_mul_antipode hs]

end IsRibbonElement

namespace IsRibbonElement

variable {F A : Type*} [Field F] [Ring A] [HopfAlgebra F A] [FiniteDimensional F A]
  {S : A ⊗[F] A} {r : A} (hv : IsRibbonElement S r) {χ : A →ₗ[F] F}

include hv

omit [FiniteDimensional F A] in
/-- The right hit of `χ (G⁻¹ ·)` for a left integral `χ`. -/
theorem rightHit_circleFunctional (hχ : IsLeftIntegral χ) (x : A) :
    rightHit (χ ∘ₗ LinearMap.mulLeft F (antipode F (balancedElement hv))) x =
      (χ ∘ₗ LinearMap.mulLeft F (antipode F (balancedElement hv))) x • balancedElement hv := by
  have hg := (isPivotalElement_balancedElement hv).isGroupLikeElem
  set G := balancedElement hv
  have h : rightHit χ (antipode F G * x) = χ (antipode F G * x) • 1 := hχ _
  have e : rightHit χ (antipode F G * x) =
      antipode F G * rightHit (χ ∘ₗ LinearMap.mulLeft F (antipode F G)) x := by
    simp only [rightHit, LinearMap.comp_apply, Bialgebra.comul_mul,
      hg.antipode.comul_eq_tmul_self]
    generalize comul (R := F) x = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp
    | add p q hp hq => simp only [map_add, mul_add, hp, hq]
  calc _ = G * (antipode F G * rightHit (χ ∘ₗ LinearMap.mulLeft F (antipode F G)) x) := by
        rw [← mul_assoc, hg.mul_antipode_cancel, one_mul]
    _ = _ := by rw [← e, h]; simp

/-- The left hit of `χ (G⁻¹ ·)` for an ad-invariant left integral `χ`. -/
theorem leftHit_circleFunctional (hχ : IsLeftIntegral χ) (had : IsAdInvariant χ) (x : A) :
    leftHit (χ ∘ₗ LinearMap.mulLeft F (antipode F (balancedElement hv))) x =
      (χ ∘ₗ LinearMap.mulLeft F (antipode F (balancedElement hv))) x •
        antipode F (balancedElement hv) := by
  have hg := (isPivotalElement_balancedElement hv).isGroupLikeElem
  set G := balancedElement hv
  have h := hv.leftHit_eq hχ had (antipode F G * x)
  have e : leftHit χ (antipode F G * x) =
      antipode F G * leftHit (χ ∘ₗ LinearMap.mulLeft F (antipode F G)) x := by
    simp only [leftHit, LinearMap.comp_apply, Bialgebra.comul_mul,
      hg.antipode.comul_eq_tmul_self]
    generalize comul (R := F) x = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp
    | add p q hp hq => simp only [map_add, mul_add, hp, hq]
  calc _ = G * (antipode F G * leftHit (χ ∘ₗ LinearMap.mulLeft F (antipode F G)) x) := by
        rw [← mul_assoc, hg.mul_antipode_cancel, one_mul]
    _ = _ := by
      rw [← e, h, mul_smul_comm, ← mul_assoc, hg.mul_antipode_cancel, one_mul]
      rfl

end IsRibbonElement

end Canon

end
