import Canon.Other.Proofs.Lemmas.HopfAlgebra.AntipodeBijective

/-!
# The actions of the dual on a Hopf algebra

The two hit actions `f ⇀ h = ∑ h₁ f(h₂)` and `h ↼ f = ∑ f(h₁) h₂` of the dual of a Hopf algebra,
their compatibility with the coproduct, and identities of iterated coproducts in the dual.
-/

noncomputable section

open scoped TensorProduct
open Coalgebra HopfAlgebra

namespace Canon.DualHopf

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

/-- The hit from the left: `f ⇀ h = ∑ h₁ f(h₂)`. -/
def hitLeft : DualHopf k H →ₗ[k] H →ₗ[k] H :=
  LinearMap.mk₂ k (fun f h => TensorProduct.rid k H ((toDual f).lTensor H (comul h)))
    (fun f g h => by simp [LinearMap.lTensor_add]) (fun c f h => by simp [LinearMap.lTensor_smul])
    (fun f a b => by simp) (fun c f a => by simp)

/-- The hit from the right: `h ↼ f = ∑ f(h₁) h₂`. -/
def hitRight : DualHopf k H →ₗ[k] H →ₗ[k] H :=
  LinearMap.mk₂ k (fun f h => TensorProduct.lid k H ((toDual f).rTensor H (comul h)))
    (fun f g h => by simp [LinearMap.rTensor_add]) (fun c f h => by simp [LinearMap.rTensor_smul])
    (fun f a b => by simp) (fun c f a => by simp)

theorem hitLeft_apply (f : DualHopf k H) (h : H) :
    hitLeft f h = ∑ i ∈ (ℛ k h).index, toDual f ((ℛ k h).right i) • (ℛ k h).left i := by
  simp [hitLeft, ← (ℛ k h).eq, map_sum]

theorem hitRight_apply (f : DualHopf k H) (h : H) :
    hitRight f h = ∑ i ∈ (ℛ k h).index, toDual f ((ℛ k h).left i) • (ℛ k h).right i := by
  simp [hitRight, ← (ℛ k h).eq, map_sum]

/-- The first two of four summations may be exchanged with the last two, each depending only on
the one before it in the same pair. -/
theorem sum_sum_comm {M α γ : Type*} {β : α → Type*} {δ : γ → Type*} [AddCommMonoid M]
    (s : Finset α) (t : ∀ a, Finset (β a)) (u : Finset γ) (v : ∀ c, Finset (δ c))
    (F : ∀ a, β a → ∀ c, δ c → M) :
    ∑ a ∈ s, ∑ b ∈ t a, ∑ c ∈ u, ∑ d ∈ v c, F a b c d =
      ∑ c ∈ u, ∑ d ∈ v c, ∑ a ∈ s, ∑ b ∈ t a, F a b c d := by
  calc _ = ∑ p ∈ s.sigma t, ∑ q ∈ u.sigma v, F p.1 p.2 q.1 q.2 := by simp [Finset.sum_sigma]
    _ = _ := by rw [Finset.sum_comm]; simp [Finset.sum_sigma]

/-- Evaluating a linear map of three arguments on both forms of the threefold coproduct gives
the same sum. -/
theorem sum_coassoc {A M : Type*} [AddCommMonoid A] [Module k A] [Coalgebra k A] [AddCommMonoid M]
    [Module k M] (F : A ⊗[k] (A ⊗[k] A) →ₗ[k] M) (a : A) :
    ∑ i ∈ (ℛ k a).index, ∑ j ∈ (ℛ k ((ℛ k a).left i)).index,
        F ((ℛ k ((ℛ k a).left i)).left j ⊗ₜ
          ((ℛ k ((ℛ k a).left i)).right j ⊗ₜ (ℛ k a).right i)) =
      ∑ i ∈ (ℛ k a).index, ∑ j ∈ (ℛ k ((ℛ k a).right i)).index,
        F ((ℛ k a).left i ⊗ₜ
          ((ℛ k ((ℛ k a).right i)).left j ⊗ₜ (ℛ k ((ℛ k a).right i)).right j)) := by
  simpa [map_sum] using congrArg F (Coalgebra.sum_tmul_tmul_eq (ℛ k a)
    (fun i => ℛ k ((ℛ k a).left i)) (fun i => ℛ k ((ℛ k a).right i)))

@[simp]
theorem hitLeft_one (h : H) : hitLeft (1 : DualHopf k H) h = h := by
  have := congrArg (TensorProduct.rid k H) (sum_tmul_counit_eq (R := k) (ℛ k h))
  simpa [hitLeft_apply _ h, toDual_one, map_sum, -sum_tmul_counit_eq] using this

@[simp]
theorem hitRight_one (h : H) : hitRight (1 : DualHopf k H) h = h := by
  simpa [hitRight_apply _ h, toDual_one] using sum_counit_smul (R := k) (ℛ k h)

/-- The hit from the left is an action of the dual algebra. -/
theorem hitLeft_mul (f g : DualHopf k H) (h : H) :
    hitLeft (f * g) h = hitLeft f (hitLeft g h) := by
  rw [hitLeft_apply _ h, hitLeft_apply g h, map_sum]
  let F : H ⊗[k] (H ⊗[k] H) →ₗ[k] H :=
    (TensorProduct.rid k H).toLinearMap ∘ₗ
      (LinearMap.mul' k k ∘ₗ TensorProduct.map (toDual f) (toDual g)).lTensor H
  have e := sum_coassoc F h
  simp only [F, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.lTensor_tmul,
    TensorProduct.map_tmul, LinearMap.mul'_apply, TensorProduct.rid_tmul] at e
  simp only [map_smul]
  simp only [hitLeft_apply f _, toDual_mul f g (ℛ k _).eq, Finset.sum_smul,
    Finset.smul_sum, smul_smul]
  rw [← e]
  simp [mul_comm]

/-- The hit from the right is a right action of the dual algebra. -/
theorem hitRight_mul (f g : DualHopf k H) (h : H) :
    hitRight (f * g) h = hitRight g (hitRight f h) := by
  rw [hitRight_apply _ h, hitRight_apply f h, map_sum]
  let F : H ⊗[k] (H ⊗[k] H) →ₗ[k] H :=
    (TensorProduct.lid k H).toLinearMap ∘ₗ
      TensorProduct.map (toDual f)
        ((TensorProduct.lid k H).toLinearMap ∘ₗ (toDual g).rTensor H)
  have e := sum_coassoc F h
  simp only [F, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.rTensor_tmul,
    TensorProduct.map_tmul, TensorProduct.lid_tmul, smul_smul] at e
  simp only [map_smul]
  simp only [hitRight_apply g _, toDual_mul f g (ℛ k _).eq, Finset.sum_smul,
    Finset.smul_sum, smul_smul]
  exact e

/-- The two hit actions commute. -/
theorem hitLeft_hitRight (f g : DualHopf k H) (h : H) :
    hitLeft f (hitRight g h) = hitRight g (hitLeft f h) := by
  rw [hitRight_apply g h, hitLeft_apply f h, map_sum, map_sum]
  let F : H ⊗[k] (H ⊗[k] H) →ₗ[k] H :=
    (TensorProduct.lid k H).toLinearMap ∘ₗ
      TensorProduct.map (toDual g)
        ((TensorProduct.rid k H).toLinearMap ∘ₗ (toDual f).lTensor H)
  have e := sum_coassoc F h
  simp only [F, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.lTensor_tmul,
    TensorProduct.map_tmul, TensorProduct.lid_tmul, TensorProduct.rid_tmul, smul_smul] at e
  simp only [map_smul]
  simp only [hitLeft_apply f _, hitRight_apply g _,
    Finset.smul_sum, smul_smul]
  simp only [mul_comm] at e ⊢
  exact e.symm

/-- The coproduct of a hit from the left. -/
theorem comul_hitLeft (f : DualHopf k H) (h : H) :
    comul (R := k) (hitLeft f h) = (hitLeft f).lTensor H (comul h) := by
  rw [hitLeft_apply f h, map_sum]
  conv_rhs => rw [← (ℛ k h).eq]
  let F : H ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] H :=
    ((TensorProduct.rid k H).toLinearMap ∘ₗ (toDual f).lTensor H).lTensor H
  have e := sum_coassoc F h
  simp only [F, LinearMap.lTensor_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.rid_tmul, TensorProduct.tmul_smul] at e
  simp only [map_smul, map_sum, LinearMap.lTensor_tmul, hitLeft_apply f _,
    TensorProduct.tmul_sum, TensorProduct.tmul_smul]
  rw [← e]
  simp only [← Finset.smul_sum, (ℛ k _).eq]

/-- The coproduct of a hit from the right. -/
theorem comul_hitRight (f : DualHopf k H) (h : H) :
    comul (R := k) (hitRight f h) = (hitRight f).rTensor H (comul h) := by
  rw [hitRight_apply f h, map_sum]
  conv_rhs => rw [← (ℛ k h).eq]
  let F : H ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] H :=
    (TensorProduct.lid k (H ⊗[k] H)).toLinearMap ∘ₗ (toDual f).rTensor (H ⊗[k] H)
  have e := sum_coassoc F h
  simp only [F, LinearMap.rTensor_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.lid_tmul] at e
  simp only [map_smul, map_sum, LinearMap.rTensor_tmul, hitRight_apply f _,
    TensorProduct.sum_tmul]
  simp only [← TensorProduct.smul_tmul', e]
  simp only [← Finset.smul_sum, (ℛ k _).eq]

/-- A hit may be moved across the coproduct. -/
theorem map_hitLeft_comul (f : DualHopf k H) (h : H) :
    (hitLeft f).rTensor H (comul h) = (hitRight f).lTensor H (comul h) := by
  rw [← (ℛ k h).eq]
  let F : H ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] H :=
    ((TensorProduct.lid k H).toLinearMap ∘ₗ (toDual f).rTensor H).lTensor H
  have e := sum_coassoc F h
  simp only [F, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply,
    LinearEquiv.coe_coe, TensorProduct.lid_tmul, TensorProduct.tmul_smul] at e
  simp only [map_sum, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, hitLeft_apply f _,
    hitRight_apply f _, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  exact e

/-- The hit from the right of a product, as a composite. -/
theorem hitRight_mul_eq (f g : DualHopf k H) :
    hitRight (f * g) = hitRight g ∘ₗ hitRight f :=
  LinearMap.ext (hitRight_mul f g)

/-- In a map applied to a coproduct a hit from the left on the first leg is a hit from the right
on the second. -/
theorem map_comp_hitLeft {M N : Type*} [AddCommMonoid M] [Module k M] [AddCommMonoid N]
    [Module k N] (φ : H →ₗ[k] M) (ψ : H →ₗ[k] N) (f : DualHopf k H) (h : H) :
    TensorProduct.map (φ ∘ₗ hitLeft f) ψ (comul h) =
      TensorProduct.map φ (ψ ∘ₗ hitRight f) (comul h) := by
  rw [← LinearMap.map_comp_rTensor, ← LinearMap.map_comp_lTensor, LinearMap.comp_apply,
    LinearMap.comp_apply, map_hitLeft_comul]

/-- The two hit actions commute, as composites. -/
theorem hitLeft_comp_hitRight (f g : DualHopf k H) :
    hitLeft f ∘ₗ hitRight g = hitRight g ∘ₗ hitLeft f :=
  LinearMap.ext (hitLeft_hitRight f g)

variable [Module.Finite k H] [Module.Free k H]

/-- The threefold coproduct of a functional evaluates it on a product of three elements. -/
theorem sum_comul₃_apply (f : DualHopf k H) (a b c : H) :
    ∑ i ∈ (ℛ k f).index, ∑ j ∈ (ℛ k ((ℛ k f).right i)).index,
      toDual ((ℛ k f).left i) a *
        (toDual ((ℛ k ((ℛ k f).right i)).left j) b *
          toDual ((ℛ k ((ℛ k f).right i)).right j) c) = toDual f (a * (b * c)) := by
  simp_rw [← Finset.mul_sum, sum_comul_apply _ (ℛ k _).eq]

end Canon.DualHopf

namespace Canon.HopfAlgebra

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  {M : Type*} [AddCommMonoid M] [Module k M]

/-- In a twofold coproduct of each of the two legs of `Δa`, an inner pair `q₁ S⁻¹(p₂)` collapses. -/
theorem sum_inner_antipodeInv (F : A ⊗[k] (A ⊗[k] A) →ₗ[k] M) (a : A) :
    ∑ i ∈ (ℛ k a).index, ∑ j ∈ (ℛ k ((ℛ k a).left i)).index,
      ∑ l ∈ (ℛ k ((ℛ k a).right i)).index,
        F ((ℛ k ((ℛ k a).left i)).left j ⊗ₜ
          (((ℛ k ((ℛ k a).right i)).left l * antipodeInv k A ((ℛ k ((ℛ k a).left i)).right j)) ⊗ₜ
            (ℛ k ((ℛ k a).right i)).right l)) =
      ∑ i ∈ (ℛ k a).index, F ((ℛ k a).left i ⊗ₜ ((1 : A) ⊗ₜ (ℛ k a).right i)) := by
  -- `u ⊗ (v ⊗ w) ↦ ∑ u ⊗ (w₁ S⁻¹ v ⊗ w₂)`
  let K : A ⊗[k] (A ⊗[k] A) →ₗ[k] A ⊗[k] (A ⊗[k] A) :=
    ((LinearMap.mul' k A).rTensor A ∘ₗ (TensorProduct.assoc k A A A).symm.toLinearMap ∘ₗ
      (TensorProduct.leftComm k A A A).toLinearMap ∘ₗ
      TensorProduct.map (antipodeInv k A).toLinearMap comul).lTensor A
  have hK : ∀ u v w : A, F (K (u ⊗ₜ (v ⊗ₜ w))) = ∑ l ∈ (ℛ k w).index,
      F (u ⊗ₜ (((ℛ k w).left l * antipodeInv k A v) ⊗ₜ (ℛ k w).right l)) := fun u v w => by
    simp only [K, LinearMap.lTensor_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
      TensorProduct.map_tmul]
    rw [← (ℛ k w).eq]
    simp [TensorProduct.tmul_sum]
  simp only [← hK]
  refine (DualHopf.sum_coassoc (F ∘ₗ K) a).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  set r := (ℛ k a).right i with hr
  simp only [LinearMap.comp_apply, hK]
  let G : A ⊗[k] (A ⊗[k] A) →ₗ[k] M :=
    F ∘ₗ TensorProduct.mk k A (A ⊗[k] A) ((ℛ k a).left i) ∘ₗ
      (LinearMap.mul' k A ∘ₗ (antipodeInv k A).toLinearMap.lTensor A ∘ₗ
        (TensorProduct.comm k A A).toLinearMap).rTensor A ∘ₗ
      (TensorProduct.assoc k A A A).symm.toLinearMap
  have e := DualHopf.sum_coassoc G r
  simp only [G, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.assoc_symm_tmul,
    LinearMap.rTensor_tmul, TensorProduct.comm_tmul, LinearMap.lTensor_tmul, LinearMap.mul'_apply,
    TensorProduct.mk_apply] at e
  rw [← e]
  simp only [← map_sum, ← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul]
  simp only [sum_right_mul_antipodeInv_left (k := k), TensorProduct.smul_tmul,
    ← TensorProduct.tmul_sum, Coalgebra.sum_counit_smul]

/-- The coproducts of both legs of `Δa`, compared with the coproduct of the middle leg of the
threefold coproduct, with a constant between them. -/
theorem _root_.Canon.DualHopf.sum_comul_both {C : Type*} [AddCommMonoid C]
    [Module k C] [Coalgebra k C] (N : C ⊗[k] (C ⊗[k] (C ⊗[k] (C ⊗[k] C))) →ₗ[k] M) (c : C) (a : C) :
    ∑ i ∈ (ℛ k a).index, ∑ j ∈ (ℛ k ((ℛ k a).left i)).index,
      ∑ l ∈ (ℛ k ((ℛ k a).right i)).index,
        N ((ℛ k ((ℛ k a).left i)).left j ⊗ₜ ((ℛ k ((ℛ k a).left i)).right j ⊗ₜ (c ⊗ₜ
          ((ℛ k ((ℛ k a).right i)).left l ⊗ₜ (ℛ k ((ℛ k a).right i)).right l)))) =
      ∑ i ∈ (ℛ k a).index, ∑ j ∈ (ℛ k ((ℛ k a).right i)).index,
        ∑ l ∈ (ℛ k ((ℛ k ((ℛ k a).right i)).left j)).index,
          N ((ℛ k a).left i ⊗ₜ ((ℛ k ((ℛ k ((ℛ k a).right i)).left j)).left l ⊗ₜ (c ⊗ₜ
            ((ℛ k ((ℛ k ((ℛ k a).right i)).left j)).right l ⊗ₜ
              (ℛ k ((ℛ k a).right i)).right j)))) := by
  let K : C ⊗[k] (C ⊗[k] C) →ₗ[k] M :=
    N ∘ₗ ((TensorProduct.mk k C (C ⊗[k] C) c ∘ₗ comul).lTensor C).lTensor C
  have hK : ∀ u v w : C, K (u ⊗ₜ (v ⊗ₜ w)) = ∑ l ∈ (ℛ k w).index,
      N (u ⊗ₜ (v ⊗ₜ (c ⊗ₜ ((ℛ k w).left l ⊗ₜ (ℛ k w).right l)))) := fun u v w => by
    simp only [K, LinearMap.comp_apply, LinearMap.lTensor_tmul, TensorProduct.mk_apply]
    rw [← (ℛ k w).eq]
    simp [TensorProduct.tmul_sum]
  simp only [← hK]
  refine (DualHopf.sum_coassoc K a).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  let G : C ⊗[k] (C ⊗[k] C) →ₗ[k] M :=
    N ∘ₗ TensorProduct.mk k C _ ((ℛ k a).left i) ∘ₗ
      (TensorProduct.mk k C (C ⊗[k] C) c).lTensor C
  have e := DualHopf.sum_coassoc G ((ℛ k a).right i)
  simp only [G, LinearMap.comp_apply, LinearMap.lTensor_tmul, TensorProduct.mk_apply] at e
  simp only [hK, e]

end Canon.HopfAlgebra

end
