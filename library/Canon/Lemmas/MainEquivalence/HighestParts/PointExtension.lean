import Canon.Lemmas.MainEquivalence.HighestParts.FixedSimples

/-!
# Points of a monoid and of its group

Let `A` be the functions on a monoid that is the open part of a group where a character is not zero.
A point of the monoid where the character is not zero is a point of the group, and it is central in
the group if it is so in the monoid.

## Main results

* `SatakeTheory.MainEquivalence.exists_algHom_extension`
* `SatakeTheory.MainEquivalence.commute_extension`
-/

open HopfAlgebra WithConv

open scoped TensorProduct

noncomputable section

universe u

namespace SatakeTheory.MainEquivalence

variable {k A H : Type u} [Field k] [CommRing A] [Bialgebra k A] [CommRing H] [HopfAlgebra k H]
  {i : A →ₐc[k] H} {g : A} (hg : IsGroupLikeElem k g)
  (hloc : ∀ h : H, ∃ (n : ℕ) (a : A), i a = h * i g ^ n)

include hg hloc

/-- A point of the monoid where the character is not zero is a point of the group. -/
theorem exists_algHom_extension (hi : Function.Injective i) {p : A →ₐ[k] k} (hp : p g ≠ 0) :
    ∃ z : H →ₐ[k] k, ∀ a, z (i a) = p a := by
  let _ : Algebra A H := (i : A →ₐ[k] H).toRingHom.toAlgebra
  have : IsScalarTower k A H := .of_algebraMap_eq' (i : A →ₐ[k] H).comp_algebraMap.symm
  have : IsLocalization.Away g H := ⟨by
      rintro ⟨_, n, rfl⟩
      exact (map_pow i g n).symm ▸ (hg.map i).isUnit.pow n, fun x => by
      obtain ⟨n, a, ha⟩ := hloc x
      exact ⟨(a, ⟨g ^ n, n, rfl⟩), (congrArg (x * ·) (map_pow i g n)).trans ha.symm⟩,
    fun {a b} h => ⟨1, by rw [hi h]⟩⟩
  exact ⟨IsLocalization.liftAlgHom (M := Submonoid.powers g) (f := p) (by
    rintro ⟨_, n, rfl⟩
    exact (map_pow p g n).symm ▸ hp.isUnit.pow n), fun a => IsLocalization.lift_eq _ a⟩

/-- It is central in the group if it is central in the monoid. -/
theorem commute_extension {p : A →ₐ[k] k} {z : H →ₐ[k] k} (hz : ∀ a, z (i a) = p a)
    (hp : ∀ θ : A →ₗ[k] k, Commute (toConv p.toLinearMap) (toConv θ)) (θ : H →ₗ[k] k) :
    Commute (toConv z.toLinearMap) (toConv θ) := by
  refine WithConv.ofConv_injective (LinearMap.ext fun x => ?_)
  obtain ⟨n, a, ha⟩ := hloc x
  have hu : IsGroupLikeElem k (i g ^ n) := (hg.map i).pow
  obtain ⟨w, hw, hw'⟩ : ∃ w : H, i g ^ n * w = 1 ∧ IsGroupLikeElem k w :=
    ⟨antipode k (i g ^ n), hu.mul_antipode_cancel, hu.antipode⟩
  have hx : x = i a * w := by rw [ha, mul_assoc, hw, mul_one]
  let θ' : A →ₗ[k] k := θ ∘ₗ LinearMap.mulRight k w ∘ₗ (i : A →ₗ[k] H)
  have hc : Coalgebra.comul (R := k) x = TensorProduct.map (i : A →ₗ[k] H) (i : A →ₗ[k] H)
      (Coalgebra.comul (R := k) a) * w ⊗ₜ[k] w := by
    rw [hx, Bialgebra.comul_mul, hw'.comul_eq_tmul_self, CoalgHomClass.map_comp_comul_apply]
  have h₁ (s : A ⊗[k] A) : LinearMap.mul' k k (TensorProduct.map z.toLinearMap θ
      (TensorProduct.map (i : A →ₗ[k] H) (i : A →ₗ[k] H) s * w ⊗ₜ[k] w)) =
        z w * LinearMap.mul' k k (TensorProduct.map p.toLinearMap θ' s) := by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, add_mul, mul_add, hs, ht]
    | tmul s t =>
      simp [θ', hz]
      ring
  have h₂ (s : A ⊗[k] A) : LinearMap.mul' k k (TensorProduct.map θ z.toLinearMap
      (TensorProduct.map (i : A →ₗ[k] H) (i : A →ₗ[k] H) s * w ⊗ₜ[k] w)) =
        z w * LinearMap.mul' k k (TensorProduct.map θ' p.toLinearMap s) := by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, add_mul, mul_add, hs, ht]
    | tmul s t =>
      simp [θ', hz]
      ring
  have h := LinearMap.congr_fun (congrArg WithConv.ofConv (hp θ').eq) a
  refine (congrArg (fun t => LinearMap.mul' k k (TensorProduct.map z.toLinearMap θ t)) hc).trans
    ((h₁ _).trans (Eq.trans ?_ ((congrArg (fun t => LinearMap.mul' k k
      (TensorProduct.map θ z.toLinearMap t)) hc).trans (h₂ _)).symm))
  exact congrArg (z w * ·) h

end SatakeTheory.MainEquivalence

end
