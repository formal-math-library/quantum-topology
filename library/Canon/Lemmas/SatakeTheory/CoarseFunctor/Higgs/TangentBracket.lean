import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.JordanParts
import Canon.Lemmas.ClassicalLanglands.SquareRoot.TangentConvolution

/-!
# Brackets of tangent vectors over a larger field

The tangent vectors of a group with values in a field `K` over `k` are the Lie algebra of the group
over `K`.  The translates by a `K`-point of the tangent vectors of a closed subgroup are a Lie
subalgebra.

## Main definitions

* `HopfAlgebra.extensionTangent`: the Lie algebra over `K` as tangent vectors.
* `HopfAlgebra.translatedLie`: the Lie subalgebra of a translate of a closed subgroup.
-/

noncomputable section

universe u

open CurveTorsor TensorProduct WithConv

namespace HopfAlgebra

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] (K : Type u) [Field K]
  [Algebra k K]

variable (k H) in
/-- The Lie algebra of a group over a larger field `K` consists of the tangent vectors with values
in `K`. -/
def extensionTangent : PointDerivation K (K ⊗[k] H) ≃ₗ[K] tangentSpace k H K where
  toFun ξ := ⟨(restrict (toConv (PointDerivation.toForm K _ ξ))).ofConv, fun a b ↦ by
    rw [restrict_apply, restrict_apply, restrict_apply,
      show (1 : K) ⊗ₜ[k] (a * b) = (1 ⊗ₜ a) * (1 ⊗ₜ b) by simp]
    refine (PointDerivation.toForm_mul ξ _ _).trans ?_
    simp [counit_tmul, Algebra.algebraMap_eq_smul_one]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := tangentDerivation K v
  left_inv ξ := lie_ext fun a ↦ by simp [tangentDerivation]
  right_inv v := Subtype.ext (LinearMap.ext fun a ↦ by simp [tangentDerivation])

variable {K}

/-- The bracket over `K` is the commutator of the tangent vectors in the convolution algebra. -/
theorem toConv_extensionTangent_lie (ξ η : PointDerivation K (K ⊗[k] H)) :
    toConv (extensionTangent k H K ⁅ξ, η⁆ : H →ₗ[k] K) =
      toConv (extensionTangent k H K ξ : H →ₗ[k] K) *
          toConv (extensionTangent k H K η : H →ₗ[k] K) -
        toConv (extensionTangent k H K η : H →ₗ[k] K) *
          toConv (extensionTangent k H K ξ : H →ₗ[k] K) := by
  have h (ξ : PointDerivation K (K ⊗[k] H)) : toConv (extensionTangent k H K ξ : H →ₗ[k] K) =
    restrict (toConv (PointDerivation.toForm K _ ξ)) := rfl
  rw [h ξ, h η, ← restrict_mul, ← restrict_mul]
  rfl

variable {H' : Type u} [CommRing H'] [HopfAlgebra k H'] (π : H →ₐc[k] H')

/-- The Lie algebra over `K` of the translate by `g` of the closed subgroup `Spec H'`. -/
def translatedLie (g : Points k H K) : LieSubalgebra K (PointDerivation K (K ⊗[k] H)) where
  carrier := {ξ | ∃ (w : tangentSpace k H K) (v : tangentSpace k H' K),
    (∀ a, w.1 a = v.1 (π a)) ∧ extensionTangent k H K ξ = tangentAdjoint g w}
  zero_mem' := ⟨0, 0, fun _ ↦ rfl, by rw [map_zero, map_zero]⟩
  add_mem' := fun ⟨w, v, h, h'⟩ ⟨w₁, v₁, h₁, h₁'⟩ ↦ ⟨w + w₁, v + v₁,
    fun a ↦ congrArg₂ (· + ·) (h a) (h₁ a), by rw [map_add, map_add, h', h₁']⟩
  smul_mem' := fun c _ ⟨w, v, h, h'⟩ ↦ ⟨c • w, c • v, fun a ↦ congrArg (c * ·) (h a),
    by rw [map_smul, map_smul, h']⟩
  lie_mem' := by
    rintro ξ η ⟨w, v, h, h'⟩ ⟨w₁, v₁, h₁, h₁'⟩
    refine ⟨extensionTangent k H K
        ⁅(extensionTangent k H K).symm w, (extensionTangent k H K).symm w₁⁆,
      extensionTangent k H' K
        ⁅(extensionTangent k H' K).symm v, (extensionTangent k H' K).symm v₁⁆, fun a ↦ ?_, ?_⟩
    · have e := congrArg (fun φ ↦ φ.ofConv a) (toConv_extensionTangent_lie
        ((extensionTangent k H K).symm w) ((extensionTangent k H K).symm w₁))
      have e' := congrArg (fun φ ↦ φ.ofConv (π a)) (toConv_extensionTangent_lie
        ((extensionTangent k H' K).symm v) ((extensionTangent k H' K).symm v₁))
      simp only [LinearEquiv.apply_symm_apply, ofConv_sub, LinearMap.sub_apply] at e e'
      rw [show (w : H →ₗ[k] K) = v.1 ∘ₗ π.toCoalgHom.toLinearMap from LinearMap.ext h,
        show (w₁ : H →ₗ[k] K) = v₁.1 ∘ₗ π.toCoalgHom.toLinearMap from LinearMap.ext h₁] at e
      refine e.trans (Eq.trans ?_ e'.symm)
      exact congrArg₂ (· - ·) (LinearMap.congr_fun (LinearMap.convMul_comp_coalgHom_distrib
        (toConv v.1) (toConv v₁.1) π.toCoalgHom) a).symm
        (LinearMap.congr_fun (LinearMap.convMul_comp_coalgHom_distrib
          (toConv v₁.1) (toConv v.1) π.toCoalgHom) a).symm
    · have hG : g.toConvForm * g⁻¹.toConvForm = 1 := by
        rw [← Points.toConvForm_mul, mul_inv_cancel, Points.toConvForm_one]
      have key (A B : WithConv (H →ₗ[k] K)) (h : A * g.toConvForm = B * g.toConvForm) : A = B := by
        rw [← mul_one A, ← hG, ← mul_assoc, h, mul_assoc, hG, mul_one]
      refine Subtype.ext (toConv_injective (key _ _ ?_))
      rw [toConv_extensionTangent_lie, h', h₁', toConv_tangentAdjoint_mul,
        toConv_extensionTangent_lie, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
        sub_mul, mul_sub, mul_assoc, mul_assoc, toConv_tangentAdjoint_mul,
        toConv_tangentAdjoint_mul, ← mul_assoc, ← mul_assoc, toConv_tangentAdjoint_mul,
        toConv_tangentAdjoint_mul, mul_assoc, mul_assoc]

variable {π}

/-- A tangent vector that kills the ideal of a closed subgroup is one of the subgroup. -/
theorem exists_tangentSpace_apply (hπ : Function.Surjective π) {w : tangentSpace k H K}
    (hw : ∀ a, π a = 0 → w.1 a = 0) : ∃ v : tangentSpace k H' K, ∀ a, w.1 a = v.1 (π a) := by
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective
    π.toCoalgHom.toLinearMap (LinearMap.range_eq_top.2 hπ)
  replace hs (a : H') : π (s a) = a := LinearMap.congr_fun hs a
  have h {a b : H} (hab : π a = π b) : w.1 a = w.1 b :=
    sub_eq_zero.1 ((map_sub w.1 a b).symm.trans (hw _ (by rw [map_sub, hab, sub_self])))
  have hc (a : H') : Coalgebra.counit (R := k) (s a) = Coalgebra.counit (R := k) a :=
    (CoalgHomClass.counit_comp_apply π (s a)).symm.trans (by rw [hs])
  refine ⟨⟨w.1 ∘ₗ s, fun a b ↦ ?_⟩, fun a ↦ h (hs _).symm⟩
  rw [LinearMap.comp_apply, h (b := s a * s b) (by rw [hs, map_mul, hs, hs]), w.2 (s a) (s b), hc,
    hc]
  rfl

/-- The dimension over `K` of the Lie algebra of a translate is at least that of the Lie algebra of
the subgroup. -/
theorem finrank_le_finrank_translatedLie [Algebra.FiniteType k H] (hπ : Function.Surjective π)
    (g : Points k H K) {s : Submodule k (PointDerivation k H)}
    (hs : ∀ ξ ∈ s, ∀ a, π a = 0 → PointDerivation.toForm k H ξ a = 0) :
    Module.finrank k s ≤ Module.finrank K (translatedLie π g) := by
  have hinj : Function.Injective (tangentAdjoint g) := fun v w h ↦ by
    have h1 := congrArg (tangentAdjoint g⁻¹) h
    rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← tangentAdjoint_mul, inv_mul_cancel,
      tangentAdjoint_one] at h1
  let T : PointDerivation K (K ⊗[k] H) →ₗ[K] PointDerivation K (K ⊗[k] H) :=
    (extensionTangent k H K).symm.toLinearMap ∘ₗ tangentAdjoint g ∘ₗ
      (extensionTangent k H K).toLinearMap
  have hT : LinearMap.ker T = ⊥ := LinearMap.ker_eq_bot.2
    ((extensionTangent k H K).symm.injective.comp (hinj.comp (extensionTangent k H K).injective))
  let b := Module.finBasis k s
  have hmem (i) : T (extend K (b i : PointDerivation k H)) ∈ translatedLie π g := by
    obtain ⟨v, hv⟩ := exists_tangentSpace_apply (w := extensionTangent k H K
      (extend K (b i : PointDerivation k H))) hπ fun a ha ↦ (toForm_extend K _ a).trans
        (by rw [hs _ (b i).2 a ha, map_zero])
    exact ⟨_, v, hv, (extensionTangent k H K).apply_symm_apply _⟩
  have hli : LinearIndependent K fun i ↦ (⟨_, hmem i⟩ : translatedLie π g) :=
    .of_comp (translatedLie π g).toSubmodule.subtype
      ((linearIndependent_extend K (b.linearIndependent.map' _ s.ker_subtype)).map' T hT)
  simpa using hli.fintype_card_le_finrank

end HopfAlgebra
