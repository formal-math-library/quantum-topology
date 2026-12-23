import Canon.Lemmas.MainEquivalence.Levi.EulerForm
import Canon.Lemmas.MainEquivalence.Levi.Extension

/-!
# The Euler derivation of a torsor

Let a one-parameter group `l` of automorphisms act on an affine group over a field. The Euler
derivation of the group, which multiplies functions by their degrees, extends to every torsor of the
group over an affine scheme: the functions on the torsor have a derivation that is compatible with
the Euler derivation of the group.

## Main results

* `SatakeTheory.Parabolic.exists_derivation`
-/

noncomputable section

universe u

open TensorProduct Coalgebra HopfAlgebra PositiveGradedBialgebra WithConv

namespace SatakeTheory.Parabolic

variable {k K X B : Type u} [Field k] [CommRing K] [HopfAlgebra k K] [AddCommGroup X]
  (T : CharacterAction k K X) (l : X →+ ℤ) [CommRing B] [Algebra k B]

/-- **The Euler derivation of a torsor.** -/
theorem exists_derivation [Algebra.FiniteType k K] (E : AffineTorsor k K B) :
    ∃ (e : Derivation k E.A E.A) (φ : K →ₗ[k] E.A),
      e.toLinearMap = E.coaction.conv LinearMap.id (φ ∘ₗ eulerForm T l) ∧
        ∀ a, E.coaction.coact (e a) = e.toLinearMap.rTensor K (E.coaction.coact a) +
          (euler T l).lTensor E.A (E.coaction.coact a) := by
  have := finite_range_eulerForm T l
  obtain ⟨φ, hφ1, hφ⟩ := E.exists_linearMap_of_isStable (isStable_eulerForm T l)
    (Submodule.mem_sup_left (Submodule.mem_span_singleton_self 1))
  let θ := eulerForm T l
  let P := E.coaction
  let e := P.conv LinearMap.id (φ ∘ₗ θ)
  have key (z w : E.A ⊗[k] K) :
      LinearMap.mul' k E.A (TensorProduct.map LinearMap.id (φ ∘ₗ θ) (z * w)) =
        TensorProduct.rid k E.A (counit.lTensor E.A z) *
            LinearMap.mul' k E.A (TensorProduct.map LinearMap.id (φ ∘ₗ θ) w) +
          TensorProduct.rid k E.A (counit.lTensor E.A w) *
            LinearMap.mul' k E.A (TensorProduct.map LinearMap.id (φ ∘ₗ θ) z) := by
    induction z with
    | zero => simp
    | add z z' hz hz' => simp only [add_mul, map_add, hz, hz', mul_add]; ring
    | tmul x y =>
    induction w with
    | zero => simp
    | add w w' hw hw' => simp only [add_mul, map_add, hw, hw', mul_add]; ring
    | tmul x' y' =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply,
        LinearMap.lTensor_tmul, TensorProduct.rid_tmul, LinearMap.id_apply, LinearMap.comp_apply,
        θ, eulerForm_mul, map_add, map_smul, mul_add, mul_smul_comm, smul_mul_assoc]
      congr 2 <;> ring
  have hc (a : E.A) : TensorProduct.rid k E.A (counit.lTensor E.A (P.coact a)) = a :=
    LinearMap.congr_fun P.coact_counit a
  refine ⟨Derivation.mk' e fun a b ↦ ?_, φ, rfl, fun a ↦ ?_⟩
  · have h := key (P.coact a) (P.coact b)
    rw [hc, hc, ← E.isAlgebraCoaction.coact_mul] at h
    exact h
  · let i : E.A →ₐ[k] E.A ⊗[k] K := Algebra.TensorProduct.includeLeft
    let j : K →ₐ[k] E.A ⊗[k] K := Algebra.TensorProduct.includeRight
    let ρ := E.isAlgebraCoaction.algHom
    have hρ : ρ.toLinearMap = P.conv (i.toLinearMap ∘ₗ LinearMap.id)
        (j.toLinearMap ∘ₗ LinearMap.id) := by
      rw [P.conv_includeLeft_includeRight, TensorProduct.map_id]
      rfl
    have hr (v : K →ₗ[k] K ⊗[k] K) : toConv (j.toLinearMap ∘ₗ LinearMap.id) *
        toConv (φ.rTensor K ∘ₗ v) = toConv (φ.rTensor K ∘ₗ (toConv
          (Algebra.TensorProduct.includeRight : K →ₐ[k] K ⊗[k] K).toLinearMap *
            toConv v).ofConv) := by
      refine WithConv.ext (LinearMap.ext fun x ↦ ?_)
      show LinearMap.mul' k _ (TensorProduct.map _ _ (comul x)) =
        φ.rTensor K (LinearMap.mul' k _ (TensorProduct.map _ v (comul x)))
      induction comul (R := k) x with
      | zero => simp
      | add y y' h h' => simp only [map_add, h, h']
      | tmul y z =>
      simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.comp_apply]
      induction v z with
      | zero => simp
      | add w w' h h' => simp only [map_add, mul_add, h, h']
      | tmul w w' => simp [j]
    have h : toConv (j.toLinearMap ∘ₗ LinearMap.id) * toConv (ρ.toLinearMap ∘ₗ φ ∘ₗ θ) =
        toConv ((φ ∘ₗ θ).rTensor K ∘ₗ comul + j.toLinearMap ∘ₗ euler T l) := by
      have h0 : ρ.toLinearMap ∘ₗ φ ∘ₗ θ = φ.rTensor K ∘ₗ comul ∘ₗ θ := LinearMap.ext fun x ↦
        hφ _ (Submodule.mem_sup_right ⟨x, rfl⟩)
      rw [h0, hr, includeRight_mul_comul_eulerForm, ofConv_toConv, LinearMap.comp_add,
        ← LinearMap.comp_assoc, ← LinearMap.rTensor_comp]
      congr 2
      exact LinearMap.ext fun x ↦ by simp [j, hφ1]
    have h' : (φ ∘ₗ θ).rTensor K ∘ₗ comul = (toConv (i.toLinearMap ∘ₗ φ ∘ₗ θ) *
        toConv (j.toLinearMap ∘ₗ LinearMap.id)).ofConv :=
      ((RightComodule.self k K).conv_includeLeft_includeRight (φ ∘ₗ θ) LinearMap.id).symm
    suffices hs : ρ.toLinearMap ∘ₗ e = e.rTensor K ∘ₗ P.coact + (euler T l).lTensor E.A ∘ₗ P.coact
      from LinearMap.congr_fun hs a
    rw [P.comp_conv, LinearMap.comp_id]
    nth_rw 1 [hρ]
    rw [P.conv_conv, h, ofConv_toConv, P.conv_add, h', ← P.conv_conv,
      P.conv_includeLeft_includeRight, ← P.comp_conv, P.conv_includeLeft_includeRight]
    rfl

end SatakeTheory.Parabolic

end
