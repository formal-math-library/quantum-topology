/-
Operators whose amplification vanishes on the range of an intertwiner.
-/
import Canon.Lemmas.VonNeumann.SpatialTensor.Commutation

/-!
# Amplifications that vanish on a range

Let `c : A → H ⊗ H'` turn operators of a star closed set `R` into amplifications. The operators
`b` with `(b ⊗ 1) c = 0` live on the range of a projection that commutes with `R` and whose
amplification kills the range of `c`. So there are none if there is no such projection.

## Main results

* `VonNeumannAlgebra.HilbertTensor.eq_zero_of_leftAmp_comp`: the statement.
-/

universe u

open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra.HilbertTensor

variable {A H H' : Type u} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

/-- **No amplification vanishes on the range.** -/
theorem eq_zero_of_leftAmp_comp {R : Set (H →L[ℂ] H)} (hR : ∀ a ∈ R, star a ∈ R)
    (c : A →L[ℂ] HilbertTensor H H')
    (hop : ∀ a ∈ R, ∃ g : A →L[ℂ] A, c ∘L g = leftAmp a ∘L c)
    (hzero : ∀ q : H →L[ℂ] H, (∀ a ∈ R, Commute q a) → leftAmp q ∘L c = 0 → q = 0)
    {b : H →L[ℂ] H} (hb : leftAmp b ∘L c = 0) : b = 0 := by
  let W := (Submodule.span ℂ
    {v : H | ∃ (b : H →L[ℂ] H) (u : H), leftAmp b ∘L c = 0 ∧ star b u = v}).topologicalClosure
  have : CompleteSpace W := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hsub : ∀ (b : H →L[ℂ] H) (u : H), leftAmp b ∘L c = 0 → star b u ∈ W := fun b u h =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨b, u, h, rfl⟩)
  have hinv : ∀ a ∈ R, ∀ w ∈ W, a w ∈ W := by
    intro a ha w hw
    refine Submodule.topologicalClosure_minimal _ (t := W.comap a.toLinearMap)
      (Submodule.span_le.2 ?_) ((Submodule.isClosed_topologicalClosure _).preimage a.continuous) hw
    rintro _ ⟨b, u, hb, rfl⟩
    obtain ⟨g, hg⟩ := hop _ (hR a ha)
    have h : leftAmp (b * star a) ∘L c = 0 := by
      rw [show (leftAmp (b * star a) : HilbertTensor H H' →L[ℂ] _) = leftAmp b ∘L leftAmp (star a)
        from HilbertTensor.ext fun x y => by simp, ContinuousLinearMap.comp_assoc, ← hg,
        ← ContinuousLinearMap.comp_assoc, hb, ContinuousLinearMap.zero_comp]
    have h' := hsub _ u h
    rw [star_mul, star_star] at h'
    exact h'
  have hq : W.starProjection = 0 := by
    refine hzero _ (fun a ha => ?_) ?_
    · refine ContinuousLinearMap.ext fun v => ?_
      show W.starProjection (a v) = a (W.starProjection v)
      refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
        (hinv a ha _ (Submodule.starProjection_apply_mem _ _)) fun w hw => ?_)
      rw [← map_sub, ← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.star_eq_adjoint]
      exact W.starProjection_inner_eq_zero v _ (hinv _ (hR a ha) w hw)
    · refine ContinuousLinearMap.ext fun g => ?_
      refine ext_inner_right ℂ fun z => ?_
      rw [zero_apply, inner_zero_left]
      refine DFunLike.congr_fun (HilbertTensor.ext (f := innerSL ℂ
        ((leftAmp W.starProjection ∘L c) g)) (g := 0) fun x y => ?_) z
      show ⟪leftAmp W.starProjection (c g), tensorVector x y⟫_ℂ = 0
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        leftAmp_eq_map, star_map, star_one, map_tensorVector, one_apply_eq_self,
        (isSelfAdjoint_starProjection W).star_eq]
      refine Submodule.topologicalClosure_minimal _
        (t := LinearMap.ker ((innerSL ℂ (c g)) ∘L (tensorCLM (H := H) (K := H')).flip y).toLinearMap)
        (Submodule.span_le.2 ?_) (ContinuousLinearMap.isClosed_ker _)
        (Submodule.starProjection_apply_mem W x)
      rintro _ ⟨b, u, hb, rfl⟩
      show ⟪c g, tensorVector (star b u) y⟫_ℂ = 0
      have h := DFunLike.congr_fun hb g
      rw [show tensorVector (star b u) y = star (leftAmp b : HilbertTensor H H' →L[ℂ] _)
          (tensorVector u y) by rw [leftAmp_eq_map, star_map, star_one, map_tensorVector,
            one_apply_eq_self],
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      rw [show leftAmp b (c g) = 0 from h, inner_zero_left]
  have hb' : star b = 0 := ContinuousLinearMap.ext fun u => by
    rw [← Submodule.starProjection_eq_self_iff.2 (hsub b u hb), hq]
    rfl
  rw [← star_star b, hb', star_zero]

end VonNeumannAlgebra.HilbertTensor
