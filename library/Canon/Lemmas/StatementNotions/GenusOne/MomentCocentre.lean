import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# The quotient by a moment map is a twisted cocentre

Let the moment map `m : H → B` of a Hopf algebra be the convolution product of two commuting maps,
`l` and `r`, and let `π` identify a quotient of `B` by a left ideal with `F` in such a way that `r`
becomes an action of `H` by `θ` on the left. Then the quotient of `F` by the elements that come from
the kernel of the counit is the cocentre of `F` twisted by `θ`.

## Main result

* `StatementNotions.GenusOne.map_span_counit`
-/

open Coalgebra HopfAlgebra WithConv

namespace StatementNotions.GenusOne

/-- **The quotient by a moment map is a twisted cocentre.** -/
theorem map_span_counit {k H F B : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] [Ring F]
    [Algebra k F] [Ring B] [Algebra k B] {l : F →ₐ[k] B} {r m : H →ₐ[k] B} (j : H →ₐ[k] F)
    (hm : toConv m.toLinearMap = toConv (l.comp j).toLinearMap * toConv r.toLinearMap)
    (hlr : ∀ f u, Commute (l f) (r u)) {π : B →ₗ[k] F} (hπl : ∀ f, π (l f) = f)
    (hπ : ∀ b c, π (b * c) = π (l (π b) * c)) {θ : H →ₐ[k] F}
    (hθ : ∀ u, π (r u) = θ (antipode k u)) (hS : Function.Surjective (antipode k (A := H))) :
    ((Ideal.span (m '' {u | counit (R := k) u = 0})).restrictScalars k).map π =
      Submodule.span k {x | ∃ f u, θ u * f - f * j u = x} := by
  have hrl (f : F) (u : H) : π (l f * r u) = θ (antipode k u) * f := by
    rw [(hlr f u).eq, hπ, hθ, ← map_mul, hπl]
  have happ {f g : WithConv (H →ₗ[k] B)} (h : f = g) (u : H) : f u = g u := by rw [h]
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun b hb => ?_) (Submodule.span_le.2 ?_)
  · suffices h : ∀ c, π (c * b) ∈ Submodule.span k {x | ∃ f u, θ u * f - f * j u = x} by
      simpa using h 1
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨u, hu, rfl⟩ := hb
      intro c
      have h₁ : m u = ∑ i ∈ (ℛ k u).index, l (j ((ℛ k u).left i)) * r ((ℛ k u).right i) :=
        (happ hm u).trans ((ℛ k u).convMul_apply _ _)
      have h₂ : ∑ i ∈ (ℛ k u).index,
          π c * j ((ℛ k u).left i) * j (antipode k ((ℛ k u).right i)) = 0 := by
        simp_rw [mul_assoc, ← Finset.mul_sum, ← map_mul, ← map_sum]
        rw [sum_mul_antipode_eq_algebraMap_counit, hu, map_zero, map_zero, mul_zero]
      rw [hπ, h₁, Finset.mul_sum, map_sum, ← sub_zero (∑ i ∈ _, _), ← h₂, ← Finset.sum_sub_distrib]
      refine sum_mem fun i _ => Submodule.subset_span
        ⟨π c * j ((ℛ k u).left i), antipode k ((ℛ k u).right i), ?_⟩
      rw [← mul_assoc (l _), ← map_mul l, hrl]
    | zero => simp
    | add b b' _ _ h h' => exact fun c => by rw [mul_add, map_add]; exact add_mem (h c) (h' c)
    | smul a b _ h => exact fun c => by rw [smul_eq_mul, ← mul_assoc]; exact h _
  · rintro - ⟨f, u, rfl⟩
    obtain ⟨v, rfl⟩ := hS u
    refine ⟨l f * (r v - l (j (antipode k v))), Ideal.mul_mem_left _ _ ?_, ?_⟩
    · let s : WithConv (H →ₗ[k] B) := toConv ((l.comp j).toLinearMap ∘ₗ antipode k)
      have hs : s * toConv (l.comp j).toLinearMap = 1 := by
        have h := LinearMap.algHom_comp_convMul_distrib (l.comp j) (toConv (antipode k))
          (toConv LinearMap.id)
        rw [LinearMap.antipode_mul_id] at h
        refine WithConv.ofConv_injective (h.symm.trans ?_)
        ext
        simp
      have h₁ := (happ (show toConv r.toLinearMap = s * toConv m.toLinearMap by
        rw [hm, ← mul_assoc, hs, one_mul]) v).trans ((ℛ k v).convMul_apply _ _)
      have h₂ := (happ (mul_one s).symm v).trans ((ℛ k v).convMul_apply _ _)
      change toConv r.toLinearMap v - s v ∈ _
      rw [h₁, h₂, ← Finset.sum_sub_distrib]
      refine sum_mem fun i _ => ?_
      rw [← mul_sub]
      exact Ideal.mul_mem_left _ _ <| Ideal.subset_span
        ⟨(ℛ k v).right i - algebraMap k H (counit ((ℛ k v).right i)), by simp, by simp⟩
    · rw [mul_sub, map_sub, hrl, ← map_mul, hπl]

end StatementNotions.GenusOne
