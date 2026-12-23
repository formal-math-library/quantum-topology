import Canon.LanglandsStatement.StackLine.Tensor
import Canon.Lemmas.LanglandsSpectral.HK.Segal.RatioMaps

/-!
# The product of a line with a ratio

When the maps between two lines on a prestack in groupoids are identified with the elements of a
third, naturally, the third is their ratio: its product with the first is the second.

## Main results

* `SatakeTheory.HeckeAssembly.exists_tensorIso_of_ratio`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry LanglandsStatement
open scoped TensorProduct

namespace SatakeTheory.HeckeAssembly

/-- The product of an invertible module with the maps to another is the other. -/
theorem exists_tensorEquiv_of_ratio {R : Type u} [CommRing R] {M M' N : Type u} [AddCommGroup M]
    [Module R M] [AddCommGroup M'] [Module R M'] [AddCommGroup N] [Module R N]
    [Module.Invertible R M] [Module.Invertible R M'] [Module.Invertible R N]
    (θ : (M →ₗ[R] M') →ₗ[R] N) (hθ : Submodule.span R (Set.range θ) = ⊤) :
    ∃ e : M ⊗[R] N ≃ₗ[R] M', ∀ x u, e (x ⊗ₜ θ u) = u x := by
  have := LanglandsSpectral.invertible_linearMap (R := R) (M := M) (M' := M')
  let t := LinearEquiv.ofBijective θ
    (LanglandsSpectral.bijective_of_span_range Function.bijective_id θ hθ)
  let f : M ⊗[R] N →ₗ[R] M' :=
    TensorProduct.lift ((LinearMap.lcomp R M' t.symm.toLinearMap).comp
      (LinearMap.applyₗ (R := R) (M := M) (M₂ := M')))
  have hf (x u) : f (x ⊗ₜ θ u) = u x := by
    change t.symm (t u) x = u x
    rw [t.symm_apply_apply]
  have hs : Submodule.span R (Set.range f) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun y => ?_
    obtain ⟨n, ξ, e, he⟩ := LanglandsSpectral.exists_sum_dual_eq_one R M
    have hy : y = ∑ i, f (e i ⊗ₜ θ ((ξ i).smulRight y)) := by
      simp only [hf, LinearMap.smulRight_apply, ← Finset.sum_smul, he, one_smul]
    rw [hy]
    exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨_, rfl⟩
  exact ⟨LinearEquiv.ofBijective f
    (LanglandsSpectral.bijective_of_span_range Function.bijective_id f hs), hf⟩

variable {k : Type u} [CommRing k] {Y : ClassicalPrestack k} {L L' N : StackLine Y}

/-- **The product of a line with its ratio to another is the other.** -/
theorem exists_tensorIso_of_ratio
    (θ : ∀ a, (L.module a →ₗ[Y.p.obj a] L'.module a) →ₗ[Y.p.obj a] N.module a)
    (hθ : ∀ a, Submodule.span (Y.p.obj a) (Set.range (θ a)) = ⊤)
    (hn : ∀ {a b : Y.obj} (f : a ⟶ b) (u : L.module a →ₗ[Y.p.obj a] L'.module a)
      (v : L.module b →ₗ[Y.p.obj b] L'.module b), (∀ x, v (L.map f x) = L'.map f (u x)) →
        N.map f (θ a u) = θ b v) :
    ∃ φ : StackLine.Iso (L.tensor N) L', ∀ a x u, φ.app a (x ⊗ₜ θ a u) = u x := by
  choose e he using fun a => exists_tensorEquiv_of_ratio (θ a) (hθ a)
  have key {a b : Y.obj} (f : a ⟶ b) (z : L.module a ⊗[Y.p.obj a] N.module a) :
      e b (semilinearTensor (σ := (Y.p.map f).hom.toRingHom) (L.map f) (L.map_smul f) (N.map f)
        (N.map_smul f) z) = L'.map f (e a z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul x y =>
      have := LanglandsSpectral.invertible_linearMap (R := Y.p.obj a) (M := L.module a)
        (M' := L'.module a)
      obtain ⟨u, rfl⟩ := (LanglandsSpectral.bijective_of_span_range Function.bijective_id _
        (hθ a)).2 y
      obtain ⟨v, hv, -⟩ := existsUnique_transfer (σ := (Y.p.map f).hom.toRingHom)
        (φ := { L.map f with map_smul' := L.map_smul f }) (L.span_range_map f)
        { L'.map f with map_smul' := L'.map_smul f } u
      rw [semilinearTensor_tmul, hn f u v hv, he, he]
      exact hv x
  exact ⟨⟨e, key⟩, he⟩

end SatakeTheory.HeckeAssembly

end
