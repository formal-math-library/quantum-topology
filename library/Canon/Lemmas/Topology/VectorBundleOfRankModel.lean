/-
Every vector bundle of finite rank is one with a standard model fibre.
-/
import Canon.Lemmas.Topology.VectorBundleOfTrivialization
import Canon.Topology.VectorBundle.IsomorphismClass

/-!
# Vector bundles with a standard model fibre

A real or complex vector bundle with model fibre `F` of dimension `n` is isomorphic to one with
model fibre `𝕜ⁿ`.

## Main result

* `Bundle.exists_vectorBundleOfRank_iso`.
-/

open Module Topology

namespace Bundle

/-- **A vector bundle with a model fibre of dimension `n` is isomorphic to a bundle of rank `n`**,
with the same fibres. -/
theorem exists_vectorBundleOfRank_iso {𝕜 : Type} [RCLike 𝕜] {B : Type*} [TopologicalSpace B]
    {F : Type} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {V : B → Type} [∀ b, AddCommGroup (V b)]
    [∀ b, Module 𝕜 (V b)] [∀ b, TopologicalSpace (V b)] [TopologicalSpace (TotalSpace F V)]
    [FiberBundle F V] [VectorBundle 𝕜 F V] {n : ℕ} (hF : finrank 𝕜 F = n)
    [FiniteDimensional 𝕜 F] :
    ∃ (ξ : VectorBundleOfRank 𝕜 B n) (h : ∀ b, V b ≃ₗ[𝕜] ξ.E b),
      Continuous fun p : TotalSpace F V =>
        TotalSpace.mk' (EuclideanSpace 𝕜 (Fin n)) p.proj (h p.proj p.2) := by
  let G := EuclideanSpace 𝕜 (Fin n)
  let L : F ≃L[𝕜] G := ContinuousLinearEquiv.ofFinrankEq (by rw [hF, finrank_euclideanSpace_fin])
  let c : TotalSpace G V ≃ TotalSpace F V :=
    ⟨fun p => ⟨p.1, p.2⟩, fun p => ⟨p.1, p.2⟩, fun _ => rfl, fun _ => rfl⟩
  let _ : TopologicalSpace (TotalSpace G V) := .induced c inferInstance
  let h : TotalSpace G V ≃ₜ TotalSpace F V := c.toHomeomorphOfIsInducing ⟨rfl⟩
  obtain ⟨_, _⟩ := exists_vectorBundle_of_trivialization (𝕜 := 𝕜) (F := G) (E := V)
    (fun b => h.isInducing.of_comp_iff.1 (FiberBundle.totalSpaceMk_isInducing F V b)) fun b =>
      ⟨((trivializationAt F V b).compHomeomorph h).transFiberHomeomorph L.toHomeomorph,
        FiberBundle.mem_baseSet_trivializationAt' b, ⟨fun b' hb' =>
          (L.toLinearEquiv.toLinearMap.comp
            (IsLinearMap.mk' _ ((trivializationAt F V b).linear 𝕜 hb'))).isLinear⟩⟩
  exact ⟨{ E := V }, fun b => LinearEquiv.refl 𝕜 _, h.symm.continuous⟩

end Bundle
