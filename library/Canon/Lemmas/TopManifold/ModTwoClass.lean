/-
The mod 2 fundamental class of a compact manifold with boundary, seen at its interior points.
-/
import Canon.Lemmas.TopManifold.DoubleOrientation
import Canon.Lemmas.TopManifold.RelativeFundamentalClassExists

/-!
# The mod 2 class of a compact manifold with boundary

Over `ℤ/2` the interior of every manifold is oriented, so a compact manifold `M` with boundary has
a class of `H_n(M, ∂M; ℤ/2)` that is nonzero in the local homology at every interior point.

## Main results

* `TopManifold.exists_modTwo_class_ne_zero`: this class.
-/

open AlgebraicTopology CategoryTheory Set Topology


namespace TopManifold

/-- A compact manifold with boundary has a mod 2 relative class that is nonzero in the local
homology at every interior point. -/
theorem exists_modTwo_class_ne_zero {M : Type} [TopologicalSpace M] [CompactSpace M] {n : ℕ}
    (hM : IsTopologicalManifold (n + 1) M) :
    ∃ z : relativeHomology (ZMod 2) (univ : Set M) (manifoldBoundary (n + 1) M) (subset_univ _)
        (n + 1),
      ∀ x (_ : x ∉ manifoldBoundary (n + 1) M)
        (hm : MapsTo (ContinuousMap.id M) (manifoldBoundary (n + 1) M) ({x}ᶜ : Set M)),
        (relativeHomology.map (ZMod 2) (ContinuousMap.id M) (subset_univ _)
          (subset_univ ({x}ᶜ : Set M)) (mapsTo_univ _ _) hm (n + 1)).hom z ≠ 0 := by
  have := hM.t2Space
  have hB : IsClosed (manifoldBoundary (n + 1) M) :=
    isClosed_boundary_of_forall_exists_chart fun x => hM.exists_halfSpace_chart x
  have hchart : ∀ x ∉ manifoldBoundary (n + 1) M,
      ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n + 1))), x ∈ e.source := by
    intro x hx
    rcases hM.2.2 x with h | ⟨_, Φ, hΦ, h0⟩
    · exact h
    · exact absurd ⟨Φ, hΦ, h0⟩ hx
  have hI : ∀ x : ↥(manifoldBoundary (n + 1) M)ᶜ, ∃ e : OpenPartialHomeomorph
      ↥(manifoldBoundary (n + 1) M)ᶜ (EuclideanSpace ℝ (Fin (n + 1))), x ∈ e.source := by
    intro x
    obtain ⟨e, he⟩ := hchart x x.2
    have : Nonempty ↥(manifoldBoundary (n + 1) M)ᶜ := ⟨x⟩
    refine ⟨(hB.isOpen_compl.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans e, ?_⟩
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨mem_univ x, he⟩
  obtain ⟨μ⟩ := ROrientation.nonempty_of_subsingleton_units (R := ZMod 2) hI
  obtain ⟨z, hz⟩ := exists_isRelativeFundamentalClass hM μ
  refine ⟨z, fun x hx hm h0 => ?_⟩
  obtain ⟨e, he⟩ := hchart x hx
  let E := ULift.{0} (EuclideanSpace ℝ (Fin (n + 1)))
  have : FiniteDimensional ℝ E := ULift.moduleEquiv.symm.finiteDimensional
  have hE : Module.finrank ℝ E = n + 1 :=
    ULift.moduleEquiv.finrank_eq.trans finrank_euclideanSpace_fin
  obtain ⟨μ₀, h₀⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source (ZMod 2)
    (E := E) (e.trans Homeomorph.ulift.symm.toOpenPartialHomeomorph) (x := x)
    (by simpa using he) hE
  have hbij := relativeHomology.bijective_map_val_compl_singleton (ZMod 2) hB
    (⟨x, hx⟩ : ↥(manifoldBoundary (n + 1) M)ᶜ) isClosed_singleton (n + 1)
  have hspan := LinearMap.span_singleton_apply_eq_top _ hbij.2 (μ.toFun ⟨x, hx⟩).span_eq_top
  have hzx := (hz ⟨x, hx⟩).symm.trans h0
  rw [hzx, Submodule.span_zero_singleton] at hspan
  have : μ₀ = 0 := (Submodule.mem_bot (ZMod 2)).1 (hspan ▸ Submodule.mem_top)
  exact zero_ne_one (h₀.1 (a₁ := (0 : ZMod 2)) (a₂ := 1) (by simp [this]))

end TopManifold
