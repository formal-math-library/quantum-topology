import Canon.Lemmas.HandleCalculus.Collapse.Adapted
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Basic
import Canon.Topology.PiecewiseLinear.PiecewiseLinearMap

/-!
# Piecewise linear maps between finite complexes

A map between the polyhedra of two finite simplicial complexes is piecewise linear when it is linear
on every simplex of a complex with the polyhedron of the source. The simplices can then be taken so
small that each of them lies in a simplex of the source and goes into a simplex of the target.

* `Geometry.SimplicialComplex.isPiecewiseLinear_iff_isPLMap`: the two definitions agree.
-/

open Set HandleCalculus

namespace Geometry.SimplicialComplex

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- An affine functional of constant sign on a simplex that is not negative at the centre is nowhere
negative on it. -/
private theorem nonneg_of_nonneg_centre {σ : Finset E} (hne : σ.Nonempty) {ℓ : E →ᵃ[ℝ] ℝ}
    (hsign : (∀ x ∈ convexHull ℝ (σ : Set E), 0 ≤ ℓ x) ∨ ∀ x ∈ convexHull ℝ (σ : Set E), ℓ x ≤ 0)
    (hc : 0 ≤ ℓ (∑ v ∈ σ, (σ.card : ℝ)⁻¹ • v)) : ∀ x ∈ convexHull ℝ (σ : Set E), 0 ≤ ℓ x := by
  refine hsign.elim id fun h => ?_
  have hcard : (0 : ℝ) < (σ.card : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast hne.card_pos)
  have hw : ∑ _v ∈ σ, (σ.card : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (by exact_mod_cast hne.card_pos.ne')]
  have hnp : ∀ v ∈ σ, (σ.card : ℝ)⁻¹ * ℓ v ≤ 0 := fun v hv =>
    mul_nonpos_of_nonneg_of_nonpos hcard.le (h v (subset_convexHull ℝ _ hv))
  rw [affineMap_apply_sum_smul ℓ σ _ hw] at hc
  have h0 := (Finset.sum_eq_zero_iff_of_nonpos hnp).1 (le_antisymm (Finset.sum_nonpos hnp) hc)
  exact convexHull_min (fun v hv => ((mul_eq_zero.1 (h0 v hv)).resolve_left hcard.ne').ge)
    ((convex_Ici (0 : ℝ)).affine_preimage ℓ)

/-- **Piecewise linear maps between finite complexes.** A map between the polyhedra of two finite
complexes is piecewise linear, simplexwise linear into the target on a subdivision of the source,
exactly when it is linear on every simplex of some complex with the polyhedron of the source. -/
theorem isPiecewiseLinear_iff_isPLMap {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F}
    (hK : K.faces.Finite) (hL : L.faces.Finite) {f : K.space → L.space} :
    K.IsPiecewiseLinear L f ↔ K.IsPLMap fun x => (f x : F) := by
  classical
  constructor
  · rintro ⟨T, h, hT, hfin, hf⟩
    refine ⟨hK, T, (hK.biUnion fun t ht => hfin t ht).subset fun s hs => ?_, h, fun s hs => ?_⟩
    · obtain ⟨t, ht, a, ha⟩ := hT s hs
      refine mem_biUnion ht ⟨hs, fun x hx => ?_⟩
      have hax := ha ⟨x, T.convexHull_subset_space hs hx⟩ hx
      rw [← hax.1] at hax
      exact hax.2
    · obtain ⟨t, _, a, ha⟩ := hf s hs
      exact ⟨a, fun x hx => (ha ((Equiv.setCongr h).symm x) hx).1⟩
  rintro ⟨-, T, hT, hTK, hf⟩
  choose! a ha using hf
  have : FiniteDimensional ℝ (Submodule.span ℝ T.vertices) := .span_of_finite ℝ <| by
    rw [vertices_eq]
    exact hT.biUnion fun s _ => s.finite_toSet
  have : FiniteDimensional ℝ (Submodule.span ℝ L.vertices) := .span_of_finite ℝ <| by
    rw [vertices_eq]
    exact hL.biUnion fun s _ => s.finite_toSet
  obtain ⟨A, hAfin, hA⟩ := exists_functionals_cut (Submodule.span ℝ T.vertices) T.faces
    (fun u hu v hv => Submodule.subset_span (by rw [vertices_eq]; exact mem_biUnion hu hv))
    fun u hu => T.indep hu
  obtain ⟨B, hBfin, hB⟩ := exists_functionals_cut (Submodule.span ℝ L.vertices) L.faces
    (fun u hu v hv => Submodule.subset_span (by rw [vertices_eq]; exact mem_biUnion hu hv))
    fun u hu => L.indep hu
  have hfin : (⋃ s ∈ T.faces, A s ∪ ⋃ u ∈ L.faces, (fun ℓ => ℓ.comp (a s)) '' B u).Finite :=
    hT.biUnion fun s hs => (hAfin s hs).union (hL.biUnion fun u hu => (hBfin u hu).image _)
  obtain ⟨K', -, hK', hsp, href, hsign⟩ := exists_sign_subdivision_of_invariant (fun _ => True)
    (fun _ _ _ _ _ _ _ _ => trivial) K hK trivial hfin
  have hinT : ∀ σ ∈ K'.faces, ∀ x ∈ convexHull ℝ (σ : Set E), x ∈ T.space := fun σ hσ x hx =>
    hTK.ge (hsp.le (K'.convexHull_subset_space hσ hx))
  refine ⟨K', hsp, fun σ hσ => ?_, fun t _ => hK'.subset fun s hs => hs.1, fun σ hσ => ?_⟩
  · obtain ⟨s, hs, hσs⟩ := href σ hσ
    exact ⟨s, hs, AffineMap.id ℝ E, fun x hx => ⟨rfl, hσs hx⟩⟩
  have hne := K'.nonempty_of_mem_faces hσ
  have hc := centre_mem_convexHull hne
  obtain ⟨s, hs, hcs⟩ := mem_space_iff.1 (hinT σ hσ _ hc)
  have hσs : convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (s : Set E) := fun x hx =>
    (hA s hs x (space_subset_span T subset_rfl (hinT σ hσ x hx))).2 fun ℓ hℓ =>
      nonneg_of_nonneg_centre hne (hsign σ hσ ℓ (mem_biUnion hs (Or.inl hℓ)))
        ((hA s hs _ (space_subset_span T subset_rfl (hinT σ hσ _ hc))).1 hcs ℓ hℓ) x hx
  have hval : ∀ x : K.space, (x : E) ∈ convexHull ℝ (σ : Set E) → a s x ∈ L.space := fun x hx =>
    ha s hs x (hσs hx) ▸ (f x).2
  have hcK := hsp.le (K'.convexHull_subset_space hσ hc)
  obtain ⟨u, hu, hcu⟩ := mem_space_iff.1 (hval ⟨_, hcK⟩ hc)
  refine ⟨u, hu, a s, fun x hx => ⟨ha s hs _ (hσs hx), ?_⟩⟩
  refine (hB u hu _ (space_subset_span L subset_rfl (hval (Equiv.setCongr hsp x) hx))).2
    fun ℓ hℓ => nonneg_of_nonneg_centre (ℓ := ℓ.comp (a s)) hne (hsign σ hσ _ (mem_biUnion hs
      (Or.inr (mem_biUnion hu (mem_image_of_mem _ hℓ))))) ?_ x hx
  exact (hB u hu _ (space_subset_span L subset_rfl (hval ⟨_, hcK⟩ hc))).1 hcu ℓ hℓ

end Geometry.SimplicialComplex
