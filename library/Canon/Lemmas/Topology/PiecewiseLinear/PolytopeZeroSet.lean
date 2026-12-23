/-
Compact polyhedra cut out by a piecewise affine equation, and PL maps of them.
-/
import Canon.Lemmas.Topology.PiecewiseLinear.PolytopeCut

/-!
# Zero sets on polyhedra

* `Geometry.SimplicialComplex.exists_space_eq_zeroSet`: the zeros of a function that is affine on
  the simplices of a finite complex form a compact polyhedron, triangulated inside these simplices.
-/

noncomputable section

namespace Geometry.SimplicialComplex

open Set

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The zeros of a function that is affine on the simplices of a finite complex have a finite
triangulation, each of whose simplices lies in one of the complex. -/
theorem exists_space_eq_zeroSet (T : SimplicialComplex ℝ E) (hT : T.faces.Finite) (g : E → ℝ)
    (hg : ∀ σ ∈ T.faces, ∃ a : E →ᵃ[ℝ] ℝ, EqOn g a (convexHull ℝ (σ : Set E))) :
    ∃ Z : SimplicialComplex ℝ E, Z.faces.Finite ∧ Z.space = T.space ∩ {x | g x = 0} ∧
      ∀ σ ∈ Z.faces, ∃ s ∈ T.faces, convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (s : Set E) := by
  classical
  choose! a ha using hg
  obtain ⟨T', hT', hsp, href, hsign⟩ :=
    exists_subdivision_sign_of_finite T hT (hT.image a)
  let Z : SimplicialComplex ℝ E :=
    { faces := {σ | σ ∈ T'.faces ∧ ∀ x ∈ convexHull ℝ (σ : Set E), g x = 0}
      isRelLowerSet_faces := fun σ h => ⟨T'.nonempty_of_mem_faces h.1, fun τ hτ hne =>
        ⟨T'.down_closed h.1 hτ hne, fun x hx =>
          h.2 x (convexHull_mono (Finset.coe_subset.2 hτ) hx)⟩⟩
      indep := fun h => T'.indep h.1
      inter_subset_convexHull := fun hs ht => T'.inter_subset_convexHull hs.1 ht.1 }
  refine ⟨Z, hT'.subset fun σ h => h.1, ?_, fun σ h => href σ h.1⟩
  ext x
  constructor
  · intro hx
    obtain ⟨σ, hσ, hxσ⟩ := mem_space_iff.1 hx
    exact ⟨hsp ▸ T'.convexHull_subset_space hσ.1 hxσ, hσ.2 x hxσ⟩
  · rintro ⟨hx, hgx⟩
    rw [← hsp] at hx
    obtain ⟨σ, hσ, hxσ⟩ := mem_space_iff.1 hx
    obtain ⟨s, hs, hσs⟩ := href σ hσ
    have hℓx : a s x = 0 := (ha s hs (hσs hxσ)).symm.trans hgx
    obtain ⟨w, hw0, hw1, hwx⟩ := (Finset.mem_convexHull' (R := ℝ)).1 hxσ
    have key : (0 : ℝ) = ∑ u ∈ σ, w u * a s u := by
      rw [← affineMap_apply_sum_smul (a s) σ w hw1, hwx, hℓx]
    have hzero : ∀ v ∈ σ, w v ≠ 0 → a s v = 0 := fun v hv hwv => by
      refine (mul_eq_zero.1 ?_).resolve_left hwv
      rcases hsign σ hσ _ (mem_image_of_mem a hs) with h | h
      · exact (Finset.sum_eq_zero_iff_of_nonneg fun u hu =>
          mul_nonneg (hw0 u hu) (h u (subset_convexHull ℝ _ hu))).1 key.symm v hv
      · exact (Finset.sum_eq_zero_iff_of_nonpos fun u hu =>
          mul_nonpos_of_nonneg_of_nonpos (hw0 u hu) (h u (subset_convexHull ℝ _ hu))).1
            key.symm v hv
    refine mem_space_iff.2 ⟨σ.filter fun v => w v ≠ 0, ⟨T'.down_closed hσ
      (Finset.filter_subset _ _) ?_, fun y hy => ?_⟩, ?_⟩
    · by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
      rw [Finset.sum_eq_zero fun v hv => not_not.1 (hne hv)] at hw1
      exact zero_ne_one hw1
    · rw [ha s hs (hσs (convexHull_mono (Finset.coe_subset.2 (Finset.filter_subset _ _)) hy))]
      exact convexHull_min (fun v hv => hzero v (Finset.mem_filter.1 hv).1
        (Finset.mem_filter.1 hv).2) ((convex_singleton (0 : ℝ)).affine_preimage (a s)) hy
    · refine (Finset.mem_convexHull' (R := ℝ)).2 ⟨w, fun v hv => hw0 v
        (Finset.mem_filter.1 hv).1, ?_, ?_⟩
      · rw [Finset.sum_filter_ne_zero, hw1]
      · rw [← hwx]
        exact Finset.sum_filter_of_ne fun v _ h hw => h (by rw [hw, zero_smul])

end Geometry.SimplicialComplex
