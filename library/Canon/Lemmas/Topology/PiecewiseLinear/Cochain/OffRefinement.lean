/-
Subdivisions that keep classes on complements and refine a piecewise affine map.
-/
import Canon.Lemmas.HandleCalculus.Collapse.Adapted
import Canon.Lemmas.Port.Manifold.PL.ImageComplex
import Canon.Lemmas.Topology.PiecewiseLinear.Cochain.OffCochain

/-!
# Refinements for a map

Subdividing edges, a finite complex gets a subdivision with one map that carries the classes on the
parts off a polyhedron of given full subcomplexes, with the old vertices, and such that a piecewise
affine map sends each simplex with its vertices in its domain into one simplex.

## Main results

* `SimplicialCochain.exists_offRefinement`: the subdivision.
-/

noncomputable section

open Finset Geometry Geometry.SimplicialComplex HandleCalculus Port

namespace SimplicialCochain

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [DecidableEq E] in
/-- A functional of one sign on a face that is nonnegative at an inner point is nonnegative at the
vertices. -/
theorem nonneg_of_sign {s : Finset E} {z : E} (hz : IsInnerPoint s z) {ℓ : E →ᵃ[ℝ] ℝ}
    (hsign : (∀ x ∈ convexHull ℝ (s : Set E), 0 ≤ ℓ x) ∨
      ∀ x ∈ convexHull ℝ (s : Set E), ℓ x ≤ 0) (h : 0 ≤ ℓ z) {v : E} (hv : v ∈ s) : 0 ≤ ℓ v := by
  rcases hsign with hs | hs
  · exact hs v (subset_convexHull ℝ _ hv)
  obtain ⟨w, hw, h1, hwx⟩ := hz
  have e : ℓ z = ∑ u ∈ s, w u * ℓ u := by rw [← hwx, affineMap_apply_sum_smul ℓ s w h1]
  have hnp : ∀ u ∈ s, w u * ℓ u ≤ 0 := fun u hu =>
    mul_nonpos_of_nonneg_of_nonpos (hw u hu).le (hs u (subset_convexHull ℝ _ hu))
  exact ((mul_eq_zero.1 ((sum_eq_zero_iff_of_nonpos hnp).1
    (le_antisymm (sum_nonpos hnp) (e ▸ h)) v hv)).resolve_left (hw v hv).ne').ge

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- **A subdivision for a map that keeps the classes on complements.** -/
theorem exists_offRefinement {K₀ : SimplicialComplex ℝ E} (hK₀ : K₀.faces.Finite) {X : Set E}
    (hX : IsFullIn K₀ X) {𝒮 : Set (Set E)} (h𝒮 : ∀ S ∈ 𝒮, IsFullIn K₀ S)
    {R : SimplicialComplex ℝ E} (hR : R.faces.Finite) (hR𝒮 : R.space ∈ 𝒮) {H : E → F}
    (hH : IsPiecewiseAffineOn H R.space) {D : SimplicialComplex ℝ F} (hD : D.faces.Finite)
    (hHD : Set.MapsTo H R.space D.space) :
    ∃ (M : SimplicialComplex ℝ E) (r : E → E), M.faces.Finite ∧ M.space = K₀.space ∧
      (∀ v, {v} ∈ K₀.faces → {v} ∈ M.faces) ∧
      (∀ S ∈ 𝒮, IsOffSubdivision K₀ M r S X) ∧
      ∀ s ∈ M.faces, ↑s ⊆ R.space →
        ∃ d ∈ D.faces, H '' convexHull ℝ (s : Set E) ⊆ convexHull ℝ (d : Set F) := by
  classical
  obtain ⟨R', hR', hRR', haff⟩ := exists_subdivision_affineOn hR hH
  choose! g hg using haff
  obtain ⟨L, hLfin, hL⟩ := exists_functionals_cut (⊤ : Submodule ℝ E) R'.faces
    (fun _ _ => Set.subset_univ _) fun _ hu => R'.indep hu
  obtain ⟨L', hL'fin, hL'⟩ := exists_functionals_cut (⊤ : Submodule ℝ F) D.faces
    (fun _ _ => Set.subset_univ _) fun _ hu => D.indep hu
  let 𝓛 : Set (E →ᵃ[ℝ] ℝ) := (⋃ u ∈ R'.faces, L u) ∪
    ⋃ u ∈ R'.faces, ⋃ d ∈ D.faces, (fun ℓ : F →ᵃ[ℝ] ℝ => ℓ.comp (g u).toAffineMap) '' L' d
  have h𝓛 : 𝓛.Finite := (hR'.biUnion hLfin).union
    (hR'.biUnion fun u _ => hD.biUnion fun d hd => (hL'fin d hd).image _)
  obtain ⟨M, ⟨hkeep, r, hr⟩, hM, hsp, -, hsign⟩ := exists_sign_subdivision_of_invariant
    (fun K => (∀ v, {v} ∈ K₀.faces → {v} ∈ K.faces) ∧
      ∃ r : E → E, ∀ S ∈ 𝒮, IsOffSubdivision K₀ K r S X)
    (fun K ⟨hkeep, r, hr⟩ a b θ hab h0 h1 => ⟨fun v hv =>
      (mem_faces_splitEdge_iff hab h0 h1).2 (Or.inl ⟨hkeep v hv, fun h => hab
        ((mem_singleton.1 (h (mem_insert_self _ _))).trans
          (mem_singleton.1 (h (mem_insert_of_mem (mem_singleton_self _)))).symm)⟩), by
      obtain ⟨r', hr'⟩ := exists_map_splitEdge K₀ K r X a b θ hab h0 h1
      exact ⟨r', fun S hS => hr' S (hr S hS)⟩⟩)
    K₀ hK₀ ⟨fun _ h => h, id, fun S hS => isOffSubdivision_self (h𝒮 S hS) hX⟩ h𝓛
  refine ⟨M, r, hM, hsp, hkeep, hr, fun s hs hsR => ?_⟩
  obtain ⟨z, hz⟩ := exists_isInnerPoint (M.nonempty_of_mem_faces hs)
  have hzR : z ∈ R'.space := hRR'.space_eq.symm ▸ ((hr _ hR𝒮).1 s hs z hz).2 hsR
  obtain ⟨u, hu, hzu⟩ := SimplicialComplex.mem_space_iff.1 hzR
  have hpos := (hL u hu z Submodule.mem_top).1 hzu
  have hsu : ∀ v ∈ s, v ∈ convexHull ℝ (u : Set E) := fun v hv =>
    (hL u hu v Submodule.mem_top).2 fun ℓ hℓ =>
      nonneg_of_sign hz (hsign s hs ℓ (Or.inl (Set.mem_biUnion hu hℓ))) (hpos ℓ hℓ) hv
  obtain ⟨d, hd, hzd⟩ := SimplicialComplex.mem_space_iff.1 (hHD (hRR'.space_eq ▸ hzR))
  have hpos' := (hL' d hd (H z) Submodule.mem_top).1 hzd
  have hvert : ∀ v ∈ s, g u v ∈ convexHull ℝ (d : Set F) := fun v hv =>
    (hL' d hd (g u v) Submodule.mem_top).2 fun ℓ hℓ => by
      refine nonneg_of_sign (ℓ := ℓ.comp (g u).toAffineMap) hz (hsign s hs _ (Or.inr
        (Set.mem_biUnion hu (Set.mem_biUnion hd ⟨ℓ, hℓ, rfl⟩)))) ?_ hv
      rw [AffineMap.comp_apply]
      have hgz : H z = g u z := hg u hu hzu
      exact hgz ▸ hpos' ℓ hℓ
  refine ⟨d, hd, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [hg u hu (convexHull_min hsu (convex_convexHull ℝ _) hx)]
  have hsd : (s : Set E) ⊆ (g u).toAffineMap ⁻¹' convexHull ℝ (d : Set F) := hvert
  exact convexHull_min hsd ((convex_convexHull ℝ _).affine_preimage _) hx

end SimplicialCochain
