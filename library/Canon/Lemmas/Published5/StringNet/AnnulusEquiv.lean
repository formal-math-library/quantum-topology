import Canon.Lemmas.FurtherTheorems.AnnularNets.Category
import Canon.Lemmas.FurtherTheorems.AnnularNets.Closed
import Canon.Lemmas.Published5.StringNet.NoLegs
import Canon.Lemmas.Published5.StringNet.Rotation
import Canon.Lemmas.Published5.StringNet.Strands

/-!
# Boundary values off the base point

A small rotation of the cylinder moves every boundary value on the circle off the base point. It
identifies the string-net spaces of the annulus with the spaces of nets between boundary values off
the base point.

## Main definitions and results

* `Published5.StringNet.CircleValue.shift`: a boundary value rotated off the base point.
* `Published5.StringNet.annulusEquiv`: the isomorphism of string-net spaces.
-/

open CategoryTheory MonoidalCategory Set Topology
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open scoped Manifold

universe w s v u

namespace Published5.StringNet

/-- A boundary value rotated by an angle that keeps its points off the base point. -/
def CircleValue.shift {C : Type u} (V : CircleValue C) (δ : ℝ)
    (h : ∀ x ∈ V.points, x.1 + δ ∈ Ioo (0 : ℝ) 1) : CirclePoints C where
  points := V.points.map fun x => (x.1 + δ, x.2)
  pairwise := List.pairwise_map.2 (V.pairwise.imp fun h => by simpa using h)
  mem := List.forall_mem_map.2 h

/-- A small rotation moves finitely many points of the circle off the base point. -/
theorem exists_angle {C : Type u} (P : List (ℝ × C)) (hP : ∀ x ∈ P, x.1 ∈ Ico (0 : ℝ) 1) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ x ∈ P, x.1 + δ ∈ Ioo (0 : ℝ) 1 := by
  have h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ P, x.1 + δ ∈ Ioo (0 : ℝ) 1 :=
    (Filter.eventually_all_finite P.finite_toSet).2 fun x hx =>
      Filter.mem_of_superset (Ioo_mem_nhdsGT (show 0 < 1 - x.1 by linarith [(hP x hx).2]))
        fun δ hδ => ⟨by linarith [(hP x hx).1, hδ.1], by linarith [hδ.2]⟩
  obtain ⟨δ, h1, h2⟩ := (h.and (Ioo_mem_nhdsGT one_pos)).exists
  exact ⟨δ, h2, h1⟩

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]

omit [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Rotated vertical strands. -/
theorem rotation_comp_vertical (δ a b : ℝ) :
    (fun p : (ℝ → Cylinder) × C => (rotation δ ∘ p.1, p.2)) ∘ vertical a b =
      vertical a b ∘ fun x => (x.1 + δ, x.2) := by
  funext x
  refine Prod.ext (funext fun t => ?_) rfl
  change rotation δ (proj (AffineMap.lineMap ⟨x.1, a⟩ ⟨x.1, b⟩ t)) = proj _
  rw [rotation_proj]
  congr 1
  apply Complex.ext <;> simp [AffineMap.lineMap_apply]

/-- The rotated legs. -/
theorem mapData_rotation_annulusLegs (V W : CircleValue C) (δ : ℝ)
    (hV : ∀ x ∈ V.points, x.1 + δ ∈ Ioo (0 : ℝ) 1) (hW : ∀ x ∈ W.points, x.1 + δ ∈ Ioo (0 : ℝ) 1) :
    mapData (rotation δ) (strands (annulusLegs V W)) = legs (V.shift δ hV) (W.shift δ hW) := by
  rw [mapData_strands, annulusLegs, List.map_append, List.map_map, List.map_map,
    rotation_comp_vertical, rotation_comp_vertical, legs, ← strands_map_segmentStrand]
  simp only [CircleValue.shift, List.map_append, List.map_map]
  rfl

/-- A compact part of the open annulus stays away from its circles. -/
theorem exists_heights_of_isCompact {K : Set Cylinder} (hK : IsCompact K)
    (h : K ⊆ {x | x.2 ∈ Ioo (0 : ℝ) 1}) :
    ∃ ε > (0 : ℝ), K ⊆ {x | height x ∈ Icc ε (1 - ε)} := by
  have hc : Continuous height := continuous_snd
  obtain ⟨ε, hε, h'⟩ := hK.exists_forall_le' (a := 0)
    (f := fun x => min (height x) (1 - height x)) (by fun_prop) fun x hx =>
      lt_min (h hx).1 (sub_pos.2 (h hx).2)
  refine ⟨ε, hε, fun x hx => ?_⟩
  obtain ⟨h1, h2⟩ := le_min_iff.1 (h' x hx)
  exact ⟨h1, by linarith⟩

omit [Preadditive C] in
/-- Moving a graph by a homeomorphism and back. -/
theorem mapData_symm_mapData {S : Type s} [TopologicalSpace S] (φ : S ≃ₜ S) (G : GraphData C S) :
    mapData φ.symm (mapData φ G) = G := by
  change mapData (φ.symm ∘ φ) G = G
  rw [φ.symm_comp_self]
  rfl

/-- The graphs on the annulus between two boundary values as nets between the rotated ones. -/
noncomputable def netEquiv {V W : CircleValue C} (δ : ℝ)
    (hV : ∀ x ∈ V.points, x.1 + δ ∈ Ioo (0 : ℝ) 1) (hW : ∀ x ∈ W.points, x.1 + δ ∈ Ioo (0 : ℝ) 1) :
    AnnulusGraph V W ≃ Net (V.shift δ hV) (W.shift δ hW) where
  toFun N :=
    { mapGraph (isSurfaceAut_rotation δ) (mapsTo_univ _ _) N.toColouredGraph with
      agree := by
        obtain ⟨K, hK, hKc, ha⟩ := N.agree
        obtain ⟨ε, hε, h⟩ := exists_heights_of_isCompact hKc hK
        refine ⟨ε, hε, agreeOutside_mono (image_subset_iff.2 h) (K := rotation δ '' K) ?_⟩
        exact mapData_rotation_annulusLegs V W δ hV hW ▸ AgreeOutside.mapData ha }
  invFun N :=
    { mapGraph (isSurfaceAut_rotation δ).symm (mapsTo_univ _ _) N.toColouredGraph with
      agree := by
        obtain ⟨ε, hε, ha⟩ := N.agree
        refine ⟨{x | x.2 ∈ Icc ε (1 - ε)}, fun x hx => ⟨hε.trans_le hx.1, ?_⟩,
          isCompact_annulus _ _, ?_⟩
        · linarith [hx.2]
        · have := AgreeOutside.mapData (φ := (rotation δ).symm) ha
          rw [← mapData_rotation_annulusLegs V W δ hV hW, mapData_symm_mapData] at this
          exact agreeOutside_mono (image_subset_iff.2 fun _ hx => hx) this }
  left_inv N := GraphWithLegs.ext_toGraphData (mapData_symm_mapData (rotation δ) N.toGraphData)
  right_inv N := Net.ext_toGraphData (mapData_symm_mapData (rotation δ).symm N.toGraphData)

/-- A disc in the open annulus is carried to one by every map of the circle. -/
theorem isEmbeddedDisc_annulus {φ : Cylinder ≃ₜ Cylinder} (hφ : IsSurfaceAut orientation φ)
    (h2 : ∀ x, (φ x).2 = x.2) {h : ℂ → Cylinder}
    (hd : IsEmbeddedDisc orientation {x : Cylinder | x.2 ∈ Ioo (0 : ℝ) 1} h) :
    IsEmbeddedDisc orientation {x : Cylinder | x.2 ∈ Ioo (0 : ℝ) 1} (φ ∘ h) :=
  (hφ.disc hd).mono (image_subset_iff.2 fun x hx => by
    rw [mem_preimage, mem_ofPred_eq, h2]
    exact hx)

section Space

variable (k : Type w) [Field k] [Linear k C] [PivotalCategoryB C] {V W : CircleValue C} {δ : ℝ}
  (hV : ∀ x ∈ V.points, x.1 + δ ∈ Ioo (0 : ℝ) 1) (hW : ∀ x ∈ W.points, x.1 + δ ∈ Ioo (0 : ℝ) 1)

/-- The null combinations are the same. -/
theorem isNullNet_netEquiv (c : AnnulusGraph V W →₀ k) :
    IsNullNet k (c.mapDomain (netEquiv δ hV hW)) ↔ IsNullWithLegs k orientation _ _ c := by
  constructor
  · rintro ⟨n, a, G, L, h, y, hd, hv, ha, hy, hc⟩
    refine ⟨n, a, fun i => (netEquiv δ hV hW).symm (G i), L, (rotation δ).symm ∘ h, y,
      isEmbeddedDisc_annulus (isSurfaceAut_rotation δ).symm (fun _ => rfl) hd,
      fun i => HasValue.mapData (rotation δ).symm.injective (hv i), fun i j => ?_, hy, ?_⟩
    · rw [image_comp]
      exact AgreeOutside.mapData (ha i j)
    · apply Finsupp.mapDomain_injective (netEquiv δ hV hW).injective
      rw [hc, Finsupp.mapDomain_finsetSum]
      simp
  · rintro ⟨n, a, G, L, h, y, hd, hv, ha, hy, rfl⟩
    refine ⟨n, a, fun i => netEquiv δ hV hW (G i), L, rotation δ ∘ h, y,
      isEmbeddedDisc_annulus (isSurfaceAut_rotation δ) (fun _ => rfl) hd,
      fun i => HasValue.mapData (rotation δ).injective (hv i), fun i j => ?_, hy, ?_⟩
    · rw [image_comp]
      exact AgreeOutside.mapData (ha i j)
    · rw [Finsupp.mapDomain_finsetSum]
      simp

/-- **The string-net space of the annulus** between two boundary values is the space of nets between
the values rotated off the base point. -/
noncomputable def annulusEquiv :
    AnnulusSpace k V W ≃ₗ[k] NetHom k (V.shift δ hV) (W.shift δ hW) :=
  Submodule.Quotient.equiv _ _ (Finsupp.domLCongr (netEquiv δ hV hW)) (by
    have he : ∀ c : AnnulusGraph V W →₀ k,
        Finsupp.domLCongr (R := k) (netEquiv δ hV hW) c = c.mapDomain (netEquiv δ hV hW) :=
      Finsupp.equivMapDomain_eq_mapDomain _
    refine (Submodule.map_span _ _).trans (congrArg _ (Set.ext fun x => ⟨?_, fun hx => ?_⟩))
    · rintro ⟨c, hc, rfl⟩
      exact (he c).symm ▸ (isNullNet_netEquiv k hV hW c).2 hc
    · refine ⟨(Finsupp.domLCongr (R := k) (netEquiv δ hV hW)).symm x, ?_,
        LinearEquiv.apply_symm_apply _ _⟩
      refine (isNullNet_netEquiv k hV hW _).1 ?_
      rw [← he, LinearEquiv.apply_symm_apply]
      exact hx)

/-- The class of a graph goes to the class of the rotated graph. -/
theorem annulusEquiv_mk (G : AnnulusGraph V W) : annulusEquiv k hV hW (SpaceWithLegs.mk k G) =
    NetHom.mk k (netEquiv δ hV hW G) :=
  congrArg (Submodule.Quotient.mk (p := Submodule.span k {c | IsNullNet k c}))
    (Finsupp.domLCongr_single _ _ _)

end Space

end Published5.StringNet
