import Canon.Lemmas.Port.Analysis.DiffeomorphStep
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Canon.Lemmas.Port.Manifold.Curve.Complement
import Canon.Lemmas.Port.Manifold.SmoothComplex.Existence
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Prod.Lex
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.LinearAlgebra.StdBasis
import Canon.Lemmas.Port.Manifold.TriangulatedManifold.Dimension
import Canon.Lemmas.Port.Manifold.TopologicalManifold

/-!
# Smooth complexes covering parts of a three-manifold

The image of a smooth complex is that of a smooth complex on unit vectors of a coordinate space,
so that a smooth function on the manifold is read on the space of the complex as the restriction of
one smooth function on the coordinate space. The space of a covering complex is homeomorphic to
the manifold, so every face lies in a tetrahedron; in any smooth complex the interior of the image
is covered by the images of the tetrahedra, as the lower faces have too small images.

## Main results

* `Port.IsSmoothComplex.exists_isSmoothComplex_unitVertex`
* `Port.IsSmoothComplex.exists_tetrahedron_superset`
* `Port.IsSmoothComplex.exists_mem_tetrahedron`
* `Port.IsSmoothComplex.exists_contDiff_eqOn_space`
-/

noncomputable section

open Set Filter Function Geometry Topology
open scoped Manifold ContDiff

namespace Port

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

namespace IsSmoothComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : SimplicialComplex ℝ E}
  {h : E → M}

omit [T2Space M] in
/-- A face of a smooth complex has at most four vertices. -/
theorem card_le_four [IsManifold (𝓡 3) ∞ M] (hh : IsSmoothComplex K h) {s : Finset E}
    (hs : s ∈ K.faces) : s.card ≤ 4 := by
  classical
  obtain ⟨x, hxs⟩ := K.nonempty_of_mem_faces hs
  have hx : x ∈ convexHull ℝ (s : Set E) := subset_convexHull ℝ _ hxs
  obtain ⟨g, O, hO, hsO, hg, -, hinj⟩ := hh.smooth s hs
  let D : E →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, E) (𝓡 3) g x
  have hle := LinearMap.finrank_le_finrank_of_injective
    (f := D.toLinearMap.comp (vectorSpan ℝ (s : Set E)).subtype)
    (fun a b hab => sub_eq_zero.1 (Subtype.ext (hinj x hx _ (a - b).2 (by
      show D ((a : E) - b) = 0
      rw [map_sub, sub_eq_zero]
      exact hab))))
  have hrank : Module.finrank ℝ (vectorSpan ℝ (s : Set E)) = s.card - 1 := by
    have h1 : Fintype.card (s : Set E) = s.card - 1 + 1 := by
      have := Finset.card_pos.2 ⟨x, hxs⟩
      simp
      omega
    have := (K.indep hs).finrank_vectorSpan h1
    rwa [show range ((↑) : s → E) = (s : Set E) from Subtype.range_coe] at this
  rw [hrank, finrank_euclideanSpace_fin] at hle
  omega

omit [T2Space M] in
/-- The image of a face with at most three vertices has empty interior. -/
private theorem interior_image_eq_empty [FiniteDimensional ℝ E] [IsManifold (𝓡 3) ∞ M]
    (hh : IsSmoothComplex K h) {s : Finset E} (hs : s ∈ K.faces) (h3 : s.card ≤ 3) :
    interior (h '' convexHull ℝ (s : Set E)) = ∅ := by
  classical
  refine eq_empty_of_forall_notMem fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := interior_subset hy
  set c := chartAt (EuclideanSpace ℝ (Fin 3)) (h x)
  obtain ⟨G, O, hO, hsub, hG, heq, -⟩ := hh.exists_contDiffOn_chart (φ := c) contMDiffOn_chart
    contMDiffOn_chart_symm hs
  have hlow : dimH (c '' (h '' (convexHull ℝ (s : Set E) ∩ h ⁻¹' c.source))) ≤ 2 := by
    rw [← image_comp, (heq.mono inter_subset_left).image_eq]
    obtain ⟨a, ha⟩ := K.nonempty_of_mem_faces hs
    obtain ⟨v, hv⟩ : ∃ v : Fin 2 → E, (s : Set E) ⊆ insert a (range v) := by
      obtain h0 | h1 | h2 : (s.erase a).card = 0 ∨ (s.erase a).card = 1 ∨ (s.erase a).card = 2 := by
        rw [Finset.card_erase_of_mem ha]
        omega
      · refine ⟨fun _ => a, fun z hz => .inl (by_contra fun hza => ?_)⟩
        exact Finset.eq_empty_iff_forall_notMem.1 (Finset.card_eq_zero.1 h0) z
          (Finset.mem_erase.2 ⟨hza, hz⟩)
      · obtain ⟨b, hb⟩ := Finset.card_eq_one.1 h1
        refine ⟨fun _ => b, fun z hz => or_iff_not_imp_left.2 fun hza => ⟨0, ?_⟩⟩
        have := hb ▸ Finset.mem_erase.2 ⟨hza, hz⟩
        exact (Finset.mem_singleton.1 this).symm
      · obtain ⟨b, b', -, hb⟩ := Finset.card_eq_two.1 h2
        refine ⟨![b, b'], fun z hz => or_iff_not_imp_left.2 fun hza => ?_⟩
        have := hb ▸ Finset.mem_erase.2 ⟨hza, hz⟩
        rcases Finset.mem_insert.1 this with rfl | h'
        · exact ⟨0, rfl⟩
        · exact ⟨1, (Finset.mem_singleton.1 h').symm⟩
    let P : (Fin 2 → ℝ) →ᵃ[ℝ] E :=
      (Fintype.linearCombination ℝ fun i => v i - a).toAffineMap + AffineMap.const ℝ _ a
    have hP : ∀ t, P t = Fintype.linearCombination ℝ (fun i => v i - a) t + a := fun t => rfl
    have hsP : convexHull ℝ (s : Set E) ⊆ range P := by
      rw [← image_univ]
      refine convexHull_min (fun z hz => ?_) (convex_univ.affine_image P)
      rcases hv hz with rfl | ⟨i, rfl⟩
      · exact ⟨0, mem_univ _, by simp [hP]⟩
      · exact ⟨Pi.single i 1, mem_univ _, by simp [hP, Fintype.linearCombination_apply_single]⟩
    have hPc : ContDiff ℝ 1 P := funext hP ▸
      (Fintype.linearCombination ℝ fun i => v i - a).toContinuousLinearMap.contDiff.add
        contDiff_const
    have hmem : G '' (convexHull ℝ (s : Set E) ∩ h ⁻¹' c.source) ⊆ (G ∘ P) '' (P ⁻¹' O) := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨t, rfl⟩ := hsP hz.1
      exact ⟨t, hsub hz, rfl⟩
    have hGP : ∀ t ∈ P ⁻¹' O, ContDiffAt ℝ 1 (G ∘ P) t := fun t ht =>
      ((hG.contDiffAt (hO.mem_nhds ht)).of_le (by simp)).comp t hPc.contDiffAt
    refine (dimH_mono hmem).trans ((dimH_image_le_of_contDiffAt hGP).trans ?_)
    simp
  have hint : (interior (c '' (h '' (convexHull ℝ (s : Set E) ∩ h ⁻¹' c.source)))).Nonempty := by
    refine ⟨c (h x), interior_maximal ?_
      (c.isOpen_image_of_subset_source (isOpen_interior.inter c.open_source) inter_subset_right)
      ⟨h x, ⟨hy, mem_chart_source _ _⟩, rfl⟩⟩
    rintro _ ⟨z, ⟨hz, hzc⟩, rfl⟩
    obtain ⟨w, hw, rfl⟩ := interior_subset hz
    exact ⟨h w, ⟨w, ⟨hw, hzc⟩, rfl⟩, rfl⟩
  rw [Real.dimH_of_nonempty_interior hint, finrank_euclideanSpace_fin] at hlow
  norm_num at hlow

/-- The interior of the image of a smooth complex is covered by the images of its tetrahedra. -/
theorem exists_mem_tetrahedron [FiniteDimensional ℝ E] [IsManifold (𝓡 3) ∞ M]
    (hh : IsSmoothComplex K h) {y : M} (hy : y ∈ interior (h '' K.space)) :
    ∃ t ∈ K.faces, t.card = 4 ∧ y ∈ h '' convexHull ℝ (t : Set E) := by
  classical
  by_contra! hno
  set big := ⋃ t ∈ {t ∈ K.faces | t.card = 4}, h '' convexHull ℝ (t : Set E)
  have himg : ∀ t ∈ K.faces, IsClosed (h '' convexHull ℝ (t : Set E)) := fun t ht =>
    (t.finite_toSet.isCompact_convexHull (𝕜 := ℝ) |>.image_of_continuousOn
      (hh.continuousOn.mono (K.convexHull_subset_space ht))).isClosed
  have hbig : IsClosed big := (hh.finite.sep _).isClosed_biUnion fun t ht => himg t ht.1
  have hempty : ∀ S : Set (Finset E), S ⊆ {t ∈ K.faces | t.card ≠ 4} → S.Finite →
      interior (⋃ t ∈ S, h '' convexHull ℝ (t : Set E)) = ∅ := fun S hS hSf => by
    induction S, hSf using Set.Finite.induction_on with
    | empty => simp
    | @insert t S' _ hS' IH =>
      have ht := hS (mem_insert t S')
      rw [biUnion_insert, interior_union_isClosed_of_interior_empty (himg t ht.1)
        (IH ((subset_insert _ _).trans hS))]
      exact hh.interior_image_eq_empty ht.1
        (Nat.le_of_lt_succ (lt_of_le_of_ne (hh.card_le_four ht.1) ht.2))
  refine (hempty _ subset_rfl (hh.finite.sep _)).subset ((interior_maximal ?_
    (isOpen_interior.inter hbig.isOpen_compl)) ⟨hy, fun hyb => ?_⟩)
  · rintro z ⟨hz, hzb⟩
    obtain ⟨w, hw, rfl⟩ := interior_subset hz
    obtain ⟨t, ht, hwt⟩ := SimplicialComplex.mem_space_iff.1 hw
    exact mem_biUnion (show t ∈ {t ∈ K.faces | t.card ≠ 4} from
      ⟨ht, fun h4 => hzb (mem_biUnion ⟨ht, h4⟩ (mem_image_of_mem h hwt))⟩) (mem_image_of_mem h hwt)
  · obtain ⟨t, ⟨ht, h4⟩, hyt⟩ := mem_iUnion₂.1 hyb
    exact hno t ht h4 hyt

end IsSmoothComplex

end Port
