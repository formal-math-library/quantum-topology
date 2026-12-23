import Canon.Lemmas.StatementNotions.PLManifold.Boundary
import Canon.Lemmas.StatementNotions.PLPolytope.Cone
import Mathlib.Analysis.Convex.Intrinsic

/-!
# Polytopes of the same dimension are homeomorphic

A polytope inside another one with the same affine span is homeomorphic to it, by adding the
vertices one after the other.

## Main results

* `PLBlob.exists_affineMap_of_finrank_eq`: affine subspaces of the same dimension.
* `PLBlob.IsPolytope.nonempty_plHomeo_of_subset`: a polytope inside another one with the same
  affine span.
* `PLBlob.IsPolytope.nonempty_plHomeo`: polytopes of the same dimension.
* `PLBlob.IsPolytope.nonempty_plHomeo_cube`: polytopes are cubes.
-/

open Filter Set Topology

noncomputable section

namespace PLBlob

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

/-- Affine subspaces of the same dimension are identified by affine maps of the ambient spaces. -/
theorem exists_affineMap_of_finrank_eq {A : AffineSubspace ℝ V} {B : AffineSubspace ℝ W} {p : V}
    {q : W} (hp : p ∈ A) (hq : q ∈ B)
    (h : Module.finrank ℝ A.direction = Module.finrank ℝ B.direction) :
    ∃ (a : V →ᵃ[ℝ] W) (b : W →ᵃ[ℝ] V),
      (∀ x ∈ A, a x ∈ B ∧ b (a x) = x) ∧ ∀ y ∈ B, b y ∈ A ∧ a (b y) = y := by
  let L := LinearEquiv.ofFinrankEq (R := ℝ) _ _ h
  obtain ⟨f, hf⟩ := LinearMap.exists_extend (B.direction.subtype ∘ₗ L.toLinearMap)
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (A.direction.subtype ∘ₗ L.symm.toLinearMap)
  have hf (x : A.direction) : f x = L x := LinearMap.congr_fun hf x
  have hg (y : B.direction) : g y = L.symm y := LinearMap.congr_fun hg y
  let a : V →ᵃ[ℝ] W := f.toAffineMap + .const ℝ V (q - f p)
  let b : W →ᵃ[ℝ] V := g.toAffineMap + .const ℝ W (p - g q)
  have ha (x : V) (hx : x - p ∈ A.direction) : a x = (L ⟨x - p, hx⟩ : W) +ᵥ q := by
    rw [← hf, vadd_eq_add]
    simp [a]
    abel
  have hb (y : W) (hy : y - q ∈ B.direction) : b y = (L.symm ⟨y - q, hy⟩ : V) +ᵥ p := by
    rw [← hg, vadd_eq_add]
    simp [b]
    abel
  refine ⟨a, b, fun x hx => ?_, fun y hy => ?_⟩
  · have hx := AffineSubspace.vsub_mem_direction hx hp
    rw [ha x hx]
    refine ⟨AffineSubspace.vadd_mem_of_mem_direction (Subtype.coe_prop _) hq, ?_⟩
    rw [hb _ (by simp)]
    simp
  · have hy := AffineSubspace.vsub_mem_direction hy hq
    rw [hb y hy]
    refine ⟨AffineSubspace.vadd_mem_of_mem_direction (Subtype.coe_prop _) hp, ?_⟩
    rw [ha _ (by simp)]
    simp

/-- A convex set contains a point from which it can be left in no direction of its affine span. -/
theorem exists_forall_eventually_mem {P : Set V} (hP : Convex ℝ P) (hne : P.Nonempty) :
    ∃ o ∈ P, ∀ v ∈ affineSpan ℝ P, ∀ᶠ t in 𝓝[>] (0 : ℝ), o + t • (v - o) ∈ P := by
  obtain ⟨o, hoP⟩ := hne.intrinsicInterior hP
  refine ⟨o, intrinsicInterior_subset hoP, fun v hv => ?_⟩
  obtain ⟨y, hy, rfl⟩ := mem_intrinsicInterior.1 hoP
  have h : Tendsto (fun t : ℝ => (y : V) + t • (v - y)) (𝓝[>] 0) (𝓝[affineSpan ℝ P] y) := by
    refine tendsto_nhdsWithin_iff.2 ⟨Tendsto.mono_left (Continuous.tendsto' (by fun_prop) _ _
      (by simp)) nhdsWithin_le_nhds, Eventually.of_forall fun t => ?_⟩
    rw [SetLike.mem_coe, add_comm, ← AffineMap.lineMap_apply_module']
    exact AffineMap.lineMap_mem t y.2 hv
  refine h ?_
  filter_upwards [mem_nhds_subtype_iff_nhdsWithin.1 (mem_interior_iff_mem_nhds.1 hy)]
    with x ⟨z, hz, hzx⟩ using hzx ▸ hz

namespace IsPolytope

variable {P Q : Set V}

/-- A polytope inside another one with the same affine span is homeomorphic to it. -/
theorem nonempty_plHomeo_of_subset (hP : IsPolytope P) (hQ : IsPolytope Q) (hPQ : P ⊆ Q)
    (h : Q ⊆ affineSpan ℝ P) : Nonempty (PLHomeo P Q) := by
  classical
  rcases P.eq_empty_or_nonempty with rfl | hne
  · rw [AffineSubspace.span_empty, AffineSubspace.bot_coe, subset_empty_iff] at h
    exact ⟨.ofEq h.symm⟩
  obtain ⟨o, ho, hoP⟩ := exists_forall_eventually_mem hP.convex hne
  obtain ⟨s, rfl⟩ := hP
  obtain ⟨t, rfl⟩ := hQ
  have key (r : Finset V) (hr : r ⊆ t) : Nonempty (PLHomeo (convexHull ℝ (s : Set V))
      (convexHull ℝ ((r ∪ s : Finset V) : Set V))) := by
    induction r using Finset.induction_on with
    | empty => exact ⟨.ofEq (by simp)⟩
    | insert v r _ ih =>
      obtain ⟨e⟩ := ih ((Finset.subset_insert v r).trans hr)
      have hv := h (subset_convexHull ℝ _ (hr (Finset.mem_insert_self v r)))
      obtain ⟨ε, hε, hε0, hε1⟩ := ((hoP v hv).and (Ioc_mem_nhdsGT zero_lt_one)).exists
      have hs : convexHull ℝ (s : Set V) ⊆ convexHull ℝ ((r ∪ s : Finset V) : Set V) :=
        convexHull_mono (Finset.coe_subset.2 Finset.subset_union_right)
      obtain ⟨e'⟩ := IsPolytope.nonempty_plHomeo_convexHull_insert ⟨r ∪ s, rfl⟩ (hs ho) hε0 hε1
        (hs hε)
      rw [convexHull_insert_convexHull] at e'
      rw [Finset.insert_union, Finset.coe_insert]
      exact ⟨e.trans e'⟩
  obtain ⟨e⟩ := key t subset_rfl
  refine ⟨e.trans (.ofEq (subset_antisymm (convexHull_min ?_ (convex_convexHull ℝ _))
    (convexHull_mono (Finset.coe_subset.2 Finset.subset_union_left))))⟩
  rw [Finset.coe_union]
  exact union_subset (subset_convexHull ℝ _) ((subset_convexHull ℝ _).trans hPQ)

/-- Polytopes of the same dimension are homeomorphic. -/
theorem nonempty_plHomeo (hP : IsPolytope P) (hPne : P.Nonempty) {Q : Set W} (hQ : IsPolytope Q)
    (hQne : Q.Nonempty)
    (h : Module.finrank ℝ (vectorSpan ℝ P) = Module.finrank ℝ (vectorSpan ℝ Q)) :
    Nonempty (PLHomeo P Q) := by
  obtain ⟨p, hp⟩ := hPne
  obtain ⟨q, hq⟩ := hQne
  rw [← direction_affineSpan, ← direction_affineSpan] at h
  obtain ⟨a, b, hab, hba⟩ := exists_affineMap_of_finrank_eq (mem_affineSpan ℝ hp)
    (mem_affineSpan ℝ hq) h
  have hPA := subset_affineSpan ℝ P
  have e : PLHomeo P (a '' P) := .ofAffine a b a.continuous_of_finiteDimensional
    b.continuous_of_finiteDimensional (mapsTo_image a P)
    (by rintro _ ⟨x, hx, rfl⟩; rwa [(hab x (hPA hx)).2]) (fun x hx => (hab x (hPA hx)).2)
    (by rintro _ ⟨x, hx, rfl⟩; rw [(hab x (hPA hx)).2])
  have hPQ : a '' P ⊆ affineSpan ℝ Q := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hab x (hPA hx)).1
  have hQP : Q ⊆ affineSpan ℝ (a '' P) := fun y hy => by
    rw [← AffineSubspace.map_span]
    have := hba y (subset_affineSpan ℝ Q hy)
    exact AffineSubspace.mem_map.2 ⟨b y, this.1, this.2⟩
  -- both are homeomorphic to the convex hull of their union
  have hR := (hP.image a).convexHull_union hQ
  obtain ⟨f⟩ := (hP.image a).nonempty_plHomeo_of_subset hR
    (subset_union_left.trans (subset_convexHull ℝ _))
    (convexHull_min (union_subset (subset_affineSpan ℝ _) hQP) (AffineSubspace.convex _))
  obtain ⟨g⟩ := hQ.nonempty_plHomeo_of_subset hR
    (subset_union_right.trans (subset_convexHull ℝ _))
    (convexHull_min (union_subset hPQ (subset_affineSpan ℝ _)) (AffineSubspace.convex _))
  exact ⟨e.trans (f.trans g.symm)⟩

end IsPolytope

theorem isPolytope_cube (k : ℕ) : IsPolytope (cube k) := by
  let p (i : Fin k) : (Fin k → ℝ) →ᵃ[ℝ] ℝ := AffineMap.proj i
  have h := isPolyhedron_biInter Finset.univ fun i _ =>
    (isPolyhedron_halfSpace (p i)).inter (isPolyhedron_halfSpace (.const ℝ _ 1 - p i))
  refine IsPolyhedron.isPolytope ?_ isCompact_Icc
  convert h using 1
  ext x
  simp [Pi.le_def, forall_and, p]

theorem finrank_vectorSpan_cube (k : ℕ) : Module.finrank ℝ (vectorSpan ℝ (cube k)) = k := by
  have h : (interior (cube k)).Nonempty := by
    rw [interior_Icc_pi]
    exact ⟨fun _ => 1 / 2, fun i => by norm_num⟩
  rw [← direction_affineSpan, (convex_Icc _ _).interior_nonempty_iff_affineSpan_eq_top.1 h,
    AffineSubspace.direction_top, finrank_top, Module.finrank_fin_fun]

/-- Polytopes are cubes. -/
theorem IsPolytope.nonempty_plHomeo_cube {P : Set V} (hP : IsPolytope P) (hne : P.Nonempty) {k : ℕ}
    (h : Module.finrank ℝ (vectorSpan ℝ P) = k) : Nonempty (PLHomeo P (cube k)) :=
  hP.nonempty_plHomeo hne (isPolytope_cube k) ⟨0, by simp⟩
    (h.trans (finrank_vectorSpan_cube k).symm)

theorem IsPolytope.isLocallyCube {P : Set V} (hP : IsPolytope P) {k : ℕ}
    (h : Module.finrank ℝ (vectorSpan ℝ P) = k) {x : V} (hx : x ∈ P) : IsLocallyCube k P x :=
  ⟨P, subset_rfl, self_mem_nhdsWithin, hP.nonempty_plHomeo_cube ⟨x, hx⟩ h⟩

end PLBlob

end
