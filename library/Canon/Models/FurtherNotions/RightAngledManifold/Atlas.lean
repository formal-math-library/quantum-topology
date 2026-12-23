/-
A compact hyperbolic 3-manifold with totally geodesic boundary, given by an atlas.
-/
import Canon.Hyperbolic.GeodesicBoundary.Atlas
import Canon.Lemmas.GeodesicBoundary.Atlas
import Canon.Models.FurtherNotions.RightAngledManifold.Dodecahedron

/-!
# A compact hyperbolic manifold with totally geodesic boundary

The copies of a right-angled polyhedron, glued along all faces but one, are a hyperbolic manifold
with totally geodesic boundary.  Its boundary consists of the copies of the free face.  For the
right-angled dodecahedron the manifold is compact and connected.

## Main definitions and results

* `ComparisonTheorems.RightAngled.atlas`: the atlas of half-space charts on the glued space.
* `ComparisonTheorems.RightAngled.boundary_atlas`: the boundary.
* `ComparisonTheorems.RightAngled.dodecahedralManifold`: a compact example.
-/

open Hyperbolic Hyperbolic.Wall Set Topology

noncomputable section

namespace ComparisonTheorems.RightAngled

open GeodesicBoundary (IsClosedHalfSpace)

variable {ι : Type*} {u : ι → Wall} {b : ι}

/-- An isometry carries the half-space `0 ≤ Re z` to the positive side of a given plane. -/
theorem exists_value_nonneg_iff (v : Wall) : ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace,
    ∀ p, (0 ≤ v.value (g p) ↔ 0 ≤ p.z.re) ∧ (v.value (g p) = 0 ↔ p.z.re = 0) := by
  obtain ⟨g, hg⟩ := exists_value_apply_eq v ⟨0, 1, 0, by simp⟩
  refine ⟨g, fun p => ?_⟩
  have ht := p.t_pos
  have h : v.value (g p) = 2 / p.t * p.z.re := by
    rw [hg]
    simp only [value, coordW, coordN, coordD, map_one, zero_mul, one_mul, Complex.div_ofReal_re,
      zero_add, add_zero]
    ring
  rw [h]
  exact ⟨mul_nonneg_iff_of_pos_left (by positivity), mul_eq_zero_iff_left (by positivity)⟩

/-- The positive side of an oriented plane is the image of the standard half-space. -/
theorem exists_image_side_eq (v : Wall) :
    ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, {p | 0 ≤ v.value p} = g '' {p | 0 ≤ p.z.re} := by
  obtain ⟨g, hg⟩ := exists_value_nonneg_iff v
  refine ⟨g, Subset.antisymm (fun p hp => ⟨g.symm p, (hg _).1.1 ?_, g.apply_symm_apply p⟩) ?_⟩
  · rwa [g.apply_symm_apply]
  · rintro _ ⟨q, hq, rfl⟩
    exact (hg q).1.2 hq

/-- **The atlas of the glued space.** -/
def atlas [Fintype ι] (b : ι) (hu : IsRightAngled u) : GeodesicBoundary.Atlas (space u b) where
  atlas := range fun x₀ => (chart hu x₀).toPartialEquiv
  isOpen_source := by
    rintro _ ⟨x₀, rfl⟩
    exact isOpen_chartSource hu x₀
  continuousOn := by
    rintro _ ⟨x₀, rfl⟩
    exact (chart hu x₀).continuousOn
  continuousOn_symm := by
    rintro _ ⟨x₀, rfl⟩
    exact (chart hu x₀).continuousOn_symm
  exists_mem_source x := ⟨_, ⟨x, rfl⟩, mem_chartSource x⟩
  transition := by
    rintro _ ⟨x₀, rfl⟩ _ ⟨x₁, rfl⟩ x hx
    obtain ⟨g, hg⟩ := exists_chart_eq hu x₀ x₁
    exact ⟨g, Filter.eventually_of_mem
      (((isOpen_chartSource hu x₀).inter (isOpen_chartSource hu x₁)).mem_nhds hx) hg⟩
  exists_halfSpace := by
    rintro _ ⟨x₀, rfl⟩
    exact ⟨_, exists_image_side_eq (u b), _, isOpen_chartDomain hu x₀, rfl⟩

/-- The plane is the frontier of its positive side. -/
theorem mem_frontier_iff (v : Wall) (p : UpperHalfSpace) :
    p ∈ frontier {p | 0 ≤ v.value p} ↔ v.value p = 0 := by
  have hc : IsClosed {p | 0 ≤ v.value p} := isClosed_le continuous_const (continuous_value v)
  constructor
  · intro hp
    refine le_antisymm (not_lt.1 fun h => hp.2 ?_) (hc.frontier_subset hp)
    exact mem_interior.2 ⟨{p | 0 < v.value p}, fun q (hq : 0 < v.value q) => hq.le,
      isOpen_lt continuous_const (continuous_value v), h⟩
  · intro hp
    refine ⟨subset_closure hp.ge, fun h => ?_⟩
    obtain ⟨g, hg⟩ := exists_value_nonneg_iff v
    obtain ⟨q, rfl⟩ := g.surjective p
    refine GeodesicBoundary.side_notMem_nhds ((hg q).2.1 hp) ?_
    filter_upwards [g.continuous.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.1 h)]
      with r hr using (hg r).1.1 hr

/-- The boundary of the glued space consists of the copies of the free face. -/
theorem boundary_atlas [Fintype ι] (hu : IsRightAngled u) :
    (atlas b hu).boundary = {x | x.1.2 b = 0} := by
  ext x
  constructor
  · rintro ⟨_, ⟨x₀, rfl⟩, hx, P, hP, ⟨U, hU, h⟩, hxP⟩
    have hJ := isOrthogonal_faces hu x₀
    have hxt : chart hu x₀ x ∈ chartDomain x₀ ∩ {z | 0 ≤ (u b).value z} :=
      (chart hu x₀).map_source hx
    -- the image of the point is not an inner point of the image of the chart
    have h0 : (u b).value (unfold u (faces x₀) x) = 0 := by
      refine le_antisymm (not_lt.1 fun h0 => hxP.2 ?_) hxt.2
      have h1 : (chart hu x₀).target ∈ 𝓝 (chart hu x₀ x) :=
        Filter.inter_mem ((isOpen_chartDomain hu x₀).mem_nhds hxt.1)
          ((isOpen_lt continuous_const (continuous_value (u b))).mem_nhds h0 |>
            Filter.mem_of_superset <| fun q (hq : 0 < (u b).value q) => hq.le)
      rw [h] at h1
      exact mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset h1 inter_subset_right)
    by_cases hb : b ∈ faces x₀
    · rw [value_unfold hJ x.2.1 hb] at h0
      simpa using h0
    · exact absurd h0 (hx.2 hb).ne'
  · intro hx
    refine ⟨_, ⟨x, rfl⟩, mem_chartSource x, _, exists_image_side_eq (u b),
      ⟨_, isOpen_chartDomain hu x, rfl⟩, (mem_frontier_iff _ _).2 ?_⟩
    change (u b).value (unfold u (faces x) x) = 0
    rw [unfold_self, ← x.2.1, show x.1.2 b = 0 from hx, sq, mul_zero]

/-- The copies of the right-angled dodecahedron, glued along all faces but one. -/
abbrev DodecahedralSpace : Type := space dodecahedron (0, true, true)

/-- The copies of the dodecahedron form a compact space. -/
instance : CompactSpace DodecahedralSpace :=
  isCompact_iff_compactSpace.1 (isCompact_space isCompact_dodecahedron)

/-- **A compact hyperbolic 3-manifold with totally geodesic boundary**, from copies of the
right-angled dodecahedron. -/
def dodecahedralManifold : GeodesicBoundary.HyperbolicManifold DodecahedralSpace where
  toAtlas := atlas _ isRightAngled_dodecahedron
  connectedSpace := isConnected_iff_connectedSpace.1
    ⟨⟨_, sheet_mem (ε := 1) rfl fun i => (value_centre_pos i).le⟩,
      isPreconnected_space value_centre_pos fun _ _ h => (inner_dodecahedron h).elim le_of_eq
        fun h => by linarith⟩
  t2Space := inferInstance
  secondCountableTopology := inferInstance
  boundary_nonempty := by
    obtain ⟨p, hp, h⟩ := exists_value_eq_zero value_centre_pos
      (fun _ _ h => (inner_dodecahedron h).elim le_of_eq fun h => by linarith) (0, true, true)
    rw [boundary_atlas]
    exact ⟨⟨_, sheet_mem (ε := 1) rfl h⟩, by simp [sheet, hp]⟩

end ComparisonTheorems.RightAngled
