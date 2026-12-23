import Canon.Lemmas.StatementNotions.PLPolytope.Facets

/-!
# Sweeping over the facets of a polytope

Let the facets of a polytope be ordered by a linear function on the vertices of the dual polytope.
The union of the facets before a given one is a manifold; it meets the next facet in a manifold
which lies in the boundaries of both.

## Main definitions

* `PLBlob.sweep P S u c`: the union of the facets that come before `c`.

## Main results

* `PLBlob.IsFacetSystem.isLocallyCube_sweep`: it is locally a cube.
* `PLBlob.IsFacetSystem.isLocallyCube_seam`: so is its intersection with the next facet.
* `PLBlob.IsFacetSystem.seam_subset_boundary_sweep`,
  `PLBlob.IsFacetSystem.seam_subset_boundary_facet`: the intersection lies in both boundaries.
-/

open Filter Set Topology

noncomputable section

namespace PLBlob

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

section Germ

variable {A B : Set V} {x : V}

omit [NormedSpace ℝ V] in
theorem inter_mem_nhdsWithin_of_eventually (h : ∀ᶠ z in 𝓝 x, z ∈ A ↔ z ∈ B) :
    A ∩ B ∈ 𝓝[A] x := by
  filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with z hz hzA using ⟨hzA, hz.1 hzA⟩

/-- Being locally a cube only depends on the set near the point. -/
theorem IsLocallyCube.congr (hB : IsLocallyCube k B x) (hx : x ∈ A)
    (h : ∀ᶠ z in 𝓝 x, z ∈ A ↔ z ∈ B) : IsLocallyCube k A x := by
  have h' := inter_mem_nhdsWithin_of_eventually (h.mono fun _ => Iff.symm)
  rw [inter_comm] at h'
  exact .of_germ inter_subset_left (inter_mem_nhdsWithin_of_eventually h) (.refl _)
    ⟨hx, h.self_of_nhds.1 hx⟩ inter_subset_right h' hB

omit [NormedSpace ℝ V] in
/-- Being a boundary point only depends on the set near the point. -/
theorem mem_boundarySet_congr [NeZero k] (hB : x ∈ boundarySet k B) (hx : x ∈ A)
    (h : ∀ᶠ z in 𝓝 x, z ∈ A ↔ z ∈ B) : x ∈ boundarySet k A := by
  have h' := inter_mem_nhdsWithin_of_eventually (h.mono fun _ => Iff.symm)
  rw [inter_comm] at h'
  exact (mem_boundarySet_iff_of_germ inter_subset_left inter_subset_right (.refl _)
    ⟨x, hx, h.self_of_nhds.1 hx⟩ (inter_mem_nhdsWithin_of_eventually h) h').2 hB

end Germ

variable {P : Set V} {o u : V} {S : Finset (V →ᵃ[ℝ] ℝ)} {l : V →ᵃ[ℝ] ℝ} {c : ℝ}

/-- The union of the facets that come before `c`. -/
def sweep (P : Set V) (S : Finset (V →ᵃ[ℝ] ℝ)) (u : V) (c : ℝ) : Set V :=
  {x ∈ P | ∃ l ∈ S, l.linear u < c ∧ l x = 0}

namespace IsFacetSystem

/-- The direction in which the facets before `c` are seen from below near the point `x`. -/
theorem linear_direction (h : IsFacetSystem P o S) (hl : l ∈ S) {x : V} (hlx : l x = 0) :
    l.linear (u + c • (x - o)) = l.linear u - c := by
  rw [map_add, map_smul, h.linear_sub hl, hlx, smul_eq_mul]
  ring

theorem direction_mem (ho : o ∈ P) (hu : u ∈ vectorSpan ℝ P) {x : V} (hx : x ∈ P) :
    u + c • (x - o) ∈ vectorSpan ℝ P :=
  add_mem hu (Submodule.smul_mem _ c (vsub_mem_vectorSpan ℝ hx ho))

theorem direction_ne_zero (h : IsFacetSystem P o S) {x : V} (hx : x ∈ sweep P S u c) :
    u + c • (x - o) ≠ 0 := fun h0 => by
  obtain ⟨-, l, hl, hlu, hlx⟩ := hx
  have := h.linear_direction (u := u) (c := c) hl hlx
  rw [h0, map_zero] at this
  linarith

variable [FiniteDimensional ℝ V]

theorem eventually_mem_sweep_iff (h : IsFacetSystem P o S) (ho : o ∈ P) (hu : u ∈ vectorSpan ℝ P)
    {x : V} (hx : x ∈ P) :
    ∀ᶠ z in 𝓝 x, z ∈ sweep P S u c ↔ z ∈ top (u + c • (x - o)) P :=
  eventually_mem_top_iff (J := {l | l.linear u < c}) h.mem_iff
    (fun z hz t => by
      rw [add_comm]
      exact vadd_mem_affineSpan_of_mem_affineSpan_of_mem_vectorSpan hz
        (Submodule.smul_mem _ t (direction_mem ho hu hx)))
    fun l hl hlx => by rw [h.linear_direction hl hlx, sub_neg]; rfl

/-- The union of the facets before `c` is locally a cube. -/
theorem isLocallyCube_sweep (h : IsFacetSystem P o S) (hP : IsPolytope P) (ho : o ∈ P)
    (hk : Module.finrank ℝ (vectorSpan ℝ P) = k + 1) (hu : u ∈ vectorSpan ℝ P) {x : V}
    (hx : x ∈ sweep P S u c) : IsLocallyCube k (sweep P S u c) x := by
  have hg := h.eventually_mem_sweep_iff (c := c) ho hu hx.1
  exact .congr ⟨_, subset_rfl, self_mem_nhdsWithin, hP.nonempty_plHomeo_top ⟨o, ho⟩ hk
    (direction_mem ho hu hx.1) (h.direction_ne_zero hx)⟩ hx hg

theorem eventually_mem_seam_iff (h : IsFacetSystem P o S) (ho : o ∈ P) (hl : l ∈ S)
    (hu : u ∈ vectorSpan ℝ P) {x : V} (hx : x ∈ P) (hlx : l x = 0) :
    ∀ᶠ z in 𝓝 x, z ∈ {x ∈ P | l x = 0} ∩ sweep P S u (l.linear u) ↔
      z ∈ top (u + l.linear u • (x - o)) {x ∈ P | l x = 0} := by
  have := eventually_mem_top_iff (J := {m | m.linear u < l.linear u}) (Q := {x ∈ P | l x = 0})
    (A := {x | x ∈ affineSpan ℝ P ∧ l x = 0}) (S := S) (w := u + l.linear u • (x - o)) (x := x)
    (fun z => by
      rw [mem_ofPred_eq, h.mem_iff, mem_ofPred_eq]
      tauto)
    (fun z hz t => by
      refine ⟨?_, by rw [affineMap_add_smul, hz.2, h.linear_direction hl hlx]; simp⟩
      rw [add_comm]
      exact vadd_mem_affineSpan_of_mem_affineSpan_of_mem_vectorSpan hz.1
        (Submodule.smul_mem _ t (direction_mem ho hu hx)))
    fun m hm hmx => by rw [h.linear_direction hm hmx, sub_neg]; rfl
  filter_upwards [this] with z hz
  rw [← hz]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.1.1, h.2⟩⟩

/-- The union of the facets before a given one meets this facet in a set that is locally a cube. -/
theorem isLocallyCube_seam (h : IsFacetSystem P o S) (hP : IsPolytope P) (ho : o ∈ P) (hl : l ∈ S)
    (hk : Module.finrank ℝ (vectorSpan ℝ P) = k + 2) (hu : u ∈ vectorSpan ℝ P) {x : V}
    (hx : x ∈ {x ∈ P | l x = 0} ∩ sweep P S u (l.linear u)) :
    IsLocallyCube k ({x ∈ P | l x = 0} ∩ sweep P S u (l.linear u)) x := by
  have hg := h.eventually_mem_seam_iff ho hl hu hx.1.1 hx.1.2
  have hF : IsPolytope {x ∈ P | l x = 0} := hP.inter (isPolyhedron_hyperplane l)
  have hk' := h.finrank_facet ho hl
  refine .congr ⟨_, subset_rfl, self_mem_nhdsWithin, hF.nonempty_plHomeo_top ⟨x, hx.1⟩
    (by omega) ?_ (h.direction_ne_zero hx.2)⟩ hx hg
  exact h.mem_vectorSpan_facet ho hl (direction_mem ho hu hx.1.1)
    (by rw [h.linear_direction hl hx.1.2, sub_self])

/-- The seam lies in the boundary of the next facet. -/
theorem seam_subset_boundary_facet (h : IsFacetSystem P o S) (hP : IsPolytope P) (ho : o ∈ P)
    (hl : l ∈ S) (hk : Module.finrank ℝ (vectorSpan ℝ P) = k + 2) :
    {x ∈ P | l x = 0} ∩ sweep P S u (l.linear u) ⊆ boundarySet (k + 1) {x ∈ P | l x = 0} := by
  rintro x ⟨hx, -, m, hm, hmu, hmx⟩
  have hF : IsPolytope {x ∈ P | l x = 0} := hP.inter (isPolyhedron_hyperplane l)
  have hk' := h.finrank_facet ho hl
  obtain ⟨z, hz, hlz, hmz⟩ := h.exists_pos ho hl
  exact (mem_boundarySet_iff_of_convex hF.convex hF.isCompact (by omega) hx).2
    ⟨m, hmx, fun y hy => h.nonneg hm hy.1, z, ⟨hz, hlz⟩, hmz m hm fun h => hmu.ne (by rw [h])⟩

/-- The seam lies in the boundary of the union of the facets before it. -/
theorem seam_subset_boundary_sweep (h : IsFacetSystem P o S) (hP : IsPolytope P) (ho : o ∈ P)
    (hl : l ∈ S) (hk : Module.finrank ℝ (vectorSpan ℝ P) = k + 2) (hu : u ∈ vectorSpan ℝ P) :
    {x ∈ P | l x = 0} ∩ sweep P S u (l.linear u) ⊆
      boundarySet (k + 1) (sweep P S u (l.linear u)) := by
  rintro x ⟨⟨hx, hlx⟩, hxs⟩
  have hg := h.eventually_mem_sweep_iff (c := l.linear u) ho hu hx
  exact mem_boundarySet_congr (hP.mem_boundarySet_top hk (direction_mem ho hu hx)
    (h.direction_ne_zero hxs) (hg.self_of_nhds.1 hxs) (by rw [h.linear_direction hl hlx, sub_self])
    (fun z hz => h.nonneg hl hz) hlx ho (by rw [h.apply_eq_one l hl]; simp)) hxs hg

end IsFacetSystem

end PLBlob

end
