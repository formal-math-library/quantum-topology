/-
Tests for two-sided surfaces.
-/
import Canon.Manifold3.TwoSided
import Canon.Lemmas.Manifold3.BicollarNhd
import Canon.Lemmas.Manifold3.BicollarNhdExamples
import Canon.Lemmas.Manifold3.Moebius
import Canon.Lemmas.TopManifold.Boundary

/-!
# Tests for `Manifold3.IsTwoSided`

* Forms of the definition: the boundary clause point by point, the case of an empty boundary,
  open product neighbourhoods `X × ℝ`, and the form with the boundary of the surface: for a
  surface with boundary that has a bicollar neighbourhood, the part of the surface in the
  boundary of the ambient space is the boundary of the surface.  For a compact subset the
  boundary clause can always be arranged by thinning the bicollar neighbourhood.
* Properties: invariance under homeomorphisms, thin bicollar neighbourhoods, disjoint bicollar
  neighbourhoods of disjoint compact subsets, open bicollar neighbourhoods, the levels.
* Examples: the round sphere in 3-space; a half-plane in the closed half-space and a meridian
  disc of the solid torus, properly embedded surfaces with boundary.
* Non-examples: the Möbius band in the solid torus, a point of 3-space, a flat closed disc in
  the interior of a 3-manifold, the boundary plane of the closed half-space, the whole space.
-/

namespace TwoSidedSanity

open Set Topology Metric Manifold3

variable {M : Type*} [TopologicalSpace M]

/-- The middle parameter `0` of the interval `[-1, 1]`. -/
def mid : Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩

/-! ### Forms of the definition -/

/-- The boundary clause, point by point: a subset is two-sided exactly when it has a bicollar
neighbourhood `h` that sends `(x, t)` to a boundary point of `M` if and only if `x` is a boundary
point of `M`. -/
theorem isTwoSided_iff_forall_mem_iff (S : Set M) :
    IsTwoSided S ↔ ∃ h : S × Icc (-1 : ℝ) 1 → M, IsEmbedding h ∧ (∀ x : S, h (x, mid) = x) ∧
      range h ∈ 𝓝ˢ S ∧ ∀ (x : S) (t : Icc (-1 : ℝ) 1),
        h (x, t) ∈ TopManifold.boundary 3 M ↔ (x : M) ∈ TopManifold.boundary 3 M := by
  constructor
  · rintro ⟨h, hh, h0, hn, hB⟩
    exact ⟨h, hh, fun x => h0 x mid rfl, hn, (image_fst_mem_eq_range_inter_iff hh.injective).1 hB⟩
  · rintro ⟨h, hh, h0, hn, hB⟩
    refine ⟨h, hh, ?_, hn, (image_fst_mem_eq_range_inter_iff hh.injective).2 hB⟩
    intro x t ht
    have : t = mid := Subtype.ext ht
    rw [this]
    exact h0 x

/-- In a space without boundary points a subset is two-sided exactly when it has a bicollar
neighbourhood: the boundary clause is void. -/
theorem isTwoSided_iff_of_boundary_eq_empty (hM : TopManifold.boundary 3 M = ∅) (S : Set M) :
    IsTwoSided S ↔ ∃ h : S × Icc (-1 : ℝ) 1 → M, IsEmbedding h ∧ (∀ x : S, h (x, mid) = x) ∧
      range h ∈ 𝓝ˢ S := by
  rw [isTwoSided_iff_forall_mem_iff, hM]
  constructor
  · rintro ⟨h, hh, h0, hn, -⟩
    exact ⟨h, hh, h0, hn⟩
  · rintro ⟨h, hh, h0, hn⟩
    exact ⟨h, hh, h0, hn, fun _ _ => by simp⟩

/-- The zero level of an open embedding of a product `X × ℝ` is two-sided: an open product
neighbourhood gives a bicollar neighbourhood, and it is compatible with the boundary because the
translations of the factor `ℝ` preserve the boundary of `X × ℝ`. -/
theorem isTwoSided_of_isOpenEmbedding_real {X : Type*} [TopologicalSpace X] {c : X × ℝ → M}
    (hc : IsOpenEmbedding c) : IsTwoSided (range fun x => c (x, 0)) := by
  refine exists_bicollarNhd_of_isOpenEmbedding_real hc fun x t => ?_
  rw [TopManifold.mem_boundary_iff_of_isOpenEmbedding hc,
    TopManifold.mem_boundary_iff_of_isOpenEmbedding hc]
  have h := TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 3)
    ((Homeomorph.refl X).prodCongr (Homeomorph.addRight t)).isOpenEmbedding (x, 0)
  simpa using h

/-- The part of a two-sided surface in the boundary is its boundary: if `S` is two-sided in `M`
and a point `x` of `S` has a neighbourhood in `S` homeomorphic to an open subset of the closed
half-plane, then `x` is a boundary point of `M` exactly when it is a boundary point of the
surface `S`. -/
theorem mem_boundary_iff_of_isTwoSided {S : Set M} (h : IsTwoSided S) (x : S)
    (hx : ∃ ψ : OpenPartialHomeomorph S (EuclideanHalfSpace 2), x ∈ ψ.source) :
    (x : M) ∈ TopManifold.boundary 3 M ↔ x ∈ TopManifold.boundary 2 S := by
  obtain ⟨b, hb, h0, hn, -⟩ := h
  exact mem_boundary_three_iff_of_bicollarNhd hb h0 hn x hx

/-- For a surface with boundary `S`, every point of which has a neighbourhood homeomorphic to an
open subset of the closed half-plane, two-sidedness is the condition on the boundary `∂S` of the
surface: `S` has a bicollar neighbourhood `h` with `h (∂S × [-1, 1]) = h (S × [-1, 1]) ∩ ∂M`. -/
theorem isTwoSided_iff_image_boundary_prod {S : Set M}
    (hS : ∀ x : S, ∃ ψ : OpenPartialHomeomorph S (EuclideanHalfSpace 2), x ∈ ψ.source) :
    IsTwoSided S ↔ ∃ h : S × Icc (-1 : ℝ) 1 → M, IsEmbedding h ∧ (∀ x : S, h (x, mid) = x) ∧
      range h ∈ 𝓝ˢ S ∧
      h '' {p | p.1 ∈ TopManifold.boundary 2 S} = range h ∩ TopManifold.boundary 3 M := by
  have key : ∀ h : S × Icc (-1 : ℝ) 1 → M, IsEmbedding h → (∀ x : S, h (x, mid) = x) →
      range h ∈ 𝓝ˢ S → {p : S × Icc (-1 : ℝ) 1 | (p.1 : M) ∈ TopManifold.boundary 3 M} =
        {p | p.1 ∈ TopManifold.boundary 2 S} := by
    intro h hh h0 hn
    ext p
    refine mem_boundary_three_iff_of_bicollarNhd hh ?_ hn p.1 (hS p.1)
    intro x t ht
    have : t = mid := Subtype.ext ht
    rw [this]
    exact h0 x
  constructor
  · rintro ⟨h, hh, h0, hn, hB⟩
    refine ⟨h, hh, fun x => h0 x mid rfl, hn, ?_⟩
    rw [← key h hh (fun x => h0 x mid rfl) hn]
    exact hB
  · rintro ⟨h, hh, h0, hn, hB⟩
    refine ⟨h, hh, ?_, hn, ?_⟩
    · intro x t ht
      have : t = mid := Subtype.ext ht
      rw [this]
      exact h0 x
    · rw [key h hh h0 hn]
      exact hB

/-- For a compact subset the clause on the boundary costs nothing: a compact subset is two-sided
as soon as it has a bicollar neighbourhood at all, since a thinner bicollar neighbourhood is then
compatible with the boundary.  So for compact subsets the clause normalises the bicollar
neighbourhood and does not restrict the subset. -/
theorem isTwoSided_iff_exists_nhds_of_isCompact {S : Set M} (hS : IsCompact S) :
    IsTwoSided S ↔ ∃ h : S × Icc (-1 : ℝ) 1 → M, IsEmbedding h ∧ (∀ x : S, h (x, mid) = x) ∧
      range h ∈ 𝓝ˢ S := by
  constructor
  · rintro ⟨h, hh, h0, hn, -⟩
    exact ⟨h, hh, fun x => h0 x mid rfl, hn⟩
  · rintro ⟨h, hh, h0, hn⟩
    have h0' : ∀ (x : S) (t : Icc (-1 : ℝ) 1), (t : ℝ) = 0 → h (x, t) = x := by
      intro x t ht
      have : t = mid := Subtype.ext ht
      rw [this]
      exact h0 x
    obtain ⟨c, hc, hc0⟩ := exists_isOpenEmbedding_real_of_bicollarNhd hS hh h0' hn
    have h2 := isTwoSided_of_isOpenEmbedding_real hc
    have hr : (range fun x : S => c (x, 0)) = S := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        show c (x, 0) ∈ S
        rw [hc0]
        exact x.2
      · intro hy
        exact ⟨⟨y, hy⟩, hc0 ⟨y, hy⟩⟩
    rwa [hr] at h2

/-- The empty subset is two-sided, by the empty bicollar neighbourhood. -/
theorem isTwoSided_empty : IsTwoSided (∅ : Set M) := by
  refine ⟨fun p => p.1.2.elim, ?_, fun x => x.2.elim, ?_, ?_⟩
  · exact IsEmbedding.of_subsingleton _
  · rw [nhdsSet_empty]
    exact Filter.mem_bot
  · ext y
    constructor
    · rintro ⟨p, -, -⟩
      exact p.1.2.elim
    · rintro ⟨⟨p, -⟩, -⟩
      exact p.1.2.elim

/-! ### Properties -/

/-- A homeomorphism of the ambient spaces carries a two-sided subset to a two-sided subset. -/
theorem isTwoSided_image_homeomorph {N : Type*} [TopologicalSpace N] (e : M ≃ₜ N) {S : Set M}
    (h : IsTwoSided S) : IsTwoSided (e '' S) := by
  have := exists_bicollarNhd_image_homeomorph e h
  rw [TopManifold.image_boundary] at this
  exact this

/-- Two-sidedness is invariant under homeomorphisms of the ambient space. -/
theorem isTwoSided_image_homeomorph_iff {N : Type*} [TopologicalSpace N] (e : M ≃ₜ N)
    (S : Set M) : IsTwoSided (e '' S) ↔ IsTwoSided S := by
  refine ⟨fun h => ?_, isTwoSided_image_homeomorph e⟩
  have := isTwoSided_image_homeomorph e.symm h
  rwa [← image_comp, e.symm_comp_self, image_id] at this

/-- The bicollar neighbourhood of a compact two-sided subset can be chosen inside any open set
that contains the subset: bicollar neighbourhoods can be made thin. -/
theorem exists_subset_of_isTwoSided {S : Set M} (hS : IsCompact S) (h : IsTwoSided S)
    {U : Set M} (hU : IsOpen U) (hSU : S ⊆ U) :
    ∃ h : S × Icc (-1 : ℝ) 1 → M, IsEmbedding h ∧ (∀ x : S, h (x, mid) = x) ∧ range h ∈ 𝓝ˢ S ∧
      h '' {p | (p.1 : M) ∈ TopManifold.boundary 3 M} = range h ∩ TopManifold.boundary 3 M ∧
      range h ⊆ U := by
  obtain ⟨b, hb, h0, hn, hB, hbU⟩ := exists_bicollarNhd_subset_of_isOpen hS h hU hSU
  exact ⟨b, hb, fun x => h0 x mid rfl, hn, hB, hbU⟩

/-- The open part `h (S × (-1, 1))` of a bicollar neighbourhood of a two-sided subset is again a
neighbourhood of the subset. -/
theorem exists_image_Ioo_mem_nhdsSet_of_isTwoSided {S : Set M} (h : IsTwoSided S) :
    ∃ h : S × Icc (-1 : ℝ) 1 → M, IsEmbedding h ∧ (∀ x : S, h (x, mid) = x) ∧
      h '' {p | (p.2 : ℝ) ∈ Ioo (-1 : ℝ) 1} ∈ 𝓝ˢ S := by
  obtain ⟨b, hb, h0, hn, -⟩ := h
  exact ⟨b, hb, fun x => h0 x mid rfl, image_Ioo_mem_nhdsSet hb h0 hn one_pos⟩

/-- Two disjoint compact two-sided subsets of a Hausdorff space have disjoint bicollar
neighbourhoods: the bicollar neighbourhoods of the components of a surface become pairwise
disjoint after thinning. -/
theorem exists_disjoint_of_isTwoSided [T2Space M] {S T : Set M} (hS : IsCompact S)
    (hT : IsCompact T) (hST : Disjoint S T) (h₁ : IsTwoSided S) (h₂ : IsTwoSided T) :
    ∃ (h : S × Icc (-1 : ℝ) 1 → M) (k : T × Icc (-1 : ℝ) 1 → M),
      (IsEmbedding h ∧ (∀ x : S, h (x, mid) = x) ∧ range h ∈ 𝓝ˢ S ∧
        h '' {p | (p.1 : M) ∈ TopManifold.boundary 3 M} = range h ∩ TopManifold.boundary 3 M) ∧
      (IsEmbedding k ∧ (∀ x : T, k (x, mid) = x) ∧ range k ∈ 𝓝ˢ T ∧
        k '' {p | (p.1 : M) ∈ TopManifold.boundary 3 M} = range k ∩ TopManifold.boundary 3 M) ∧
      Disjoint (range h) (range k) := by
  obtain ⟨U, V, hU, hV, hSU, hTV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact hS hT hST
  obtain ⟨h, hh, hmid, hn, hB, hhU⟩ := exists_subset_of_isTwoSided hS h₁ hU hSU
  obtain ⟨k, hk, kmid, kn, kB, hkV⟩ := exists_subset_of_isTwoSided hT h₂ hV hTV
  exact ⟨h, k, ⟨hh, hmid, hn, hB⟩, ⟨hk, kmid, kn, kB⟩, hUV.mono hhU hkV⟩

/-- The levels `h (S × {t})` of a bicollar neighbourhood of a two-sided subset `S` are pairwise
disjoint, the middle level is `S`, and the levels with `-1 < t < 1` fill up the open bicollar
neighbourhood `h (S × (-1, 1))`. -/
theorem exists_levels_of_isTwoSided {S : Set M} (h : IsTwoSided S) :
    ∃ h : S × Icc (-1 : ℝ) 1 → M, IsEmbedding h ∧ range h ∈ 𝓝ˢ S ∧ h '' {p | p.2 = mid} = S ∧
      (∀ s t : Icc (-1 : ℝ) 1, s ≠ t → Disjoint (h '' {p | p.2 = s}) (h '' {p | p.2 = t})) ∧
      ⋃ t ∈ {t : Icc (-1 : ℝ) 1 | (t : ℝ) ∈ Ioo (-1 : ℝ) 1}, h '' {p | p.2 = t} =
        h '' {p | (p.2 : ℝ) ∈ Ioo (-1 : ℝ) 1} := by
  obtain ⟨b, hb, h0, hn, -⟩ := h
  refine ⟨b, hb, hn, ?_, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hp' : p.2 = mid := hp
      have : b p = b (p.1, mid) := by rw [← hp']
      rw [this, h0 p.1 mid rfl]
      exact p.1.2
    · intro hy
      exact ⟨(⟨y, hy⟩, mid), rfl, h0 ⟨y, hy⟩ mid rfl⟩
  · intro s t hst
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hpq⟩
    have hp' : p.2 = s := hp
    have hq' : q.2 = t := hq
    have := congrArg Prod.snd (hb.injective hpq)
    exact hst (by rw [← hp', ← hq', this])
  · ext y
    simp only [mem_iUnion, mem_image, mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨t, ht, p, hp, rfl⟩
      exact ⟨p, by rw [hp]; exact ht, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.2, hp, p, rfl, rfl⟩

/-! ### Examples -/

/-- The round unit sphere of Euclidean 3-space. -/
def roundSphere : Set (EuclideanSpace ℝ (Fin 3)) :=
  sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The round unit sphere is two-sided in Euclidean 3-space. -/
theorem isTwoSided_sphere : IsTwoSided roundSphere := by
  change IsTwoSided (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  obtain ⟨h, hh, h0, hn⟩ := exists_bicollarNhd_sphere (EuclideanSpace ℝ (Fin 3))
  refine ⟨h, hh, h0, hn, ?_⟩
  rw [TopManifold.boundary_euclideanSpace]
  simp

/-- The half-plane `{x₁ = 0}` of the closed half-space `{x₀ ≥ 0}` of 3-space. -/
def halfPlane : Set (EuclideanHalfSpace 3) :=
  {p : EuclideanHalfSpace 3 | p.1 1 = 0}

/-- In the closed half-space `{x₀ ≥ 0}` of 3-space, whose boundary is the plane `{x₀ = 0}`, the
half-plane `{x₁ = 0}` is two-sided: it is a properly embedded surface, and its bicollar
neighbourhood `{-1 ≤ x₁ ≤ 1}` meets the boundary plane in the product of the edge `{x₀ = x₁ = 0}`
of the half-plane with `[-1, 1]`. -/
theorem isTwoSided_halfPlane : IsTwoSided halfPlane := by
  change IsTwoSided {p : EuclideanHalfSpace 3 | p.1 1 = 0}
  obtain ⟨h, hh, h0, hn, hc⟩ := exists_bicollarNhd_halfPlane
  refine ⟨h, hh, h0, hn, ?_⟩
  rw [image_fst_mem_eq_range_inter_iff hh.injective, TopManifold.boundary_halfSpace]
  intro x t
  change (h (x, t)).1 0 = 0 ↔ x.1.1 0 = 0
  rw [hc]

/-- The meridian disc `D² × {1}` of the solid torus `D² × S¹`, the product of the closed unit disc
of the complex plane with the circle. -/
def meridianDisc : Set (closedBall (0 : ℂ) 1 × Circle) :=
  {p : closedBall (0 : ℂ) 1 × Circle | p.2 = 1}

/-- A meridian disc `D² × {1}` of the solid torus `D² × S¹`, whose boundary is the torus
`‖z‖ = 1`, is two-sided: its bicollar neighbourhood `D² × (arc of the circle)` meets the boundary
torus in the product of the boundary circle of the disc with `[-1, 1]`. -/
theorem isTwoSided_meridianDisc : IsTwoSided meridianDisc := by
  change IsTwoSided {p : closedBall (0 : ℂ) 1 × Circle | p.2 = 1}
  obtain ⟨h, hh, h0, hn, hc⟩ := exists_bicollarNhd_slice_circle (closedBall (0 : ℂ) 1)
  refine ⟨h, hh, h0, hn, ?_⟩
  rw [image_fst_mem_eq_range_inter_iff hh.injective, TopManifold.boundary_solidTorus]
  intro x t
  change ‖((h (x, t)).1 : ℂ)‖ = 1 ↔ ‖(x.1.1 : ℂ)‖ = 1
  rw [hc]

/-! ### Non-examples -/

/-- The Möbius band in the solid torus `D² × S¹`: the points `(z, w)` with `z = r u` and `w = u²`
for a real number `r` and a point `u` of the circle.  Its fibre over `u²` is the diameter of the
disc spanned by `u`, which turns by half a turn as `u²` goes once around the circle. -/
def moebiusBandInSolidTorus : Set (closedBall (0 : ℂ) 1 × Circle) :=
  {p | ((p.1 : ℂ), p.2) ∈ range fun q : ℝ × Circle => ((q.1 : ℂ) * (q.2 : ℂ), q.2 ^ 2)}

/-- The Möbius band in the solid torus is not two-sided: it is a one-sided surface. -/
theorem not_isTwoSided_moebiusBand : ¬ IsTwoSided moebiusBandInSolidTorus :=
  moebiusBandIn_not_twoSided (by simp) _

/-- A point of Euclidean 3-space is not two-sided: an arc through the point is not a
neighbourhood of it. -/
theorem not_isTwoSided_singleton (x : EuclideanSpace ℝ (Fin 3)) :
    ¬ IsTwoSided ({x} : Set (EuclideanSpace ℝ (Fin 3))) := by
  rintro ⟨h, hh, h0, hn, -⟩
  have hx : x ∈ ({x} : Set (EuclideanSpace ℝ (Fin 3))) := rfl
  let γ : Icc (-1 : ℝ) 1 → EuclideanSpace ℝ (Fin 3) := fun t => h (⟨x, hx⟩, t)
  have hγ : IsEmbedding γ := hh.comp (isEmbedding_prodMkRight _)
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  apply not_mem_nhds_range_of_isEmbedding_Icc hrank hγ
  have hγ0 : γ ⟨0, by norm_num⟩ = x := h0 ⟨x, hx⟩ _ rfl
  rw [hγ0]
  have hr : range h = range γ := by
    ext y
    constructor
    · rintro ⟨⟨⟨x', hx'⟩, t⟩, rfl⟩
      have : x' = x := hx'
      subst this
      exact ⟨t, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨_, rfl⟩
  rw [← hr]
  exact nhds_le_nhdsSet hx hn

/-- A flat closed disc in the open solid torus `ℂ × S¹`, a 3-manifold without boundary: the disc
`‖z‖ ≤ 1` in the slice over the point `1` of the circle. -/
def flatDisc : Set (ℂ × Circle) :=
  closedBall (0 : ℂ) 1 ×ˢ {1}

/-- A flat closed disc in the interior of a 3-manifold is not two-sided: near a point of its edge
no product of the disc with `[-1, 1]`, with the disc as middle level, fills a neighbourhood.  A
compact surface with boundary must have its boundary on the boundary of the manifold to be
two-sided. -/
theorem not_isTwoSided_flatDisc : ¬ IsTwoSided flatDisc := by
  intro h
  have hM : TopManifold.boundary 3 (ℂ × Circle) = ∅ :=
    TopManifold.boundary_eq_empty_of_forall_exists_chart fun p =>
      TopManifold.exists_chart_prod (k := 2) (m := 1)
        ⟨Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph, mem_univ _⟩
        (TopManifold.exists_chart_circle p.2)
  let e : flatDisc ≃ₜ closedBall (0 : ℂ) 1 :=
    (Homeomorph.Set.prod (closedBall (0 : ℂ) 1) ({1} : Set Circle)).trans
      (Homeomorph.prodUnique _ _)
  let z₀ : closedBall (0 : ℂ) 1 := ⟨1, by simp⟩
  obtain ⟨Φ, hΦ⟩ := exists_complexClosedBall_chart z₀
  have hchart : ∃ ψ : OpenPartialHomeomorph flatDisc (EuclideanHalfSpace 2),
      e.symm z₀ ∈ ψ.source :=
    ⟨e.transOpenPartialHomeomorph Φ, by simpa using hΦ⟩
  have key := mem_boundary_iff_of_isTwoSided h (e.symm z₀) hchart
  rw [hM] at key
  have hb : e.symm z₀ ∈ TopManifold.boundary 2 flatDisc := by
    rw [← TopManifold.preimage_boundary e, mem_preimage, Homeomorph.apply_symm_apply,
      TopManifold.boundary_complexClosedBall]
    show ‖((z₀ : closedBall (0 : ℂ) 1) : ℂ)‖ = 1
    simp [z₀]
  exact (key.2 hb).elim

/-- A nonempty subset of the boundary is not two-sided when the boundary has empty interior: the
boundary of a manifold has a collar on one side only. -/
theorem not_isTwoSided_of_subset_boundary {S : Set M} (hS : S ⊆ TopManifold.boundary 3 M)
    (hne : S.Nonempty) (hM : interior (TopManifold.boundary 3 M) = ∅) : ¬ IsTwoSided S :=
  not_exists_bicollarNhd_of_subset hS hne hM

/-- The boundary plane `{x₀ = 0}` of the closed half-space `{x₀ ≥ 0}` of 3-space. -/
def boundaryPlane : Set (EuclideanHalfSpace 3) :=
  {p : EuclideanHalfSpace 3 | p.1 0 = 0}

/-- The boundary plane `{x₀ = 0}` of the closed half-space of 3-space is not two-sided. -/
theorem not_isTwoSided_boundaryPlane : ¬ IsTwoSided boundaryPlane := by
  apply not_isTwoSided_of_subset_boundary
  · rw [TopManifold.boundary_halfSpace]
    exact Subset.rfl
  · exact ⟨⟨0, by simp⟩, by simp [boundaryPlane]⟩
  · rw [TopManifold.boundary_halfSpace]
    exact interior_coord_zero_euclideanHalfSpace 3

/-- The whole of a nonempty space is not two-sided. -/
theorem not_isTwoSided_univ [Nonempty M] : ¬ IsTwoSided (univ : Set M) := by
  rintro ⟨h, hh, h0, -, -⟩
  exact not_exists_bicollar_univ ⟨h, hh.injective, h0⟩

end TwoSidedSanity
