/-
A homeomorphism of the ideal triangle that permutes the sides tends to the corresponding vertex at
every vertex.
-/
import Canon.Lemmas.Surface.IdealRealization.Cusp
import Canon.Lemmas.Surface.IdealRealization.Quotient
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.StdSimplex

/-!
# Side-preserving homeomorphisms of the ideal triangle at the vertices

The ideal triangle is the closed triangle without its three vertices.  A homeomorphism `ψ` of the
ideal triangle which maps every side into itself cannot exchange the three ends of the triangle:
`ψ x` tends to the vertex `j` when `x` does.  More generally, if `ψ` maps the side `x k = 0` into
the side `y (σ k) = 0` for a permutation `σ` of the coordinates, then `ψ x` tends to the vertex
`σ j` when `x` tends to the vertex `j`.

The proof is by compact exhaustion.  The points all of whose coordinates are at most `1 - ε` form
a compact set, and its complement consists of three pairwise disjoint open corner pieces
(`ε ≤ 1 / 2`).  The preimage of this compact set misses a corner piece `x j > 1 - δ`, which is
convex, hence connected, and is therefore mapped into one of the three corner pieces; it meets the
two sides through the vertex `j`, whose images are known.

## Main statements

* `Surface.FaceIsotopy.exists_coord_le_of_isCompact`: every compact subset of the ideal triangle
  lies in one of them.
* `Surface.FaceIsotopy.isPreconnected_setOf_lt_coord`: the corner pieces are connected.
* `Surface.FaceIsotopy.tendsto_coord_of_side_perm`: the statement for a permutation of the sides.
* `Surface.FaceIsotopy.tendsto_coord_of_side`: the statement for a homeomorphism that maps every
  side into itself.
* `Surface.FaceIsotopy.tendsto_coord_of_side_add`: the statement for a homeomorphism that rotates
  the sides.
-/

open Set Filter Topology

namespace Surface

namespace FaceIsotopy

/-- Every compact subset of the ideal triangle stays away from the three vertices. -/
theorem exists_coord_le_of_isCompact {C : Set idealTriangle} (hC : IsCompact C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ C, ∀ i, (x : Fin 3 → ℝ) i ≤ 1 - δ := by
  have key : ∀ i : Fin 3, ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ C, (x : Fin 3 → ℝ) i ≤ 1 - δ := by
    intro i
    rcases C.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, fun x hx => absurd hx (notMem_empty x)⟩
    · have hcont : ContinuousOn (fun x : idealTriangle => (x : Fin 3 → ℝ) i) C :=
        ((continuous_apply i).comp continuous_subtype_val).continuousOn
      obtain ⟨x₀, -, hmax⟩ := hC.exists_isMaxOn hne hcont
      refine ⟨1 - (x₀ : Fin 3 → ℝ) i, ?_, fun x hx => ?_⟩
      · have := idealTriangle_lt_one x₀.2 i
        linarith
      · have := hmax hx
        simp only [mem_ofPred_eq] at this
        linarith
  choose δ hδ hle using key
  refine ⟨min (δ 0) (min (δ 1) (δ 2)), lt_min (hδ 0) (lt_min (hδ 1) (hδ 2)), fun x hx i => ?_⟩
  have h1 := hle i x hx
  have h2 : min (δ 0) (min (δ 1) (δ 2)) ≤ δ i := by
    fin_cases i
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  linarith

/-- A corner piece of the ideal triangle is connected. -/
theorem isPreconnected_setOf_lt_coord (δ : ℝ) (j : Fin 3) :
    IsPreconnected {x : idealTriangle | 1 - δ < (x : Fin 3 → ℝ) j} := by
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
  apply Convex.isPreconnected
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  have hx' : 1 - δ < (x : Fin 3 → ℝ) j := hx
  have hy' : 1 - δ < (y : Fin 3 → ℝ) j := hy
  have hmem : a • (x : Fin 3 → ℝ) + b • (y : Fin 3 → ℝ) ∈ idealTriangle := by
    refine ⟨convex_stdSimplex ℝ (Fin 3) x.2.1 y.2.1 ha hb hab, fun i => ?_⟩
    have hx1 := idealTriangle_lt_one x.2 i
    have hy1 := idealTriangle_lt_one y.2 i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : a * (x : Fin 3 → ℝ) i ≤ a * max ((x : Fin 3 → ℝ) i) ((y : Fin 3 → ℝ) i) :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) ha
    have h2 : b * (y : Fin 3 → ℝ) i ≤ b * max ((x : Fin 3 → ℝ) i) ((y : Fin 3 → ℝ) i) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) hb
    have h3 : max ((x : Fin 3 → ℝ) i) ((y : Fin 3 → ℝ) i) < 1 := max_lt hx1 hy1
    have h4 : a * max ((x : Fin 3 → ℝ) i) ((y : Fin 3 → ℝ) i) +
        b * max ((x : Fin 3 → ℝ) i) ((y : Fin 3 → ℝ) i) =
        max ((x : Fin 3 → ℝ) i) ((y : Fin 3 → ℝ) i) := by
      rw [← add_mul, hab, one_mul]
    linarith
  refine ⟨⟨_, hmem⟩, ?_, rfl⟩
  change 1 - δ < a * (x : Fin 3 → ℝ) j + b * (y : Fin 3 → ℝ) j
  have h1 : a * min ((x : Fin 3 → ℝ) j) ((y : Fin 3 → ℝ) j) ≤ a * (x : Fin 3 → ℝ) j :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) ha
  have h2 : b * min ((x : Fin 3 → ℝ) j) ((y : Fin 3 → ℝ) j) ≤ b * (y : Fin 3 → ℝ) j :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) hb
  have h3 : 1 - δ < min ((x : Fin 3 → ℝ) j) ((y : Fin 3 → ℝ) j) := lt_min hx' hy'
  have h4 : a * min ((x : Fin 3 → ℝ) j) ((y : Fin 3 → ℝ) j) +
      b * min ((x : Fin 3 → ℝ) j) ((y : Fin 3 → ℝ) j) =
      min ((x : Fin 3 → ℝ) j) ((y : Fin 3 → ℝ) j) := by
    rw [← add_mul, hab, one_mul]
  linarith

/-- A point of the ideal triangle on the side `x k = 0` with coordinate `1 - t` at the vertex
`j ≠ k`. -/
theorem exists_coord_eq_zero {j k : Fin 3} (hjk : j ≠ k) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    ∃ x : idealTriangle, (x : Fin 3 → ℝ) k = 0 ∧ (x : Fin 3 → ℝ) j = 1 - t := by
  have hmem : (fun i : Fin 3 => if i = j then 1 - t else if i = k then 0 else t) ∈
      idealTriangle := by
    rw [mem_idealTriangle_iff]
    refine ⟨fun i => ?_, ?_, fun i => ?_⟩
    · split_ifs <;> linarith
    · fin_cases j <;> fin_cases k <;> simp at hjk ⊢
    · split_ifs <;> linarith
  exact ⟨⟨_, hmem⟩, by simp [hjk.symm], by simp⟩

/-- **A homeomorphism of the ideal triangle that permutes the sides permutes the vertices in the
same way.**  Let `ψ` be a homeomorphism of the ideal triangle and `σ` a permutation of the three
coordinates such that `ψ` maps the points with `x k = 0` to points with `y (σ k) = 0`, for every
`k`.  Then the coordinate `σ j` of `ψ x` tends to `1` when the coordinate `j` of `x` tends to
`1`. -/
theorem tendsto_coord_of_side_perm (ψ : idealTriangle ≃ₜ idealTriangle) (σ : Equiv.Perm (Fin 3))
    (hside : ∀ (k : Fin 3) (x : idealTriangle), (x : Fin 3 → ℝ) k = 0 →
      ((ψ x : idealTriangle) : Fin 3 → ℝ) (σ k) = 0) (j : Fin 3) :
    Tendsto (fun x => ((ψ x : idealTriangle) : Fin 3 → ℝ) (σ j))
      (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) j) (𝓝 1)) (𝓝 1) := by
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha => Eventually.of_forall fun x =>
    (idealTriangle_lt_one (ψ x).2 _).trans ha⟩
  -- the corner pieces of the target
  obtain ⟨ε, hε0, hε1, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 - a ∧ ε ≤ 1 / 2 :=
    ⟨min (1 - a) (1 / 2), lt_min (by linarith) (by norm_num), min_le_left _ _, min_le_right _ _⟩
  let W : Fin 3 → Set idealTriangle := fun i =>
    {x | 1 - ε < ((ψ x : idealTriangle) : Fin 3 → ℝ) i}
  have hWopen : ∀ i, IsOpen (W i) := fun i =>
    isOpen_lt continuous_const
      ((continuous_apply i).comp (continuous_subtype_val.comp ψ.continuous))
  have hWdisj : ∀ i k, i ≠ k → Disjoint (W i) (W k) := by
    intro i k hik
    rw [Set.disjoint_left]
    intro x hxi hxk
    have hxi' : 1 - ε < ((ψ x : idealTriangle) : Fin 3 → ℝ) i := hxi
    have hxk' : 1 - ε < ((ψ x : idealTriangle) : Fin 3 → ℝ) k := hxk
    obtain ⟨p0, p1, p2, ps, -⟩ := idealTriangle_facts (ψ x)
    fin_cases i <;> fin_cases k <;> simp at hik hxi' hxk' <;> linarith
  -- the compact part of the source that is mapped off the corner pieces
  have hKc : IsCompact (ψ ⁻¹' {y : idealTriangle | ∀ i, (y : Fin 3 → ℝ) i ≤ 1 - ε}) := by
    rw [← Homeomorph.image_symm]
    exact (IdealRealization.isCompact_truncated hε0).image ψ.symm.continuous
  obtain ⟨δ₀, hδ₀, hδ⟩ := exists_coord_le_of_isCompact hKc
  obtain ⟨δ, hδ0, hδ1, hδle⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ≤ δ₀ :=
    ⟨min δ₀ 1, lt_min hδ₀ one_pos, min_le_right _ _, min_le_left _ _⟩
  have hV := isPreconnected_setOf_lt_coord δ j
  have hcover : ∀ x : idealTriangle, 1 - δ < (x : Fin 3 → ℝ) j → ∃ i, x ∈ W i := by
    intro x hx
    by_contra hcon
    push Not at hcon
    have hxK : x ∈ ψ ⁻¹' {y : idealTriangle | ∀ i, (y : Fin 3 → ℝ) i ≤ 1 - ε} :=
      fun i => not_lt.1 (hcon i)
    have := hδ x hxK j
    linarith
  -- a point of the corner piece on each of the two sides through the vertex `j`
  have hpt : ∀ k, k ≠ j → ∃ x : idealTriangle, 1 - δ < (x : Fin 3 → ℝ) j ∧ x ∉ W (σ k) := by
    intro k hk
    obtain ⟨x, hxk, hxj⟩ := exists_coord_eq_zero (Ne.symm hk) (half_pos hδ0)
      (by linarith : δ / 2 < 1)
    refine ⟨x, by rw [hxj]; linarith, fun hxW => ?_⟩
    have h1 : 1 - ε < ((ψ x : idealTriangle) : Fin 3 → ℝ) (σ k) := hxW
    rw [hside k x hxk] at h1
    linarith
  -- the corner piece is mapped into one corner piece
  obtain ⟨x₀, hx₀, -⟩ := hpt (j + 1) (by fin_cases j <;> decide)
  obtain ⟨i₀, hi₀⟩ := hcover x₀ hx₀
  have hsub : {x : idealTriangle | 1 - δ < (x : Fin 3 → ℝ) j} ⊆ W i₀ := by
    refine hV.subset_left_of_subset_union (hWopen i₀)
      (isOpen_iUnion fun i : Fin 3 => isOpen_iUnion fun _ : i ≠ i₀ => hWopen i) ?_ ?_ ⟨x₀, hx₀, hi₀⟩
    · simp only [disjoint_iUnion_right]
      exact fun i hi => hWdisj i₀ i (Ne.symm hi)
    · intro x hx
      obtain ⟨i, hi⟩ := hcover x hx
      by_cases hii : i = i₀
      · exact Or.inl (hii ▸ hi)
      · exact Or.inr (mem_iUnion₂.2 ⟨i, hii, hi⟩)
  have hi₀j : i₀ = σ j := by
    obtain ⟨k, rfl⟩ := σ.surjective i₀
    by_contra hne
    have hk : k ≠ j := fun h => hne (by rw [h])
    obtain ⟨x, hx, hxW⟩ := hpt k hk
    exact hxW (hsub hx)
  subst hi₀j
  have hmem : {x : idealTriangle | 1 - δ < (x : Fin 3 → ℝ) j} ∈
      comap (fun z : idealTriangle => (z : Fin 3 → ℝ) j) (𝓝 1) :=
    preimage_mem_comap (Ioi_mem_nhds (by linarith : 1 - δ < 1))
  filter_upwards [hmem] with x hx
  have h1 : 1 - ε < ((ψ x : idealTriangle) : Fin 3 → ℝ) (σ j) := hsub hx
  linarith

/-- **A homeomorphism of the ideal triangle that maps every side into itself fixes the three
ends.**  If `ψ` maps the points with `x k = 0` to points with the same vanishing coordinate, for
every `k`, then the coordinate `j` of `ψ x` tends to `1` when the coordinate `j` of `x` tends to
`1`. -/
theorem tendsto_coord_of_side (ψ : idealTriangle ≃ₜ idealTriangle)
    (hside : ∀ (k : Fin 3) (x : idealTriangle), (x : Fin 3 → ℝ) k = 0 →
      ((ψ x : idealTriangle) : Fin 3 → ℝ) k = 0) (j : Fin 3) :
    Tendsto (fun x => ((ψ x : idealTriangle) : Fin 3 → ℝ) j)
      (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) j) (𝓝 1)) (𝓝 1) :=
  tendsto_coord_of_side_perm ψ 1 hside j

/-- **A homeomorphism of the ideal triangle that rotates the sides rotates the ends.**  If `ψ`
maps the points with `x k = 0` to points with `y (k + r) = 0`, for every `k`, then the coordinate
`j + r` of `ψ x` tends to `1` when the coordinate `j` of `x` tends to `1`. -/
theorem tendsto_coord_of_side_add (ψ : idealTriangle ≃ₜ idealTriangle) (r : Fin 3)
    (hside : ∀ (k : Fin 3) (x : idealTriangle), (x : Fin 3 → ℝ) k = 0 →
      ((ψ x : idealTriangle) : Fin 3 → ℝ) (k + r) = 0) (j : Fin 3) :
    Tendsto (fun x => ((ψ x : idealTriangle) : Fin 3 → ℝ) (j + r))
      (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) j) (𝓝 1)) (𝓝 1) :=
  tendsto_coord_of_side_perm ψ (Equiv.addRight r) hside j

end FaceIsotopy

end Surface
