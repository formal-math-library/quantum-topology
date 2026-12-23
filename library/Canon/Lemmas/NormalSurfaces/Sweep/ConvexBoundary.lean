/-
Lower neighbours of a vertex on the boundary of a convex polyhedron.
-/
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Topology.Algebra.ContinuousAffineMap
import Mathlib.Topology.Connected.Basic

/-!
# Linear sweeps of convex boundaries

Let a simplicial complex triangulate the boundary of a polyhedron cut out by finitely many
affine functions, and let a linear function take its largest value on the polyhedron away from
the vertex `w`.  The part of the star of `w` below `w` is then connected: a segment of the tangent
cone is pushed back to the boundary of the cone along an interior direction on which the linear
function grows.  So the neighbours of `w` below `w` form a connected graph, and there is one
unless `w` is lowest.

## Main results

* `NormalSurfaces.exists_lowerNeighbour`: a vertex that is not lowest has a lower neighbour.
* `NormalSurfaces.reflTransGen_lowerAdj`: the lower neighbours are connected.
-/

open Set Filter Topology

noncomputable section

namespace NormalSurfaces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Affine functions that are nonnegative on a polyhedron cut it out, and its boundary consists
of the points where one of them vanishes. -/
def polyhedronBoundary (Λ : Finset (E →ᴬ[ℝ] ℝ)) : Set E :=
  {x | (∀ φ ∈ Λ, 0 ≤ φ x) ∧ ∃ φ ∈ Λ, φ x = 0}

/-- The point `w` has an exit direction for `l`: one that points into the polyhedron from each of
its walls at `w` and along which `l` grows. -/
def IsExitDirection (Λ : Finset (E →ᴬ[ℝ] ℝ)) (l : E →L[ℝ] ℝ) (w d : E) : Prop :=
  0 < l d ∧ ∀ φ ∈ Λ, φ w = 0 → 0 < φ.contLinear d

/-- The value of an affine function at a translated point. -/
theorem affine_add_apply (φ : E →ᴬ[ℝ] ℝ) (x v : E) : φ (x + v) = φ x + φ.contLinear v := by
  have := φ.map_vadd x v
  simpa [vadd_eq_add, add_comm] using this

/-- A vertex of a polyhedron with interior that is not highest has an exit direction. -/
theorem exists_isExitDirection {Λ : Finset (E →ᴬ[ℝ] ℝ)} {l : E →L[ℝ] ℝ} {w q z : E}
    (hq : ∀ φ ∈ Λ, 0 < φ q) (hz : ∀ φ ∈ Λ, 0 ≤ φ z) (hwz : l w < l z) :
    ∃ d, IsExitDirection Λ l w d := by
  have hlim : Tendsto (fun ε : ℝ => l ((1 - ε) • z + ε • q)) (𝓝[>] 0) (𝓝 (l z)) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    have : Continuous fun ε : ℝ => l ((1 - ε) • z + ε • q) := by fun_prop
    simpa using this.tendsto 0
  obtain ⟨ε, hε, hlε, hε1⟩ :=
    (eventually_mem_nhdsWithin.and ((hlim.eventually (lt_mem_nhds hwz)).and
      (Filter.Eventually.filter_mono nhdsWithin_le_nhds (gt_mem_nhds (zero_lt_one' ℝ))))).exists
  refine ⟨((1 - ε) • z + ε • q) - w, by simpa [map_sub] using hlε, fun φ hφ hw => ?_⟩
  have h : φ ((1 - ε) • z + ε • q) = (1 - ε) * φ z + ε * φ q := by
    have := φ.toAffineMap.apply_lineMap z q ε
    simpa [AffineMap.lineMap_apply_module] using this
  have h' := affine_add_apply φ w (((1 - ε) • z + ε • q) - w)
  rw [add_sub_cancel, hw, zero_add] at h'
  rw [← h', h]
  have := mul_pos (mem_Ioi.1 hε) (hq φ hφ)
  have := mul_nonneg (sub_nonneg.2 (le_of_lt hε1)) (hz φ hφ)
  linarith

variable {Λ : Finset (E →ᴬ[ℝ] ℝ)} {l : E →L[ℝ] ℝ} {w d : E}

/-- Two neighbours of `w` below `w` span a triangle or an edge with `w`. -/
def LowerAdj (K : Geometry.SimplicialComplex ℝ E) (l : E → ℝ) (w : E) (x y : E) : Prop :=
  l x < l w ∧ l y < l w ∧ ∃ s ∈ K.faces, w ∈ s ∧ x ∈ s ∧ y ∈ s

/-- The vector `u` lies in the boundary of the tangent cone at `w`. -/
def IsTangentBoundary (Λ : Finset (E →ᴬ[ℝ] ℝ)) (w u : E) : Prop :=
  (∀ φ ∈ Λ, φ w = 0 → 0 ≤ φ.contLinear u) ∧ ∃ φ ∈ Λ, φ w = 0 ∧ φ.contLinear u = 0

/-- Small multiples of tangent boundary vectors lead from `w` to points of the boundary of the
polyhedron, the bound on the multiples holding for all vectors of a bounded set. -/
theorem exists_pos_forall_mem_polyhedronBoundary (hw : w ∈ polyhedronBoundary Λ) (R : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ δ → ∀ u, ‖u‖ ≤ R → IsTangentBoundary Λ w u →
      w + ε • u ∈ polyhedronBoundary Λ := by
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ φ ∈ Λ, φ w ≠ 0 → ε * (‖φ.contLinear‖ * R) ≤ φ w := by
    refine Λ.eventually_all.2 fun φ hφ => ?_
    by_cases h : φ w = 0
    · simp [h]
    · have hlim : Tendsto (fun ε : ℝ => ε * (‖φ.contLinear‖ * R)) (𝓝[>] 0) (𝓝 0) := by
        refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
        have : Continuous fun ε : ℝ => ε * (‖φ.contLinear‖ * R) := by fun_prop
        simpa using this.tendsto 0
      filter_upwards [hlim.eventually (ge_mem_nhds ((hw.1 φ hφ).lt_of_ne' h))] with ε hε _
      exact hε
  obtain ⟨δ, hδ, hδb⟩ := (eventually_mem_nhdsWithin.and hev).exists
  refine ⟨δ, hδ, fun ε hε hεδ u huR ⟨hu, φ₀, hφ₀, hw₀, hu₀⟩ => ⟨fun φ hφ => ?_, φ₀, hφ₀, ?_⟩⟩
  · rw [affine_add_apply, map_smul, smul_eq_mul]
    by_cases h : φ w = 0
    · rw [h, zero_add]
      exact mul_nonneg hε (hu φ hφ h)
    · have hb : ‖φ.contLinear u‖ ≤ ‖φ.contLinear‖ * R :=
        (φ.contLinear.le_opNorm u).trans (mul_le_mul_of_nonneg_left huR (norm_nonneg _))
      have h0 : 0 ≤ ‖φ.contLinear‖ * R := (norm_nonneg _).trans hb
      have := hδb φ hφ h
      nlinarith [abs_le.1 (Real.norm_eq_abs _ ▸ hb), mul_le_mul_of_nonneg_right hεδ h0]
  · simp [affine_add_apply, hw₀, hu₀]

/-- Pushing a vector of the tangent cone back along an exit direction gives a vector of its
boundary, on which `l` is no larger; a vector of the boundary stays put. -/
theorem exists_retraction (hw : w ∈ polyhedronBoundary Λ) (hd : IsExitDirection Λ l w d) :
    ∃ r : E → E, Continuous r ∧
      ∀ u, (∀ φ ∈ Λ, φ w = 0 → 0 ≤ φ.contLinear u) →
        IsTangentBoundary Λ w (r u) ∧ l (r u) ≤ l u ∧ (IsTangentBoundary Λ w u → r u = u) := by
  classical
  have hne : (Λ.filter fun φ => φ w = 0).Nonempty := by
    obtain ⟨φ, hφ, h⟩ := hw.2
    exact ⟨φ, Finset.mem_filter.2 ⟨hφ, h⟩⟩
  set A := Λ.filter fun φ => φ w = 0
  let τ : E → ℝ := fun u => A.inf' hne fun φ => φ.contLinear u / φ.contLinear d
  have hτc : Continuous τ := Continuous.finset_inf'_apply hne fun φ _ => by fun_prop
  refine ⟨fun u => u - τ u • d, continuous_id.sub (hτc.smul continuous_const), fun u hu => ?_⟩
  have hA : ∀ φ, φ ∈ A ↔ φ ∈ Λ ∧ φ w = 0 := fun φ => Finset.mem_filter
  have hpos : ∀ φ ∈ A, 0 < φ.contLinear d := fun φ hφ =>
    hd.2 φ ((hA φ).1 hφ).1 ((hA φ).1 hφ).2
  have hτ0 : 0 ≤ τ u := Finset.le_inf' _ _ fun φ hφ =>
    div_nonneg (hu φ ((hA φ).1 hφ).1 ((hA φ).1 hφ).2) (hpos φ hφ).le
  have hτle : ∀ φ ∈ A, τ u * φ.contLinear d ≤ φ.contLinear u := fun φ hφ =>
    (le_div_iff₀ (hpos φ hφ)).1 (Finset.inf'_le _ hφ)
  obtain ⟨φ₀, hφ₀, hτeq⟩ := A.exists_mem_eq_inf' hne fun φ => φ.contLinear u / φ.contLinear d
  refine ⟨⟨fun φ hφ h => ?_, φ₀, ((hA φ₀).1 hφ₀).1, ((hA φ₀).1 hφ₀).2, ?_⟩, ?_, ?_⟩
  · have := hτle φ ((hA φ).2 ⟨hφ, h⟩)
    simpa using this
  · have : τ u = φ₀.contLinear u / φ₀.contLinear d := hτeq
    have hne0 := (hpos φ₀ hφ₀).ne'
    rw [map_sub, map_smul, smul_eq_mul, this, div_mul_cancel₀ _ hne0, sub_self]
  · simpa using mul_nonneg hτ0 hd.1.le
  · rintro ⟨-, φ, hφ, h, h0⟩
    have := hτle φ ((hA φ).2 ⟨hφ, h⟩)
    rw [h0] at this
    have : τ u = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_left this (hpos φ ((hA φ).2 ⟨hφ, h⟩))) hτ0
    simp [this]

section Complex

variable {K : Geometry.SimplicialComplex ℝ E}

/-- Some vertex of a simplex lies below any level above one of the points of the simplex. -/
theorem exists_mem_lt_of_mem_convexHull {s : Finset E} {x : E} {c : ℝ}
    (hx : x ∈ convexHull ℝ (s : Set E)) (hlx : l x < c) : ∃ y ∈ s, l y < c := by
  by_contra! h
  exact not_le.2 hlx (convexHull_min h (convex_halfSpace_ge l.toLinearMap.isLinear c) hx)

/-- Near a vertex of a finite complex every point of the space lies in a simplex at the vertex. -/
theorem eventually_exists_mem_face (hK : K.faces.Finite) (hw : {w} ∈ K.faces) :
    ∀ᶠ y in 𝓝 w, y ∈ K.space → ∃ s ∈ K.faces, w ∈ s ∧ y ∈ convexHull ℝ (s : Set E) := by
  have h : ∀ᶠ y in 𝓝 w, ∀ s ∈ K.faces, w ∉ s → y ∉ convexHull ℝ (s : Set E) := by
    refine (eventually_all_finite hK).2 fun s hs => ?_
    by_cases hws : w ∈ s
    · simp [hws]
    · have : w ∉ convexHull ℝ (s : Set E) := fun h => by
        have := K.inter_subset_convexHull hw hs ⟨by simp, h⟩
        simp [hws] at this
      filter_upwards [(s.finite_toSet.isClosed_convexHull (𝕜 := ℝ)).isOpen_compl.mem_nhds this]
        with y hy _
      exact hy
  filter_upwards [h] with y hy hyK
  obtain ⟨s, hs, hys⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hyK
  by_contra! hne
  exact hne s hs (by_contra fun hws => hy s hs hws hys) hys

/-- A segment from `w` in a simplex at `w` points along the boundary of the tangent cone. -/
theorem isTangentBoundary_sub (hspace : K.space = polyhedronBoundary Λ) {s : Finset E}
    (hs : s ∈ K.faces) (hws : w ∈ s) {x : E} (hx : x ∈ convexHull ℝ (s : Set E)) :
    IsTangentBoundary Λ w (x - w) := by
  have hsub : convexHull ℝ (s : Set E) ⊆ polyhedronBoundary Λ :=
    hspace ▸ K.convexHull_subset_space hs
  have hw : w ∈ polyhedronBoundary Λ := hsub (subset_convexHull ℝ _ hws)
  refine ⟨fun φ hφ h => ?_, ?_⟩
  · have := (hsub hx).1 φ hφ
    rwa [← add_sub_cancel w x, affine_add_apply, h, zero_add] at this
  · have hm : w + (2 : ℝ)⁻¹ • (x - w) ∈ convexHull ℝ (s : Set E) :=
      (convex_convexHull ℝ _).add_smul_sub_mem (subset_convexHull ℝ _ hws) hx
        ⟨by norm_num, by norm_num⟩
    obtain ⟨φ, hφ, h⟩ := (hsub hm).2
    rw [affine_add_apply, map_smul, smul_eq_mul] at h
    have hxφ := (hsub hx).1 φ hφ
    rw [← add_sub_cancel w x, affine_add_apply] at hxφ
    have hwφ := hw.1 φ hφ
    exact ⟨φ, hφ, by linarith, by linarith⟩

/-- A vertex from which one can go down in the polyhedron has a neighbour below it. -/
theorem exists_lowerNeighbour (hK : K.faces.Finite) (hspace : K.space = polyhedronBoundary Λ)
    (hw : {w} ∈ K.faces) (hd : IsExitDirection Λ l w d) {z : E} (hz : ∀ φ ∈ Λ, 0 ≤ φ z)
    (hlz : l z < l w) : ∃ s ∈ K.faces, w ∈ s ∧ ∃ x ∈ s, l x < l w := by
  have hwP : w ∈ polyhedronBoundary Λ := hspace ▸ K.convexHull_subset_space hw (by simp)
  obtain ⟨r, -, hr⟩ := exists_retraction hwP hd
  obtain ⟨hr1, hr2, -⟩ := hr (z - w) fun φ hφ h => by
    have := hz φ hφ
    rwa [← add_sub_cancel w z, affine_add_apply, h, zero_add] at this
  obtain ⟨δ, hδ, hδb⟩ := exists_pos_forall_mem_polyhedronBoundary hwP ‖r (z - w)‖
  have hlim : Tendsto (fun ε : ℝ => w + ε • r (z - w)) (𝓝[>] 0) (𝓝 w) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    have : Continuous fun ε : ℝ => w + ε • r (z - w) := by fun_prop
    simpa using this.tendsto 0
  obtain ⟨ε, hε, hεδ, hεK⟩ :=
    (eventually_mem_nhdsWithin.and
        ((Filter.Eventually.filter_mono nhdsWithin_le_nhds (ge_mem_nhds hδ)).and
      (hlim.eventually (eventually_exists_mem_face hK hw)))).exists
  obtain ⟨s, hs, hws, hys⟩ := hεK (hspace ▸ hδb ε hε.le hεδ _ le_rfl hr1)
  refine ⟨s, hs, hws, exists_mem_lt_of_mem_convexHull hys ?_⟩
  have : l (r (z - w)) < 0 := hr2.trans_lt (by simpa using hlz)
  simpa using mul_neg_of_pos_of_neg (mem_Ioi.1 hε) this

/-- The neighbours of `w` below `w` form a connected graph. -/
theorem reflTransGen_lowerAdj (hK : K.faces.Finite) (hspace : K.space = polyhedronBoundary Λ)
    (hw : {w} ∈ K.faces) (hd : IsExitDirection Λ l w d) {a b : E} {sa sb : Finset E}
    (hsa : sa ∈ K.faces) (hwa : w ∈ sa) (ha : a ∈ sa) (hla : l a < l w)
    (hsb : sb ∈ K.faces) (hwb : w ∈ sb) (hb : b ∈ sb) (hlb : l b < l w) :
    Relation.ReflTransGen (LowerAdj K l w) a b := by
  have hwP : w ∈ polyhedronBoundary Λ := hspace ▸ K.convexHull_subset_space hw (by simp)
  obtain ⟨r, hrc, hr⟩ := exists_retraction hwP hd
  have hua := isTangentBoundary_sub hspace hsa hwa (subset_convexHull ℝ _ ha)
  have hub := isTangentBoundary_sub hspace hsb hwb (subset_convexHull ℝ _ hb)
  set γ : ℝ → E := fun t => r ((1 - t) • (a - w) + t • (b - w)) with hγ
  have hγc : Continuous γ := hrc.comp (by fun_prop)
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, IsTangentBoundary Λ w (γ t) ∧ l (γ t) < 0 := by
    intro t ht
    obtain ⟨h1, h2, -⟩ := hr ((1 - t) • (a - w) + t • (b - w)) fun φ hφ h => by
      rw [map_add, map_smul, map_smul]
      exact add_nonneg (mul_nonneg (sub_nonneg.2 ht.2) (hua.1 φ hφ h))
        (mul_nonneg ht.1 (hub.1 φ hφ h))
    refine ⟨h1, h2.trans_lt ?_⟩
    simp only [map_add, map_smul, map_sub, smul_eq_mul]
    rcases eq_or_lt_of_le ht.1 with rfl | h0
    · simpa using hla
    · nlinarith [mul_neg_of_pos_of_neg h0 (sub_neg.2 hlb),
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 ht.2) (sub_neg.2 hla).le]
  obtain ⟨R, hR⟩ := (isCompact_Icc.image hγc).isBounded.exists_norm_le (s := γ '' Icc (0 : ℝ) 1)
  obtain ⟨δ, hδ, hδb⟩ := exists_pos_forall_mem_polyhedronBoundary hwP R
  -- shrink the path into the simplices at `w`
  obtain ⟨ρ, hρ, hρb⟩ := Metric.eventually_nhds_iff.1 (eventually_exists_mem_face hK hw)
  set ε := min (min δ 1) (ρ / (|R| + 1)) with hεdef
  have hε : 0 < ε := lt_min (lt_min hδ one_pos) (by positivity)
  set p : ℝ → E := fun t => w + ε • γ t with hp
  have hcov : ∀ t ∈ Icc (0 : ℝ) 1, l (p t) < l w ∧
      ∃ s ∈ K.faces, w ∈ s ∧ p t ∈ convexHull ℝ (s : Set E) := by
    intro t ht
    obtain ⟨h1, h2⟩ := hmem t ht
    have hb' := hR (γ t) (mem_image_of_mem γ ht)
    refine ⟨by simpa [hp] using mul_neg_of_pos_of_neg hε h2, hρb ?_ (hspace ▸
      hδb ε hε.le ((min_le_left _ _).trans (min_le_left _ _)) _ hb' h1)⟩
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le]
    calc ε * ‖γ t‖ ≤ ρ / (|R| + 1) * |R| := by
          gcongr
          exacts [min_le_right _ _, hb'.trans (le_abs_self R)]
      _ < ρ := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [abs_nonneg R]
  -- a simplex at `w` is good when one of its lower vertices is linked to `a`
  set G := {s ∈ K.faces | w ∈ s ∧
    ∃ x ∈ s, l x < l w ∧ Relation.ReflTransGen (LowerAdj K l w) a x}
  have hstep : ∀ s ∈ G, ∀ t ∈ K.faces, w ∈ t → ∀ y, l y < l w →
      y ∈ convexHull ℝ (s : Set E) → y ∈ convexHull ℝ (t : Set E) → t ∈ G := by
    classical
    rintro s ⟨hs, hws, x, hx, hlx, hax⟩ t ht hwt y hly hys hyt
    have := K.inter_subset_convexHull hs ht ⟨hys, hyt⟩
    rw [← Finset.coe_inter] at this
    obtain ⟨u, hu, hlu⟩ := exists_mem_lt_of_mem_convexHull this hly
    obtain ⟨hus, hut⟩ := Finset.mem_inter.1 hu
    exact ⟨ht, hwt, u, hut, hlu, hax.tail ⟨hlx, hlu, s, hs, hws, hx, hus⟩⟩
  have hclosed : ∀ F : Set (Finset E), F ⊆ K.faces →
      IsClosed (⋃ s ∈ F, p ⁻¹' convexHull ℝ (s : Set E)) := fun F hF =>
    (hK.subset hF).isClosed_biUnion fun s _ =>
      (s.finite_toSet.isClosed_convexHull (𝕜 := ℝ)).preimage (by fun_prop)
  set N := {s ∈ K.faces | w ∈ s ∧ s ∉ G}
  have hpend : ∀ {c : E} {s : Finset E}, c ∈ s → w ∈ s →
      w + ε • (c - w) ∈ convexHull ℝ (s : Set E) := fun hc hws =>
    (convex_convexHull ℝ _).add_smul_sub_mem (subset_convexHull ℝ _ hws)
      (subset_convexHull ℝ _ hc) ⟨hε.le, (min_le_left _ _).trans (min_le_right _ _)⟩
  have hp0 : p 0 = w + ε • (a - w) := by
    simp [hp, hγ, (hr _ hua.1).2.2 hua]
  have hp1 : p 1 = w + ε • (b - w) := by
    simp [hp, hγ, (hr _ hub.1).2.2 hub]
  have hsaG : sa ∈ G := ⟨hsa, hwa, a, ha, hla, .refl⟩
  have hsbG : sb ∈ G := by
    by_contra hb'
    obtain ⟨t, ht, h1, h2⟩ := isPreconnected_closed_iff.1
        (isPreconnected_Icc (a := (0 : ℝ)) (b := 1))
      _ _ (hclosed G fun s hs => hs.1) (hclosed N fun s hs => hs.1)
      (fun t ht => by
        obtain ⟨-, s, hs, hws, hps⟩ := hcov t ht
        by_cases hG : s ∈ G
        · exact .inl (mem_iUnion₂.2 ⟨s, hG, hps⟩)
        · exact .inr (mem_iUnion₂.2 ⟨s, ⟨hs, hws, hG⟩, hps⟩))
      ⟨0, by simp, mem_iUnion₂.2 ⟨sa, hsaG, by rw [mem_preimage, hp0]; exact hpend ha hwa⟩⟩
      ⟨1, by simp, mem_iUnion₂.2 ⟨sb, ⟨hsb, hwb, hb'⟩,
        by rw [mem_preimage, hp1]; exact hpend hb hwb⟩⟩
    simp only [mem_iUnion₂, mem_preimage] at h1 h2
    obtain ⟨s, hs, hps⟩ := h1
    obtain ⟨s', ⟨hs', hws', hn⟩, hps'⟩ := h2
    exact hn (hstep s hs s' hs' hws' _ (hcov t ht).1 hps hps')
  obtain ⟨-, -, x, hx, hlx, hax⟩ := hsbG
  exact hax.tail ⟨hlx, hlb, sb, hsb, hwb, hx, hb⟩

end Complex

end NormalSurfaces
