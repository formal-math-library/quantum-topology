/-
An interior edge of a triangulated surface cuts out no unpunctured monogon or digon.
-/
import Canon.Lemmas.FareySet.LiftEnds
import Canon.Lemmas.MarkedSurface.ArcCurve.EdgeClosure
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Interior edges cut out no unpunctured monogon or digon

Let the complement of a finite set `P` of points of a surface be triangulated, with a lift to a
Farey set. A disc in the surface which is injective except that it may identify its two vertices
`1` and `-1` and which meets `P` only there lifts to the universal cover without these vertices,
so that each vertex has a cusp. If the boundary of the disc is an interior edge together possibly
with a part of the boundary of the surface, the two ends of a lift of the edge are at these
cusps; so there are two vertices, and the other side of the disc lifts into a boundary edge with
the same ends, which is impossible.

## Main results

* `MarkedSurface.not_exists_disc_bounded_by_edge`.
-/

open Filter Topology Set Metric
open scoped Manifold

namespace MarkedSurface

section Disc

variable {Q : Set ℂ}

/-- The closed disc without some of the two points `1`, `-1` is convex. -/
theorem convex_closedBall_diff (hQ : Q ⊆ {1, -1}) : Convex ℝ (closedBall (0 : ℂ) 1 \ Q) := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_closedBall (0 : ℂ) 1 hx.1 hy.1 ha hb hab, fun hq => ?_⟩
  have key : ∀ z ∈ closedBall (0 : ℂ) 1, z.re * z.re + z.im * z.im ≤ 1 := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz
    have h := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply] at h
    nlinarith [norm_nonneg z]
  have kx := key x hx.1
  have ky := key y hy.1
  have hre : ∀ z : ℂ, z.re * z.re + z.im * z.im ≤ 1 → z.re ≤ 1 ∧ -1 ≤ z.re := fun z hz => by
    constructor <;> nlinarith [mul_self_nonneg z.im]
  obtain ⟨x1, x2⟩ := hre x kx
  obtain ⟨y1, y2⟩ := hre y ky
  rcases ha.eq_or_lt with rfl | ha'
  · rw [zero_add] at hab
    rw [hab, zero_smul, one_smul, zero_add] at hq
    exact hy.2 hq
  have hval : (a • x + b • y).re = a * x.re + b * y.re := by simp
  rcases hQ hq with h | h
  · have hx1 : x.re = 1 := by
      have h1 : a * x.re + b * y.re = 1 := by rw [← hval, h]; simp
      nlinarith [mul_le_mul_of_nonneg_left y1 hb]
    have hxe : x = 1 := Complex.ext (by simp [hx1]) (by simp only [Complex.one_im]; nlinarith)
    exact hx.2 (hxe ▸ h ▸ hq)
  · rw [mem_singleton_iff] at h
    have hx1 : x.re = -1 := by
      have h1 : a * x.re + b * y.re = -1 := by rw [← hval, h]; simp
      nlinarith [mul_le_mul_of_nonneg_left y2 hb]
    have hxe : x = -1 := Complex.ext (by simp [hx1])
      (by simp only [Complex.neg_im, Complex.one_im, neg_zero]; nlinarith)
    exact hx.2 (hxe ▸ h ▸ hq)

/-- The end of the disc without some of the points `1`, `-1` at one of them is a proper filter
with a basis of connected sets. -/
theorem neBot_and_isPreconnected_comap (hQ : Q ⊆ {1, -1}) {z : ℂ} (hz : z ∈ Q) :
    (comap (Subtype.val : ↥(closedBall (0 : ℂ) 1 \ Q) → ℂ) (𝓝 z)).NeBot ∧
      ∀ s ∈ comap (Subtype.val : ↥(closedBall (0 : ℂ) 1 \ Q) → ℂ) (𝓝 z),
        ∃ t ∈ comap (Subtype.val : ↥(closedBall (0 : ℂ) 1 \ Q) → ℂ) (𝓝 z),
          t ⊆ s ∧ IsPreconnected t := by
  constructor
  · refine mem_closure_iff_comap_neBot.mp ?_
    have hzn : ‖z‖ = 1 := by rcases hQ hz with rfl | rfl <;> simp
    have h0 : (ball (0 : ℂ) 1) ⊆ closedBall (0 : ℂ) 1 \ Q := fun w hw =>
      ⟨ball_subset_closedBall hw, fun hwQ => by
        have hw' := mem_ball_zero_iff.mp hw
        rcases hQ hwQ with rfl | rfl <;> simp at hw'⟩
    refine closure_mono h0 ?_
    rw [closure_ball (0 : ℂ) one_ne_zero, mem_closedBall_zero_iff, hzn]
  · intro s hs
    obtain ⟨u, hu, hus⟩ := mem_comap.mp hs
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hu
    refine ⟨Subtype.val ⁻¹' ball z ε, preimage_mem_comap (ball_mem_nhds z hε),
      fun w hw => hus (hball hw), ?_⟩
    rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe]
    exact ((convex_closedBall_diff hQ).inter (convex_ball z ε)).isPreconnected

/-- The upper (`ε = 1`) or lower (`ε = -1`) open half of the unit circle, from `1` to `-1`. -/
noncomputable def halfCircle (ε : ℝ) (t : ℝ) : ℂ :=
  ⟨Real.cos (Real.pi * t), ε * Real.sin (Real.pi * t)⟩

/-- A half circle is continuous. -/
theorem continuous_halfCircle (ε : ℝ) : Continuous (halfCircle ε) :=
  Complex.equivRealProdCLM.symm.continuous.comp
    (by fun_prop : Continuous fun t : ℝ => (Real.cos (Real.pi * t), ε * Real.sin (Real.pi * t)))

/-- A half circle lies on the unit circle. -/
theorem norm_halfCircle {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (t : ℝ) : ‖halfCircle ε t‖ = 1 := by
  have h := Complex.normSq_eq_norm_sq (halfCircle ε t)
  rw [Complex.normSq_apply] at h
  simp only [halfCircle] at h ⊢
  have h1 := Real.sin_sq_add_cos_sq (Real.pi * t)
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  nlinarith [norm_nonneg (⟨Real.cos (Real.pi * t), ε * Real.sin (Real.pi * t)⟩ : ℂ)]

/-- The inside of a half circle lies on its side of the real axis. -/
theorem mul_im_halfCircle_pos {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    0 < ε * (halfCircle ε t).im := by
  have hs : 0 < Real.sin (Real.pi * t) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by nlinarith [Real.pi_pos])
  rcases hε with rfl | rfl <;> simpa [halfCircle] using hs

end Disc

variable {K : Type*} [TopologicalSpace K] [T2Space K] [CompactSpace K]
  [ChartedSpace (EuclideanHalfSpace 2) K] {P : Set K} {n : ℕ} {ι : Type*}
  {G C E : Type*} [Group G] [CircularOrder C] [MulAction G C] [TopologicalSpace E]
  [MulAction G E] [SimplyConnectedSpace E] {p : E → {x : K // x ∉ P}} {cusp : C → Filter E}

omit [CompactSpace K] in
/-- **An interior edge bounds no unpunctured monogon or digon.** No continuous map of the closed
disc to the surface which identifies at most its vertices `1`, `-1`, both then in `P`, and meets
`P` at most there sends the circle onto the closure of an interior edge together possibly with
points of the boundary. -/
theorem not_exists_disc_bounded_by_edge (U : FareySet.IdealTriangulation G p cusp ι)
    {T₀ : Surface.IdealTriangulation {x : K // x ∉ P} (Fin n) ι} {π : C × C × C → Fin n × Fin 3}
    (hπ : FareySet.IdealTriangulation.IsCornerMap G U.label T₀.side π)
    (hL : FareySet.HasFaceLifts p cusp U.label T₀ π) (hP : P.Finite) {i : ι}
    (hi : ¬ T₀.IsBoundaryEdge i) (φ : closedBall (0 : ℂ) 1 → K) (hφ : Continuous φ)
    (hinj : ∀ z w, φ z = φ w →
      z = w ∨ (φ z ∈ P ∧ ((z : ℂ) = 1 ∧ (w : ℂ) = -1 ∨ (z : ℂ) = -1 ∧ (w : ℂ) = 1)))
    (hvert : ∀ z, φ z ∈ P → (z : ℂ) = 1 ∨ (z : ℂ) = -1)
    (hsub : closure (Subtype.val '' T₀.edgeSet i) ⊆ φ '' {z | (z : ℂ) ∈ sphere (0 : ℂ) 1})
    (hcirc : φ '' {z | (z : ℂ) ∈ sphere (0 : ℂ) 1} ⊆
      closure (Subtype.val '' T₀.edgeSet i) ∪ (𝓡∂ 2).boundary K) : False := by
  classical
  have := U.isFareyAction
  have : ConnectedSpace (Ioo (0 : ℝ) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_Ioo zero_lt_one)
  -- the disc without the vertices in `P`, and its map to the triangulated surface
  set Q : Set ℂ := {z | ∃ hz : z ∈ closedBall (0 : ℂ) 1, φ ⟨z, hz⟩ ∈ P}
  have hQ : Q ⊆ {1, -1} := fun z ⟨hz, h⟩ => by simpa using hvert ⟨z, hz⟩ h
  set D : Set ℂ := closedBall (0 : ℂ) 1 \ Q
  let j : D → closedBall (0 : ℂ) 1 := fun z => ⟨z.1, z.2.1⟩
  let f : D → {x : K // x ∉ P} := fun z => ⟨φ (j z), fun h => z.2.2 ⟨z.2.1, h⟩⟩
  have hjc : Continuous j := continuous_subtype_val.subtype_mk _
  have hfc : Continuous f := (hφ.comp hjc).subtype_mk _
  have hfinj : Function.Injective f := fun z w h => by
    rcases hinj _ _ (congrArg Subtype.val h) with h | ⟨hP', -⟩
    · exact Subtype.ext (congrArg Subtype.val h :)
    · exact absurd hP' (f z).2
  have hjemb : IsOpenEmbedding j := by
    refine ⟨IsEmbedding.inclusion (fun z hz => hz.1), ?_⟩
    have hr : range j = (φ ⁻¹' P)ᶜ := by
      ext z
      exact ⟨by rintro ⟨w, rfl⟩; exact fun h => (f w).2 h,
        fun h => ⟨⟨z.1, z.2, fun ⟨_, h'⟩ => h h'⟩, rfl⟩⟩
    rw [hr]
    exact (hP.isClosed.preimage hφ).isOpen_compl
  have hQfin : {z : closedBall (0 : ℂ) 1 | (z : ℂ) ∈ Q}.Finite :=
    (((finite_singleton (-1 : ℂ)).insert 1).subset hQ).preimage Subtype.val_injective.injOn
  have hjr : range j = {z : closedBall (0 : ℂ) 1 | (z : ℂ) ∈ Q}ᶜ := by
    ext z
    exact ⟨by rintro ⟨w, rfl⟩; exact w.2.2, fun h => ⟨⟨z.1, z.2, h⟩, rfl⟩⟩
  have hfemb : IsClosedEmbedding f := by
    refine .of_continuous_injective_isClosedMap hfc hfinj fun A hA => ?_
    obtain ⟨B, hB, rfl⟩ := isClosed_induced_iff.mp hA
    refine isClosed_induced_iff.mpr ⟨φ '' (Subtype.val ⁻¹' B),
      ((hB.preimage continuous_subtype_val).isCompact.image hφ).isClosed, ?_⟩
    ext x
    constructor
    · rintro ⟨z, hz, hzx⟩
      exact ⟨⟨z.1, z.2, fun ⟨hz', h⟩ => x.2 (hzx ▸ h)⟩, hz, Subtype.ext hzx⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨j z, hz, rfl⟩
  have hne : D.Nonempty := ⟨0, mem_closedBall_self zero_le_one, fun h => by
    rcases hQ h with h | h <;> simp at h⟩
  have : ContractibleSpace D := (convex_closedBall_diff hQ).contractibleSpace hne
  have : LocallyPathConnectedSpace D := (convex_closedBall_diff hQ).locallyPathConnectedSpace
  obtain ⟨L, hLc, hLf⟩ := U.exists_lift hfc
  -- the cusp at a vertex
  have hcusp : ∀ z ∈ Q, ∃ c, Tendsto L (comap Subtype.val (𝓝 z)) (cusp c) := by
    intro z hz
    obtain ⟨hzb, hzP⟩ := hz
    have hzQ : z ∈ Q := ⟨hzb, hzP⟩
    obtain ⟨hnb, hconn⟩ := neBot_and_isPreconnected_comap hQ hzQ
    refine (U.existsUnique_tendsto_cusp hconn hLc ?_).exists
    simp only [hLf]
    refine hasBasis_cocompact.tendsto_right_iff.mpr fun A hA => ?_
    obtain ⟨u, hu, hzu, hun⟩ : ∃ u : Set ℂ, IsOpen u ∧ z ∈ u ∧ ∀ w : D, (w : ℂ) ∈ u → f w ∉ A := by
      have hcl : IsClosed (φ ⁻¹' (Subtype.val '' A)) :=
        (hA.image continuous_subtype_val).isClosed.preimage hφ
      obtain ⟨u, hu, hue⟩ := isOpen_induced_iff.mp hcl.isOpen_compl
      refine ⟨u, hu, ?_, fun w hw hwA => ?_⟩
      · have hmem : (⟨z, hzb⟩ : closedBall (0 : ℂ) 1) ∈ (φ ⁻¹' (Subtype.val '' A))ᶜ := by
          rintro ⟨x, -, hx⟩
          exact x.2 (hx ▸ hzP)
        rw [← hue] at hmem
        exact hmem
      · have h : j w ∈ Subtype.val ⁻¹' u := hw
        rw [hue] at h
        exact h ⟨f w, hwA, rfl⟩
    exact mem_of_superset (preimage_mem_comap (hu.mem_nhds hzu)) fun w hw => hun w hw
  choose c hc using hcusp
  -- a side on the edge and its lift
  obtain ⟨f₀, k₀, hfk⟩ := T₀.side_surjective i
  obtain ⟨a, b, d, hcor, hπc⟩ := hπ.surj (f₀, k₀)
  have hab : U.label s(a, b) = some i := by rw [hπ.label_eq a b d hcor, hπc, hfk]
  obtain ⟨Lu, hLuc, hLup, hLu0, hLu1⟩ := U.exists_lift_edgeArc hL hcor
  rw [hπc] at hLup
  set u : Ioo (0 : ℝ) 1 → {x : K // x ∉ P} := FareySet.edgeArc T₀ f₀ k₀
  have huE : range u = T₀.edgeSet i := hfk ▸ FareySet.range_edgeArc T₀ f₀ k₀
  -- the edge in the disc
  have hσex : ∀ t, ∃ z : D, (z : ℂ) ∈ sphere (0 : ℂ) 1 ∧ f z = u t := by
    intro t
    obtain ⟨z, hz, hzu⟩ := hsub (subset_closure ⟨u t, huE ▸ mem_range_self t, rfl⟩)
    exact ⟨⟨z.1, z.2, fun ⟨_, h⟩ => (u t).2 (hzu ▸ h)⟩, hz, Subtype.ext hzu⟩
  choose σ hσs hσ using hσex
  have hσc : Continuous σ := by
    rw [hfemb.isEmbedding.continuous_iff, show f ∘ σ = u from funext hσ]
    exact (FareySet.isClosedEmbedding_edgeArc T₀ f₀ k₀).continuous
  obtain ⟨g, hg⟩ := U.exists_smul_eq_lift hLuc (hLc.comp hσc) fun t => by
    rw [hLup, Function.comp_apply, hLf, hσ]
  -- the vertices at its ends
  have hend : ∀ (l : Filter (Ioo (0 : ℝ) 1)) [l.NeBot],
      (∀ s ∈ l, ∃ t ∈ l, t ⊆ s ∧ IsPreconnected t) → Tendsto u l (cocompact _) →
      ∀ e, Tendsto Lu l (cusp e) → ∃ z, ∃ hz : z ∈ Q, c z hz = g • e := by
    intro l _ hl hu e he
    have hco : Tendsto σ l (cocompact D) := by
      refine hasBasis_cocompact.tendsto_right_iff.mpr fun A hA => ?_
      filter_upwards [hu.eventually (hA.image hfc).compl_mem_cocompact] with t ht
      exact fun h => ht ⟨σ t, h, hσ t⟩
    obtain ⟨z, hz, hlim⟩ := hjemb.exists_tendsto_of_tendsto_cocompact hQfin hjr
      (pι := fun s : Set _ => s ∈ l ∧ IsPreconnected s) (s := id)
      ⟨fun s => ⟨fun h => (hl s h).imp fun t ⟨h1, h2, h3⟩ => ⟨⟨h1, h3⟩, h2⟩,
        fun ⟨t, ⟨h1, _⟩, h2⟩ => mem_of_superset h1 h2⟩⟩
      hco fun t ht => ht.2.image σ hσc.continuousOn
    refine ⟨z.1, hz, U.eq_of_tendsto_cusp (l := l) (L := L ∘ σ)
      ((hc z.1 hz).comp (tendsto_comap_iff.mpr ?_)) ?_⟩
    · exact (continuous_subtype_val.tendsto z).comp hlim
    · simpa only [← funext hg] using U.tendsto_smul_cusp g he
  have := FareySet.neBot_comap_zero
  have := FareySet.neBot_comap_one
  obtain ⟨z₀, hz₀, hcz₀⟩ := hend _ (fun s => FareySet.exists_isPreconnected_comap_zero)
    (((U.tendsto_cusp a).comp hLu0).congr hLup) a hLu0
  obtain ⟨z₁, hz₁, hcz₁⟩ := hend _ (fun s => FareySet.exists_isPreconnected_comap_one)
    (((U.tendsto_cusp b).comp hLu1).congr hLup) b hLu1
  have hne01 : z₀ ≠ z₁ := by
    rintro rfl
    exact (U.isEdge_of_label_eq_some hab).ne (smul_left_cancel g (hcz₀.symm.trans hcz₁))
  have hQ1 : (1 : ℂ) ∈ Q ∧ (-1 : ℂ) ∈ Q := by
    rcases hQ hz₀ with rfl | rfl <;> rcases hQ hz₁ with rfl | rfl <;>
      first | exact absurd rfl hne01 | exact ⟨hz₀, hz₁⟩ | exact ⟨hz₁, hz₀⟩
  have hlab : U.label s(c 1 hQ1.1, c (-1) hQ1.2) = some i := by
    have h : U.label s(c z₀ hz₀, c z₁ hz₁) = some i := by
      rw [hcz₀, hcz₁, U.label_smul_mk]
      exact hab
    rcases hQ hz₀ with rfl | rfl <;> rcases hQ hz₁ with rfl | rfl <;>
      first | exact absurd rfl hne01 | exact h | exact Sym2.eq_swap ▸ h
  -- the half circle which the edge does not use
  have hσim : ∀ t, (σ t : ℂ).im ≠ 0 := by
    intro t h0
    have hn := hσs t
    rw [mem_sphere_zero_iff_norm] at hn
    have hre := Complex.normSq_eq_norm_sq (σ t : ℂ)
    rw [Complex.normSq_apply, hn, h0] at hre
    rcases mul_self_eq_one_iff.mp (by linarith : (σ t : ℂ).re * (σ t : ℂ).re = 1) with h | h
    · exact (σ t).2.2 (show (σ t : ℂ) ∈ Q from
        (Complex.ext (by simp [h]) (by simp [h0]) : (σ t : ℂ) = 1) ▸ hQ1.1)
    · exact (σ t).2.2 (show (σ t : ℂ) ∈ Q from
        (Complex.ext (by simp [h]) (by simp [h0]) : (σ t : ℂ) = -1) ▸ hQ1.2)
  obtain ⟨ε, hε, hside⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ t, ε * (σ t : ℂ).im < 0 := by
    have him : Continuous fun t => (σ t : ℂ).im :=
      Complex.continuous_im.comp (continuous_subtype_val.comp hσc)
    by_cases hneg : ∃ t, (σ t : ℂ).im < 0
    · obtain ⟨t₀, ht₀⟩ := hneg
      have h := (isPreconnected_range him).subset_left_of_subset_union isOpen_Iio isOpen_Ioi
        (disjoint_left.2 fun x (h : x < 0) (h' : 0 < x) => lt_asymm h h')
        (by rintro _ ⟨t, rfl⟩; exact lt_or_gt_of_ne (hσim t))
        ⟨_, mem_range_self t₀, ht₀⟩
      exact ⟨1, Or.inl rfl, fun t => by simpa using h (mem_range_self t)⟩
    · push Not at hneg
      refine ⟨-1, Or.inr rfl, fun t => ?_⟩
      have := lt_of_le_of_ne (hneg t) (Ne.symm (hσim t))
      linarith
  have hAQ : ∀ t : Ioo (0 : ℝ) 1, halfCircle ε t ∈ D := fun t => by
    refine ⟨by rw [mem_closedBall_zero_iff, norm_halfCircle hε], fun h => ?_⟩
    have := mul_im_halfCircle_pos hε t.2.1 t.2.2
    rcases hQ h with h | h <;> rw [h] at this <;> simp at this
  let A : Ioo (0 : ℝ) 1 → D := fun t => ⟨halfCircle ε t, hAQ t⟩
  have hAc : Continuous A := ((continuous_halfCircle ε).comp continuous_subtype_val).subtype_mk _
  -- it runs in the boundary, hence in one boundary edge
  have hAb : ∀ t, ∃ e, T₀.IsBoundaryEdge e ∧ f (A t) ∈ T₀.edgeSet e := by
    intro t
    have hnE : f (A t) ∉ T₀.edgeSet i := by
      rw [← huE]
      rintro ⟨s, hs⟩
      have h : σ s = A t := hfinj ((hσ s).trans hs)
      have h1 := hside s
      have h2 := mul_im_halfCircle_pos hε t.2.1 t.2.2
      rw [h] at h1
      change ε * (halfCircle ε t).im < 0 at h1
      linarith
    rcases hcirc ⟨j (A t), by simpa [j] using norm_halfCircle hε t.1, rfl⟩ with h | h
    · refine absurd ?_ hnE
      have hcl : IsClosed (T₀.edgeSet i) := by
        rw [← huE]
        exact (FareySet.isClosedEmbedding_edgeArc T₀ f₀ k₀).isClosed_range
      rw [← hcl.closure_eq]
      exact closure_subtype.2 h
    · exact (Surface.IdealTriangulation.coe_mem_boundary_iff
        (U := ⟨Pᶜ, hP.isClosed.isOpen_compl⟩) T₀ (f (A t))).1 h
  have : Finite ι := U.finite_index
  obtain ⟨e, he, hAe⟩ : ∃ e, T₀.IsBoundaryEdge e ∧ ∀ t, f (A t) ∈ T₀.edgeSet e := by
    obtain ⟨e, he, het⟩ := hAb ⟨1 / 2, by norm_num, by norm_num⟩
    refine ⟨e, he, fun t => ?_⟩
    have hclosed : ∀ e, IsClosed ((f ∘ A) ⁻¹' T₀.edgeSet e) := fun e => by
      obtain ⟨f', k', rfl⟩ := T₀.side_surjective e
      rw [← FareySet.range_edgeArc]
      exact (FareySet.isClosedEmbedding_edgeArc T₀ f' k').isClosed_range.preimage (hfc.comp hAc)
    by_contra hnt
    have hc1 := hclosed e
    have hopen : IsOpen ((f ∘ A) ⁻¹' T₀.edgeSet e) := by
      have heq : (f ∘ A) ⁻¹' T₀.edgeSet e =
          (⋃ e' ∈ {e' | e' ≠ e}, (f ∘ A) ⁻¹' T₀.edgeSet e')ᶜ := by
        ext s
        simp only [mem_compl_iff, mem_iUnion, not_exists, mem_ofPred_eq, mem_preimage,
          Function.comp_apply]
        constructor
        · exact fun h e' hne h' => Set.disjoint_left.1 (T₀.edgeSet_disjoint hne) h' h
        · intro h
          obtain ⟨e'', -, h''⟩ := hAb s
          by_cases hee : e'' = e
          · exact hee ▸ h''
          · exact absurd h'' (h e'' hee)
      rw [heq]
      exact (Set.toFinite _).isClosed_biUnion (fun e' _ => hclosed e') |>.isOpen_compl
    exact hnt ((IsClopen.eq_univ ⟨hc1, hopen⟩ ⟨_, het⟩) ▸ mem_univ t :)
  obtain ⟨f₁, k₁, hfk₁⟩ := T₀.side_surjective e
  obtain ⟨a', b', d', hcor', hπc'⟩ := hπ.surj (f₁, k₁)
  have hab' : U.label s(a', b') = some e := by rw [hπ.label_eq a' b' d' hcor', hπc', hfk₁]
  obtain ⟨Lv, hLvc, hLvp, hLv0, hLv1⟩ := U.exists_lift_edgeArc hL hcor'
  rw [hπc'] at hLvp
  obtain ⟨θ, hθc, hθ⟩ := FareySet.exists_reparam T₀ f₁ k₁ (hfc.comp hAc)
    (fun t => hfk₁ ▸ hAe t)
  obtain ⟨g', hg'⟩ := U.exists_smul_eq_lift (hLvc.comp hθc) (hLc.comp hAc) fun t => by
    rw [Function.comp_apply, hLvp, hθ, Function.comp_apply, Function.comp_apply, hLf]
  -- its two vertices are at the ends of that edge
  have hend' : ∀ (l : Filter (Ioo (0 : ℝ) 1)) [l.NeBot] (z : ℂ) (hz : z ∈ Q),
      Tendsto (fun t : Ioo (0 : ℝ) 1 => (A t : ℂ)) l (𝓝 z) →
      c z hz = g' • a' ∨ c z hz = g' • b' := by
    intro l _ z hz hA
    have hA' : Tendsto (L ∘ A) l (cusp (c z hz)) := (hc z hz).comp (tendsto_comap_iff.mpr hA)
    have hθco : Tendsto θ l (cocompact (Ioo (0 : ℝ) 1)) := by
      refine hasBasis_cocompact.tendsto_right_iff.mpr fun B hB => ?_
      have hpA : Tendsto (fun t => f (A t)) l (cocompact {x : K // x ∉ P}) := by
        have h := (U.tendsto_cusp (c z hz)).comp hA'
        exact h.congr fun t => hLf (A t)
      have hBc : IsCompact (FareySet.edgeArc T₀ f₁ k₁ '' B) :=
        hB.image (FareySet.isClosedEmbedding_edgeArc T₀ f₁ k₁).continuous
      filter_upwards [hpA.eventually hBc.compl_mem_cocompact] with t ht
      exact fun h => ht ⟨θ t, h, hθ t⟩
    have hsup : Tendsto (fun t => g' • Lv (θ t)) l (cusp (g' • a') ⊔ cusp (g' • b')) := by
      have h0 := U.tendsto_smul_cusp g' hLv0
      have h1 := U.tendsto_smul_cusp g' hLv1
      exact ((h0.sup_sup h1).mono_left FareySet.cocompact_Ioo_le).comp hθco
    rw [show (fun t => g' • Lv (θ t)) = L ∘ A from funext hg'] at hsup
    by_contra hne
    push Not at hne
    exact hA'.not_tendsto (disjoint_sup_right.mpr
      ⟨U.disjoint_cusp _ _ hne.1, U.disjoint_cusp _ _ hne.2⟩) hsup
  have hlim : ∀ s : ℝ, Tendsto (fun t : Ioo (0 : ℝ) 1 => (A t : ℂ)) (comap Subtype.val (𝓝 s))
      (𝓝 (halfCircle ε s)) := fun s =>
    ((continuous_halfCircle ε).tendsto s).comp tendsto_comap
  have e1 : halfCircle ε 0 = 1 := Complex.ext (by simp [halfCircle]) (by simp [halfCircle])
  have e2 : halfCircle ε 1 = -1 := Complex.ext (by simp [halfCircle]) (by simp [halfCircle])
  have hp1 := hend' _ 1 hQ1.1 (e1 ▸ hlim 0)
  have hp2 := hend' _ (-1) hQ1.2 (e2 ▸ hlim 1)
  have hne' : c 1 hQ1.1 ≠ c (-1) hQ1.2 := (U.isEdge_of_label_eq_some hlab).ne
  have hlab' : U.label s(c 1 hQ1.1, c (-1) hQ1.2) = some e := by
    rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hne'
    · rw [h1, h2, U.label_smul_mk, hab']
    · rw [h1, h2, Sym2.eq_swap, U.label_smul_mk, hab']
    · exact absurd (h1.trans h2.symm) hne'
  exact hi (Option.some_injective _ (hlab.symm.trans hlab') ▸ he)

end MarkedSurface
