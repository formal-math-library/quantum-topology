/-
Bicollar neighbourhoods: the round sphere, a half-plane in the half-space, a slice of a product
with the circle, obstructions, and the boundary of a bicollared surface.
-/
import Canon.Lemmas.TopManifold.Boundary
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.ProjIcc

/-!
# Examples and obstructions for bicollar neighbourhoods

Statements behind the tests of two-sided subsets, with the clauses of a bicollar neighbourhood
written out.

* `Manifold3.exists_bicollarNhd_sphere`: the radial bicollar of the unit sphere of a proper normed
  space is an embedding onto a neighbourhood of the sphere.
* `Manifold3.exists_bicollarNhd_halfPlane`: the half-plane `{x₁ = 0}` of the closed half-space
  `{x₀ ≥ 0}` of 3-space has a bicollar neighbourhood that keeps the coordinate `x₀`.
* `Manifold3.mem_boundary_euclideanHalfSpace_three_iff`: the boundary of the half-space is
  `{x₀ = 0}`.
* `Manifold3.not_mem_nhds_range_of_isEmbedding_Icc`: an embedded arc in a space of dimension at
  least two is not a neighbourhood of its middle point.
* `Manifold3.not_exists_injective_Icc_Ici`: no injective path in the half-line `[0, ∞)` has the end
  point `0` in its middle.
* `Manifold3.not_exists_bicollarNhd_of_subset`: a nonempty subset of a set `B` with empty interior
  has no bicollar neighbourhood compatible with `B`;
  `Manifold3.interior_coord_zero_euclideanHalfSpace`: the boundary plane of the half-space has
  empty interior.
* `Manifold3.not_exists_bicollar_univ`: the whole space has no bicollar.
* `Manifold3.exists_bicollarNhd_slice_circle`: the slice `X × {1}` of `X × S¹` has a bicollar
  neighbourhood that keeps the first coordinate.
* `Manifold3.mem_boundary_three_iff_of_bicollarNhd`: a point of a surface with a bicollar
  neighbourhood is a boundary point of the ambient space exactly when it is a boundary point of
  the surface.
-/

open Set Topology Metric
open scoped Manifold

namespace Manifold3

/-- The radial bicollar `(x, t) ↦ (1 + t / 2) x` of the unit sphere of a proper real normed space:
an embedding of `S × [-1, 1]` onto a neighbourhood of the sphere, with the sphere as middle
level. -/
theorem exists_bicollarNhd_sphere (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] :
    ∃ h : sphere (0 : E) 1 × Icc (-1 : ℝ) 1 → E, IsEmbedding h ∧
      (∀ (x : sphere (0 : E) 1) (t : Icc (-1 : ℝ) 1), (t : ℝ) = 0 → h (x, t) = x) ∧
      range h ∈ 𝓝ˢ (sphere (0 : E) 1) := by
  refine ⟨fun p => (1 + (p.2 : ℝ) / 2) • (p.1 : E), ?_, ?_, ?_⟩
  · refine (Continuous.isClosedEmbedding (by fun_prop) ?_).isEmbedding
    rintro ⟨⟨x, hx⟩, ⟨t, ht⟩⟩ ⟨⟨x', hx'⟩, ⟨t', ht'⟩⟩ h
    simp only [mem_sphere_iff_norm, sub_zero] at hx hx'
    simp only at h
    have hpos : 0 < 1 + t / 2 := by linarith [ht.1]
    have hpos' : 0 < 1 + t' / 2 := by linarith [ht'.1]
    have hn := congrArg norm h
    rw [norm_smul, norm_smul, hx, hx', mul_one, mul_one, Real.norm_of_nonneg hpos.le,
      Real.norm_of_nonneg hpos'.le] at hn
    have htt : t = t' := by linarith
    subst htt
    have hxx : x = x' := smul_right_injective E hpos.ne' h
    subst hxx
    rfl
  · intro x t ht
    simp [ht]
  · rw [mem_nhdsSet_iff_exists]
    refine ⟨{y : E | 1 / 2 < ‖y‖ ∧ ‖y‖ < 3 / 2}, ?_, ?_, ?_⟩
    · exact (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
    · intro y hy
      rw [mem_sphere_zero_iff_norm] at hy
      show 1 / 2 < ‖y‖ ∧ ‖y‖ < 3 / 2
      rw [hy]
      constructor <;> norm_num
    · rintro y ⟨hy1, hy2⟩
      have hy0 : ‖y‖ ≠ 0 := by linarith
      have hmem : ‖y‖⁻¹ • y ∈ sphere (0 : E) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy0]
      have ht : 2 * (‖y‖ - 1) ∈ Icc (-1 : ℝ) 1 := by
        constructor <;> linarith
      refine ⟨(⟨‖y‖⁻¹ • y, hmem⟩, ⟨2 * (‖y‖ - 1), ht⟩), ?_⟩
      show (1 + 2 * (‖y‖ - 1) / 2) • ‖y‖⁻¹ • y = y
      rw [smul_smul]
      have : (1 + 2 * (‖y‖ - 1) / 2) * ‖y‖⁻¹ = 1 := by
        field_simp
        ring
      rw [this, one_smul]

/-- A point of the closed half-space of 3-space is a boundary point exactly when its coordinate
of index `0` vanishes. -/
theorem mem_boundary_euclideanHalfSpace_three_iff (x : EuclideanHalfSpace 3) :
    x ∈ (𝓡∂ 3).boundary (EuclideanHalfSpace 3) ↔ x.1 0 = 0 := by
  change (𝓡∂ 3).IsBoundaryPoint x ↔ _
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
  simp only [mfld_simps]
  exact eq_comm

/-- In the closed half-space `{x₀ ≥ 0}` of 3-space the half-plane `{x₁ = 0}` has the bicollar
neighbourhood `(p, t) ↦ p + t e₁`, which does not change the coordinate `x₀`. -/
theorem exists_bicollarNhd_halfPlane :
    ∃ h : {p : EuclideanHalfSpace 3 | p.1 1 = 0} × Icc (-1 : ℝ) 1 → EuclideanHalfSpace 3,
      IsEmbedding h ∧
      (∀ (x : {p : EuclideanHalfSpace 3 | p.1 1 = 0}) (t : Icc (-1 : ℝ) 1), (t : ℝ) = 0 →
        h (x, t) = x) ∧
      range h ∈ 𝓝ˢ {p : EuclideanHalfSpace 3 | p.1 1 = 0} ∧
      ∀ (x : {p : EuclideanHalfSpace 3 | p.1 1 = 0}) (t : Icc (-1 : ℝ) 1),
        (h (x, t)).1 0 = x.1.1 0 := by
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  let b : {p : EuclideanHalfSpace 3 | p.1 1 = 0} × Icc (-1 : ℝ) 1 → EuclideanHalfSpace 3 :=
    fun q => ⟨q.1.1.1 + (q.2 : ℝ) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ), by
      have := q.1.1.2
      simpa using this⟩
  let g : EuclideanHalfSpace 3 → {p : EuclideanHalfSpace 3 | p.1 1 = 0} × Icc (-1 : ℝ) 1 :=
    fun q => (⟨⟨q.1 - (q.1 1) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ), by
      have := q.2
      simpa using this⟩, by simp⟩, projIcc (-1) 1 hle (q.1 1))
  have hcoord : Continuous fun q : EuclideanHalfSpace 3 => q.1 1 :=
    (EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_subtype_val
  have hb : Continuous b := by
    apply Continuous.subtype_mk
    fun_prop
  have hg : Continuous g := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      apply Continuous.subtype_mk
      have h1 : Continuous fun q : EuclideanHalfSpace 3 => q.1 := continuous_subtype_val
      fun_prop
    · exact continuous_projIcc.comp hcoord
  have hgb : Function.LeftInverse g b := by
    rintro ⟨⟨⟨p, hp0⟩, hp1⟩, ⟨t, ht⟩⟩
    have hp1' : p 1 = 0 := hp1
    simp only [b, g]
    refine Prod.ext (Subtype.ext (Subtype.ext ?_)) (Subtype.ext ?_)
    · simp [hp1']
    · simp [hp1', projIcc_of_mem hle ht]
  refine ⟨b, Function.LeftInverse.isEmbedding hgb hg hb, ?_, ?_, ?_⟩
  · rintro ⟨⟨p, hp0⟩, hp1⟩ ⟨t, ht⟩ h0
    have : t = 0 := h0
    subst this
    apply Subtype.ext
    simp [b]
  · rw [mem_nhdsSet_iff_exists]
    refine ⟨{q : EuclideanHalfSpace 3 | q.1 1 ∈ Ioo (-1 : ℝ) 1}, isOpen_Ioo.preimage hcoord, ?_, ?_⟩
    · intro q hq
      have hq' : q.1 1 = 0 := hq
      show q.1 1 ∈ Ioo (-1 : ℝ) 1
      rw [hq']
      constructor <;> norm_num
    · intro q hq
      have hq' : q.1 1 ∈ Ioo (-1 : ℝ) 1 := hq
      refine ⟨g q, ?_⟩
      apply Subtype.ext
      simp only [b, g]
      rw [projIcc_of_mem hle ⟨hq'.1.le, hq'.2.le⟩]
      simp
  · rintro ⟨⟨p, hp0⟩, hp1⟩ ⟨t, ht⟩
    simp [b]

/-- An embedded arc in a real normed space of dimension at least two is not a neighbourhood of
its middle point. -/
theorem not_mem_nhds_range_of_isEmbedding_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hE : 1 < Module.rank ℝ E) {γ : Icc (-1 : ℝ) 1 → E} (hγ : IsEmbedding γ) :
    range γ ∉ 𝓝 (γ ⟨0, by norm_num⟩) := by
  intro hn
  set mid : Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩ with hmid
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hn
  -- the punctured ball is connected
  have hA : IsPreconnected (ball (γ mid) ε \ {γ mid}) := by
    have h1 : IsPreconnected (({0} : Set E)ᶜ) :=
      (isConnected_compl_singleton_of_one_lt_rank hE 0).isPreconnected
    have h2 : ball (γ mid) ε \ {γ mid} = OpenPartialHomeomorph.univBall (γ mid) ε '' {0}ᶜ := by
      ext y
      constructor
      · rintro ⟨hy, hy'⟩
        have hyt : y ∈ (OpenPartialHomeomorph.univBall (γ mid) ε).target := by
          rw [OpenPartialHomeomorph.univBall_target _ hε]
          exact hy
        refine ⟨(OpenPartialHomeomorph.univBall (γ mid) ε).symm y, ?_,
          (OpenPartialHomeomorph.univBall (γ mid) ε).right_inv hyt⟩
        intro h0
        have h0' : (OpenPartialHomeomorph.univBall (γ mid) ε).symm y = 0 := h0
        have := (OpenPartialHomeomorph.univBall (γ mid) ε).right_inv hyt
        rw [h0', OpenPartialHomeomorph.univBall_apply_zero] at this
        exact hy' this.symm
      · rintro ⟨x, hx, rfl⟩
        have hxs : x ∈ (OpenPartialHomeomorph.univBall (γ mid) ε).source := by
          rw [OpenPartialHomeomorph.univBall_source]
          trivial
        have hxt := (OpenPartialHomeomorph.univBall (γ mid) ε).map_source hxs
        rw [OpenPartialHomeomorph.univBall_target _ hε] at hxt
        refine ⟨hxt, ?_⟩
        intro h0
        have h0' : OpenPartialHomeomorph.univBall (γ mid) ε x = γ mid := h0
        have h3 := (OpenPartialHomeomorph.univBall (γ mid) ε).left_inv hxs
        rw [h0', OpenPartialHomeomorph.univBall_symm_apply_center] at h3
        exact hx h3.symm
    rw [h2]
    exact h1.image _ (OpenPartialHomeomorph.continuous_univBall _ _).continuousOn
  -- so is its preimage in the interval, and the values of its points in the real line
  have hs : IsPreconnected (γ ⁻¹' (ball (γ mid) ε \ {γ mid})) := by
    rw [← hγ.isInducing.isPreconnected_image,
      image_preimage_eq_of_subset (sdiff_subset.trans hball)]
    exact hA
  have hJ : IsPreconnected (Subtype.val '' (γ ⁻¹' (ball (γ mid) ε \ {γ mid}))) :=
    hs.image _ continuous_subtype_val.continuousOn
  -- points of the interval close to the middle are mapped into the ball
  have hcont : ∀ᶠ t in 𝓝 mid, γ t ∈ ball (γ mid) ε :=
    hγ.continuous.continuousAt (ball_mem_nhds _ hε)
  obtain ⟨δ, hδ, hδball⟩ := Metric.eventually_nhds_iff.1 hcont
  set τ : ℝ := min (δ / 2) 1 with hτ
  have hτ0 : 0 < τ := lt_min (by linarith) one_pos
  have hτ1 : τ ≤ 1 := min_le_right _ _
  have hτδ : τ < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hpos : τ ∈ Subtype.val '' (γ ⁻¹' (ball (γ mid) ε \ {γ mid})) := by
    refine ⟨⟨τ, by linarith, hτ1⟩, ⟨hδball ?_, ?_⟩, rfl⟩
    · rw [Subtype.dist_eq, Real.dist_eq]
      simp only [hmid, sub_zero, abs_of_pos hτ0]
      exact hτδ
    · intro h
      have h' := hγ.injective h
      have : τ = 0 := congrArg Subtype.val h'
      linarith
  have hneg : -τ ∈ Subtype.val '' (γ ⁻¹' (ball (γ mid) ε \ {γ mid})) := by
    refine ⟨⟨-τ, by linarith, by linarith⟩, ⟨hδball ?_, ?_⟩, rfl⟩
    · rw [Subtype.dist_eq, Real.dist_eq]
      simp only [hmid, sub_zero, abs_neg, abs_of_pos hτ0]
      exact hτδ
    · intro h
      have h' := hγ.injective h
      have : -τ = 0 := congrArg Subtype.val h'
      linarith
  have hzero : (0 : ℝ) ∈ Subtype.val '' (γ ⁻¹' (ball (γ mid) ε \ {γ mid})) :=
    hJ.ordConnected.out hneg hpos ⟨by linarith, hτ0.le⟩
  obtain ⟨t, ht, ht0⟩ := hzero
  have : t = mid := Subtype.ext ht0
  rw [this] at ht
  exact ht.2 rfl

/-- No injective path `γ : [-1, 1] → [0, ∞)` passes through the end point `0` at its middle
parameter: an injective path is strictly monotone. -/
theorem not_exists_injective_Icc_Ici :
    ¬ ∃ γ : Icc (-1 : ℝ) 1 → Ici (0 : ℝ), Continuous γ ∧ Function.Injective γ ∧
      (γ ⟨0, by norm_num⟩ : ℝ) = 0 := by
  rintro ⟨γ, hγc, hγi, hγ0⟩
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  set f : ℝ → ℝ := fun s => (γ (projIcc (-1) 1 hle s) : ℝ) with hf
  have hfc : Continuous f := by fun_prop
  have hfi : InjOn f (Icc (-1) 1) := by
    intro s hs s' hs' h
    have h1 : γ (projIcc (-1) 1 hle s) = γ (projIcc (-1) 1 hle s') := Subtype.ext h
    have h2 := hγi h1
    simp only [projIcc_of_mem hle hs, projIcc_of_mem hle hs'] at h2
    exact congrArg Subtype.val h2
  have h0 : f 0 = 0 := by
    have : projIcc (-1) 1 hle 0 = ⟨0, by norm_num⟩ := projIcc_of_mem hle (by norm_num)
    simp only [hf, this]
    exact hγ0
  have hnn : ∀ s, 0 ≤ f s := fun s => (γ (projIcc (-1) 1 hle s)).2
  rcases hfc.continuousOn.strictMonoOn_of_injOn_Icc' hle hfi with hm | hm
  · have := hm (by norm_num : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1) (by norm_num : (0 : ℝ) ∈ Icc (-1 : ℝ) 1)
      (by norm_num)
    linarith [hnn (-1)]
  · have := hm (by norm_num : (0 : ℝ) ∈ Icc (-1 : ℝ) 1) (by norm_num : (1 : ℝ) ∈ Icc (-1 : ℝ) 1)
      (by norm_num)
    linarith [hnn 1]

/-- A nonempty subset `S` of a set `B` with empty interior has no bicollar neighbourhood
compatible with `B`: the neighbourhood would lie in `B`. -/
theorem not_exists_bicollarNhd_of_subset {M : Type*} [TopologicalSpace M] {B S : Set M}
    (hSB : S ⊆ B) (hne : S.Nonempty) (hB : interior B = ∅) :
    ¬ ∃ h : S × Icc (-1 : ℝ) 1 → M, IsEmbedding h ∧
      (∀ (x : S) (t : Icc (-1 : ℝ) 1), (t : ℝ) = 0 → h (x, t) = x) ∧
      range h ∈ 𝓝ˢ S ∧ h '' {p | (p.1 : M) ∈ B} = range h ∩ B := by
  rintro ⟨h, -, -, hn, hB'⟩
  obtain ⟨x, hx⟩ := hne
  have hsub : range h ⊆ B := by
    rintro _ ⟨p, rfl⟩
    have : h p ∈ h '' {p | (p.1 : M) ∈ B} := ⟨p, hSB p.1.2, rfl⟩
    rw [hB'] at this
    exact this.2
  have hx' : B ∈ 𝓝 x := Filter.mem_of_superset (nhds_le_nhdsSet hx hn) hsub
  have : x ∈ interior B := mem_interior_iff_mem_nhds.2 hx'
  rw [hB] at this
  exact this

/-- The whole of a nonempty space has no bicollar: the end of a fibre would have to lie on the
middle level. -/
theorem not_exists_bicollar_univ {M : Type*} [Nonempty M] :
    ¬ ∃ h : ↥(univ : Set M) × Icc (-1 : ℝ) 1 → M, Function.Injective h ∧
      ∀ (x : ↥(univ : Set M)) (t : Icc (-1 : ℝ) 1), (t : ℝ) = 0 → h (x, t) = x := by
  rintro ⟨h, hinj, h0⟩
  obtain ⟨x⟩ := ‹Nonempty M›
  have h1 : h (⟨h (⟨x, mem_univ x⟩, ⟨1, by norm_num⟩), mem_univ _⟩, ⟨0, by norm_num⟩) =
      h (⟨x, mem_univ x⟩, ⟨1, by norm_num⟩) := h0 _ _ rfl
  have h2 := congrArg (fun p => (p.2 : ℝ)) (hinj h1)
  simp at h2

/-- The boundary plane `{x₀ = 0}` of the closed half-space has empty interior. -/
theorem interior_coord_zero_euclideanHalfSpace (n : ℕ) [NeZero n] :
    interior {x : EuclideanHalfSpace n | x.1 0 = 0} = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  rw [mem_interior_iff_mem_nhds] at hx
  have hx0 : x.1 0 = 0 := by
    have : x ∈ {x : EuclideanHalfSpace n | x.1 0 = 0} := mem_of_mem_nhds hx
    exact this
  let γ : ℝ → EuclideanHalfSpace n := fun s =>
    ⟨x.1 + |s| • EuclideanSpace.single (0 : Fin n) (1 : ℝ), by
      have := x.2
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, if_true,
        smul_eq_mul, mul_one]
      positivity⟩
  have hγ : Continuous γ := by
    apply Continuous.subtype_mk
    fun_prop
  have hγ0 : γ 0 = x := by
    apply Subtype.ext
    simp [γ]
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ {x : EuclideanHalfSpace n | x.1 0 = 0} := by
    apply hγ.continuousAt
    rw [hγ0]
    exact hx
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have h1 : γ (ε / 2) ∈ {x : EuclideanHalfSpace n | x.1 0 = 0} := by
    apply hball
    rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith
  have h2 : (γ (ε / 2)).1 0 = 0 := h1
  simp only [γ, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, if_true,
    smul_eq_mul, mul_one, hx0, zero_add, abs_of_pos (half_pos hε)] at h2
  linarith

/-- The slice `X × {1}` of a product `X × S¹` has the bicollar neighbourhood
`((x, 1), t) ↦ (x, exp t)`, which does not change the first coordinate. -/
theorem exists_bicollarNhd_slice_circle (X : Type*) [TopologicalSpace X] :
    ∃ h : {p : X × Circle | p.2 = 1} × Icc (-1 : ℝ) 1 → X × Circle, IsEmbedding h ∧
      (∀ (x : {p : X × Circle | p.2 = 1}) (t : Icc (-1 : ℝ) 1), (t : ℝ) = 0 → h (x, t) = x) ∧
      range h ∈ 𝓝ˢ {p : X × Circle | p.2 = 1} ∧
      ∀ (x : {p : X × Circle | p.2 = 1}) (t : Icc (-1 : ℝ) 1), (h (x, t)).1 = x.1.1 := by
  -- the arc `t ↦ exp t`, `t ∈ [-1, 1]`, of the circle is embedded
  have harc : IsEmbedding fun t : Icc (-1 : ℝ) 1 => Circle.exp t := by
    refine (Continuous.isClosedEmbedding (by fun_prop) ?_).isEmbedding
    intro s t h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    have hs := s.2
    have ht := t.2
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have hm0 : m = 0 := by
      have h1 : (-1 : ℝ) < m := by
        by_contra hcon
        have : (m : ℝ) ≤ -1 := not_lt.1 hcon
        nlinarith [hs.1, hs.2, ht.1, ht.2]
      have h2 : (m : ℝ) < 1 := by
        by_contra hcon
        have : (1 : ℝ) ≤ m := not_lt.1 hcon
        nlinarith [hs.1, hs.2, ht.1, ht.2]
      have h1' : (-1 : ℤ) < m := by exact_mod_cast h1
      have h2' : m < (1 : ℤ) := by exact_mod_cast h2
      omega
    apply Subtype.ext
    rw [hm, hm0]
    simp
  -- the slice is a copy of `X`
  have hfst : IsEmbedding fun p : {p : X × Circle | p.2 = 1} => p.1.1 := by
    refine Function.LeftInverse.isEmbedding (f := fun x : X => (⟨(x, 1), rfl⟩ : {p : X × Circle |
      p.2 = 1})) ?_ (Continuous.subtype_mk (by fun_prop) _)
      (continuous_fst.comp continuous_subtype_val)
    intro p
    exact Subtype.ext (Prod.ext rfl (Eq.symm p.2))
  refine ⟨fun q => (q.1.1.1, Circle.exp q.2), hfst.prodMap harc, ?_, ?_, fun _ _ => rfl⟩
  · intro x t ht
    refine Prod.ext rfl ?_
    change Circle.exp (t : ℝ) = x.1.2
    rw [ht, Circle.exp_zero]
    exact Eq.symm x.2
  · have hopen : IsOpenMap fun t : ℝ => Circle.exp t :=
      Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap
    refine mem_nhdsSet_iff_exists.2
      ⟨{p : X × Circle | p.2 ∈ (fun t : ℝ => Circle.exp t) '' Ioo (-1 : ℝ) 1}, ?_, ?_, ?_⟩
    · exact (hopen _ isOpen_Ioo).preimage continuous_snd
    · intro p hp
      refine ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
      change Circle.exp 0 = p.2
      rw [Circle.exp_zero]
      exact Eq.symm hp
    · rintro p ⟨t, ht, htp⟩
      refine ⟨(⟨(p.1, 1), rfl⟩, ⟨t, ht.1.le, ht.2.le⟩), ?_⟩
      exact Prod.ext rfl htp

/-- The middle point of the interval `[-1, 1]` has a neighbourhood homeomorphic to an open subset
of the line. -/
theorem exists_chart_Icc_zero :
    ∃ φ : OpenPartialHomeomorph (Icc (-1 : ℝ) 1) (EuclideanSpace ℝ (Fin 1)),
      (⟨0, by norm_num⟩ : Icc (-1 : ℝ) 1) ∈ φ.source := by
  have : Fact ((-1 : ℝ) < 1) := ⟨by norm_num⟩
  rw [← Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph (𝓡∂ 1),
    (𝓡∂ 1).isInteriorPoint_iff_not_isBoundaryPoint]
  intro hb
  have hb' : (⟨0, by norm_num⟩ : Icc (-1 : ℝ) 1) ∈ (𝓡∂ 1).boundary (Icc (-1 : ℝ) 1) := hb
  rw [boundary_Icc] at hb'
  rcases hb' with h | h
  · have := congrArg Subtype.val h
    simp at this
  · have := congrArg Subtype.val h
    simp at this

/-- **The part of a bicollared surface in the boundary is its boundary.** Let `h` be a bicollar
neighbourhood of a subset `S` of a space `M`, and `x` a point of `S` that has a neighbourhood in
`S` homeomorphic to an open subset of the closed half-plane. Then `x` is a boundary point of `M`
as a 3-manifold exactly when it is a boundary point of `S` as a surface. -/
theorem mem_boundary_three_iff_of_bicollarNhd {M : Type*} [TopologicalSpace M] {S : Set M}
    {h : S × Icc (-1 : ℝ) 1 → M} (hh : IsEmbedding h)
    (h0 : ∀ (x : S) (t : Icc (-1 : ℝ) 1), (t : ℝ) = 0 → h (x, t) = x) (hn : range h ∈ 𝓝ˢ S)
    (x : S) (hx : ∃ ψ : OpenPartialHomeomorph S (EuclideanHalfSpace 2), x ∈ ψ.source) :
    (x : M) ∈ TopManifold.boundary 3 M ↔ x ∈ TopManifold.boundary 2 S := by
  set mid : Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩ with hmid
  -- an open set of `M` around `x` inside the bicollar neighbourhood, and its preimage
  have hxV : (x : M) ∈ interior (range h) :=
    mem_interior_iff_mem_nhds.2 (nhds_le_nhdsSet x.2 hn)
  set W : Set (S × Icc (-1 : ℝ) 1) := h ⁻¹' interior (range h) with hW
  have hWo : IsOpen W := isOpen_interior.preimage hh.continuous
  have hxW : (x, mid) ∈ W := by
    show h (x, mid) ∈ interior (range h)
    rw [h0 x mid rfl]
    exact hxV
  -- the bicollar restricts to an open embedding of the preimage
  have hf : IsOpenEmbedding fun w : W => h w := by
    refine ⟨hh.comp IsEmbedding.subtypeVal, ?_⟩
    have hr : (range fun w : W => h w) = interior (range h) := by
      ext y
      constructor
      · rintro ⟨w, rfl⟩
        exact w.2
      · intro hy
        obtain ⟨p, rfl⟩ := interior_subset hy
        exact ⟨⟨p, hy⟩, rfl⟩
    rw [hr]
    exact isOpen_interior
  have h1 := TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 3) hf ⟨(x, mid), hxW⟩
  have h2 : (⟨(x, mid), hxW⟩ : W) ∈ TopManifold.boundary 3 W ↔
      (x, mid) ∈ TopManifold.boundary 3 (S × Icc (-1 : ℝ) 1) := by
    rw [TopManifold.boundary_subtype_of_isOpen hWo]
    rfl
  have h3 := TopManifold.mem_boundary_prod_iff (k := 2) (m := 1) (y := x) (x := mid) hx
    exists_chart_Icc_zero
  change (x, mid) ∈ TopManifold.boundary 3 (S × Icc (-1 : ℝ) 1) ↔ _ at h3
  have h4 : h (x, mid) = x := h0 x mid rfl
  simp only [h4] at h1
  rw [h1, h2, h3]

end Manifold3
