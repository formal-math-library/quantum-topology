/-
Tori in the thickened torus `(S¹ × [0, 1]) × S¹` lying over graphs in the annulus.
-/
import Canon.Manifold3.Incompressible
import Canon.Manifold.Orientation.Interval
import Canon.Lemmas.Manifold3.IncompressibleExclusions
import Canon.Lemmas.Manifold3.LoopContractible
import Canon.Lemmas.Manifold3.SeifertProduct
import Canon.Lemmas.Manifold3.TwoSidedBasic

/-!
# Graph tori in the thickened torus

The thickened torus `T² × [0, 1]` is taken in the form `(S¹ × [0, 1]) × S¹`, the product of the
annulus `S¹ × [0, 1]` with the circle; its boundary consists of the tori at the levels `0` and
`1`. Over the graph of a continuous function `g : S¹ → [0, 1]` lies the torus
`graphTorus g = {((u, t), w) | t = g u}`; the level torus `levelTorus t = {((u, t'), w) | t' = t}`
is the case of a constant function.

* `Manifold3.ThickenedTorus.graphTorusHomeomorph`: a graph torus is a torus.
* `Manifold3.ThickenedTorus.boundary_eq_boundary`: the boundary of the thickened torus as a
  3-manifold consists of the two tori at the levels `0` and `1`.
* `Manifold3.ThickenedTorus.isTwoSided_graphTorus`: a graph torus is two-sided if `0 < g < 1`.
* `Manifold3.ThickenedTorus.not_isTwoSided_levelTorus_zero`: the boundary torus at level `0` is
  not.
* `Manifold3.ThickenedTorus.isLoopContractible_graphTorus`,
  `Manifold3.ThickenedTorus.isLoopIncompressible_graphTorus`: a graph torus satisfies the loop
  condition, in its homotopy form and as stated.
* `Manifold3.ThickenedTorus.isOrientableManifold`: the thickened torus is an orientable
  3-manifold.
* `Manifold3.ThickenedTorus.nonempty_seifertFibration_piece`: the pieces of the thickened torus
  cut along a closed union of graph tori are Seifert fibred.
-/

open Set Topology
open scoped Manifold

namespace Manifold3

namespace ThickenedTorus

/-- The boundary of the thickened torus `(S¹ × [0, 1]) × S¹`: the tori at the levels `0` and
`1`. -/
def boundary : Set ((Circle × Icc (0 : ℝ) 1) × Circle) :=
  {p | (p.1.2 : ℝ) = 0 ∨ (p.1.2 : ℝ) = 1}

/-- The torus of the thickened torus `(S¹ × [0, 1]) × S¹` that lies over the graph of a function
`g` on the circle, in the annulus. -/
def graphTorus (g : Circle → ℝ) : Set ((Circle × Icc (0 : ℝ) 1) × Circle) :=
  {p | (p.1.2 : ℝ) = g p.1.1}

/-- The level torus `S¹ × {t} × S¹` of the thickened torus `(S¹ × [0, 1]) × S¹`. -/
def levelTorus (t : ℝ) : Set ((Circle × Icc (0 : ℝ) 1) × Circle) :=
  {p | (p.1.2 : ℝ) = t}

/-- A graph torus is closed. -/
theorem isClosed_graphTorus {g : Circle → ℝ} (hg : Continuous g) : IsClosed (graphTorus g) :=
  isClosed_eq (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
    (hg.comp (continuous_fst.comp continuous_fst))

/-- A graph torus is homeomorphic to the torus `S¹ × S¹`, by forgetting the interval
coordinate. -/
def graphTorusHomeomorph {g : Circle → ℝ} (hg : Continuous g) (h : ∀ u, g u ∈ Icc (0 : ℝ) 1) :
    graphTorus g ≃ₜ Circle × Circle where
  toFun p := (p.1.1.1, p.1.2)
  invFun q := ⟨((q.1, ⟨g q.1, h q.1⟩), q.2), rfl⟩
  left_inv p := by
    rcases p with ⟨⟨⟨u, t⟩, w⟩, hp⟩
    change (t : ℝ) = g u at hp
    exact Subtype.ext (Prod.ext (Prod.ext rfl (Subtype.ext hp.symm)) rfl)
  right_inv q := rfl
  continuous_toFun :=
    ((continuous_fst.comp continuous_fst).comp continuous_subtype_val).prodMk
      (continuous_snd.comp continuous_subtype_val)
  continuous_invFun :=
    ((continuous_fst.prodMk ((hg.comp continuous_fst).subtype_mk _)).prodMk
      continuous_snd).subtype_mk _

/-- A graph torus is incompressible in the thickened torus: the retraction onto it along the
interval direction carries a disc that spans a loop of the torus into the torus. -/
theorem isLoopContractible_graphTorus {g : Circle → ℝ} (hg : Continuous g)
    (h : ∀ u, g u ∈ Icc (0 : ℝ) 1) : IsLoopContractible (graphTorus g) := by
  have hr : Continuous fun p : (Circle × Icc (0 : ℝ) 1) × Circle =>
      (((p.1.1, ⟨g p.1.1, h p.1.1⟩), p.2) : (Circle × Icc (0 : ℝ) 1) × Circle) :=
    ((continuous_fst.comp continuous_fst).prodMk
      ((hg.comp (continuous_fst.comp continuous_fst)).subtype_mk _)).prodMk continuous_snd
  intro d hd hdS
  refine ⟨_, hr.comp hd.continuous, ?_, fun z hz => ?_⟩
  · rintro _ ⟨z, rfl⟩
    rfl
  · have hz' : z ∈ d ⁻¹' graphTorus g := by
      rw [hdS]
      exact hz
    have h1 : ((d z).1.2 : ℝ) = g (d z).1.1 := hz'
    exact Prod.ext (Prod.ext rfl (Subtype.ext h1.symm)) rfl

/-- A graph torus satisfies the loop condition in the thickened torus: the boundary circle of
every compressing disc bounds a disc in the torus. -/
theorem isLoopIncompressible_graphTorus {g : Circle → ℝ} (hg : Continuous g)
    (h : ∀ u, g u ∈ Icc (0 : ℝ) 1) : IsLoopIncompressible (graphTorus g) :=
  (isLoopContractible_graphTorus hg h).isLoopIncompressible_of_torus
    ⟨graphTorusHomeomorph hg h⟩

/-- Pushing an interior level `t` of the interval `[0, 1]` by the amount `s ∈ [-1, 1]` gives the
interior level `t + s t (1 - t) / 2`. -/
theorem push_mem {t s : ℝ} (ht : 0 < t ∧ t < 1) (hs : s ∈ Icc (-1 : ℝ) 1) :
    0 < t + s * (t * (1 - t) / 2) ∧ t + s * (t * (1 - t) / 2) < 1 := by
  obtain ⟨h0, h1⟩ := ht
  obtain ⟨hs0, hs1⟩ := hs
  have h2 : 0 < t * (1 - t) := mul_pos h0 (by linarith)
  constructor
  · nlinarith [mul_nonneg h2.le (by linarith : (0 : ℝ) ≤ s + 1)]
  · nlinarith [mul_nonneg h2.le (by linarith : (0 : ℝ) ≤ 1 - s)]

/-- A graph torus over a function with values in the open interval `(0, 1)` is two-sided in the
thickened torus: pushing it along the interval direction gives a bicollar neighbourhood, which
misses the boundary. -/
theorem isTwoSidedRel_graphTorus {g : Circle → ℝ} (hg : Continuous g)
    (h : ∀ u, 0 < g u ∧ g u < 1) : IsTwoSidedRel boundary (graphTorus g) := by
  have hcomp : CompactSpace (graphTorus g) :=
    isCompact_iff_compactSpace.mp (isClosed_graphTorus hg).isCompact
  have hc : ∀ u, 0 < g u * (1 - g u) / 2 := fun u =>
    half_pos (mul_pos (h u).1 (by linarith [(h u).2]))
  have hmem : ∀ q : graphTorus g × Icc (-1 : ℝ) 1,
      g q.1.1.1.1 + q.2 * (g q.1.1.1.1 * (1 - g q.1.1.1.1) / 2) ∈ Icc (0 : ℝ) 1 := fun q =>
    ⟨(push_mem (h _) q.2.2).1.le, (push_mem (h _) q.2.2).2.le⟩
  have hu : Continuous fun q : graphTorus g × Icc (-1 : ℝ) 1 => q.1.1.1.1 :=
    (continuous_fst.comp continuous_fst).comp (continuous_subtype_val.comp continuous_fst)
  have hgu : Continuous fun q : graphTorus g × Icc (-1 : ℝ) 1 => g q.1.1.1.1 := hg.comp hu
  have hs : Continuous fun q : graphTorus g × Icc (-1 : ℝ) 1 => (q.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  refine isTwoSidedRel_of_isEmbedding
    (h := fun q => ((q.1.1.1.1, ⟨_, hmem q⟩), q.1.1.2)) ?_ ?_ ?_ ?_
  · refine (Continuous.isClosedEmbedding ?_ ?_).isEmbedding
    · refine (hu.prodMk (Continuous.subtype_mk ?_ _)).prodMk
        (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))
      exact hgu.add (hs.mul ((hgu.mul (continuous_const.sub hgu)).div_const 2))
    · rintro ⟨⟨⟨⟨u, t⟩, w⟩, hp⟩, s⟩ ⟨⟨⟨⟨u', t'⟩, w'⟩, hp'⟩, s'⟩ hq
      change (t : ℝ) = g u at hp
      change (t' : ℝ) = g u' at hp'
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at hq
      obtain ⟨⟨huu, hpush⟩, hww⟩ := hq
      subst huu hww
      have h3 : ((s : ℝ) - s') * (g u * (1 - g u) / 2) = 0 := by linarith
      have h4 : (s : ℝ) = s' := by
        rcases mul_eq_zero.mp h3 with h5 | h5
        · linarith
        · exact absurd h5 (hc u).ne'
      have h5 : t = t' := Subtype.ext (hp.trans hp'.symm)
      have h6 : s = s' := Subtype.ext h4
      subst h5 h6
      rfl
  · rintro ⟨⟨⟨u, t⟩, w⟩, hp⟩ s hs0
    change (t : ℝ) = g u at hp
    refine Prod.ext (Prod.ext rfl (Subtype.ext ?_)) rfl
    change g u + (s : ℝ) * (g u * (1 - g u) / 2) = t
    rw [hs0, hp]
    ring
  · have hopen : IsOpen {p : (Circle × Icc (0 : ℝ) 1) × Circle |
        |(p.1.2 : ℝ) - g p.1.1| < g p.1.1 * (1 - g p.1.1) / 2} := by
      have h1 : Continuous fun p : (Circle × Icc (0 : ℝ) 1) × Circle => (p.1.2 : ℝ) :=
        continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
      have h2 : Continuous fun p : (Circle × Icc (0 : ℝ) 1) × Circle => g p.1.1 :=
        hg.comp (continuous_fst.comp continuous_fst)
      exact isOpen_lt (h1.sub h2).abs ((h2.mul (continuous_const.sub h2)).div_const 2)
    refine Filter.mem_of_superset (hopen.mem_nhdsSet.mpr ?_) ?_
    · intro p hp
      have hp' : (p.1.2 : ℝ) = g p.1.1 := hp
      change |(p.1.2 : ℝ) - g p.1.1| < g p.1.1 * (1 - g p.1.1) / 2
      rw [hp', sub_self, abs_zero]
      exact hc _
    · rintro ⟨⟨u, t⟩, w⟩ hp
      change |(t : ℝ) - g u| < g u * (1 - g u) / 2 at hp
      have h1 := abs_lt.mp hp
      refine ⟨(⟨((u, ⟨g u, (h u).1.le, (h u).2.le⟩), w), rfl⟩,
        ⟨((t : ℝ) - g u) / (g u * (1 - g u) / 2), ?_, ?_⟩), ?_⟩
      · rw [le_div_iff₀ (hc u)]
        linarith [h1.1]
      · rw [div_le_iff₀ (hc u)]
        linarith [h1.2]
      · refine Prod.ext (Prod.ext rfl (Subtype.ext ?_)) rfl
        change g u + ((t : ℝ) - g u) / (g u * (1 - g u) / 2) * (g u * (1 - g u) / 2) = t
        rw [div_mul_cancel₀ _ (hc u).ne']
        ring
  · intro x t
    have h1 := push_mem (h x.1.1.1) t.2
    have h2 : (x.1.1.2 : ℝ) = g x.1.1.1 := x.2
    have h3 := h x.1.1.1
    constructor
    · rintro (h4 | h4)
      · change g x.1.1.1 + (t : ℝ) * (g x.1.1.1 * (1 - g x.1.1.1) / 2) = 0 at h4
        linarith [h1.1]
      · change g x.1.1.1 + (t : ℝ) * (g x.1.1.1 * (1 - g x.1.1.1) / 2) = 1 at h4
        linarith [h1.2]
    · rintro (h4 | h4)
      · rw [h2] at h4
        linarith [h3.1]
      · rw [h2] at h4
        linarith [h3.2]

/-- The boundary torus at level `0` is not two-sided in the thickened torus: a bicollar
neighbourhood of it would lie in the boundary. -/
theorem not_isTwoSidedRel_levelTorus_zero : ¬ IsTwoSidedRel boundary (levelTorus 0) := by
  rw [isTwoSidedRel_iff]
  rintro ⟨b, -, -, hn, hB⟩
  have hsub : range b ⊆ boundary := by
    rintro _ ⟨⟨x, t⟩, rfl⟩
    exact (hB x t).mpr (Or.inl x.2)
  have h0 : (((1, ⟨0, le_rfl, zero_le_one⟩), 1) : (Circle × Icc (0 : ℝ) 1) × Circle) ∈
      levelTorus 0 := rfl
  have h1 : boundary ∈ 𝓝 (((1, ⟨0, le_rfl, zero_le_one⟩), 1) :
      (Circle × Icc (0 : ℝ) 1) × Circle) :=
    Filter.mem_of_superset (mem_nhdsSet_iff_forall.mp hn _ h0) hsub
  have hcont : Continuous fun r : Icc (0 : ℝ) 1 =>
      (((1, r), 1) : (Circle × Icc (0 : ℝ) 1) × Circle) :=
    (continuous_const.prodMk continuous_id).prodMk continuous_const
  have h2 := hcont.continuousAt.preimage_mem_nhds h1
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp h2
  have hr : min (δ / 2) (1 / 2) ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min (by linarith) (by norm_num), (min_le_right _ _).trans (by norm_num)⟩
  have hpos : (0 : ℝ) < min (δ / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
  have hmem : (⟨min (δ / 2) (1 / 2), hr⟩ : Icc (0 : ℝ) 1) ∈
      Metric.ball (⟨0, le_rfl, zero_le_one⟩ : Icc (0 : ℝ) 1) δ := by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
    exact (min_le_left _ _).trans_lt (by linarith)
  rcases hball hmem with h3 | h3
  · exact hpos.ne' h3
  · have h4 : min (δ / 2) (1 / 2) = 1 := h3
    linarith [min_le_right (δ / 2) (1 / 2 : ℝ)]

/-- The boundary of the thickened torus `(S¹ × [0, 1]) × S¹` as a 3-manifold consists of the tori
at the levels `0` and `1`. -/
theorem boundary_eq_boundary :
    TopManifold.boundary 3 ((Circle × Icc (0 : ℝ) 1) × Circle) = boundary := by
  let e : (Circle × Icc (0 : ℝ) 1) × Circle ≃ₜ (Circle × Circle) × unitInterval :=
    (Homeomorph.prodAssoc Circle (Icc (0 : ℝ) 1) Circle).trans
      (((Homeomorph.refl Circle).prodCongr (Homeomorph.prodComm (Icc (0 : ℝ) 1) Circle)).trans
        (Homeomorph.prodAssoc Circle Circle (Icc (0 : ℝ) 1)).symm)
  rw [← TopManifold.preimage_boundary e, TopManifold.boundary_torus_prod_unitInterval]
  ext p
  change (p.1.2 = (0 : unitInterval) ∨ p.1.2 = (1 : unitInterval)) ↔
    ((p.1.2 : ℝ) = 0 ∨ (p.1.2 : ℝ) = 1)
  rw [Subtype.ext_iff, Subtype.ext_iff]
  rfl

/-- A graph torus over a function with values in the open interval `(0, 1)` is two-sided in the
thickened torus. -/
theorem isTwoSided_graphTorus {g : Circle → ℝ} (hg : Continuous g)
    (h : ∀ u, 0 < g u ∧ g u < 1) : IsTwoSided (graphTorus g) :=
  (isTwoSidedRel_graphTorus hg h).isTwoSided boundary_eq_boundary

/-- The boundary torus at level `0` is not two-sided in the thickened torus. -/
theorem not_isTwoSided_levelTorus_zero : ¬ IsTwoSided (levelTorus 0) := fun h =>
  not_isTwoSidedRel_levelTorus_zero ((isTwoSided_iff_of_boundary_eq boundary_eq_boundary).1 h)

/-- Graph tori over functions that differ everywhere are disjoint. -/
theorem disjoint_graphTorus {g g' : Circle → ℝ} (h : ∀ u, g u ≠ g' u) :
    Disjoint (graphTorus g) (graphTorus g') := by
  rw [Set.disjoint_left]
  intro p hp hp'
  exact h p.1.1 (Eq.trans (Eq.symm hp) hp')

/-- A level torus at a level of `[0, 1]` determines its level. -/
theorem injOn_levelTorus : InjOn levelTorus (Icc (0 : ℝ) 1) := by
  intro t ht t' _ htt
  have h1 : (((1, ⟨t, ht⟩), 1) : (Circle × Icc (0 : ℝ) 1) × Circle) ∈ levelTorus t' := by
    rw [← htt]
    rfl
  exact h1

/-- The union of the level tori of a set of levels lies over the circles at these levels. -/
theorem sUnion_image_levelTorus (s : Set ℝ) :
    ⋃₀ (levelTorus '' s) = Prod.fst ⁻¹' {y : Circle × Icc (0 : ℝ) 1 | (y.2 : ℝ) ∈ s} := by
  ext p
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, hp⟩
    have hp' : (p.1.2 : ℝ) = t := hp
    change (p.1.2 : ℝ) ∈ s
    rw [hp']
    exact ht
  · intro hp
    exact ⟨levelTorus p.1.2, ⟨p.1.2, hp, rfl⟩, rfl⟩

/-- The annulus `S¹ × [0, 1]` is a surface: every point has a disc neighbourhood. -/
theorem hasDiscNhds_annulus : HasDiscNhds (Circle × Icc (0 : ℝ) 1) := by
  refine hasDiscNhds_circle_prod_of_ordConnected ordConnected_Icc fun x hx => ?_
  by_cases h : x = 0
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [h]; exact one_ne_zero⟩
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, fun h' => h h'.symm⟩

/-- The annulus `S¹ × [0, 1]`, charted over the half-plane. -/
abbrev AnnulusOverHalfSpace : Type :=
  Manifold.EuclideanProdOverHalfSpace Manifold.torusCoord Manifold.torusCoord_inr_zero
    (Circle × Icc (0 : ℝ) 1)

/-- The thickened torus `(S¹ × [0, 1]) × S¹` is an orientable 3-manifold: the products of the
standard orientations of the circle and of the interval orient it over the half-space. -/
theorem isOrientableManifold : IsOrientableManifold ((Circle × Icc (0 : ℝ) 1) × Circle) := by
  have hA : Manifold.IsOrientableB (𝓡∂ 2) AnnulusOverHalfSpace :=
    (Manifold.EuclideanProdOverHalfSpace.isOrientable_iff Manifold.torusCoord
      Manifold.torusCoord_inr_zero (Circle × Icc (0 : ℝ) 1)).2
      ⟨Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)⟩
  have e : AnnulusOverHalfSpace ≃ₜ Circle × Icc (0 : ℝ) 1 :=
    (Manifold.EuclideanProdOverHalfSpace.diffeomorph Manifold.torusCoord
      Manifold.torusCoord_inr_zero (Circle × Icc (0 : ℝ) 1) 1).toHomeomorph.symm
  exact (isOrientableManifold_circle_prod hA).of_homeomorph
    (((Homeomorph.refl Circle).prodCongr e).trans (Homeomorph.prodComm _ _))

/-- The pieces of the thickened torus cut along the part lying over a closed subset of the
annulus are Seifert fibred. -/
theorem nonempty_seifertFibration_piece {C : Set (Circle × Icc (0 : ℝ) 1)} (hC : IsClosed C)
    (p : (Circle × Icc (0 : ℝ) 1) × Circle) :
    Nonempty (SeifertFibration (connectedComponentIn (Prod.fst ⁻¹' C)ᶜ p)) :=
  nonempty_seifertFibration_connectedComponentIn_compl_preimage_fst hasDiscNhds_annulus
    isOrientableManifold hC p

/-- The circles of the annulus at a closed set of levels form a closed set. -/
theorem isClosed_levels {s : Set ℝ} (hs : IsClosed s) :
    IsClosed {y : Circle × Icc (0 : ℝ) 1 | (y.2 : ℝ) ∈ s} :=
  hs.preimage (continuous_subtype_val.comp continuous_snd)

/-- The function `u ↦ 1 / 2 + (1 - Re u) / 8` on the circle, with values in `[1 / 2, 3 / 4]`: it
takes the value `1 / 2` at `u = 1` and `3 / 4` at `u = -1`. Its graph torus touches the level
torus at `1 / 2` along the circle `u = 1`. -/
noncomputable def bump (u : Circle) : ℝ :=
  1 / 2 + (1 - (u : ℂ).re) / 8

theorem continuous_bump : Continuous bump :=
  continuous_const.add
    ((continuous_const.sub (Complex.continuous_re.comp continuous_subtype_val)).div_const 8)

theorem bump_one : bump 1 = 1 / 2 := by
  simp [bump]

theorem bump_neg_one : bump (-1) ≠ 1 / 2 := by
  simp [bump]

/-- The level torus at `1 / 2` and the graph torus of `bump` meet: both contain the point
`((1, 1 / 2), 1)`. -/
theorem levelTorus_half_inter_graphTorus_bump_nonempty :
    (levelTorus (1 / 2) ∩ graphTorus bump).Nonempty :=
  ⟨((1, ⟨1 / 2, by norm_num, by norm_num⟩), 1), rfl, bump_one.symm⟩

/-- The level torus at `1 / 2` and the graph torus of `bump` are different tori. -/
theorem levelTorus_half_ne_graphTorus_bump : levelTorus (1 / 2) ≠ graphTorus bump := by
  intro h
  have h1 : (((-1, ⟨1 / 2, by norm_num, by norm_num⟩), 1) :
      (Circle × Icc (0 : ℝ) 1) × Circle) ∈ graphTorus bump := by
    rw [← h]
    rfl
  exact bump_neg_one (Eq.symm h1)

end ThickenedTorus

end Manifold3
