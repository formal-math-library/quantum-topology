/-
Uniform charts along a family of germs of tangles.
-/
import Canon.Lemmas.Skein.Wall.WallChart
import Canon.Lemmas.Skein.VerticalBandFamily

/-!
# Uniform charts along a family of germs of tangles

Let `(C u, A u)`, `0 ≤ u ≤ 1`, be a smooth family of germs of tangles in the thickening of an
oriented surface `S` with a wall curve `W`, the ends lying over a subset `X` of the boundary at
whose points the surface has half-charts.  Every point of a core lies, with its shadow on `S`,
in the unit disc of a chart of one of three kinds: a wall chart, a fibre chart off the wall, or
a half-chart off the wall.  By compactness of the times and of the parameters of the cores there
is a uniform `δ > 0` such that the shadows of the core points at times and parameters within `δ`
of any given ones stay in one such disc.  This is the first step of the fragmentation of the
family into families moving in one chart.

## Main results

* `Skein.KRel.IsHalfChart.isOpen_image_inter`: a half-chart maps relatively open subsets of the
  closed half-plane to open sets.
* `Skein.KRel.exists_pos_forall_exists_of_continuousOn`: the Lebesgue number lemma for a cover
  by sets with a given property, along a map which is continuous on a set containing the
  compact set.
* `Skein.KRel.exists_chartDisc`: the three kinds of unit discs around a point of the surface.
* `Skein.KRel.IsTangleGermFamily.exists_pos_forall_exists_chart`: the uniform charts.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- A half-chart maps the relatively open subsets of the closed half-plane to open subsets of
the surface. -/
theorem IsHalfChart.isOpen_image_inter {ε : ℝ × ℝ → S} (h : IsHalfChart I ε) {O : Set (ℝ × ℝ)}
    (hO : IsOpen O) : IsOpen (ε '' (halfPlane ∩ O)) := by
  have heq : ε '' (halfPlane ∩ O) = ε '' halfPlane ∩ Function.invFunOn ε halfPlane ⁻¹' O := by
    ext y
    constructor
    · rintro ⟨q, ⟨hq, hqO⟩, rfl⟩
      refine ⟨⟨q, hq, rfl⟩, ?_⟩
      rw [mem_preimage, h.injOn.leftInvOn_invFunOn hq]
      exact hqO
    · rintro ⟨⟨q, hq, rfl⟩, hy⟩
      rw [mem_preimage, h.injOn.leftInvOn_invFunOn hq] at hy
      exact ⟨q, ⟨hq, hy⟩, rfl⟩
  rw [heq]
  exact h.contMDiffOn_symm.continuousOn.isOpen_inter_preimage h.isOpen_image hO

/-- **A Lebesgue number along a map.**  Let `f` be continuous on a set `T` of the plane which
contains the compact set `K`, and let every value of `f` on `K` have an open neighbourhood
contained in a set with the property `P`.  Then there is `δ > 0` such that for every point `x`
of `K` the points of `T` at distance less than `δ` from `x` are all mapped into one set with
the property `P`. -/
theorem exists_pos_forall_exists_of_continuousOn {Y : Type*} [TopologicalSpace Y]
    {f : ℝ × ℝ → Y} {T K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKT : K ⊆ T)
    (hf : ContinuousOn f T) {P : Set Y → Prop}
    (hP : ∀ x ∈ K, ∃ D, P D ∧ ∃ V, IsOpen V ∧ f x ∈ V ∧ V ⊆ D) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∃ D, P D ∧ ∀ y ∈ T, dist y x < δ → f y ∈ D := by
  choose D hPD V hV hxV hVD using fun x : K => hP x.1 x.2
  choose O hO hOT using fun x : K => (continuousOn_iff'.1 hf) (V x) (hV x)
  have hcov : K ⊆ ⋃ x, O x := fun x hx => by
    have h1 : x ∈ f ⁻¹' V ⟨x, hx⟩ ∩ T := ⟨hxV ⟨x, hx⟩, hKT hx⟩
    rw [hOT ⟨x, hx⟩] at h1
    exact mem_iUnion.2 ⟨⟨x, hx⟩, h1.1⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric hK hO hcov
  refine ⟨δ, hδ, fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := hleb x hx
  refine ⟨D i, hPD i, fun y hyT hy => hVD i ?_⟩
  have h1 : y ∈ O i ∩ T := ⟨hi (Metric.mem_ball.2 hy), hyT⟩
  rw [← hOT i] at h1
  exact h1.1

variable {X : Set S} {n m : ℕ} {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}

/-- The shadow of a point of a core of a germ of a tangle is an interior point of the surface
or a point of the end locus. -/
theorem IsTangleGerm.isInteriorPoint_or_mem {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (h : IsTangleGerm I X c a) (k : Fin n ⊕ Fin m) {s : ℝ}
    (hs : s ∈ coreDom (n := n) (m := m) k) :
    I.IsInteriorPoint (core c a k s).1 ∨ (core c a k s).1 ∈ X := by
  rcases k with i | j
  · exact Or.inl (isInteriorPoint_prod_real_iff.1 (h.closed.2.2.2.2 i s))
  · have hs' : s ∈ Icc (0 : ℝ) 1 := hs
    by_cases hend : s = 0 ∨ s = 1
    · exact Or.inr (h.end_vertical j s hend 0).2
    · refine Or.inl (isInteriorPoint_prod_real_iff.1 ?_)
      rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
      exact fun hb => hend ((h.mem_boundary_iff j s hs' 0).1 hb)

/-- The shadows of the core points of a family of germs of tangles depend continuously on the
time and on the parameter of the core. -/
theorem IsTangleGermFamily.continuousOn_core_fst (h : IsTangleGermFamily I X C A)
    (k : Fin n ⊕ Fin m) :
    ContinuousOn (fun y : ℝ × ℝ => (core (C y.1) (A y.1) k y.2).1)
      (univ ×ˢ coreDom (n := n) (m := m) k) := by
  rcases k with i | j
  · exact (continuous_fst.comp ((h.contMDiff i).continuous.comp
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))).continuousOn
  · have h1 : ContinuousOn (fun y : ℝ × ℝ => A y.1 j (y.2, 0)) (univ ×ˢ Icc (0 : ℝ) 1) :=
      (h.contMDiffOn j).continuousOn.comp
        (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousOn
        fun y hy => ⟨mem_univ _, hy.2, mem_univ _⟩
    exact continuous_fst.comp_continuousOn h1

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S]

/-- **The unit discs of the charts of the three kinds.**  Let `W` be a wall curve of the
oriented surface `S` and `X` a subset of the boundary at whose points there are half-charts.
Every point `x` which is an interior point or a point of `X` has an open neighbourhood contained
in a set `D` which is the closed unit disc of a fibre chart off the wall, the closed unit disc
of a wall chart, or the closed unit half-disc of a half-chart off the wall. -/
theorem exists_chartDisc (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I S)
    {W : Set S} (hW : IsWallCurve I W) {X : Set S}
    (hXc : ∀ x ∈ X, ∀ U ∈ 𝓝 x, ∃ ε : ℝ × ℝ → S, IsHalfChart I ε ∧ ε (0, 0) = x ∧
      ε '' halfPlane ⊆ U)
    {x : S} (hx : I.IsInteriorPoint x ∨ x ∈ X) :
    ∃ D : Set S,
      ((∃ e ψ, Fibred.IsFibreChart (thickenedOrientation o) Prod.fst e ψ ∧
          (∀ q, (ψ q).2 = q 2) ∧ Disjoint e.source W ∧ D = e.symm '' Metric.closedBall 0 1) ∨
        (∃ e ψ, IsWallChart o W e ψ ∧ D = e.symm '' Metric.closedBall 0 1) ∨
        ∃ ε : ℝ × ℝ → S, IsHalfChart I ε ∧ Disjoint (ε '' halfPlane) W ∧
          D = ε '' (halfPlane ∩ Metric.closedBall 0 1)) ∧
      ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ D := by
  -- the open unit disc of a chart of the surface centred at `x`
  have hdisc : ∀ e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)), x ∈ e.source →
      e x = 0 → ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ e.symm '' Metric.closedBall 0 1 := by
    intro e hxe hex
    refine ⟨e.source ∩ e ⁻¹' Metric.ball 0 1, e.isOpen_inter_preimage Metric.isOpen_ball,
      ⟨hxe, ?_⟩, fun y hy => ⟨e y, Metric.ball_subset_closedBall hy.2, e.left_inv hy.1⟩⟩
    rw [mem_preimage, hex]
    exact Metric.mem_ball_self one_pos
  by_cases hxW : x ∈ W
  · obtain ⟨e, ψ, hch, hxe, hex, -⟩ := exists_isWallChart hE o hW hxW Filter.univ_mem
    exact ⟨_, Or.inr (Or.inl ⟨e, ψ, hch, rfl⟩), hdisc e hxe hex⟩
  rcases hx with hxi | hxX
  · obtain ⟨e, ψ, hch, hheight, hxe, hex, -, hdisj⟩ :=
      exists_isFibreChart_disjoint hE o hW.isClosed hxi hxW Filter.univ_mem
    exact ⟨_, Or.inl ⟨e, ψ, hch, hheight, hdisj, rfl⟩, hdisc e hxe hex⟩
  · obtain ⟨ε, hε, hε0, hεW⟩ := hXc x hxX Wᶜ (hW.isClosed.isOpen_compl.mem_nhds hxW)
    refine ⟨_, Or.inr (Or.inr ⟨ε, hε, disjoint_left.2 fun y hy hyW => hεW hy hyW, rfl⟩),
      ε '' (halfPlane ∩ Metric.ball 0 1), hε.isOpen_image_inter Metric.isOpen_ball, ?_,
      image_mono (inter_subset_inter_right _ Metric.ball_subset_closedBall)⟩
    refine ⟨(0, 0), ⟨?_, ?_⟩, hε0⟩
    · change (0 : ℝ) ≤ 0
      exact le_rfl
    · exact Metric.mem_ball_self one_pos

/-- **Uniform charts along a family of germs of tangles.**  Let `W` be a wall curve of the
oriented surface `S`, and let the surface have half-charts at the points of the end locus `X`,
which lies in the boundary.  For a smooth family of germs of tangles there is `δ > 0` such that
for every time `u₀` in `[0, 1]`, every component `k` and every parameter `s₀` of its core, the
shadows of the core points at the times `u` with `|u - u₀| ≤ δ` and the parameters `s` with
`|s - s₀| ≤ δ` all lie in one set `D`, which is the closed unit disc of a fibre chart off the
wall, the closed unit disc of a wall chart, or the closed unit half-disc of a half-chart off the
wall. -/
theorem IsTangleGermFamily.exists_pos_forall_exists_chart (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) {W : Set S} (hW : IsWallCurve I W)
    (hXc : ∀ x ∈ X, ∀ U ∈ 𝓝 x, ∃ ε : ℝ × ℝ → S, IsHalfChart I ε ∧ ε (0, 0) = x ∧
      ε '' halfPlane ⊆ U)
    (h : IsTangleGermFamily I X C A) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u₀ ∈ Icc (0 : ℝ) 1, ∀ (k : Fin n ⊕ Fin m),
      ∀ s₀ ∈ coreDom (n := n) (m := m) k, ∃ D : Set S,
        ((∃ e ψ, Fibred.IsFibreChart (thickenedOrientation o) Prod.fst e ψ ∧
            (∀ q, (ψ q).2 = q 2) ∧ Disjoint e.source W ∧ D = e.symm '' Metric.closedBall 0 1) ∨
          (∃ e ψ, IsWallChart o W e ψ ∧ D = e.symm '' Metric.closedBall 0 1) ∨
          ∃ ε : ℝ × ℝ → S, IsHalfChart I ε ∧ Disjoint (ε '' halfPlane) W ∧
            D = ε '' (halfPlane ∩ Metric.closedBall 0 1)) ∧
        ∀ u ∈ Icc (0 : ℝ) 1, |u - u₀| ≤ δ → ∀ s ∈ coreDom (n := n) (m := m) k, |s - s₀| ≤ δ →
          (core (C u) (A u) k s).1 ∈ D := by
  have hIcc : ∀ k : Fin n ⊕ Fin m, Icc (0 : ℝ) 1 ⊆ coreDom (n := n) (m := m) k := by
    rintro (i | j)
    · exact subset_univ _
    · exact subset_rfl
  -- a Lebesgue number for each component
  have hk : ∀ k : Fin n ⊕ Fin m, ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ∃ D : Set S,
        ((∃ e ψ, Fibred.IsFibreChart (thickenedOrientation o) Prod.fst e ψ ∧
            (∀ q, (ψ q).2 = q 2) ∧ Disjoint e.source W ∧ D = e.symm '' Metric.closedBall 0 1) ∨
          (∃ e ψ, IsWallChart o W e ψ ∧ D = e.symm '' Metric.closedBall 0 1) ∨
          ∃ ε : ℝ × ℝ → S, IsHalfChart I ε ∧ Disjoint (ε '' halfPlane) W ∧
            D = ε '' (halfPlane ∩ Metric.closedBall 0 1)) ∧
        ∀ y ∈ (univ : Set ℝ) ×ˢ coreDom (n := n) (m := m) k, dist y x < δ →
          (core (C y.1) (A y.1) k y.2).1 ∈ D := fun k =>
    exists_pos_forall_exists_of_continuousOn (T := univ ×ˢ coreDom (n := n) (m := m) k)
      (isCompact_Icc.prod isCompact_Icc) (fun x hx => ⟨mem_univ _, hIcc k hx.2⟩)
      (h.continuousOn_core_fst k) fun x hx =>
      exists_chartDisc hE o hW hXc
        ((h.isTangleGerm hx.1).isInteriorPoint_or_mem k (hIcc k hx.2))
  choose δ hδ hch using hk
  obtain ⟨δ₀, hδ₀, hδ₀le⟩ := NormalBand.exists_pos_forall_le δ hδ
  refine ⟨δ₀ / 2, half_pos hδ₀, fun u₀ hu₀ k s₀ hs₀ => ?_⟩
  have hlt : δ₀ / 2 < δ k := by
    have := hδ₀le k
    linarith
  rcases k with i | j
  · -- a closed component: move the parameter into `[0, 1]` by the period
    obtain ⟨D, hD, hball⟩ := hch (Sum.inl i) (u₀, Int.fract s₀)
      ⟨hu₀, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    refine ⟨D, hD, fun u hu huu s _ hss => ?_⟩
    have hmem : dist ((u, s - ⌊s₀⌋) : ℝ × ℝ) (u₀, Int.fract s₀) < δ (Sum.inl i) := by
      have h1 : s - ⌊s₀⌋ - Int.fract s₀ = s - s₀ := by
        rw [Int.fract]
        ring
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, h1]
      constructor <;> linarith
    have hval := hball (u, s - ⌊s₀⌋) ⟨mem_univ _, mem_univ _⟩ hmem
    have hper := apply_add_int_of_periodic ((h.isTangleGerm hu).closed.2.1 i) ⌊s₀⌋ (s - ⌊s₀⌋) 0
    rw [sub_add_cancel] at hper
    rw [core_inl] at hval ⊢
    rw [hper]
    exact hval
  · -- an arc
    obtain ⟨D, hD, hball⟩ := hch (Sum.inr j) (u₀, s₀) ⟨hu₀, hs₀⟩
    refine ⟨D, hD, fun u hu huu s hs hss => hball (u, s) ⟨mem_univ _, hs⟩ ?_⟩
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    constructor <;> linarith

end Skein.KRel
