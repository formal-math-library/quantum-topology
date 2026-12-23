/-
A smooth fundamental chain of a compact Riemann surface with boundary.
-/
import Canon.Geometry.SkeinCount.Curve
import Canon.Lemmas.Manifold.LocalCycleAffine
import Canon.Lemmas.SingularHomology.ChainDetection
import Canon.Lemmas.SingularHomology.CoefficientChange
import Canon.Lemmas.SkeinCount.BoundaryTurn
import Canon.Lemmas.SkeinCount.DiscModel
import Canon.Lemmas.StatementNotions.CurveBound.SmoothFundamentalChain

/-!
# Smooth fundamental chains of bordered surfaces

A class of a compact Riemann surface relative to its boundary that restricts to those of the small
holomorphic discs is the class of a smooth chain over which two-forms have their integral over the
surface.  In the chart at an interior point the disc is homotopic, away from the point, to the
triangle inscribed in it, so a chain of the class is a fundamental cycle.

## Main results

* `StatementNotions.isLocalCycleAt_of_isLocallyDisc`: local classes represent the orientation.
* `StatementNotions.exists_smoothChain_of_isLocallyDisc`: the smooth chain.
-/

open Set AlgebraicTopology SingularSubdivision Metric EuclideanHalfSpace JHolomorphic Module
open SkeinsOnBranes SkeinsOnBranes.Disc
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions

universe u

/-- Every class relative to a subset is that of a chain with boundary in the subset. -/
theorem exists_relativeClass_eq {Y : Type u} [TopologicalSpace Y] {B : Set Y} {n : ℕ}
    (z : relativeHomology ℤ (univ : Set Y) B (subset_univ B) (n + 1)) :
    ∃ c : SChain Y (n + 1), (∀ τ ∈ (sbdry Y n c).support, range τ ⊆ B) ∧
      relativeClass B c = z := by
  obtain ⟨x, hx, rfl⟩ := relativeHomology.exists_cycleClass_toRelativeChainComplex _ ℤ z
  have hback : univChain Y (n + 1) (ofSubspaceChain (n + 1) x) = x := by
    suffices h : univChain Y (n + 1) ∘ₗ ofSubspaceChain (n + 1) = LinearMap.id from
      LinearMap.congr_fun h x
    refine singularChainComplexB.linearMap_ext ℤ fun s => ?_
    rw [LinearMap.comp_apply, ofSubspaceChain_ofSimplex, univChain_single]
    rfl
  obtain ⟨b, hb⟩ : ((singularChainComplexB ℤ (univ : Set Y)).d (n + 1) n).hom x ∈
      LinearMap.range ((inclusionChainMap ℤ univ B (subset_univ B)).f n).hom := by
    rw [range_inclusionChainMap_f, LinearMap.mem_ker]
    exact (congrArg (fun f => f.hom x) ((toRelativeChainComplex ℤ univ B (subset_univ B)).comm
      (n + 1) n).symm).trans ((isCycle_succ_iff ℤ n _).1 hx)
  refine ⟨ofSubspaceChain (n + 1) x, fun τ hτ => ?_, by rw [relativeClass, hback]⟩
  rw [← ofSubspaceChain_d, ← hb] at hτ
  exact range_subset_of_mem_support_inclusion b hτ

/-- The affine triangle inscribed in a disc of the model half-plane is positively oriented. -/
theorem exists_basis_triangle (w₀ : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)),
      b.orientation = halfPlaneFrame.orientation ∧
      ∀ (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) (k : Fin 3), (k : ℕ) = i + 1 →
        b i = planeEquiv.symm (w₀ + r * Complex.exp (2 * Real.pi * ((k : ℕ) : ℂ) / 3 * Complex.I)) -
          planeEquiv.symm (w₀ + r * Complex.exp (2 * Real.pi * ((0 : ℕ) : ℂ) / 3 * Complex.I)) := by
  let a : ℕ → EuclideanSpace ℝ (Fin 2) := fun k =>
    planeEquiv.symm (w₀ + r * Complex.exp (2 * Real.pi * (k : ℂ) / 3 * Complex.I))
  have ha : ∀ k : ℕ, a k = WithLp.toLp 2 ![w₀.im + r * Real.sin (2 * Real.pi * k / 3),
      w₀.re + r * Real.cos (2 * Real.pi * k / 3)] := fun k => by
    have h : (2 * Real.pi * (k : ℂ) / 3 * Complex.I) =
        ((2 * Real.pi * k / 3 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have hre := Complex.exp_ofReal_mul_I_re (2 * Real.pi * k / 3)
    have him := Complex.exp_ofReal_mul_I_im (2 * Real.pi * k / 3)
    rw [← h] at hre him
    simp [a, planeEquiv_symm_apply, hre, him]
  let v : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))) → EuclideanSpace ℝ (Fin 2) :=
    fun i => a (i + 1) - a 0
  have hdet : 0 < halfPlaneFrame.det v := by
    rw [halfPlaneFrame, Basis.det_reindex, Basis.det_apply, Matrix.det_fin_two]
    have hs : 0 < Real.sin (2 * Real.pi / 3) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have hc : 0 < 1 - Real.cos (2 * Real.pi / 3) := by
      nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi / 3), Real.cos_le_one (2 * Real.pi / 3)]
    suffices h : r * Real.sin (2 * Real.pi / 3) * (r * Real.cos (2 * Real.pi * 2 / 3) - r) <
        r * Real.sin (2 * Real.pi * 2 / 3) * (r * Real.cos (2 * Real.pi / 3) - r) by
      simpa [Basis.toMatrix_apply, v, ha, one_add_one_eq_two] using h
    rw [show 2 * Real.pi * 2 / 3 = 2 * (2 * Real.pi / 3) by ring, Real.sin_two_mul,
      Real.cos_two_mul]
    nlinarith [mul_pos (mul_pos hr hr) (mul_pos hs hc)]
  obtain ⟨h1, h2⟩ := (Basis.is_basis_iff_det halfPlaneFrame).2 hdet.ne'.isUnit
  refine ⟨Basis.mk h1 h2.ge, ?_, fun i k hk => ?_⟩
  · exact ((Basis.orientation_eq_iff_det_pos _ _).2 (by rwa [Basis.coe_mk])).symm
  · rw [Basis.mk_apply, hk]

/-- The triangle inscribed in the unit disc lies in the closed disc. -/
theorem norm_trianglePoint_le_one (t : stdSimplex ℝ (Fin 3)) : ‖trianglePoint t‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans (le_of_eq ((Finset.sum_congr rfl fun k _ => ?_).trans t.2.2))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (t.2.1 k), Complex.norm_exp]
  simp

/-- On the faces of the triangle the segments from the triangle to the disc miss the centre. -/
theorem segment_ne_zero {t : stdSimplex ℝ (Fin 3)} (ht : ∃ i, t i = 0) {s : ℝ} (hs : s ∈ Icc 0 1) :
    (1 - s) • trianglePoint t + s • discSimplex t ≠ 0 := by
  obtain ⟨i, hi⟩ := ht
  have hmin : min (t.1 0) (min (t.1 1) (t.1 2)) ≤ 0 := by
    rw [← hi]
    fin_cases i
    exacts [min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)]
  have hp : trianglePoint t ≠ 0 := fun h => by
    obtain ⟨h1, h2⟩ := trianglePoint_eq_zero_iff.1 h
    have hsum := t.2.2
    rw [Fin.sum_univ_three] at hsum
    rw [h1, h2, min_self, min_self] at hmin
    linarith
  have hq : 0 < (1 - 3 * min (t.1 0) (min (t.1 1) (t.1 2))) / ‖trianglePoint t‖ :=
    div_pos (by linarith) (norm_pos_iff.2 hp)
  show (1 - s) • trianglePoint t + s • (_ • trianglePoint t) ≠ 0
  rw [smul_smul, ← add_smul]
  refine smul_ne_zero (ne_of_gt ?_) hp
  rcases hs.2.lt_or_eq with h | rfl
  · exact add_pos_of_pos_of_nonneg (sub_pos.2 h) (mul_nonneg hs.1 hq.le)
  · rwa [sub_self, zero_add, one_mul]

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S]

/-- The small triangle inscribed in a holomorphic disc about an interior point represents the
complex orientation. -/
theorem isLocalCycleAt_triangle {o : Manifold.Orientation (𝓡∂ 2) S}
    (ho : ∀ p, o.toFun p = halfPlaneFrame.orientation) {x : S} {r : ℝ} (hr : 0 < r)
    (hball : ∀ z : ℂ, ‖z‖ ≤ 1 → 0 ≤ (toComplex (chartAt (EuclideanHalfSpace 2) x x) + r * z).im ∧
      ofComplex (toComplex (chartAt (EuclideanHalfSpace 2) x x) + r * z) ∈
        (chartAt (EuclideanHalfSpace 2) x).target) {τ : C(Splx 2, S)}
    (hτ : ∀ t, τ t = (chartAt (EuclideanHalfSpace 2) x).symm
      (ofComplex (toComplex (chartAt (EuclideanHalfSpace 2) x x) + r * trianglePoint t))) :
    Manifold.IsLocalCycleAt o (Finsupp.single (SingularSimplex.ofMap τ) 1) x := by
  set w₀ := toComplex (chartAt (EuclideanHalfSpace 2) x x)
  obtain ⟨b, hbo, hb⟩ := exists_basis_triangle w₀ hr
  let a : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun k =>
    planeEquiv.symm (w₀ + r * Complex.exp (2 * Real.pi * ((k : ℕ) : ℂ) / 3 * Complex.I))
  have hsum : ∀ t : stdSimplex ℝ (Fin 3), ∑ k, t.1 k • a k =
      planeEquiv.symm (w₀ + r * trianglePoint t) := fun t => by
    simp only [a, ← map_smul, ← map_sum]
    congr 1
    simp only [Complex.real_smul, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Complex.ofReal_sum, t.2.2, trianglePoint, Finset.mul_sum, Complex.ofReal_one, one_mul]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => by ring)
  let t₀ : stdSimplex ℝ (Fin 3) := ⟨fun _ => 1 / 3, fun _ => by norm_num, by simp⟩
  refine ⟨a, b, t₀, SingularSimplex.ofMap τ, 0, 0, 1, hb,
    Or.inl ⟨hbo.trans (ho x).symm, rfl⟩, fun k => ?_, ?_, fun t => ⟨?_, ?_⟩,
    Submodule.zero_mem _, by simp⟩
  · show (0 : ℝ) < 1 / 3
    norm_num
  · rw [hsum, trianglePoint_eq_zero_iff.2 ⟨rfl, rfl⟩, mul_zero, add_zero]
    exact PiLp.ext <| Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  · rw [hsum, extChartAt_target, range_modelWithCornersEuclideanHalfSpace]
    exact (hball _ (norm_trianglePoint_le_one t)).symm
  · rw [hsum]
    exact hτ t

/-- A chain of a local class represents the complex orientation at the interior points. -/
theorem isLocalCycleAt_of_isLocallyDisc {o : Manifold.Orientation (𝓡∂ 2) S}
    (ho : ∀ p, o.toFun p = halfPlaneFrame.orientation) {c : SChain S 2}
    (hc : ∀ τ ∈ (sbdry S 1 c).support, range τ ⊆ (𝓡∂ 2).boundary S)
    (hz : IsLocallyDisc (relativeClass ((𝓡∂ 2).boundary S) c)) {x : S}
    (hx : (𝓡∂ 2).IsInteriorPoint x) :
    Manifold.IsLocalCycleAt o ((schainEquiv S 2).symm c) x := by
  set e := chartAt (EuclideanHalfSpace 2) x
  have heA : e ∈ atlas (EuclideanHalfSpace 2) S := chart_mem_atlas _ x
  have hxe : x ∈ e.source := mem_chart_source _ x
  set w₀ := toComplex (e x)
  -- a disc about the point
  obtain ⟨r, hr, hball⟩ : ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, ‖z‖ ≤ 1 →
      0 < (w₀ + r * z).im ∧ ofComplex (w₀ + r * z) ∈ e.target := by
    have h : ∀ᶠ w in nhds w₀, 0 < w.im ∧ ofComplex w ∈ e.target :=
      (Complex.continuous_im.continuousAt.eventually (lt_mem_nhds
        ((mem_interior_iff_chart heA hxe).1 hx))).and
        (continuous_ofComplex.continuousAt.eventually (e.open_target.mem_nhds (by
          rw [ofComplex_toComplex]
          exact e.map_source hxe)))
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff_ball.1 h
    refine ⟨ε / 2, half_pos hε, fun z hz => h _ ?_⟩
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (half_pos hε).le]
    nlinarith
  let φ : ℂ → S := fun z => e.symm (ofComplex (w₀ + r * z))
  have hφ : ∀ z : ℂ, ‖z‖ ≤ 1 → φ z ∈ e.source ∧ toComplex (e (φ z)) = w₀ + r * z := fun z hz =>
    ⟨e.map_target (hball z hz).2, by
      rw [e.right_inv (hball z hz).2, toComplex_ofComplex (hball z hz).1.le]⟩
  have hφ0 : φ 0 = x := by
    show e.symm (ofComplex (w₀ + r * 0)) = x
    rw [mul_zero, add_zero, ofComplex_toComplex, e.left_inv hxe]
  have hφc : ContinuousOn φ (closedBall 0 1) :=
    e.continuousOn_symm.comp (continuous_ofComplex.comp
      (continuous_const.add (continuous_const.mul continuous_id))).continuousOn
      fun z hz => (hball z (mem_closedBall_zero_iff.1 hz)).2
  have hφi : InjOn φ (closedBall 0 1) := fun z₁ h₁ z₂ h₂ h => by
    have := congrArg (toComplex ∘ e) h
    simp only [Function.comp_apply, (hφ z₁ (mem_closedBall_zero_iff.1 h₁)).2,
      (hφ z₂ (mem_closedBall_zero_iff.1 h₂)).2, add_right_inj] at this
    exact mul_left_cancel₀ (by exact_mod_cast hr.ne') this
  have hφm : MapsTo φ (closedBall 0 1) ((𝓡∂ 2).interior S) := fun z hz => by
    have hz' := mem_closedBall_zero_iff.1 hz
    rw [mem_interior_iff_chart heA (hφ z hz').1, (hφ z hz').2]
    exact (hball z hz').1
  have hb : (𝓡∂ 2).boundary S ⊆ ({x}ᶜ : Set S) := fun p hp h =>
    ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x).1 hx (mem_singleton_iff.1 h ▸ hp)
  have hs : MapsTo φ (sphere 0 1) ({x}ᶜ : Set S) := fun z hz h => by
    have := hφi (sphere_subset_closedBall hz) (mem_closedBall_self zero_le_one)
      ((mem_singleton_iff.1 h).trans hφ0.symm)
    simp [this] at hz
  have hb' : (𝓡∂ 2).boundary S ⊆ ({φ 0}ᶜ : Set S) := hφ0.symm ▸ hb
  have key := (map_id_relativeClass hb' c hc).symm.trans (hz φ hb' hφc hφi hφm ⟨1, one_pos, by
    rw [hφ0]
    exact ((differentiable_const w₀).add
      ((differentiable_const (r : ℂ)).mul differentiable_id)).differentiableOn.congr
        fun z hz => (hφ z (mem_ball_zero_iff.1 hz).le).2⟩)
  rw [hφ0, discClass_eq_relativeClass hφc hs] at key
  have hσ := range_subset_of_boundary (mapsTo_toSimplex hφc hs)
  have hcx : ∀ τ ∈ (sbdry S 1 c).support, range τ ⊆ ({x}ᶜ : Set S) := fun τ hτ => (hc τ hτ).trans hb
  obtain ⟨B, E, hBE, hE⟩ := (relativeClass_eq_zero_iff
    (c - Finsupp.single (toSimplex φ hφc) 1) (by
      rw [map_sub]
      exact range_subset_of_mem_support_sub hcx hσ)).1
    (by rw [relativeClass_sub _ _ hcx hσ, key, sub_self])
  have hclass : HomologousRel ({x}ᶜ : Set S)
      (Finsupp.single (SingularSimplex.ofMap (toSimplex φ hφc)) 1) ((schainEquiv S 2).symm c) := by
    refine ⟨(schainEquiv S 3).symm B, (schainEquiv S 2).symm E, smallSupp_schainEquiv_iff.1 ?_,
      (schainEquiv S 2).injective ?_⟩
    · rw [LinearEquiv.apply_symm_apply]
      exact fun τ hτ => ⟨_, rfl, hE τ hτ⟩
    · have h1 : schainEquiv S 2 (Finsupp.single (SingularSimplex.ofMap (toSimplex φ hφc)) 1) =
          Finsupp.single (toSimplex φ hφc) 1 := (chainEquiv_single _ _ _).trans (by congr 1)
      rw [schainEquiv_boundary, map_sub, map_sub, h1, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hBE, add_sub_cancel_right]
  -- the triangle and the disc
  let P : Splx 2 × unitInterval → ℂ := fun p =>
    (1 - (p.2 : ℝ)) • trianglePoint p.1 + (p.2 : ℝ) • discSimplex p.1
  have hP : Continuous P := by
    have h1 : Continuous trianglePoint := continuous_finsetSum _ fun k _ =>
      (Complex.continuous_ofReal.comp ((continuous_apply k).comp continuous_subtype_val)).mul
        continuous_const
    have h2 := continuous_discSimplex
    fun_prop
  have hP1 : ∀ p, P p ∈ closedBall (0 : ℂ) 1 := fun p =>
    convex_closedBall 0 1 (mem_closedBall_zero_iff.2 (norm_trianglePoint_le_one p.1))
      (discSimplex_mem_closedBall p.1) (sub_nonneg.2 p.2.2.2) p.2.2.1 (by ring)
  let H : C(Splx 2 × unitInterval, S) := ⟨fun p => φ (P p), hφc.comp_continuous hP hP1⟩
  have hhom := Manifold.homologousRel_single_ofMap_of_homotopy ({x}ᶜ : Set S) H
    (fun t ht s h => segment_ne_zero ht s.2 (hφi (hP1 (t, s)) (mem_closedBall_self zero_le_one)
      ((mem_singleton_iff.1 h).trans hφ0.symm)))
    (σ₀ := H.comp ⟨fun t => (t, 0), by fun_prop⟩) (σ₁ := toSimplex φ hφc) (fun _ => rfl)
    (fun t => by
      show φ _ = φ (P (t, 1))
      simp [P])
  refine (isLocalCycleAt_triangle ho hr (fun z hz => ⟨(hball z hz).1.le, (hball z hz).2⟩)
    fun t => ?_).of_homologousRel (hhom.trans hclass)
  show φ (P (t, 0)) = φ (trianglePoint t)
  simp [P]

/-- **A smooth fundamental chain of a bordered surface.**  A class of a compact Riemann surface
relative to its boundary that is local is the class of a smooth chain with boundary on the
boundary of the surface, and the integral of a two-form over the surface is that over the
chain. -/
theorem exists_smoothChain_of_isLocallyDisc [CompactSpace S]
    (o : Manifold.Orientation (𝓡∂ 2) S)
    (ho : ∀ p, o.toFun p = halfPlaneFrame.orientation)
    (z : relativeHomology ℤ (univ : Set S) ((𝓡∂ 2).boundary S) (subset_univ _) 2)
    (hz : IsLocallyDisc z) :
    ∃ c : Manifold.SmoothSimplex (𝓡∂ 2) S 2 →₀ ℤ,
      (∀ τ ∈ (sbdry S 1 (Manifold.toSChain 2 c)).support, range τ ⊆ (𝓡∂ 2).boundary S) ∧
      relativeClass ((𝓡∂ 2).boundary S) (Manifold.toSChain 2 c) = z ∧
      ∀ β : (x : S) → TangentSpace (𝓡∂ 2) x [⋀^Fin 2]→L[ℝ] ℝ, Manifold.IsSmoothForm (𝓡∂ 2) β →
        Manifold.integral (𝓡∂ 2) o β = Manifold.chainIntegral (𝓡∂ 2) β c := by
  obtain ⟨ζ, hζ, rfl⟩ := exists_relativeClass_eq z
  have hmem : ∀ y : singularChain S 2, singularChainBoundary S 2 y ∈
      singularChainsIn S ((𝓡∂ 2).boundary S) 1 ↔
      ∀ τ ∈ (sbdry S 1 (schainEquiv S 2 y)).support, range τ ⊆ (𝓡∂ 2).boundary S := fun y => by
    rw [← smallSupp_schainEquiv_iff, schainEquiv_boundary]
    simp [SmallSupp, IsSmall]
  have hfund : Manifold.IsFundamentalCycle o ((schainEquiv S 2).symm ζ) :=
    ⟨finrank_euclideanSpace_fin, (hmem _).2 (by rwa [LinearEquiv.apply_symm_apply]),
      fun x hx => isLocalCycleAt_of_isLocallyDisc ho hζ hz hx⟩
  have : IsManifold (𝓡∂ (1 + 1)) ∞ S := inferInstanceAs (IsManifold (𝓡∂ 2) ∞ S)
  obtain ⟨c, hc, hint⟩ := exists_smooth_homologousRel_boundary (m := 1) hfund
  have hb : ∀ τ ∈ (sbdry S 1 (Manifold.toSChain 2 c)).support, range τ ⊆ (𝓡∂ 2).boundary S := by
    rw [← Manifold.schainEquiv_toSingularChain]
    exact (hmem _).1 (Manifold.boundary_mem_of_homologousRel hc hfund.2.1)
  refine ⟨c, hb, ?_, hint⟩
  obtain ⟨w, u, hu, hw⟩ := hc
  refine relativeClass_eq_of_sub hb hζ (b := schainEquiv S 3 w) (e := schainEquiv S 2 u) ?_
    fun τ hτ => by simpa [IsSmall] using smallSupp_schainEquiv_iff.2 hu τ hτ
  rw [← schainEquiv_boundary, hw, map_sub, map_sub, Manifold.schainEquiv_toSingularChain,
    LinearEquiv.apply_symm_apply, sub_add_cancel]

end StatementNotions
