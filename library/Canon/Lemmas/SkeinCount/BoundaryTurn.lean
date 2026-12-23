/-
The boundary of the fundamental class of a bordered surface is its boundary circles.
-/
import Canon.Geometry.Manifold.RiemannSurface.Bordered
import Canon.Geometry.Manifold.Symplectic.HolomorphicDisc
import Canon.Lemmas.Geometry.SkeinCount.Winding
import Canon.Lemmas.RiemannSurface.BorderedInterior
import Canon.Lemmas.SkeinCount.HalfDiscPinch

/-!
# The boundary of the fundamental class

Let a class of a compact Riemann surface relative to its boundary restrict at interior points to
the classes of small holomorphic discs, and let loops run once, with positive speed, along the
boundary circles.  Then the turn of the boundary of the class under a map of the boundary to the
circle is the sum of the turns along the loops.

* `SkeinsOnBranes.turn_boundary_eq_sum`: the statement.
-/

open Set Metric Filter Topology AlgebraicTopology JHolomorphic EuclideanHalfSpace
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

/-- The class is local: at each interior point it restricts to that of a small holomorphic disc. -/
def IsLocallyDisc {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    (z : relativeHomology ℤ (univ : Set S) ((𝓡∂ 2).boundary S) (subset_univ _) 2) : Prop :=
  ∀ (φ : ℂ → S) (h₀ : MapsTo (ContinuousMap.id S) ((𝓡∂ 2).boundary S) ({φ 0}ᶜ : Set S)),
    ContinuousOn φ (closedBall 0 1) → InjOn φ (closedBall 0 1) →
    MapsTo φ (closedBall 0 1) ((𝓡∂ 2).interior S) →
    (∃ r > 0, DifferentiableOn ℂ
      (EuclideanHalfSpace.toComplex ∘ chartAt (EuclideanHalfSpace 2) (φ 0) ∘ φ) (ball 0 r)) →
    (relativeHomology.map ℤ (ContinuousMap.id S) (subset_univ _) (subset_univ _)
      (mapsTo_univ _ _) h₀ 2).hom z = JHolomorphic.discClass ({φ 0}ᶜ : Set S) φ

/-- Pushing a disc class forward. -/
theorem map_discClass' {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] {L : Set Y}
    {L' : Set Z} (f : C(Y, Z)) (hf : MapsTo f L L') {u : ℂ → Y}
    (hu : ContinuousOn u (closedBall 0 1)) (hL : MapsTo u (sphere 0 1) L) :
    (relativeHomology.map ℤ f (subset_univ L) (subset_univ L') (mapsTo_univ _ _) hf 2).hom
      (discClass L u) = discClass L' (f ∘ u) := by
  rw [discClass_eq_relativeClass hu hL,
    discClass_eq_relativeClass (f.continuous.comp_continuousOn hu) (hf.comp hL),
    SingularSubdivision.map_relativeClass f hf _ (range_subset_of_boundary
      (mapsTo_toSimplex hu hL)), SingularSubdivision.push_single]
  rfl

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S]

omit [CompactSpace S] in
/-- In a chart the boundary is the real line. -/
theorem mem_interior_iff_chart {e : OpenPartialHomeomorph S (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) S) {p : S} (hp : p ∈ e.source) :
    p ∈ (𝓡∂ 2).interior S ↔ 0 < (toComplex (e p)).im := by
  show (𝓡∂ 2).IsInteriorPoint p ↔ _
  rw [(𝓡∂ 2).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) he hp,
    e.extend_target, interior_inter,
    (e.open_target.preimage (𝓡∂ 2).continuous_symm).interior_eq,
    interior_range_modelWithCornersEuclideanHalfSpace, mem_inter_iff]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  show (𝓡∂ 2).symm ((𝓡∂ 2) (e p)) ∈ e.target
  rw [(𝓡∂ 2).left_inv]
  exact e.map_source hp

omit [CompactSpace S] in
theorem mem_boundary_iff_chart {e : OpenPartialHomeomorph S (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) S) {p : S} (hp : p ∈ e.source) :
    p ∈ (𝓡∂ 2).boundary S ↔ (toComplex (e p)).im = 0 := by
  have h : 0 ≤ (toComplex (e p)).im := (e p).2
  rw [← (𝓡∂ 2).compl_interior, mem_compl_iff, mem_interior_iff_chart he hp]
  exact ⟨fun h' => le_antisymm (not_lt.1 h') h, fun h' => by rw [h']; exact lt_irrefl _⟩

omit [CompactSpace S] in
/-- A map pinching an interval of the boundary once round the circle, the rest of the boundary to
a point, has turn `2π` on the boundary of a local class. -/
theorem exists_pinch_of_chart
    (z : relativeHomology ℤ (univ : Set S) ((𝓡∂ 2).boundary S) (subset_univ _) 2)
    (hz : IsLocallyDisc z) {e : OpenPartialHomeomorph S (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) S) {x₀ r : ℝ} (hr : 0 < r)
    (htarget : ∀ w : ℂ, 0 ≤ w.im → ‖w - x₀‖ ≤ r → ofComplex w ∈ e.target) :
    ∃ (P : C(S, ℂ)) (hP : MapsTo P ((𝓡∂ 2).boundary S) ({0}ᶜ : Set ℂ)),
      (∀ p, (p ∈ e.source → r ≤ ‖toComplex (e p) - x₀‖) → P p = 1) ∧
      (∀ p ∈ e.source, P p = halfPinch r (toComplex (e p) - x₀)) ∧
      turn (direction.comp (restrictPair P hP))
        ((relativeHomology.boundary ℤ univ ((𝓡∂ 2).boundary S) (subset_univ _) 1).hom z) =
          2 * Real.pi := by
  classical
  set f : S → ℂ := fun p => if p ∈ e.source then halfPinch r (toComplex (e p) - x₀) else 1 with hf
  have him : ∀ p, 0 ≤ (toComplex (e p) - x₀).im := fun p => by
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact (e p).2
  have hone : ∀ p, (p ∈ e.source → r ≤ ‖toComplex (e p) - x₀‖) → f p = 1 := fun p h => by
    rw [hf]
    dsimp only
    split_ifs with hp
    · exact halfPinch_of_le hr (h hp)
    · rfl
  have hin : ∀ p ∈ e.source, f p = halfPinch r (toComplex (e p) - x₀) := fun p hp => if_pos hp
  -- continuity
  have hKc : IsCompact (e.symm '' (ofComplex ''
      (closedBall (x₀ : ℂ) r ∩ {w | 0 ≤ w.im}))) := by
    refine IsCompact.image_of_continuousOn
      (((isCompact_closedBall _ _).inter_right
        (isClosed_le continuous_const Complex.continuous_im)).image
          continuous_ofComplex) (e.continuousOn_symm.mono ?_)
    rintro _ ⟨w, ⟨hw, hw'⟩, rfl⟩
    exact htarget w hw' (mem_closedBall_iff_norm.1 hw)
  set K := e.symm '' (ofComplex '' (closedBall (x₀ : ℂ) r ∩ {w | 0 ≤ w.im}))
  have hout : ∀ p ∉ K, f p = 1 := fun p hp => hone p fun hps => by
    by_contra hlt
    exact hp ⟨e p, ⟨toComplex (e p), ⟨mem_closedBall_iff_norm.2 (le_of_not_ge hlt), (e p).2⟩,
      ofComplex_toComplex _⟩, e.left_inv hps⟩
  have hsub : K ⊆ e.source := by
    rintro _ ⟨_, ⟨w, ⟨hw, hw'⟩, rfl⟩, rfl⟩
    exact e.map_target (htarget w hw' (mem_closedBall_iff_norm.1 hw))
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun p => by
    by_cases hp : p ∈ e.source
    · refine ((((continuousOn_halfPinch hr).comp ((continuous_toComplex.comp_continuousOn
        e.continuousOn).sub continuousOn_const) fun q _ => him q).congr fun q hq => hin q hq)
          ).continuousAt (e.open_source.mem_nhds hp)
    · refine continuousAt_const.congr (f := fun _ => (1 : ℂ)) ?_
      filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds fun h => hp (hsub h)] with q hq
      exact (hout q hq).symm
  have hP : MapsTo f ((𝓡∂ 2).boundary S) ({0}ᶜ : Set ℂ) := fun p hp h0 => by
    by_cases hps : p ∈ e.source
    · have hre : toComplex (e p) - x₀ = (((toComplex (e p)).re - x₀ : ℝ) : ℂ) :=
        Complex.ext (by simp) (by simp [(mem_boundary_iff_chart he hps).1 hp])
      rw [mem_singleton_iff, hin p hps, hre, halfPinch_ofReal hr] at h0
      exact Complex.exp_ne_zero _ h0
    · rw [mem_singleton_iff, hone p fun h => absurd h hps] at h0
      exact one_ne_zero h0
  -- the zero
  set a : ℂ := (x₀ : ℂ) + (r / 3 : ℝ) * Complex.I with ha
  let ψ : ℂ → ℂ := fun z => a + (r / 6 : ℝ) * z
  have hψ : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖ψ z - x₀‖ ≤ r ∧ 0 < (ψ z).im := by
    intro z hz1
    have h1 : ψ z - x₀ = ((r / 3 : ℝ) : ℂ) * Complex.I + (r / 6 : ℝ) * z := by simp [ψ, ha]; ring
    constructor
    · rw [h1]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos (by positivity)]
      nlinarith
    · have h2 : (ψ z).im = r / 3 + r / 6 * z.im := by simp [ψ, ha]
      have := abs_le.1 ((Complex.abs_im_le_norm z).trans hz1)
      rw [h2]
      nlinarith [this.1]
  let φ : ℂ → S := fun z => e.symm (ofComplex (ψ z))
  have hψt : ∀ z : ℂ, ‖z‖ ≤ 1 → ofComplex (ψ z) ∈ e.target := fun z hz1 =>
    htarget _ (hψ z hz1).2.le (hψ z hz1).1
  have hφs : ∀ z : ℂ, ‖z‖ ≤ 1 → φ z ∈ e.source ∧ toComplex (e (φ z)) = ψ z := fun z hz1 =>
    ⟨e.map_target (hψt z hz1), by
      rw [e.right_inv (hψt z hz1), toComplex_ofComplex (hψ z hz1).2.le]⟩
  have hφint : MapsTo φ (closedBall 0 1) ((𝓡∂ 2).interior S) := fun z hzb => by
    obtain ⟨h1, h2⟩ := hφs z (mem_closedBall_zero_iff.1 hzb)
    rw [mem_interior_iff_chart he h1, h2]
    exact (hψ z (mem_closedBall_zero_iff.1 hzb)).2
  have h₀ : MapsTo (ContinuousMap.id S) ((𝓡∂ 2).boundary S) ({φ 0}ᶜ : Set S) := fun p hp h =>
    Set.disjoint_left.1 ((𝓡∂ 2).disjoint_interior_boundary (M := S))
      (hφint (mem_closedBall_self zero_le_one)) (mem_singleton_iff.1 h ▸ hp)
  have hφc : ContinuousOn φ (closedBall 0 1) :=
    e.continuousOn_symm.comp (continuous_ofComplex.comp
      (continuous_const.add (continuous_const.mul continuous_id))).continuousOn
      fun z hzb => hψt z (mem_closedBall_zero_iff.1 hzb)
  have hφinj : InjOn φ (closedBall 0 1) := fun z₁ h₁ z₂ h₂ h => by
    have := congrArg (toComplex ∘ e) h
    simp only [Function.comp_apply, (hφs z₁ (mem_closedBall_zero_iff.1 h₁)).2,
      (hφs z₂ (mem_closedBall_zero_iff.1 h₂)).2, ψ, add_right_inj] at this
    exact mul_left_cancel₀ (by exact_mod_cast (by positivity : r / 6 ≠ 0)) this
  have hhol : ∃ ρ > 0, DifferentiableOn ℂ
      (toComplex ∘ chartAt (EuclideanHalfSpace 2) (φ 0) ∘ φ) (ball 0 ρ) := by
    set e' := chartAt (EuclideanHalfSpace 2) (φ 0)
    have hev : ∀ᶠ z in 𝓝 (0 : ℂ), φ z ∈ e'.source ∧ ‖z‖ < 1 :=
      ((hφc.continuousAt (closedBall_mem_nhds 0 one_pos)).eventually
        (e'.open_source.mem_nhds (mem_chart_source _ _))).and
        ((continuous_norm.tendsto 0).eventually (gt_mem_nhds (by simp)))
    obtain ⟨ρ, hρ, hρ'⟩ := Metric.eventually_nhds_iff_ball.1 hev
    refine ⟨ρ, hρ, DifferentiableOn.comp
      (g := toComplex ∘ (e' ∘ e.symm) ∘ ofComplex) (f := ψ)
      (BorderedRiemannSurface.isHolomorphicInside e he e' (chart_mem_atlas _ _)) ?_ ?_⟩
    · exact ((differentiable_const _).add ((differentiable_const _).mul differentiable_id)).differentiableOn
    · intro z hzb
      obtain ⟨h1, h2⟩ := hρ' z hzb
      refine ⟨(hψ z h2.le).2, ?_⟩
      rw [OpenPartialHomeomorph.trans_source]
      exact ⟨hψt z h2.le, h1⟩
  -- only zero
  have hzero : MapsTo (⟨f, hcont⟩ : C(S, ℂ)) ({φ 0}ᶜ : Set S) ({0}ᶜ : Set ℂ) := fun p hp h0 => by
    by_cases hps : p ∈ e.source
    · rw [mem_singleton_iff, ContinuousMap.coe_mk, hin p hps] at h0
      have h := eq_of_halfPinch_eq_zero hr (him p) h0
      refine hp (mem_singleton_iff.2 (e.injOn hps (hφs 0 (by simp)).1 (toComplex_injective ?_)))
      rw [(hφs 0 (by simp)).2, show ψ 0 = (x₀ : ℂ) + (r / 3 : ℝ) * Complex.I by simp [ψ, ha]]
      linear_combination h
    · rw [mem_singleton_iff, ContinuousMap.coe_mk, hone p fun h => absurd h hps] at h0
      exact one_ne_zero h0
  refine ⟨⟨f, hcont⟩, hP, hone, hin, ?_⟩
  rw [← turn_map direction (restrictPair ⟨f, hcont⟩ hP)]
  have hnat : (HomologicalComplex.homologyMap (singularChainMap ℤ
      (restrictPair ⟨f, hcont⟩ hP)) 1).hom
        ((relativeHomology.boundary ℤ univ ((𝓡∂ 2).boundary S) (subset_univ _) 1).hom z) =
      (relativeHomology.boundary ℤ univ ({0}ᶜ : Set ℂ) (subset_univ _) 1).hom
        ((relativeHomology.map ℤ (⟨f, hcont⟩ : C(S, ℂ)) (subset_univ _) (subset_univ _)
          (mapsTo_univ _ _) hP 2).hom z) :=
    congrArg (fun g => g.hom z) (relativeHomology.boundary_naturality (R := ℤ) (⟨f, hcont⟩ : C(S, ℂ))
      (subset_univ _) (subset_univ _) (mapsTo_univ _ univ) hP 1)
  have hcomp : (relativeHomology.map ℤ (⟨f, hcont⟩ : C(S, ℂ)) (subset_univ _) (subset_univ _)
      (mapsTo_univ _ _) hP 2).hom z =
      (relativeHomology.map ℤ (⟨f, hcont⟩ : C(S, ℂ)) (subset_univ ({φ 0}ᶜ : Set S)) (subset_univ _)
        (mapsTo_univ _ _) hzero 2).hom
        ((relativeHomology.map ℤ (ContinuousMap.id S) (subset_univ _) (subset_univ _)
          (mapsTo_univ _ _) h₀ 2).hom z) :=
    congrArg (fun g => g.hom z) (relativeHomology.map_comp (R := ℤ) (ContinuousMap.id S)
      (⟨f, hcont⟩ : C(S, ℂ)) (subset_univ _) (subset_univ _) (subset_univ _) (mapsTo_univ _ univ) h₀
      (mapsTo_univ _ univ) hzero 2)
  rw [hnat, hcomp, hz φ h₀ hφc hφinj hφint hhol, map_discClass' _ hzero hφc ?_,
    show ((⟨f, hcont⟩ : C(S, ℂ)) ∘ φ) = f ∘ φ from rfl]
  · have heq : EqOn (fun z => halfPinch r ((r / 3 : ℝ) * Complex.I + (r / 6 : ℝ) * z)) (f ∘ φ)
        (closedBall 0 1) := fun z hzb => by
      obtain ⟨h1, h2⟩ := hφs z (mem_closedBall_zero_iff.1 hzb)
      show _ = f (φ z)
      rw [hin _ h1, h2]
      exact congrArg (halfPinch r) (by simp [ψ, ha]; ring)
    have hcongr : discClass ({0}ᶜ : Set ℂ) (f ∘ φ) =
        discClass ({0}ᶜ : Set ℂ) (fun z => halfPinch r ((r / 3 : ℝ) * Complex.I + (r / 6 : ℝ) * z)) := by
      refine discClass_eq_of_homotopy (H := fun _ => f ∘ φ)
        ((hcont.comp_continuousOn hφc).comp continuousOn_snd fun _ hp => hp.2) ?_
        (fun _ _ => rfl) heq.symm
      intro _ w hw
      exact hzero (fun h => by
        have := hφinj (sphere_subset_closedBall hw) (mem_closedBall_self zero_le_one)
          (mem_singleton_iff.1 h)
        simp [this] at hw)
    rw [hcongr, discClass_halfPinch hr]
    exact turn_boundary_discClass_id
  · intro w hw h
    have := hφinj (sphere_subset_closedBall hw) (mem_closedBall_self zero_le_one)
      (mem_singleton_iff.1 h)
    simp [this] at hw

variable {n : ℕ}

/-- The boundary loops: smooth, of period one, with positive speed, once over each point. -/
def IsBoundaryLoops (γ : Fin n → ℝ → S) : Prop :=
  (∀ k, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ k) ∧ ∀ θ, γ k (θ + 1) = γ k θ ∧
    γ k θ ∈ (𝓡∂ 2).boundary S ∧ 0 < BorderedRiemannSurface.boundarySpeed (γ k) univ θ) ∧
  ∀ p ∈ (𝓡∂ 2).boundary S, ∃! kθ : Fin n × ℝ, kθ.2 ∈ Ico 0 1 ∧ γ kθ.1 kθ.2 = p

omit [BorderedRiemannSurface S] [CompactSpace S] in
/-- The loops separate points up to periods. -/
theorem IsBoundaryLoops.eq_iff {γ : Fin n → ℝ → S} (hγ : IsBoundaryLoops γ) {i j : Fin n}
    {s t : ℝ} (h : γ i s = γ j t) : i = j ∧ ∃ m : ℤ, s = t + m := by
  have hfr : ∀ (k : Fin n) (x : ℝ), γ k (Int.fract x) = γ k x := fun k x => by
    have hp : Function.Periodic (γ k) 1 := fun θ => ((hγ.1 k).2 θ).1
    have := hp.int_mul ⌊x⌋ (Int.fract x)
    rw [mul_one, Int.fract_add_floor] at this
    exact this.symm
  have hu := (hγ.2 _ ((hγ.1 i).2 s).2.1).unique
    (y₁ := (i, Int.fract s)) (y₂ := (j, Int.fract t))
    ⟨⟨Int.fract_nonneg s, Int.fract_lt_one s⟩, hfr i s⟩
    ⟨⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, (hfr j t).trans h.symm⟩
  simp only [Prod.mk.injEq] at hu
  obtain ⟨m, hm⟩ := Int.fract_eq_fract.1 hu.2
  exact ⟨hu.1, m, by linarith⟩

/-- A loop as a map to the boundary. -/
def boundaryLoop {γ : Fin n → ℝ → S} (hγ : IsBoundaryLoops γ) (k : Fin n) :
    C(ℝ, ((𝓡∂ 2).boundary S : Set S)) :=
  ⟨fun θ => ⟨γ k θ, ((hγ.1 k).2 θ).2.1⟩, (hγ.1 k).1.continuous.subtype_mk _⟩

/-- The turn of a lift over one period does not depend on where the period starts. -/
theorem turn_periodic {f : ℝ → Circle} (hper : ∀ θ, f (θ + 1) = f θ) {g : ℝ → ℝ}
    (hg : Continuous g) (hlift : ∀ θ, Circle.exp (g θ) = f θ) (a : ℝ) :
    g (a + 1) - g a = g 1 - g 0 := by
  have := Skein.turn_eq_of_lifts (g := fun θ => g (θ + 1)) (g' := g)
    (hg.comp (continuous_id.add continuous_const)) hg (fun θ => by rw [hlift, hlift, hper]) 0 a
  simp only [zero_add] at this
  linarith

omit [CompactSpace S] in
/-- Around a point of a boundary circle there is a pinch: it turns once along that circle and
not along the others. -/
theorem exists_pinch
    (z : relativeHomology ℤ (univ : Set S) ((𝓡∂ 2).boundary S) (subset_univ _) 2)
    (hz : IsLocallyDisc z) {γ : Fin n → ℝ → S} (hγ : IsBoundaryLoops γ) (k : Fin n) :
    ∃ π : C(((𝓡∂ 2).boundary S : Set S), Circle),
      turn π ((relativeHomology.boundary ℤ univ ((𝓡∂ 2).boundary S) (subset_univ _) 1).hom z) =
          2 * Real.pi ∧
      ∀ j g, Continuous g → (∀ θ, Circle.exp (g θ) = π (boundaryLoop hγ j θ)) →
        g 1 - g 0 = if j = k then 2 * Real.pi else 0 := by
  set p₀ := γ k 0 with hp₀
  set e := chartAt (EuclideanHalfSpace 2) p₀ with he
  have heA : e ∈ atlas (EuclideanHalfSpace 2) S := chart_mem_atlas _ _
  have hp₀s : p₀ ∈ e.source := mem_chart_source _ p₀
  -- the coordinate along the circle
  set x : ℝ → ℝ := fun θ => (toComplex (e (γ k θ))).re with hx
  have hxC : ContDiffAt ℝ ∞ x 0 := by
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        ((extChartAt (𝓡∂ 2) p₀) ∘ γ k) 0 :=
      (contMDiffAt_extChartAt (I := 𝓡∂ 2) (x := p₀)).comp 0 ((hγ.1 k).1 0)
    exact (contDiffAt_piLp 2).1 h1.contDiffAt 1
  have hd : 0 < deriv x 0 := by
    have := ((hγ.1 k).2 0).2.2
    rw [BorderedRiemannSurface.boundarySpeed, derivWithin_univ] at this
    exact this
  have hmono : ∀ᶠ θ in 𝓝 (0 : ℝ), γ k θ ∈ e.source ∧
      ∀ᶠ η in 𝓝 (0 : ℝ), η < θ → x η < x θ := by
    have hs := hxC.hasStrictDerivAt (by simp)
    have ho := (hs.isLittleO).def (half_pos hd)
    rw [nhds_prod_eq] at ho
    obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 ho
    filter_upwards [((hγ.1 k).1.continuous.continuousAt).eventually (e.open_source.mem_nhds hp₀s),
      hpa] with θ h1 h2
    refine ⟨h1, hpb.mono fun η h3 hlt => ?_⟩
    have hb := hab h2 h3
    simp only [smul_eq_mul, Real.norm_eq_abs, ContinuousLinearMap.toSpanSingleton_apply] at hb
    have := (abs_le.1 hb).1
    rw [abs_of_pos (sub_pos.2 hlt)] at this
    nlinarith
  obtain ⟨η, hη, hη4, hsrc, hl, hr'⟩ : ∃ η > 0, η ≤ 1 / 4 ∧
      (∀ θ ∈ Icc (-η) η, γ k θ ∈ e.source) ∧ x (-η) < x 0 ∧ x 0 < x η := by
    obtain ⟨δ₁, hδ₁, h1⟩ := Metric.eventually_nhds_iff.1 hmono
    obtain ⟨δ₂, hδ₂, h2⟩ := Metric.eventually_nhds_iff.1 (h1 (y := 0) (by simp [hδ₁])).2
    set η := min (min δ₁ δ₂ / 2) (1 / 4) with hηdef
    have hη : 0 < η := lt_min (by positivity) (by norm_num)
    have hη1 : η < δ₁ := lt_of_le_of_lt (min_le_left _ _)
      (by linarith [min_le_left δ₁ δ₂, lt_min hδ₁ hδ₂])
    have hη2 : η < δ₂ := lt_of_le_of_lt (min_le_left _ _)
      (by linarith [min_le_right δ₁ δ₂, lt_min hδ₁ hδ₂])
    refine ⟨η, hη, min_le_right _ _, fun θ hθ => (h1 ?_).1, h2 ?_ (by linarith), ?_⟩
    · rw [dist_zero_right, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [hθ.1, hθ.2]
    · simpa [abs_of_pos hη] using hη2
    · exact ((h1 (y := η) (by simpa [abs_of_pos hη] using hη1)).2).self_of_nhds hη
  -- the other points
  set C : Set S := γ k '' Icc η (1 - η) ∪ ⋃ j ∈ {j | j ≠ k}, γ j '' Icc 0 1 with hC
  have hCc : IsCompact C := (isCompact_Icc.image (hγ.1 k).1.continuous).union
    ((Set.toFinite _).isCompact_biUnion fun j _ => isCompact_Icc.image (hγ.1 j).1.continuous)
  have hp₀C : p₀ ∉ C := by
    rintro (⟨t, ht, h⟩ | h)
    · obtain ⟨-, m, hm⟩ := hγ.eq_iff h
      have : (0 : ℝ) < m ∧ (m : ℝ) < 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      norm_cast at this
      omega
    · simp only [mem_iUnion, mem_image] at h
      obtain ⟨j, hj, t, -, h⟩ := h
      exact hj (hγ.eq_iff h).1
  set x₀ : ℝ := x 0 with hx₀
  have hreal : ∀ θ, γ k θ ∈ e.source → toComplex (e (γ k θ)) = (x θ : ℂ) := fun θ hθ =>
    Complex.ext (by simp [hx])
      (by simp [(mem_boundary_iff_chart heA hθ).1 ((hγ.1 k).2 θ).2.1])
  have hx₀e : ofComplex (x₀ : ℂ) = e p₀ := by
    rw [← hreal 0 hp₀s, ofComplex_toComplex]
  obtain ⟨r₁, hr₁, hball⟩ : ∃ r₁ > 0, ∀ w : ℂ, ‖w - x₀‖ ≤ r₁ →
      ofComplex w ∈ e.target ∩ e.symm ⁻¹' Cᶜ := by
    have hopen := e.isOpen_inter_preimage_symm hCc.isClosed.isOpen_compl
    have := continuous_ofComplex.continuousAt.preimage_mem_nhds (x := (x₀ : ℂ))
      (hopen.mem_nhds (by
        rw [hx₀e]
        exact ⟨e.map_source hp₀s, by rw [mem_preimage, e.left_inv hp₀s]; exact hp₀C⟩))
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 this
    exact ⟨ε / 2, half_pos hε, fun w hw => hsub (mem_ball_iff_norm.2 (hw.trans_lt (half_lt_self hε)))⟩
  set r := min r₁ (min (x η - x₀) (x₀ - x (-η))) with hrdef
  have hr : 0 < r := lt_min hr₁ (lt_min (sub_pos.2 hr') (sub_pos.2 hl))
  obtain ⟨P, hP, hone, hin, hturn⟩ := exists_pinch_of_chart z hz heA hr
    (fun w _ hw => (hball w (hw.trans (min_le_left _ _))).1)
  refine ⟨direction.comp (restrictPair P hP), hturn, fun j g hg hlift => ?_⟩
  have hP1 : ∀ p ∈ C, P p = 1 := fun p hp => hone p fun hps => by
    by_contra hlt
    have h := (hball _ ((le_of_not_ge hlt).trans (min_le_left _ _))).2
    rw [mem_preimage, ofComplex_toComplex, e.left_inv hps] at h
    exact h hp
  have hval : ∀ θ, P (γ j θ) = 1 → direction.comp (restrictPair P hP) (boundaryLoop hγ j θ) =
      Circle.exp 0 := fun θ h =>
    direction_eq (r := 1) one_pos (by simpa [restrictPair, boundaryLoop] using h)
  split_ifs with hjk
  · subst hjk
    set cl : ℝ → ℝ := fun θ => max (-η) (min η θ) with hcl
    have hclm : ∀ θ, cl θ ∈ Icc (-η) η := fun θ =>
      ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have hxc : ContinuousOn x (Icc (-η) η) :=
      Complex.continuous_re.comp_continuousOn (continuous_toComplex.comp_continuousOn
        (e.continuousOn.comp (hγ.1 j).1.continuous.continuousOn hsrc))
    let G : ℝ → ℝ := fun θ => pinchAngle r (x (cl θ) - x₀)
    have hG : Continuous G := (continuous_pinchAngle hr).comp
      ((hxc.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hclm).sub
        continuous_const)
    have hxη : r ≤ x η - x₀ := (min_le_right _ _).trans (min_le_left _ _)
    have hxη' : x (-η) - x₀ ≤ -r := by
      linarith [(min_le_right r₁ (min (x η - x₀) (x₀ - x (-η)))).trans (min_le_right _ _)]
    have hGl : ∀ θ ∈ Icc (-η) (1 - η), Circle.exp (G θ) =
        direction.comp (restrictPair P hP) (boundaryLoop hγ j θ) := by
      intro θ hθ
      rcases le_or_gt θ η with hle | hgt
      · have hθI : θ ∈ Icc (-η) η := ⟨hθ.1, hle⟩
        have hcθ : cl θ = θ := by rw [hcl]; simp only; rw [min_eq_right hle, max_eq_right hθ.1]
        refine (direction_eq (r := 1) one_pos ?_).symm
        show P (γ j θ) = _
        rw [hin _ (hsrc θ hθI), hreal θ (hsrc θ hθI), ← Complex.ofReal_sub, halfPinch_ofReal hr]
        simp [G, hcθ]
      · have hcθ : cl θ = η := by
          rw [hcl]
          simp only
          rw [min_eq_left hgt.le, max_eq_right (by linarith)]
        rw [hval θ (hP1 _ (Or.inl ⟨θ, ⟨hgt.le, hθ.2⟩, rfl⟩)), show G θ = 2 * Real.pi by
          simp only [G, hcθ]; exact pinchAngle_of_le hr hxη]
        simp [Circle.exp_two_pi]
    let pr : ℝ → ℝ := fun θ => max (-η) (min (1 - η) θ)
    have hpr : Continuous pr := continuous_const.max (continuous_const.min continuous_id)
    have hcmp := Skein.turn_eq_of_lifts (g := g ∘ pr) (g' := G ∘ pr) (hg.comp hpr) (hG.comp hpr)
      (fun θ => (hlift _).trans (hGl _ ⟨le_max_left _ _,
        max_le (by linarith) (min_le_left _ _)⟩).symm) (-η) (1 - η)
    have e1 : pr (-η) = -η := by
      simp only [pr]; rw [min_eq_right (by linarith), max_self]
    have e2 : pr (1 - η) = 1 - η := by
      simp only [pr]; rw [min_self, max_eq_right (by linarith)]
    simp only [Function.comp_apply, e1, e2] at hcmp
    have hper := turn_periodic (f := fun θ => direction.comp (restrictPair P hP)
      (boundaryLoop hγ j θ)) (fun θ => congrArg _ (Subtype.ext ((hγ.1 j).2 θ).1)) hg hlift (-η)
    rw [show -η + 1 = 1 - η by ring] at hper
    rw [← hper, hcmp]
    have c1 : cl (1 - η) = η := by
      simp only [hcl]; rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    have c2 : cl (-η) = -η := by
      simp only [hcl]; rw [min_eq_right (by linarith), max_self]
    simp only [G, c1, c2, pinchAngle_of_le hr hxη, pinchAngle_of_le_neg hr hxη', sub_zero]
  · let pr : ℝ → ℝ := fun θ => max 0 (min 1 θ)
    have hpr : Continuous pr := continuous_const.max (continuous_const.min continuous_id)
    have := Skein.turn_eq_of_lifts (g := g ∘ pr) (g' := fun _ => 0) (hg.comp hpr) continuous_const
      (fun θ => (hlift _).trans (hval _ (hP1 _ (Or.inr (mem_biUnion hjk
        ⟨pr θ, ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, rfl⟩))))) 0 1
    simpa [pr] using this

omit [CompactSpace S] in
/-- **The boundary of the fundamental class is the sum of the boundary circles**, as far as the
turns under maps to the circle go. -/
theorem turn_boundary_eq_sum
    (z : relativeHomology ℤ (univ : Set S) ((𝓡∂ 2).boundary S) (subset_univ _) 2)
    (hz : IsLocallyDisc z) {γ : Fin n → ℝ → S} (hγ : IsBoundaryLoops γ)
    (ψ : C(((𝓡∂ 2).boundary S : Set S), Circle)) (g : Fin n → ℝ → ℝ)
    (hg : ∀ j, Continuous (g j) ∧ ∀ θ, Circle.exp (g j θ) = ψ (boundaryLoop hγ j θ)) :
    turn ψ ((relativeHomology.boundary ℤ univ ((𝓡∂ 2).boundary S) (subset_univ _) 1).hom z) =
      ∑ j, (g j 1 - g j 0) := by
  classical
  choose π hπ hπg using exists_pinch z hz hγ
  choose L hLc hL using fun k j => Skein.exists_lift (fun θ => π k (boundaryLoop hγ j θ))
    ((π k).continuous.comp (boundaryLoop hγ j).continuous)
  have hends : ∀ j, boundaryLoop hγ j 1 = boundaryLoop hγ j 0 := fun j =>
    Subtype.ext (by simpa [boundaryLoop] using ((hγ.1 j).2 0).1)
  choose m hm using fun j => Circle.exp_eq_one.1 (show Circle.exp (g j 1 - g j 0) = 1 by
    rw [Circle.exp_sub, (hg j).2, (hg j).2, hends, div_self'])
  set Pr : C(((𝓡∂ 2).boundary S : Set S), Circle) := ∏ k, π k ^ m k with hPr
  let D : Fin n → ℝ → ℝ := fun j θ => g j θ - ∑ k, (m k : ℝ) * L k j θ
  have hDc : ∀ j, Continuous (D j) := fun j => (hg j).1.sub
    (continuous_finsetSum _ fun k _ => continuous_const.mul (hLc k j))
  have hDper : ∀ j, D j 1 = D j 0 := fun j => by
    have : (∑ k, (m k : ℝ) * L k j 1) - ∑ k, (m k : ℝ) * L k j 0 = g j 1 - g j 0 := by
      rw [← Finset.sum_sub_distrib, hm j]
      simp only [← mul_sub, hπg _ j _ (hLc _ j) (hL _ j)]
      rw [Finset.sum_eq_single j (fun k _ hk => by rw [if_neg hk.symm, mul_zero])
        (fun h => absurd (Finset.mem_univ j) h), if_pos rfl]
    simp only [D]
    linarith
  have hexpPr : ∀ j θ, Circle.exp (∑ k, (m k : ℝ) * L k j θ) = Pr (boundaryLoop hγ j θ) := by
    intro j θ
    have hprod : Pr (boundaryLoop hγ j θ) = ∏ k, π k (boundaryLoop hγ j θ) ^ m k := by
      rw [hPr, ContinuousMap.prod_apply]
      exact Finset.prod_congr rfl fun k _ => rfl
    rw [hprod]
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, Circle.exp_add, ih, ← hL a j θ,
        ← Circle.exp_intCast_mul]
  -- descend to the boundary
  let q : Fin n × Icc (0 : ℝ) 1 → ((𝓡∂ 2).boundary S : Set S) := fun p => boundaryLoop hγ p.1 p.2
  have hq : Continuous q := continuous_prod_of_discrete_left.2 fun j =>
    (boundaryLoop hγ j).continuous.comp continuous_subtype_val
  have hqs : Function.Surjective q := fun p => by
    obtain ⟨⟨j, θ⟩, ⟨hθ, h⟩, -⟩ := hγ.2 p p.2
    exact ⟨(j, ⟨θ, hθ.1, hθ.2.le⟩), Subtype.ext h⟩
  have hqq : IsQuotientMap q := hq.isClosedMap.isQuotientMap hq hqs
  have hfac : ∀ a b : Fin n × Icc (0 : ℝ) 1, q a = q b → D a.1 a.2 = D b.1 b.2 := by
    rintro ⟨i, s⟩ ⟨j, t⟩ h
    obtain ⟨rfl, c, hc⟩ := hγ.eq_iff (congrArg Subtype.val h)
    have hc1 : -1 ≤ c ∧ c ≤ 1 := by
      have h1 : (-1 : ℝ) ≤ c := by linarith [s.2.1, t.2.2]
      have h2 : (c : ℝ) ≤ 1 := by linarith [s.2.2, t.2.1]
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    show D i s = D i t
    rcases (by omega : c = -1 ∨ c = 0 ∨ c = 1) with rfl | rfl | rfl <;> push_cast at hc
    · rw [show (s : ℝ) = 0 by linarith [s.2.1, t.2.2], show (t : ℝ) = 1 by linarith [s.2.1, t.2.2],
        hDper]
    · rw [show (s : ℝ) = t by linarith]
    · rw [show (s : ℝ) = 1 by linarith [s.2.2, t.2.1], show (t : ℝ) = 0 by linarith [s.2.2, t.2.1],
        hDper]
  let h : ((𝓡∂ 2).boundary S : Set S) → ℝ := fun p => D (hqs p).choose.1 (hqs p).choose.2
  have hh : h ∘ q = fun a => D a.1 a.2 := funext fun a =>
    hfac _ a (hqs (q a)).choose_spec
  have hhc : Continuous h := hqq.continuous_iff.2 (hh ▸ continuous_prod_of_discrete_left.2
    fun j => (hDc j).comp continuous_subtype_val)
  have hψ : ψ = Circle.exp.comp ⟨h, hhc⟩ * Pr := by
    ext p : 1
    obtain ⟨a, rfl⟩ := hqs p
    have hha : h (q a) = D a.1 a.2 := congrFun hh a
    show ψ (q a) = Circle.exp (h (q a)) * Pr (q a)
    rw [hha, show D a.1 a.2 = g a.1 a.2 - ∑ k, (m k : ℝ) * L k a.1 a.2 from rfl,
      Circle.exp_sub, (hg a.1).2, hexpPr, div_mul_cancel]
  rw [hψ, turn_mul, turn_exp, zero_add, hPr, turn_prod]
  exact Finset.sum_congr rfl fun k _ => by rw [turn_zpow, hπ k, hm k]

end SkeinsOnBranes
