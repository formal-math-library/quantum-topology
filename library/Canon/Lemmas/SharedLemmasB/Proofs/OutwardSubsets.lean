/-
Vectors that point out of a manifold with boundary in a coordinate space.
-/
import Canon.Lemmas.SharedLemmasB.OutwardVectors
import Canon.Lemmas.SharedLemmasB.Proofs.CoordinateBoundary

/-!
# Outward vectors of a manifold in a coordinate space

For a subset `M` of a coordinate space a vector points out of `M` if it is not tangent to the
boundary and is the velocity of a path in `M` that ends at the point.  In every regular
parametrization of `M` by the half-space these are the images of the vectors that point out of the
half-space as a manifold with boundary.

## Main results

* `SharedLemmasB.OutwardVectors.isOutwardVector_iff`: the vectors by their first coordinate.
* `SharedLemmasB.OutwardVectors.isOutwardVector_iff_isOutward`: the agreement.
-/

open Set Filter Topology Asymptotics CoordinateSpace
open scoped Manifold ContDiff

noncomputable section

namespace SharedLemmasB.OutwardVectors

/-- If `f` has derivative the identity at `u` and `f ∘ q` has a derivative, so has `q`. -/
theorem hasDerivWithinAt_of_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → F} {S : Set F} {u : F} (hf : HasFDerivWithinAt f (ContinuousLinearMap.id ℝ F) S u)
    {q : ℝ → F} {s : Set ℝ} (hq : ContinuousWithinAt q s 0) (h0 : q 0 = u)
    (hS : ∀ᶠ t in 𝓝[s] 0, q t ∈ S) {r' : F} (hr : HasDerivWithinAt (f ∘ q) r' s 0) :
    HasDerivWithinAt q r' s 0 := by
  have h1 : (fun t => f (q t) - f u - (q t - u)) =o[𝓝[s] 0] fun t => q t - u :=
    (hasFDerivWithinAt_iff_isLittleO.1 hf).comp_tendsto
      (tendsto_nhdsWithin_iff.2 ⟨h0 ▸ hq, hS⟩)
  have h2 : (fun t => f (q t) - f u - (t - 0) • r') =o[𝓝[s] 0] fun t => t - 0 := by
    have := hasDerivWithinAt_iff_isLittleO.1 hr
    simpa only [Function.comp_apply, h0] using this
  have h3 : (fun t => q t - u) =O[𝓝[s] 0] fun t => t - 0 := by
    refine h1.right_isBigO_add.trans ?_
    have h4 : (fun t : ℝ => (t - 0) • r') =O[𝓝[s] 0] fun t => t - 0 :=
      IsBigO.of_bound ‖r'‖ (Eventually.of_forall fun t => by rw [norm_smul, mul_comm])
    refine (h2.isBigO.add h4).congr_left fun t => ?_
    abel
  refine hasDerivWithinAt_iff_isLittleO.2 ((h2.sub (h1.trans_isBigO h3)).congr_left fun t => ?_)
  rw [h0]
  abel

variable {A : Type*} {M : Set (A → ℝ)} {n : ℕ}

/-- The derivative of a parametrization within its domain. -/
def derivMap (φ : HalfSpaceParametrization M n) (u w : Fin n → ℝ) : A → ℝ :=
  fun a => fderivWithin ℝ (fun y => ((φ.toFun y : M) : A → ℝ) a) φ.source u w

/-- The derivative is linear and injective. -/
theorem exists_leftInverse [Fintype A] (φ : HalfSpaceParametrization M n) {u : Fin n → ℝ}
    (hu : u ∈ φ.source) : ∃ (D : (Fin n → ℝ) →L[ℝ] A → ℝ) (L : (A → ℝ) →L[ℝ] Fin n → ℝ),
      (∀ w, D w = derivMap φ u w) ∧ L.comp D = ContinuousLinearMap.id ℝ _ ∧
        HasFDerivWithinAt (fun y => ((φ.toFun y : M) : A → ℝ)) D φ.source u := by
  let D : (Fin n → ℝ) →L[ℝ] A → ℝ := ContinuousLinearMap.pi fun a =>
    fderivWithin ℝ (fun y => ((φ.toFun y : M) : A → ℝ) a) φ.source u
  have hinj : LinearMap.ker (D : (Fin n → ℝ) →ₗ[ℝ] A → ℝ) = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun w hw => ?_
    have h : ∑ i, w i • D (Pi.single i 1) = 0 := by
      rw [← hw]
      conv_rhs => rw [← Finset.univ_sum_single w]
      simp only [ContinuousLinearMap.coe_coe, map_sum, ← map_smul, ← Pi.single_smul, smul_eq_mul,
        mul_one]
    exact funext fun i => Fintype.linearIndependent_iff.1 (φ.linearIndependent u hu) w h i
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective _ hinj
  refine ⟨D, LinearMap.toContinuousLinearMap L, fun w => rfl, ?_, ?_⟩
  · ext1 w
    exact LinearMap.congr_fun hL w
  · exact hasFDerivWithinAt_pi.2 fun a =>
      ((φ.smoothOn a).differentiableOn (by simp) u hu).hasFDerivWithinAt

/-- **A path in the manifold** with a derivative comes from one in the half-space. -/
theorem exists_lift [Finite A] (φ : HalfSpaceParametrization M n) {u : Fin n → ℝ}
    (hu : u ∈ φ.source) {s : Set ℝ} (hs : UniqueDiffWithinAt ℝ s 0) (h0 : 0 ∈ s) {p : ℝ → A → ℝ}
    (hp : ∀ t ∈ s, p t ∈ M) (hp0 : p 0 = (φ.toFun u : M)) {v : A → ℝ}
    (hv : ∀ a, HasDerivWithinAt (fun t => p t a) (v a) s 0) :
    ∃ (q : ℝ → Fin n → ℝ) (w : Fin n → ℝ), q 0 = u ∧ HasDerivWithinAt q w s 0 ∧
      derivMap φ u w = v ∧
        ∀ᶠ t in 𝓝[s] 0, q t ∈ φ.source ∧ ((φ.toFun (q t) : M) : A → ℝ) = p t := by
  classical
  cases nonempty_fintype A
  obtain ⟨D, L, hD, hLD, hφ⟩ := exists_leftInverse φ hu
  have hv' : HasDerivWithinAt p v s 0 := hasDerivWithinAt_pi.2 hv
  let P : ℝ → M := fun t => if h : p t ∈ M then ⟨p t, h⟩ else φ.toFun u
  have hP : ∀ t ∈ s, (P t : A → ℝ) = p t := fun t ht => by simp only [P, dif_pos (hp t ht)]
  have hP0 : P 0 = φ.toFun u := Subtype.ext ((hP 0 h0).trans hp0)
  have hPt : Tendsto P (𝓝[s] 0) (𝓝 (φ.toFun u)) := by
    refine IsInducing.subtypeVal.tendsto_nhds_iff.2 ?_
    refine (hp0 ▸ hv'.continuousWithinAt : Tendsto p _ (𝓝 (φ.toFun u : A → ℝ))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht using (hP t ht).symm
  have htar : φ.toFun u ∈ φ.target := φ.map_source hu
  let q : ℝ → Fin n → ℝ := fun t => φ.invFun (P t)
  have hq0 : q 0 = u := by
    show φ.invFun (P 0) = u
    rw [hP0]
    exact φ.left_inv hu
  have hqt : ContinuousWithinAt q s 0 := by
    have := (φ.continuousOn_invFun.continuousAt (φ.isOpen_target.mem_nhds htar)).tendsto.comp hPt
    rwa [← hP0] at this
  have hev : ∀ᶠ t in 𝓝[s] 0, q t ∈ φ.source ∧ ((φ.toFun (q t) : M) : A → ℝ) = p t := by
    filter_upwards [self_mem_nhdsWithin, hPt.eventually (φ.isOpen_target.mem_nhds htar)]
      with t ht h
    exact ⟨φ.map_target h, (congrArg Subtype.val (φ.right_inv h)).trans (hP t ht)⟩
  have hLp : HasDerivWithinAt (fun t => L (p t)) (L v) s 0 :=
    L.hasFDerivAt.comp_hasDerivWithinAt 0 hv'
  have hf : HasFDerivWithinAt (fun y => L (φ.toFun y : M)) (ContinuousLinearMap.id ℝ _) φ.source
      u :=
    hLD ▸ L.hasFDerivAt.comp_hasFDerivWithinAt u hφ
  have hq : HasDerivWithinAt q (L v) s 0 := by
    refine hasDerivWithinAt_of_comp hf hqt hq0 (hev.mono fun t h => h.1)
      (hLp.congr_of_eventuallyEq (hev.mono fun t h => congrArg L h.2) ?_)
    show L (φ.toFun (q 0) : M) = L (p 0)
    rw [hq0, hp0]
  refine ⟨q, L v, hq0, hq, ?_, hev⟩
  rw [← hD]
  let T : Set ℝ := {t | q t ∈ φ.source ∧ ((φ.toFun (q t) : M) : A → ℝ) = p t}
  have h1 : HasDerivWithinAt ((fun y => ((φ.toFun y : M) : A → ℝ)) ∘ q) (D (L v)) (s ∩ T) 0 :=
    HasFDerivWithinAt.comp_hasDerivWithinAt (t := φ.source) 0 (hq0.symm ▸ hφ)
      (hq.mono inter_subset_left) fun t ht => ht.2.1
  have h2 : HasDerivWithinAt ((fun y => ((φ.toFun y : M) : A → ℝ)) ∘ q) v (s ∩ T) 0 :=
    (hv'.mono inter_subset_left).congr_of_mem (fun t ht => ht.2.2)
      ⟨h0, by rwa [hq0], by rw [hq0, hp0]⟩
  exact (hs.inter' hev).eq_deriv _ h1 h2

/-- A segment that stays in the half-space stays in the domain of a parametrization for a while. -/
theorem exists_segment (φ : HalfSpaceParametrization M n) {u : Fin n → ℝ} (hu : u ∈ φ.source)
    (w : Fin n → ℝ) {s : Set ℝ} (hs : ∀ t ∈ s, u + t • w ∈ halfSpace n) :
    ∃ ε > 0, ∀ t ∈ s, |t| < ε → u + t • w ∈ φ.source := by
  obtain ⟨W, hW, h⟩ := φ.isRelOpen_source
  have hc : Tendsto (fun t : ℝ => u + t • w) (𝓝 0) (𝓝 u) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 (hc.eventually (hW.mem_nhds (h ▸ hu).1))
  exact ⟨ε, hε, fun t ht hte => h ▸ ⟨hb (by simpa using hte), hs t ht⟩⟩

/-- The image of a segment is a smooth path, whose velocity is the image of the direction. -/
theorem smooth_segment (φ : HalfSpaceParametrization M n) {u w : Fin n → ℝ} {s : Set ℝ}
    (h0 : 0 ∈ s) (hs : ∀ t ∈ s, u + t • w ∈ φ.source) :
    CoordinateSpace.SmoothOn (fun t => ((φ.toFun (u + t • w) : M) : A → ℝ)) s ∧
      ∀ a, HasDerivWithinAt (fun t => ((φ.toFun (u + t • w) : M) : A → ℝ) a) (derivMap φ u w a)
        s 0 := by
  refine ⟨fun a => (φ.smoothOn a).comp (f := fun t : ℝ => u + t • w) (by fun_prop) hs, fun a => ?_⟩
  have hu : u + (0 : ℝ) • w ∈ φ.source := hs 0 h0
  have h1 : HasDerivWithinAt (fun t : ℝ => u + t • w) w s 0 := by
    simpa using ((hasDerivWithinAt_id (0 : ℝ) s).smul_const w).const_add u
  have h2 := ((φ.smoothOn a).differentiableOn (by simp) _ hu).hasFDerivWithinAt
  have h3 := h2.comp_hasDerivWithinAt 0 h1 hs
  rw [zero_smul, add_zero] at h3
  exact h3

variable [NeZero n]

/-- In a parametrization the boundary of the manifold is the bounding hyperplane. -/
theorem mem_manifoldBoundary_iff (hM : IsSmoothManifoldWithBoundary M n)
    (φ : HalfSpaceParametrization M n) {u : Fin n → ℝ} (hu : u ∈ φ.source) :
    ((φ.toFun u : M) : A → ℝ) ∈ manifoldBoundary M n ↔ u 0 = 0 := by
  constructor
  · intro hb
    obtain ⟨W, hW, h⟩ := φ.isRelOpen_source
    refine le_antisymm (not_lt.1 fun hpos => hb.2 ?_) ((h ▸ hu : u ∈ W ∩ halfSpace n).2 0 rfl)
    have hV : IsOpen {y : Fin n → ℝ | 0 < y 0} := isOpen_lt continuous_const (continuous_apply 0)
    have hVH : {y : Fin n → ℝ | 0 < y 0} ⊆ halfSpace n := fun y (hy : 0 < y 0) i hi => by
      obtain rfl : i = 0 := Fin.ext hi
      exact hy.le
    refine ⟨(φ.toFun u).2, CoordinateBoundary.restrict φ hV, ?_, ?_⟩
    · have : (CoordinateBoundary.restrict φ hV).source = W ∩ {y | 0 < y 0} := by
        show φ.source ∩ {y : Fin n → ℝ | 0 < y 0} = _
        rw [h, inter_assoc, inter_eq_right.2 hVH]
      rw [this]
      exact hW.inter hV
    · exact (CoordinateBoundary.restrict φ hV).map_source ⟨hu, hpos⟩
  · intro h0
    rw [CoordinateBoundary.manifoldBoundary_eq_image hM]
    refine ⟨φ.toFun u, fun hint => TopManifold.boundary_subset_other
      (CoordinateBoundary.mem_boundary_of_apply_eq_zero φ (φ.map_source hu) ?_) hint, rfl⟩
    exact (congrFun (φ.left_inv hu) 0).trans h0

/-- **Outward vectors by their first coordinate.**  In a parametrization of a manifold with
boundary by the half-space, the image of a vector at a point of the bounding hyperplane points out
of the manifold exactly when its first coordinate is negative. -/
theorem isOutwardVector_iff [Finite A] (hM : IsSmoothManifoldWithBoundary M n)
    (φ : HalfSpaceParametrization M n) {u : Fin n → ℝ} (hu : u ∈ φ.source) (h0 : u 0 = 0)
    (w : Fin n → ℝ) :
    IsOutwardVector M n (φ.toFun u : M) (derivMap φ u w) ↔ w 0 < 0 := by
  cases nonempty_fintype A
  obtain ⟨D, L, hD, hLD, hφ⟩ := exists_leftInverse φ hu
  have hinj : ∀ {w w' : Fin n → ℝ}, derivMap φ u w = derivMap φ u w' → w = w' := fun {w w'} h => by
    have := congrArg L h
    rw [← hD, ← hD] at this
    exact (DFunLike.congr_fun hLD w).symm.trans (this.trans (DFunLike.congr_fun hLD w'))
  have hhalf : ∀ y ∈ φ.source, 0 ≤ y 0 := fun y hy => by
    obtain ⟨W, -, h⟩ := φ.isRelOpen_source
    exact (h ▸ hy : y ∈ W ∩ halfSpace n).2 0 rfl
  -- tangent vectors of the boundary
  have htan : derivMap φ u w ∈ tangentSpace (manifoldBoundary M n) (φ.toFun u : M) ↔ w 0 = 0 := by
    constructor
    · rintro ⟨p, hp⟩
      have hs : Ioo (-p.ε) p.ε ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.2 p.ε_pos) p.ε_pos
      obtain ⟨q, w', hq0, hq, hw', hev⟩ := exists_lift φ hu (s := Ioo (-p.ε) p.ε)
        (isOpen_Ioo.uniqueDiffWithinAt (mem_of_mem_nhds hs)) (mem_of_mem_nhds hs)
        (fun t ht => (p.mapsTo ht).1) p.map_zero (v := p.velocity) fun a =>
          (((p.smoothOn a).contDiffAt hs).differentiableAt (by simp)).hasDerivAt.hasDerivWithinAt
      obtain rfl := hinj (hw'.trans hp)
      rw [nhdsWithin_eq_nhds.2 hs] at hev
      have h1 : HasDerivAt (fun t => q t 0) (w' 0) 0 :=
        (hasDerivWithinAt_pi.1 hq 0).hasDerivAt hs
      refine h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
      filter_upwards [hev, hs] with t ht hts
      exact (mem_manifoldBoundary_iff hM φ ht.1).1 (ht.2 ▸ p.mapsTo hts)
    · intro hw
      have hu0 : ∀ t : ℝ, (u + t • w) 0 = 0 := fun t => by simp [h0, hw]
      obtain ⟨ε, hε, hb⟩ := exists_segment φ hu w (s := univ) fun t _ i hi => by
        obtain rfl : i = 0 := Fin.ext hi
        exact (hu0 t).ge
      have hs : ∀ t ∈ Ioo (-ε) ε, u + t • w ∈ φ.source := fun t ht =>
        hb t (mem_univ t) (abs_lt.2 ht)
      have hε' : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.2 hε, hε⟩
      obtain ⟨h1, h2⟩ := smooth_segment φ hε' hs
      exact ⟨⟨ε, hε, _, h1, fun t ht => (mem_manifoldBoundary_iff hM φ (hs t ht)).2 (hu0 t),
        by simp⟩, funext fun a => ((h2 a).hasDerivAt (isOpen_Ioo.mem_nhds hε')).deriv⟩
  -- velocities of paths in the manifold
  have hpath : (∃ p : HalfPath M (φ.toFun u : M), p.velocity = -derivMap φ u w) ↔ w 0 ≤ 0 := by
    have hneg : derivMap φ u (-w) = -derivMap φ u w := by rw [← hD, ← hD, map_neg]
    rw [← hneg]
    constructor
    · rintro ⟨p, hp⟩
      have hs : Ico 0 p.ε ∈ 𝓝[≥] (0 : ℝ) := Ico_mem_nhdsGE p.ε_pos
      obtain ⟨q, w', hq0, hq, hw', hev⟩ := exists_lift φ hu (s := Ico 0 p.ε)
        (uniqueDiffOn_Ico 0 p.ε 0 ⟨le_rfl, p.ε_pos⟩) ⟨le_rfl, p.ε_pos⟩ p.mapsTo p.map_zero
        (v := p.velocity) fun a => by
          have := (p.smoothOn a).differentiableOn (by simp) 0 ⟨le_rfl, p.ε_pos⟩
          exact (this.mono_of_mem_nhdsWithin hs).hasDerivWithinAt.mono fun t ht => ht.1
      obtain rfl := hinj (hw'.trans hp)
      have h1 := hasDerivWithinAt_iff_tendsto_slope.1 (hasDerivWithinAt_pi.1 hq 0)
      rw [Ico_sdiff_left, nhdsWithin_Ioo_eq_nhdsGT p.ε_pos] at h1
      refine neg_nonneg.1 (ge_of_tendsto h1 ?_)
      filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT p.ε_pos, hev.filter_mono
        (nhdsWithin_mono 0 Ioo_subset_Ico_self |>.trans' (nhdsWithin_Ioo_eq_nhdsGT p.ε_pos).ge)]
        with t ht _ h
      rw [slope_def_field, hq0, h0, sub_zero, sub_zero]
      exact div_nonneg (hhalf _ h.1) (show 0 < t from ht).le
    · intro hw
      have hu0 : ∀ t ∈ Ici (0 : ℝ), 0 ≤ (u + t • -w) 0 := fun t ht => by
        simpa [h0] using mul_nonpos_of_nonneg_of_nonpos ht hw
      obtain ⟨ε, hε, hb⟩ := exists_segment φ hu (-w) (s := Ici 0) fun t ht i hi => by
        obtain rfl : i = 0 := Fin.ext hi
        exact hu0 t ht
      have hs : ∀ t ∈ Ico 0 ε, u + t • -w ∈ φ.source := fun t ht =>
        hb t ht.1 (by rw [abs_of_nonneg ht.1]; exact ht.2)
      have hε' : (0 : ℝ) ∈ Ico 0 ε := ⟨le_rfl, hε⟩
      obtain ⟨h1, h2⟩ := smooth_segment φ hε' hs
      exact ⟨⟨ε, hε, _, h1, fun t _ => (φ.toFun (u + t • -w)).2, by simp⟩, funext fun a =>
        ((h2 a).mono_of_mem_nhdsWithin (Ico_mem_nhdsGE hε)).derivWithin (uniqueDiffWithinAt_Ici 0)⟩
  rw [IsOutwardVector, mem_manifoldBoundary_iff hM φ hu, htan, hpath, lt_iff_le_and_ne]
  exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨h0, h.2, h.1⟩⟩

/-- **The two notions agree.**  The image of a vector in a parametrization points out of the
manifold in the coordinate space exactly when the vector points out of the half-space. -/
theorem isOutwardVector_iff_isOutward [Finite A] (hM : IsSmoothManifoldWithBoundary M n)
    (φ : HalfSpaceParametrization M n) (x : EuclideanHalfSpace n) (hu : x.1.ofLp ∈ φ.source)
    (h0 : x.1 0 = 0) (w : EuclideanSpace ℝ (Fin n)) :
    IsOutwardVector M n (φ.toFun x.1.ofLp : M) (derivMap φ x.1.ofLp w.ofLp) ↔
      SmoothEulerStructure.IsOutward (𝓡∂ n) x w := by
  have hx : x ∈ (𝓡∂ n).boundary (EuclideanHalfSpace n) := by
    refine ModelWithCorners.isBoundaryPoint_iff.2 ?_
    rw [frontier_range_modelWithCornersEuclideanHalfSpace]
    exact h0.symm
  exact (isOutwardVector_iff hM φ hu h0 w.ofLp).trans
    (isOutward_iff_neg (range_halfSpace n) hx w).1.symm

end SharedLemmasB.OutwardVectors
