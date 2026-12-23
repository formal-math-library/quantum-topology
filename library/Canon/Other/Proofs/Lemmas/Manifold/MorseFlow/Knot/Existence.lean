import Canon.Other.Proofs.Lemmas.Manifold.ImmersionDifferential
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.BranchPush
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Cancellation.Chart
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Knot.AdaptedFunction
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Knot.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Morse.Index
import Mathlib.Analysis.ODE.ExistUnique

/-!
# A flow with one source and one sink through a knot

Every smoothly embedded circle in a connected closed three-manifold is carried by a flow with
linear zeros, one source, one sink and branches to extrema: the two arcs between the points `1`
and `-1` of the circle are orbits from the source to the sink.

The height of the circle has a gradient-like field tangent to it, and the orbits of such a field
through the circle stay in it. Its branches are pushed off the circle, and the extra sources and
sinks are cancelled away from it.

## Main results

* `exists_isGradientLike_tangent`: the field;
* `flow_mem_range_of_tangent`: its orbits through the circle;
* `exists_heegaardFlow_carriesKnot`: the flow.
-/

noncomputable section

open Set Function Filter Real
open scoped Manifold ContDiff Topology

namespace Canon

open MorseDynamics

variable {M : ClosedOrientedManifold 3} {K : Circle → M.carrier}

/-- In a chart in which the knot is the axis, its tangent line is that of the axis. -/
theorem mem_range_differential_iff (hK : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K)
    {φ : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier)
    (hax : ∀ x ∈ φ.source, x ∈ range K ↔ perp (φ x) = 0) {z : Circle} (hz : K z ∈ φ.source)
    (v : TangentSpace (𝓡 3) (K z)) :
    v ∈ range (differential (𝓡 1) (𝓡 3) K z) ↔
      perp (differential (𝓡 3) (𝓡 3) φ (K z) v) = 0 := by
  set A := differential (𝓡 1) (𝓡 3) K z
  set B := differential (𝓡 3) (𝓡 3) φ (K z)
  have hKd : MDifferentiableAt (𝓡 1) (𝓡 3) K z :=
    hK.isImmersion.contMDiff.mdifferentiableAt (by simp)
  have hperp : ∀ u, perp (B (A u)) = 0 := by
    have h0 : perpMap ∘ φ ∘ K =ᶠ[𝓝 z] fun _ => (0 : EuclideanSpace ℝ (Fin 3)) := by
      filter_upwards [hK.isEmbedding.continuous.continuousAt.preimage_mem_nhds
        (φ.open_source.mem_nhds hz)] with w hw
      simpa using (hax _ hw).1 ⟨w, rfl⟩
    have h1 := perpMap.hasMFDerivAt.comp z
      (((contMDiffOn_of_mem_maximalAtlas hφ).contMDiffAt (φ.open_source.mem_nhds hz)
        |>.mdifferentiableAt (by simp)).hasMFDerivAt.comp z hKd.hasMFDerivAt)
    have h2 := hasMFDerivAt_unique h1
      ((hasMFDerivAt_const (0 : EuclideanSpace ℝ (Fin 3)) z).congr_of_eventuallyEq h0)
    intro u
    exact DFunLike.congr_fun h2 u
  refine ⟨fun ⟨u, hu⟩ => hu ▸ hperp u, fun hv => ?_⟩
  have hline : ∀ y : EuclideanSpace ℝ (Fin 3), perp y = 0 → y = y 0 • EuclideanSpace.single 0 1 :=
    fun y hy => by
      have := smul_single_add_perp y
      rw [hy, add_zero] at this
      exact this.symm
  have hA : Injective A :=
    Manifold.injective_mfderiv_of_isImmersionAt (hK.isImmersion.isImmersionAt z) (by simp)
  have hB : Injective B :=
    ((mdifferentiable_chart hφ).mfderiv_bijective hz).1
  set e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  set c := B (A e) 0
  have hc : c ≠ 0 := fun h0 => by
    have h : B (A e) = 0 := (hline _ (hperp e)).trans
      (by rw [show B (A e) 0 = 0 from h0, zero_smul])
    have : e = 0 := hA (hB (h.trans (map_zero B).symm) |>.trans (map_zero A).symm)
    simpa [e] using congrArg (fun w => w 0) this
  refine ⟨(B v 0 / c) • e, hB ?_⟩
  rw [map_smul A, map_smul B, hline _ (hperp e), smul_smul, div_mul_cancel₀ _ hc]
  exact (hline _ hv).symm

/-- The height of a knot has a gradient-like field tangent to the knot. -/
theorem exists_isGradientLike_tangent (hK : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K)
    {f : M.carrier → ℝ} (hf : IsMorseFunction (𝓡 3) f)
    {ψ₀ ψ₁ : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))}
    (hψ₀ : IsMorseChart f (K 1) 0 ψ₀) (hψ₁ : IsMorseChart f (K (-1)) 3 ψ₁)
    (hax₀ : ∀ x ∈ ψ₀.source, x ∈ range K ↔ perp (ψ₀ x) = 0)
    (hax₁ : ∀ x ∈ ψ₁.source, x ∈ range K ↔ perp (ψ₁ x) = 0)
    (hfK : ∀ z, f (K z) = 1 / 2 - (z : ℂ).re / 4)
    (hcrit : ∀ z, IsCriticalPoint (𝓡 3) f (K z) → z = 1 ∨ z = -1)
    (hcharts : ∀ p, IsCriticalPoint (𝓡 3) f p → ∃ i φ, IsMorseChart (n := 3) f p i φ) :
    ∃ X, IsGradientLike f X ∧ ∀ z, X (K z) ∈ range (differential (𝓡 1) (𝓡 3) K z) := by
  set T : (x : M.carrier) → Set (TangentSpace (𝓡 3) x) := fun x =>
    {v | ∀ z, K z = x → v ∈ range (differential (𝓡 1) (𝓡 3) K z)}
  have hclosed := (isCompact_range hK.isEmbedding.continuous).isClosed
  have hT : ∀ x, Convex ℝ (T x) := fun x u hu v hv a b _ _ _ z hz => by
    obtain ⟨p, hp⟩ := hu z hz
    obtain ⟨q, hq⟩ := hv z hz
    refine ⟨a • p + b • q, ?_⟩
    rw [map_add, map_smul, map_smul, hp, hq]
    rfl
  have hend : ∀ {p i} {ψ : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))},
      IsMorseChart f p i ψ → (∀ x ∈ ψ.source, x ∈ range K ↔ perp (ψ x) = 0) →
      (i = 0 ∨ i = 3) → ∀ x ∈ ψ.source, ∀ v, differential (𝓡 3) (𝓡 3) ψ x v =
        WithLp.toLp 2 (fun l => morseSign i l * ψ x l) → v ∈ T x := by
    intro p i ψ hψ hax hi x hx v hv z hz
    subst hz
    refine (mem_range_differential_iff hK hψ.1 hax hx _).2 ?_
    rw [hv]
    have h0 := (hax _ hx).1 ⟨z, rfl⟩
    have h1 := congrArg (fun w => w 1) h0
    have h2 := congrArg (fun w => w 2) h0
    simp [perp] at h1 h2
    ext l
    fin_cases l <;> simp [perp, h1, h2]
  refine (exists_isGradientLike_mem_of_forall_isMorseChart hf T hT
    (fun p hp => ?_) fun x₀ hx₀ => ?_).imp
    fun X hX => ⟨hX.1, fun z => hX.2 (K z) z rfl⟩
  · by_cases hpK : p ∈ range K
    · obtain ⟨z, rfl⟩ := hpK
      rcases hcrit z hp with rfl | rfl
      exacts [⟨0, ψ₀, hψ₀, hend hψ₀ hax₀ (Or.inl rfl)⟩, ⟨3, ψ₁, hψ₁, hend hψ₁ hax₁ (Or.inr rfl)⟩]
    · obtain ⟨i, φ, hφ⟩ := hcharts p hp
      refine ⟨i, _, hφ.restr hclosed.isOpen_compl hpK fun _ _ => rfl, fun x hx v _ z hz => ?_⟩
      rw [φ.restr_source' _ hclosed.isOpen_compl] at hx
      exact absurd ⟨z, hz⟩ hx.2
  · by_cases hxK : x₀ ∈ range K
    swap
    · obtain ⟨W, hW, V, hV, hpos⟩ := exists_local_field_pos hf.1 hx₀
      exact ⟨W ∩ (range K)ᶜ, inter_mem hW (hclosed.isOpen_compl.mem_nhds hxK), V,
        hV.mono inter_subset_left, fun y hy =>
        ⟨hpos y hy.1, fun z hz => absurd ⟨z, hz⟩ hy.2⟩⟩
    obtain ⟨q, rfl⟩ := hxK
    obtain ⟨θ, rfl⟩ : ∃ θ, Circle.exp θ = q := ⟨_, Circle.exp_arg q⟩
    obtain ⟨φ, hφ⟩ := exists_isAxisChart hK (Circle.exp θ)
    have hsin : sin θ ≠ 0 := fun h0 => by
      have him : ((Circle.exp θ : Circle) : ℂ).im = 0 := by
        rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, h0]
      have hz := circle_eq_one_or_eq_neg_one_of_im_eq_zero him
      rcases hz with e | e <;> rw [e] at hx₀
      exacts [hx₀ (hψ₀.isNondegenerateCriticalPoint
          (hf.1.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top))).2.2.1,
        hx₀ (hψ₁.isNondegenerateCriticalPoint
          (hf.1.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top))).2.2.1]
    set u := differential 𝓘(ℝ) (𝓡 1) Circle.exp θ (1 : ℝ)
    have hw : 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f (K (Circle.exp θ))
        (differential (𝓡 1) (𝓡 3) K (Circle.exp θ) (sin θ • u)) := by
      rw [map_smul, map_smul, differential_height_exp hK hf.1 hfK, smul_eq_mul]
      have := mul_self_pos.2 hsin
      linarith
    set v := differential (𝓡 1) (𝓡 3) K (Circle.exp θ) (sin θ • u)
    set B := differential (𝓡 3) (𝓡 3) φ (K (Circle.exp θ))
    obtain ⟨V₁, -, hV₁⟩ := exists_chartField hφ.mem_atlas (v := fun _ => B v) contDiff_const
    have hV₁v : V₁ (K (Circle.exp θ)) = v :=
      ((mdifferentiable_chart hφ.mem_atlas).mfderiv_bijective hφ.mem_source).1
        (hV₁ _ hφ.mem_source).1
    obtain ⟨W, hW, V, hV, hpos⟩ := exists_chartField_pos hf.1 hφ.mem_atlas hφ.mem_source
      (v₀ := B v) (by
        rw [← (hV₁ _ hφ.mem_source).2 f (hf.1.mdifferentiableAt (by simp)), hV₁v]
        exact hw)
    refine ⟨W, hW, V, hV, fun y hy => ⟨(hpos y hy).2.2, fun z hz => ?_⟩⟩
    subst hz
    refine (mem_range_differential_iff hK hφ.mem_atlas hφ.mem_range_iff (hpos _ hy).1 _).2 ?_
    rw [(hpos _ hy).2.1]
    exact (mem_range_differential_iff hK hφ.mem_atlas hφ.mem_range_iff hφ.mem_source _).1
      ⟨_, rfl⟩

/-- The orbits of a smooth field tangent to a knot through its points stay in it. -/
theorem flow_mem_range_of_tangent (hK : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K)
    {X : M.carrier → EuclideanSpace ℝ (Fin 3)} {φ : ℝ → M.carrier → M.carrier}
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M.carrier))
    (hφ : IsFlowOf φ X) (htan : ∀ z, X (K z) ∈ range (differential (𝓡 1) (𝓡 3) K z))
    (t : ℝ) (z : Circle) : φ t (K z) ∈ range K := by
  set A := {t | φ t (K z) ∈ range K}
  have hcont : Continuous fun t => φ t (K z) :=
    hφ.continuous.comp (continuous_id.prodMk continuous_const)
  have hAc : IsClosed A := (isCompact_range hK.isEmbedding.continuous).isClosed.preimage hcont
  suffices hAo : IsOpen A by
    have h : A = univ := IsClopen.eq_univ ⟨hAc, hAo⟩ ⟨0, z, (hφ.map_zero _).symm⟩
    show t ∈ A
    rw [h]
    exact mem_univ t
  refine isOpen_iff_mem_nhds.2 fun t₀ ⟨w, hw⟩ => ?_
  obtain ⟨e, he⟩ := exists_isAxisChart hK w
  set ax : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => s • EuclideanSpace.single 0 1
  set g : ℝ → ℝ := fun s => chartVelocity e X (ax s) 0
  have hax0 : ax 0 ∈ e.target := by
    rw [show ax 0 = 0 from zero_smul ℝ _, ← he.map_center]
    exact e.map_source he.mem_source
  have hg : ContDiffAt ℝ 1 g 0 := by
    have h := ((contDiffOn_chartVelocity he.mem_atlas hX).contDiffAt
      (e.open_target.mem_nhds hax0)).comp (0 : ℝ)
      (show ContDiffAt ℝ ∞ ax 0 by fun_prop)
    exact ((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contDiffAt.comp
      (0 : ℝ) h).of_le (WithTop.coe_le_coe.2 le_top)
  obtain ⟨c, hc0, δ, hδ, hcδ⟩ :=
    ContDiffAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ hg 0
  have hc : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt c (g (c s)) s :=
    Filter.mem_of_superset (Ioo_mem_nhds (by linarith) (by linarith)) hcδ
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt c (g (c s)) s ∧ ax (c s) ∈ e.target := by
    refine hc.and ?_
    have hcc : ContinuousAt c 0 := hc.self_of_nhds.continuousAt
    exact (((show Continuous ax by fun_prop).continuousAt).comp hcc).preimage_mem_nhds
      (e.open_target.mem_nhds (show ax (c 0) ∈ e.target by rw [hc0]; exact hax0))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hI : ∀ s ∈ Ioo (-ε) ε, HasDerivAt c (g (c s)) s ∧ ax (c s) ∈ e.target := fun s hs =>
    hball (by rw [dist_zero_right, Real.norm_eq_abs, abs_lt]; exact hs)
  have hperp : ∀ s, perp (ax s) = 0 := fun s => by
    ext l
    fin_cases l <;> simp [ax, perp]
  have hint : IsMIntegralCurveOn (I := 𝓡 3) (fun s => e.symm (ax (c s))) (fun x => X x)
      (Ioo (-ε) ε) := by
    refine isMIntegralCurveOn_symm_comp he.mem_atlas (W := chartVelocity e X)
      (fun s hs => (hI s hs).2) (fun s _ => rfl) fun s hs => ?_
    obtain ⟨v, hv⟩ := (he.mem_range_iff _ (e.map_target (hI s hs).2)).2 (by
      rw [e.right_inv (hI s hs).2, hperp])
    have hp : perp (chartVelocity e X (ax (c s))) = 0 := by
      rw [chartVelocity, ← hv]
      exact (mem_range_differential_iff hK he.mem_atlas he.mem_range_iff
        (by rw [hv]; exact e.map_target (hI s hs).2) _).1 (htan v)
    have hd := ((hI s hs).1.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))
    refine (hd.congr_deriv ?_).hasDerivWithinAt
    have := smul_single_add_perp (chartVelocity e X (ax (c s)))
    rwa [hp, add_zero] at this
  have hcur : IsMIntegralCurveOn (I := 𝓡 3) (fun s => φ (s + t₀) (K z)) (fun x => X x)
      (Ioo (-ε) ε) := by
    simpa [hφ.map_add] using
      (hφ.isIntegralCurve (φ t₀ (K z))).isMIntegralCurveOn (Ioo (-ε) ε)
  have heq := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (I := 𝓡 3) (t₀ := 0)
    ⟨neg_lt_zero.2 hε, hε⟩ (hX.of_le (by simp)) hint hcur (by
      rw [hc0, zero_add, show ax 0 = 0 from zero_smul ℝ _, ← he.map_center,
        e.left_inv he.mem_source, hw])
  have hsub : ∀ s, |s - t₀| < ε → s ∈ A := fun s hs => by
    have hmem : s - t₀ ∈ Ioo (-ε) ε := abs_lt.1 hs
    have := heq hmem
    simp only [sub_add_cancel] at this
    show φ s (K z) ∈ range K
    rw [← this]
    refine (he.mem_range_iff _ (e.map_target (hI _ hmem).2)).2 ?_
    rw [e.right_inv (hI _ hmem).2, hperp]
  exact Metric.mem_nhds_iff.2 ⟨ε, hε, fun s hs => hsub s (by rwa [Metric.mem_ball, dist_eq] at hs)⟩

/-- A point of the circle with real part at least one is `1`. -/
private theorem circle_eq_one_of_one_le_re {z : Circle} (h : 1 ≤ (z : ℂ).re) : z = 1 := by
  have hz : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
    rw [← Complex.normSq_apply, Circle.normSq_coe]
  have hre : (z : ℂ).re = 1 := by nlinarith
  have him : (z : ℂ).im = 0 := by nlinarith
  exact Circle.ext (Complex.ext (by simpa using hre) (by simpa using him))

/-- Every knot is carried by a flow with linear zeros and branches to extrema. -/
theorem exists_linearZeroFlow_carriesKnot (hK : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K) :
    ∃ H : LinearZeroFlow M, H.HasBranchesToExtrema ∧ H.CarriesKnot K := by
  obtain ⟨f, ψ₀, ψ₁, hf, hψ₀, hψ₁, hax₀, hax₁, hfK, hcrit, hcharts⟩ :=
    exists_isMorseFunction_adapted hK
  obtain ⟨X, hX, htan⟩ :=
    exists_isGradientLike_tangent hK hf hψ₀ hψ₁ hax₀ hax₁ hfK hcrit hcharts
  have hC2 : ∀ p, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) 2 f p := fun p =>
    hf.1.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
  have hc₀ : IsCriticalPoint (𝓡 3) f (K 1) :=
    (hψ₀.isNondegenerateCriticalPoint (hC2 _)).2.2.1
  have hc₁ : IsCriticalPoint (𝓡 3) f (K (-1)) :=
    (hψ₁.isNondegenerateCriticalPoint (hC2 _)).2.2.1
  have hz₀ : ∀ {Z}, IsGradientLike f Z → IsLinearZero Z (K 1) 0 := fun hZ =>
    hZ.isLinearZero_of_hasMorseIndex hc₀ ⟨Nat.zero_le _, ψ₀, hψ₀⟩
  have hz₁ : ∀ {Z}, IsGradientLike f Z → IsLinearZero Z (K (-1)) 3 := fun hZ =>
    hZ.isLinearZero_of_hasMorseIndex hc₁ ⟨le_rfl, ψ₁, hψ₁⟩
  have hno : ∀ x ∈ range K, ¬IsLinearZero X x 1 ∧ ¬IsLinearZero X x 2 := by
    rintro x ⟨z, rfl⟩
    by_cases hc : IsCriticalPoint (𝓡 3) f (K z)
    swap
    · exact ⟨fun h => hc (hX.isCriticalPoint_of_field_eq_zero h.field_eq_zero),
        fun h => hc (hX.isCriticalPoint_of_field_eq_zero h.field_eq_zero)⟩
    rcases hcrit z hc with rfl | rfl
    · exact ⟨fun h => absurd ((hz₀ hX).unique h) (by omega),
        fun h => absurd ((hz₀ hX).unique h) (by omega)⟩
    · exact ⟨fun h => absurd ((hz₁ hX).unique h) (by omega),
        fun h => absurd ((hz₁ hX).unique h) (by omega)⟩
  obtain ⟨X', φ', h', hφ', hXK, -, hB⟩ := hX.exists_branches_to_extrema hf
    (K₀ := range K) (isCompact_range hK.isEmbedding.continuous).isClosed hno
  have hmem : ∀ t z, φ' t (K z) ∈ range K := flow_mem_range_of_tangent hK h'.1 hφ' fun z => by
    rw [hXK ⟨z, rfl⟩]
    exact htan z
  have hend : ∀ {z : Circle} {l : Filter ℝ} [l.NeBot] {p : M.carrier},
      IsCriticalPoint (𝓡 3) f p → Tendsto (fun t => φ' t (K z)) l (𝓝 p) →
      p = K 1 ∨ p = K (-1) := fun {z l _ p} hp hlim => by
    obtain ⟨w, rfl⟩ := (isCompact_range hK.isEmbedding.continuous).isClosed.mem_of_tendsto hlim
      (Eventually.of_forall fun t => hmem t z)
    exact (hcrit w hp).imp (congrArg K) (congrArg K)
  have hval : ∀ {z : Circle} {l : Filter ℝ} {p : M.carrier},
      Tendsto (fun t => φ' t (K z)) l (𝓝 p) → Tendsto (fun t => f (φ' t (K z))) l (𝓝 (f p)) :=
    fun hlim => (hf.1.continuous.tendsto _).comp hlim
  have hmono : ∀ z : Circle, Monotone fun t => f (φ' t (K z)) := fun z =>
    h'.monotone_height hφ' hf.1 (K z)
  refine ⟨h'.linearZeroFlow hf hφ', hB, hK.isEmbedding.continuous, hK.isEmbedding.injective,
    (h'.mem_linearZeroFlow_zeros hf hφ').2 (hz₀ h'),
    (h'.mem_linearZeroFlow_zeros hf hφ').2 (hz₁ h'), hmem, fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨p, hp, hlim⟩ := h'.exists_tendsto_atBot hφ' hf (K z)
    rcases hend hp hlim with rfl | rfl
    · exact hlim
    · have hle := (hmono z).le_of_tendsto (hval hlim) 0
      simp only [hφ'.map_zero, hfK, Circle.coe_neg, Circle.coe_one, Complex.neg_re,
        Complex.one_re] at hle
      have h1 : 1 ≤ ((-z : Circle) : ℂ).re := by
        simp only [Circle.coe_neg, Complex.neg_re]
        linarith
      exact absurd (by rw [← circle_eq_one_of_one_le_re h1, neg_neg]) hz
  · obtain ⟨p, hp, hlim⟩ := h'.exists_tendsto_atTop hφ' hf (K z)
    rcases hend hp hlim with rfl | rfl
    · have hle := (hmono z).ge_of_tendsto (hval hlim) 0
      simp only [hφ'.map_zero, hfK, Circle.coe_one, Complex.one_re] at hle
      exact absurd (circle_eq_one_of_one_le_re (by linarith)) hz
    · exact hlim

/-- Every knot in a connected closed three-manifold is carried by a flow with one source and one
sink and branches to extrema. -/
theorem exists_heegaardFlow_carriesKnot (M : ClosedOrientedManifold 3) [ConnectedSpace M.carrier]
    {K : Circle → M.carrier} (hK : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K) :
    ∃ H : HeegaardFlow M, H.toLinearZeroFlow.CarriesKnot K := by
  obtain ⟨H, hH, hHK⟩ := exists_linearZeroFlow_carriesKnot hK
  exact exists_heegaardFlow_carriesKnot_of_linearZeroFlow H hH hHK

end Canon

end
