/-
The periods of closed one-forms on a closed oriented surface along dual loops.
-/
import Canon.TopologicalTheories.ConformalBlocks.Periods
import Canon.Lemmas.AlgebraicTopology.CapPush
import Canon.Lemmas.Bordism.PoincareDualityMap
import Canon.Lemmas.Covering.TransportPatch
import Canon.Lemmas.Gauge.PeriodCup
import Canon.Lemmas.Manifold.MFDerivZero
import Canon.Lemmas.SingularHomology.ChainHom
import Canon.Lemmas.SingularHomology.ChainSupport

/-!
# Periods of closed one-forms

A complex one-form of a closed oriented surface is closed when it is the differential of a smooth
function near every point.  The increments of these functions patch to a transport along paths,
the periods of the form.  Their values on the edges of singular simplices are a cocycle, so the
period along a smooth loop depends only on the homology class of the loop, and the period along a
loop dual to a class of the first cohomology is linear in the class.

## Main definitions

* `FarTopology.ConformalBlocks.IsClosedField`: closed one-forms.
* `FarTopology.ConformalBlocks.IsClosedField.periods`: their periods along paths.
* `FarTopology.ConformalBlocks.IsClosedField.periodMap`: their periods on the dual classes.

## Main results

* `FarTopology.ConformalBlocks.IsClosedField.pathIntegral_eq_periodMap`: the integral along a
  dual loop is the period of the class.
-/

open AlgebraicTopology BordismB Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarTopology.ConformalBlocks

section Fields

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]

/-- The function `f` is a smooth primitive of the one-form `θ` on the open set `U`. -/
structure IsPrimitiveOn (θ : CovectorField X) (U : Set X) (f : X → ℂ) : Prop where
  /-- The set is open. -/
  isOpen : IsOpen U
  /-- The primitive is smooth. -/
  smooth : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ f U
  /-- The form is the differential of the primitive. -/
  eq_differential : ∀ y ∈ U, θ y = coordinateDifferential f y

/-- The one-form `θ` is closed: near every point it has a smooth primitive. -/
def IsClosedField (θ : CovectorField X) : Prop :=
  ∀ x, ∃ U f, x ∈ U ∧ IsPrimitiveOn θ U f

namespace IsPrimitiveOn

variable {θ θ' : CovectorField X} {U V : Set X} {f g : X → ℂ}

/-- A primitive is differentiable at the points of its set. -/
theorem mdifferentiableAt (h : IsPrimitiveOn θ U f) {y : X} (hy : y ∈ U) :
    MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) f y :=
  (h.smooth.contMDiffAt (h.isOpen.mem_nhds hy)).mdifferentiableAt (by simp)

/-- A primitive restricts to smaller open sets. -/
theorem mono (h : IsPrimitiveOn θ U f) (hV : IsOpen V) (hVU : V ⊆ U) : IsPrimitiveOn θ V f :=
  ⟨hV, h.smooth.mono hVU, fun y hy => h.eq_differential y (hVU hy)⟩

/-- Two primitives differ by a locally constant function. -/
theorem eventually_sub [IsManifold (𝓡 2) ∞ X] (h : IsPrimitiveOn θ U f) (h' : IsPrimitiveOn θ V g)
    {x : X} (hx : x ∈ U ∩ V) : ∀ᶠ y in 𝓝 x, g y - f y = g x - f x := by
  refine Manifold.eventually_eq_of_mfderiv_eq_zero (I := 𝓡 2) (h.isOpen.inter h'.isOpen)
    (s := fun y => g y - f y)
    (fun y hy => (h'.mdifferentiableAt hy.2).sub (h.mdifferentiableAt hy.1)) (fun y hy => ?_) hx
  refine ((h'.mdifferentiableAt hy.2).hasMFDerivAt.sub
    (h.mdifferentiableAt hy.1).hasMFDerivAt).mfderiv.trans (sub_eq_zero.2 ?_)
  exact (h'.eq_differential y hy.2).symm.trans (h.eq_differential y hy.1)

/-- The sum of two primitives is a primitive of the sum. -/
theorem add (h : IsPrimitiveOn θ U f) (h' : IsPrimitiveOn θ' U g) :
    IsPrimitiveOn (θ + θ') U (f + g) := by
  refine ⟨h.isOpen, h.smooth.add h'.smooth, fun y hy => ?_⟩
  refine Eq.trans ?_
    ((h.mdifferentiableAt hy).hasMFDerivAt.add (h'.mdifferentiableAt hy).hasMFDerivAt).mfderiv.symm
  exact congrArg₂ (· + ·) (h.eq_differential y hy) (h'.eq_differential y hy)

/-- A multiple of a primitive is a primitive of the multiple. -/
theorem smul (h : IsPrimitiveOn θ U f) (c : ℂ) : IsPrimitiveOn (c • θ) U fun y => c * f y := by
  let L : ℂ →L[ℝ] ℂ := c • ContinuousLinearMap.id ℝ ℂ
  refine ⟨h.isOpen, L.contMDiff.comp_contMDiffOn h.smooth, fun y hy => ?_⟩
  refine ContinuousLinearMap.ext fun v => ?_
  have e := mfderiv_comp_apply y (g := L) (f := f) L.differentiableAt.mdifferentiableAt
    (h.mdifferentiableAt hy) v
  rw [mfderiv_eq_fderiv, L.fderiv] at e
  refine Eq.trans ?_ e.symm
  exact congrArg (fun φ : TangentSpace (𝓡 2) y →L[ℝ] ℂ => c * φ v) (h.eq_differential y hy)

/-- The conjugate of a primitive is a primitive of the conjugate form. -/
theorem conj (h : IsPrimitiveOn θ U f) :
    IsPrimitiveOn (fun x => Complex.conjCLE.toContinuousLinearMap.comp (θ x)) U
      fun y => (starRingEnd ℂ) (f y) := by
  let L : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  refine ⟨h.isOpen, L.contMDiff.comp_contMDiffOn h.smooth, fun y hy => ?_⟩
  refine ContinuousLinearMap.ext fun v => ?_
  have e := mfderiv_comp_apply y (g := L) (f := f) L.differentiableAt.mdifferentiableAt
    (h.mdifferentiableAt hy) v
  rw [mfderiv_eq_fderiv, L.fderiv] at e
  refine Eq.trans ?_ e.symm
  exact congrArg (fun φ : TangentSpace (𝓡 2) y →L[ℝ] ℂ => L (φ v)) (h.eq_differential y hy)

end IsPrimitiveOn

namespace IsClosedField

variable {θ θ' : CovectorField X}

/-- The zero form is closed. -/
theorem zero : IsClosedField (0 : CovectorField X) := fun x =>
  ⟨univ, fun _ => 0, mem_univ x, isOpen_univ, contMDiffOn_const, fun _ _ => mfderiv_const.symm⟩

/-- A sum of closed forms is closed. -/
theorem add (h : IsClosedField θ) (h' : IsClosedField θ') : IsClosedField (θ + θ') := fun x => by
  obtain ⟨U, f, hxU, hf⟩ := h x
  obtain ⟨V, g, hxV, hg⟩ := h' x
  exact ⟨U ∩ V, f + g, ⟨hxU, hxV⟩, (hf.mono (hf.isOpen.inter hg.isOpen) inter_subset_left).add
    (hg.mono (hf.isOpen.inter hg.isOpen) inter_subset_right)⟩

/-- A multiple of a closed form is closed. -/
theorem smul (h : IsClosedField θ) (c : ℂ) : IsClosedField (c • θ) := fun x => by
  obtain ⟨U, f, hxU, hf⟩ := h x
  exact ⟨U, _, hxU, hf.smul c⟩

/-- The conjugate of a closed form is closed. -/
theorem conj (h : IsClosedField θ) :
    IsClosedField fun x => Complex.conjCLE.toContinuousLinearMap.comp (θ x) := fun x => by
  obtain ⟨U, f, hxU, hf⟩ := h x
  exact ⟨U, _, hxU, hf.conj⟩

/-- The increments of the primitives of a closed form on a compact surface are the values of a
transport along paths. -/
theorem exists_periods [IsManifold (𝓡 2) ∞ X] [CompactSpace X] (h : IsClosedField θ) :
    ∃ τ : PathTransport X (Multiplicative ℂ), ∀ ⦃U : Set X⦄ ⦃f : X → ℂ⦄,
      IsPrimitiveOn θ U f → τ.IsPotentialOn U fun y => Multiplicative.ofAdd (f y) := by
  choose U f hxU hf using h
  have hc : ∀ (i : X) {V : Set X} {g : X → ℂ}, IsPrimitiveOn θ V g → ∀ x ∈ U i ∩ V,
      ∀ᶠ y in 𝓝 x, Multiplicative.ofAdd (g y) * (Multiplicative.ofAdd (f i y))⁻¹ =
        Multiplicative.ofAdd (g x) * (Multiplicative.ofAdd (f i x))⁻¹ := fun i V g hg x hx => by
    filter_upwards [(hf i).eventually_sub hg hx] with y hy
    simpa only [← ofAdd_neg, ← ofAdd_add, ← sub_eq_add_neg] using congrArg _ hy
  obtain ⟨τ, hτ⟩ := PathTransport.exists_forall_isPotentialOn U (fun i => (hf i).isOpen)
    (fun x => ⟨x, hxU x⟩) (fun i y => Multiplicative.ofAdd (f i y))
    fun i j x hx => hc i (hf j) x hx
  exact ⟨τ, fun V g hg => PathTransport.isPotentialOn_of_cover (fun i => (hf i).isOpen)
    (fun x => ⟨x, hxU x⟩) hτ hg.isOpen
    fun i x hx => (hc i hg x ⟨hx.2, hx.1⟩).filter_mono nhdsWithin_le_nhds⟩

variable [IsManifold (𝓡 2) ∞ X] [CompactSpace X] (h : IsClosedField θ)

/-- The periods of a closed form along paths. -/
def periods : PathTransport X (Multiplicative ℂ) :=
  h.exists_periods.choose

/-- On a set with a primitive the periods are its increments. -/
theorem isPotentialOn_periods {U : Set X} {f : X → ℂ} (hf : IsPrimitiveOn θ U f) :
    h.periods.IsPotentialOn U fun y => Multiplicative.ofAdd (f y) :=
  h.exists_periods.choose_spec hf

/-- A transport with the increments of primitives near every point is the transport of the
periods. -/
theorem periods_eq {τ : PathTransport X (Multiplicative ℂ)}
    (hτ : ∀ x, ∃ U f, x ∈ U ∧ IsPrimitiveOn θ U f ∧
      τ.IsPotentialOn U fun y => Multiplicative.ofAdd (f y)) : h.periods = τ := by
  choose U f hxU hf hp using hτ
  exact PathTransport.eq_of_forall_isPotentialOn (fun i => (hf i).isOpen)
    (fun x => ⟨x, hxU x⟩) (fun i => h.isPotentialOn_periods (hf i)) hp

/-- The period of a path inside a set with a primitive. -/
theorem toAdd_periods_eq_sub {U : Set X} {f : X → ℂ} (hf : IsPrimitiveOn θ U f) {a b : X}
    (p : Path a b) (hp : ∀ t, p t ∈ U) : (h.periods.toFun p).toAdd = f b - f a := by
  rw [h.isPotentialOn_periods hf p hp]
  exact neg_add_eq_sub _ _

/-- The periods of a sum are the sums of the periods. -/
theorem toAdd_periods_add (h' : IsClosedField θ') {a b : X} (p : Path a b) :
    ((h.add h').periods.toFun p).toAdd =
      (h.periods.toFun p).toAdd + (h'.periods.toFun p).toAdd := by
  let τ : PathTransport X (Multiplicative ℂ) :=
    { toFun := fun q => h.periods.toFun q * h'.periods.toFun q
      map_trans := fun q q' => by rw [h.periods.map_trans, h'.periods.map_trans, mul_mul_mul_comm]
      map_homotopic := fun hq => by rw [h.periods.map_homotopic hq, h'.periods.map_homotopic hq] }
  have key : (h.add h').periods = τ := (h.add h').periods_eq fun x => by
    obtain ⟨U, f, hxU, hf⟩ := h x
    obtain ⟨V, g, hxV, hg⟩ := h' x
    have hU := hf.mono (hf.isOpen.inter hg.isOpen) inter_subset_left
    have hV := hg.mono (hf.isOpen.inter hg.isOpen) inter_subset_right
    refine ⟨U ∩ V, f + g, ⟨hxU, hxV⟩, hU.add hV, fun c d q hq => ?_⟩
    change h.periods.toFun q * h'.periods.toFun q = _
    rw [h.isPotentialOn_periods hU q hq, h'.isPotentialOn_periods hV q hq]
    simp only [Pi.add_apply, ofAdd_add, mul_inv_rev]
    ac_rfl
  rw [key]
  rfl

/-- The periods of a multiple are the multiples of the periods. -/
theorem toAdd_periods_smul (c : ℂ) {a b : X} (p : Path a b) :
    ((h.smul c).periods.toFun p).toAdd = c * (h.periods.toFun p).toAdd := by
  have key : (h.smul c).periods = h.periods.map (AddMonoidHom.mulLeft c).toMultiplicative :=
    (h.smul c).periods_eq fun x => by
      obtain ⟨U, f, hxU, hf⟩ := h x
      refine ⟨U, _, hxU, hf.smul c, fun d e q hq => ?_⟩
      change (AddMonoidHom.mulLeft c).toMultiplicative (h.periods.toFun q) = _
      rw [h.isPotentialOn_periods hf q hq, map_mul, map_inv]
      rfl
  rw [key]
  rfl

/-- The periods of the conjugate form are the conjugates of the periods. -/
theorem toAdd_periods_conj {a b : X} (p : Path a b) :
    (h.conj.periods.toFun p).toAdd = (starRingEnd ℂ) (h.periods.toFun p).toAdd := by
  let φ : Multiplicative ℂ →* Multiplicative ℂ :=
    AddMonoidHom.toMultiplicative (starRingEnd ℂ).toAddMonoidHom
  have key : h.conj.periods = h.periods.map φ :=
    h.conj.periods_eq fun x => by
      obtain ⟨U, f, hxU, hf⟩ := h x
      refine ⟨U, _, hxU, hf.conj, fun d e q hq => ?_⟩
      change φ (h.periods.toFun q) = _
      rw [h.isPotentialOn_periods hf q hq, map_mul, map_inv]
      rfl
  rw [key]
  rfl

open SingularSimplex in
/-- The period cochain of a closed form: the periods along the singular one-simplices. -/
def periodCocycle : singularCocyclesB ℤ X ℂ 1 :=
  ⟨fun σ => (h.periods.edgeValue σ 0 1).toAdd, mem_singularCocycles_iff.2 <| funext fun σ => by
    rw [singularCoboundary_apply_eq_sum, Fin.sum_univ_three]
    simp only [PathTransport.edgeValue_δ, Pi.zero_apply]
    simp [Fin.succAbove, ← h.periods.edgeValue_mul σ 0 1 2]⟩

/-- The value of the period cochain on the simplex of a path is the period of the path. -/
theorem periodCocycle_pathSimplex {a b : X} (p : Path a b) :
    (h.periodCocycle : singularCochain X ℂ 1) (Hurewicz.pathSimplex p) =
      (h.periods.toFun p).toAdd := by
  refine congrArg Multiplicative.toAdd (h.periods.toFun_congr _ _ fun t => ?_)
  change SingularSimplex.toMap (Hurewicz.pathSimplex p) (SingularSimplex.stdVertexPath 0 1 t) = _
  rw [Hurewicz.pathSimplex_eq_ofPath, SingularSimplex.toMap_ofPath]
  refine congrArg p (Subtype.ext ?_)
  have e : (![0, 1] : Fin 2 → Fin 2) = id := funext fun i => by fin_cases i <;> rfl
  change (stdSimplex.map ![0, 1] (stdSimplexHomeomorphUnitInterval.symm t)).1 1 = _
  rw [e, stdSimplex.map_id_apply]
  exact congrArg Subtype.val (stdSimplexHomeomorphUnitInterval.apply_symm_apply t)

/-- **The integral along a smooth path is its period.** -/
theorem pathIntegral_eq_periods {γ : ℝ → X} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ) :
    pathIntegral θ γ =
      (h.periods.toFun (Manifold.segmentImage hγ.continuous 0 1)).toAdd := by
  set F : ℝ → ℂ := fun t => (h.periods.toFun (Manifold.segmentImage hγ.continuous 0 t)).toAdd
  have hloc : ∀ t₀, ∃ U f, IsPrimitiveOn θ U f ∧ γ t₀ ∈ U ∧
      ∀ᶠ t in 𝓝 t₀, F t = F t₀ + (f (γ t) - f (γ t₀)) := by
    intro t₀
    obtain ⟨U, f, hxU, hf⟩ := h (γ t₀)
    refine ⟨U, f, hf, hxU, ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hf.isOpen.preimage hγ.continuous) t₀ hxU
    filter_upwards [Metric.ball_mem_nhds t₀ hε] with t ht
    rw [← h.toAdd_periods_eq_sub hf (Manifold.segmentImage hγ.continuous t₀ t) fun s =>
      hball (((convex_ball t₀ ε).segment_subset (Metric.mem_ball_self hε) ht)
        (by rw [← Path.range_segment]; exact mem_range_self s))]
    exact congrArg Multiplicative.toAdd ((h.periods.map_homotopic
      (Manifold.segmentImage_trans_homotopic hγ.continuous 0 t₀ t)).symm.trans
        (h.periods.map_trans _ _))
  have hd : ∀ t, HasDerivAt F (θ (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t 1)) t := by
    intro t₀
    obtain ⟨U, f, hf, hxU, hev⟩ := hloc t₀
    have hγd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) γ t₀ := hγ.mdifferentiableAt (by simp)
    have hfd : DifferentiableAt ℝ (f ∘ γ) t₀ :=
      mdifferentiableAt_iff_differentiableAt.1 ((hf.mdifferentiableAt hxU).comp t₀ hγd)
    have e := mfderiv_comp_apply t₀ (g := f) (hf.mdifferentiableAt hxU) hγd (1 : ℝ)
    rw [mfderiv_eq_fderiv] at e
    have e' : deriv (f ∘ γ) t₀ = θ (γ t₀) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t₀ 1) := by
      rw [← fderiv_apply_one_eq_deriv, hf.eq_differential _ hxU]
      exact e
    rw [← e']
    exact (((hfd.hasDerivAt.sub_const (f (γ t₀))).const_add (F t₀))).congr_of_eventuallyEq hev
  have hF : ContDiff ℝ ∞ F := contDiff_iff_contDiffAt.2 fun t₀ => by
    obtain ⟨U, f, hf, hxU, hev⟩ := hloc t₀
    have hfs : ContDiffAt ℝ ∞ (f ∘ γ) t₀ :=
      ((hf.smooth.contMDiffAt (hf.isOpen.mem_nhds hxU)).comp t₀ (hγ t₀)).contDiffAt
    exact (contDiffAt_const.add (hfs.sub contDiffAt_const)).congr_of_eventuallyEq hev
  have hint : Continuous fun t => θ (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t 1) :=
    (hF.continuous_deriv (by simp)).congr fun t => (hd t).deriv
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hint.intervalIntegrable 0 1)).trans ?_
  have h0 : F 0 = 0 := by
    have e := h.periods.toFun_congr (Manifold.segmentImage hγ.continuous 0 0)
      (Path.refl (γ 0)) fun t => by simp [Manifold.segmentImage]
    exact congrArg Multiplicative.toAdd (e.trans (h.periods.map_refl _))
  rw [h0, sub_zero]

end IsClosedField

end Fields

section Dual

variable {S : ClosedOrientedManifold 2} {θ θ' : CovectorField S.carrier}

/-- The periods of a closed form on the classes of the first cohomology: the values of the period
cochain on the Poincaré dual classes. -/
def IsClosedField.periodMap (h : IsClosedField θ) :
    singularCohomologyB ℤ S.carrier ℤ 1 →ₗ[ℤ] ℂ :=
  (singularCohomologyB.kronecker ℤ S.carrier ℂ 1 (Submodule.Quotient.mk h.periodCocycle)).comp
    (S.poincareDualMap (q := 1) (p := 1))

/-- The value of the periods on a class is a value of the period cochain on a cycle. -/
theorem IsClosedField.periodMap_apply (h : IsClosedField θ)
    {a : singularCohomologyB ℤ S.carrier ℤ 1} {z : singularChain S.carrier 1}
    (hz : singularChainBoundary S.carrier 1 z = 0)
    (ha : S.IsPoincareDual (q := 1) (p := 1) a (cycleClass ℤ (singularChainComplexB ℤ S.carrier) 1
      ((singularChainLinearEquivFinsupp ℤ S.carrier 1).symm z))) :
    h.periodMap a = Finsupp.linearCombination ℤ (h.periodCocycle : singularCochain S.carrier ℂ 1)
      z := by
  rw [periodMap, LinearMap.comp_apply,
    (ClosedOrientedManifold.isPoincareDual_poincareDualMap a).eq ha,
    kronecker_mk_cycleClass_symm _ z hz]

/-- Every class is dual to a cycle. -/
theorem exists_isPoincareDual_cycleClass (a : singularCohomologyB ℤ S.carrier ℤ 1) :
    ∃ z : singularChain S.carrier 1, singularChainBoundary S.carrier 1 z = 0 ∧
      S.IsPoincareDual (q := 1) (p := 1) a (cycleClass ℤ (singularChainComplexB ℤ S.carrier) 1
        ((singularChainLinearEquivFinsupp ℤ S.carrier 1).symm z)) := by
  obtain ⟨α, rfl⟩ := singularCohomologyB.exists_mk_eq a
  obtain ⟨μ⟩ := FundamentalCycle.nonempty S
  exact ⟨_, ClosedOrientedManifold.singularChainBoundary_capChain_cocycle (q := 1) α
    μ.isFundamentalCycle,
    (ClosedOrientedManifold.isPoincareDual_mk_iff α μ.isFundamentalCycle).2 rfl⟩

/-- The periods of a sum are the sums of the periods. -/
theorem IsClosedField.periodMap_add (h : IsClosedField θ) (h' : IsClosedField θ')
    (a : singularCohomologyB ℤ S.carrier ℤ 1) :
    (h.add h').periodMap a = h.periodMap a + h'.periodMap a := by
  obtain ⟨z, hz, ha⟩ := exists_isPoincareDual_cycleClass a
  rw [periodMap_apply _ hz ha, periodMap_apply _ hz ha, periodMap_apply _ hz ha,
    ← linearCombination_add_fun]
  exact congrArg (fun c => Finsupp.linearCombination ℤ c z)
    (funext fun σ => h.toAdd_periods_add h' _)

/-- The periods of a multiple are the multiples of the periods. -/
theorem IsClosedField.periodMap_smul (h : IsClosedField θ) (c : ℂ)
    (a : singularCohomologyB ℤ S.carrier ℤ 1) :
    (h.smul c).periodMap a = c * h.periodMap a := by
  obtain ⟨z, hz, ha⟩ := exists_isPoincareDual_cycleClass a
  rw [periodMap_apply _ hz ha, periodMap_apply _ hz ha, Finsupp.linearCombination_apply,
    Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [mul_smul_comm]
  exact congrArg _ (h.toAdd_periods_smul c _)

/-- The periods of the conjugate form are the conjugates of the periods. -/
theorem IsClosedField.periodMap_conj (h : IsClosedField θ)
    (a : singularCohomologyB ℤ S.carrier ℤ 1) :
    h.conj.periodMap a = (starRingEnd ℂ) (h.periodMap a) := by
  obtain ⟨z, hz, ha⟩ := exists_isPoincareDual_cycleClass a
  rw [periodMap_apply _ hz ha, periodMap_apply _ hz ha, Finsupp.linearCombination_apply,
    Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_zsmul]
  exact congrArg _ (h.toAdd_periods_conj _)

/-- The class of a smooth loop of period one is the class of the simplex of its first turn. -/
theorem loopHomologyClass_eq_cycleClass {γ : ℝ → S.carrier} (hγ : Continuous γ)
    (hper : Function.Periodic γ 1) :
    singularChainBoundary S.carrier 1 (Finsupp.single (Hurewicz.pathSimplex
        (Manifold.segmentImage hγ 0 1)) 1) = 0 ∧
      loopHomologyClass S ⟨γ, hγ⟩ = cycleClass ℤ (singularChainComplexB ℤ S.carrier) 1
        ((singularChainLinearEquivFinsupp ℤ S.carrier 1).symm
          (Finsupp.single (Hurewicz.pathSimplex (Manifold.segmentImage hγ 0 1)) 1)) := by
  constructor
  · rw [singularChainBoundary_single_succ, Fin.sum_univ_two, Hurewicz.δ_zero_pathSimplex,
      Hurewicz.δ_one_pathSimplex, show γ 1 = γ 0 by simpa using hper 0]
    simp
  · refine congrArg (cycleClass ℤ (singularChainComplexB ℤ S.carrier) 1)
      ((LinearEquiv.eq_symm_apply _).2
        ((singularChainLinearEquivFinsupp_ofSimplex _ _ _).trans ?_))
    refine congrArg (fun σ => Finsupp.single σ (1 : ℤ)) (congrArg _ (ContinuousMap.ext fun s => ?_))
    refine congrArg γ ?_
    simp [simplexParameter, AffineMap.lineMap_apply_module]

/-- **The integral along a dual loop**: the integral of a closed form along a loop dual to the
class `a` is its period on `a`. -/
theorem IsClosedField.pathIntegral_eq_periodMap (h : IsClosedField θ)
    {a : singularCohomologyB ℤ S.carrier ℤ 1} {γ : ℝ → S.carrier} (hγ : IsDualLoop S a γ) :
    pathIntegral θ γ = h.periodMap a := by
  obtain ⟨hs, hper, hc, hd⟩ := hγ
  obtain ⟨hz, hcl⟩ := loopHomologyClass_eq_cycleClass hc hper
  rw [h.periodMap_apply hz (hcl ▸ hd), h.pathIntegral_eq_periods hs,
    Finsupp.linearCombination_single, one_smul, h.periodCocycle_pathSimplex]

end Dual

end FarTopology.ConformalBlocks

end
