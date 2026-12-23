/-
The limit metric of a rescaled family of metrics in coordinates.
-/
import Canon.Lemmas.Riemannian.Coordinate.Defs
import Canon.Lemmas.Riemannian.FlowLimit.JointLimit
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# Limits of rescaled metrics in a chart

Let metrics `G t` and positive functions `r t` on an open set be given with `r t • G t → H`
uniformly near each point, `dr/r → 0` likewise, and all derivatives of the Christoffel symbols of
`G t` uniformly Cauchy. The Christoffel symbols are those of `r t • G t` up to `O(dr/r)`, so the
limit `H` is smooth with the limit symbols as its symbols.

* `Riemannian.Coord.exists_limit_curvature`: `H` is smooth, and if the curvature of `G t` differs
  from the isotropic one with factor `κ r t` by a quantity tending to zero, then the curvature of
  `H` is the isotropic one with factor `κ`.
-/

open Set Filter Topology
open scoped ContDiff

set_option maxSynthPendingDepth 3

namespace Riemannian

namespace Coord

section SmoothLimit

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {U : Set E} {ι : Type*} {l : Filter ι} [NeBot l] {f : ι → E → F} {g : E → F}

/-- Maps smooth on an open set whose iterated derivatives converge locally uniformly have a smooth
limit, whose iterated derivatives are the limits. -/
private theorem contDiffOn_of_tendsto_iteratedFDeriv (hU : IsOpen U)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U)
    (hg : ∀ x ∈ U, Tendsto (fun i => f i x) l (𝓝 (g x)))
    (G : (k : ℕ) → E → E [×k]→L[ℝ] F)
    (hG : ∀ k, TendstoLocallyUniformlyOn (fun i => iteratedFDeriv ℝ k (f i)) (G k) l U) :
    ContDiffOn ℝ ∞ g U ∧ ∀ k, ∀ x ∈ U, iteratedFDeriv ℝ k g x = G k x := by
  have hd : ∀ (k : ℕ) i, ∀ x ∈ U, DifferentiableAt ℝ (iteratedFDeriv ℝ k (f i)) x := by
    intro k i x hx
    have h1 : DifferentiableWithinAt ℝ (iteratedFDerivWithin ℝ k (f i) U) U x :=
      (hf i).differentiableOn_iteratedFDerivWithin (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top k))
        hU.uniqueDiffOn x hx
    exact ((h1.differentiableAt (hU.mem_nhds hx))).congr_of_eventuallyEq
      (eventually_of_mem (hU.mem_nhds hx) fun z hz => (iteratedFDerivWithin_of_isOpen k hU hz).symm)
  have hcont : ∀ k, ContinuousOn (G k) U := fun k =>
    (hG k).continuousOn (Filter.Eventually.frequently (Filter.Eventually.of_forall fun i x hx =>
      ((hd k i x hx).continuousAt).continuousWithinAt))
  have hder : ∀ k, ∀ x ∈ U, HasFDerivAt (G k) (G (k + 1) x).curryLeft x := by
    intro k x hx
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) F
    refine hasFDerivAt_of_tendstoLocallyUniformlyOn hU (f := fun i => iteratedFDeriv ℝ k (f i))
      (f' := fun i z => L (iteratedFDeriv ℝ (k + 1) (f i) z)) (g' := fun z => L (G (k + 1) z))
      (UniformContinuous.comp_tendstoLocallyUniformlyOn L.isometry.uniformContinuous (hG (k + 1)))
      (fun i z hz => ?_) (fun z hz => (hG k).tendsto_at hz) hx
    have := (hd k i z hz).hasFDerivAt
    rwa [fderiv_iteratedFDeriv] at this
  have hp : HasFTaylorSeriesUpToOn ∞ g (fun x k => G k x) U :=
    { zero_eq := fun x hx => by
        have h0 := ((continuousMultilinearCurryFin0 ℝ E F).continuous.tendsto (G 0 x)).comp
          ((hG 0).tendsto_at hx)
        refine tendsto_nhds_unique (l := l) h0 ?_
        refine (hg x hx).congr fun i => ?_
        simp
      fderivWithin := fun k _ x hx => (hder k x hx).hasFDerivWithinAt
      cont := fun k _ => hcont k }
  refine ⟨hp.contDiffOn, fun k x hx => ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen k hU hx]
  exact (hp.eq_iteratedFDerivWithin_of_uniqueDiffOn (WithTop.coe_le_coe.2 le_top)
    hU.uniqueDiffOn hx).symm

/-- A family of smooth maps all of whose derivatives are uniformly Cauchy near each point has a
smooth limit, to which all derivatives converge locally uniformly. -/
private theorem exists_limit_of_uniformCauchySeqOn [CompleteSpace F] (hU : IsOpen U)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U)
    (hC : ∀ x ∈ U, ∃ V ∈ 𝓝 x, ∀ k : ℕ,
      UniformCauchySeqOn (fun i => iteratedFDeriv ℝ k (f i)) l V) :
    ∃ g : E → F, ContDiffOn ℝ ∞ g U ∧ ∀ k : ℕ, TendstoLocallyUniformlyOn
      (fun i => iteratedFDeriv ℝ k (f i)) (iteratedFDeriv ℝ k g) l U := by
  obtain ⟨G, hGt⟩ : ∃ G : (k : ℕ) → E → E [×k]→L[ℝ] F, ∀ k, ∀ x ∈ U,
      Tendsto (fun i => iteratedFDeriv ℝ k (f i) x) l (𝓝 (G k x)) :=
    ⟨fun k x => limUnder l fun i => iteratedFDeriv ℝ k (f i) x, fun k x hx => by
      obtain ⟨V, hV, hVC⟩ := hC x hx
      obtain ⟨a, ha⟩ := CompleteSpace.complete ((hVC k).cauchy_map (mem_of_mem_nhds hV))
      exact tendsto_nhds_limUnder ⟨a, ha⟩⟩
  have hG : ∀ k, TendstoLocallyUniformlyOn (fun i => iteratedFDeriv ℝ k (f i)) (G k) l U := by
    intro k u hu x hx
    obtain ⟨V, hV, hVC⟩ := hC x hx
    have h : TendstoUniformlyOn (fun i => iteratedFDeriv ℝ k (f i)) (G k) l (V ∩ U) :=
      ((hVC k).mono inter_subset_left).tendstoUniformlyOn_of_tendsto fun z hz => hGt k z hz.2
    exact ⟨V ∩ U, inter_mem (mem_nhdsWithin_of_mem_nhds hV) self_mem_nhdsWithin, h u hu⟩
  have hg : ∀ x ∈ U, Tendsto (fun i => f i x) l
      (𝓝 ((fun y => continuousMultilinearCurryFin0 ℝ E F (G 0 y)) x)) := fun x hx => by
    have h0 := ((continuousMultilinearCurryFin0 ℝ E F).continuous.tendsto (G 0 x)).comp
      (hGt 0 x hx)
    refine h0.congr fun i => ?_
    simp
  obtain ⟨hs, hgG⟩ := contDiffOn_of_tendsto_iteratedFDeriv
    (g := fun y => continuousMultilinearCurryFin0 ℝ E F (G 0 y)) hU hf hg G hG
  refine ⟨_, hs, fun k => ?_⟩
  intro u hu x hx
  obtain ⟨t, ht, h⟩ := hG k u hu x hx
  refine ⟨t ∩ U, inter_mem ht self_mem_nhdsWithin, ?_⟩
  filter_upwards [h] with i hi z hz
  simpa only [hgG k z hz.2] using hi z hz.1

end SmoothLimit

variable {n : ℕ}

/-- The bilinear map `(u, v) ↦ u_b v_c e_a`. -/
noncomputable def bilinBasis (a b c : Fin n) : Space n →L[ℝ] Space n →L[ℝ] Space n :=
  (EuclideanSpace.proj b : Space n →L[ℝ] ℝ).smulRight
    ((EuclideanSpace.proj c : Space n →L[ℝ] ℝ).smulRight (vec a))

/-- The Christoffel symbols as a bilinear map from their components. -/
theorem christoffelCLM_eq_sum (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (z : Space n) :
    christoffelCLM g z = ∑ a, ∑ b, ∑ c, gamma g a b c z • bilinBasis a b c := by
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  have h : ∀ b c, christoffelCLM g z (vec b) (vec c) = ∑ a, gamma g a b c z • vec a := fun b c =>
    (sum_smul_vec _).symm
  have h2 : christoffelCLM g z u v =
      ∑ b, ∑ c, u b • v c • christoffelCLM g z (vec b) (vec c) := by
    conv_lhs => rw [← sum_smul_vec u, ← sum_smul_vec v]
    simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => smul_comm _ _ _
  rw [h2]
  simp only [h, bilinBasis, _root_.sum_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply, Finset.smul_sum, PiLp.proj_apply]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by module

/-- The derivative that compatibility with the symbols `Γ` gives to a metric with value `F`:
`w ↦ ((u, v) ↦ F(Γ(w, u), v) + F(u, Γ(w, v)))`. -/
noncomputable def compatDeriv (Γ : Space n →L[ℝ] Space n →L[ℝ] Space n)
    (F : Space n →L[ℝ] Space n →L[ℝ] ℝ) :
    Space n →L[ℝ] Space n →L[ℝ] Space n →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ (Space n) (Space n) (Space n →L[ℝ] ℝ) F).comp Γ +
    (ContinuousLinearMap.flipₗᵢ ℝ (Space n) (Space n) ℝ).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((ContinuousLinearMap.compL ℝ (Space n) (Space n) (Space n →L[ℝ] ℝ) F.flip).comp Γ)

@[simp]
theorem compatDeriv_apply (Γ : Space n →L[ℝ] Space n →L[ℝ] Space n)
    (F : Space n →L[ℝ] Space n →L[ℝ] ℝ) (w u v : Space n) :
    compatDeriv Γ F w u v = F (Γ w u) v + F u (Γ w v) := rfl

/-- The compatible derivative depends smoothly on the symbols and the metric. -/
theorem contDiff_compatDeriv :
    ContDiff ℝ ∞ fun p : (Space n →L[ℝ] Space n →L[ℝ] Space n) ×
      (Space n →L[ℝ] Space n →L[ℝ] ℝ) => compatDeriv p.1 p.2 := by
  refine contDiff_clm_apply_iff.2 fun w => contDiff_clm_apply_iff.2 fun u =>
    contDiff_clm_apply_iff.2 fun v => ?_
  simp only [compatDeriv_apply]
  have hΓ : ∀ x : Space n, ContDiff ℝ ∞ fun p : (Space n →L[ℝ] Space n →L[ℝ] Space n) ×
      (Space n →L[ℝ] Space n →L[ℝ] ℝ) => p.1 w x := fun x =>
    (contDiff_fst.clm_apply contDiff_const).clm_apply contDiff_const
  exact ((contDiff_snd.clm_apply (hΓ u)).clm_apply contDiff_const).add
    ((contDiff_snd.clm_apply contDiff_const).clm_apply (hΓ v))

/-- The derivative of a rescaled metric converges with the symbols, the rescaled metric and the
logarithmic derivative of the factor, the latter tending to zero. -/
theorem tendsto_compatDeriv_add_smulRight {X : Type*} {L : Filter X}
    {a : X → Space n →L[ℝ] Space n →L[ℝ] Space n} {b : X → Space n →L[ℝ] Space n →L[ℝ] ℝ}
    {c : X → Space n →L[ℝ] ℝ} {Γ : Space n →L[ℝ] Space n →L[ℝ] Space n}
    {F : Space n →L[ℝ] Space n →L[ℝ] ℝ} (ha : Tendsto a L (𝓝 Γ)) (hb : Tendsto b L (𝓝 F))
    (hc : Tendsto c L (𝓝 0)) :
    Tendsto (fun x => compatDeriv (a x) (b x) + (c x).smulRight (b x)) L
      (𝓝 (compatDeriv Γ F)) := by
  have hΦ : Continuous fun q : (Space n →L[ℝ] Space n →L[ℝ] Space n) ×
      (Space n →L[ℝ] Space n →L[ℝ] ℝ) × (Space n →L[ℝ] ℝ) =>
        compatDeriv q.1 q.2.1 + q.2.2.smulRight q.2.1 := by
    refine continuous_clm_apply.2 fun w => continuous_clm_apply.2 fun u =>
      continuous_clm_apply.2 fun v => ?_
    simp only [_root_.add_apply, compatDeriv_apply, ContinuousLinearMap.smulRight_apply,
      _root_.smul_apply, smul_eq_mul]
    fun_prop
  have h := (hΦ.tendsto (Γ, F, 0)).comp (ha.prodMk_nhds (hb.prodMk_nhds hc))
  simpa [Function.comp_def] using h

/-- The derivative of `r g` for a metric `g` and a positive function `r`. -/
theorem hasFDerivAt_smul_metric {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)}
    {r : Space n → ℝ} {z : Space n} (hg : IsMetricOn g U) (hz : z ∈ U)
    (hr : DifferentiableAt ℝ r z) (hr0 : r z ≠ 0) :
    HasFDerivAt (fun y => r y • g y)
      (compatDeriv (christoffelCLM g z) (r z • g z) +
        ((r z)⁻¹ • fderiv ℝ r z).smulRight (r z • g z)) z := by
  refine (hr.hasFDerivAt.smul ((hg.contDiffAt hz).differentiableAt (by simp)).hasFDerivAt
    ).congr_fderiv ?_
  ext w u v
  simp [fderiv_eq_christoffel hg.symm (hg.isInvertible hz) w u v]
  field_simp

/-- The symbols of a family of metrics with uniformly Cauchy derivatives of all orders converge,
with their first derivatives, to smooth symbols. -/
theorem exists_limit_christoffelCLM {ι : Type*} {l : Filter ι} [NeBot l]
    {G : ι → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} (hU : IsOpen U)
    (hG : ∀ᶠ i in l, IsMetricOn (G i) U)
    (hΓ : ∀ y ∈ U, ∃ V ∈ 𝓝 y, ∀ k a b c, UniformCauchySeqOn
      (fun i => iteratedFDeriv ℝ k (gamma (G i) a b c)) l V) :
    ∃ Γ : Space n → Space n →L[ℝ] Space n →L[ℝ] Space n, ContDiffOn ℝ ∞ Γ U ∧ ∀ y ∈ U,
      Tendsto (fun p : ι × Space n => christoffelCLM (G p.1) p.2) (l ×ˢ 𝓝 y) (𝓝 (Γ y)) ∧
      ∀ u v w, Tendsto (fun i => fderiv ℝ (christoffelCLM (G i)) y u v w) l
        (𝓝 (fderiv ℝ Γ y u v w)) := by
  classical
  have hlim : ∀ a b c, ∃ γ : Space n → ℝ, ContDiffOn ℝ ∞ γ U ∧ ∀ k, ∀ y ∈ U,
      Tendsto (fun p : ι × Space n => iteratedFDeriv ℝ k (gamma (G p.1) a b c) p.2) (l ×ˢ 𝓝 y)
        (𝓝 (iteratedFDeriv ℝ k γ y)) := by
    intro a b c
    set f : ι → Space n → ℝ := fun i => if IsMetricOn (G i) U then gamma (G i) a b c else fun _ => 0
    have hf : ∀ i, ContDiffOn ℝ ∞ (f i) U := fun i => by
      simp only [f]
      split_ifs with h
      exacts [contDiffOn_gamma h a b c, contDiffOn_const]
    obtain ⟨γ, hγ, hconv⟩ := exists_limit_of_uniformCauchySeqOn (l := l) hU hf fun y hy => by
        obtain ⟨V, hV, hVC⟩ := hΓ y hy
        refine ⟨V, hV, fun k u hu => ?_⟩
        filter_upwards [hVC k a b c u hu, prod_mem_prod hG hG] with p hp hm z hz
        simpa only [f, if_pos (show IsMetricOn (G p.1) U from hm.1),
          if_pos (show IsMetricOn (G p.2) U from hm.2)] using hp z hz
    refine ⟨γ, hγ, fun k y hy => ?_⟩
    have hc : ContinuousAt (iteratedFDeriv ℝ k γ) y := by
      refine ContinuousAt.congr ((hγ.continuousOn_iteratedFDerivWithin (m := k)
        (WithTop.coe_le_coe.2 le_top) hU.uniqueDiffOn).continuousAt (hU.mem_nhds hy)) ?_
      filter_upwards [hU.mem_nhds hy] with z hz using iteratedFDerivWithin_of_isOpen k hU hz
    obtain ⟨K, hKy, hKU, hK⟩ := local_compact_nhds (hU.mem_nhds hy)
    refine (SmoothLimit.tendsto_prod_of_tendstoUniformlyOn hKy
      ((tendstoLocallyUniformlyOn_iff_forall_isCompact hU).1 (hconv k) K hKU hK) hc).congr' ?_
    filter_upwards [hG.prod_inl (𝓝 y)] with p hp
    simp only [f, if_pos hp]
  choose γ hγ hγt using hlim
  refine ⟨fun z => ∑ a, ∑ b, ∑ c, γ a b c z • bilinBasis a b c,
    ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => ContDiffOn.sum fun c _ =>
      (hγ a b c).smul contDiffOn_const, fun y hy => ⟨?_, fun u v w => ?_⟩⟩
  · simp only [christoffelCLM_eq_sum]
    refine tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ =>
      tendsto_finsetSum _ fun c _ => Tendsto.smul_const ?_ _
    simpa [Function.comp_def] using
      ((continuousMultilinearCurryFin0 ℝ (Space n) ℝ).continuous.tendsto _).comp (hγt a b c 0 y hy)
  have hD : ∀ {h : Fin n → Fin n → Fin n → Space n → ℝ},
      (∀ a b c, DifferentiableAt ℝ (h a b c) y) →
      fderiv ℝ (fun z => ∑ a, ∑ b, ∑ c, h a b c z • bilinBasis a b c) y u v w =
        ∑ a, ∑ b, ∑ c, fderiv ℝ (h a b c) y u • bilinBasis a b c v w := fun {h} hh => by
    rw [(HasFDerivAt.fun_sum fun a _ => HasFDerivAt.fun_sum fun b _ => HasFDerivAt.fun_sum
      fun c _ => (hh a b c).hasFDerivAt.smul_const (bilinBasis a b c)).fderiv]
    simp only [_root_.sum_apply, ContinuousLinearMap.smulRight_apply, _root_.smul_apply]
  have he : ∀ i, christoffelCLM (G i) =
      fun z => ∑ a, ∑ b, ∑ c, gamma (G i) a b c z • bilinBasis a b c := fun i =>
    funext (christoffelCLM_eq_sum (G i))
  rw [hD fun a b c => ((hγ a b c).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)]
  have hfd : ∀ a b c, Tendsto (fun i => fderiv ℝ (gamma (G i) a b c) y) l
      (𝓝 (fderiv ℝ (γ a b c) y)) := fun a b c => by
    have h1 := ((continuousMultilinearCurryFin1 ℝ (Space n) ℝ).continuous.tendsto _).comp
      ((hγt a b c 1 y hy).comp (tendsto_id.prodMk tendsto_const_nhds))
    have e : ∀ h : Space n → ℝ,
        continuousMultilinearCurryFin1 ℝ (Space n) ℝ (iteratedFDeriv ℝ 1 h y) = fderiv ℝ h y :=
      fun h => ContinuousLinearMap.ext fun w => by simp [iteratedFDeriv_one_apply]
    simpa [Function.comp_def, e] using h1
  refine Tendsto.congr' ?_ (tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ =>
    tendsto_finsetSum _ fun c _ =>
      ((((ContinuousLinearMap.apply ℝ ℝ u).continuous.tendsto _).comp (hfd a b c)).smul_const
        (bilinBasis a b c v w)))
  filter_upwards [hG] with i hi
  rw [he i, hD fun a b c => differentiableAt_of_contDiffOn hU (contDiffOn_gamma hi a b c) hy]
  rfl

/-- **The limit of rescaled metrics.** If `r t • G t → H` uniformly near each point of `U`,
`dr/r → 0` likewise and the derivatives of the Christoffel symbols of `G t` are uniformly Cauchy
near each point, then `H` is smooth on `U`; if moreover the curvature of `G t` is asymptotically
isotropic with factor `κ r t`, that of `H` is isotropic with factor `κ`. -/
theorem exists_limit_curvature {G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ}
    {U : Set (Space n)} {T κ : ℝ} {r : ℝ → Space n → ℝ}
    {H : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ}
    (hG : ∀ᶠ t in 𝓝[<] T, IsMetricOn (G t) U)
    (hr : ∀ᶠ t in 𝓝[<] T, ContDiffOn ℝ ∞ (r t) U ∧ ∀ y ∈ U, 0 < r t y)
    (hlog : ∀ y ∈ U, ∃ V ∈ 𝓝 y, TendstoUniformlyOn (fun t z => (r t z)⁻¹ • fderiv ℝ (r t) z) 0
      (𝓝[<] T) V)
    (hΓ : ∀ y ∈ U, ∃ V ∈ 𝓝 y, ∀ k a b c, UniformCauchySeqOn
      (fun t => iteratedFDeriv ℝ k (gamma (G t) a b c)) (𝓝[<] T) V)
    (hH : ∀ y ∈ U, ∃ V ∈ 𝓝 y, TendstoUniformlyOn (fun t z => r t z • G t z) H (𝓝[<] T) V)
    (hpos : ∀ y ∈ U, ∀ v, v ≠ 0 → 0 < H y v v)
    (hcurv : ∀ y ∈ U, ∀ u v w, Tendsto (fun t => curvature (G t) y u v w -
      (κ * r t y) • (G t y v w • u - G t y u w • v)) (𝓝[<] T) (𝓝 0)) :
    ContDiffOn ℝ ∞ H U ∧
      ∀ y ∈ U, ∀ u v w, curvature H y u v w = κ • (H y v w • u - H y u w • v) := by
  classical
  set l := 𝓝[<] T
  obtain ⟨t₀, ht₀⟩ := hG.exists
  have hU : IsOpen U := ht₀.isOpen
  obtain ⟨Γ, hΓs, hΓt⟩ := exists_limit_christoffelCLM hU hG hΓ
  -- the limit is continuous
  have hHc : ∀ y ∈ U, ContinuousAt H y := fun y hy => by
    obtain ⟨V, hV, hVH⟩ := hH y hy
    have hc : ContinuousOn H (V ∩ U) :=
      (hVH.mono inter_subset_left).continuousOn (Eventually.frequently <| by
        filter_upwards [hG, hr] with t ht htr
        exact (htr.1.continuousOn.smul ht.contDiffOn.continuousOn).mono inter_subset_right)
    exact hc.continuousAt (inter_mem hV (hU.mem_nhds hy))
  have hHt : ∀ y ∈ U, Tendsto (fun p : ℝ × Space n => r p.1 p.2 • G p.1 p.2) (l ×ˢ 𝓝 y)
      (𝓝 (H y)) := fun y hy => by
    obtain ⟨V, hV, hVH⟩ := hH y hy
    exact SmoothLimit.tendsto_prod_of_tendstoUniformlyOn hV hVH (hHc y hy)
  have hHpt : ∀ y ∈ U, Tendsto (fun t => r t y • G t y) l (𝓝 (H y)) := fun y hy =>
    (hHt y hy).comp (tendsto_id.prodMk tendsto_const_nhds)
  have hθ : ∀ y ∈ U, Tendsto (fun p : ℝ × Space n => (r p.1 p.2)⁻¹ • fderiv ℝ (r p.1) p.2)
      (l ×ˢ 𝓝 y) (𝓝 0) := fun y hy => by
    obtain ⟨V, hV, hVl⟩ := hlog y hy
    exact SmoothLimit.tendsto_prod_of_tendstoUniformlyOn hV hVl continuousAt_const
  -- its derivative is given by the limit symbols
  have hHd : ∀ y ∈ U, HasFDerivAt H (compatDeriv (Γ y) (H y)) y := by
    intro y hy
    refine SmoothLimit.hasFDerivAt_of_tendsto_prod (l := l) (f := fun t z => r t z • G t z)
      (f' := fun t z => compatDeriv (christoffelCLM (G t) z) (r t z • G t z) +
        ((r t z)⁻¹ • fderiv ℝ (r t) z).smulRight (r t z • G t z)) ?_ ?_ ?_
    · filter_upwards [prod_mem_prod (hG.and hr) (hU.mem_nhds hy)] with p hp
      exact hasFDerivAt_smul_metric hp.1.1 hp.2
        (differentiableAt_of_contDiffOn hU hp.1.2.1 hp.2) (hp.1.2.2 _ hp.2).ne'
    · exact tendsto_compatDeriv_add_smulRight (hΓt y hy).1 (hHt y hy) (hθ y hy)
    · filter_upwards [hU.mem_nhds hy] with z hz using hHpt z hz
  -- hence it is smooth
  have hHs : ContDiffOn ℝ ∞ H U := by
    refine contDiffOn_infty.2 fun k => ?_
    induction k with
    | zero => exact contDiffOn_zero.2 fun y hy => (hHc y hy).continuousWithinAt
    | succ k ih =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
      refine ⟨fun y hy => (hHd y hy).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      exact ((contDiff_compatDeriv.of_le (WithTop.coe_le_coe.2 le_top)).comp_contDiffOn
        ((hΓs.of_le (WithTop.coe_le_coe.2 le_top)).prodMk ih)).congr fun y hy => (hHd y hy).fderiv
  refine ⟨hHs, fun y hy u v w => ?_⟩
  -- extend `H` to a symmetric function
  set H' : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ := U.indicator H
  have hev : ∀ z ∈ U, H' =ᶠ[𝓝 z] H := fun z hz =>
    eventually_of_mem (hU.mem_nhds hz) fun x hx => indicator_of_mem hx H
  have hs : ∀ z ∈ U, ∀ a b, H z a b = H z b a := fun z hz a b => by
    have h1 := fun c d : Space n =>
      (((ContinuousLinearMap.apply ℝ ℝ d).comp (ContinuousLinearMap.apply ℝ _ c)).continuous.tendsto
        (H z)).comp (hHpt z hz)
    refine tendsto_nhds_unique (h1 a b) ((h1 b a).congr' ?_)
    filter_upwards [hG] with t ht
    simp [ht.symm z b a]
  have hs' : ∀ z a b, H' z a b = H' z b a := fun z a b => by
    by_cases hz : z ∈ U
    · simpa [H', indicator_of_mem hz] using hs z hz a b
    · simp [H', indicator_of_notMem hz]
  have hm : IsMetricOn H' U :=
    ⟨hU, hHs.congr fun z hz => indicator_of_mem hz H, hs', fun z hz v hv => by
      simpa [H', indicator_of_mem hz] using hpos z hz v hv⟩
  -- the limit symbols are its symbols
  have hΓeq : EqOn (christoffelCLM H') Γ U := fun z hz => by
    have hsymm : ∀ a b, Γ z a b = Γ z b a := fun a b => by
      have h1 := fun c d : Space n =>
        (((ContinuousLinearMap.apply ℝ (Space n) d).comp
          (ContinuousLinearMap.apply ℝ _ c)).continuous.tendsto (Γ z)).comp
          ((hΓt z hz).1.comp (tendsto_id.prodMk tendsto_const_nhds))
      refine tendsto_nhds_unique (h1 a b) ((h1 b a).congr' ?_)
      filter_upwards [hG] with t ht
      simp [christoffel_comm ht.symm z b a]
    refine ContinuousLinearMap.ext fun a => ContinuousLinearMap.ext fun b => ?_
    refine christoffel_eq_of_compatible hs' (hm.isInvertible hz) hsymm (fun p q s => ?_) a b
    rw [(hev z hz).fderiv_eq, (hHd z hz).fderiv, (hev z hz).eq_of_nhds, compatDeriv_apply]
  have hyΓ : fderiv ℝ (christoffelCLM H') y = fderiv ℝ Γ y :=
    (hΓeq.eventuallyEq_of_mem (hU.mem_nhds hy)).fderiv_eq
  have hcurvH : curvature H y u v w = curvature H' y u v w := by
    have hchr : ∀ a b : Space n, (fun z => christoffel H z a b) =ᶠ[𝓝 y]
        fun z => christoffel H' z a b := fun a b => by
      filter_upwards [(hev y hy).eventuallyEq_nhds] with z hz
      simp only [christoffel, christoffelLower, hz.fderiv_eq, hz.eq_of_nhds]
    have hpt : ∀ a b, christoffel H y a b = christoffel H' y a b := fun a b =>
      (hchr a b).eq_of_nhds
    simp only [curvature, (hchr v w).fderiv_eq, (hchr u w).fderiv_eq, hpt]
  rw [hcurvH]
  -- the curvatures converge
  have hcl : Tendsto (fun t => curvature (G t) y u v w) l (𝓝 (curvature H' y u v w)) := by
    have hD := ((hΓt y hy).2 u v w).sub ((hΓt y hy).2 v u w)
    have hG0 := (hΓt y hy).1.comp (tendsto_id.prodMk tendsto_const_nhds)
    rw [hm.curvature_eq hy, hyΓ, hΓeq hy]
    have hcont : Continuous fun q : Space n × (Space n →L[ℝ] Space n →L[ℝ] Space n) =>
        q.1 + q.2 u (q.2 v w) - q.2 v (q.2 u w) := by fun_prop
    refine ((hcont.tendsto (_, Γ y)).comp (hD.prodMk_nhds hG0)).congr' ?_
    filter_upwards [hG] with t ht
    rw [ht.curvature_eq hy]
    rfl
  have happ : ∀ a b, Tendsto (fun t => r t y * G t y a b) l (𝓝 (H y a b)) := fun a b =>
    (((ContinuousLinearMap.apply ℝ ℝ b).comp
      (ContinuousLinearMap.apply ℝ _ a)).continuous.tendsto (H y)).comp (hHpt y hy) |>.congr
        fun t => by simp
  have hrhs : Tendsto (fun t => (κ * r t y) • (G t y v w • u - G t y u w • v)) l
      (𝓝 (κ • (H y v w • u - H y u w • v))) := by
    refine ((((happ v w).smul_const u).sub ((happ u w).smul_const v)).const_smul κ).congr
      fun t => ?_
    module
  exact sub_eq_zero.1 (tendsto_nhds_unique (hcl.sub hrhs) (hcurv y hy u v w))

end Coord

end Riemannian
