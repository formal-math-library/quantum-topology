/-
The linearisation conjugated by the exponential of a function on the interior.
-/
import Canon.Lemmas.Gauge.NahmPole.Refine.Equiv

/-!
# The linearisation conjugated by a weight

For a function `f` on the manifold, smooth on the interior, with coordinate derivatives `θ`, the
operator `exp (-f) L exp f` sends the jets of a pair to the linearisation at these jets with
`θ ⊗` the values added to the derivatives.  It is covariant as `L` is, so the equivalences of the
weighted spaces of two atlases carry it over.

## Main definitions

* `KapustinWitten.chartGrad φ f`: the coordinate derivatives of `f` in a chart.
* `KapustinWitten.shiftJet θ`: the jet with `θ ⊗` the value added to the derivatives.
* `KapustinWitten.IsShiftedLinearisationOn g F f T`: `T` is `exp (-f) L exp f`.

## Main results

* `KapustinWitten.Atlas.changeJet_shiftJet`: the shift commutes with changes of charts.
* `KapustinWitten.exists_equiv_atlas_shifted`: independence of the atlas.
-/

open Set MeasureTheory Filter Topology
open scoped Manifold ContDiff ENNReal

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]

/-- The derivatives `∂f / ∂z^μ` of a function on the manifold in the coordinates of a chart. -/
def chartGrad (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) (f : W → ℝ) (z : Coord)
    (μ : Fin 4) : ℝ :=
  fderiv ℝ (f ∘ param φ) z (Pi.single μ 1)

/-- A function is smooth on the interior, read in every chart. -/
def IsInteriorSmooth (f : W → ℝ) : Prop :=
  ∀ φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W,
    ContDiffOn ℝ ∞ (f ∘ param φ) (domain φ ∩ {z | 0 < z 3})

theorem IsInteriorSmooth.differentiableAt {f : W → ℝ} (hf : IsInteriorSmooth f)
    {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {z : Coord} (hz : z ∈ domain φ)
    (hz' : 0 < z 3) : DifferentiableAt ℝ (f ∘ param φ) z :=
  ((hf φ hφ).contDiffAt ((isOpen_domain_inter_pos φ).mem_nhds ⟨hz, hz'⟩)).differentiableAt (by simp)

theorem IsInteriorSmooth.contDiffOn_chartGrad {f : W → ℝ} (hf : IsInteriorSmooth f)
    {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) (μ : Fin 4) :
    ContDiffOn ℝ ∞ (fun z => chartGrad φ f z μ) (domain φ ∩ {z | 0 < z 3}) :=
  ((hf φ hφ).fderiv_of_isOpen (isOpen_domain_inter_pos φ) le_rfl).clm_apply contDiffOn_const

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The jet of `exp f • a` divided by `exp f`, from the jet of `a` and the derivatives `θ` of
`f`. -/
def shiftJet (θ : Fin 4 → ℝ) (j : OneJet 𝔸) : OneJet 𝔸 :=
  (j.1, fun μ ν => j.2 μ ν + θ μ • j.1 ν)

theorem shiftJet_smul (θ : Fin 4 → ℝ) (r : ℝ) (j : OneJet 𝔸) :
    shiftJet θ (r • j) = r • shiftJet θ j := by
  refine Prod.ext rfl (funext₂ fun μ ν => ?_)
  simp [shiftJet, smul_add, smul_comm r]

theorem shiftJet_neg_shiftJet (θ : Fin 4 → ℝ) (j : OneJet 𝔸) :
    shiftJet θ (shiftJet (fun μ => -θ μ) j) = j :=
  Prod.ext rfl (funext₂ fun μ ν => by simp [shiftJet])

theorem unweight_shiftJet (lam : ℝ) {y : ℝ} (hy : 0 < y) (θ : Fin 4 → ℝ) (j : OneJet 𝔸) :
    unweight lam y (shiftJet (fun μ => y * θ μ) j) = shiftJet θ (unweight lam y j) := by
  refine Prod.ext rfl (funext₂ fun μ ν => ?_)
  have e : y ^ lam = y ^ (lam - 1) * y := by rw [← Real.rpow_add_one hy.ne', sub_add_cancel]
  simp only [unweight, shiftJet, Pi.smul_apply, smul_smul, smul_add, e]
  module

theorem norm_shiftJet_le {θ : Fin 4 → ℝ} {B : ℝ} (hθ : ∀ μ, |θ μ| ≤ B) (j : OneJet 𝔸) :
    ‖shiftJet θ j‖ ≤ (1 + B) * ‖j‖ := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hθ 0)
  refine norm_prod_le_iff.2 ⟨(norm_fst_le j).trans (le_mul_of_one_le_left (norm_nonneg _)
    (by linarith)), (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ =>
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ν => ?_⟩
  refine (norm_add_le _ _).trans ?_
  rw [add_mul, one_mul, norm_smul, Real.norm_eq_abs]
  exact add_le_add
    ((norm_le_pi_norm _ ν).trans ((norm_le_pi_norm j.2 μ).trans (norm_snd_le j)))
    (mul_le_mul (hθ μ) ((norm_le_pi_norm j.1 ν).trans (norm_fst_le j)) (norm_nonneg _) hB)

variable [IsManifold (𝓡∂ 4) ∞ W] {G : Submonoid 𝔸} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}
  {o : Manifold.Orientation (𝓡∂ 4) W}

namespace Atlas

variable (𝒰 : Atlas P o)

/-- The derivatives of a function on an overlap change by the Jacobian. -/
theorem chartGrad_change {f : W → ℝ} (hf : IsInteriorSmooth f) {c d : Fin 𝒰.size} {z : Coord}
    (hz : z ∈ 𝒰.overlap c d) (μ : Fin 4) :
    chartGrad (𝒰.chart c) f z μ = ∑ ν, jacobianOf (𝒰.change c d) z μ ν *
      chartGrad (𝒰.chart d) f (𝒰.change c d z) ν := by
  have hw := 𝒰.change_mem_region hz
  have he : (f ∘ param (𝒰.chart c)) =ᶠ[𝓝 z]
      fun w => (f ∘ param (𝒰.chart d)) (𝒰.change c d w) :=
    eventually_of_mem ((𝒰.isOpen_overlap c d).mem_nhds hz) fun w hw => by
      simp [Function.comp, 𝒰.param_change hw]
  have hd : DifferentiableAt ℝ (𝒰.change c d) z :=
    (𝒰.differentiableOn_change c d).differentiableAt ((𝒰.isOpen_overlap c d).mem_nhds hz)
  rw [chartGrad, he.fderiv_eq,
    fderiv_fun_comp z (hf.differentiableAt (𝒰.isOrientedChart d).1 hw.1.1 hw.2) hd,
    ContinuousLinearMap.comp_apply, pi_eq_sum_univ' (fderiv ℝ (𝒰.change c d) z (Pi.single μ 1)),
    map_sum]
  simp [jacobianOf, chartGrad]

/-- **The shift commutes with changes of charts.** -/
theorem changeJet_shiftJet {c d : Fin 𝒰.size} (z : Coord) {θ θ' : Fin 4 → ℝ}
    (hθ : ∀ μ, θ μ = ∑ ν, jacobianOf (𝒰.change c d) z μ ν * θ' ν) (j : OneJet 𝔸) :
    𝒰.changeJet c d z (shiftJet θ' j) = shiftJet θ (𝒰.changeJet c d z j) := by
  set J := jacobianOf (𝒰.change c d) z
  have key : ∀ μ ν, pullTwo J (fun a b => j.2 a b + θ' a • j.1 b) μ ν =
      pullTwo J j.2 μ ν + θ μ • pullOne J j.1 ν := fun μ ν => by
    simp only [pullTwo, pullOne, smul_add, smul_smul, Finset.sum_add_distrib, hθ, Finset.sum_mul,
      Finset.smul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun a _ => by rw [mul_right_comm]
  refine Prod.ext ?_ (funext₂ fun μ ν => ?_)
  · funext ν; simp [changeJet, conjJet, pullJet, shiftJet]
  · simp only [changeJet, conjJet, pullJet, shiftJet, key, map_add, map_smul, J]
    abel

end Atlas

variable [CompleteSpace 𝔸] {𝒰 : Atlas P o} {lam : ℝ}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)}
  {F : Fields P} {f : W → ℝ}

/-- The bounded operator `T` is the **conjugated linearisation** `exp (-f) L exp f`. -/
def IsShiftedLinearisationOn
    (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x))
    (F : Fields P) (f : W → ℝ) (T : EdgeSobolev 𝒰 lam →L[ℝ] EdgeLebesgue 𝒰 (lam - 1)) : Prop :=
  ∀ w, ∀ c, ∀ᵐ z ∂volume.restrict (𝒰.region c),
    (T w).rep c z = z 3 ^ (1 - lam) •
      linearization g F (𝒰.chart c) (𝒰.triv c) z
        (shiftJet (chartGrad (𝒰.chart c) f z) (unweight lam (z 3) (w.rep c z).1),
          shiftJet (chartGrad (𝒰.chart c) f z) (unweight lam (z 3) (w.rep c z).2))

/-- The conjugated linearisation does not enlarge supports. -/
theorem IsShiftedLinearisationOn.isSupported
    {T : EdgeSobolev 𝒰 lam →L[ℝ] EdgeLebesgue 𝒰 (lam - 1)}
    (hT : IsShiftedLinearisationOn g F f T) {w : EdgeSobolev 𝒰 lam} {K : Set W}
    (hw : ∀ d, ∀ᵐ z ∂volume.restrict (𝒰.region d),
      param (𝒰.chart d) z ∉ K → w.rep d z = 0) : (T w).IsSupported K := fun d => by
  filter_upwards [hT w d, hw d] with z hz hz' hK
  rw [hz, hz' hK]
  have h0 : ((shiftJet (chartGrad (𝒰.chart d) f z)
        (unweight lam (z 3) (0 : OneJet 𝔸 × OneJet 𝔸).1)),
      shiftJet (chartGrad (𝒰.chart d) f z) (unweight lam (z 3) (0 : OneJet 𝔸 × OneJet 𝔸).2)) =
      (0 : OneJet 𝔸 × OneJet 𝔸) := by
    simp [unweight, shiftJet, Prod.ext_iff, funext_iff]
  rw [h0, linearization]
  exact smul_eq_zero_of_right _ (linearizationMap _ _ _ _).map_zero

variable [CompactSpace W] [T2Space W] [FiniteDimensional ℝ 𝔸]

/-- **The conjugated linearisation on a subatlas and on the atlas.** -/
theorem Atlas.exists_equiv_subAtlas_shifted (hf : IsInteriorSmooth f) (𝒰 : Atlas P o) {n : ℕ}
    (σ : Fin n → Fin 𝒰.size) (hσ : ∀ x, ∃ i, x ∈ 𝒰.core (σ i)) (lam : ℝ) :
    ∃ e : EdgeSobolev 𝒰 lam ≃L[ℝ] EdgeSobolev (𝒰.subAtlas σ hσ) lam,
      ∃ e' : EdgeLebesgue 𝒰 (lam - 1) ≃L[ℝ] EdgeLebesgue (𝒰.subAtlas σ hσ) (lam - 1),
        (∀ T : EdgeSobolev 𝒰 lam →L[ℝ] EdgeLebesgue 𝒰 (lam - 1),
          IsShiftedLinearisationOn g F f T →
            IsShiftedLinearisationOn (𝒰 := 𝒰.subAtlas σ hσ) (lam := lam) g F f
              ((e' : _ →L[ℝ] _).comp (T.comp (e.symm : _ →L[ℝ] _)))) ∧
        ∀ T : EdgeSobolev (𝒰.subAtlas σ hσ) lam →L[ℝ]
            EdgeLebesgue (𝒰.subAtlas σ hσ) (lam - 1),
          IsShiftedLinearisationOn g F f T →
            IsShiftedLinearisationOn (𝒰 := 𝒰) (lam := lam) g F f
              ((e'.symm : _ →L[ℝ] _).comp (T.comp (e : _ →L[ℝ] _))) := by
  have b1 := EdgeSobolev.restrictCLM_bijective (𝒰 := 𝒰) lam σ hσ
  have b2 := EdgeLebesgue.restrictCLM_bijective (𝒰 := 𝒰) (lam - 1) σ hσ
  set e : EdgeSobolev 𝒰 lam ≃L[ℝ] EdgeSobolev (𝒰.subAtlas σ hσ) lam :=
    ContinuousLinearEquiv.ofBijective (EdgeSobolev.restrictCLM (𝒰 := 𝒰) lam σ hσ)
      (LinearMap.ker_eq_bot.2 b1.1) (LinearMap.range_eq_top.2 b1.2)
  set e' : EdgeLebesgue 𝒰 (lam - 1) ≃L[ℝ] EdgeLebesgue (𝒰.subAtlas σ hσ) (lam - 1) :=
    ContinuousLinearEquiv.ofBijective (EdgeLebesgue.restrictCLM (𝒰 := 𝒰) (lam - 1) σ hσ)
      (LinearMap.ker_eq_bot.2 b2.1) (LinearMap.range_eq_top.2 b2.2)
  have hrep : ∀ (u : EdgeSobolev 𝒰 lam) (i : Fin n), (e u).rep i = u.rep (σ i) := fun u i => rfl
  have hrep' : ∀ (v : EdgeLebesgue 𝒰 (lam - 1)) (i : Fin n), (e' v).rep i = v.rep (σ i) :=
    fun v i => rfl
  refine ⟨e, e', fun T hT u' i => ?_, fun T hT u a => ?_⟩
  · have h := hT (e.symm u') (σ i)
    rw [← hrep (e.symm u') i, ← hrep' (T (e.symm u')) i, e.apply_symm_apply] at h
    exact h
  · set v := e'.symm (T (e u))
    set L := fun (c : Fin 𝒰.size) (z : Coord) =>
      linearization g F (𝒰.chart c) (𝒰.triv c) z
        (shiftJet (chartGrad (𝒰.chart c) f z) (unweight lam (z 3) (u.rep c z).1),
          shiftJet (chartGrad (𝒰.chart c) f z) (unweight lam (z 3) (u.rep c z).2)) with hL
    have hh : ∀ i, ∀ᵐ w ∂volume.restrict (𝒰.region (σ i)),
        v.rep (σ i) w = w 3 ^ (1 - lam) • L (σ i) w := fun i => by
      have hi := hT (e u) i
      rw [hrep u i, ← e'.apply_symm_apply (T (e u)), hrep' v i] at hi
      exact hi
    obtain ⟨w1, w2⟩ := u.isWeightedForm_rep
    have hm : ∀ c, MemLp (fun z => (u.rep c z).1) 2 (volume.restrict (𝒰.region c)) ∧
        MemLp (fun z => (u.rep c z).2) 2 (volume.restrict (𝒰.region c)) :=
      fun c => memLp_prod_iff.1 (Lp.memLp (u.1 c))
    show ∀ᵐ z ∂volume.restrict (𝒰.region a), v.rep a z = z 3 ^ (1 - lam) • L a z
    filter_upwards [eventually_all.2 fun i =>
        (isWeightedValue_coe v.2).transportValue_ae_eq a (σ i),
      eventually_all.2 fun i => 𝒰.ae_comp_change a (σ i) (hh i),
      eventually_all.2 fun i => w1.unweight_ae_eq (fun c => (hm c).1) a (σ i),
      eventually_all.2 fun i => w2.unweight_ae_eq (fun c => (hm c).2) a (σ i),
      ae_restrict_mem (𝒰.isOpen_region a).measurableSet] with z ht hz e1 e2 hza
    obtain ⟨i, hi⟩ := hσ (param (𝒰.chart a) z)
    have hO : z ∈ 𝒰.overlap a (σ i) := ⟨hza, hi⟩
    have hy : (0 : ℝ) < z 3 := hza.2
    have hy' : (0 : ℝ) < 𝒰.change a (σ i) z 3 := (𝒰.change_mem_region hO).2
    have hc : (𝒰.change a (σ i) z 3 / z 3) ^ (lam - 1) * 𝒰.change a (σ i) z 3 ^ (1 - lam) =
        z 3 ^ (1 - lam) := by
      rw [Real.div_rpow hy'.le hy.le, show (1 - lam) = -(lam - 1) by ring, Real.rpow_neg hy'.le,
        Real.rpow_neg hy.le, div_mul_eq_mul_div, mul_inv_cancel₀
          (Real.rpow_pos_of_pos hy' _).ne', one_div]
    have hθ := 𝒰.chartGrad_change hf hO
    have hs : ∀ j, shiftJet (chartGrad (𝒰.chart a) f z) (𝒰.changeJet a (σ i) z j) =
        𝒰.changeJet a (σ i) z
          (shiftJet (chartGrad (𝒰.chart (σ i)) f (𝒰.change a (σ i) z)) j) :=
      fun j => (𝒰.changeJet_shiftJet z hθ j).symm
    rw [show v.rep a z = _ from ht i hi, show v.1 (σ i) (𝒰.change a (σ i) z) = _ from hz i hi]
    simp only [hL, e1 i hi, e2 i hi, hs]
    rw [𝒰.linearizationAt_change g F hO
        (shiftJet _ (unweight lam (𝒰.change a (σ i) z 3) (u.rep (σ i) (𝒰.change a (σ i) z)).1),
          shiftJet _ (unweight lam (𝒰.change a (σ i) z 3) (u.rep (σ i) (𝒰.change a (σ i) z)).2)),
      Atlas.transportValue, conjTarget_pullTarget_smul, smul_smul, hc]

/-- **Independence of the atlas for the conjugated linearisation.** -/
theorem exists_equiv_atlas_shifted (hf : IsInteriorSmooth f) (𝒰 𝒱 : Atlas P o) (lam : ℝ) :
    ∃ e : EdgeSobolev 𝒰 lam ≃L[ℝ] EdgeSobolev 𝒱 lam,
      ∃ e' : EdgeLebesgue 𝒰 (lam - 1) ≃L[ℝ] EdgeLebesgue 𝒱 (lam - 1),
        ∀ T : EdgeSobolev 𝒰 lam →L[ℝ] EdgeLebesgue 𝒰 (lam - 1),
          IsShiftedLinearisationOn g F f T →
            IsShiftedLinearisationOn (𝒰 := 𝒱) (lam := lam) g F f
              ((e' : _ →L[ℝ] _).comp (T.comp (e.symm : _ →L[ℝ] _))) := by
  have h1 : ∀ x, ∃ i, x ∈ (𝒰.merge 𝒱).core (Fin.castAdd 𝒱.size i) := fun x =>
    (𝒰.exists_mem_core x).imp fun i hi => by simpa [Atlas.merge] using hi
  have h2 : ∀ x, ∃ i, x ∈ (𝒰.merge 𝒱).core (Fin.natAdd 𝒰.size i) := fun x =>
    (𝒱.exists_mem_core x).imp fun i hi => by simpa [Atlas.merge] using hi
  have k1 := (𝒰.merge 𝒱).exists_equiv_subAtlas_shifted (g := g) (F := F) hf
    (Fin.castAdd 𝒱.size) h1 lam
  have k2 := (𝒰.merge 𝒱).exists_equiv_subAtlas_shifted (g := g) (F := F) hf
    (Fin.natAdd 𝒰.size) h2 lam
  rw [Atlas.subAtlas_merge_left] at k1
  rw [Atlas.subAtlas_merge_right] at k2
  obtain ⟨a, a', ha⟩ := k1
  obtain ⟨b, b', hb⟩ := k2
  refine ⟨a.symm.trans b, a'.symm.trans b', fun T hT => ?_⟩
  have := hb.1 _ (ha.2 T hT)
  exact this

end KapustinWitten

end
