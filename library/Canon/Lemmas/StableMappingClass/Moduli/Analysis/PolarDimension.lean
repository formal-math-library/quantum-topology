/-
The dimension of the functions with simple poles on a glued compact Riemann surface.
-/
import Canon.Geometry.Manifold.RiemannSurface.Basic
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.HolomorphicForms
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.PolarFunctions
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Residue
import Canon.Lemmas.StableMappingClass.Moduli.Covers.SharpSeries.Family
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Connected.LocallyConnected

/-!
# The dimension of the functions with simple poles

Sending a function with simple poles at points `p j` of a compact Riemann surface to its residues
has the locally constant functions as kernel and the vectors orthogonal to the values of the
holomorphic forms at the points as image.  Gluing pairs of points imposes a linear condition for
each pair.  So the functions on the glued surface form a space of dimension at least the number of
points and components less those of independent forms and of pairs, with equality when the forms
are determined by their values at the points and the conditions are independent.

## Main results

* `StableMappingClass.Moduli.exists_residue_eq_iff`: which residues occur.
* `StableMappingClass.Moduli.finrank_polarFunctions_add_finrank_formValues`: the surface itself.
* `StableMappingClass.Moduli.le_finrank_polarFunctions`,
  `StableMappingClass.Moduli.finrank_polarFunctions_eq`: the glued surface.
-/

open Filter Set Topology Asymptotics RiemannSurface Module
open scoped Manifold ContDiff Real

noncomputable section

namespace StableMappingClass.Moduli

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  {ι κ : Type*} [Finite ι] {node : κ → X × X} {p : ι → X}

/-- In the chart at a pole a function of the space is its residue over the coordinate and an
analytic function. -/
theorem polarFunctions.exists_principalPart {F : X → ℂ}
    (hF : F ∈ polarFunctions node p) (j : ι) :
    ∃ (a : ℂ) (g : ℂ → ℂ), AnalyticAt ℂ g (chartAt ℂ (p j) (p j)) ∧
      F ∘ (chartAt ℂ (p j)).symm =ᶠ[𝓝[≠] (chartAt ℂ (p j) (p j))]
        fun w => a / (w - chartAt ℂ (p j) (p j)) + g w := by
  set φ := chartAt ℂ (p j)
  set c := φ (p j)
  have hc : c ∈ φ.target := mem_chart_target ℂ (p j)
  have hU : φ.target ∩ φ.symm ⁻¹' (range p \ {p j})ᶜ ∈ 𝓝 c := by
    refine inter_mem (φ.open_target.mem_nhds hc) ((φ.continuousAt_symm hc).preimage_mem_nhds ?_)
    rw [φ.left_inv (mem_chart_source ℂ (p j))]
    exact ((finite_range p).sdiff).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  obtain ⟨U, hUsub, hUo, hcU⟩ := mem_nhds_iff.1 hU
  obtain ⟨H, hH, hFH⟩ := polarFunctions.exists_eq_div hF
    (IsManifold.chart_mem_maximalAtlas (p j)) (mem_chart_source ℂ (p j)) hUo hcU
    (fun w hw => (hUsub hw).1) fun w hw hwc hr => (hUsub hw).2 ⟨hr, fun he => hwc (by
      rw [← φ.right_inv (hUsub hw).1, show φ.symm w = p j from he])⟩
  refine ⟨H c, dslope H c,
    ((Complex.differentiableOn_dslope (hUo.mem_nhds hcU)).2 hH).analyticAt (hUo.mem_nhds hcU), ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hcU), self_mem_nhdsWithin] with w hw hwc
  rw [Function.comp_apply, hFH w hw hwc, dslope_of_ne _ hwc, slope, vsub_eq_sub, smul_eq_mul]
  rw [div_eq_inv_mul, div_eq_inv_mul]
  ring

/-- In a chart a function of the space is analytic off the points. -/
theorem polarFunctions.analyticAt_comp_symm {F : X → ℂ} (hF : F ∈ polarFunctions node p)
    {φ : OpenPartialHomeomorph X ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) {w : ℂ}
    (hw : w ∈ φ.target) (hwp : φ.symm w ∉ range p) : AnalyticAt ℂ (F ∘ φ.symm) w := by
  have hU : IsOpen (φ.target ∩ φ.symm ⁻¹' (range p)ᶜ) :=
    φ.isOpen_inter_preimage_symm (finite_range p).isClosed.isOpen_compl
  exact (polarFunctions.differentiableOn_comp_symm hF hφ inter_subset_left
    fun v hv => hv.2).analyticAt (hU.mem_nhds ⟨hw, hwp⟩)

/-- The coordinate times the function tends to the coefficient of the principal part. -/
theorem tendsto_mul_of_principalPart {G g : ℂ → ℂ} {a c : ℂ} (hg : ContinuousAt g c)
    (h : G =ᶠ[𝓝[≠] c] fun w => a / (w - c) + g w) :
    Tendsto (fun w => (w - c) * G w) (𝓝[≠] c) (𝓝 a) := by
  have h1 : Tendsto (fun w => a + (w - c) * g w) (𝓝 c) (𝓝 (a + (c - c) * g c)) :=
    tendsto_const_nhds.add ((tendsto_id.sub tendsto_const_nhds).mul hg)
  rw [sub_self, zero_mul, add_zero] at h1
  refine (h1.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [h, self_mem_nhdsWithin] with w hw hwc
  rw [hw, mul_add, mul_div_cancel₀ _ (sub_ne_zero.2 (show w ≠ c from hwc))]

omit [Finite ι] [RiemannSurface X] in
/-- The chart at a point avoids the centre off the point. -/
theorem tendsto_chartAt_punctured (x : X) :
    Tendsto (chartAt ℂ x) (𝓝[≠] x) (𝓝[≠] (chartAt ℂ x x)) := by
  refine tendsto_nhdsWithin_iff.2
    ⟨((chartAt ℂ x).continuousAt (mem_chart_source ℂ x)).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    ((chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x))] with y hy hys he
  exact hy ((chartAt ℂ x).injOn hys (mem_chart_source ℂ x) he)

omit [Finite ι] [RiemannSurface X] in
/-- The inverse chart avoids the point off the centre. -/
theorem tendsto_chartAt_symm_punctured (x : X) :
    Tendsto (chartAt ℂ x).symm (𝓝[≠] (chartAt ℂ x x)) (𝓝[≠] x) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have := (chartAt ℂ x).continuousAt_symm (mem_chart_target ℂ x)
    rw [ContinuousAt, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x))] with w hw hwt he
    exact hw (by rw [← (chartAt ℂ x).right_inv hwt, show _ = x from he]; rfl)

omit [RiemannSurface X] [ChartedSpace ℂ X] in
/-- Next to one of the points there is no other. -/
theorem eventually_notMem_range [T1Space X] (j : ι) : ∀ᶠ x in 𝓝[≠] (p j), x ∈ (range p)ᶜ := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (((finite_range p).sdiff).isClosed.isOpen_compl.mem_nhds
      (show p j ∉ range p \ {p j} from fun h => h.2 rfl))] with x hx hx' hxr
  exact hx' ⟨hxr, hx⟩

/-- The residues, in the charts at the points, of the functions with simple poles there. -/
def residueMap (node : κ → X × X) (p : ι → X) :
    polarFunctions node p →ₗ[ℂ] ι → ℂ where
  toFun F j := limUnder (𝓝[≠] (chartAt ℂ (p j) (p j)))
    fun w => (w - chartAt ℂ (p j) (p j)) * ((F : X → ℂ) ∘ (chartAt ℂ (p j)).symm) w
  map_add' F G := funext fun j => by
    obtain ⟨a, g, hg, ha⟩ := polarFunctions.exists_principalPart F.2 j
    obtain ⟨b, k, hk, hb⟩ := polarFunctions.exists_principalPart G.2 j
    rw [Pi.add_apply, (tendsto_mul_of_principalPart hg.continuousAt ha).limUnder_eq,
      (tendsto_mul_of_principalPart hk.continuousAt hb).limUnder_eq]
    exact (((tendsto_mul_of_principalPart hg.continuousAt ha).add
      (tendsto_mul_of_principalPart hk.continuousAt hb)).congr fun w => by
        simp [mul_add]).limUnder_eq
  map_smul' r F := funext fun j => by
    obtain ⟨a, g, hg, ha⟩ := polarFunctions.exists_principalPart F.2 j
    rw [RingHom.id_apply, Pi.smul_apply,
      (tendsto_mul_of_principalPart hg.continuousAt ha).limUnder_eq]
    exact (((tendsto_mul_of_principalPart hg.continuousAt ha).const_mul r).congr fun w => by
      simp [mul_left_comm]).limUnder_eq

/-- The residue is the limit of the coordinate times the function. -/
theorem residueMap_apply (F : polarFunctions node p) (j : ι) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (chartAt ℂ (p j) (p j)) ∧
      (F : X → ℂ) ∘ (chartAt ℂ (p j)).symm =ᶠ[𝓝[≠] (chartAt ℂ (p j) (p j))]
        fun w => residueMap node p F j / (w - chartAt ℂ (p j) (p j)) + g w := by
  obtain ⟨a, g, hg, ha⟩ := polarFunctions.exists_principalPart F.2 j
  refine ⟨g, hg, ?_⟩
  rw [show residueMap node p F j = a from
    (tendsto_mul_of_principalPart hg.continuousAt ha).limUnder_eq]
  exact ha

/-- A function holomorphic off the points with simple poles there gives, set to zero at the
points, an element of the space with the same residues. -/
theorem indicator_mem_polarFunctions {f : X → ℂ}
    (hf : ∀ x ∉ range p, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x) {a : ι → ℂ}
    (ha : ∀ j, Tendsto (fun w => (w - chartAt ℂ (p j) (p j)) * f ((chartAt ℂ (p j)).symm w))
      (𝓝[≠] (chartAt ℂ (p j) (p j))) (𝓝 (a j))) :
    ∃ h : (range p)ᶜ.indicator f ∈ polarFunctions (κ := Empty) Empty.elim p,
      residueMap Empty.elim p ⟨_, h⟩ = a := by
  classical
  have hopen : IsOpen (range p)ᶜ := (finite_range p).isClosed.isOpen_compl
  have hmem : (range p)ᶜ.indicator f ∈ polarFunctions (κ := Empty) Empty.elim p := by
    refine ⟨fun x hx => ((hf x hx).congr_of_eventuallyEq
      (eventually_of_mem (hopen.mem_nhds hx) fun y hy => indicator_of_mem hy f)
      ).mdifferentiableWithinAt, fun j => indicator_of_notMem (by simp) f, fun j => ?_,
      fun k => k.elim⟩
    refine (((ha j).comp (tendsto_chartAt_punctured (p j))).congr' ?_).isBigO_one ℂ
    filter_upwards [eventually_notMem_range j, mem_nhdsWithin_of_mem_nhds
      ((chartAt ℂ (p j)).open_source.mem_nhds (mem_chart_source ℂ (p j)))] with x hx hxs
    simp [indicator_of_mem hx f, (chartAt ℂ (p j)).left_inv hxs]
  refine ⟨hmem, funext fun j => Tendsto.limUnder_eq ((ha j).congr' ?_)⟩
  filter_upwards [(tendsto_chartAt_symm_punctured (p j)).eventually (eventually_notMem_range j)]
    with w hw
  simp [indicator_of_mem hw f]

variable [CompactSpace X]

/-- The values of the holomorphic forms at the points, in the charts there. -/
def formValues (p : ι → X) : holomorphicOneForms X →ₗ[ℂ] ι → ℂ where
  toFun θ j := (θ : atlas ℂ X → ℂ → ℂ) ⟨chartAt ℂ (p j), chart_mem_atlas ℂ (p j)⟩
    (chartAt ℂ (p j) (p j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype ι]

omit [CompactSpace X] [Finite ι] [RiemannSurface X] in
/-- The small circle integrals of simple polar parts against a form. -/
theorem eventually_sum_circleIntegral_eq (p : ι → X) {θ : atlas ℂ X → ℂ → ℂ}
    (hθ : θ ∈ holomorphicOneForms X) (a : ι → ℂ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∑ j, (∮ w in C(chartAt ℂ (p j) (p j), r),
        a j / (w - chartAt ℂ (p j) (p j)) * θ ⟨chartAt ℂ (p j), chart_mem_atlas ℂ (p j)⟩ w) =
      2 * π * Complex.I * ∑ j, a j * θ ⟨chartAt ℂ (p j), chart_mem_atlas ℂ (p j)⟩
        (chartAt ℂ (p j) (p j)) := by
  have hδ : ∀ j, ∃ δ > 0, Metric.closedBall (chartAt ℂ (p j) (p j)) δ ⊆
      (chartAt ℂ (p j)).target := fun j =>
    Metric.nhds_basis_closedBall.mem_iff.1
      ((chartAt ℂ (p j)).open_target.mem_nhds (mem_chart_target ℂ (p j)))
  choose δ hδ hsub using hδ
  filter_upwards [eventually_all.2 fun j =>
    (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hδ j)))] with r hr
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨hr0, hrδ⟩ := hr j
  have hd : DifferentiableOn ℂ (θ ⟨chartAt ℂ (p j), chart_mem_atlas ℂ (p j)⟩)
      (chartAt ℂ (p j)).target := (hθ _ ⟨chartAt ℂ (p j), chart_mem_atlas ℂ (p j)⟩).1
  have h := ((hd.const_mul (a j)).mono
    ((Metric.closedBall_subset_closedBall hrδ.le).trans (hsub j))).diffContOnCl_ball
    subset_rfl |>.circleIntegral_sub_inv_smul (Metric.mem_ball_self hr0)
  simp only [smul_eq_mul] at h
  rw [← h]
  congr 1
  funext w
  rw [div_eq_inv_mul, mul_assoc]

/-- **The residues are orthogonal to the forms**: the residue theorem for the product of a function
with simple poles and a form. -/
theorem sum_residue_mul_formValues_eq_zero (hp : Function.Injective p)
    (F : polarFunctions node p) (θ : holomorphicOneForms X) :
    ∑ j, residueMap node p F j * formValues p θ j = 0 := by
  classical
  set a := residueMap node p F
  have hθ := sum_circleIntegral_eq_zero (Finset.univ.image p)
    (θ := fun e z => (F : X → ℂ) (e.1.symm z) * (θ : atlas ℂ X → ℂ → ℂ) e z)
    (fun e z hz hzp => (polarFunctions.analyticAt_comp_symm F.2
      (IsManifold.subset_maximalAtlas e.2) hz fun ⟨j, hj⟩ => hzp (Finset.mem_image.2
        ⟨j, Finset.mem_univ j, hj⟩)).mul
      (((θ.2 e e).1).analyticAt (e.1.open_target.mem_nhds hz)))
    fun e e' z hz _ => by
      rw [(θ.2 e e').2.2 z hz, symm_transition e e' hz]
      ring
  have hterm : ∀ j, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (∮ w in C(chartAt ℂ (p j) (p j), r), (F : X → ℂ) ((chartAt ℂ (p j)).symm w) *
          (θ : atlas ℂ X → ℂ → ℂ) ⟨chartAt ℂ (p j), chart_mem_atlas ℂ (p j)⟩ w) =
        ∮ w in C(chartAt ℂ (p j) (p j), r), a j / (w - chartAt ℂ (p j) (p j)) *
          (θ : atlas ℂ X → ℂ → ℂ) ⟨chartAt ℂ (p j), chart_mem_atlas ℂ (p j)⟩ w := by
    intro j
    set c := chartAt ℂ (p j) (p j)
    set η := (θ : atlas ℂ X → ℂ → ℂ) ⟨chartAt ℂ (p j), chart_mem_atlas ℂ (p j)⟩
    obtain ⟨g, hg, hFg⟩ := residueMap_apply F j
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
      (((eventually_nhdsWithin_iff.1 hFg).and hg.eventually_analyticAt).and
        ((chartAt ℂ (p j)).open_target.eventually_mem (mem_chart_target ℂ (p j))))
    filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)]
      with r hr hrδ
    have hin : ∀ v ∈ Metric.closedBall c r,
        DifferentiableAt ℂ g v ∧ DifferentiableAt ℂ η v := fun v hv => by
      obtain ⟨⟨-, hgv⟩, hvt⟩ := hball v (Metric.closedBall_subset_ball hrδ hv)
      exact ⟨hgv.differentiableAt, ((θ.2 _ ⟨chartAt ℂ (p j),
        chart_mem_atlas ℂ (p j)⟩).1 v hvt).differentiableAt
          ((chartAt ℂ (p j)).open_target.mem_nhds hvt)⟩
    have hd : DifferentiableOn ℂ (fun v => g v * η v) (Metric.closedBall c r) := fun v hv =>
      ((hin v hv).1.mul (hin v hv).2).differentiableWithinAt
    have hci : CircleIntegrable (fun v => a j / (v - c) * η v) c r :=
      ContinuousOn.circleIntegrable (le_of_lt hr) fun v hv =>
        ((continuousWithinAt_const.div (continuousWithinAt_id.sub continuousWithinAt_const)
          (sub_ne_zero.2 (Metric.ne_of_mem_sphere hv (ne_of_gt hr)))).mul
            (hin v (Metric.sphere_subset_closedBall hv)).2.continuousAt.continuousWithinAt)
    rw [circleIntegral.integral_congr (le_of_lt hr)
        (g := fun v => a j / (v - c) * η v + g v * η v) fun v hv => ?_,
      circleIntegral.integral_add hci
        ((hd.continuousOn.mono Metric.sphere_subset_closedBall).circleIntegrable (le_of_lt hr)),
      (hd.diffContOnCl_ball subset_rfl).circleIntegral_eq_zero (le_of_lt hr), add_zero]
    simp only
    have hv' : ((F : X → ℂ) ∘ (chartAt ℂ (p j)).symm) v = a j / (v - c) + g v :=
      (hball v (Metric.closedBall_subset_ball hrδ (Metric.sphere_subset_closedBall hv))).1.1
        (Metric.ne_of_mem_sphere hv (ne_of_gt hr))
    rw [← add_mul, ← hv', Function.comp_apply]
  obtain ⟨r, ⟨h1, h2⟩, h3⟩ :=
    ((hθ.and (eventually_sum_circleIntegral_eq p θ.2 a)).and (eventually_all.2 hterm)).exists
  rw [Finset.sum_image fun i _ j _ h => hp h, Finset.sum_congr rfl fun j _ => h3 j, h2,
    mul_eq_zero] at h1
  exact h1.resolve_left (by simp [Real.pi_ne_zero, Complex.I_ne_zero])

/-- **Residues.**  They are the vectors orthogonal to the values of all holomorphic forms. -/
theorem exists_residue_eq_iff (hp : Function.Injective p) (a : ι → ℂ) :
    (∃ F : polarFunctions (κ := Empty) Empty.elim p, residueMap Empty.elim p F = a) ↔
      ∀ θ : holomorphicOneForms X, ∑ j, a j * formValues p θ j = 0 := by
  refine ⟨fun ⟨F, hF⟩ θ => hF ▸ sum_residue_mul_formValues_eq_zero hp F θ, fun h => ?_⟩
  classical
  obtain ⟨f, _, hfd, hf⟩ := exists_principalParts (Finset.univ.image p)
    (fun y w => Function.extend p a 0 y / (w - chartAt ℂ y y)) (fun y _ => by fun_prop)
    fun θ hθ => (eventually_sum_circleIntegral_eq p hθ a).mono fun r hr => by
      rw [Finset.sum_image fun i _ j _ h => hp h]
      simp only [hp.extend_apply]
      rw [hr, show ∑ j, a j * θ ⟨chartAt ℂ (p j), chart_mem_atlas ℂ (p j)⟩
        (chartAt ℂ (p j) (p j)) = 0 from h ⟨θ, hθ⟩, mul_zero]
  obtain ⟨hm, hres⟩ := indicator_mem_polarFunctions (p := p)
    (fun x hx => hfd x fun hx' => hx (by simpa using hx')) fun j => by
      obtain ⟨g, hg, hfg⟩ := hf (p j) (Finset.mem_image.2 ⟨j, Finset.mem_univ j, rfl⟩)
      simp only [hp.extend_apply] at hfg
      exact tendsto_mul_of_principalPart hg.continuousAt hfg
  exact ⟨⟨_, hm⟩, hres⟩

omit [Fintype ι] [CompactSpace X] [RiemannSurface X] in
/-- Every component has a point off a finite set of points. -/
theorem exists_mem_connectedComponent_notMem {S : Set X} (hS : S.Finite) (x : X) :
    ∃ y ∈ connectedComponent x, y ∉ S := by
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  set φ := chartAt ℂ x
  have ho : IsOpen (φ '' (φ.source ∩ connectedComponent x)) :=
    φ.isOpen_image_of_subset_source (φ.open_source.inter isOpen_connectedComponent)
      inter_subset_left
  have hinf : (φ '' (φ.source ∩ connectedComponent x)).Infinite :=
    infinite_of_mem_nhds (φ x)
      (ho.mem_nhds (mem_image_of_mem _ ⟨mem_chart_source ℂ x, mem_connectedComponent⟩))
  obtain ⟨y, hy, hyS⟩ := ((hinf.of_image _).sdiff hS).nonempty
  exact ⟨y, hy.2, hyS⟩

variable (p) in
/-- A choice of value on each component gives a function of the space, zero at the points. -/
def componentFunctions :
    (ConnectedComponents X → ℂ) →ₗ[ℂ] polarFunctions (κ := Empty) Empty.elim p where
  toFun g := ⟨(range p)ᶜ.indicator fun x => g x, by
    have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
    obtain ⟨h, -⟩ := indicator_mem_polarFunctions (f := fun x => g x) (p := p) (a := 0)
      (fun x _ => (mdifferentiableAt_const (c := g x)).congr_of_eventuallyEq
        (eventually_of_mem (isOpen_connectedComponent.mem_nhds mem_connectedComponent)
          fun y hy => congrArg g (ConnectedComponents.coe_eq_coe'.2 hy)))
      fun j => by
        refine tendsto_mul_of_principalPart (g := fun _ => g (p j)) continuousAt_const ?_
        filter_upwards [(tendsto_chartAt_symm_punctured (p j)).eventually
          (mem_nhdsWithin_of_mem_nhds (isOpen_connectedComponent.mem_nhds
            mem_connectedComponent))] with w hw
        rw [Pi.zero_apply, zero_div, zero_add]
        exact congrArg g (ConnectedComponents.coe_eq_coe'.2 hw)
    exact h⟩
  map_add' g g' := Subtype.ext (indicator_add (range p)ᶜ _ _)
  map_smul' r g := Subtype.ext (indicator_const_smul (range p)ᶜ r _)

/-- The functions without residues are given by values on the components. -/
theorem range_componentFunctions :
    LinearMap.range (componentFunctions p) =
      LinearMap.ker (residueMap (κ := Empty) Empty.elim p) := by
  classical
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  refine le_antisymm ?_ fun F hF => ?_
  · rintro _ ⟨g, rfl⟩
    refine funext fun j => Tendsto.limUnder_eq
      (tendsto_mul_of_principalPart (g := fun _ => g (p j)) continuousAt_const ?_)
    filter_upwards [(tendsto_chartAt_symm_punctured (p j)).eventually
      ((eventually_notMem_range j).and (mem_nhdsWithin_of_mem_nhds
        (isOpen_connectedComponent.mem_nhds mem_connectedComponent)))] with w hw
    rw [Pi.zero_apply, zero_div, zero_add]
    exact (indicator_of_mem hw.1 fun x : X => g x).trans
      (congrArg g (ConnectedComponents.coe_eq_coe'.2 hw.2))
  -- without residues the limits at the points extend the function
  let G : X → ℂ := fun x => limUnder (𝓝[≠] x) (F : X → ℂ)
  have hd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G ∧ ∀ x ∉ range p, G x = (F : X → ℂ) x := by
    have hnb : ∀ x : X, (𝓝[≠] x).NeBot := fun x => by
      refine ⟨fun hbot => ?_⟩
      obtain ⟨U, hU, hUe⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
        (hbot ▸ mem_bot : ∅ ∈ 𝓝[≠] x)
      obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.1 hU
      have h1 : IsOpen ({x} : Set X) := by
        rwa [show ({x} : Set X) = V from (Subset.antisymm (singleton_subset_iff.2 hxV)
          fun z hz => by_contra fun hne => hUe ⟨hVU hz, hne⟩)]
      have h2 := (chartAt ℂ x).isOpen_image_of_subset_source h1
        (singleton_subset_iff.2 (mem_chart_source ℂ x))
      rw [image_singleton] at h2
      exact not_isOpen_singleton _ h2
    have hoff : ∀ x ∉ range p, G x = (F : X → ℂ) x := fun x hx =>
      (((F.2.1.continuousOn).continuousAt
        ((finite_range p).isClosed.isOpen_compl.mem_nhds hx)).tendsto.mono_left
          nhdsWithin_le_nhds).limUnder_eq
    refine ⟨fun x => ?_, hoff⟩
    by_cases hx : x ∈ range p
    · obtain ⟨j, rfl⟩ := hx
      set φ := chartAt ℂ (p j)
      obtain ⟨g, hg, hFg⟩ := residueMap_apply F j
      have hres : residueMap (κ := Empty) Empty.elim p F j = 0 := congrFun hF j
      have hev : ∀ᶠ y in 𝓝[≠] p j, (F : X → ℂ) y = g (φ y) := by
        filter_upwards [(tendsto_chartAt_punctured (p j)).eventually hFg, mem_nhdsWithin_of_mem_nhds
          (φ.open_source.mem_nhds (mem_chart_source ℂ (p j)))] with y hy hys
        rw [← φ.left_inv hys]
        simpa [hres, φ.right_inv (φ.map_source hys)] using hy
      have hgd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y => g (φ y)) (p j) :=
        (mdifferentiableAt_iff_differentiableAt.2 hg.differentiableAt).comp (p j)
          ((contMDiffAt_of_mem_maximalAtlas (n := ω) (IsManifold.chart_mem_maximalAtlas (p j))
            (mem_chart_source ℂ (p j))).mdifferentiableAt (by simp))
      refine hgd.congr_of_eventuallyEq ?_
      have h0 : G (p j) = g (φ (p j)) :=
        ((hgd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
          (hev.mono fun y hy => hy.symm)).limUnder_eq
      filter_upwards [eventually_nhdsWithin_iff.1 hev,
        ((finite_range p).sdiff (t := {p j})).isClosed.isOpen_compl.mem_nhds
          (fun h => h.2 rfl)] with y hy hyr
      by_cases he : y = p j
      · rw [he, h0]
      · rw [hoff y fun h => hyr ⟨h, he⟩, hy he]
    · exact ((F.2.1 x hx).mdifferentiableAt
        ((finite_range p).isClosed.isOpen_compl.mem_nhds hx)).congr_of_eventuallyEq
        (eventually_of_mem ((finite_range p).isClosed.isOpen_compl.mem_nhds hx) hoff)
  refine ⟨fun K => G K.out, Subtype.ext (funext fun x => ?_)⟩
  by_cases hx : x ∈ range p
  · obtain ⟨j, rfl⟩ := hx
    refine Eq.trans ?_ (F.2.2.1 j).symm
    exact indicator_of_notMem (s := (range p)ᶜ) (fun h => h ⟨j, rfl⟩)
      fun y : X => (fun K : ConnectedComponents X => G K.out) y
  · refine (indicator_of_mem (show x ∈ (range p)ᶜ from hx)
      fun y : X => (fun K : ConnectedComponents X => G K.out) y).trans (Eq.trans ?_ (hd.2 x hx))
    exact hd.1.isLocallyConstant.apply_eq_of_isPreconnected isPreconnected_connectedComponent
      (ConnectedComponents.coe_eq_coe'.1 (Quotient.out_eq _)) mem_connectedComponent

omit [Fintype ι] [CompactSpace X] in
/-- A function given by values on the components determines them. -/
theorem componentFunctions_injective : Function.Injective (componentFunctions p) := by
  refine fun g g' h => funext fun K => ?_
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
  obtain ⟨y, hy, hyp⟩ := exists_mem_connectedComponent_notMem (finite_range p) x
  have he := congrFun (congrArg Subtype.val h) y
  simp only [componentFunctions, LinearMap.coe_mk, AddHom.coe_mk,
    indicator_of_mem (show y ∈ (range p)ᶜ from hyp)] at he
  rwa [ConnectedComponents.coe_eq_coe'.2 hy] at he

omit [Fintype ι] [Finite ι] [RiemannSurface X] [CompactSpace X] in
/-- The points of the space with no pairs glued are all functions with simple poles. -/
theorem polarFunctions_le_unglued :
    polarFunctions node p ≤ polarFunctions (κ := Empty) Empty.elim p :=
  fun _ hF => ⟨hF.1, hF.2.1, hF.2.2.1, fun k => k.elim⟩

variable (node p) in
/-- The differences of the values at glued points. -/
def nodeDifferences : polarFunctions (κ := Empty) Empty.elim p →ₗ[ℂ] κ → ℂ :=
  LinearMap.pi fun k => ((LinearMap.proj (node k).1 : (X → ℂ) →ₗ[ℂ] ℂ) -
    LinearMap.proj (node k).2).comp (Submodule.subtype _)

omit [Fintype ι] [Finite ι] [RiemannSurface X] [CompactSpace X] in
/-- The functions on the glued surface are those with no differences. -/
theorem ker_nodeDifferences :
    LinearMap.ker (nodeDifferences node p) =
      (polarFunctions node p).comap (Submodule.subtype _) := by
  ext F
  refine ⟨fun h => ⟨F.2.1, F.2.2.1, F.2.2.2.1, fun k => sub_eq_zero.1 (congrFun h k)⟩,
    fun h => funext fun k => sub_eq_zero.2 (h.2.2.2 k)⟩

/-- The functions with simple poles and their residues. -/
theorem finrank_polarFunctions_unglued_eq :
    FiniteDimensional ℂ (polarFunctions (κ := Empty) Empty.elim p) ∧
      finrank ℂ (LinearMap.range (residueMap (κ := Empty) Empty.elim p)) +
          Nat.card (ConnectedComponents X) =
        finrank ℂ (polarFunctions (κ := Empty) Empty.elim p) := by
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  have : Finite (ConnectedComponents X) := finite_of_compact_of_discrete
  have : Fintype (ConnectedComponents X) := Fintype.ofFinite _
  set R := residueMap (κ := Empty) Empty.elim p
  have hk : Module.Finite ℂ (LinearMap.ker R) := by
    rw [← range_componentFunctions]
    infer_instance
  have hq : Module.Finite ℂ (polarFunctions (κ := Empty) Empty.elim p ⧸ LinearMap.ker R) :=
    Module.Finite.equiv R.quotKerEquivRange.symm
  have hfin := Module.Finite.of_submodule_quotient (LinearMap.ker R)
  refine ⟨hfin, ?_⟩
  rw [← R.finrank_range_add_finrank_ker, ← range_componentFunctions,
    LinearMap.finrank_range_of_inj componentFunctions_injective, Module.finrank_pi,
    Nat.card_eq_fintype_card]

/-- **The surface without glued points.**  The dimension of the space and the rank of the values
of the holomorphic forms add up to the numbers of points and of components. -/
theorem finrank_polarFunctions_add_finrank_formValues (hp : Function.Injective p) :
    finrank ℂ (polarFunctions (κ := Empty) Empty.elim p) +
        finrank ℂ (LinearMap.range (formValues p)) =
      Fintype.card ι + Nat.card (ConnectedComponents X) := by
  classical
  obtain ⟨-, h⟩ := finrank_polarFunctions_unglued_eq (p := p)
  let T : (ι → ℂ) →ₗ[ℂ] Module.Dual ℂ (holomorphicOneForms X) :=
    (formValues p).dualMap ∘ₗ (dotProductEquiv ℂ ι).toLinearMap
  have hT : LinearMap.range (residueMap (κ := Empty) Empty.elim p) = LinearMap.ker T := by
    ext a
    rw [LinearMap.mem_range, exists_residue_eq_iff hp, LinearMap.mem_ker, LinearMap.ext_iff]
    rfl
  have h1 := T.finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
    LinearMap.finrank_range_dualMap_eq_finrank_range, Module.finrank_pi, ← hT] at h1
  omega

omit [Fintype ι] in
/-- The space of the glued surface is finite-dimensional. -/
instance : FiniteDimensional ℂ (polarFunctions node p) := by
  have := (finrank_polarFunctions_unglued_eq (p := p)).1
  exact Module.Finite.of_injective (Submodule.inclusion polarFunctions_le_unglued)
    (Submodule.inclusion_injective _)

/-- The dimension of the glued surface's space, with the two ranks. -/
theorem finrank_polarFunctions_add (hp : Function.Injective p) :
    finrank ℂ (polarFunctions node p) + finrank ℂ (LinearMap.range (nodeDifferences node p)) +
        finrank ℂ (LinearMap.range (formValues p)) =
      Fintype.card ι + Nat.card (ConnectedComponents X) := by
  have := (finrank_polarFunctions_unglued_eq (p := p)).1
  have h := (nodeDifferences node p).finrank_range_add_finrank_ker
  rw [ker_nodeDifferences,
    (Submodule.comapSubtypeEquivOfLe polarFunctions_le_unglued).finrank_eq] at h
  have := finrank_polarFunctions_add_finrank_formValues hp
  omega

variable [Fintype κ]

/-- **The Riemann inequality.** -/
theorem le_finrank_polarFunctions (hp : Function.Injective p) :
    Fintype.card ι + Nat.card (ConnectedComponents X) ≤
      finrank ℂ (polarFunctions node p) + finrank ℂ (holomorphicOneForms X) + Fintype.card κ := by
  have := finrank_polarFunctions_add (node := node) hp
  have h1 := (LinearMap.range (nodeDifferences node p)).finrank_le
  have h2 := (formValues p).finrank_range_le
  rw [Module.finrank_pi] at h1
  omega

/-- **Equality**, when the forms are determined by their values at the points and the conditions
of the pairs are independent. -/
theorem finrank_polarFunctions_eq (hp : Function.Injective p)
    (hforms : Function.Injective (formValues p))
    (hnodes : Function.Surjective (nodeDifferences node p)) :
    finrank ℂ (polarFunctions node p) + finrank ℂ (holomorphicOneForms X) + Fintype.card κ =
      Fintype.card ι + Nat.card (ConnectedComponents X) := by
  have := finrank_polarFunctions_add (node := node) hp
  rw [LinearMap.range_eq_top.2 hnodes, finrank_top, Module.finrank_pi,
    LinearMap.finrank_range_of_inj hforms] at this
  omega

end StableMappingClass.Moduli
