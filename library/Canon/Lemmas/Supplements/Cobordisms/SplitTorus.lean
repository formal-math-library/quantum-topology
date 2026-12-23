/-
The flat four-torus with charts on the line times three-space.
-/
import Canon.Lemmas.TopologicalTheories.Excision.DivCurl
import Canon.Lemmas.TopologicalTheories.Excision.SkewTriples
import Canon.Lemmas.Supplements.Cobordisms.PolarCharts
import Canon.Lemmas.Supplements.Cobordisms.ProductConnection
import Canon.Lemmas.Manifold.FlatTorus

/-!
# The four-torus with charts on the line times space

The flat four-torus is a bifold without singular points.  Here it is charted on the line times
three-space, as cobordisms of 3-manifolds are.  Its forms with values in the trivial adjoint bundle
are smooth periodic functions on space with skew values, and the first order operators on them are
the divergence and the curl of these.

## Main definitions

* `Supplements.SplitTorus`: the torus, with `Supplements.SplitTorus.atlas` and
  `Supplements.SplitTorus.metric`.
* `Supplements.SplitTorus.oneForm`, `Supplements.SplitTorus.value`: forms from periodic
  functions.

## Main results

* `Supplements.SplitTorus.exists_oneForm`, `Supplements.SplitTorus.exists_value`: all forms are
  of this kind.
* `Supplements.SplitTorus.solves_constantForm_iff`,
  `Supplements.SplitTorus.existsUnique_constantForm`: the kernel and the cokernel of the linearised
  equation of instantons at the product connection are the constants.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb InstantonWeb.FlatModel InstantonWeb.CylinderModel
open EllipticTorus (IsPeriodic partialAlong IsSmoothPeriodic divCurl)
open FarTopology.Excision.FourTorus (ofTriple toTriple toTriple_ofTriple ofTriple_toTriple
  star_ofTriple sdMatrix sdMatrix_swap)

noncomputable section

namespace Supplements

/-- The four-torus, to be charted on the line times space. -/
def SplitTorus : Type := Manifold.FlatTorus 4

namespace SplitTorus

instance : TopologicalSpace SplitTorus := inferInstanceAs (TopologicalSpace (Manifold.FlatTorus 4))

instance : CompactSpace SplitTorus := inferInstanceAs (CompactSpace (Manifold.FlatTorus 4))

/-! ### The bifold -/

/-- The covering by four-space. -/
def cover (z : Coord 4) : SplitTorus := Manifold.FlatTorus.proj z

/-- Points over one point of the torus differ by whole periods. -/
theorem cover_eq_iff {x y : Coord 4} : cover x = cover y ↔ ∀ k, ∃ n : ℤ, y k - x k = n :=
  Manifold.FlatTorus.proj_eq_proj_iff

/-- Points over one point are exchanged by a translation of the covering. -/
theorem cover_add_sub {x y : Coord 4} (h : cover x = cover y) (z : Coord 4) :
    cover (z + (y - x)) = cover z :=
  Manifold.FlatTorus.exists_translation h z

/-- The covering by the line times space. -/
theorem isLocalHomeomorph_cover : IsLocalHomeomorph (cover ∘ splitTime.symm) :=
  Manifold.FlatTorus.isLocalHomeomorph_proj.comp splitTime.symm.isLocalHomeomorph

/-- Its section. -/
theorem cover_lift : Function.RightInverse (splitTime ∘ Manifold.FlatTorus.lift (d := 4))
    (cover ∘ splitTime.symm) := fun q =>
  (congrArg cover (splitTime.symm_apply_apply _)).trans (Manifold.FlatTorus.proj_lift q)

instance : ChartedSpace (ModelProd ℝ (Coord 3)) SplitTorus :=
  isLocalHomeomorph_cover.chartedSpaceOfRightInverse cover_lift

/-- The covering by four-space is a local diffeomorphism. -/
theorem isLocalDiffeomorph_cover :
    IsLocalDiffeomorph 𝓘(ℝ, Coord 4) lineModel ∞ cover := fun z => by
  have e : (cover ∘ splitTime.symm) ∘ splitDiffeomorph = cover :=
    funext fun y => congrArg cover (splitTime.symm_apply_apply y)
  have h : IsLocalDiffeomorph lineModel lineModel ∞ (cover ∘ splitTime.symm) :=
    isLocalHomeomorph_cover.isLocalDiffeomorph_of_chartedSpaceOfRightInverse cover_lift rfl
      fun x y hxy => ⟨fun p => splitDiffeomorph (splitDiffeomorph.symm p +
          (splitDiffeomorph.symm y - splitDiffeomorph.symm x)),
        (splitDiffeomorph.contMDiff.comp (((contDiff_id.add contDiff_const).contMDiff).comp
          splitDiffeomorph.symm.contMDiff)).contMDiffAt, by simp,
        Eventually.of_forall fun p => (congrArg cover (splitTime.symm_apply_apply _)).trans
          (cover_add_sub hxy _)⟩
  exact e ▸ IsLocalDiffeomorphAt.comp _ _ (splitDiffeomorph.isLocalDiffeomorph z)
    (h (splitDiffeomorph z))

/-- Points over one point less than half a period apart are equal. -/
theorem eq_of_cover_eq {x y : Coord 4} (h : cover x = cover y) (hd : dist x y < 1 / 2) :
    x = y := by
  refine coord_ext fun k => ?_
  obtain ⟨n, hn⟩ := cover_eq_iff.1 h k
  have h1 : |y k - x k| < 1 := by
    have := PiLp.norm_apply_le (y - x) k
    rw [← dist_eq_norm, dist_comm] at this
    exact (by simpa using this : |y k - x k| ≤ _).trans_lt (hd.trans (by norm_num))
  rw [hn] at h1
  obtain rfl : n = 0 := Int.abs_lt_one_iff.1 (Int.cast_lt (R := ℝ).1 (by push_cast; exact h1))
  exact (sub_eq_zero.1 (hn.trans Int.cast_zero)).symm

/-- The torus as a bifold, with the covering as charts on balls of radius a quarter. -/
def atlas : BifoldAtlas 4 lineModel SplitTorus ∅ where
  Index := Coord 4
  axes _ := ∅
  card_axes _ := by simp
  domain c := Metric.ball c (1 / 4)
  isOpen_domain _ := Metric.isOpen_ball
  stable_domain _ _ hg _ hx := by simpa [mem_signGroup_empty.1 hg] using hx
  chart _ := cover
  continuousOn_chart _ := Manifold.FlatTorus.continuous_proj.continuousOn
  isOpen_image _ U hU _ := Manifold.FlatTorus.isOpenMap_proj U hU
  chart_eq_iff c x hx y hy := by
    constructor
    · refine fun h => ⟨1, one_mem_signGroup _, ?_⟩
      rw [eq_of_cover_eq h]
      · simp
      · linarith [dist_triangle_right x y c, Metric.mem_ball.1 hx, Metric.mem_ball.1 hy]
    · rintro ⟨g, hg, rfl⟩
      simp [mem_signGroup_empty.1 hg]
  chart_mem_iff _ x _ := by simp [isFree_empty]
  exists_chart m := ⟨Manifold.FlatTorus.lift m, Manifold.FlatTorus.lift m,
    Metric.mem_ball_self (by norm_num), Manifold.FlatTorus.proj_lift m⟩
  contMDiffAt_chart _ x _ _ := (isLocalDiffeomorph_cover x).contMDiffAt
  bijective_mfderiv _ x _ _ :=
    ((isLocalDiffeomorph_cover x).mfderivToContinuousLinearEquiv (by simp)).bijective
  exists_lift c c' x hx y hy h :=
    ⟨Metric.ball c (1 / 4) ∩ (fun z => z + (y - x)) ⁻¹' Metric.ball c' (1 / 4),
      fun z => z + (y - x), Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage (by fun_prop)),
      ⟨hx, by simpa using hy⟩, inter_subset_left, by simp, fun z hz => hz.2, by fun_prop,
      fun r _ => cover_add_sub h r⟩

/-- A change of charts is a translation, so its differential is the identity. -/
theorem jacobian_lift {i j : atlas.Index} {U : Set (Coord 4)} {ψ : Coord 4 → Coord 4}
    (hl : atlas.IsLift i j U ψ) {r : Coord 4} (hr : r ∈ U) : jacobian ψ r = 1 := by
  have hc : ContinuousAt ψ r := hl.2.2.2.1.continuousOn.continuousAt (hl.1.mem_nhds hr)
  have hn : ∀ᶠ q in 𝓝 r, dist (ψ q) (q + (ψ r - r)) < 1 / 2 :=
    (hc.dist (continuousAt_id.add continuousAt_const)).eventually_lt continuousAt_const (by simp)
  have e : ψ =ᶠ[𝓝 r] fun q => q + (ψ r - r) := by
    filter_upwards [hl.1.mem_nhds hr, hn] with q hq hq'
    exact eq_of_cover_eq ((hl.2.2.2.2 q hq).trans
      (cover_add_sub (hl.2.2.2.2 r hr).symm q).symm) hq'
  ext a b
  rw [jacobian, Matrix.of_apply, e.fderiv_eq]
  simp [Matrix.one_apply]

/-- The flat metric. -/
def metric : BifoldMetric atlas where
  gram _ _ := 1
  contDiffOn_gram _ _ _ := contDiffOn_const
  posDef_gram _ _ _ := Matrix.PosDef.one
  gram_lift i j U ψ hl r hr := by simp [jacobian_lift hl hr]

/-! ### Forms -/

/-- Quadruples of functions on space with values in triples. -/
abbrev Components : Type := Fin 4 → (Fin 4 → ℝ) → Fin 3 → ℝ

open Classical in
/-- The 1-form with given components. -/
def oneForm : Components →ₗ[ℝ] FrameOneForm atlas where
  toFun F i z μ := if z ∈ atlas.domain i then ofTriple (F μ z.ofLp) else 0
  map_add' F G := funext fun i => funext fun z => funext fun μ => by
    by_cases hz : z ∈ atlas.domain i <;> simp [hz]
  map_smul' r F := funext fun i => funext fun z => funext fun μ => by
    by_cases hz : z ∈ atlas.domain i <;> simp [hz, smul_zero_end]

/-- Every point is in the middle of a chart. -/
theorem mem_domain_self (z : Coord 4) : z ∈ atlas.domain z := Metric.mem_ball_self (by norm_num)

/-- The components are determined by the form. -/
theorem oneForm_injective : Function.Injective oneForm := fun F G h => by
  funext k x
  have e : ∀ F, oneForm F (WithLp.toLp 2 x) (WithLp.toLp 2 x) k = ofTriple (F k x) := fun F =>
    if_pos (mem_domain_self _)
  have := congrArg toTriple (congrFun (congrFun (congrFun h (WithLp.toLp 2 x)) (WithLp.toLp 2 x)) k)
  rwa [e, e, toTriple_ofTriple, toTriple_ofTriple] at this

/-- Periodic functions take one value at points over one point of the torus. -/
theorem apply_lift {F : Type*} {f : (Fin 4 → ℝ) → F} (hf : IsPeriodic f) {i j : atlas.Index}
    {U : Set (Coord 4)} {ψ : Coord 4 → Coord 4} (hl : atlas.IsLift i j U ψ) {r : Coord 4}
    (hr : r ∈ U) : f (ψ r).ofLp = f r.ofLp := by
  choose n hn using cover_eq_iff.1 (hl.2.2.2.2 r hr).symm
  rw [show (ψ r).ofLp = r.ofLp + fun k => (n k : ℝ) from funext fun k => by simp [← hn k]]
  exact hf _ n

/-- Smooth components are smooth functions on space. -/
theorem contDiff_ofTriple {f : (Fin 4 → ℝ) → Fin 3 → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun z : Coord 4 => ofTriple (f z.ofLp) :=
  ofTriple.contDiff.comp (hf.comp (EuclideanSpace.equiv (Fin 4) ℝ).contDiff)

/-- Smooth periodic components give a 1-form. -/
theorem isOneForm_oneForm {F : Components} (hF : IsSmoothPeriodic F) :
    (trivialBifoldBundle atlas).IsOneForm (oneForm F) := by
  refine ⟨fun i μ => (contDiff_ofTriple (hF μ).2).contDiffOn.congr fun z hz => if_pos hz,
    fun i z hz => funext fun μ => if_neg hz, fun i z μ => ?_, fun i j U ψ hl r hr _ μ => ?_⟩
  · dsimp [oneForm]
    split_ifs
    exacts [star_ofTriple _, by rw [star_zero_end, neg_zero]]
  · have h1 : r ∈ atlas.domain i := hl.2.1 hr
    have h2 : ψ r ∈ atlas.domain j := hl.2.2.1 hr
    simp [trivialBifoldBundle, oneForm, jacobian_lift hl hr, Matrix.one_apply, h1, h2,
      fun ν => apply_lift (hF ν).1 hl hr, zero_smul_end]

/-- A translation by periods changes the charts, not the values of a 1-form. -/
theorem apply_translate {u : FrameOneForm atlas} (hu : (trivialBifoldBundle atlas).IsOneForm u)
    {c c' z p : Coord 4} (hz : z ∈ atlas.domain c) (hz' : z + p ∈ atlas.domain c')
    (hp : ∀ k, ∃ n : ℤ, p k = n) : u c' (z + p) = u c z := by
  funext μ
  have hl : atlas.IsLift c c'
      (atlas.domain c ∩ (fun z => z + p) ⁻¹' atlas.domain c') (fun z => z + p) :=
    ⟨Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage (by fun_prop)), inter_subset_left,
      fun _ hz => hz.2, by fun_prop, fun r _ => cover_eq_iff.2 fun k => by
        obtain ⟨n, hn⟩ := hp k
        exact ⟨-n, by simp [hn]⟩⟩
  have h := hu.2.2.2 c c' _ _ hl z ⟨hz, hz'⟩ (isFree_empty _) μ
  simpa [trivialBifoldBundle, jacobian_lift hl (r := z) ⟨hz, hz'⟩, Matrix.one_apply,
    zero_smul_end] using h

/-- **Every 1-form has smooth periodic components.** -/
theorem exists_oneForm {u : FrameOneForm atlas} (hu : (trivialBifoldBundle atlas).IsOneForm u) :
    ∃ F, IsSmoothPeriodic F ∧ u = oneForm F := by
  let e := (EuclideanSpace.equiv (Fin 4) ℝ).symm
  have hG : ∀ (c z : Coord 4), z ∈ atlas.domain c → u z z = u c z := fun c z hz => by
    simpa using apply_translate hu (c := c) (c' := z) (p := 0) hz
      (by simpa using mem_domain_self z) fun k => ⟨0, by simp⟩
  refine ⟨fun μ x => toTriple (u (e x) (e x) μ), fun μ => ⟨fun x n => ?_, ?_⟩, ?_⟩
  · have h := apply_translate hu (c := e x) (c' := e (x + fun k => (n k : ℝ))) (z := e x)
      (p := e fun k => (n k : ℝ)) (mem_domain_self _)
      (by rw [← map_add]; exact mem_domain_self _) fun k => ⟨n k, rfl⟩
    rw [← map_add] at h
    exact congrArg toTriple (congrFun h μ)
  · refine ContDiff.comp (g := fun z : Coord 4 => toTriple (u z z μ)) ?_ e.contDiff
    refine contDiff_iff_contDiffAt.2 fun c => (toTriple.contDiff.contDiffAt.comp c
      ((hu.1 c μ).contDiffAt ((atlas.isOpen_domain c).mem_nhds
        (mem_domain_self c)))).congr_of_eventuallyEq ?_
    filter_upwards [(atlas.isOpen_domain c).mem_nhds (mem_domain_self c)] with z hz
    exact congrArg toTriple (congrFun (hG c z hz) μ)
  · funext c z μ
    by_cases hz : z ∈ atlas.domain c
    · exact ((congrFun (hG c z hz) μ).symm.trans (ofTriple_toTriple (hu.2.2.1 _ _ _)).symm).trans
        (if_pos hz).symm
    · exact (congrFun (hu.2.1 c z hz) μ).trans (if_neg hz).symm

/-- The section and the self-dual 2-form whose components are those of a 1-form: the first one, and
the others as those with the index `0`. -/
def value : FrameOneForm atlas →ₗ[ℝ] FrameZeroForm atlas × FrameTwoForm atlas where
  toFun u := (fun i z => u i z 0, fun i z => sdMatrix (u i z 1) (u i z 2) (u i z 3))
  map_add' u v := Prod.ext rfl (funext fun i => funext fun z => funext fun μ => funext fun ν => by
    fin_cases μ <;> fin_cases ν <;> simp [sdMatrix] <;> abel)
  map_smul' r u := Prod.ext rfl (funext fun i => funext fun z => funext fun μ => funext fun ν => by
    fin_cases μ <;> fin_cases ν <;> simp [sdMatrix, smul_zero_end])

/-- They are smooth forms. -/
theorem value_spec {u : FrameOneForm atlas} (hu : (trivialBifoldBundle atlas).IsOneForm u) :
    (trivialBifoldBundle atlas).IsZeroForm (value u).1 ∧
      (trivialBifoldBundle atlas).IsTwoForm (value u).2 := by
  have ht : ∀ (i j : atlas.Index) (U : Set (Coord 4)) (ψ : Coord 4 → Coord 4),
      atlas.IsLift i j U ψ → ∀ r ∈ U, u j (ψ r) = u i r := fun i j U ψ hl r hr => funext fun μ => by
    simpa [trivialBifoldBundle, jacobian_lift hl hr, Matrix.one_apply, zero_smul_end] using
      hu.2.2.2 i j U ψ hl r hr (isFree_empty _) μ
  refine ⟨⟨fun i => hu.1 i 0, fun i z hz => congrFun (hu.2.1 i z hz) 0, fun i z => hu.2.2.1 i z 0,
      fun i j U ψ hl r hr _ => ?_⟩,
    ⟨fun i μ ν => ?_, fun i z hz => ?_, fun i z μ ν => ?_, fun i z μ ν => sdMatrix_swap _ _ _ μ ν,
      fun i j U ψ hl r hr _ μ ν => ?_⟩⟩
  · simp [trivialBifoldBundle, value, ht i j U ψ hl r hr]
  · fin_cases μ <;> fin_cases ν <;> simp [value, sdMatrix] <;>
      first
        | exact contDiffOn_const
        | exact hu.1 i _
        | exact (hu.1 i _).neg
  · funext μ ν
    fin_cases μ <;> fin_cases ν <;> simp [value, sdMatrix, hu.2.1 i z hz]
  · have hs : ∀ k, star (-u i z k) = u i z k := fun k =>
      (star_neg (u i z k)).trans (neg_eq_iff_eq_neg.2 (hu.2.2.1 i z k))
    fin_cases μ <;> fin_cases ν <;> simp [value, sdMatrix, hu.2.2.1 i z, hs, star_zero_end]
  · simp [trivialBifoldBundle, value, ht i j U ψ hl r hr, jacobian_lift hl hr, Matrix.one_apply,
      zero_smul_end]

/-- All pairs of a section and a form that is self-dual in flat coordinates are of this kind. -/
theorem exists_value {v : FrameZeroForm atlas × FrameTwoForm atlas}
    (h0 : (trivialBifoldBundle atlas).IsZeroForm v.1)
    (h2 : (trivialBifoldBundle atlas).IsTwoForm v.2)
    (hsd : ∀ i, ∀ z ∈ atlas.domain i, ∀ μ ν,
      sdMatrix (v.2 i z 0 1) (v.2 i z 0 2) (v.2 i z 0 3) μ ν = v.2 i z μ ν) :
    ∃ u, (trivialBifoldBundle atlas).IsOneForm u ∧ v = value u := by
  refine ⟨fun i z => ![v.1 i z, v.2 i z 0 1, v.2 i z 0 2, v.2 i z 0 3],
    ⟨fun i k => ?_, fun i z hz => funext fun k => ?_, fun i z k => ?_,
      fun i j U ψ hl r hr hf k => ?_⟩,
    Prod.ext rfl (funext fun i => funext fun z => funext fun μ => funext fun ν => ?_)⟩
  · fin_cases k
    exacts [h0.1 i, h2.1 i 0 1, h2.1 i 0 2, h2.1 i 0 3]
  · fin_cases k <;> simp [h0.2.1 i z hz, h2.2.1 i z hz]
  · fin_cases k <;> simp [h0.2.2.1, h2.2.2.1]
  · have a0 := h0.2.2.2 i j U ψ hl r hr hf
    have a2 := fun ν => h2.2.2.2.2 i j U ψ hl r hr hf 0 ν
    simp [trivialBifoldBundle, jacobian_lift hl hr, Matrix.one_apply, zero_smul_end] at a0 a2
    fin_cases k <;>
      simp [trivialBifoldBundle, jacobian_lift hl hr, Matrix.one_apply, zero_smul_end, a0, a2]
  · by_cases hz : z ∈ atlas.domain i
    · exact (hsd i z hz μ ν).symm
    · simp only [value]
      fin_cases μ <;> fin_cases ν <;> simp [sdMatrix, h2.2.1 i z hz]

/-! ### Operators -/

/-- The components of the covariant derivatives of a 1-form with differentiable components. -/
theorem pderiv_oneForm {F : Components} (hF : ∀ ν, Differentiable ℝ (F ν)) {i : atlas.Index}
    {z : Coord 4} (hz : z ∈ atlas.domain i) (μ ν : Fin 4) :
    pderiv μ (fun y => oneForm F i y ν) z = ofTriple (partialAlong μ (F ν) z.ofLp) := by
  have he : (fun y => oneForm F i y ν) =ᶠ[𝓝 z] fun y => ofTriple (F ν y.ofLp) := by
    filter_upwards [(atlas.isOpen_domain i).mem_nhds hz] with y hy using if_pos hy
  rw [pderiv, he.fderiv_eq]
  have h := (ofTriple.hasFDerivAt.comp z
    ((hF ν z.ofLp).hasFDerivAt.comp z (EuclideanSpace.equiv (Fin 4) ℝ).hasFDerivAt))
  erw [h.fderiv]
  rfl

/-- At the product connection the covariant derivative is the exterior derivative. -/
theorem covCurl_zero_apply (u : FrameOneForm atlas) (i : atlas.Index) (z : Coord 4)
    (μ ν : Fin 4) :
    covCurl 0 u i z μ ν = pderiv μ (fun y => u i y ν) z - pderiv ν (fun y => u i y μ) z := by
  simp [covCurl]

/-- At the product connection the adjoint is minus the divergence. -/
theorem covAdjoint_zero_apply (u : FrameOneForm atlas) (i : atlas.Index) (z : Coord 4) :
    covAdjoint metric 0 u i z = -∑ μ, pderiv μ (fun y => u i y μ) z := by
  have e : ∀ μ, raised metric u i μ = fun y => u i y μ := fun μ => funext fun y => by
    simp [raised, metric, Matrix.one_apply, zero_smul_end]
  simp [covAdjoint, e, show metric.gram i z = 1 from rfl]

/-- The linearised equation of instantons at the product connection, in flat coordinates: the
divergence of the 1-form `u` is minus the first component of `v`, and the self-dual part of its
differential has the other components with the index `0`. -/
def Solves (u v : FrameOneForm atlas) : Prop :=
  ∀ i, ∀ z ∈ atlas.domain i, covAdjoint metric 0 u i z = v i z 0 ∧
    (2 : ℝ)⁻¹ • (covCurl 0 u i z 0 1 + covCurl 0 u i z 2 3) = v i z 1 ∧
    (2 : ℝ)⁻¹ • (covCurl 0 u i z 0 2 - covCurl 0 u i z 1 3) = v i z 2 ∧
    (2 : ℝ)⁻¹ • (covCurl 0 u i z 0 3 + covCurl 0 u i z 1 2) = v i z 3

/-- The factors between the equation and the divergence with the curl. -/
def factor (k : Fin 4) : ℝ := if k = 0 then -1 else 2

/-- On components the equation is that of the divergence and the curl. -/
theorem solves_iff {F g : Components} (hF : ∀ ν, Differentiable ℝ (F ν)) :
    Solves (oneForm F) (oneForm g) ↔ ∀ k x, divCurl F k x = factor k • g k x := by
  have hi : Function.Injective ofTriple := Function.LeftInverse.injective toTriple_ofTriple
  have key : ∀ i, ∀ z ∈ atlas.domain i, (covAdjoint metric 0 (oneForm F) i z = oneForm g i z 0 ∧
      (2 : ℝ)⁻¹ • (covCurl 0 (oneForm F) i z 0 1 + covCurl 0 (oneForm F) i z 2 3) =
        oneForm g i z 1 ∧
      (2 : ℝ)⁻¹ • (covCurl 0 (oneForm F) i z 0 2 - covCurl 0 (oneForm F) i z 1 3) =
        oneForm g i z 2 ∧
      (2 : ℝ)⁻¹ • (covCurl 0 (oneForm F) i z 0 3 + covCurl 0 (oneForm F) i z 1 2) =
        oneForm g i z 3) ↔ ∀ k, divCurl F k z.ofLp = factor k • g k z.ofLp := by
    intro i z hz
    have hg : ∀ k, oneForm g i z k = ofTriple (g k z.ofLp) := fun k => if_pos hz
    simp only [covAdjoint_zero_apply, covCurl_zero_apply, pderiv_oneForm hF hz, hg, ← map_neg,
      ← map_sub, ← map_add, ← map_smul, ← map_sum, hi.eq_iff]
    have h4 : ∀ P : Fin 4 → Prop, (∀ k, P k) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := fun P =>
      ⟨fun h => ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ k => by fin_cases k <;> assumption⟩
    rw [h4]
    refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
    · rw [neg_eq_iff_eq_neg, Fin.sum_univ_four]
      simp [divCurl, factor]
    all_goals
      rw [inv_smul_eq_iff₀ two_ne_zero]
      refine Eq.congr ?_ (by simp [factor])
      simp [divCurl]
      abel
  constructor
  · intro h k x
    exact (key _ _ (mem_domain_self (WithLp.toLp 2 x))).1 (h _ _ (mem_domain_self _)) k
  · exact fun h i z hz => (key i z hz).2 fun k => h k _

/-! ### Solutions -/

/-- The 1-form with constant components. -/
def constantForm : (Fin 4 → Fin 3 → ℝ) →ₗ[ℝ] FrameOneForm atlas :=
  oneForm ∘ₗ { toFun a := fun k _ => a k, map_add' _ _ := rfl, map_smul' _ _ := rfl }

/-- Constants are smooth and periodic. -/
theorem isSmoothPeriodic_const (a : Fin 4 → Fin 3 → ℝ) :
    IsSmoothPeriodic fun k (_ : Fin 4 → ℝ) => a k := fun _ => ⟨fun _ _ => rfl, contDiff_const⟩

/-- It is a 1-form. -/
theorem isOneForm_constantForm (a : Fin 4 → Fin 3 → ℝ) :
    (trivialBifoldBundle atlas).IsOneForm (constantForm a) :=
  isOneForm_oneForm (isSmoothPeriodic_const a)

/-- The constants are determined by the form. -/
theorem constantForm_injective : Function.Injective constantForm := fun _ _ h =>
  funext fun k => congrFun (congrFun (oneForm_injective h) k) 0

/-- The factors are not zero. -/
theorem factor_ne_zero (k : Fin 4) : factor k ≠ 0 := by
  unfold factor
  split_ifs <;> norm_num

/-- **The kernel** of the linearised equation consists of the constants, and no constant but zero is
reached. -/
theorem solves_constantForm_iff {u : FrameOneForm atlas}
    (hu : (trivialBifoldBundle atlas).IsOneForm u) {a : Fin 4 → Fin 3 → ℝ} :
    Solves u (constantForm a) ↔ a = 0 ∧ ∃ b, u = constantForm b := by
  obtain ⟨F, hF, rfl⟩ := exists_oneForm hu
  rw [constantForm, LinearMap.comp_apply, solves_iff fun ν => (hF ν).2.differentiable (by simp)]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := EllipticTorus.eq_const_of_divCurl_eq hF (m := fun k => factor k • a k) h
    exact ⟨funext fun k => (smul_eq_zero.1 (congrFun h2 k)).resolve_left (factor_ne_zero k),
      fun k => F k 0, congrArg oneForm (funext fun k => funext (h1 k))⟩
  · rintro ⟨rfl, b, hb⟩ k x
    obtain rfl : F = fun k _ => b k := oneForm_injective hb
    fin_cases k <;> simp [divCurl, EllipticTorus.partialAlong_const]

/-- **The cokernel** of the linearised equation: every right hand side is reached after one constant
is taken away, and only after this one. -/
theorem existsUnique_constantForm {v : FrameOneForm atlas}
    (hv : (trivialBifoldBundle atlas).IsOneForm v) :
    ∃! a, ∃ u, (trivialBifoldBundle atlas).IsOneForm u ∧ Solves u (v - constantForm a) := by
  obtain ⟨g, hg, rfl⟩ := exists_oneForm hv
  have hs : ∀ {F}, IsSmoothPeriodic F → ∀ a, Solves (oneForm F) (oneForm g - constantForm a) ↔
      ∀ k x, divCurl F k x = factor k • (g k x - a k) := fun hF a => by
    rw [constantForm, LinearMap.comp_apply, ← map_sub,
      solves_iff fun ν => (hF ν).2.differentiable (by simp)]
    rfl
  obtain ⟨m, F, hF, h⟩ := EllipticTorus.exists_divCurl_eq (g := fun k x => factor k • g k x)
    fun k => ⟨fun x n => congrArg (factor k • ·) ((hg k).1 x n), (hg k).2.const_smul _⟩
  refine ⟨fun k => (factor k)⁻¹ • m k, ⟨_, isOneForm_oneForm hF, (hs hF _).2 fun k x => ?_⟩, ?_⟩
  · rw [h, smul_sub, smul_inv_smul₀ (factor_ne_zero k)]
  · rintro a ⟨u, hu, h'⟩
    obtain ⟨G, hG, rfl⟩ := exists_oneForm hu
    rw [hs hG] at h'
    have hd := EllipticTorus.eq_const_of_divCurl_eq (F := fun k x => F k x - G k x)
      (m := fun k => factor k • a k - m k)
      (fun k => ⟨fun x n => by simp [(hF k).1 x n, (hG k).1 x n], (hF k).2.sub (hG k).2⟩)
      fun k x => ?_
    · funext k
      rw [eq_inv_smul_iff₀ (factor_ne_zero k)]
      exact sub_eq_zero.1 (congrFun hd.2 k)
    · have e : divCurl (fun k x => F k x - G k x) k x = divCurl F k x - divCurl G k x := by
        have := fun i j => EllipticTorus.partialAlong_sub (hF j).2 (hG j).2 i x
        fin_cases k <;> simp [divCurl, this] <;> abel
      rw [e, h, h', smul_sub]
      abel

end SplitTorus

end Supplements

end
