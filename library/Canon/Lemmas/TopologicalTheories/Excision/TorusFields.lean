/-
Vertical unit fields on three-tori.
-/
import Canon.TopologicalTheories.Excision.TwistedComplex
import Canon.Lemmas.TopologicalTheories.Excision.TorusExample
import Canon.Lemmas.InstantonFloer.Webs.FlatModel

/-!
# Vertical fields on three-tori

The covering by the three angles gives bifold atlases of the three-torus and of two of them.  A
positive function `f` of period `2π` gives the metric in which `f` times the third coordinate
vector has length one, and that vector as a unit field.  For a suitable `f` the field is the
derivative in the height of the collars of the excision of two tori into one.

## Main definitions

* `FarTopology.Excision.TorusFields.torusAtlas`, `pairAtlas`: the atlases.
* `FarTopology.Excision.TorusFields.heightMetric`, `heightField`: the metrics and the fields.
* `FarTopology.Excision.TorusFields.collarSpeed`: the speed of the collars.
-/

noncomputable section

namespace FarTopology.Excision.TorusFields

open scoped Manifold ContDiff Matrix Topology
open Set Filter
open InstantonWeb InstantonWeb.FlatModel
open TorusModel

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ finrank_real_complex_fact'
attribute [local instance] isManifold_pair_one isManifold_pair

/-- Points with the same angles differ by whole turns. -/
theorem exists_turns {x y : Coord 3} (h : cover x = cover y) (k : Fin 3) :
    ∃ n : ℤ, y k = x k + 2 * Real.pi * n := by
  obtain ⟨n, hn⟩ := Manifold.FlatTorus.proj_eq_proj_iff.1 h k
  refine ⟨n, ?_⟩
  simp only [PiLp.smul_apply, smul_eq_mul] at hn
  field_simp at hn
  linarith

/-- Points with the same angles closer than a whole turn are equal. -/
theorem eq_of_cover_eq {x y : Coord 3} (h : cover x = cover y) (hd : dist x y < 2) : x = y := by
  refine coord_ext fun k => ?_
  obtain ⟨n, hn⟩ := exists_turns h k
  have hk : |y k - x k| < 2 := by
    have := PiLp.norm_apply_le (x - y) k
    rw [Real.norm_eq_abs, ← dist_eq_norm] at this
    rw [abs_sub_comm]
    exact lt_of_le_of_lt (by simpa using this) hd
  rcases eq_or_ne n 0 with rfl | hn0
  · simpa using hn.symm
  · have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    rw [show y k - x k = 2 * Real.pi * n by linarith, abs_mul, abs_of_pos Real.two_pi_pos] at hk
    nlinarith [Real.two_le_pi]

/-- The covering is open. -/
theorem isOpenMap_cover : IsOpenMap cover :=
  Manifold.FlatTorus.isOpenMap_proj.comp (isOpenMap_smul₀ (by positivity))

/-- The differential of the covering divides by a whole turn. -/
theorem mfderiv_cover (x v : Coord 3) :
    mfderiv (𝓡 3) (𝓡 3) cover x v = ((2 * Real.pi)⁻¹ • v : Coord 3) := by
  have hs : HasFDerivAt (fun z : Coord 3 => (2 * Real.pi)⁻¹ • z)
      ((2 * Real.pi)⁻¹ • ContinuousLinearMap.id ℝ (Coord 3)) x :=
    ((2 * Real.pi)⁻¹ • ContinuousLinearMap.id ℝ (Coord 3)).hasFDerivAt
  have h := mfderiv_comp x
    ((Manifold.FlatTorus.contMDiff_proj ∞).mdifferentiableAt (by simp) (x := (2 * Real.pi)⁻¹ • x))
    hs.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, hs.fderiv, Manifold.FlatTorus.mfderiv_proj] at h
  exact DFunLike.congr_fun h v

/-- The three-torus with the charts given by the angles. -/
def torusAtlas : BifoldAtlas 3 (𝓡 3) Torus (∅ : Set Torus) where
  Index := Coord 3
  axes _ := ∅
  card_axes _ := by simp
  domain c := Metric.ball c 1
  isOpen_domain _ := Metric.isOpen_ball
  stable_domain _ _ hg _ hx := by simpa [mem_signGroup_empty.1 hg] using hx
  chart _ := cover
  continuousOn_chart _ := contMDiff_cover.continuous.continuousOn
  isOpen_image _ U hU _ := isOpenMap_cover U hU
  chart_eq_iff c x hx y hy := by
    constructor
    · intro h
      refine ⟨1, one_mem_signGroup _, ?_⟩
      rw [eq_of_cover_eq h]
      · simp
      · calc dist x y ≤ dist x c + dist y c := dist_triangle_right x y c
          _ < 2 := by linarith [Metric.mem_ball.1 hx, Metric.mem_ball.1 hy]
    · rintro ⟨g, hg, rfl⟩
      simp [mem_signGroup_empty.1 hg]
  chart_mem_iff _ x _ := by simp [isFree_empty]
  exists_chart m := ⟨(2 * Real.pi) • Manifold.FlatTorus.lift m,
    (2 * Real.pi) • Manifold.FlatTorus.lift m, Metric.mem_ball_self one_pos, by
      rw [cover, smul_smul, inv_mul_cancel₀ (by positivity), one_smul,
        Manifold.FlatTorus.proj_lift]⟩
  contMDiffAt_chart _ x _ _ := contMDiff_cover x
  bijective_mfderiv _ x _ _ := bijective_mfderiv_cover x
  exists_lift c c' x hx y hy h :=
    ⟨Metric.ball c 1 ∩ (fun z => z + (y - x)) ⁻¹' Metric.ball c' 1,
      fun z => z + (y - x),
      Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage (by fun_prop)),
      ⟨hx, by simpa using hy⟩, inter_subset_left, by simp, fun z hz => hz.2, by fun_prop,
      fun r _ => by
        rw [cover, cover, smul_add, smul_sub]
        exact Manifold.FlatTorus.exists_translation h _⟩

/-- The differential of a copy of the covering. -/
theorem bijective_mfderiv_copy_cover (k : Fin 2) (x : Coord 3) :
    Function.Bijective (mfderiv (𝓡 3) (𝓡 3) (copy k ∘ cover) x) := by
  rw [mfderiv_comp x ((contMDiff_copy k _).mdifferentiableAt (by simp))
    ((contMDiff_cover x).mdifferentiableAt (by simp))]
  show Function.Bijective (mfderiv (𝓡 3) (𝓡 3) (copy k) (cover x) ∘
    mfderiv (𝓡 3) (𝓡 3) cover x)
  refine Function.Bijective.comp ?_ (bijective_mfderiv_cover x)
  fin_cases k
  · rw [show copy ((fun i => i) ⟨0, by omega⟩) = Sum.inl from rfl,
      (hasMFDerivAt_inl (p := (Sum.inl (cover x) : Pair))).mfderiv]
    exact Function.bijective_id
  · rw [show copy ((fun i => i) ⟨1, by omega⟩) = Sum.inr from rfl,
      (hasMFDerivAt_inr (p := (Sum.inr (cover x) : Pair))).mfderiv]
    exact Function.bijective_id

/-- Two three-tori with the charts given by the copy and the angles. -/
def pairAtlas : BifoldAtlas 3 (𝓡 3) Pair (∅ : Set Pair) where
  Index := Fin 2 × Coord 3
  axes _ := ∅
  card_axes _ := by simp
  domain c := Metric.ball c.2 1
  isOpen_domain _ := Metric.isOpen_ball
  stable_domain _ _ hg _ hx := by simpa [mem_signGroup_empty.1 hg] using hx
  chart c := copy c.1 ∘ cover
  continuousOn_chart c := ((contMDiff_copy c.1).comp contMDiff_cover).continuous.continuousOn
  isOpen_image c U hU _ := ((isOpenEmbedding_copy c.1).isOpenMap.comp isOpenMap_cover) U hU
  chart_eq_iff c x hx y hy := by
    constructor
    · intro h
      refine ⟨1, one_mem_signGroup _, ?_⟩
      rw [eq_of_cover_eq (copy_injective_iff.1 h).2]
      · simp
      · calc dist x y ≤ dist x c.2 + dist y c.2 := dist_triangle_right x y c.2
          _ < 2 := by linarith [Metric.mem_ball.1 hx, Metric.mem_ball.1 hy]
    · rintro ⟨g, hg, rfl⟩
      simp [mem_signGroup_empty.1 hg]
  chart_mem_iff _ x _ := by simp [isFree_empty]
  exists_chart m := by
    obtain ⟨k, p, rfl⟩ := exists_copy m
    obtain ⟨c, x, hx, rfl⟩ := torusAtlas.exists_chart p
    exact ⟨(k, c), x, hx, rfl⟩
  contMDiffAt_chart c x _ _ := ((contMDiff_copy c.1).comp contMDiff_cover) x
  bijective_mfderiv c x _ _ := bijective_mfderiv_copy_cover c.1 x
  exists_lift c c' x hx y hy h := by
    obtain ⟨hk, h⟩ := copy_injective_iff.1 h
    obtain ⟨U, ψ, hU, hxU, hsub, hψ, hm, hd, hc⟩ := torusAtlas.exists_lift c.2 c'.2 x hx y hy h
    exact ⟨U, ψ, hU, hxU, hsub, hψ, hm, hd, fun r hr => by
      rw [Function.comp_apply, Function.comp_apply, hk]
      exact congrArg _ (hc r hr)⟩

/-- An atlas whose changes of charts are translations by whole turns of the third coordinate. -/
def HasTurnLifts {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {S : Set M} (A : BifoldAtlas 3 (𝓡 3) M S) : Prop :=
  ∀ i j U ψ, A.IsLift i j U ψ → ∀ r ∈ U,
    fderiv ℝ ψ r = ContinuousLinearMap.id ℝ (Coord 3) ∧ ∃ n : ℤ, ψ r 2 = r 2 + n * (2 * Real.pi)

/-- A change of the charts of the torus is a translation by whole turns. -/
theorem hasTurnLifts_torusAtlas : HasTurnLifts torusAtlas := by
  intro i j U ψ hl r hr
  refine ⟨?_, ?_⟩
  · have hc : ContinuousAt ψ r := hl.2.2.2.1.continuousOn.continuousAt (hl.1.mem_nhds hr)
    have hn : ∀ᶠ q in 𝓝 r, dist (ψ q) (q + (ψ r - r)) < 2 := by
      have : ContinuousAt (fun q => dist (ψ q) (q + (ψ r - r))) r :=
        hc.dist (continuousAt_id.add continuousAt_const)
      exact this.eventually_lt continuousAt_const (by simp)
    have e : ψ =ᶠ[𝓝 r] fun q => q + (ψ r - r) := by
      filter_upwards [hl.1.mem_nhds hr, hn] with q hq hq'
      refine eq_of_cover_eq ?_ hq'
      have hr' : cover r = cover (ψ r) := (hl.2.2.2.2 r hr).symm
      refine (hl.2.2.2.2 q hq).trans ?_
      show Manifold.FlatTorus.proj _ = Manifold.FlatTorus.proj _
      rw [smul_add, smul_sub]
      exact (Manifold.FlatTorus.exists_translation hr' _).symm
    rw [e.fderiv_eq]
    simp
  · obtain ⟨n, hn⟩ := exists_turns (hl.2.2.2.2 r hr).symm 2
    exact ⟨n, by linarith⟩

/-- So is one of the two tori. -/
theorem hasTurnLifts_pairAtlas : HasTurnLifts pairAtlas := fun i j U ψ hl =>
  hasTurnLifts_torusAtlas i.2 j.2 U ψ ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, fun r hr =>
    (copy_injective_iff.1 (hl.2.2.2.2 r hr)).2⟩

/-- A positive smooth function of period a whole turn. -/
structure Profile where
  /-- The function. -/
  toFun : ℝ → ℝ
  /-- It is smooth. -/
  contDiff : ContDiff ℝ ∞ toFun
  /-- It is positive. -/
  pos : ∀ t, 0 < toFun t
  /-- It has period a whole turn. -/
  periodic : Function.Periodic toFun (2 * Real.pi)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S : Set M}
  {A : BifoldAtlas 3 (𝓡 3) M S} (hA : HasTurnLifts A) (f : Profile)

/-- The metric in which `f` times the third coordinate vector has length one. -/
def heightMetric : BifoldMetric A where
  gram _ x := Matrix.diagonal ![1, 1, (f.toFun (x 2))⁻¹ ^ 2]
  contDiffOn_gram _ μ ν := by
    have h : ContDiff ℝ ∞ fun x : Coord 3 => (f.toFun (x 2))⁻¹ ^ 2 :=
      ((f.contDiff.comp (by fun_prop)).inv fun x => (f.pos _).ne').pow 2
    refine ContDiff.contDiffOn ?_
    fin_cases μ <;> fin_cases ν <;> simp [Matrix.diagonal] <;>
      first
        | exact contDiff_const
        | exact h
        | simpa [inv_pow] using h
  posDef_gram _ x _ := Matrix.PosDef.diagonal fun k => by
    fin_cases k <;> simp [pow_pos (f.pos (x 2))]
  gram_lift i j U ψ hl r hr := by
    obtain ⟨hd, n, hn⟩ := hA i j U ψ hl r hr
    have hj : jacobian ψ r = 1 := by
      ext a b
      simp [jacobian, hd, Matrix.one_apply]
    simp [hj, hn, f.periodic.int_mul n (r 2)]

/-- That vector as a unit field. -/
def heightField : OrbifoldField (heightMetric hA f) where
  toFun _ x := f.toFun (x 2) • EuclideanSpace.single 2 1
  contDiffOn_toFun _ := ((f.contDiff.comp (by fun_prop)).smul contDiff_const).contDiffOn
  unit _ x _ := by
    have := (f.pos (x 2)).ne'
    simp [heightMetric, Matrix.diagonal]
    field_simp
  fderiv_lift i j U ψ hl r hr := by
    obtain ⟨hd, n, hn⟩ := hA i j U ψ hl r hr
    simp [hd, hn, f.periodic.int_mul n (r 2)]

/-- The speed of the collars in the angle: `1 + cos` of it, changed away from the tori to stay
positive. -/
def collarSpeed : Profile where
  toFun t := 1 + Real.cos t + Real.smoothTransition (-Real.cos t)
  contDiff := (contDiff_const.add Real.contDiff_cos).add
    (Real.smoothTransition.contDiff.comp Real.contDiff_cos.neg)
  pos t := by
    have h1 := Real.neg_one_le_cos t
    rcases le_or_gt 0 (Real.cos t) with h | h
    · have := Real.smoothTransition.nonneg (-Real.cos t)
      linarith
    · have := Real.smoothTransition.pos_of_pos (x := -Real.cos t) (by linarith)
      linarith
  periodic t := by simp

/-- Where the cosine is not negative the speed is `1 + cos`. -/
theorem collarSpeed_near {t : ℝ} (h : 0 ≤ Real.cos t) : collarSpeed.toFun t = 1 + Real.cos t := by
  simp [collarSpeed, Real.smoothTransition.zero_of_nonpos (neg_nonpos.2 h)]

end FarTopology.Excision.TorusFields

end
