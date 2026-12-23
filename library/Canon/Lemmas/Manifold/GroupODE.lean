/-
Curves in a compact Lie group with a prescribed right logarithmic derivative.
-/
import Canon.Lemmas.Gauge.MaurerCartanSmooth
import Canon.Lemmas.Manifold.SmoothFlow
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.GroupLieAlgebra

/-!
# The equation `ġ g⁻¹ = a` on a compact Lie group

For a smooth map `a` of time and finitely many parameters into the Lie algebra, the equation
`ġ = dR_g a` has a solution `g (t, v)` for all times that starts at one and is smooth in time and
parameters: it is read off the flow, on the product of time, parameters and the group, of the
field cut off outside a ball. Every solution is `g` times its value at zero.

## Main results

* `LieGroup.exists_rightLogDeriv_solution`: existence, smoothness and uniqueness.
* `LieGroup.mfderiv_mul_inv_rightTranslate`: the equation in the form `ġ g⁻¹ = a`.
-/

open Bundle Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

/-- The right translate `dR_g x` of a vector of the Lie algebra. -/
def rightTranslate (g : G) (x : E) : TangentSpace I g :=
  mfderiv I I (fun k : G => k * g) 1 x

/-- The curve `γ` has velocity `dR_{γ t} x` at `t`, that is `γ̇ γ⁻¹ = x`. -/
def HasRightLogDerivAt (γ : ℝ → G) (x : E) (t : ℝ) : Prop :=
  HasMFDerivAt 𝓘(ℝ, ℝ) I γ t
    (ContinuousLinearMap.toSpanSingleton ℝ (@id E (rightTranslate I (γ t) x)) : ℝ →L[ℝ] E)

variable {I} [LieGroup I ∞ G]

theorem mdifferentiableAt_mul_right (g x : G) :
    MDifferentiableAt I I (fun k : G => k * g) x :=
  ((contMDiff_id.mul contMDiff_const : ContMDiff I I ∞ fun k : G => k * g) x).mdifferentiableAt
    (by simp)

/-- A right translation carries a translated vector to the translated vector. -/
theorem mfderiv_mul_rightTranslate (g h : G) (x : E) :
    mfderiv I I (fun k : G => k * h) g (rightTranslate I g x) = rightTranslate I (g * h) x := by
  have e := mfderiv_comp (1 : G) (mdifferentiableAt_mul_right (I := I) h (1 * g))
    (mdifferentiableAt_mul_right (I := I) g 1)
  rw [show (fun k : G => k * h) ∘ (fun k : G => k * g) = fun k => k * (g * h) from
    funext fun k => mul_assoc k g h] at e
  have e' := congrArg (fun L => L x) e
  rw [one_mul] at e'
  exact e'.symm

/-- The right logarithmic derivative undoes the right translation. -/
theorem mfderiv_mul_inv_rightTranslate (g : G) (x : E) :
    mfderiv I I (fun k : G => k * g⁻¹) g (rightTranslate I g x) = x := by
  rw [mfderiv_mul_rightTranslate, mul_inv_cancel, rightTranslate,
    show (fun k : G => k * 1) = id from funext mul_one, mfderiv_id]
  rfl

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The field `(c, dR_g (c a))` on the product of the parameters and the group is smooth. -/
theorem contMDiff_parameterField {a : ℝ × V → E} (ha : ContDiff ℝ ∞ a) {c : ℝ × V → ℝ}
    (hc : ContDiff ℝ ∞ c) :
    ContMDiff (𝓘(ℝ, ℝ × V).prod I) (𝓘(ℝ, ℝ × V).prod I).tangent ∞
      fun z : (ℝ × V) × G => (⟨z, ((c z.1, 0), rightTranslate I z.2 (c z.1 • a z.1))⟩ :
        TangentBundle (𝓘(ℝ, ℝ × V).prod I) ((ℝ × V) × G)) := by
  set J := 𝓘(ℝ, ℝ × V).prod I
  have hone : ContMDiff 𝓘(ℝ, E) I.tangent ∞ fun x : E => (⟨1, x⟩ : TangentBundle I G) := by
    intro x₀
    refine contMDiffAt_totalSpace.2 ⟨contMDiffAt_const, ?_⟩
    exact (contMDiffAt_id (I := 𝓘(ℝ, E))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x =>
        TangentBundle.trivializationAt_snd_of_proj_eq 1 _ rfl)
  have hzero : ContMDiff J I.tangent ∞ fun z : (ℝ × V) × G => (⟨z.2, 0⟩ : TangentBundle I G) :=
    (contMDiff_zeroSection ℝ (TangentSpace I (M := G))).comp contMDiff_snd
  have hx : ContMDiff J I.tangent ∞
      fun z : (ℝ × V) × G => (⟨1, c z.1 • a z.1⟩ : TangentBundle I G) :=
    hone.comp ((hc.smul ha).contMDiff.comp contMDiff_fst)
  have hμ : ContMDiff (I.prod I) I ∞ fun p : G × G => p.1 * p.2 :=
    contMDiff_fst.mul contMDiff_snd
  have S := ((hμ.contMDiff_tangentMap le_rfl).comp contMDiff_equivTangentBundleProd_symm).comp
    (hx.prodMk hzero)
  have hw : ContMDiff J I.tangent ∞ fun z : (ℝ × V) × G =>
      (⟨z.2, rightTranslate I z.2 (c z.1 • a z.1)⟩ : TangentBundle I G) := by
    refine S.congr fun z => ?_
    show (⟨z.2, rightTranslate I z.2 (c z.1 • a z.1)⟩ : TangentBundle I G) =
      ⟨1 * z.2, mfderiv (I.prod I) I (fun p : G × G => p.1 * p.2) (1, z.2) (c z.1 • a z.1, 0)⟩
    have hd : MDifferentiableAt (I.prod I) I (fun p : G × G => p.1 * p.2) (1, z.2) :=
      (hμ _).mdifferentiableAt (by simp)
    refine TotalSpace.ext (one_mul z.2).symm (heq_of_eq ?_)
    refine Eq.trans ?_ (mfderiv_prod_eq_add_apply hd).symm
    simp [rightTranslate]
    exact ((congrArg (_ + ·) (map_zero _)).trans (add_zero _)).symm
  have hv : ContMDiff J 𝓘(ℝ, ℝ × V).tangent ∞ fun z : (ℝ × V) × G =>
      (⟨z.1, (c z.1, 0)⟩ : TangentBundle 𝓘(ℝ, ℝ × V) (ℝ × V)) := by
    intro z₀
    refine contMDiffAt_totalSpace.2 ⟨contMDiffAt_fst, ?_⟩
    refine (((hc.prodMk (contDiff_const (c := (0 : V)))).contMDiff.comp contMDiff_fst)
      z₀).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
    simp [trivializationAt_model_space_apply]
  exact contMDiff_equivTangentBundleProd_symm.comp (hv.prodMk hw)

omit [LieGroup I ∞ G] in
/-- A solution, paired with time and parameter, is an integral curve of the field cut off by a
function that is one along it. -/
theorem isMIntegralCurveOn_graph {a : ℝ × V → E} {c : ℝ × V → ℝ} {γ : ℝ → G} {s : Set ℝ} {v : V}
    (hc : ∀ t ∈ s, c (t, v) = 1)
    (hγ : ∀ t ∈ s, HasRightLogDerivAt I γ (a (t, v)) t) :
    IsMIntegralCurveOn (I := 𝓘(ℝ, ℝ × V).prod I) (fun t => ((t, v), γ t))
      (fun z => ((c z.1, 0), rightTranslate I z.2 (c z.1 • a z.1))) s := by
  intro t ht
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × V) (fun t : ℝ => (t, v)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((1 : ℝ), (0 : V))) :=
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t v)).hasFDerivAt.hasMFDerivAt
  have h2 := (h1.prodMk (hγ t ht)).hasMFDerivWithinAt (s := s)
  refine h2.congr_mfderiv ?_
  refine ContinuousLinearMap.ext_ring ?_
  simp only [hc t ht, one_smul]
  exact Prod.ext (one_smul ℝ ((1 : ℝ), (0 : V))) (one_smul ℝ _) |>.trans (one_smul ℝ _).symm

variable [FiniteDimensional ℝ E] [CompactSpace G] [T2Space G] [FiniteDimensional ℝ V]

/-- The equation solved on a ball of times and parameters. -/
theorem exists_rightLogDeriv_solution_ball (hint : ∀ g : G, I.IsInteriorPoint g)
    {a : ℝ × V → E} (ha : ContDiff ℝ ∞ a) (R : ℝ) (hR : 0 < R) :
    ∃ g : ℝ × V → G, ContMDiff 𝓘(ℝ, ℝ × V) I ∞ g ∧ (∀ v, g (0, v) = 1) ∧
      (∀ t v, |t| < R → ‖v‖ < R → HasRightLogDerivAt I (fun s => g (s, v)) (a (t, v)) t) ∧
      ∀ (γ : ℝ → G) (p q : ℝ) (v : V), (0 : ℝ) ∈ Ioo p q → Ioo p q ⊆ Ioo (-R) R → ‖v‖ < R →
        (∀ t ∈ Ioo p q, HasRightLogDerivAt I γ (a (t, v)) t) →
        γ 0 = 1 → ∀ t ∈ Ioo p q, γ t = g (t, v) := by
  let χ : ContDiffBump (0 : ℝ × V) := ⟨R, R + 1, hR, lt_add_one R⟩
  set c : ℝ × V → ℝ := fun z => χ z with hcdef
  have hc : ContDiff ℝ ∞ c := χ.contDiff
  have hc1 : ∀ t v, |t| < R → ‖v‖ < R → c (t, v) = 1 := fun t v ht hv =>
    χ.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs]
      exact max_le ht.le hv.le)
  set K : Set ((ℝ × V) × G) := Metric.closedBall (0 : ℝ × V) (R + 1) ×ˢ Set.univ
  obtain ⟨Θ, hΘs, hΘ0, hΘ, -, -, -, hΘu⟩ := Manifold.exists_contMDiff_flow
    (contMDiff_parameterField ha hc)
    (K := K) ((isCompact_closedBall _ _).prod isCompact_univ)
    (fun z _ => by
      show extChartAt (𝓘(ℝ, ℝ × V).prod I) z z ∈ interior (range (𝓘(ℝ, ℝ × V).prod I))
      rw [extChartAt_prod]
      simp only [PartialEquiv.prod_coe, ModelWithCorners.range_prod, interior_prod_eq]
      exact ⟨BoundarylessManifold.isInteriorPoint' (I := 𝓘(ℝ, ℝ × V)) z.1, hint z.2⟩)
    (fun z hz => by
      have : c z.1 = 0 := χ.zero_of_le_dist (le_of_lt (by
        simpa [K, Metric.mem_closedBall] using hz))
      show ((c z.1, (0 : V)), rightTranslate I z.2 (c z.1 • a z.1)) = 0
      rw [this, zero_smul]
      exact Prod.ext rfl (map_zero (mfderiv I I (fun k : G => k * z.2) 1)))
  refine ⟨fun p => (Θ p.1 ((0, p.2), 1)).2, ?_, fun v => ?_, ?_, ?_⟩
  · have hin : ContMDiff 𝓘(ℝ, ℝ × V) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × V).prod I)) ∞
        fun p : ℝ × V => (p.1, ((((0 : ℝ), p.2) : ℝ × V), (1 : G))) :=
      contDiff_fst.contMDiff.prodMk
        ((contDiff_const.prodMk contDiff_snd).contMDiff.prodMk contMDiff_const)
    exact contMDiff_snd.comp (hΘs.comp hin)
  · show (Θ 0 ((0, v), 1)).2 = 1
    rw [hΘ0]
  · intro t v ht hv
    set z : ℝ → (ℝ × V) × G := fun s => Θ s ((0, v), 1)
    have hz : ∀ s, HasDerivAt (fun s => (z s).1) (c (z s).1, (0 : V)) s := fun s => by
      have h := (hasMFDerivAt_fst (x := z s)).comp s (hΘ ((0, v), 1) s)
      have h' : HasFDerivAt (fun s => (z s).1)
          (ContinuousLinearMap.toSpanSingleton ℝ ((c (z s).1, (0 : V)) : ℝ × V)) s := by
        refine hasMFDerivAt_iff_hasFDerivAt.1 (h.congr_mfderiv (ContinuousLinearMap.ext_ring ?_))
        simp [z]
        rfl
      exact h'.hasDerivAt.congr_deriv (by simp)
    have hlip : ∃ L, LipschitzWith L fun p : ℝ × V => (c p, (0 : V)) := by
      refine ⟨_, (hc.prodMk (contDiff_const (c := (0 : V)))).lipschitzWith_of_hasCompactSupport
        ?_ (by simp) |>.choose_spec⟩
      exact χ.hasCompactSupport.comp_left (g := fun r : ℝ => (r, (0 : V))) rfl
    obtain ⟨L, hL⟩ := hlip
    have htime : ∀ s ∈ Ioo (-R) R, (z s).1 = (s, v) := by
      refine ODE_solution_unique_of_mem_Ioo (v := fun _ p => (c p, (0 : V))) (s := fun _ => univ)
        (K := L) (fun _ _ => hL.lipschitzOnWith) (t₀ := 0) ⟨neg_lt_zero.2 hR, hR⟩
        (fun s _ => ⟨hz s, mem_univ _⟩) (fun s hs => ⟨?_, mem_univ _⟩) ?_
      · rw [hc1 s v (abs_lt.2 hs) hv]
        exact (hasDerivAt_id s).prodMk (hasDerivAt_const s v)
      · show (Θ 0 ((0, v), 1)).1 = _
        rw [hΘ0]
    have h := (hasMFDerivAt_snd (x := z t)).comp t (hΘ ((0, v), 1) t)
    refine h.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
    simp [z, htime t (abs_lt.1 ht), hc1 t v ht hv]
    rfl
  · intro γ p q v h0 hsub hv hγ hγ0 t ht
    have h := hΘu _ p q h0 (isMIntegralCurveOn_graph (c := c)
      (fun s hs => hc1 s v (abs_lt.2 (hsub hs)) hv) hγ) t ht
    show γ t = (Θ t ((0, v), 1)).2
    rw [hγ0] at h
    exact congrArg Prod.snd h

/-- **The equation `ġ g⁻¹ = a`.** For `a` smooth in time and parameters there is a solution on the
whole of `ℝ × V`, smooth in both, equal to one at time zero; a solution on an interval around zero
is this one times its value at zero. -/
theorem exists_rightLogDeriv_solution (hint : ∀ g : G, I.IsInteriorPoint g)
    {a : ℝ × V → E} (ha : ContDiff ℝ ∞ a) :
    ∃ g : ℝ × V → G, ContMDiff 𝓘(ℝ, ℝ × V) I ∞ g ∧ (∀ v, g (0, v) = 1) ∧
      (∀ t v, HasRightLogDerivAt I (fun s => g (s, v)) (a (t, v)) t) ∧
      ∀ (γ : ℝ → G) (p q : ℝ) (v : V), (0 : ℝ) ∈ Ioo p q →
        (∀ t ∈ Ioo p q, HasRightLogDerivAt I γ (a (t, v)) t) →
        ∀ t ∈ Ioo p q, γ t = g (t, v) * γ 0 := by
  have hloc := fun n : ℕ =>
    exists_rightLogDeriv_solution_ball hint ha ((n : ℝ) + 1) (by positivity)
  choose g hgs hg0 hgd hgu using hloc
  have hagree : ∀ (m n : ℕ) t v, ‖((t, v) : ℝ × V)‖ < m + 1 → ‖((t, v) : ℝ × V)‖ < n + 1 →
      g m (t, v) = g n (t, v) := by
    intro m n t v hm hn
    simp only [Prod.norm_def, max_lt_iff, Real.norm_eq_abs] at hm hn
    set R := min ((m : ℝ) + 1) (n + 1) with hR
    have hsub : Ioo (-R) R ⊆ Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1) :=
      Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
    have ht : t ∈ Ioo (-R) R := abs_lt.1 (lt_min hm.1 hn.1)
    refine hgu n (fun s => g m (s, v)) (-R) R v ⟨by simp only [Left.neg_neg_iff]; positivity,
      by positivity⟩ hsub hn.2 (fun s hs => hgd m s v ?_ hm.2) (hg0 m v) t ht
    exact (abs_lt.2 hs).trans_le (min_le_left _ _)
  set G₀ : ℝ × V → G := fun p => g ⌈‖p‖⌉₊ p with hG₀
  have heq : ∀ (n : ℕ) p, ‖p‖ < n + 1 → G₀ p = g n p := fun n p hp =>
    hagree _ n p.1 p.2 ((Nat.le_ceil _).trans_lt (lt_add_one _)) hp
  have hder : ∀ t v, HasRightLogDerivAt I (fun s => G₀ (s, v)) (a (t, v)) t := by
    intro t v
    obtain ⟨n, hn⟩ := exists_nat_gt ‖((t, v) : ℝ × V)‖
    have hn1 : ‖((t, v) : ℝ × V)‖ < n + 1 := hn.trans (lt_add_one _)
    have hn2 := hn1
    rw [Prod.norm_def, max_lt_iff, Real.norm_eq_abs] at hn2
    rw [HasRightLogDerivAt, heq n _ hn1]
    refine (hgd n t v hn2.1 hn2.2).congr_of_eventuallyEq ?_
    have hcont : Continuous fun s : ℝ => ‖((s, v) : ℝ × V)‖ := by fun_prop
    filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds hn1] with s hs
    exact heq n _ hs
  refine ⟨G₀, fun p => ?_, fun v => hg0 _ v, hder, ?_⟩
  · obtain ⟨n, hn⟩ := exists_nat_gt ‖p‖
    refine (hgs n p).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
      (hn.trans (lt_add_one (n : ℝ)))] with q hq
    exact heq n q hq
  intro γ p q v h0 hγ t ht
  obtain ⟨n, hn⟩ := exists_nat_gt (max ‖((t, v) : ℝ × V)‖ (max |p| |q|))
  simp only [max_lt_iff, Prod.norm_def, Real.norm_eq_abs] at hn
  have hn1 : ((n : ℝ) + 1) > max |t| ‖v‖ := max_lt (hn.1.1.trans (lt_add_one _))
    (hn.1.2.trans (lt_add_one _))
  have hsub : Ioo p q ⊆ Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1) := fun s hs =>
    ⟨by linarith [hs.1, neg_abs_le p, hn.2.1], by linarith [hs.2, le_abs_self q, hn.2.2]⟩
  have h := hgu n (fun s => γ s * (γ 0)⁻¹) p q v h0 hsub (hn.1.2.trans (lt_add_one _))
    (fun s hs => by
      refine ((mdifferentiableAt_mul_right (I := I) (γ 0)⁻¹ (γ s)).hasMFDerivAt.comp s
        (hγ s hs)).congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
      show mfderiv I I (fun k : G => k * (γ 0)⁻¹) (γ s)
        ((1 : ℝ) • rightTranslate I (γ s) (a (s, v))) = (1 : ℝ) • rightTranslate I _ _
      rw [one_smul, one_smul, mfderiv_mul_rightTranslate])
    (mul_inv_cancel _) t ht
  rw [← heq n (t, v) (by rw [Prod.norm_def, Real.norm_eq_abs]; exact hn1)] at h
  exact mul_inv_eq_iff_eq_mul.1 h

end LieGroup
