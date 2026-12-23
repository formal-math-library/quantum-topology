/-
Primitives of forms of type `(0, 1)` with finitely many exceptional points.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Cousin.CutOff
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Families.Coefficient
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SecondKind.FamilyClosed
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Plane
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Primitives with exceptional points

A continuous function whose `∂̄` is, off finitely many points, a smooth form is smooth everywhere;
`∂̄u + k̄ = 0` only for `k = 0` and `u` locally constant; and every class `k̄` modulo `∂̄` holds a
form vanishing near given points.  A quotient `G s / s ^ n` splits into its polar part and a rest
which is analytic at zero.

## Main results

* `FarTopology.ConformalBlocks.isSmoothFunction_of_wirtingerBar`: smoothness.
* `FarTopology.ConformalBlocks.eq_zero_of_dbar_add_conj`: uniqueness.
* `FarTopology.ConformalBlocks.exists_dbar_eq_conj_near`: representatives.
* `FarTopology.ConformalBlocks.exists_eq_sum_add`: polar parts.
-/

noncomputable section

open Set Filter Metric StableMappingClass.Moduli RiemannSurface
open scoped Manifold ContDiff Topology ComplexConjugate

namespace FarTopology.ConformalBlocks

/-- **The polar part** of a quotient of an analytic function by a power. -/
theorem exists_eq_sum_add {G : ℂ → ℂ} (hG : AnalyticAt ℂ G 0) (n : ℕ) :
    ∃ (a : Fin n → ℂ) (R : ℂ → ℂ), AnalyticAt ℂ R 0 ∧
      ∀ᶠ s in 𝓝[≠] (0 : ℂ), G s / s ^ n = (∑ k : Fin n, a k * (s ^ (k.1 + 1))⁻¹) + R s := by
  induction n generalizing G with
  | zero => exact ⟨Fin.elim0, G, hG, Eventually.of_forall fun s => by simp⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := hG
    obtain ⟨a, R, hR, h⟩ := ih ⟨_, hp.has_fpower_series_dslope_fslope⟩
    refine ⟨Fin.snoc a (G 0), R, hR, ?_⟩
    filter_upwards [h, self_mem_nhdsWithin] with s hs (hs0 : s ≠ 0)
    rw [dslope_of_ne _ hs0, slope_def_field, sub_zero] at hs
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
    rw [add_right_comm, ← hs]
    field_simp
    ring

section Surface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- **Smoothness from `∂̄`**: a continuous function which is differentiable in the charts off
finitely many points, with `∂̄` a smooth form there, is smooth with this `∂̄`. -/
theorem isSmoothFunction_of_wirtingerBar [T1Space X] {v : X → ℂ}
    {θ : atlas ℂ X → ℂ → ℂ} (hθ : θ ∈ zeroOneForms X) {T : Set X} (hT : T.Finite)
    (hc : Continuous v)
    (h : ∀ (e : atlas ℂ X) (z : ℂ), z ∈ e.1.target → e.1.symm z ∉ T →
      DifferentiableAt ℝ (v ∘ e.1.symm) z ∧ wirtingerBar (v ∘ e.1.symm) z = θ e z) :
    IsSmoothFunction v ∧ dbar v = θ := by
  have key : ∀ (e : atlas ℂ X) (z : ℂ), z ∈ e.1.target →
      ContDiffAt ℝ ∞ (v ∘ e.1.symm) z ∧ wirtingerBar (v ∘ e.1.symm) z = θ e z := by
    intro e z hz
    obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1
      (inter_mem (e.1.open_target.mem_nhds hz) ((e.1.continuousAt_symm hz).preimage_mem_nhds
        ((hT.sdiff (t := {e.1.symm z})).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)))
    have hne : ∀ x ∈ ball z r, x ≠ z → e.1.symm x ∉ T := fun x hx hxz hxT => by
      refine (hsub (ball_subset_closedBall hx)).2 ⟨hxT, fun h => hxz ?_⟩
      rw [← e.1.right_inv (hsub (ball_subset_closedBall hx)).1, h, e.1.right_inv hz]
    let β : ContDiffBump z := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
    have hσ : ContDiff ℝ ∞ fun x => (β x : ℂ) * θ e x :=
      Beltrami.contDiff_mul_of_eq_zero (Complex.ofRealCLM.contDiff.comp β.contDiff)
        isClosed_closedBall (fun x hx => (hsub hx).1) e.1.open_target
        (fun x hx => Beltrami.bump_eq_zero β hx) (hθ e e).1
    obtain ⟨u, hu, hud, -⟩ := exists_wirtingerBar_eq hσ
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z r) fun x hx =>
        by_contra fun hn => hx (by
          show (β x : ℂ) * θ e x = 0
          rw [Beltrami.bump_eq_zero β hn, zero_mul]))
    have hsubv : ball z (r / 2) ⊆ ball z r := ball_subset_ball (half_le_self hr.le)
    have hu1 : ∀ x ∈ ball z (r / 2), wirtingerBar u x = θ e x := fun x hx => by
      rw [hud, β.one_of_mem_closedBall (ball_subset_closedBall hx), Complex.ofReal_one, one_mul]
    have hud' := hu.differentiable (by simp)
    have hhol : DifferentiableOn ℂ (fun x => v (e.1.symm x) - u x) (ball z (r / 2)) := by
      refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
        (ball_mem_nhds z (half_pos hr))).1 ⟨fun x hx => ?_,
          ((hc.continuousAt.comp (e.1.continuousAt_symm hz)).sub hu.continuous.continuousAt)⟩
      obtain ⟨h1, h2⟩ := h e x (hsub (ball_subset_closedBall (hsubv hx.1))).1
        (hne x (hsubv hx.1) hx.2)
      refine (differentiableAt_of_wirtingerBar_eq_zero (h1.sub (hud' x)) ?_).differentiableWithinAt
      have h3 := (wirtinger_add h1 ((hud' x).const_mul (-1))).2
      rw [(wirtinger_const_mul _ (hud' x)).2, h2, hu1 x hx.1] at h3
      rw [show v ∘ e.1.symm - u = fun x => (v ∘ e.1.symm) x + -1 * u x from
        funext fun x => by simp [sub_eq_add_neg], h3]
      ring
    have hmem := ball_mem_nhds z (half_pos hr)
    have hg : ContDiffAt ℝ ∞ (fun x => v (e.1.symm x) - u x) z :=
      (((hhol.analyticAt hmem).contDiffAt (n := ∞))).restrict_scalars ℝ
    have hve : v ∘ e.1.symm = fun x => (v (e.1.symm x) - u x) + u x := funext fun x => by simp
    rw [hve]
    refine ⟨hg.add hu.contDiffAt, ?_⟩
    rw [(wirtinger_add (hg.differentiableAt (by simp)) (hud' z)).2,
      (wirtinger_of_differentiableAt (hhol.differentiableAt hmem)).2,
      hu1 z (mem_ball_self (half_pos hr)), zero_add]
  refine ⟨fun e z hz => (key e z hz).1.contDiffWithinAt, funext fun e => funext fun z => ?_⟩
  by_cases hz : z ∈ e.1.target
  · simp only [dbar, indicator_of_mem hz]
    exact (key e z hz).2
  · rw [(hθ e e).2.1 hz]
    exact indicator_of_notMem hz _

/-- **A representative vanishing near points**: a holomorphic form `k` has `k̄ = ∂̄u` near finitely
many points for a smooth function `u`. -/
theorem exists_dbar_eq_conj_near [RiemannSurface X] {ι : Type*} [Finite ι] {x : ι → X}
    (hx : Function.Injective x) (k : holomorphicOneForms X) :
    ∃ u : X → ℂ, IsSmoothFunction u ∧ ∀ i (e : atlas ℂ X), x i ∈ e.1.source →
      ∀ᶠ z in 𝓝 (e.1 (x i)), conj (k.1 e z) - dbar u e z = 0 := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨O, hO, hOd⟩ := (Set.finite_range x).t2_separation
  let κ : ι → atlas ℂ X := fun i => chartMem (x i)
  let c : ι → ℂ := fun i => chartAt ℂ (x i) (x i)
  have hct : ∀ i, c i ∈ (κ i).1.target := fun i => mem_chart_target ℂ (x i)
  have hcp : ∀ i, (κ i).1.symm (c i) = x i := fun i =>
    (chartAt ℂ (x i)).left_inv (mem_chart_source ℂ (x i))
  have hloc : ∀ i, ∃ φ : ℂ → ℂ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ (κ i).1.target ∧ (κ i).1.symm '' tsupport φ ⊆ O (x i) ∧
        ∀ᶠ z in 𝓝 (c i), wirtingerBar φ z = conj (k.1 (κ i) z) := fun i => by
    obtain ⟨δ, hδ, hsub⟩ := nhds_basis_closedBall.mem_iff.1
      (inter_mem ((κ i).1.open_target.mem_nhds (hct i))
        (((κ i).1.continuousAt_symm (hct i)).preimage_mem_nhds
          ((hO _).2.mem_nhds (by rw [hcp]; exact (hO _).1))))
    obtain ⟨K, hK⟩ := ((k.2 (κ i) (κ i)).1.mono
      (show ball (c i) δ ⊆ (κ i).1.target from fun z hz =>
        (hsub (ball_subset_closedBall hz)).1)).isExactOn_ball
    obtain ⟨χ, hχ, hχs, hχ1⟩ := exists_cutOff (c i) hδ
    have hKs : ContDiffOn ℝ ∞ (fun z => conj (K z)) (ball (c i) δ) :=
      Complex.conjCLE.contDiff.comp_contDiffOn
        ((DifferentiableOn.contDiffOn
          (fun z hz => (hK z hz).differentiableAt.differentiableWithinAt) isOpen_ball).restrict_scalars
            ℝ)
    have hts : tsupport (fun z => χ z * conj (K z)) ⊆ closedBall (c i) (3 * δ / 4) :=
      tsupport_mul_subset_left.trans hχs
    have h34 : closedBall (c i) (3 * δ / 4) ⊆ closedBall (c i) δ :=
      closedBall_subset_closedBall (by linarith)
    refine ⟨fun z => χ z * conj (K z), Beltrami.contDiff_mul_of_eq_zero hχ (isClosed_tsupport χ)
      (hχs.trans (closedBall_subset_ball (by linarith))) isOpen_ball
      (fun z hz => image_eq_zero_of_notMem_tsupport hz) hKs,
      (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hts,
      fun z hz => (hsub (h34 (hts hz))).1, image_subset_iff.2 fun z hz => (hsub (h34 (hts hz))).2,
      ?_⟩
    filter_upwards [ball_mem_nhds (c i) (half_pos hδ)] with z hz
    have hev : (fun z => χ z * conj (K z)) =ᶠ[𝓝 z] fun z => conj (K z) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy
      rw [hχ1 y hy, one_mul]
    have hz' : z ∈ ball (c i) δ := ball_subset_ball (half_le_self hδ.le) hz
    rw [(wirtinger_congr hev).2, (wirtinger_conj ((hK z hz').differentiableAt.restrictScalars ℝ)).2,
      (wirtinger_of_differentiableAt (hK z hz').differentiableAt).1, (hK z hz').deriv]
  choose φ hφ hφc hφt hφO hφk using hloc
  let u : ι → X → ℂ := fun i => (κ i).1.source.indicator (φ i ∘ (κ i).1)
  have hu : ∀ i, IsSmoothFunction (u i) ∧ tsupport (u i) ⊆ (κ i).1.symm '' tsupport (φ i) :=
    fun i => isSmoothFunction_indicator (κ i) (hφ i) (hφc i) (hφt i)
  have hsum : ∀ s : Finset ι, IsSmoothFunction fun y => ∑ i ∈ s, u i y := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using isSmoothFunction_const (X := X) 0
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hu a).1.add ih
  refine ⟨fun y => ∑ i, u i y, hsum Finset.univ, fun i e hi => ?_⟩
  set z₀ := e.1 (x i)
  have hz₀ : z₀ ∈ e.1.target := e.1.map_source hi
  set w := e.1.symm.trans (κ i).1
  have hzw : z₀ ∈ w.source := ⟨hz₀, by
    show e.1.symm z₀ ∈ (κ i).1.source
    rw [e.1.left_inv hi]
    exact mem_chart_source ℂ (x i)⟩
  have hwz : w z₀ = c i := by
    show (κ i).1 (e.1.symm z₀) = _
    rw [e.1.left_inv hi]
  have hOx : ∀ᶠ z in 𝓝 z₀, e.1.symm z ∈ O (x i) :=
    (e.1.continuousAt_symm hz₀).preimage_mem_nhds ((hO _).2.mem_nhds (by
      rw [e.1.left_inv hi]; exact (hO _).1))
  have hphi : ∀ᶠ z in 𝓝 z₀, wirtingerBar (φ i) (w z) = conj (k.1 (κ i) (w z)) :=
    (w.continuousAt hzw).eventually (by rw [hwz]; exact hφk i)
  have hev : ∀ᶠ z in 𝓝 z₀, (fun y => ∑ j, u j y) ∘ e.1.symm =ᶠ[𝓝 z] φ i ∘ w := by
    filter_upwards [hOx.eventually_nhds, w.open_source.eventually_mem hzw] with z hz hzs
    filter_upwards [hz, w.open_source.eventually_mem hzs] with z' hz' hzs'
    show ∑ j, u j (e.1.symm z') = φ i ((κ i).1 (e.1.symm z'))
    rw [Finset.sum_eq_single i (fun j _ hji => image_eq_zero_of_notMem_tsupport fun h =>
      disjoint_left.1 (hOd (mem_range_self i) (mem_range_self j) (hx.ne hji.symm)) hz'
        (hφO j ((hu j).2 h))) (by simp)]
    exact indicator_of_mem (show e.1.symm z' ∈ (κ i).1.source from hzs'.2) _
  filter_upwards [hev, hphi, w.open_source.eventually_mem hzw] with z h1 h2 hzs
  have hwd := differentiableAt_transition (κ i) e hzs
  simp only [dbar, indicator_of_mem (show z ∈ e.1.target from hzs.1)]
  rw [(wirtinger_congr h1).2,
    (wirtinger_comp_holomorphic ((hφ i).differentiable (by simp) _) hwd).2, h2,
    (k.2 (κ i) e).2.2 z hzs, map_mul, sub_self]

end Surface

variable {S : BordismB.ClosedOrientedManifold 2}

/-- **Uniqueness**: `∂̄u + k̄ = 0` only when `k = 0` and `u` is locally constant. -/
theorem eq_zero_of_dbar_add_conj (C : ComplexStructure S) {u : C.Curve → ℂ}
    (hu : IsSmoothFunction u) {k : holomorphicOneForms C.Curve}
    (h : ∀ (e : atlas ℂ C.Curve), ∀ z ∈ e.1.target, dbar u e z + conj (k.1 e z) = 0) :
    k = 0 ∧ IsLocallyConstant u := by
  have hall : ∀ e z, dbar u e z + conj (k.1 e z) = 0 := fun e z => by
    by_cases hz : z ∈ e.1.target
    · exact h e z hz
    · simp [dbar, indicator_of_notMem hz, (k.2 e e).2.1 hz]
  set w : Beltrami.smoothFunctions C.Curve := ⟨u, hu⟩
  have hk : k = 0 := by
    have h0 : Beltrami.parts (w, k) = 0 :=
      Beltrami.EnergyForm.ext (funext fun e => funext fun z => (hall e z).trans rfl)
    have hsplit : Beltrami.parts ((0 : Beltrami.smoothFunctions C.Curve), k) =
        -Beltrami.parts (w, 0) := by
      rw [eq_neg_iff_add_eq_zero, ← map_add, Prod.mk_add_mk, zero_add, add_zero, h0]
    refine Beltrami.eq_zero_of_norm_parts_inr ?_
    have hi := Beltrami.inner_parts_inr w k
    rw [hsplit, UniformSpace.Completion.coe_neg, inner_neg_right, neg_eq_zero,
      inner_self_eq_zero] at hi
    rw [hsplit, UniformSpace.Completion.coe_neg, hi, neg_zero, norm_zero]
  refine ⟨hk, MDifferentiable.isLocallyConstant (M := C.Curve) (I := 𝓘(ℂ)) (f := u) fun y => ?_⟩
  let e : atlas ℂ C.Curve := chartMem y
  have hy : y ∈ e.1.source := mem_chart_source ℂ y
  have hz := h e _ (e.1.map_source hy)
  simp only [hk, ZeroMemClass.coe_zero, Pi.zero_apply, map_zero, add_zero, dbar,
    indicator_of_mem (e.1.map_source hy)] at hz
  have := C.mdifferentiableAt_of_wirtingerBar_eq C (f := u) e (e.1.map_source hy)
    (IsSmoothFunction.differentiableAt hu e (e.1.map_source hy)) (by
      rw [C.coefficientOf_change_self e (e.1.map_source hy), zero_mul]
      exact hz)
  rwa [show (e.1.symm (e.1 y)) = y from e.1.left_inv hy] at this

end FarTopology.ConformalBlocks

end
