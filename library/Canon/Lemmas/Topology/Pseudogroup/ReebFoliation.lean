/-
The foliation of the product of the two-sphere and the circle by two Reeb components.
-/
import Canon.Topology.Pseudogroup.Taut
import Canon.Lemmas.Topology.Pseudogroup.TransverseDirection
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The Reeb foliation of `S² × S¹`

Space without the origin, foliated by horizontal planes, is invariant under scalings by positive
numbers.  Modulo the scalings by powers of `exp (2π)` it is `S² × S¹`, foliated with one compact
leaf, a torus, between two Reeb components.

* `Topology.Pseudogroup.reebFoliation`: this foliation.
* `Topology.Pseudogroup.isSmoothFoliation_reebFoliation`,
  `Topology.Pseudogroup.isCoorientable_reebFoliation`: it is smooth and co-orientable.
* `Topology.Pseudogroup.not_isTopologicallyTaut_reebFoliation`: no closed transversal meets the
  torus leaf.
-/

namespace Topology.Pseudogroup

open Set Filter
open scoped _root_.Manifold _root_.Topology ContDiff

/-- Space, in which the spheres lie. -/
abbrev ReebSpace := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of space. -/
abbrev ReebSphere := Metric.sphere (0 : ReebSpace) 1

/-- The model of the foliations of codimension one of a three-manifold. -/
abbrev ReebModel := EuclideanSpace ℝ (Fin (3 - 1)) × EuclideanSpace ℝ (Fin 1)

/-- Space has dimension three. -/
theorem finrank_reebSpace : Fact (Module.finrank ℝ ReebSpace = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

attribute [local instance] finrank_reebSpace

attribute [local instance] finrank_real_complex_fact'

/-- Space as the product of a horizontal plane and a vertical line. -/
noncomputable def reebSplit : ReebSpace ≃L[ℝ] ReebModel :=
  ContinuousLinearEquiv.ofFinrankEq (by simp)

/-- The height of a point of space over the horizontal plane through the origin. -/
noncomputable def reebHeight (x : ReebSpace) : ℝ := (reebSplit x).2 0

/-- A point of the sphere. -/
noncomputable def reebPole : ReebSphere := ⟨EuclideanSpace.single 0 1, by simp⟩

/-- The direction of a point of space, with a chosen value at the origin. -/
noncomputable def reebDirection (x : ReebSpace) : ReebSphere :=
  if h : x = 0 then reebPole else ⟨‖x‖⁻¹ • x, by simp [norm_smul, h]⟩

theorem coe_reebDirection {x : ReebSpace} (h : x ≠ 0) :
    (reebDirection x : ReebSpace) = ‖x‖⁻¹ • x := by
  rw [reebDirection, dif_neg h]

theorem continuousOn_reebDirection : ContinuousOn reebDirection {0}ᶜ := by
  rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
  exact ((continuousOn_id.norm.inv₀ fun x hx => norm_ne_zero_iff.2 hx).smul
    continuousOn_id).congr fun x hx => coe_reebDirection hx

/-- Polar coordinates, from the product of the sphere and the line onto space without the
origin. -/
noncomputable def reebPolar : OpenPartialHomeomorph (ReebSphere × ℝ) ReebSpace where
  toFun p := Real.exp p.2 • (p.1 : ReebSpace)
  invFun x := (reebDirection x, Real.log ‖x‖)
  source := univ
  target := {0}ᶜ
  map_source' p _ := smul_ne_zero (Real.exp_ne_zero _) (ne_zero_of_mem_unit_sphere p.1)
  map_target' _ _ := mem_univ _
  left_inv' p _ := by
    have h1 : ‖(p.1 : ReebSpace)‖ = 1 := norm_eq_of_mem_sphere p.1
    have hn : ‖Real.exp p.2 • (p.1 : ReebSpace)‖ = Real.exp p.2 := by
      rw [norm_smul, h1, mul_one, Real.norm_eq_abs, Real.abs_exp]
    refine Prod.ext (Subtype.ext ?_) (by rw [hn, Real.log_exp])
    rw [coe_reebDirection (smul_ne_zero (Real.exp_ne_zero _) (ne_zero_of_mem_unit_sphere p.1)),
      hn, smul_smul, inv_mul_cancel₀ (Real.exp_ne_zero _), one_smul]
  right_inv' x hx := by
    rw [coe_reebDirection hx, Real.exp_log (norm_pos_iff.2 hx), smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.2 hx), one_smul]
  open_source := isOpen_univ
  open_target := isOpen_compl_singleton
  continuousOn_toFun := by fun_prop
  continuousOn_invFun := continuousOn_reebDirection.prodMk
    (continuousOn_id.norm.log fun x hx => norm_ne_zero_iff.2 hx)

/-- The angle on the circle near the point at angle `a`. -/
noncomputable def angleBranch (a : ℝ) : OpenPartialHomeomorph Circle ℝ where
  toFun w := a + Complex.arg ((w * (Circle.exp a)⁻¹ : Circle) : ℂ)
  invFun t := Circle.exp t
  source := {w | ((w * (Circle.exp a)⁻¹ : Circle) : ℂ) ∈ Complex.slitPlane}
  target := Ioo (a - Real.pi) (a + Real.pi)
  map_source' w hw := by
    have h1 := Complex.neg_pi_lt_arg ((w * (Circle.exp a)⁻¹ : Circle) : ℂ)
    have h2 := lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.slitPlane_arg_ne_pi hw)
    constructor <;> linarith
  map_target' t ht := by
    show ((Circle.exp t * (Circle.exp a)⁻¹ : Circle) : ℂ) ∈ Complex.slitPlane
    rw [← div_eq_mul_inv, ← Circle.exp_sub, Complex.mem_slitPlane_iff_arg,
      Circle.arg_exp (by linarith [ht.1]) (by linarith [ht.2])]
    exact ⟨by linarith [ht.2], Circle.coe_ne_zero _⟩
  left_inv' w _ := by
    rw [Circle.exp_add, Circle.exp_arg, mul_comm (Circle.exp a), inv_mul_cancel_right]
  right_inv' t ht := by
    rw [← div_eq_mul_inv, ← Circle.exp_sub,
      Circle.arg_exp (by linarith [ht.1]) (by linarith [ht.2]), add_sub_cancel]
  open_source := Complex.isOpen_slitPlane.preimage (by fun_prop)
  open_target := isOpen_Ioo
  continuousOn_toFun := continuousOn_const.add fun w hw =>
    ((Complex.continuousAt_arg hw).comp
      (f := fun w : Circle => ((w * (Circle.exp a)⁻¹ : Circle) : ℂ))
      (by fun_prop)).continuousWithinAt
  continuousOn_invFun := Circle.exp.continuous.continuousOn

/-- The chart of `S² × S¹` that unwraps the circle near angle `a` and reads the result in polar
coordinates in space. -/
noncomputable def reebChart (a : ℝ) :
    OpenPartialHomeomorph (ReebSphere × Circle) ReebModel :=
  (((OpenPartialHomeomorph.refl ReebSphere).prod (angleBranch a)).trans reebPolar).trans
    reebSplit.toHomeomorph.toOpenPartialHomeomorph

theorem mem_source_reebChart {a : ℝ} {p : ReebSphere × Circle} :
    p ∈ (reebChart a).source ↔ p.2 ∈ (angleBranch a).source := by
  simp [reebChart, reebPolar]

theorem reebChart_apply_snd (a : ℝ) (p : ReebSphere × Circle) :
    (reebChart a p).2 0 = Real.exp (angleBranch a p.2) * reebHeight p.1 := by
  show (reebSplit (Real.exp (angleBranch a p.2) • (p.1 : ReebSpace))).2 0 = _
  rw [map_smul, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul]
  rfl

theorem exists_mem_source_reebChart (p : ReebSphere × Circle) :
    ∃ a, p ∈ (reebChart a).source :=
  ⟨Complex.arg (p.2 : ℂ), mem_source_reebChart.2 (by
    show ((p.2 * (Circle.exp _)⁻¹ : Circle) : ℂ) ∈ Complex.slitPlane
    rw [Circle.exp_arg, mul_inv_cancel]
    simp)⟩

/-- Where two of the charts overlap, the one is the other scaled by a positive number, the same
near each point. -/
theorem eventually_reebTransition (a b : ℝ) {z : ReebModel}
    (hz : z ∈ ((reebChart a).symm.trans (reebChart b)).source) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ q in 𝓝 z, ((reebChart a).symm.trans (reebChart b) q).2 = c • q.2 := by
  set T := (reebChart a).symm.trans (reebChart b) with hT
  let u : ReebModel → Circle := fun q => ((reebChart a).symm q).2
  let k : ReebModel → ℝ := fun q => angleBranch b (u q) - angleBranch a (u q)
  have hmem : ∀ q ∈ T.source, u q ∈ (angleBranch a).source ∧ u q ∈ (angleBranch b).source :=
    fun q hq => ⟨mem_source_reebChart.1 ((reebChart a).map_target hq.1),
      mem_source_reebChart.1 hq.2⟩
  have hexp : ∀ q ∈ T.source, (T q).2 = Real.exp (k q) • q.2 := fun q hq => by
    set p := (reebChart a).symm q with hp
    have h1 := congrArg Prod.snd ((reebChart a).right_inv hq.1)
    show (reebChart b p).2 = _
    rw [← h1, ← hp, ← coordOne_apply_zero (reebChart b p).2,
      ← coordOne_apply_zero (reebChart a p).2, reebChart_apply_snd, reebChart_apply_snd,
      ← map_smul, smul_eq_mul, ← mul_assoc, ← Real.exp_add]
    congr 3
    simp only [k, u, ← hp]
    ring
  have hint : ∀ q ∈ T.source, ∃ m : ℤ, k q = m * (2 * Real.pi) := fun q hq => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1
      (((angleBranch b).left_inv (hmem q hq).2).trans ((angleBranch a).left_inv (hmem q hq).1).symm)
    exact ⟨m, by simp only [k]; linarith⟩
  have hc : ContinuousAt k z := by
    have hu : ContinuousAt u z :=
      continuous_snd.continuousAt.comp ((reebChart a).continuousAt_symm hz.1)
    exact (((angleBranch b).continuousAt (hmem z hz).2).comp hu).sub
      (((angleBranch a).continuousAt (hmem z hz).1).comp hu)
  obtain ⟨m, hm⟩ := hint z hz
  refine ⟨Real.exp (k z), Real.exp_pos _, ?_⟩
  filter_upwards [T.open_source.mem_nhds hz,
    hc.eventually (Metric.ball_mem_nhds _ Real.pi_pos)] with q hq hball
  obtain ⟨i, hi⟩ := hint q hq
  have h2 : |((i - m : ℤ) : ℝ) * (2 * Real.pi)| < 1 * (2 * Real.pi) := by
    rw [Real.dist_eq, hi, hm] at hball
    push_cast
    rw [abs_lt] at hball ⊢
    constructor <;> linarith [Real.pi_pos]
  rw [abs_mul, abs_of_pos Real.two_pi_pos, mul_lt_mul_iff_of_pos_right Real.two_pi_pos,
    ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff, sub_eq_zero] at h2
  rw [hexp q hq, hi, hm, h2]

/-- The atlas of `S² × S¹` by polar coordinates in space. -/
noncomputable def reebAtlas :
    (horizontal (EuclideanSpace ℝ (Fin (3 - 1))) (EuclideanSpace ℝ (Fin 1))).Atlas
      (ReebSphere × Circle) :=
  ⟨range reebChart, fun p => (exists_mem_source_reebChart p).elim fun a ha =>
      ⟨_, ⟨a, rfl⟩, ha⟩, by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ z hz
    obtain ⟨c, hc, he⟩ := eventually_reebTransition a b hz
    exact ⟨(Homeomorph.smulOfNeZero c hc.ne').toOpenPartialHomeomorph, mem_univ _, mem_univ _, he⟩⟩

/-- The foliation of `S² × S¹` induced by the horizontal planes of space, with two Reeb
components. -/
noncomputable def reebFoliation : CodimensionFoliation 3 1 (ReebSphere × Circle) :=
  reebAtlas.toManifold

theorem reebChart_mem_charts (a : ℝ) : reebChart a ∈ reebFoliation.charts :=
  Atlas.charts_subset_charts_toManifold _ ⟨a, rfl⟩

/-- The charts by polar coordinates keep the transverse direction: the foliation is
co-orientable. -/
theorem preservesTransverseDirection_reebChart (a b : ℝ) :
    PreservesTransverseDirection (reebChart a) (reebChart b) := fun z hz => by
  obtain ⟨c, hc, he⟩ := eventually_reebTransition a b hz
  refine ⟨_, he, fun p hp q hq hpq => ?_⟩
  rw [mem_ofPred_eq] at hp hq
  rw [hp, hq, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  exact mul_lt_mul_of_pos_left hpq hc

/-- The foliation by two Reeb components is co-orientable. -/
theorem isCoorientable_reebFoliation : IsCoorientable reebFoliation :=
  ⟨range reebChart, fun _ ⟨a, ha⟩ => ha ▸ reebChart_mem_charts a,
    fun p => (exists_mem_source_reebChart p).elim fun a ha => ⟨_, ⟨a, rfl⟩, ha⟩, by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact preservesTransverseDirection_reebChart a b⟩

/-- The leaf through a point of height zero stays at height zero: it lies on the torus. -/
theorem reebHeight_eq_zero_of_mem_leaf {p q : ReebSphere × Circle} (hp : reebHeight p.1 = 0)
    (hq : q ∈ leaf reebFoliation p) : reebHeight q.1 = 0 := by
  have h := eq_of_mem_leaf (F := reebFoliation)
    (D := fun r : ReebSphere × Circle => reebHeight r.1 = 0) (fun φ hφ z hz => ?_) hq
  · exact h.symm ▸ hp
  obtain ⟨a, ha⟩ := exists_mem_source_reebChart z
  obtain ⟨g, hg, he⟩ :=
    eventually_snd_transition (reebChart_mem_charts a) hφ ha hz
  have hsrc : ∀ᶠ w in 𝓝 z, (reebChart a w).2 ∈ g.source :=
    (continuous_snd.continuousAt.comp ((reebChart a).continuousAt ha)).eventually
      (g.open_source.mem_nhds hg)
  filter_upwards [he, hsrc] with w hw hw' heq
  rw [hw, he.self_of_nhds] at heq
  have h0 := congrArg (fun y : EuclideanSpace ℝ (Fin 1) => y 0) (g.injOn hw' hg heq)
  simp only [reebChart_apply_snd] at h0
  refine propext ⟨fun hh => ?_, fun hh => ?_⟩
  · rw [hh, mul_zero, eq_comm, mul_eq_zero] at h0
    exact h0.resolve_left (Real.exp_ne_zero _)
  · rw [hh, mul_zero, mul_eq_zero] at h0
    exact h0.resolve_left (Real.exp_ne_zero _)

/-- A closed transversal cannot reach height zero: it would cross the torus in one direction
only, and so could not close. -/
theorem reebHeight_ne_zero_of_isClosedTransversal {γ : ℝ → ReebSphere × Circle}
    (hγ : IsClosedTransversal reebFoliation γ) (t : ℝ) : reebHeight (γ t).1 ≠ 0 := by
  suffices H : ∀ γ : ℝ → ReebSphere × Circle, IsClosedTransversal reebFoliation γ →
      CrossesUpward (range reebChart) γ → ∀ t, reebHeight (γ t).1 ≠ 0 by
    rcases hγ.crossesUpward_or (S := range reebChart)
      (fun _ ⟨a, ha⟩ => ha ▸ reebChart_mem_charts a)
      (fun p => (exists_mem_source_reebChart p).elim fun a ha => ⟨_, ⟨a, rfl⟩, ha⟩)
      (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact preservesTransverseDirection_reebChart a b)
      with h | h
    · exact H γ hγ h t
    · have := H _ (by simpa using hγ.comp_affine (Or.inr rfl) 0) h (-t)
      simpa using this
  clear! γ t
  intro γ hγ hup t₀ ht₀
  set f : ℝ → ℝ := fun t => reebHeight (γ t).1 with hf
  have hfc : Continuous f :=
    (PiLp.continuous_apply 2 _ 0).comp (continuous_snd.comp (reebSplit.continuous.comp
      (continuous_subtype_val.comp (continuous_fst.comp hγ.1))))
  have cross : ∀ t, f t = 0 →
      ∃ δ > 0, (∀ s ∈ Ioo (t - δ) t, f s < 0) ∧ ∀ s ∈ Ioo t (t + δ), 0 < f s := by
    intro t ht
    obtain ⟨a, ha⟩ := exists_mem_source_reebChart (γ t)
    obtain ⟨δ, hδ, hm⟩ := hup t _ ⟨a, rfl⟩ ha
    simp only [reebChart_apply_snd] at hm
    have htm : t ∈ Ioo (t - δ) (t + δ) := by constructor <;> linarith
    have h0 : Real.exp (angleBranch a (γ t).2) * f t = 0 := by rw [ht, mul_zero]
    refine ⟨δ, hδ, fun s hs => ?_, fun s hs => ?_⟩
    · have h := (hm ⟨hs.1, by linarith [hs.2]⟩ htm hs.2).trans_eq h0
      by_contra h'
      exact h.not_ge (mul_nonneg (Real.exp_pos _).le (not_lt.1 h'))
    · have h := h0.symm.trans_lt (hm htm ⟨by linarith [hs.1], hs.2⟩ hs.1)
      exact pos_of_mul_pos_right h (Real.exp_pos _).le
  obtain ⟨δ, hδ, -, hpos⟩ := cross t₀ ht₀
  set K := Icc (t₀ + min δ 1 / 2) (t₀ + 1) ∩ f ⁻¹' {0} with hK
  have hδ1 : 0 < min δ 1 := lt_min hδ one_pos
  have m1 := min_le_left δ 1
  have m2 := min_le_right δ 1
  have h1 : t₀ + 1 ∈ K := ⟨⟨by linarith, le_rfl⟩, by
    show reebHeight (γ (t₀ + 1)).1 = 0
    rw [hγ.2.1 t₀]
    exact ht₀⟩
  obtain ⟨t₁, ht₁, hleast⟩ :=
    (isCompact_Icc.inter_right (isClosed_singleton.preimage hfc)).exists_isLeast ⟨_, h1⟩
  obtain ⟨ε, hε, hneg, -⟩ := cross t₁ ht₁.2
  have hlt : t₀ + min δ 1 / 2 < t₁ := by
    refine lt_of_le_of_ne ht₁.1.1 fun h => ?_
    exact (hpos t₁ ⟨by linarith, by linarith⟩).ne' ht₁.2
  obtain ⟨s, hs₁, hs₂⟩ : ∃ s, max (t₀ + min δ 1 / 2) (t₁ - ε) < s ∧ s < t₁ :=
    exists_between (max_lt hlt (by linarith))
  have hsle := le_max_left (t₀ + min δ 1 / 2) (t₁ - ε)
  have hsε := le_max_right (t₀ + min δ 1 / 2) (t₁ - ε)
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' (show t₀ + min δ 1 / 2 ≤ s by linarith)
    hfc.continuousOn
    ⟨(hneg s ⟨by linarith, hs₂⟩).le, (hpos _ ⟨by linarith, by linarith⟩).le⟩
  have := hleast (show r ∈ K from ⟨⟨hr.1, by linarith [hr.2, ht₁.1.2]⟩, hr0⟩)
  linarith [hr.2]

/-- The torus is not empty. -/
theorem exists_reebHeight_eq_zero : ∃ p : ReebSphere × Circle, reebHeight p.1 = 0 := by
  set x : ReebSpace := reebSplit.symm (EuclideanSpace.single 0 1, 0) with hx
  have hne : x ≠ 0 := by
    rw [hx, ne_eq, map_eq_zero_iff _ reebSplit.symm.injective, Prod.ext_iff]
    rintro ⟨h, -⟩
    simpa using congrArg norm h
  refine ⟨(reebDirection x, 1), ?_⟩
  show (reebSplit (reebDirection x : ReebSpace)).2 0 = 0
  rw [coe_reebDirection hne, map_smul, hx, ContinuousLinearEquiv.apply_symm_apply]
  simp

/-- No closed transversal meets the torus leaf, so the foliation is not taut, not even
topologically. -/
theorem not_isTopologicallyTaut_reebFoliation : ¬ IsTopologicallyTaut reebFoliation := by
  intro h
  obtain ⟨p, hp⟩ := exists_reebHeight_eq_zero
  obtain ⟨γ, hγ, t, ht⟩ := h p
  exact reebHeight_ne_zero_of_isClosedTransversal hγ t (reebHeight_eq_zero_of_mem_leaf hp ht)

/-- The direction is smooth away from the origin. -/
theorem contMDiffOn_reebDirection :
    ContMDiffOn 𝓘(ℝ, ReebSpace) (𝓡 2) ∞ reebDirection ({0}ᶜ : Set ReebSpace) := by
  intro x hx
  set U : TopologicalSpace.Opens ReebSpace := ⟨{0}ᶜ, isOpen_compl_singleton⟩ with hU
  have h : ContMDiff 𝓘(ℝ, ReebSpace) 𝓘(ℝ, ReebSpace) ∞
      fun y : U => ‖(y : ReebSpace)‖⁻¹ • (y : ReebSpace) := fun y =>
    contMDiffAt_subtype_iff.2 (contMDiffAt_iff_contDiffAt.2
      (((contDiffAt_norm ℝ y.2).inv (norm_ne_zero_iff.2 y.2)).smul contDiffAt_id))
  have h' : ContMDiff 𝓘(ℝ, ReebSpace) (𝓡 2) ∞ fun y : U => reebDirection y := by
    have := h.codRestrict_sphere (n := 2) fun y => by
      rw [mem_sphere_zero_iff_norm]
      simp [norm_smul, show (y : ReebSpace) ≠ 0 from y.2]
    exact this.congr fun y => Subtype.ext (coe_reebDirection y.2)
  exact (contMDiffAt_subtype_iff (x := (⟨x, hx⟩ : U)).1 (h' ⟨x, hx⟩)).contMDiffWithinAt

/-- The angle is smooth on the domain of its branch. -/
theorem contMDiffOn_angleBranch (a : ℝ) :
    ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ (angleBranch a) (angleBranch a).source := by
  intro w hw
  let c : ℂ := ((Circle.exp a)⁻¹ : Circle)
  have h : ContDiffAt ℝ ∞ (fun z : ℂ => a + (Complex.log (z * c)).im) (w : ℂ) :=
    contDiffAt_const.add (Complex.imCLM.contDiff.contDiffAt.comp (w : ℂ)
      (((Complex.contDiffAt_log (show (w : ℂ) * c ∈ Complex.slitPlane by
        rw [← Circle.coe_mul]; exact hw)).restrict_scalars ℝ).comp (w : ℂ)
        (f := fun z : ℂ => z * c) (contDiffAt_id.mul contDiffAt_const)))
  have hv : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun u : Circle => (u : ℂ)) w :=
    (contMDiff_coe_sphere (E := ℂ) (n := 1)) w
  refine ((h.contMDiffAt.comp w (f := fun u : Circle => (u : ℂ)) hv).congr_of_eventuallyEq
    (Eventually.of_forall fun u => ?_)).contMDiffWithinAt
  show a + Complex.arg _ = a + (Complex.log _).im
  rw [Complex.log_im, Circle.coe_mul]

/-- The charts by polar coordinates are diffeomorphisms. -/
theorem isSmoothFoliation_reebFoliation :
    IsSmoothFoliation ((𝓡 2).prod (𝓡 1)) reebFoliation := fun p => by
  obtain ⟨a, ha⟩ := exists_mem_source_reebChart p
  refine ⟨_, reebChart_mem_charts a, ha, ?_, ?_⟩
  · refine reebSplit.contDiff.contMDiff.comp_contMDiffOn ?_
    refine ContMDiffOn.smul (Real.contDiff_exp.contMDiff.comp_contMDiffOn
      ((contMDiffOn_angleBranch a).comp contMDiff_snd.contMDiffOn fun q hq =>
        mem_source_reebChart.1 hq))
      ((contMDiff_coe_sphere (E := ReebSpace) (n := 2)).comp contMDiff_fst).contMDiffOn
  · have hmaps : ∀ q ∈ (reebChart a).target, reebSplit.symm q ∈ ({0}ᶜ : Set ReebSpace) :=
      fun q hq => hq.2.1
    refine ContMDiffOn.prodMk
      (contMDiffOn_reebDirection.comp reebSplit.symm.contDiff.contMDiff.contMDiffOn hmaps)
      (contMDiff_circleExp.comp_contMDiffOn fun q hq => ?_)
    exact (contMDiffAt_iff_contDiffAt.2 ((((contDiffAt_norm ℝ (hmaps q hq)).log
      (norm_ne_zero_iff.2 (hmaps q hq)))).comp q
        reebSplit.symm.contDiff.contDiffAt)).contMDiffWithinAt

end Topology.Pseudogroup
