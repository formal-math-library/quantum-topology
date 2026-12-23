import Canon.Other.Proofs.Lemmas.Knot.LinkingNumber
import Canon.Other.Proofs.Lemmas.Topology.LoopWinding

/-!
# The phase map of a closed curve

A closed curve `γ` has a continuous map from its complement to the unit circle, half the solid
angle that it spans as seen from the point. Its winding along a second loop is the linking number
of the two loops.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology

namespace Canon

open GaussIntegral

/-- A unit vector opposite to no direction from the curve `γ` to the point `x`. -/
def IsPoleAt (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (x a : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ‖a‖ = 1 ∧ IsPole γ (fun _ => x) a 0

open scoped Classical in
/-- The phase of a closed curve at a point, half the solid angle that the curve spans there read
on the circle. Where the point has no pole it is one. -/
def gaussPhase (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  if h : ∃ a, IsPoleAt γ x a then
    Complex.exp ((primitive γ (fun _ => x) h.choose 0 / 2 : ℝ) * Complex.I)
  else 1

variable {γ δ : ℝ → EuclideanSpace ℝ (Fin 3)}

lemma gaussPhase_ne_zero (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    gaussPhase γ x ≠ 0 := by
  unfold gaussPhase
  split <;> simp

variable (hγ : ContDiff ℝ 1 γ) (hγp : Function.Periodic γ 1)

include hγ in
lemma exists_isPoleAt {x : EuclideanSpace ℝ (Fin 3)} (hx : ∀ s, γ s ≠ x) :
    ∃ a, IsPoleAt γ x a := by
  let e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  obtain ⟨a, ha, hp, -⟩ := exists_isPole (δ := fun _ => x) hγ (fun s _ => hx s) e e he he 0
  exact ⟨a, ha, hp⟩

include hγ hγp in
/-- Every pole gives the phase. -/
lemma gaussPhase_eq {x a : EuclideanSpace ℝ (Fin 3)} (hx : ∀ s, γ s ≠ x) (ha : IsPoleAt γ x a) :
    gaussPhase γ x = Complex.exp ((primitive γ (fun _ => x) a 0 / 2 : ℝ) * Complex.I) := by
  have h : ∃ a, IsPoleAt γ x a := ⟨a, ha⟩
  rw [gaussPhase, dif_pos h]
  obtain ⟨k, hk⟩ := primitive_sub (δ := fun _ => x) hγ hγp (fun s _ => hx s) h.choose_spec.1 ha.1
    h.choose_spec.2 ha.2
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨k, ?_⟩
  rw [show primitive γ (fun _ => x) h.choose 0 =
    primitive γ (fun _ => x) a 0 + 4 * Real.pi * k by linarith]
  push_cast
  ring

include hγ in
/-- The primitive seen from one pole is continuous where that is a pole. -/
lemma continuousOn_primitive (a : EuclideanSpace ℝ (Fin 3)) :
    ContinuousOn (fun y => primitive γ (fun _ => y) a 0)
      {y | ∀ s, ‖y - γ s‖ + ⟪a, y - γ s⟫ ≠ 0} := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hγc := hγ.continuous
  have hγ' := hγ.continuous_deriv le_rfl
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (y : {y | ∀ s, ‖y - γ s‖ + ⟪a, y - γ s⟫ ≠ 0}) s =>
      polePotential a (y.1 - γ s) (deriv γ s)) ?_ 0 1
  simp only [polePotential, triple_def]
  refine Continuous.div (by fun_prop) (by fun_prop) fun z => ?_
  have h : ‖z.1.1 - γ z.2‖ + ⟪a, z.1.1 - γ z.2⟫ ≠ 0 := z.1.2 z.2
  refine mul_ne_zero (fun h0 => h ?_) h
  rw [h0, norm_eq_zero.1 h0, inner_zero_right, add_zero]

include hγ hγp in
/-- The phase is continuous away from the curve. -/
lemma continuousOn_gaussPhase : ContinuousOn (gaussPhase γ) {x | ∀ s, γ s ≠ x} := by
  intro x hx
  obtain ⟨a, ha⟩ := exists_isPoleAt hγ hx
  let O : Set (EuclideanSpace ℝ (Fin 3)) :=
    {y | ∀ s ∈ Icc (0 : ℝ) 1, ‖y - γ s‖ + ⟪a, y - γ s⟫ ≠ 0}
  have hγc := hγ.continuous
  have hO : O ∈ 𝓝 x := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
    have hc : Continuous fun z : EuclideanSpace ℝ (Fin 3) × ℝ =>
        ‖z.1 - γ z.2‖ + ⟪a, z.1 - γ z.2⟫ := by fun_prop
    exact (hc.continuousAt (x := (x, s))).eventually_ne (ha.2 s)
  have hpole : ∀ y ∈ O, ∀ s, ‖y - γ s‖ + ⟪a, y - γ s⟫ ≠ 0 := fun y hy s => by
    obtain ⟨s', hs', he⟩ := hγp.exists_mem_Ico₀ one_pos s
    rw [he]
    exact hy s' (Ico_subset_Icc_self hs')
  have hcont := continuousOn_iff_continuous_domRestrict.1
    ((continuousOn_primitive hγ a).mono hpole)
  have hon : ContinuousOn (fun y => Complex.exp
      ((primitive γ (fun _ => y) a 0 / 2 : ℝ) * Complex.I)) O := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (hcont.div_const 2)).mul continuous_const)
  refine ((hon.continuousAt hO).continuousWithinAt).congr_of_eventuallyEq ?_
    (gaussPhase_eq hγ hγp hx ha)
  filter_upwards [mem_nhdsWithin_of_mem_nhds hO, self_mem_nhdsWithin] with y hy hy'
  exact gaussPhase_eq hγ hγp hy' ⟨ha.1, hpole y hy⟩

lemma continuous_gaussPhase_comp {X : Type*} [TopologicalSpace X] (hγ : ContDiff ℝ 1 γ)
    (hγp : Function.Periodic γ 1) {f : X → EuclideanSpace ℝ (Fin 3)} (hf : Continuous f)
    (hne : ∀ x s, γ s ≠ f x) : Continuous fun x => gaussPhase γ (f x) :=
  (continuousOn_gaussPhase hγ hγp).comp_continuous hf hne

/-- The winding of the phase of `γ` along `δ` is the linking number. -/
theorem hasLogShift_gaussPhase (h : AreDisjointLoops γ δ) :
    HasLogShift (fun t => gaussPhase γ (δ t)) (linkingNumber h) := by
  obtain ⟨hγ, hδ, hγp, hδp, hne⟩ := h
  have hJ := continuous_inner_integral hγ hδ hne
  set S : ℝ → ℝ := fun u => ∫ t in (0 : ℝ)..u, ∫ s in (0 : ℝ)..1, density γ δ s t with hS
  set Φ : ℝ → ℂ := fun t =>
    gaussPhase γ (δ t) * Complex.exp (-((S t / 2 : ℝ) * Complex.I)) with hΦd
  have hΦ : IsLocallyConstant Φ := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    obtain ⟨a, ha⟩ := exists_isPoleAt hγ fun s => hne s t
    obtain ⟨ε, hε, hball⟩ :=
      Metric.eventually_nhds_iff_ball.1 (eventually_isPole (t := t) hγ hδ hγp ha.2)
    have hd : ∀ x ∈ Metric.ball t ε,
        HasDerivAt (fun x => primitive γ δ a x - S x) 0 x := fun x hx =>
      ((hasDerivAt_primitive hγ hδ hγp hne ha.1 (hball x hx)).sub
        (hJ.integral_hasStrictDerivAt 0 x).hasDerivAt).congr_deriv (sub_self _)
    filter_upwards [Metric.ball_mem_nhds t hε] with u hu
    have hconst : primitive γ δ a u - S u = primitive γ δ a t - S t :=
      Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball t ε).isPreconnected
        (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
        (fun x hx => (hd x hx).deriv) hu (Metric.mem_ball_self hε)
    simp only [hΦd]
    rw [gaussPhase_eq hγ hγp (fun s => hne s t) ha,
      gaussPhase_eq hγ hγp (fun s => hne s u) ⟨ha.1, hball u hu⟩, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1
    have e : ∀ x, primitive γ (fun _ => δ x) a 0 = primitive γ δ a x := fun _ => rfl
    rw [e, e, show primitive γ δ a u = primitive γ δ a t - S t + S u by linarith]
    push_cast
    ring
  have hS0 : S 0 = 0 := by simp [hS]
  have hC : ∀ t, Φ t = Φ 0 := fun t => hΦ.apply_eq_of_isPreconnected isPreconnected_univ
    (mem_univ t) (mem_univ 0)
  have hne0 : Φ 0 ≠ 0 := mul_ne_zero (gaussPhase_ne_zero γ _) (Complex.exp_ne_zero _)
  refine ⟨fun t => Complex.log (Φ 0) + (S t / 2 : ℝ) * Complex.I, ?_, fun t => ?_, fun t => ?_⟩
  · exact continuous_const.add ((Complex.continuous_ofReal.comp
      ((intervalIntegral.continuous_primitive (fun a b => hJ.intervalIntegrable a b) 0).div_const
        2)).mul continuous_const)
  · rw [Complex.exp_add, Complex.exp_log hne0, ← hC t, hΦd, mul_assoc, ← Complex.exp_add]
    simp
  · have hper : Function.Periodic (fun t => ∫ s in (0 : ℝ)..1, density γ δ s t) 1 := fun x => by
      simp only [density, periodic_deriv hδp x, hδp x]
    have hS1 : S (t + 1) = S t + S 1 := by
      have h1 := hper.intervalIntegral_add_eq_add 0 t
        (fun a b => hJ.intervalIntegrable a b)
      simpa [hS, add_comm] using h1
    have hlk : S 1 = 4 * Real.pi * linkingNumber (γ := γ) (δ := δ) ⟨hγ, hδ, hγp, hδp, hne⟩ := by
      rw [linkingNumber_cast, gaussLinkingIntegral_eq_density]
      field_simp
      simp [hS]
    simp only [hS1, hlk]
    push_cast
    ring

/-- Linking numbers are found as windings of the phase. -/
lemma linkingNumber_eq_of_hasLogShift (h : AreDisjointLoops γ δ) {k : ℤ}
    (hk : HasLogShift (fun t => gaussPhase γ (δ t)) k) : linkingNumber h = k :=
  (hasLogShift_gaussPhase h).unique hk

end Canon
