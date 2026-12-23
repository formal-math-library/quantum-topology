/-
The part of order zero of the linearisation converges uniformly when its coefficients do.
-/
import Canon.Lemmas.Manifold.FrameComparison.StructureFunction
import Canon.Lemmas.SeibergWitten.ChernSimonsDirac
import Canon.Lemmas.SeibergWitten.Cylinder.EndOperator

/-!
# Uniform convergence of the coefficients of the linearisation

The part of order zero of the linearised operator is a continuous function of the structure
functions of the frame, of the direction with its derivatives along the frame and of the
configuration.  So on a manifold which need not be compact it converges uniformly when these do
and the limits are bounded.  The structure functions of frames whose matrices in `e` tend
uniformly to the identity with their derivatives tend uniformly to those of `e`.

## Main results

* `SeibergWitten.Cylinder.eventually_forall_norm_comp_sub_le`: continuous functions keep uniform
  convergence towards a limit in a compact set.
* `SeibergWitten.Cylinder.eventually_norm_linearizationField_sub_le`: the part of order zero.
* `SeibergWitten.Cylinder.eventually_abs_structureFunction_sub_le`: the structure functions.
-/

open scoped Manifold ContDiff Topology Uniformity
open Set Quaternion Manifold Filter Module Metric

set_option maxSynthPendingDepth 3

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {α : Type*} {l : Filter α}

/-- **Uniform convergence towards a limit in a compact set is kept by continuous functions.** -/
theorem eventually_forall_norm_comp_sub_le {X Y Z : Type*} [NormedAddCommGroup Y]
    [NormedAddCommGroup Z] {F : Y → Z} {K : Set Y} (hK : IsCompact K)
    (hF : ∀ y ∈ K, ContinuousAt F y) {J : α → X → Y} {J₀ : X → Y} (hJ₀ : ∀ x, J₀ x ∈ K)
    (h : ∀ ε > 0, ∀ᶠ n in l, ∀ x, ‖J n x - J₀ x‖ ≤ ε) :
    ∀ ε > 0, ∀ᶠ n in l, ∀ x, ‖F (J n x) - F (J₀ x)‖ ≤ ε := by
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_uniformity_dist.1
    (hK.uniformContinuousAt_of_continuousAt F hF (Metric.dist_mem_uniformity hε))
  filter_upwards [h (δ / 2) (half_pos hδ)] with n hn x
  rw [← dist_eq_norm, dist_comm]
  exact le_of_lt (hδ' (a := J₀ x) (b := J n x) (by
    rw [dist_comm, dist_eq_norm]
    exact (hn x).trans_lt (half_lt_self hδ)) (hJ₀ x))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x}

/-- The coefficients: structure functions, derivatives of the direction, direction. -/
private abbrev Coeff : Type :=
  (Fin 3 → Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) × (Fin 3 → ℝ)

private def coeffSymbol (p : Coeff) (v : V₈) : V₈ :=
  (∑ i, imQ (Pi.single i 1) * ((1 / 2 : ℝ) • (imQ ![(p.1 i 1 2 - p.1 1 2 i + p.1 2 i 1) / 2,
      (p.1 i 2 0 - p.1 2 0 i + p.1 0 i 2) / 2, (p.1 i 0 1 - p.1 0 1 i + p.1 1 i 0) / 2] * v.1)
      - (1 / 2 : ℝ) • (v.1 * imQ (p.2.1 i) * imQ p.2.2)),
    fun k => ∑ m, p.1 (k + 1) (k + 2) m * v.2.1 m,
    -2 * ∑ i, (∑ j, p.1 j i j) * v.2.1 i)

private theorem continuous_coeffSymbol (v : V₈) : Continuous fun p : Coeff => coeffSymbol p v := by
  have hi : Continuous imQ := continuous_imQ
  unfold coeffSymbol
  fun_prop

/-- The value of the part of order zero in terms of its coefficients. -/
private theorem linearizationField_apply (he : IsLocalFrameOn I E ∞ e univ)
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) 1 (direction he u)) (c : M → C₇) (x : M) (v : V₈) :
    linearizationField he u c x v =
      tripleEquiv (coeffSymbol (fun i j k => structureFunction he i j k x,
        fun i => frameDeriv e i (direction he u) x, direction he u x) v) +
      tripleEquiv (linearizationCrossFun (direction he u x) (c x) v) := by
  rw [linearizationField, add_apply, baseAt_apply]
  refine congrArg₂ (· + ·) (congrArg tripleEquiv (Prod.ext ?_ (Prod.ext (funext fun k => ?_) ?_)))
    rfl
  · have hspin : ∀ i, spinCoeff he i x = imQ ![frameLeviCivitaCoeff he i 1 2 x,
        frameLeviCivitaCoeff he i 2 0 x, frameLeviCivitaCoeff he i 0 1 x] := fun i => rfl
    simp only [linearizationSymbol, linearizationSpinor, dirac, spinorDeriv, coeffSymbol, hspin,
      frameDeriv_imQ_direction_of_contMDiff he hdir]
    simp [clifford, spinorSMul, frameLeviCivitaCoeff]
  · simp only [linearizationSymbol, linearizationForm, coeffSymbol]
    simp [quadraticPolar_im, spinorInner, spinorSMul, clifford]
  · simp only [linearizationSymbol, linearizationFunction, coeffSymbol]
    simp [spinorInner, spinorSMul, frameDivergence]

private def coeffValue (v : V₈) (p : Coeff × C₇) : TripleSpace :=
  tripleEquiv (coeffSymbol p.1 v) + tripleEquiv (linearizationCrossFun p.1.2.2 p.2 v)

private theorem continuous_crossFun {X : Type*} [TopologicalSpace X] {f : X → Fin 3 → ℝ}
    {g : X → C₇} (hf : Continuous f) (hg : Continuous g) (v : V₈) :
    Continuous fun p => linearizationCrossFun (f p) (g p) v := by
  have hi : Continuous imQ := continuous_imQ
  have hr : Continuous fun q : ℍ[ℝ] => q.re := Quaternion.continuous_re
  simp only [linearizationCrossFun, quadraticPolar_im, spinorInner, spinorSMul, clifford]
  fun_prop

private theorem continuous_coeffValue (v : V₈) : Continuous (coeffValue v) :=
  (tripleEquiv.continuous.comp' ((continuous_coeffSymbol v).comp' continuous_fst)).add
    (tripleEquiv.continuous.comp' (continuous_crossFun
      (continuous_snd.comp' (continuous_snd.comp' continuous_fst)) continuous_snd v))

variable [FiniteDimensional ℝ E] {e' : α → Fin 3 → (x : M) → TangentSpace I x}
  {he' : ∀ n, IsLocalFrameOn I E ∞ (e' n) univ} {u' : α → (x : M) → TangentSpace I x}

omit [FiniteDimensional ℝ E] in
/-- **The part of order zero converges uniformly** when the structure functions, the directions
with their derivatives and the configurations do, towards bounded limits. -/
theorem eventually_norm_linearizationField_sub_le
    (hdir : ∀ n, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) 1 (direction (he' n) (u' n)))
    (hdir₀ : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) 1 (direction he u)) {c : α → M → C₇} {c₀ : M → C₇}
    {R : ℝ} (hR : ∀ x, (∀ i j k, |structureFunction he i j k x| ≤ R) ∧
      (∀ i, ‖frameDeriv e i (direction he u) x‖ ≤ R) ∧ ‖direction he u x‖ ≤ R ∧ ‖c₀ x‖ ≤ R)
    (hs : ∀ ε > 0, ∀ᶠ n in l, ∀ x i j k,
      |structureFunction (he' n) i j k x - structureFunction he i j k x| ≤ ε)
    (hd : ∀ ε > 0, ∀ᶠ n in l, ∀ x i,
      ‖frameDeriv (e' n) i (direction (he' n) (u' n)) x - frameDeriv e i (direction he u) x‖ ≤ ε)
    (hn : ∀ ε > 0, ∀ᶠ n in l, ∀ x, ‖direction (he' n) (u' n) x - direction he u x‖ ≤ ε)
    (hc : ∀ ε > 0, ∀ᶠ n in l, ∀ x, ‖c n x - c₀ x‖ ≤ ε) :
    ∀ ε > 0, ∀ᶠ n in l, ∀ x,
      ‖linearizationField (he' n) (u' n) (c n) x - linearizationField he u c₀ x‖ ≤ ε := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact fun ε _ => Eventually.of_forall fun n x => hM.elim x
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR x₀).2.2.1
  let J : α → M → Coeff × C₇ := fun n x => ((fun i j k => structureFunction (he' n) i j k x,
    fun i => frameDeriv (e' n) i (direction (he' n) (u' n)) x, direction (he' n) (u' n) x), c n x)
  let J₀ : M → Coeff × C₇ := fun x => ((fun i j k => structureFunction he i j k x,
    fun i => frameDeriv e i (direction he u) x, direction he u x), c₀ x)
  have hJ₀ : ∀ x, ‖J₀ x‖ ≤ R := fun x => max_le (max_le
    ((pi_norm_le_iff_of_nonneg hR0).2 fun i => (pi_norm_le_iff_of_nonneg hR0).2 fun j =>
      (pi_norm_le_iff_of_nonneg hR0).2 fun k => (hR x).1 i j k)
    (max_le ((pi_norm_le_iff_of_nonneg hR0).2 (hR x).2.1) (hR x).2.2.1)) (hR x).2.2.2
  have hJ : ∀ ε > 0, ∀ᶠ n in l, ∀ x, ‖J n x - J₀ x‖ ≤ ε := fun ε hε => by
    filter_upwards [hs ε hε, hd ε hε, hn ε hε, hc ε hε] with n h1 h2 h3 h4 x
    exact max_le (max_le
      ((pi_norm_le_iff_of_nonneg hε.le).2 fun i => (pi_norm_le_iff_of_nonneg hε.le).2 fun j =>
        (pi_norm_le_iff_of_nonneg hε.le).2 fun k => h1 x i j k)
      (max_le ((pi_norm_le_iff_of_nonneg hε.le).2 (h2 x)) (h3 x))) (h4 x)
  set b := Module.finBasis ℝ V₈
  obtain ⟨C, hC0, hC⟩ := b.exists_opNorm_le (F := TripleSpace)
  intro ε hε
  have key : ∀ i, ∀ᶠ n in l, ∀ x,
      ‖linearizationField (he' n) (u' n) (c n) x (b i) - linearizationField he u c₀ x (b i)‖ ≤
        ε / C := fun i => by
    filter_upwards [eventually_forall_norm_comp_sub_le (F := coeffValue (b i))
      (isCompact_closedBall (0 : Coeff × C₇) R)
      (fun y _ => (continuous_coeffValue (b i)).continuousAt)
      (fun x => mem_closedBall_zero_iff.2 (hJ₀ x)) hJ (ε / C) (div_pos hε hC0)] with n h x
    rw [linearizationField_apply (he' n) (hdir n), linearizationField_apply he hdir₀]
    exact h x
  filter_upwards [eventually_all.2 key] with n h x
  refine (hC (div_nonneg hε.le hC0.le) fun i => ?_).trans (mul_div_cancel₀ ε hC0.ne').le
  rw [sub_apply]
  exact h i x

/-- **The structure functions converge uniformly** when the matrices of the frames tend uniformly
to the identity with their derivatives. -/
theorem eventually_abs_structureFunction_sub_le {R : ℝ}
    (hR : ∀ x i j k, |structureFunction he i j k x| ≤ R)
    (hA : ∀ ε > 0, ∀ᶠ n in l, ∀ x i k,
      |frameMatrix he (e' n) x i k - (1 : Matrix (Fin 3) (Fin 3) ℝ) i k| ≤ ε)
    (hdA : ∀ ε > 0, ∀ᶠ n in l, ∀ x i j k,
      |frameDeriv (e' n) i (fun y => frameMatrix he (e' n) y j k) x| ≤ ε) :
    ∀ ε > 0, ∀ᶠ n in l, ∀ x i j k,
      |structureFunction (he' n) i j k x - structureFunction he i j k x| ≤ ε := by
  intro ε hε
  set R' := max R 0
  set δ := min (1 / 6 : ℝ) (ε / (2 * (33 * R' + 2))) with hδ
  have hR' : 0 ≤ R' := le_max_right _ _
  have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  filter_upwards [hA δ hδ0, hdA δ hδ0] with n h1 h2 x
  set A := frameMatrix he (e' n) x
  set d : Fin 3 → Fin 3 → Fin 3 → ℝ := fun i j k =>
    structureFunction (he' n) i j k x - structureFunction he i j k x
  obtain ⟨p, -, hp⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3 × Fin 3 × Fin 3))
    (fun q => |d q.1 q.2.1 q.2.2|) Finset.univ_nonempty
  suffices hmax : |d p.1 p.2.1 p.2.2| ≤ ε from fun i j k =>
    (hp (i, j, k) (Finset.mem_univ _)).trans hmax
  obtain ⟨i, j, k⟩ := p
  have hc : ∀ i j k, |structureFunction he i j k x| ≤ R' := fun i j k =>
    (hR x i j k).trans (le_max_left _ _)
  have hmul : ∀ {a b r s : ℝ}, |a| ≤ r → |b| ≤ s → |a * b| ≤ r * s := fun ha hb => by
    rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  have hid : ∑ m, structureFunction (he' n) i j m x * A m k =
      ∑ a, ∑ b, A i a * A j b * structureFunction he a b k x +
        frameDeriv (e' n) i (fun y => frameMatrix he (e' n) y j k) x -
        frameDeriv (e' n) j (fun y => frameMatrix he (e' n) y i k) x :=
    sum_structureFunction_mul_frameMatrix he (he' n) i j k x
  set o : Matrix (Fin 3) (Fin 3) ℝ := 1
  have ho : ∀ a b, |o a b| ≤ 1 := fun a b => by
    by_cases h : a = b <;> simp [o, h]
  have h1' : ∀ a b, |A a b| ≤ 2 := fun a b => by
    have := abs_sub_abs_le_abs_sub (A a b) (o a b)
    linarith [h1 x a b, ho a b, min_le_left (1 / 6 : ℝ) (ε / (2 * (33 * R' + 2)))]
  have hsum : ∑ a, ∑ b, o i a * o j b * structureFunction he a b k x =
      structureFunction he i j k x := by
    simp [o, Matrix.one_apply]
  have hexp : d i j k =
      (∑ a, ∑ b, (A i a * A j b - o i a * o j b) * structureFunction he a b k x) +
      frameDeriv (e' n) i (fun y => frameMatrix he (e' n) y j k) x -
      frameDeriv (e' n) j (fun y => frameMatrix he (e' n) y i k) x -
      ∑ m, d i j m * (A m k - o m k) -
      ∑ m, structureFunction he i j m x * (A m k - o m k) := by
    have hm : ∀ g : Fin 3 → ℝ, ∑ m, g m * o m k = g k := fun g => by
      simp [o, Matrix.one_apply]
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, hsum, d, hid, hm]
    ring
  have hD : |d i j k| ≤ 30 * R' * δ + 2 * δ + 3 * δ * |d i j k| + 3 * R' * δ := by
    have t1 : |∑ a, ∑ b, (A i a * A j b - o i a * o j b) * structureFunction he a b k x| ≤
        9 * (3 * δ * R') := by
      have hb : ∀ a b, |(A i a * A j b - o i a * o j b) * structureFunction he a b k x| ≤
          3 * δ * R' := fun a b => hmul (by
        rw [show A i a * A j b - o i a * o j b =
          (A i a - o i a) * A j b + o i a * (A j b - o j b) by ring]
        exact (abs_add_le _ _).trans ((add_le_add (hmul (h1 x i a) (h1' j b))
          (hmul (ho i a) (h1 x j b))).trans (le_of_eq (by ring)))) (hc a b k)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => hb a b)).trans ?_)
      simp
      linarith
    have t2 : |∑ m, d i j m * (A m k - o m k)| ≤ 3 * δ * |d i j k| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun m _ =>
        hmul (hp (i, j, m) (Finset.mem_univ _)) (h1 x m k)).trans ?_)
      simp
      linarith
    have t3 : |∑ m, structureFunction he i j m x * (A m k - o m k)| ≤ 3 * R' * δ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun m _ =>
        hmul (hc i j m) (h1 x m k)).trans ?_)
      simp
      linarith
    have hRδ : 0 ≤ R' * δ := by positivity
    have := abs_le.1 t1
    have := abs_le.1 t2
    have := abs_le.1 t3
    have := abs_le.1 (h2 x i j k)
    have := abs_le.1 (h2 x j i k)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hfin : (33 * R' + 2) * δ * 2 ≤ ε := by
    have := min_le_right (1 / 6 : ℝ) (ε / (2 * (33 * R' + 2)))
    rw [← hδ, le_div_iff₀ (by positivity)] at this
    linarith
  show |d i j k| ≤ ε
  have h6 : δ * |d i j k| ≤ 1 / 6 * |d i j k| :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)
  linarith

end SeibergWitten.Cylinder

end
