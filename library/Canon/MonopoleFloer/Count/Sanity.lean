/-
Tests of the sections of the basepoint bundle and of the sets of trajectories that are counted.
-/
import Canon.MonopoleFloer.Count
import Canon.MonopoleFloer.Trajectory.Sanity
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Dimensions
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.IrreduciblePaths
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Values
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.Supplements.Monopole.BoundaryZero
import Canon.Lemmas.Supplements.Monopole.PathClasses.Sum
import Canon.Lemmas.Supplements.Monopole.TransverseSections
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Canon.Lemmas.MonopoleFloer.BlownUp.GenericSection
import Canon.Lemmas.MonopoleFloer.BlownUp.Translates
import Canon.Lemmas.MonopoleFloer.FlatTorusRadial
import Canon.Lemmas.MonopoleFloer.Reducible.Ends
import Canon.Lemmas.MonopoleFloer.SectionDeriv
import Canon.Lemmas.MonopoleFloer.UnitBall
import Canon.Lemmas.SeibergWitten.Direction
import Canon.Lemmas.SeibergWitten.Spinor
import Canon.Lemmas.SeibergWitten.TorusGaugeGroup
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Tests of the counts of trajectories

* The function `⟨φ p, w⟩` is a section of the bundle of the basepoint `p`, of weight one: its
  conjugate, its square and the same function at another point are not sections, nor is a
  constant other than zero, nor a discontinuous multiple of it.  Multiplied by a function of the
  radius it is a section exactly if that function is smooth.
* Over any manifold with a frame the value of the spinor at the end of a path, carried back to `p`
  by the connection and paired with a spinor, is a section.  Over the ball the sections are those of
  the line bundle associated to the value at the centre, and they have no common zero.  A gauge
  transformation constant in time acts on their pull-backs to paths as on those of the sections over
  the slice.
* Sums and complex multiples of sections are sections, gauge keeps the zeros of a section and the
  quotient of two sections, and the derivative of a section is linear in the variation.
* An unparametrised orbit does not see translations of time; from or to an irreducible class every
  rigid trajectory leaves the reducible locus and is different from the reducible rigid ones;
  every path in a cut orbit has a zero of the section at time zero.
* Out of a boundary stable class and into a boundary unstable one all trajectories are reducible,
  and the two kinds of rigid trajectories agree.
* The generic sections are those transverse to zero on each moduli space and on its boundary.  They
  have no zero at time zero on trajectories counted as rigid, and the zero section is generic only
  when there is no trajectory.  A smooth gauge invariant factor without zeros keeps them generic.
* For an admissible perturbation there is a generic section near each section, and finitely many
  trajectories from one class to another are rigid.
* On the flat three-torus the radial perturbation has a rigid irreducible trajectory, at which a
  section vanishing at time zero is not transverse.  Along the flow path of the diagonal model,
  whose reducible moduli space has dimension two, `⟨φ p, 1 - j⟩` vanishes transversally and its
  orbit is one of those that `U` counts.
* A perturbation of the flat three-torus has sixteen critical classes, two over each vertex of a
  cube.  Up each edge runs one rigid reducible trajectory, with a constant spinor.  None runs down,
  from a class to itself or over a vertex, where the dimension is two.  From a boundary unstable to
  a boundary stable class it is in the boundary of a moduli space of dimension two, and no
  trajectory is rigid.
* The trajectories in a homotopy class `z` of paths modulo gauge have one dimension.  The number of
  rigid trajectories is the sum of the numbers `n_z(a, b)` over these classes, and that of the rigid
  reducible ones the sum of their numbers.  Up an edge of the cube one class has the number one.
* If all trajectories of this perturbation are reducible, then `⟨φ 0, w⟩` is a generic section for a
  suitable spinor `w`, with one zero over each vertex, and the zero section is not generic.  With an
  eigenvector as `w` it is not generic either: it vanishes on trajectories counted as rigid.
* A section made with the Dirac operator is transverse to zero on a moduli space of dimension two at
  a trajectory of the boundary, but not on the boundary, which has dimension one.
-/

noncomputable section

namespace MonopoleFloer.Count.Sanity

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory
open SeibergWitten (direction)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x)

/-- The value at `p` of the spinor, paired with the spinor `w`. -/
def evalSection (p : Y) (w : ℍ[ℝ]) (c : BlownUp Y) : ℂ :=
  SeibergWitten.spinorInner (SeibergWitten.direction he u p) (c.spinor p) w

/-- The direction of a field has norm one where the field is not zero. -/
theorem sum_direction_sq {x : Y} (hx : u x ≠ 0) :
    SeibergWitten.direction he u x 0 ^ 2 + SeibergWitten.direction he u x 1 ^ 2 +
      SeibergWitten.direction he u x 2 ^ 2 = 1 := by
  have hS : ∑ j, he.coeff j x (u x) ^ 2 ≠ 0 := by
    intro h0
    refine hx ?_
    have hc : ∀ j, he.coeff j x (u x) = 0 := fun j => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (he.coeff j x (u x))).1 h0 j
        (Finset.mem_univ j)
      simpa using this
    rw [he.coeff_sum_eq u (mem_univ x)]
    simp [hc]
  have hnn : 0 ≤ ∑ j, he.coeff j x (u x) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  simp only [SeibergWitten.direction, Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow,
    Real.sq_sqrt hnn]
  rw [← mul_add, ← mul_add]
  rw [Fin.sum_univ_three] at hS ⊢
  exact inv_mul_cancel₀ hS

/-- The pairing of spinors is linear in the first entry, for the complex structure of a unit
vector. -/
theorem spinorInner_spinorSMul (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (z : ℂ)
    (ψ φ : ℍ[ℝ]) :
    SeibergWitten.spinorInner n (SeibergWitten.spinorSMul n z ψ) φ =
      z * SeibergWitten.spinorInner n ψ φ := by
  apply Complex.ext
  · simp [SeibergWitten.spinorInner, SeibergWitten.spinorSMul, SeibergWitten.imQ_re,
      SeibergWitten.imQ_imI, SeibergWitten.imQ_imJ, SeibergWitten.imQ_imK]
    ring
  · simp [SeibergWitten.spinorInner, SeibergWitten.spinorSMul, SeibergWitten.imQ_re,
      SeibergWitten.imQ_imI, SeibergWitten.imQ_imJ, SeibergWitten.imQ_imK]
    linear_combination (z.im * ψ.re * φ.re + z.im * ψ.imI * φ.imI + z.im * ψ.imJ * φ.imJ
      + z.im * ψ.imK * φ.imK) * hn

/-- The value at the basepoint, paired with a fixed spinor, is multiplied by `g p`. -/
theorem evalSection_gauge {p : Y} (hp : u p ≠ 0) (w : ℍ[ℝ]) (g : Y → ℂ) (c : BlownUp Y) :
    evalSection he u p w (c.gauge (e := e) he u g) = g p * evalSection he u p w c :=
  spinorInner_spinorSMul _ (sum_direction_sq he u hp) (g p) (c.spinor p) w

/-- The real linear function `ψ ↦ ⟨ψ, w⟩` is continuous linear. -/
def pairingCLM (p : Y) (w : ℍ[ℝ]) : ℍ[ℝ] →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ψ => SeibergWitten.spinorInner (SeibergWitten.direction he u p) ψ w
      map_add' := fun ψ ψ' => SeibergWitten.spinorInner_add_left _ ψ ψ' w
      map_smul' := fun r ψ => by
        simp [SeibergWitten.spinorInner_smul_left] }

/-- A real example of a section: `⟨φ p, w⟩`. -/
theorem isBasepointSection_evalSection {p : Y} (hp : u p ≠ 0) (w : ℍ[ℝ]) :
    IsBasepointSection e (direction he u) p (evalSection he u p w) := by
  refine (isBasepointSection_direction_iff he u).2
    ⟨fun c g _ _ => evalSection_gauge he u hp w g c, fun k F hF => ?_⟩
  have h1 : ContMDiff 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => (F x).spinor p :=
    hF.1.2.comp (contMDiff_id.prodMk contMDiff_const)
  exact (pairingCLM he u p w).contDiff.comp h1.contDiff

/-- The zero function is a section. -/
theorem isBasepointSection_zero (p : Y) : IsBasepointSection e (direction he u) p 0 :=
  ⟨fun _ _ _ _ => (mul_zero _).symm, fun _ _ _ => contDiff_const⟩

/-- Sums of sections are sections. -/
theorem isBasepointSection_add {p : Y} {σ τ : BlownUp Y → ℂ}
    (hσ : IsBasepointSection e (direction he u) p σ)
    (hτ : IsBasepointSection e (direction he u) p τ) :
    IsBasepointSection e (direction he u) p (σ + τ) :=
  ⟨fun c g hg hc => by rw [Pi.add_apply, hσ.1 c g hg hc, hτ.1 c g hg hc, ← mul_add]; rfl,
    fun k F hF => (hσ.2 k F hF).add (hτ.2 k F hF)⟩

/-- Complex multiples of sections are sections. -/
theorem isBasepointSection_smul {p : Y} {σ : BlownUp Y → ℂ}
    (hσ : IsBasepointSection e (direction he u) p σ) (z : ℂ) :
    IsBasepointSection e (direction he u) p (z • σ) :=
  ⟨fun c g hg hc => by rw [Pi.smul_apply, hσ.1 c g hg hc, smul_eq_mul, mul_left_comm]; rfl,
    fun k F hF => (hσ.2 k F hF).const_smul z⟩

/-- The zero set of a section is invariant under gauge. -/
theorem gauge_zero_iff {p : Y} {σ : BlownUp Y → ℂ}
    (hσ : IsBasepointSection e (direction he u) p σ) {g : Y → ℂ} (hg : g ∈ gaugeGroup Y)
    {c : BlownUp Y} (hc : IsSmoothField (c.form, c.spinor)) :
    σ (c.gauge (e := e) he u g) = 0 ↔ σ c = 0 := by
  have h : g p ≠ 0 := fun h0 => by simpa [h0] using hg.2 p
  simp [hσ.apply_gauge hg hc, h]

/-- Any two sections are sections of one line bundle: gauge keeps their quotient. -/
theorem isBasepointSection_quotient {p : Y} {σ τ : BlownUp Y → ℂ}
    (hσ : IsBasepointSection e (direction he u) p σ)
    (hτ : IsBasepointSection e (direction he u) p τ)
    {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) {c : BlownUp Y} (hc : IsSmoothField (c.form, c.spinor)) :
    σ (c.gauge (e := e) he u g) * τ c = σ c * τ (c.gauge (e := e) he u g) := by
  rw [hσ.apply_gauge hg hc, hτ.apply_gauge hg hc]
  ring

/-- Smoothness along finite-dimensional families gives a derivative that is linear in the variation,
as for a smooth function on the manifold of smooth configurations. -/
theorem isBasepointSection_deriv {p : Y} {σ : BlownUp Y → ℂ}
    (hσ : IsBasepointSection e (direction he u) p σ) {c : BlownUp Y} {v w : Tangent Y}
    (hc : IsSmoothField (c.form, c.spinor)) (hv : IsSmoothField (v.1, v.2.2))
    (hw : IsSmoothField (w.1, w.2.2)) (a b : ℝ) :
    deriv (fun s : ℝ => σ (c.move s (a • v + b • w))) 0 =
      a • deriv (fun s : ℝ => σ (c.move s v)) 0 + b • deriv (fun s : ℝ => σ (c.move s w)) 0 :=
  hσ.deriv_move_add_smul he u hc hv hw a b

/-- A function that is smooth along smooth families has a derivative along each smooth variation. -/
theorem differentiableAt_move {ρ : BlownUp Y → ℂ}
    (hρ : ∀ (k : ℕ) (F : (Fin k → ℝ) → BlownUp Y), IsSmoothPointFamily F →
      ContDiff ℝ ∞ fun x => ρ (F x)) {c : BlownUp Y} {v : Tangent Y}
    (hc : IsSmoothField (c.form, c.spinor)) (hv : IsSmoothField (v.1, v.2.2)) :
    DifferentiableAt ℝ (fun s : ℝ => ρ (c.move s v)) 0 := by
  have h := ((hρ 2 _ (isSmoothPointFamily_move hc hv hv)).differentiable (by simp) ![0, 0]).comp
    (0 : ℝ) (f := fun s : ℝ => ![s, 0])
    (differentiableAt_pi.2 fun i => by fin_cases i <;> simp)
  refine h.congr_of_eventuallyEq (.of_forall fun s => congrArg ρ (BlownUp.ext ?_ ?_ ?_)) <;>
    simp [BlownUp.move]

/-- Constant gauge transformations of modulus one. -/
theorem const_mem_gaugeGroup {z : ℂ} (hz : ‖z‖ = 1) : (fun _ : Y => z) ∈ gaugeGroup Y :=
  ⟨contMDiff_const, fun _ => hz⟩

/-- The constant spinor `1` with zero form and radius `r`. -/
def constPoint (Y : Type*) (r : ℝ) : BlownUp Y :=
  ⟨0, r, fun _ => 1⟩

/-- The constant points have smooth fields. -/
theorem isSmoothField_constPoint (r : ℝ) :
    IsSmoothField ((constPoint Y r).form, (constPoint Y r).spinor) :=
  ⟨contMDiff_const, contMDiff_const⟩

/-- `⟨1, 1⟩ = 1`. -/
theorem evalSection_constPoint (p : Y) (r : ℝ) :
    evalSection he u p 1 (constPoint Y r) = 1 := by
  apply Complex.ext <;>
    simp [evalSection, constPoint, SeibergWitten.spinorInner, SeibergWitten.spinorSMul,
      SeibergWitten.imQ_re]

/-- A constant other than zero is no section: the gauge transformation `-1` moves it. -/
theorem not_isBasepointSection_const (p : Y) {z : ℂ} (hz : z ≠ 0) :
    ¬ IsBasepointSection e (direction he u) p fun _ => z := by
  intro h
  have h1 := h.apply_gauge (const_mem_gaugeGroup (z := -1) (by simp)) (isSmoothField_constPoint 1)
  have h2 : (2 : ℂ) * z = 0 := by linear_combination h1
  exact hz (by simpa using h2)

/-- The weight is one and not minus one: the conjugate of a section is no section. -/
theorem not_isBasepointSection_conj {p : Y} (hp : u p ≠ 0) :
    ¬ IsBasepointSection e (direction he u) p
      fun c => starRingEnd ℂ (evalSection he u p 1 c) := by
  intro h
  have h1 := h.apply_gauge (const_mem_gaugeGroup Complex.norm_I) (isSmoothField_constPoint 1)
  simp only [evalSection_gauge he u hp, evalSection_constPoint] at h1
  have := congrArg Complex.im h1
  norm_num at this

/-- The weight is one and not two: the square of a section is no section. -/
theorem not_isBasepointSection_sq {p : Y} (hp : u p ≠ 0) :
    ¬ IsBasepointSection e (direction he u) p fun c => evalSection he u p 1 c ^ 2 := by
  intro h
  have h1 := h.apply_gauge (const_mem_gaugeGroup (z := -1) (by simp)) (isSmoothField_constPoint 1)
  simp only [evalSection_gauge he u hp, evalSection_constPoint] at h1
  norm_num at h1

/-- The basepoint matters: the value at another point is no section of the bundle at `p`. -/
theorem not_isBasepointSection_other [T2Space Y] [SigmaCompactSpace Y] {p p' : Y} (hne : p ≠ p')
    (hp' : u p' ≠ 0) :
    ¬ IsBasepointSection e (direction he u) p (evalSection he u p' 1) := by
  intro h
  obtain ⟨f, hf0, hf1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) (𝓡 3)
    (isClosed_singleton (x := p)) (isClosed_singleton (x := p'))
    (by simpa using hne)
  have hexp : ContDiff ℝ ∞ fun s : ℝ => Complex.exp ((Real.pi * s : ℝ) * Complex.I) :=
    (((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul
      contDiff_const).cexp)
  let g : Y → ℂ := fun x => Complex.exp ((Real.pi * f x : ℝ) * Complex.I)
  have hg : g ∈ gaugeGroup Y :=
    ⟨hexp.comp_contMDiff f.contMDiff, fun x => Complex.norm_exp_ofReal_mul_I _⟩
  have h1 := h.apply_gauge hg (isSmoothField_constPoint 1)
  simp only [evalSection_gauge he u hp', evalSection_constPoint] at h1
  have e1 : g p = 1 := by
    have : f p = 0 := hf0 rfl
    simp [g, this]
  have e2 : g p' = -1 := by
    have : f p' = 1 := hf1 rfl
    simp [g, this, Complex.exp_pi_mul_I]
  rw [e1, e2] at h1
  norm_num at h1

/-- The indicator of the positive numbers. -/
def step (s : ℝ) : ℂ :=
  if 0 < s then 1 else 0

/-- Smoothness is asked: a discontinuous gauge invariant multiple of a section is no section. -/
theorem not_isBasepointSection_discontinuous (p : Y) :
    ¬ IsBasepointSection e (direction he u) p
      fun c : BlownUp Y => step c.radius * evalSection he u p 1 c := by
  intro h
  have hF : IsSmoothPointFamily fun x : Fin 1 → ℝ => constPoint Y (x 0) :=
    ⟨⟨contMDiff_const, contMDiff_const⟩, contDiff_apply ℝ ℝ 0⟩
  have hc := ((h.2 1 (fun x => constPoint Y (x 0)) hF).continuous.comp
    (continuous_pi fun _ => continuous_id : Continuous fun s : ℝ => fun _ : Fin 1 => s))
  simp only [Function.comp_def, evalSection_constPoint] at hc
  have hc' : Continuous step := by
    convert hc using 1
    funext s
    simp [constPoint]
  have hl := (hc'.tendsto 0).comp
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hone : step ∘ (fun n : ℕ => (1 : ℝ) / (n + 1)) = fun _ => 1 := by
    funext n
    have hn : (0 : ℝ) < 1 / (n + 1) := by positivity
    exact if_pos hn
  rw [hone] at hl
  have := tendsto_nhds_unique hl tendsto_const_nhds
  norm_num [step] at this

/-- A function of the radius times `⟨φ p, 1⟩` is a section exactly if the function is smooth: no
finite number of derivatives is enough. -/
theorem isBasepointSection_radius_iff {p : Y} (hp : u p ≠ 0) {f : ℝ → ℂ} :
    IsBasepointSection e (direction he u) p
        (fun c : BlownUp Y => f c.radius * evalSection he u p 1 c) ↔ ContDiff ℝ ∞ f := by
  have h0 := isBasepointSection_evalSection he u hp 1
  refine ⟨fun h => ?_, fun hf => ⟨fun c g hg hc => ?_, fun k F hF =>
    (hf.comp hF.2).mul (h0.2 k F hF)⟩⟩
  · have hF : IsSmoothPointFamily fun x : Fin 1 → ℝ => constPoint Y (x 0) :=
      ⟨⟨contMDiff_const, contMDiff_const⟩, contDiff_apply ℝ ℝ 0⟩
    have h1 : ContDiff ℝ ∞ fun s : ℝ => f s * evalSection he u p 1 (constPoint Y s) :=
      (h.2 1 (fun x => constPoint Y (x 0)) hF).comp
        (contDiff_pi.2 fun _ => contDiff_id : ContDiff ℝ ∞ fun s _ => s)
    simpa only [evalSection_constPoint, mul_one] using h1
  · exact (congrArg (f c.2.1 * ·) (h0.1 c g hg hc)).trans (mul_left_comm _ _ _)

/-- The trivial gauge transformation fixes every point of the blow-up. -/
theorem gauge_one (c : BlownUp Y) : c.gauge (e := e) he u (fun _ => 1) = c := by
  apply BlownUp.ext
  · funext y k
    simp [BlownUp.gauge, gaugeField, Manifold.frameDeriv_fun_const]
  · rfl
  · funext y
    simp [BlownUp.gauge, gaugeField, SeibergWitten.spinorSMul]

/-- A path lies in its gauge orbit. -/
theorem mem_gaugeOrbit_self (γ : ℝ → BlownUp Y) : γ ∈ gaugeOrbit (e := e) he u γ :=
  ⟨fun _ => 1, const_mem_gaugeGroup (by simp), funext fun t => (gauge_one he u (γ t)).symm⟩

/-- A path lies in its unparametrised orbit. -/
theorem mem_unparametrisedOrbit_self (γ : ℝ → BlownUp Y) :
    γ ∈ unparametrisedOrbit (e := e) he u γ :=
  ⟨0, by simpa using mem_gaugeOrbit_self he u γ⟩

/-- An unparametrised orbit does not see translations of time. -/
theorem unparametrisedOrbit_translate (γ : ℝ → BlownUp Y) (c : ℝ) :
    unparametrisedOrbit (e := e) he u (fun t => γ (t + c)) = unparametrisedOrbit he u γ := by
  ext γ'
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s + c, by simpa [add_assoc] using hs⟩
  · rintro ⟨s, hs⟩
    exact ⟨s - c, by simpa [add_assoc] using hs⟩

/-- Gauge and translation keep a path inside or outside the reducible locus. -/
theorem radius_of_mem_unparametrisedOrbit {γ γ' : ℝ → BlownUp Y}
    (h : γ' ∈ unparametrisedOrbit (e := e) he u γ) :
    ∃ s, ∀ t, (γ' t).radius = (γ (t + s)).radius := by
  obtain ⟨s, g, -, rfl⟩ := h
  exact ⟨s, fun t => rfl⟩

variable [MeasurableSpace Y] [BorelSpace Y] (q : Field Y → Field Y)
  (a b : CriticalClass he u q)

/-- No representative of an irreducible class is reducible. -/
theorem irreducible_radius_ne_zero {a : CriticalClass he u q} (ha : a ∈ irreducibleClasses he u q)
    {c : BlownUp Y} (hc : a.IsRepresentedBy he u q c) : c.radius ≠ 0 := by
  obtain ⟨c₀, ⟨h₀, e₀⟩, hr⟩ := ha
  obtain ⟨h, eq⟩ := hc
  let f : CriticalClass he u q → ℝ := Quot.lift (fun c => c.1.radius)
    fun c c' ⟨_, _, hgc⟩ => by simp [hgc, BlownUp.gauge]
  have := congrArg f (e₀.trans eq.symm)
  simp only [f] at this
  linarith

/-- A trajectory that starts or ends at an irreducible class has an irreducible point. -/
theorem exists_radius_pos_of_isTrajectory {γ : ℝ → BlownUp Y} (h : IsTrajectory he u q a b γ)
    (hab : a ∈ irreducibleClasses he u q ∨ b ∈ irreducibleClasses he u q) :
    ∃ t, 0 < (γ t).radius := by
  obtain ⟨-, hc, -, ⟨ca, hca, -, hta, -⟩, cb, hcb, -, htb, -⟩ := h
  by_contra hr
  push Not at hr
  have h0 : ∀ t, (γ t).radius = 0 := fun t => le_antisymm (hr t) (hc t).2.1
  simp only [h0, tendsto_const_nhds_iff] at hta htb
  rcases hab with hi | hi
  · exact irreducible_radius_ne_zero he u q hi hca hta.symm
  · exact irreducible_radius_ne_zero he u q hi hcb htb.symm

/-- From or to an irreducible class every counted rigid class leaves the reducible locus. -/
theorem radius_pos_of_mem_rigid
    (hab : a ∈ irreducibleClasses he u q ∨ b ∈ irreducibleClasses he u q)
    {P : Set (ℝ → BlownUp Y)}
    (hP : P ∈ rigidTrajectories he u q a b) {γ' : ℝ → BlownUp Y} (hγ' : γ' ∈ P) :
    ∃ t, 0 < (γ' t).radius := by
  obtain ⟨γ, h, -, -, rfl⟩ := hP
  obtain ⟨t, ht⟩ := exists_radius_pos_of_isTrajectory he u q a b h hab
  obtain ⟨s, hs⟩ := radius_of_mem_unparametrisedOrbit he u hγ'
  exact ⟨t - s, by rw [hs, sub_add_cancel]; exact ht⟩

/-- Between classes one of which is irreducible no rigid class is reducible. -/
theorem disjoint_rigid
    (hab : a ∈ irreducibleClasses he u q ∨ b ∈ irreducibleClasses he u q) :
    Disjoint (rigidTrajectories he u q a b) (rigidReducibleTrajectories he u q a b) := by
  rw [Set.disjoint_left]
  rintro P hP ⟨γ', -, -, hr, -, hP'⟩
  obtain ⟨t, ht⟩ := radius_pos_of_mem_rigid he u q a b hab hP
    (hP' ▸ mem_unparametrisedOrbit_self he u γ')
  rw [hr] at ht
  exact lt_irrefl _ ht

/-- Every path of a counted reducible class is reducible at all times. -/
theorem radius_eq_zero_of_mem_rigidReducible {P : Set (ℝ → BlownUp Y)}
    (hP : P ∈ rigidReducibleTrajectories he u q a b) {γ' : ℝ → BlownUp Y} (hγ' : γ' ∈ P) (t : ℝ) :
    (γ' t).radius = 0 := by
  obtain ⟨γ, -, -, hr, -, rfl⟩ := hP
  obtain ⟨s, hs⟩ := radius_of_mem_unparametrisedOrbit he u hγ'
  rw [hs, hr]

/-- On every path of an orbit that `U` counts the section vanishes at time zero. -/
theorem section_eq_zero_of_mem_cut {p : Y} {σ : BlownUp Y → ℂ}
    (hσ : IsBasepointSection e (direction he u) p σ) {P : Set (ℝ → BlownUp Y)}
    (hP : P ∈ cutTrajectories he u q σ a b) {γ' : ℝ → BlownUp Y} (hγ' : γ' ∈ P) :
    σ (γ' 0) = 0 := by
  obtain ⟨γ, hγ, -, h0, rfl⟩ := hP
  obtain ⟨g, hg, rfl⟩ := hγ'
  exact (gauge_zero_iff he u hσ hg (hγ.2.1 0).1).2 h0

/-- Genericity does not depend on a smooth gauge invariant factor without zeros, such as a norm by
which spinors are scaled. -/
theorem isGenericSection_mul {p : Y} {σ ρ : BlownUp Y → ℂ} (hσ : IsGenericSection he u q p σ)
    (hg : ∀ (c : BlownUp Y) (g : Y → ℂ), g ∈ gaugeGroup Y → IsSmoothField (c.form, c.spinor) →
      ρ (c.gauge (e := e) he u g) = ρ c)
    (hρ : ∀ (k : ℕ) (F : (Fin k → ℝ) → BlownUp Y), IsSmoothPointFamily F →
      ContDiff ℝ ∞ fun x => ρ (F x)) (h0 : ∀ c, ρ c ≠ 0) :
    IsGenericSection he u q p (ρ * σ) := by
  refine ⟨⟨fun c g hgg hc => ?_, fun k F hF => (hρ k F hF).mul (hσ.1.2 k F hF)⟩,
    fun a b γ hγ hz => ?_⟩
  · have h1 := hg c g hgg hc
    have h2 := hσ.1.1 c g hgg hc
    exact (congrArg₂ (· * ·) h1 h2).trans (mul_left_comm _ _ _)
  have hz' : σ (γ 0) = 0 := (mul_eq_zero.1 hz).resolve_left (h0 _)
  have key : ∀ T, IsTransverseAt he u q σ T γ → IsTransverseAt he u q (ρ * σ) T γ := by
    intro T hT z
    obtain ⟨v, hvT, hv, hl, hd⟩ := hT ((ρ (γ 0))⁻¹ * z)
    refine ⟨v, hvT, hv, hl, ?_⟩
    have hvs : IsSmoothField ((v 0).1, (v 0).2.2) := (hv.1.2 0).1
    have hm : (γ 0).move 0 (v 0) = γ 0 := BlownUp.ext (by simp [BlownUp.move])
      (by simp [BlownUp.move]) (by simp [BlownUp.move])
    have h := (differentiableAt_move hρ (hγ.2.1 0).1 hvs).hasDerivAt.mul
      (differentiableAt_move hσ.1.2 (hγ.2.1 0).1 hvs).hasDerivAt
    rw [hm, hz', mul_zero, zero_add] at h
    refine h.deriv.trans ?_
    change ρ (γ 0) * sectionDeriv σ γ v = z
    rw [hd, mul_inv_cancel_left₀ (h0 _)]
  exact ⟨key _ (hσ.2 a b γ hγ hz').1, fun h => key _ ((hσ.2 a b γ hγ hz').2 h)⟩

/-- A generic section does not vanish at time zero on a trajectory that is counted as rigid. -/
theorem generic_ne_zero_of_rigid {p : Y} {σ : BlownUp Y → ℂ}
    (hσ : IsGenericSection he u q p σ) {P : Set (ℝ → BlownUp Y)}
    (hP : P ∈ rigidTrajectories he u q a b) :
    ∃ γ ∈ P, σ (γ 0) ≠ 0 := by
  obtain ⟨γ, hγ, -, hd, rfl⟩ := hP
  exact ⟨γ, mem_unparametrisedOrbit_self he u γ, fun h0 =>
    hσ.1.not_isTransverseAt he u q (hγ.2.1 0).1 hd le_rfl h0
      (hσ.2 a b γ hγ h0).1⟩

/-- A generic section does not vanish at time zero on a reducible trajectory counted as rigid. -/
theorem generic_ne_zero_of_rigidReducible {p : Y} {σ : BlownUp Y → ℂ}
    (hσ : IsGenericSection he u q p σ) {P : Set (ℝ → BlownUp Y)}
    (hP : P ∈ rigidReducibleTrajectories he u q a b) :
    ∃ γ ∈ P, σ (γ 0) ≠ 0 := by
  obtain ⟨γ, hγ, -, hred, hd, rfl⟩ := hP
  exact ⟨γ, mem_unparametrisedOrbit_self he u γ, fun h0 =>
    hσ.1.not_isTransverseAt he u q (hγ.2.1 0).1 hd le_rfl h0 ((hσ.2 a b γ hγ h0).2 hred)⟩

/-- The zero section is not generic once there is a trajectory, constant or not. -/
theorem not_isGenericSection_zero (p : Y) {γ : ℝ → BlownUp Y}
    (h : IsTrajectory he u q a b γ) : ¬ IsGenericSection he u q p 0 := fun hσ => by
  have hno : ∀ T, ¬ IsTransverseAt he u q (0 : BlownUp Y → ℂ) T γ := fun T ht => by
    obtain ⟨v, -, -, -, hv⟩ := ht 1
    simp [sectionDeriv] at hv
  exact hno _ (hσ.2 a b γ h rfl).1

/-- Counting is modulo two. -/
theorem parity_values : parity ({7} : Set ℕ) = 1 ∧ parity ({1, 2} : Set ℕ) = 0 ∧
    parity ({1, 2, 3} : Set ℕ) = 1 := by
  refine ⟨by simp [parity], ?_, ?_⟩
  · rw [parity, Set.ncard_pair (by decide)]
    decide
  · rw [parity, Set.ncard_eq_three.2 ⟨1, 2, 3, by decide, by decide, by decide, rfl⟩]
    decide

section Torus

open Manifold.FlatTorus SeibergWitten Filter

/-- The direction of the coordinate field is not zero. -/
theorem torusFrame_zero_ne (p : FlatTorus 3) : torusFrame (d := 3) 0 p ≠ 0 :=
  (isLocalFrameOn_torus.linearIndependent (mem_univ p)).ne_zero 0

/-- On the flat torus the value of the spinor at `p`, paired with `1`, is a section at `p`. -/
theorem isBasepointSection_torus (p : FlatTorus 3) :
    IsBasepointSection torusFrame (direction isLocalFrameOn_torus (torusFrame (d := 3) 0)) p
      fun c : BlownUp (FlatTorus 3) =>
        spinorInner (direction isLocalFrameOn_torus (torusFrame 0) p) (c.spinor p) 1 :=
  isBasepointSection_evalSection isLocalFrameOn_torus (torusFrame (d := 3) 0)
    (torusFrame_zero_ne p) 1

/-- On the flat torus a function of the radius times `⟨φ p, 1⟩` is a section at `p` exactly if the
function is smooth. -/
theorem isBasepointSection_torus_iff (p : FlatTorus 3) (f : ℝ → ℂ) :
    IsBasepointSection torusFrame (direction isLocalFrameOn_torus (torusFrame (d := 3) 0)) p
      (fun c : BlownUp (FlatTorus 3) => f c.radius *
        spinorInner (direction isLocalFrameOn_torus (torusFrame 0) p) (c.spinor p) 1) ↔
          ContDiff ℝ ∞ f :=
  isBasepointSection_radius_iff isLocalFrameOn_torus (torusFrame (d := 3) 0) (torusFrame_zero_ne p)

/-- The radial path is not constant up to gauge: gauge keeps the radius, which increases. -/
theorem not_isConstantModuloGauge_radialPath :
    ¬ IsConstantModuloGauge (e := torusFrame (d := 3)) isLocalFrameOn_torus (torusFrame 0)
      radialPath := fun h => by
  obtain ⟨g, -, hg⟩ := h 1
  exact ((strictMono_of_hasDerivAt_pos (fun t => hasDerivAt_radialRadius t)
    (fun t => mul_pos (sub_pos.2 (radialRadius_sq_lt_one t)) (radialRadius_pos t)))
    zero_lt_one).ne' (congrArg BlownUp.radius hg)

/-- The radial perturbation has a rigid trajectory that is not reducible. -/
theorem rigidTrajectories_radial :
    ∃ a b : CriticalClass isLocalFrameOn_torus (torusFrame 0) radialPerturbation,
      unparametrisedOrbit (e := torusFrame (d := 3)) isLocalFrameOn_torus (torusFrame 0)
          radialPath ∈
        rigidTrajectories isLocalFrameOn_torus (torusFrame 0) radialPerturbation a b \
          rigidReducibleTrajectories isLocalFrameOn_torus (torusFrame 0) radialPerturbation a b :=
  let ⟨a, b, h⟩ := isTrajectory_radialPath
  ⟨a, b, ⟨radialPath, h, not_isConstantModuloGauge_radialPath, hasDimensionWithin_radialPath, rfl⟩,
    fun h => (radialRadius_pos 0).ne' (radius_eq_zero_of_mem_rigidReducible _ _ _ _ _ h
      (mem_unparametrisedOrbit_self _ _ _) 0)⟩

/-- The section `⟨φ p, 1⟩` times `r² - 1 / 2` is a section. -/
theorem isBasepointSection_halfLevel (p : FlatTorus 3) :
    IsBasepointSection torusFrame (direction isLocalFrameOn_torus (torusFrame (d := 3) 0)) p
      (halfLevelSection p) := by
  have h := isBasepointSection_evalSection isLocalFrameOn_torus (torusFrame (d := 3) 0)
    (torusFrame_zero_ne p) 1
  refine (isBasepointSection_direction_iff isLocalFrameOn_torus (torusFrame 0)).2
    ⟨fun c g hg hc => ?_, fun k F hF => ?_⟩
  · have h1 := h.apply_gauge hg hc
    simp only [evalSection] at h1
    simp only [halfLevelSection]
    rw [h1, show (c.gauge (e := torusFrame (d := 3)) isLocalFrameOn_torus (torusFrame 0) g).radius =
      c.radius from rfl]
    ring
  · exact (Complex.ofRealCLM.contDiff.comp ((hF.2.pow 2).sub contDiff_const)).mul (h.2 k F hF)

/-- It vanishes at time zero of the rigid trajectory, so it is not transverse along it. -/
theorem not_isTransverseAlong_halfLevel (p : FlatTorus 3) :
    ¬ IsTransverseAlong isLocalFrameOn_torus (torusFrame 0) radialPerturbation
      (halfLevelSection p) radialPath := fun h => by
  have h0 : halfLevelSection p (radialPath 0) = 0 := by
    simp [halfLevelSection, radialPath, radialRadius_zero_sq]
  exact (isBasepointSection_halfLevel p).not_isTransverseAt _ _ _
    ⟨contMDiff_const, contMDiff_const⟩ hasDimensionWithin_radialPath le_rfl h0
    (h h0).1

/-- The zero section is not generic for the radial perturbation. -/
theorem not_isGenericSection_zero_radial (p : FlatTorus 3) :
    ¬ IsGenericSection isLocalFrameOn_torus (torusFrame 0) radialPerturbation p 0 :=
  let ⟨a, b, h⟩ := isTrajectory_radialPath
  not_isGenericSection_zero isLocalFrameOn_torus (torusFrame 0) radialPerturbation a b p h

/-- The section `⟨φ p, 1 - j⟩` vanishes at time zero of the flow path. -/
theorem flowPath_section_zero (p : FlatTorus 3) :
    spinorInner (direction isLocalFrameOn_torus (torusFrame 0) p) ((flowPath 0).spinor p)
      (1 - unitJ) = 0 := by
  have e : flowStable 0 = flowUnstable 0 := by simp [flowStable, flowUnstable]
  rw [direction_torus]
  apply Complex.ext <;>
    simp [spinorInner, spinorSMul, flowPath, constantPoint, eigenSum, e, unitJ, imQ_re, imQ_imI,
      imQ_imJ, imQ_imK]

/-- It vanishes transversally there, on the variations tangent to the boundary. -/
theorem isTransverseAlong_flowPath (p : FlatTorus 3) :
    IsTransverseAlong isLocalFrameOn_torus (torusFrame 0) modelPerturbation
      (fun c => spinorInner (direction isLocalFrameOn_torus (torusFrame 0) p) (c.spinor p)
        (1 - unitJ)) flowPath := by
  intro h0
  suffices h : IsTransverseAt isLocalFrameOn_torus (torusFrame 0) modelPerturbation
      (fun c => spinorInner (direction isLocalFrameOn_torus (torusFrame 0) p) (c.spinor p)
        (1 - unitJ)) boundaryVariations flowPath from
    ⟨fun z => (h z).imp fun _ hv => ⟨mem_univ _, hv.2⟩, fun _ => h⟩
  intro z
  have hP := flowUnstable_pos 0
  have hS := flowStable_pos 0
  have e : flowStable 0 = flowUnstable 0 := by simp [flowStable, flowUnstable]
  refine ⟨flowVariation (-z.re / (2 * flowUnstable 0 ^ 3)) (-z.im / flowUnstable 0),
    (flowVariation_spec _ _).1, (flowVariation_spec _ _).2.1, (flowVariation_spec _ _).2.2, ?_⟩
  rw [sectionDeriv]
  simp only [BlownUp.move, BlownUp.spinor_mk, Pi.add_apply, Pi.smul_apply, spinorInner_add_left,
    spinorInner_smul_left]
  rw [(((hasDerivAt_id' (0 : ℝ)).ofReal_comp.mul_const _).const_add _).deriv, Complex.ofReal_one,
    one_mul, direction_torus]
  apply Complex.ext <;>
    simp [spinorInner, spinorSMul, flowVariation, eigenTurn, eigenSum, e, unitJ, unitK, imQ_re,
      imQ_imI, imQ_imJ, imQ_imK] <;> field_simp <;> ring

/-- The orbit of the flow path is one of those that `U` counts. -/
theorem flowPath_mem_cutReducible (p : FlatTorus 3) :
    ∃ a b : CriticalClass isLocalFrameOn_torus (torusFrame 0) modelPerturbation,
      gaugeOrbit (e := torusFrame (d := 3)) isLocalFrameOn_torus (torusFrame 0) flowPath ∈
        cutReducibleTrajectories isLocalFrameOn_torus (torusFrame 0) modelPerturbation
          (fun c => spinorInner (direction isLocalFrameOn_torus (torusFrame 0) p) (c.spinor p)
            (1 - unitJ)) a b :=
  ⟨_, _, flowPath, (isTrajectory_model_flowPath isCriticalPoint_model_unitJ
    isCriticalPoint_model_one).1, fun _ => rfl, hasDimensionWithin_flowPath fun _ h => h,
    flowPath_section_zero p, rfl⟩

end Torus

section Boundary

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {a b : CriticalClass he u q}

include hu hu0 hq

/-- Out of a boundary stable class and into a boundary unstable one all trajectories are reducible,
and the two counts agree. -/
theorem rigid_eq_rigidReducible (h : a ∈ stableClasses he u q ∨ b ∈ unstableClasses he u q) :
    (∀ γ, IsTrajectory he u q a b γ → ∀ t, (γ t).radius = 0) ∧
      rigidTrajectories he u q a b = rigidReducibleTrajectories he u q a b :=
  ⟨fun _ hγ => radius_eq_zero_of_isTrajectory hu hu0 hq h hγ,
    rigidTrajectories_eq_rigidReducibleTrajectories hu hu0 hq h⟩

/-- **Generic sections** are those transverse to zero on each moduli space and on its boundary.  Only
the moduli spaces from a boundary unstable to a boundary stable class have a boundary, the reducible
trajectories. -/
theorem isGenericSection_iff_boundary
    (hn : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c) {p : Y} {σ : BlownUp Y → ℂ} :
    IsGenericSection he u q p σ ↔ IsBasepointSection e (direction he u) p σ ∧
      ∀ (a b : CriticalClass he u q) (γ : ℝ → BlownUp Y), IsTrajectory he u q a b γ →
        σ (γ 0) = 0 → IsTransverseAt he u q σ univ γ ∧
          (a ∈ unstableClasses he u q → b ∈ stableClasses he u q → (∀ t, (γ t).radius = 0) →
            IsTransverseAt he u q σ boundaryVariations γ) :=
  Supplements.Monopole.isGenericSection_iff_boundary hu hu0 hq hn

end Boundary

section Cube

open Manifold.FlatTorus SeibergWitten FurtherTheory.TorusCube

variable {ν m : Fin 3 → ℝ} {β s : ℝ} {k : Fin 3} {p x y : ℍ[ℝ]}
  {a b : CriticalClass isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)}
  (h0 : HasRates ν β) (hm : ∀ j, m j ^ 2 = 1)

include h0

/-- No trajectory from a class to itself is counted. -/
theorem rigidReducible_self : rigidReducibleTrajectories isLocalFrameOn_torus (torusFrame 0)
    (cubePerturbation ν β) a a = ∅ := by
  obtain ⟨c, rfl⟩ := Quot.exists_rep a
  obtain ⟨m, s, p, hm, hp, hs, hc⟩ := (isCriticalPoint_cube_iff h0).1 c.2
  have ha : CriticalClass.IsRepresentedBy isLocalFrameOn_torus (torusFrame 0)
      (cubePerturbation ν β) (Quot.mk _ c) (cubePoint m 0 p) := hc ▸ ⟨c.2, rfl⟩
  refine not_nonempty_iff_eq_empty.1 fun h => ?_
  obtain ⟨k, hk, h1⟩ := exists_edge_of_nonempty h0 hp hs ha h
  have h2 := congrFun (exists_phase_of_isRepresentedBy hp ha h1).1 k
  rw [Function.update_self, hk] at h2
  norm_num at h2

include hm

section Edge

variable (hp : ‖p‖ = 1) (hs : unitI * p * unitI = s • p)
  (ha : a.IsRepresentedBy _ _ _ (cubePoint (Function.update m k (-1)) 0 p))
  (hb : b.IsRepresentedBy _ _ _ (cubePoint (Function.update m k 1) 0 p))

include hp hs ha hb

/-- Up an edge of the cube runs one rigid reducible trajectory. -/
theorem rigidReducible_edge :
    rigidReducibleTrajectories isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) a b =
        {unparametrisedOrbit (e := torusFrame (d := 3)) isLocalFrameOn_torus (torusFrame 0)
          (crossPath m k p)} ∧
      parity (rigidReducibleTrajectories isLocalFrameOn_torus (torusFrame 0)
        (cubePerturbation ν β) a b) = 1 := by
  have h := rigidReducibleTrajectories_crossPath hm hp hs h0 ha hb
  exact ⟨h, by simp [h, parity]⟩

omit hm in
/-- Down an edge runs none. -/
theorem rigidReducible_edge_reversed :
    rigidReducibleTrajectories isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) b a =
      ∅ := by
  refine not_nonempty_iff_eq_empty.1 fun h => ?_
  obtain ⟨i, -, h1⟩ := exists_edge_of_nonempty h0 hp hs hb h
  have h2 := congrFun (exists_phase_of_isRepresentedBy hp ha h1).1 k
  by_cases hi : k = i
  · subst hi
    norm_num at h2
  · norm_num [Function.update_of_ne hi] at h2

/-- If the edge runs from a boundary unstable to a boundary stable class, then its trajectory is in
the boundary of a moduli space of dimension two with irreducible trajectories, and none is rigid. -/
theorem edge_boundary (h : s + ν ⬝ᵥ Function.update m k (-1) + β < 0)
    (h' : 0 < s + ν ⬝ᵥ Function.update m k 1 + β) :
    (∃ γ, IsTrajectory isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) a b γ ∧
        (∀ t, 0 < (γ t).radius) ∧
          HasDimension isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) γ 2) ∧
      unparametrisedOrbit (e := torusFrame (d := 3)) isLocalFrameOn_torus (torusFrame 0)
          (crossPath m k p) ∈
        rigidReducibleTrajectories isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
          a b ∧
      rigidTrajectories isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) a b = ∅ := by
  refine ⟨exists_irreducible_edge hm hp hs ha hb h h',
    (rigidReducible_edge h0 hm hp hs ha hb).1.superset rfl, ?_⟩
  exact rigidTrajectories_eq_empty h0
    ((FurtherTheory.TorusCube.mem_unstableClasses_iff hp hs ha h0).2 h)
    ((FurtherTheory.TorusCube.mem_stableClasses_iff hp hs hb h0).2 h')

/-- If the rate does not grow with the form, then the trajectory up the edge is rigid, and down the
edge there is no rigid one. -/
theorem rigid_edge (hν : ν ≤ 0) :
    rigidTrajectories isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) a b =
        {unparametrisedOrbit (e := torusFrame (d := 3)) isLocalFrameOn_torus (torusFrame 0)
          (crossPath m k p)} ∧
      rigidTrajectories isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) b a = ∅ := by
  rw [rigidTrajectories_eq hν h0, rigidTrajectories_eq hν h0]
  exact ⟨(rigidReducible_edge h0 hm hp hs ha hb).1, rigidReducible_edge_reversed h0 hp hs ha hb⟩

/-- The paths that make up this trajectory have a spinor that does not change in time. -/
theorem rigid_edge_spinor (hν : ν ≤ 0) {P : Set (ℝ → BlownUp (FlatTorus 3))}
    (hP : P ∈ rigidTrajectories isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) a b)
    {γ : ℝ → BlownUp (FlatTorus 3)} (hγ : γ ∈ P) (t : ℝ) : (γ t).spinor = (γ 0).spinor := by
  obtain rfl := (rigid_edge h0 hm hp hs ha hb hν).1.subset hP
  obtain ⟨_, _, -, rfl⟩ := hγ
  rfl

end Edge

variable (ex : unitI * x * unitI = x) (ey : unitI * y * unitI = -y)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (ha : a.IsRepresentedBy _ _ _ (cubePoint m 0 x))
    (hb : b.IsRepresentedBy _ _ _ (cubePoint m 0 y))

include ex ey hx hy ha hb

/-- Over one vertex of the cube the spinor moves between its eigenspaces along reducible
trajectories of dimension two, none of which is rigid. -/
theorem rigidReducible_turn :
    (∃ γ, IsTrajectory isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) a b γ ∧
        (∀ t, (γ t).radius = 0) ∧
          HasReducibleDimension isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) γ 2) ∧
      rigidReducibleTrajectories isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) a b =
        ∅ := by
  refine ⟨⟨_, isTrajectory_turnPath ex ey hx hy hm ha hb, fun _ => rfl,
    hasReducibleDimension_turnPath ex ey hx hy hm⟩, not_nonempty_iff_eq_empty.1 fun h => ?_⟩
  obtain ⟨k, hk, h1⟩ := exists_edge_of_nonempty h0 hx (ex.trans (one_smul ℝ x).symm) ha h
  have h2 := congrFun (exists_phase_of_isRepresentedBy hy hb h1).1 k
  rw [Function.update_self, hk] at h2
  norm_num at h2

/-- If the rate does not grow with the form, then no trajectory over the vertex is rigid. -/
theorem rigid_turn (hν : ν ≤ 0) :
    rigidTrajectories isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) a b = ∅ :=
  (rigidTrajectories_eq hν h0).trans (rigidReducible_turn h0 hm ex ey hx hy ha hb).2

/-- **A generic section**: it vanishes on one trajectory over the vertex. -/
theorem isGenericSection_cube (hν : ν ≤ 0) :
    IsGenericSection isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) 0
        (evalSection isLocalFrameOn_torus (torusFrame 0) 0 (x - y)) ∧
      ∃ P, cutReducibleTrajectories isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
        (evalSection isLocalFrameOn_torus (torusFrame 0) 0 (x - y)) a b = {P} :=
  ⟨isGenericSection_valueSection ex ey hx hy h0 hν, _,
    cutReducibleTrajectories_turnPath ex ey hx hy h0 hm ha hb⟩

omit hx hm ha hb in
/-- The product with one eigenvector is not generic: it vanishes on the trajectories up the edges
whose spinor is in the other eigenspace. -/
theorem not_isGenericSection_eigenvector :
    ¬ IsGenericSection isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) 0 fun c =>
      spinorInner (direction isLocalFrameOn_torus (torusFrame 0) 0) (c.spinor 0) x := by
  intro h
  have hs : unitI * y * unitI = (-1 : ℝ) • y := by rw [ey, neg_one_smul]
  have hm (r : ℝ) (hr : r ^ 2 = 1) (j : Fin 3) : Function.update (1 : Fin 3 → ℝ) 0 r j ^ 2 = 1 := by
    by_cases hj : j = 0 <;> simp [hj, hr]
  obtain ⟨a, ha⟩ := exists_class h0 (hm (-1) (by norm_num)) hy hs
  obtain ⟨b, hb⟩ := exists_class h0 (hm 1 (by norm_num)) hy hs
  obtain ⟨_, ⟨t, g, -, rfl⟩, h1⟩ := generic_ne_zero_of_rigidReducible _ _ _ a b h
    ((rigidReducible_edge h0 (fun _ => one_pow 2) hy hs ha hb).1.superset rfl)
  obtain ⟨h2, -, -, h3, -⟩ := inner_products ex ey
  refine h1 ((evalSection_gauge _ _ (torusFrame_zero_ne 0) x g _).trans
    (mul_eq_zero_of_right _ ((valueSection_eq x _).trans ((pairing_apply x y).trans ?_))))
  rw [real_inner_comm, h2, h3, neg_zero]
  rfl

end Cube

open Manifold.FlatTorus SeibergWitten FurtherTheory.TorusCube in
/-- An example with one rigid trajectory from one class to another and none back. -/
theorem exists_parity_rigidTrajectories :
    ∃ a b : CriticalClass isLocalFrameOn_torus (torusFrame 0) (cubePerturbation 0 (1 / 2)),
      parity (rigidTrajectories isLocalFrameOn_torus (torusFrame 0) (cubePerturbation 0 (1 / 2))
          a b) = 1 ∧
        parity (rigidTrajectories isLocalFrameOn_torus (torusFrame 0) (cubePerturbation 0 (1 / 2))
          b a) = 0 := by
  have hs : unitI * 1 * unitI = (-1 : ℝ) • (1 : ℍ[ℝ]) := by simp [unitI_mul_unitI]
  have hm (r : ℝ) (hr : r ^ 2 = 1) (j : Fin 3) : Function.update (1 : Fin 3 → ℝ) 0 r j ^ 2 = 1 := by
    by_cases hj : j = 0 <;> simp [hj, hr]
  obtain ⟨a, ha⟩ := exists_class hasRates_half (hm (-1) (by norm_num)) norm_one hs
  obtain ⟨b, hb⟩ := exists_class hasRates_half (hm 1 (by norm_num)) norm_one hs
  have h := rigid_edge hasRates_half (fun _ => one_pow 2) norm_one hs ha hb le_rfl
  exact ⟨a, b, by simp [h.1, parity], by simp [h.2, parity]⟩

open Manifold.FlatTorus SeibergWitten FurtherTheory.TorusCube in
/-- The zero section is not generic for a perturbation all of whose trajectories are reducible. -/
theorem not_isGenericSection_zero_cube (z : FlatTorus 3) :
    ¬ IsGenericSection isLocalFrameOn_torus (torusFrame 0) (cubePerturbation 0 (1 / 2)) z 0 := by
  have ey : unitI * 1 * unitI = -(1 : ℍ[ℝ]) := by simp [unitI_mul_unitI]
  have hm (j : Fin 3) : (1 : Fin 3 → ℝ) j ^ 2 = 1 := one_pow 2
  obtain ⟨a, ha⟩ := exists_class hasRates_half hm norm_unitJ
    (unitI_mul_unitJ_mul_unitI.trans (one_smul ℝ _).symm)
  obtain ⟨b, hb⟩ := exists_class hasRates_half hm norm_one (ey.trans (neg_one_smul ℝ _).symm)
  obtain ⟨⟨γ, hγ, -⟩, -⟩ := rigidReducible_turn hasRates_half hm unitI_mul_unitJ_mul_unitI ey
    norm_unitJ norm_one ha hb
  exact not_isGenericSection_zero _ _ _ _ _ _ hγ

end MonopoleFloer.Count.Sanity

namespace Supplements.BasepointSection

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory MonopoleFloer Supplements.UnitBall
open SeibergWitten (direction spinorSMul spinorInner)
open MonopoleFloer.Count.Sanity (spinorInner_spinorSMul)

section General

variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X] [Fintype ι]
  (e : ι → (x : X) → TangentSpace I x) (n : X → Fin 3 → ℝ)

/-- The pairing with a fixed spinor. -/
def pairing (v : Fin 3 → ℝ) (w : ℍ[ℝ]) : ℍ[ℝ] →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ψ => spinorInner v ψ w
      map_add' := fun ψ ψ' => SeibergWitten.spinorInner_add_left _ ψ ψ' w
      map_smul' := fun r ψ => by simp [SeibergWitten.spinorInner_smul_left] }

/-- The value of the spinor at `p`, paired with a fixed spinor, is a section. -/
theorem isBasepointSection_value {p : X} (hn : n p 0 ^ 2 + n p 1 ^ 2 + n p 2 ^ 2 = 1) (w : ℍ[ℝ]) :
    IsBasepointSection e n p fun c => spinorInner (n p) (c.2.2 p) w :=
  ⟨fun c g _ _ => spinorInner_spinorSMul _ hn (g p) (c.2.2 p) w, fun _ _ hF =>
    (pairing (n p) w).contDiff.comp (hF.1.2.comp (contMDiff_id.prodMk contMDiff_const)).contDiff⟩

/-- **Parallel transport**: the value of the spinor at the end of a path, carried back to the start
by the connection and paired with a fixed spinor, is a section of the bundle of the start. -/
theorem isBasepointSection_transport {γ : ℝ → X} {v : ℝ → ι → ℝ} (hγ : ContMDiff 𝓘(ℝ) I ∞ γ)
    (hv : ContDiff ℝ ∞ v) (h : ∀ s, mfderiv 𝓘(ℝ) I γ s (1 : ℝ) = ∑ i, v s i • e i (γ s))
    (hn : n (γ 1) 0 ^ 2 + n (γ 1) 1 ^ 2 + n (γ 1) 2 ^ 2 = 1) (w : ℍ[ℝ]) :
    IsBasepointSection e n (γ 0) fun c =>
      Complex.exp (((∫ s in (0 : ℝ)..1, ∑ i, v s i * c.1 (γ s) i) / 2 : ℝ) * Complex.I) *
        spinorInner (n (γ 1)) (c.2.2 (γ 1)) w := by
  refine ⟨fun c g hg hc => ?_, fun k F hF => ?_⟩
  · obtain ⟨h1, h2⟩ := circle_map_eq hγ h hg.1 hg.2
    have h3 : Continuous fun s => ∑ i, v s i * c.1 (γ s) i := continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp hv.continuous).mul
        ((continuous_apply i).comp (hc.1.continuous.comp hγ.continuous))
    have h4 : ∫ s in (0 : ℝ)..1, ∑ i, v s i * (c.1 (γ s) i - 2 * ((g (γ s))⁻¹ *
        frameDeriv e i g (γ s)).im) = (∫ s in (0 : ℝ)..1, ∑ i, v s i * c.1 (γ s) i) -
          2 * ∫ s in (0 : ℝ)..1, ∑ i, v s i * ((g (γ s))⁻¹ * frameDeriv e i g (γ s)).im := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
        (h3.intervalIntegrable 0 1) ((h1.const_mul 2).intervalIntegrable 0 1)]
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [spinorInner_spinorSMul _ hn]
    rw [h4, sub_div, mul_div_cancel_left₀ _ (two_ne_zero' ℝ), Complex.ofReal_sub, sub_mul,
      Complex.exp_sub, h2]
    field_simp
  · have h1 : ContDiff ℝ ∞ fun x => ∫ s in (0 : ℝ)..1, ∑ i, v s i * (F x).1 (γ s) i := by
      have h2 : ContDiff ℝ ∞ fun z : (Fin k → ℝ) × ℝ => (F z.1).1 (γ z.2) :=
        (hF.1.1.comp (contDiff_fst.contMDiff.prodMk (hγ.comp contDiff_snd.contMDiff))).contDiff
      exact contDiff_intervalIntegral_of_contDiff (ψ := fun x s => ∑ i, v s i * (F x).1 (γ s) i)
        (ContDiff.sum fun i _ => ((contDiff_pi.1 hv i).comp contDiff_snd).mul (contDiff_pi.1 h2 i))
    have h2 : ContDiff ℝ ∞ fun x => (F x).2.2 (γ 1) :=
      (hF.1.2.comp (contMDiff_id.prodMk contMDiff_const)).contDiff
    exact ((Complex.ofRealCLM.contDiff.comp (h1.div_const 2)).mul contDiff_const).cexp.mul
      ((pairing (n (γ 1)) w).contDiff.comp h2)

end General

section Ball

/-- A section over the ball: the value of the spinor at the centre. -/
theorem isBasepointSection_ball (w : ℍ[ℝ]) : IsBasepointSection ballFrame ballField centre
    fun c => spinorInner ![1, 0, 0] (c.2.2 centre) w :=
  isBasepointSection_value ballFrame ballField (by simp [ballField]) w

/-- The triples `(a, r, φ)` over the ball. -/
abbrev BallTriple : Type :=
  (unitBall → Fin 4 → ℝ) ×' ℝ ×' (unitBall → ℍ[ℝ])

/-- A section over the ball: the value of the spinor at `x`, carried to the centre along a ray. -/
theorem isBasepointSection_ray (x : unitBall) (w : ℍ[ℝ]) :
    IsBasepointSection ballFrame ballField centre fun c =>
      Complex.exp (((∫ s in (0 : ℝ)..1, ∑ i, raySpeed x s i * c.1 (ray x s) i) / 2 : ℝ) *
        Complex.I) * spinorInner (ballField x) (c.2.2 x) w := by
  have h := isBasepointSection_transport ballFrame ballField (contMDiff_ray x) (contDiff_raySpeed x)
    (mfderiv_ray x) (by simp [ballField]) w
  rwa [(ray_zero_one x).1, (ray_zero_one x).2] at h

/-- The sections over the ball have no common zero with a spinor other than zero. -/
theorem exists_ball_section_ne_zero {c : BallTriple} (hc : c.2.2 ≠ 0) :
    ∃ σ, IsBasepointSection ballFrame ballField centre σ ∧ σ c ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hc
  refine ⟨_, isBasepointSection_ray x (c.2.2 x), mul_ne_zero (Complex.exp_ne_zero _) fun h => hx ?_⟩
  simpa [spinorInner, Quaternion.self_mul_star] using congrArg Complex.re h

/-- The smooth maps from the ball to the circle. -/
def ballGauge : Set (unitBall → ℂ) :=
  {g | ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ g ∧ ∀ x, ‖g x‖ = 1}

/-- The gauge transform of a triple over the ball. -/
def ballTurn (g : unitBall → ℂ) (c : BallTriple) : BallTriple :=
  ⟨fun x i => c.1 x i - 2 * ((g x)⁻¹ * frameDeriv ballFrame i g x).im, c.2.1,
    fun x => spinorSMul (ballField x) (g x) (c.2.2 x)⟩

/-- The blown-up configurations over the ball. -/
def BallPoint : Type :=
  {c : BallTriple // (ContMDiff (𝓡 4) 𝓘(ℝ, Fin 4 → ℝ) ∞ c.1 ∧
    ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ c.2.2) ∧ 0 ≤ c.2.1 ∧
      ∫ x, ‖c.2.2 x‖ ^ 2 ∂frameVolume ballFrame = 1}

/-- Their quotient by the gauge group. -/
def BallModuli : Type :=
  Quot fun c c' : BallPoint => ∃ g ∈ ballGauge, c'.1 = ballTurn g c.1

/-- The line bundle over the quotient that is associated to the value at the centre. -/
def BallBundle : Type :=
  Quot fun c c' : BallPoint × ℂ =>
    ∃ g ∈ ballGauge, c'.1.1 = ballTurn g c.1.1 ∧ c'.2 = g centre * c.2

/-- Its projection. -/
def BallBundle.proj : BallBundle → BallModuli :=
  Quot.map Prod.fst fun _ _ ⟨g, hg, h, _⟩ => ⟨g, hg, h⟩

/-- Products of gauge transformations act one after the other. -/
theorem ballTurn_mul {g h : unitBall → ℂ} (hg : g ∈ ballGauge) (hh : h ∈ ballGauge)
    (c : BallTriple) : ballTurn g (ballTurn h c) = ballTurn (fun x => h x * g x) c := by
  have hg0 (x) : g x ≠ 0 := fun h0 => by simpa [h0] using hg.2 x
  have hh0 (x) : h x ≠ 0 := fun h0 => by simpa [h0] using hh.2 x
  refine PProd.ext (funext₂ fun x i => ?_) (PProd.ext rfl (funext fun x => ?_))
  · simp only [ballTurn]
    rw [frameDeriv_fun_mul ballFrame i (hh.1.mdifferentiable (by simp) x)
      (hg.1.mdifferentiable (by simp) x),
      show (h x * g x)⁻¹ * (h x * frameDeriv ballFrame i g x + frameDeriv ballFrame i h x * g x) =
        (g x)⁻¹ * frameDeriv ballFrame i g x + (h x)⁻¹ * frameDeriv ballFrame i h x by
          have := hg0 x; have := hh0 x; field_simp, Complex.add_im]
    ring
  · exact SeibergWitten.spinorSMul_spinorSMul (by simp [ballField]) _ _ _

/-- The constant one is a gauge transformation. -/
theorem one_mem_ballGauge : (fun _ => 1) ∈ ballGauge :=
  ⟨contMDiff_const, fun _ => norm_one⟩

/-- It moves nothing. -/
theorem ballTurn_one (c : BallTriple) : ballTurn (fun _ => 1) c = c := by
  refine PProd.ext (funext₂ fun x i => ?_) (PProd.ext rfl (funext fun x => ?_))
  · simp [ballTurn, frameDeriv_fun_const]
  · simp [ballTurn, spinorSMul]

/-- Products of gauge transformations are gauge transformations. -/
theorem mul_mem_ballGauge {g h : unitBall → ℂ} (hg : g ∈ ballGauge) (hh : h ∈ ballGauge) :
    (fun x => g x * h x) ∈ ballGauge :=
  ⟨(contDiff_fst.mul contDiff_snd).comp_contMDiff (hg.1.prodMk_space hh.1),
    fun x => by rw [norm_mul, hg.2, hh.2, one_mul]⟩

/-- Inverses of gauge transformations are gauge transformations. -/
theorem inv_mem_ballGauge {g : unitBall → ℂ} (hg : g ∈ ballGauge) :
    (fun x => (g x)⁻¹) ∈ ballGauge := by
  refine ⟨?_, fun x => by rw [norm_inv, hg.2, inv_one]⟩
  have h : (fun x => (g x)⁻¹) = fun x => starRingEnd ℂ (g x) := funext fun x => by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hg.2]
    simp
  rw [h]
  exact Complex.conjCLE.contDiff.comp_contMDiff hg.1

/-- The gauge group acts freely where the spinor is not zero. -/
theorem eq_one_of_ballTurn_eq {g : unitBall → ℂ} (hg : g ∈ ballGauge) {c : BallTriple}
    (hc : c.2.2 ≠ 0) (h : ballTurn g c = c) (x : unitBall) : g x = 1 := by
  have h1 (x : unitBall) : g x = g centre := by
    have h2 := (circle_map_eq (contMDiff_ray x) (mfderiv_ray x) hg.1 hg.2).2
    have h3 (y : unitBall) (i : Fin 4) : ((g y)⁻¹ * frameDeriv ballFrame i g y).im = 0 := by
      have h4 := congrFun₂ (congrArg PProd.fst h) y i
      simp only [ballTurn] at h4
      linarith
    simpa [h3, ray_zero_one] using h2
  obtain ⟨y, hy⟩ := Function.ne_iff.1 hc
  have h2 := congrFun (congrArg (fun c : BallTriple => c.2.2) h) y
  have h3 : g y = 1 := by
    have h4 := mul_left_cancel₀ hy (h2.trans (mul_one _).symm)
    refine Complex.ext ?_ ?_
    · simpa [SeibergWitten.imQ_re] using congrArg (·.re) h4
    · simpa [SeibergWitten.imQ_imI, ballField] using congrArg (·.imI) h4
  rw [h1, ← h1 y, h3]

/-- Gauge equivalence of configurations. -/
theorem equivalence_ballModuli : Equivalence fun c c' : BallPoint =>
    ∃ g ∈ ballGauge, c'.1 = ballTurn g c.1 where
  refl c := ⟨_, one_mem_ballGauge, (ballTurn_one _).symm⟩
  symm := by
    rintro c c' ⟨g, hg, h1⟩
    have h0 (x) : g x ≠ 0 := fun h0 => by simpa [h0] using hg.2 x
    refine ⟨_, inv_mem_ballGauge hg, ?_⟩
    rw [h1, ballTurn_mul (inv_mem_ballGauge hg) hg]
    simp only [mul_inv_cancel₀ (h0 _), ballTurn_one]
  trans := by
    rintro c c' c'' ⟨g, hg, h1⟩ ⟨h, hh, h3⟩
    exact ⟨_, mul_mem_ballGauge hg hh, by rw [h3, h1, ballTurn_mul hh hg]⟩

/-- Gauge equivalence of configurations with a value. -/
theorem equivalence_ballBundle : Equivalence fun c c' : BallPoint × ℂ =>
    ∃ g ∈ ballGauge, c'.1.1 = ballTurn g c.1.1 ∧ c'.2 = g centre * c.2 where
  refl c := ⟨_, one_mem_ballGauge, (ballTurn_one _).symm, (one_mul _).symm⟩
  symm := by
    rintro c c' ⟨g, hg, h1, h2⟩
    have h0 (x) : g x ≠ 0 := fun h0 => by simpa [h0] using hg.2 x
    refine ⟨_, inv_mem_ballGauge hg, ?_, ?_⟩
    · rw [h1, ballTurn_mul (inv_mem_ballGauge hg) hg]
      simp only [mul_inv_cancel₀ (h0 _), ballTurn_one]
    · rw [h2, inv_mul_cancel_left₀ (h0 _)]
  trans := by
    rintro c c' c'' ⟨g, hg, h1, h2⟩ ⟨h, hh, h3, h4⟩
    exact ⟨_, mul_mem_ballGauge hg hh, by rw [h3, h1, ballTurn_mul hh hg], by rw [h4, h2]; ring⟩

/-- In the fibre over a configuration the value is unique: the fibres are complex lines. -/
theorem ballBundle_mk_eq_iff {c : BallPoint} {z z' : ℂ} :
    (Quot.mk _ (c, z) : BallBundle) = Quot.mk _ (c, z') ↔ z = z' := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  obtain ⟨g, hg, h1, h2⟩ := (equivalence_ballBundle.quot_mk_eq_iff _ _).1 h
  have h3 : c.1.2.2 ≠ 0 := fun h => by
    have h4 := c.2.2.2
    simp [h] at h4
  rw [eq_one_of_ballTurn_eq hg h3 h1.symm, one_mul] at h2
  exact h2.symm

/-- **Sections of the associated bundle**: over the ball they are the functions that the gauge
group multiplies by its values at the centre. -/
theorem ballBundle_section_iff {s : BallModuli → BallBundle} :
    (∀ b, (s b).proj = b) ↔ ∃! f : BallPoint → ℂ,
      (∀ g ∈ ballGauge, ∀ c c' : BallPoint, c'.1 = ballTurn g c.1 → f c' = g centre * f c) ∧
        ∀ c, s (Quot.mk _ c) = Quot.mk _ (c, f c) := by
  constructor
  · intro hs
    have h (c : BallPoint) : ∃ z : ℂ, s (Quot.mk _ c) = Quot.mk _ (c, z) := by
      obtain ⟨⟨c₁, z⟩, hz⟩ := Quot.exists_rep (s (Quot.mk _ c))
      have h1 : (Quot.mk _ c₁ : BallModuli) = Quot.mk _ c := by
        rw [← hs (Quot.mk _ c), ← hz]
        rfl
      obtain ⟨g, hg, h2⟩ := (equivalence_ballModuli.quot_mk_eq_iff _ _).1 h1
      exact ⟨g centre * z, hz.symm.trans (Quot.sound ⟨g, hg, h2, rfl⟩)⟩
    choose f hf using h
    refine ⟨f, ⟨fun g hg c c' hc => ?_, hf⟩, fun f' hf' => funext fun c =>
      ballBundle_mk_eq_iff.1 ((hf'.2 c).symm.trans (hf c))⟩
    have h1 : (Quot.mk _ c : BallModuli) = Quot.mk _ c' := Quot.sound ⟨g, hg, hc⟩
    have h2 : (Quot.mk _ (c, f c) : BallBundle) = Quot.mk _ (c', g centre * f c) :=
      Quot.sound ⟨g, hg, hc, rfl⟩
    exact ballBundle_mk_eq_iff.1 ((hf c').symm.trans ((congrArg s h1.symm).trans ((hf c).trans h2)))
  · rintro ⟨f, ⟨-, hf⟩, -⟩ b
    obtain ⟨c, rfl⟩ := Quot.exists_rep b
    rw [hf]
    rfl

/-- A function as in the definition is a section of the associated line bundle. -/
theorem exists_ballBundle_section {σ : BallTriple → ℂ}
    (hσ : IsBasepointSection ballFrame ballField centre σ) :
    ∃ s : BallModuli → BallBundle, (∀ b, (s b).proj = b) ∧
      ∀ c : BallPoint, s (Quot.mk _ c) = Quot.mk _ (c, σ c.1) :=
  ⟨Quot.map (fun c => (c, σ c.1)) fun c _ ⟨g, hg, h⟩ => ⟨g, hg, h, h ▸ hσ.1 c.1 g hg c.2.1⟩,
    fun b => Quot.inductionOn b fun _ => rfl, fun _ => rfl⟩

end Ball

section Slice

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x) {S : TopologicalSpace.Opens (ℝ × Y)}

variable (e) in
/-- The fields `∂ / ∂ t` and `e k` on an open part of `ℝ × Y`. -/
def productFrame (S : TopologicalSpace.Opens (ℝ × Y)) (i : Option (Fin 3)) (x : S) :
    TangentSpace (𝓘(ℝ).prod (𝓡 3)) x :=
  i.elim (1, 0) fun k => (0, e k x.1.2)

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Their derivatives of a function that does not depend on time. -/
theorem frameDeriv_productFrame {g : Y → ℂ} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g) (x : S)
    (i : Option (Fin 3)) : frameDeriv (productFrame e S) i (fun x => g x.1.2) x =
      i.elim 0 fun k => frameDeriv e k g x.1.2 := by
  have h1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) g x.1.2 := hg.mdifferentiable (by simp) _
  have h2 : HasMFDerivAt (𝓘(ℝ).prod (𝓡 3)) (𝓘(ℝ).prod (𝓡 3)) (Subtype.val : S → ℝ × Y) x
      (ContinuousLinearMap.id ℝ (ℝ × EuclideanSpace ℝ (Fin 3))) := by
    have h := ((contMDiff_subtype_val (U := S) (I := 𝓘(ℝ).prod (𝓡 3)) (n := 1)).mdifferentiable
      one_ne_zero x).hasMFDerivAt
    rwa [mfderiv_opens_subtype_val] at h
  have h3 := (h1.hasMFDerivAt.comp x
    ((hasMFDerivAt_snd (I := 𝓘(ℝ)) (I' := 𝓡 3) x.1).comp x h2)).mfderiv
  have h4 := congrArg (fun L : TangentSpace (𝓘(ℝ).prod (𝓡 3)) x →L[ℝ] ℂ =>
    L (productFrame e S i x)) h3
  refine h4.trans ?_
  cases i with
  | none => exact map_zero (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) g x.1.2)
  | some k => rfl

/-- The configuration with radius `r` on an open part of `ℝ × Y` in temporal gauge that belongs to a
path `γ`: at time `t` the connection is that of `γ t` and the spinor `m t` times that of `γ t`. -/
def spread (S : TopologicalSpace.Opens (ℝ × Y)) (r : ℝ) (m : ℝ → ℝ) (γ : ℝ → BlownUp Y) :
    (S → Option (Fin 3) → ℝ) ×' ℝ ×' (S → ℍ[ℝ]) :=
  ⟨fun x i => i.elim 0 ((γ x.1.1).form x.1.2), r, fun x => m x.1.1 • (γ x.1.1).spinor x.1.2⟩

/-- **Ball and slice**: a gauge transformation constant in time multiplies the pull-back to paths of
a section over a neighbourhood of `(0, p)` by its value at `p`, as it does for the pull-back of a
section over the slice at time zero. -/
theorem section_spread_gauge {p : Y} (hp : (0, p) ∈ S)
    {τ : (S → Option (Fin 3) → ℝ) ×' ℝ ×' (S → ℍ[ℝ]) → ℂ}
    (hτ : IsBasepointSection (productFrame e S) (fun x => direction he u x.1.2) ⟨(0, p), hp⟩ τ)
    {r : ℝ} {m : ℝ → ℝ} (hm : ContDiff ℝ ∞ m) {γ : ℝ → BlownUp Y}
    (hγ : IsSmoothTangentPath (coordinates γ)) {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) :
    τ (spread S r m fun t => (γ t).gauge (e := e) he u g) = g p * τ (spread S r m γ) := by
  have h1 : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ fun x : S => g x.1.2 :=
    hg.1.comp (contMDiff_snd.comp contMDiff_subtype_val)
  have h2 := hτ.1 (spread S r m γ) (fun x => g x.1.2) ⟨h1, fun x => hg.2 _⟩ ⟨?_, ?_⟩
  · refine Eq.trans (congrArg τ ?_) h2
    refine PProd.ext (funext₂ fun x i => ?_) (PProd.ext rfl (funext fun x => ?_))
    · simp only [spread, frameDeriv_productFrame hg.1]
      cases i with
      | none => simp
      | some k => rfl
    · simp only [spread, BlownUp.gauge, gaugeField]
      exact (SeibergWitten.spinorSMul_smul _ _ _ _).symm
  · refine contMDiff_pi_space.2 fun i => ?_
    cases i with
    | none => exact contMDiff_const
    | some k => exact (contMDiff_pi_space.1 hγ.1.1 k).comp contMDiff_subtype_val
  · exact (hm.comp_contMDiff (contMDiff_fst.comp contMDiff_subtype_val)).smul
      (hγ.1.2.comp contMDiff_subtype_val)

end Slice

end Supplements.BasepointSection

namespace Supplements.HomotopyClasses

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter MonopoleFloer

section Numbers

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x) (q : MonopoleFloer.Field Y → MonopoleFloer.Field Y)

/-- The topology of the configurations: a set is open if each path of configurations that tends to
one of its points, with all derivatives along `Y`, stays in it in the end. -/
abbrev configurationTopology : TopologicalSpace {c : BlownUp Y // IsConfiguration e c} where
  IsOpen U := ∀ c ∈ U, ∀ γ : ℝ → {c : BlownUp Y // IsConfiguration e c},
    TendsToPoint e atTop (fun t => (γ t).1) c.1 → ∀ᶠ t in atTop, γ t ∈ U
  isOpen_univ _ _ _ _ := .of_forall fun _ => mem_univ _
  isOpen_inter _ _ hU hV c hc γ h := (hU c hc.1 γ h).and (hV c hc.2 γ h)
  isOpen_sUnion _ hS c := fun ⟨U, hU, hc⟩ γ h => (hS U hU c hc γ h).mono fun _ ht => ⟨U, hU, ht⟩

attribute [local instance] configurationTopology

/-- The space of the configurations modulo gauge, with the quotient topology. -/
abbrev Orbits : Type _ :=
  Quot fun c c' : {c : BlownUp Y // IsConfiguration e c} => AreGaugeEquivalent he u c.1 c'.1

variable {he u} {x y : Orbits he u} (z : Path.Homotopic.Quotient x y)

/-- The path `γ` of configurations is in the homotopy class `z` of paths modulo gauge. -/
def IsIn (γ : ℝ → BlownUp Y) : Prop :=
  ∃ p : Path x y, .mk p = z ∧ ∀ t h, p (unitInterval.sigmoid t) = Quot.mk _ ⟨γ t, h⟩

variable (a b : CriticalClass he u q)

open Classical in
/-- The number `n_z(a, b)`: that of the unparametrised trajectories in the class `z` that are not
constant, modulo two, if the parametrised ones have dimension one, and otherwise zero. -/
def number : ZMod 2 :=
  if ∀ γ, IsTrajectory he u q a b γ → IsIn z γ → HasDimension he u q γ 1 then
    parity {P | ∃ γ, IsTrajectory he u q a b γ ∧ ¬ IsConstantModuloGauge (e := e) he u γ ∧
      IsIn z γ ∧ P = unparametrisedOrbit he u γ}
  else 0

open Classical in
/-- The number `n̄_z(a, b)`: that of the reducible ones among these trajectories modulo two, if the
reducible parametrised ones have dimension one, and otherwise zero. -/
def reducibleNumber : ZMod 2 :=
  if ∀ γ, IsTrajectory he u q a b γ → (∀ t, (γ t).radius = 0) → IsIn z γ →
      HasReducibleDimension he u q γ 1 then
    parity {P | ∃ γ, IsTrajectory he u q a b γ ∧ ¬ IsConstantModuloGauge (e := e) he u γ ∧
      (∀ t, (γ t).radius = 0) ∧ IsIn z γ ∧ P = unparametrisedOrbit he u γ}
  else 0

end Numbers

attribute [local instance] configurationTopology

section Sum

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  (ha : IsAdmissiblePerturbation he u q) {a b : CriticalClass he u q}
  {α β : {c : BlownUp Y // IsConfiguration e c}} (hα : a.IsRepresentedBy he u q α.1)
  (hβ : b.IsRepresentedBy he u q β.1)

include hu hu0 hq ha hα hβ

/-- **The sum over the homotopy classes**: the number of rigid trajectories modulo two is the sum of
the numbers `n_z(a, b)`, of which finitely many are not zero. -/
theorem parity_rigidTrajectories_eq_sum :
    {z : Path.Homotopic.Quotient (Quot.mk _ α : Orbits he u) (Quot.mk _ β) |
        number q z a b ≠ 0}.Finite ∧
      parity (rigidTrajectories he u q a b) =
        ∑ᶠ z : Path.Homotopic.Quotient (Quot.mk _ α : Orbits he u) (Quot.mk _ β),
          number q z a b := by
  obtain ⟨hα, rfl⟩ := hα
  obtain ⟨hβ, rfl⟩ := hβ
  exact Monopole.parity_rigidTrajectories hu hu0 hq ha (Quot.mk _ ⟨α, hα⟩) (Quot.mk _ ⟨β, hβ⟩)

/-- **The reducible sum**: the number of rigid reducible trajectories modulo two is the sum of the
numbers `n̄_z(a, b)`, of which finitely many are not zero. -/
theorem parity_rigidReducibleTrajectories_eq_sum :
    {z : Path.Homotopic.Quotient (Quot.mk _ α : Orbits he u) (Quot.mk _ β) |
        reducibleNumber q z a b ≠ 0}.Finite ∧
      parity (rigidReducibleTrajectories he u q a b) =
        ∑ᶠ z : Path.Homotopic.Quotient (Quot.mk _ α : Orbits he u) (Quot.mk _ β),
          reducibleNumber q z a b := by
  obtain ⟨hα, rfl⟩ := hα
  obtain ⟨hβ, rfl⟩ := hβ
  exact Monopole.parity_rigidReducibleTrajectories hu hu0 hq ha (Quot.mk _ ⟨α, hα⟩)
    (Quot.mk _ ⟨β, hβ⟩)

/-- The trajectories of one homotopy class are members of moduli spaces of one dimension. -/
theorem exists_dimension (z : Path.Homotopic.Quotient (Quot.mk _ α : Orbits he u) (Quot.mk _ β)) :
    ∃ n, ∀ γ, IsTrajectory he u q a b γ → IsIn z γ → HasDimension he u q γ n := by
  obtain ⟨hα, rfl⟩ := hα
  obtain ⟨hβ, rfl⟩ := hβ
  exact (Monopole.exists_hasDimension_class hu hu0 hq ha (a := Quot.mk _ ⟨α, hα⟩)
    (b := Quot.mk _ ⟨β, hβ⟩) z).imp fun n h γ hγ hz => h γ hγ ((Monopole.isInClass_iff hu0 hγ).1 hz)

end Sum

section Edge

open Manifold.FlatTorus SeibergWitten FurtherTheory.TorusCube
open FurtherProofs.MonopoleKnot (const_mem_gaugeGroup)

variable {ν m : Fin 3 → ℝ} {β s : ℝ} {k : Fin 3} {p : ℍ[ℝ]}
  {a b : CriticalClass isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)}
  {x y : {c : BlownUp (FlatTorus 3) // IsConfiguration torusFrame c}}

open Classical in
/-- Up an edge of the cube the homotopy class of the rigid trajectory has the number one, and the
other classes have the number zero. -/
theorem number_edge (h0 : HasRates ν β) (hν : ν ≤ 0) (hm : ∀ j, m j ^ 2 = 1) (hp : ‖p‖ = 1)
    (hs : unitI * p * unitI = s • p)
    (ha : a.IsRepresentedBy _ _ _ (cubePoint (Function.update m k (-1)) 0 p))
    (hb : b.IsRepresentedBy _ _ _ (cubePoint (Function.update m k 1) 0 p))
    (hx : a.IsRepresentedBy _ _ _ x.1) (hy : b.IsRepresentedBy _ _ _ y.1)
    (z : Path.Homotopic.Quotient (Quot.mk _ x : Orbits isLocalFrameOn_torus (torusFrame 0))
      (Quot.mk _ y)) :
    number (cubePerturbation ν β) z a b = if IsIn z (crossPath m k p) then 1 else 0 := by
  obtain ⟨hx, rfl⟩ := hx
  obtain ⟨hy, rfl⟩ := hy
  have hc := isTrajectory_crossPath hm hp hs ha hb
  have hr {γ} := radius_eq_zero_of_isTrajectory (γ := γ) hν h0
    (a := Quot.mk _ ⟨x.1, hx⟩) (b := Quot.mk _ ⟨y.1, hy⟩)
  have h1 {γ : ℝ → BlownUp (FlatTorus 3)} (hγ : IsTrajectory isLocalFrameOn_torus (torusFrame 0)
      (cubePerturbation ν β) (Quot.mk _ ⟨x.1, hx⟩) (Quot.mk _ ⟨y.1, hy⟩) γ) :
      HasReducibleDimension isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) γ 1 ∧
        (IsIn z γ ↔ IsIn z (crossPath m k p)) := by
    obtain ⟨τ, w, hw, h⟩ := exists_eq_crossPath_of_isTrajectory hp hs h0 ha hb hγ (hr hγ)
    refine ⟨?_, ?_⟩
    · rw [h]
      exact (hasReducibleDimension_crossPath hm
        (by rw [norm_mul, hp, FurtherTheory.TorusCube.norm_phase, hw, one_mul])
        (by rw [unitI_mul_mul_phase, hs, smul_mul_assoc])).comp_add_const
          (fun v (hv : ∀ t, (v t).2.1 = 0) s t => hv (t + s)) τ
    · have h2 := Monopole.trajectoryClass_eq_of_mem_unparametrisedOrbit (torusFrame_ne_zero 0) hc hγ
        ⟨τ, _, const_mem_gaugeGroup hw, h.trans (funext fun t => by
          simp only [crossPath, gauge_cubePoint])⟩
      exact (Monopole.isInClass_iff _ hγ).trans (h2 ▸ (Monopole.isInClass_iff _ hc).symm)
  unfold number
  rw [if_pos fun γ hγ _ => (hasDimension_iff hν h0 hγ).2 (h1 hγ).1]
  by_cases hz : IsIn z (crossPath m k p)
  · rw [if_pos hz]
    have h2 : parity {unparametrisedOrbit (e := torusFrame (d := 3)) isLocalFrameOn_torus
      (torusFrame 0) (crossPath m k p)} = 1 := by simp [parity]
    refine Eq.trans (congrArg parity (Subset.antisymm ?_ ?_)) h2
    · rintro P ⟨γ, hγ, hn, -, rfl⟩
      exact (rigidReducibleTrajectories_crossPath hm hp hs h0 ha hb).subset
        ⟨γ, hγ, hn, hr hγ, (h1 hγ).1, rfl⟩
    · rintro _ rfl
      exact ⟨_, hc, not_gauge_crossPath hp, hz, rfl⟩
  · rw [if_neg hz]
    have h2 : parity (∅ : Set (Set (ℝ → BlownUp (FlatTorus 3)))) = 0 := by simp [parity]
    refine Eq.trans (congrArg parity (eq_empty_of_forall_notMem ?_)) h2
    rintro P ⟨γ, hγ, -, h, -⟩
    exact hz ((h1 hγ).2.1 h)

end Edge

end Supplements.HomotopyClasses

namespace Supplements.GenericSections

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory MonopoleFloer
open SeibergWitten (direction)

section Existence

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  (ha : IsAdmissiblePerturbation he u q)

include hu hu0 hq ha

/-- **Generic sections are dense**: for an admissible perturbation there is one near each section. -/
theorem exists_near {p : Y} {σ₀ : BlownUp Y → ℂ}
    (hσ₀ : IsBasepointSection e (direction he u) p σ₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ, IsGenericSection he u q p σ ∧ ∀ c, IsConfiguration e c → ‖σ c - σ₀ c‖ ≤ ε :=
  exists_isGenericSection_near hu hu0 hq ha hσ₀ hε

/-- **The sets that are counted are finite**: between two classes there are finitely many rigid
trajectories and finitely many rigid reducible ones. -/
theorem finite_rigid (a b : CriticalClass he u q) :
    (rigidTrajectories he u q a b).Finite ∧ (rigidReducibleTrajectories he u q a b).Finite :=
  ⟨Monopole.finite_rigidTrajectories hu hu0 hq ha a b,
    Monopole.finite_rigidReducibleTrajectories hu hu0 hq ha a b⟩

end Existence

open Manifold.FlatTorus SeibergWitten FurtherTheory.TorusCube Monopole

/-- **The boundary**: a section can be transverse to zero on a moduli space of dimension two and have
a zero on the boundary, which has dimension one.  Along this trajectory it is not transverse. -/
theorem exists_zero_on_boundary :
    ∃ (a b : CriticalClass isLocalFrameOn_torus (torusFrame 0) (cubePerturbation (Pi.single 0 4) 1))
      (γ : ℝ → BlownUp (FlatTorus 3)) (σ : BlownUp (FlatTorus 3) → ℂ),
      IsTrajectory isLocalFrameOn_torus (torusFrame 0) (cubePerturbation (Pi.single 0 4) 1) a b γ ∧
        HasDimension isLocalFrameOn_torus (torusFrame 0) (cubePerturbation (Pi.single 0 4) 1) γ 2 ∧
        (∀ t, (γ t).radius = 0) ∧
        HasReducibleDimension isLocalFrameOn_torus (torusFrame 0)
          (cubePerturbation (Pi.single 0 4) 1) γ 1 ∧
        IsBasepointSection torusFrame (direction isLocalFrameOn_torus (torusFrame 0)) 0 σ ∧
        σ (γ 0) = 0 ∧
        IsTransverseAt isLocalFrameOn_torus (torusFrame 0) (cubePerturbation (Pi.single 0 4) 1) σ
          univ γ ∧
        ¬ IsTransverseAlong isLocalFrameOn_torus (torusFrame 0) (cubePerturbation (Pi.single 0 4) 1)
          σ γ := by
  have hs : unitI * 1 * unitI = (-1 : ℝ) • (1 : ℍ[ℝ]) := by simp [unitI_mul_unitI]
  have hm (r : ℝ) (hr : r ^ 2 = 1) (j : Fin 3) : Function.update (1 : Fin 3 → ℝ) 0 r j ^ 2 = 1 := by
    by_cases hj : j = 0 <;> simp [hj, hr]
  have h0 : HasRates (Pi.single 0 4) 1 := fun m s hm hs h => by
    rw [single_dotProduct] at h
    rw [show s = -(4 * m 0 + 1) by linarith] at hs
    nlinarith [hm 0]
  obtain ⟨a, ha⟩ := exists_class h0 (hm (-1) (by norm_num)) norm_one hs
  obtain ⟨b, hb⟩ := exists_class h0 (hm 1 (by norm_num)) norm_one hs
  have h1 : HasReducibleDimension isLocalFrameOn_torus (torusFrame 0)
      (cubePerturbation (Pi.single 0 4) 1) (crossPath 1 0 1) 1 :=
    hasReducibleDimension_crossPath (fun _ => one_pow 2) norm_one hs
  have h2 := isTrajectory_crossPath (fun _ => one_pow 2) norm_one hs ha hb
  refine ⟨a, b, _, _, h2,
    hasDimension_crossPath_two (fun _ => one_pow 2) norm_one hs (by simp) (by simp), fun _ => rfl,
    h1, isBasepointSection_diracSection, diracSection_crossPath, isTransverseAt_diracSection,
    fun h => ?_⟩
  exact isBasepointSection_diracSection.not_isTransverseAt _ _ _ (h2.2.1 0).1 h1 le_rfl
    diracSection_crossPath ((h diracSection_crossPath).2 fun _ => rfl)

end Supplements.GenericSections

end
