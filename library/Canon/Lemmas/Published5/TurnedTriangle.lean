/-
Triangles of a complex vector space between products of lines, with a turning frame.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.PlaneRigid
import Canon.Lemmas.FloerApplications.Signs.Triangle.OperatorLinear
import Canon.Lemmas.FloerApplications.Signs.Triangle.Reframe
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.FramingFromIndex
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.ZeroMapTransport
import Canon.Lemmas.FloerAnalysis.TRI.DiagramTriangleCharts
import Canon.Lemmas.HeegaardFloer.PlaneDisk
import Canon.Lemmas.Published5.TriangleFrames

/-!
# Triangles between products of lines

For signs `σ` the products of the lines at the angles `0`, `σ π/3` and `2 σ π/3` are three totally
real subspaces of `ℂ^d`.  A frame that turns from one to the next makes the linearised operator of
every triangle between parallels of them a normal form, whose index is minus the number of the
negative signs.

## Main definitions

* `Published5.TurnedTriangle.turnedLine`: the products of lines.
* `Published5.TurnedTriangle.turnedRep`: a map of the triangle with the turning frame.

## Main results

* `Published5.TurnedTriangle.exists_operator_codimension`: the linearised operator is injective, and
  the codimension of its range is the number of the negative signs.
* `Published5.TurnedTriangle.surjOn_operator_iff`: in every frame it is onto exactly when no sign is
  negative.
* `Published5.TurnedTriangle.eq_const_of_mem_triangleModuli`: the holomorphic triangles between
  products of lines through the origin are constant.
* `Published5.TurnedTriangle.eq_of_mem_triangleModuli`: between parallels of them there is at most
  one holomorphic triangle.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Complex HeegaardFloer
open FloerAnalysis hiding triangleStrip
open FarFloer FarFloer.ContactIndependence FarFloer.ContactIndependence.TrianglePlane
open FloerAnalysis.Orientation (diagI convergesAtEnd_congr_tail)

noncomputable section

namespace Published5.TurnedTriangle

variable {d : ℕ} (σ : Fin d → ℝ)

/-- The multiplication by the entries of a vector. -/
def scale : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  ContinuousLinearMap.mul ℝ (Fin d → ℂ)

@[simp]
theorem scale_apply (w v : Fin d → ℂ) (k : Fin d) : scale w v k = w k * v k := rfl

theorem scale_comp (w w' : Fin d → ℂ) : (scale w).comp (scale w') = scale (w * w') :=
  ContinuousLinearMap.ext fun v => (mul_assoc w w' v).symm

theorem scale_one : scale (1 : Fin d → ℂ) = ContinuousLinearMap.id ℝ _ :=
  ContinuousLinearMap.ext fun v => one_mul v

/-- The unit numbers at the angles `σ θ`. -/
def phase (θ : ℝ) : Fin d → ℂ :=
  fun k => exp ((σ k * θ : ℝ) * I)

theorem phase_neg_mul (θ : ℝ) : phase σ (-θ) * phase σ θ = 1 := funext fun k => by
  simp [phase, ← exp_add]

theorem phase_mul_neg (θ : ℝ) : phase σ θ * phase σ (-θ) = 1 := by
  rw [mul_comm, phase_neg_mul]

theorem hasDerivAt_phase (θ : ℝ) :
    HasDerivAt (phase σ) (fun k => phase σ θ k * (σ k * I)) θ := by
  refine hasDerivAt_pi.2 fun k => ?_
  have h := (((hasDerivAt_id θ).const_mul (σ k)).ofReal_comp.mul_const I).cexp
  simpa [phase] using h

theorem contDiff_phase : ContDiff ℝ ∞ (phase σ) :=
  contDiff_pi.2 fun _ => ((ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul
    contDiff_const).cexp

/-- The product of the lines at the angles `σ φ` through the entries of `c`. -/
def turnedLine (φ : ℝ) (c : Fin d → ℂ) : Set (Fin d → ℂ) :=
  {w | ∀ k, (phase σ (-φ) k * (w k - c k)).im = 0}

theorem mem_turnedLine_iff {φ : ℝ} {c w : Fin d → ℂ} :
    w ∈ turnedLine σ φ c ↔ ∃ v ∈ realVectors d, w = c + scale (phase σ φ) v := by
  constructor
  · intro h
    refine ⟨scale (phase σ (-φ)) (w - c), h, ?_⟩
    have e := DFunLike.congr_fun (scale_comp (phase σ φ) (phase σ (-φ))) (w - c)
    rw [phase_mul_neg, scale_one] at e
    exact (add_eq_of_eq_sub' e).symm
  · rintro ⟨v, hv, rfl⟩ k
    have e := congrFun (phase_neg_mul σ φ) k
    simp only [Pi.mul_apply, Pi.one_apply] at e
    simp only [Pi.add_apply, scale_apply, add_sub_cancel_left]
    rw [← mul_assoc, e, one_mul]
    exact hv k

/-- The tangent spaces of the products of lines. -/
theorem tangentVectors_turnedLine {φ : ℝ} {c q : Fin d → ℂ} (hq : q ∈ turnedLine σ φ c) :
    scale (phase σ φ) '' realVectors d = tangentVectors (turnedLine σ φ c) q := by
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨fun τ : ℝ => q + τ • scale (phase σ φ) v,
      contMDiff_iff_contDiff.2 (contDiff_const.add (contDiff_id.smul contDiff_const)), ?_,
      by simp, ?_⟩
    · rintro _ ⟨τ, rfl⟩
      obtain ⟨a, ha, rfl⟩ := (mem_turnedLine_iff σ).1 hq
      refine (mem_turnedLine_iff σ).2 ⟨a + τ • v, fun k => ?_, ?_⟩
      · simp [ha k, hv k]
      · simp only [map_add, map_smul, add_assoc]
    · show (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) (fun τ : ℝ => q + τ • scale (phase σ φ) v) 0 :
        ℝ →L[ℝ] Fin d → ℂ) (1 : ℝ) = _
      rw [mfderiv_eq_fderiv]
      exact (DFunLike.congr_fun (((hasFDerivAt_id (0 : ℝ)).smul_const
        (scale (phase σ φ) v)).const_add q).fderiv (1 : ℝ)).trans (by simp)
  · rintro ⟨γ, hγ, hsub, -, rfl⟩
    have hd : DifferentiableAt ℝ γ 0 :=
      ((contMDiff_iff_contDiff.1 hγ).differentiable (by simp)).differentiableAt
    show (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) γ 0 : ℝ →L[ℝ] Fin d → ℂ) (1 : ℝ) ∈ _
    rw [mfderiv_eq_fderiv]
    have h0 : ∀ k, (phase σ (-φ) k * fderiv ℝ γ 0 1 k).im = 0 := fun k => by
      have h := (((hasFDerivAt_pi'.1 hd.hasFDerivAt k).sub_const (c k)).const_mul
        (phase σ (-φ) k))
      have h1 := imCLM.hasFDerivAt.comp (0 : ℝ) h
      rw [show (⇑imCLM ∘ fun τ => phase σ (-φ) k * (γ τ k - c k)) = fun _ => (0 : ℝ) from
        funext fun τ => hsub (mem_range_self τ) k] at h1
      have h2 := DFunLike.congr_fun (h1.unique (hasFDerivAt_const (0 : ℝ) (0 : ℝ))) (1 : ℝ)
      simpa using h2
    refine ⟨scale (phase σ (-φ)) (fderiv ℝ γ 0 1), h0, ?_⟩
    have e := DFunLike.congr_fun (scale_comp (phase σ φ) (phase σ (-φ))) (fderiv ℝ γ 0 1)
    rwa [phase_mul_neg, scale_one] at e

/-! ### The turning rate -/

/-- The term of order zero of the linearised equation in a frame that turns with the angle. -/
def turningRate (p : ℝ × ℝ) : ℂ :=
  I * (fderivWithin ℝ turningAngle HeegaardFloer.strip p (1, 0) : ℝ) -
    (fderivWithin ℝ turningAngle HeegaardFloer.strip p (0, 1) : ℝ)

theorem turningPotential_apply (p : ℝ × ℝ) (v : Fin 1 → ℂ) :
    turningPotential p v = turningRate p • v := rfl

theorem contDiffOn_turningRate :
    ContDiffOn ℝ ∞ turningRate FarFloer.ContactIndependence.triangleStrip := by
  have h := contDiffOn_turningPotential.clm_apply (contDiffOn_const (c := fun _ : Fin 1 => (1 : ℂ)))
  exact (contDiffOn_pi.1 h 0).congr fun p _ => by simp [turningPotential_apply]

theorem turningRate_eq_of {p : ℝ × ℝ} {e : ℝ}
    (h : turningPotential p = diagI fun _ => e) : turningRate p = e * I := by
  have := congrFun (DFunLike.congr_fun h fun _ => (1 : ℂ)) 0
  rw [diagI_const] at this
  simpa [turningPotential_apply] using this

/-- The potential of the frame. -/
def turnedPotential (p : ℝ × ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  scale fun k => σ k * turningRate p

theorem turnedPotential_eq_of {p : ℝ × ℝ} {e : ℝ}
    (h : turningPotential p = diagI fun _ => e) :
    turnedPotential σ p = diagI fun k => σ k * e := by
  refine ContinuousLinearMap.ext fun v => funext fun k => ?_
  rw [turnedPotential, turningRate_eq_of h]
  simp [diagI, mul_assoc]

theorem cornerPotential_turned {q : ℝ × ℝ} {e : ℝ}
    (h : Signs.cornerPotential turningPotential q = diagI fun _ => e) :
    Signs.cornerPotential (turnedPotential σ) q = diagI fun k => σ k * e := by
  have h1 : starRingEnd ℂ (cornerDerivative q) * turningRate (cornerPoint q) = e * I := by
    have := congrFun (DFunLike.congr_fun h fun _ => (1 : ℂ)) 0
    rw [diagI_const, Signs.cornerPotential, ContinuousLinearMap.comp_apply,
      Signs.scaleBy_mulI_apply, turningPotential_apply] at this
    simpa using this
  refine ContinuousLinearMap.ext fun v => funext fun k => ?_
  rw [Signs.cornerPotential, ContinuousLinearMap.comp_apply, Signs.scaleBy_mulI_apply,
    turnedPotential]
  simp [diagI]
  linear_combination (σ k * v k) * h1

/-- The potential is one of a normal form. -/
theorem exists_turnedPotential_static : ∃ R : ℝ, 2 ≤ R ∧
    Signs.IsTrianglePotential (fun k => σ k * -(π / 3)) (fun k => σ k * -(π / 3))
      (fun k => σ k * -(2 * (π / 3))) (turnedPotential σ) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ,
      (t ≤ -R → turnedPotential σ (s, t) = diagI fun k => σ k * -(π / 3)) ∧
      (R ≤ t → turnedPotential σ (s, t) = diagI fun k => σ k * -(2 * (π / 3))) ∧
      (t ≤ -R → Signs.cornerPotential (turnedPotential σ) (s, t) =
        diagI fun k => σ k * -(π / 3)) := by
  obtain ⟨R, -, hR, hR2, hc⟩ := exists_turningPotential_static
  have hst : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ,
      (t ≤ -R → turnedPotential σ (s, t) = diagI fun k => σ k * -(π / 3)) ∧
      (R ≤ t → turnedPotential σ (s, t) = diagI fun k => σ k * -(2 * (π / 3))) ∧
      (t ≤ -R → Signs.cornerPotential (turnedPotential σ) (s, t) =
        diagI fun k => σ k * -(π / 3)) := fun s hs t =>
    ⟨fun ht => turnedPotential_eq_of σ ((hR s hs t).1 ht),
      fun ht => turnedPotential_eq_of σ ((hR s hs t).2 ht),
      fun ht => cornerPotential_turned σ (hc s hs t ht)⟩
  have hconst : ∀ (L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (τ : ℤˣ),
      ConvergesAtEnd (fun _ => L) (fun _ => L) τ := fun L τ n =>
    ⟨1, one_pos, 0, 0, fun p _ _ => by simp [iteratedFDerivWithin_fun_zero]⟩
  refine ⟨R, hR2, ⟨?_, ?_, ?_, ?_⟩, hst⟩
  · exact scale.contDiff.comp_contDiffOn (contDiffOn_pi.2 fun k =>
      contDiffOn_const.mul contDiffOn_turningRate)
  · refine convergesAtEnd_congr_tail (hconst _ _) (R₀ := R) fun q hq h => ?_
    exact (hst q.1 hq.1 q.2).1 (by simp at h; linarith)
  · refine convergesAtEnd_congr_tail (hconst _ _) (R₀ := R) fun q hq h => ?_
    exact (hst q.1 hq.1 q.2).2.2 (by simp at h; linarith)
  · refine convergesAtEnd_congr_tail (hconst _ _) (R₀ := R) fun q hq h => ?_
    exact (hst q.1 hq.1 q.2).2.1 (by simp at h; linarith)

/-! ### The representative -/

/-- The complex structure of `ℂ^d`, constant. -/
abbrev flat (d : ℕ) : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ) :=
  fun _ _ => Gauge.mulI d

/-- The map `m` of the triangle with the turning frame. -/
def turnedRep (m : ℝ × ℝ → Fin d → ℂ) : StripRep d (Fin d → ℂ) :=
  (m, fun p => scale (phase σ (turningAngle p)), fun p => scale (phase σ (-turningAngle p)),
    turnedPotential σ)

variable (m : ℝ × ℝ → Fin d → ℂ)

theorem frameStructure_turnedRep (p : ℝ × ℝ) :
    frameStructure (turnedRep σ m) (flat d) p = Gauge.mulI d := by
  refine ContinuousLinearMap.ext fun v => funext fun k => ?_
  have e := congrFun (phase_neg_mul σ (turningAngle p)) k
  simp only [Pi.mul_apply, Pi.one_apply] at e
  show phase σ (-turningAngle p) k * (I * (phase σ (turningAngle p) k * v k)) = I * v k
  linear_combination (I * v k) * e

theorem triangleOperator_turnedRep :
    triangleOperator (turnedRep σ m) (flat d) =
      Signs.triangleModelOperator (turnedPotential σ) := by
  funext ξ p
  simp only [triangleOperator, Signs.triangleModelOperator, frameStructure_turnedRep]
  rfl

theorem frameInChart_vectorSpace (r : StripRep d (Fin d → ℂ)) (z : Fin d → ℂ) :
    r.frameInChart z = r.frame := funext fun p => by
  simp [StripRep.frameInChart, chartAt_self_eq]
  exact ContinuousLinearMap.id_comp _

/-- A representative whose map tends to `z` and whose frame turns with the speed `e` beyond some
time has an end there. -/
theorem hasEnd_turned {r : StripRep d (Fin d → ℂ)} {z : Fin d → ℂ} {τ : ℤˣ} {R c e : ℝ}
    (hm : ConvergesAtEnd r.map (fun _ => z) τ)
    (hf : ∀ p ∈ HeegaardFloer.strip, R < ((τ : ℤ) : ℝ) * p.2 →
      r.frame p = scale (phase σ (c + e * p.1)))
    (hB : ∀ p ∈ HeegaardFloer.strip, R < ((τ : ℤ) : ℝ) * p.2 →
      r.potential p = diagI fun k => σ k * e) : r.HasEnd z τ := by
  have hself : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (l : ℝ → F),
      ConvergesAtEnd (fun p : ℝ × ℝ => l p.1) l τ := fun l n =>
    ⟨1, one_pos, 0, 0, fun p _ _ => by simp [iteratedFDerivWithin_fun_zero]⟩
  have haff : ∀ s, HasDerivAt (fun s : ℝ => c + e * s) e s := fun s => by
    simpa using ((hasDerivAt_id s).const_mul e).const_add c
  refine ⟨fun s => scale (phase σ (c + e * s)), fun s => scale (phase σ (-(c + e * s))),
    fun s _ => ⟨by rw [scale_comp, phase_mul_neg, scale_one],
      by rw [scale_comp, phase_neg_mul, scale_one]⟩, ?_,
    ⟨0, fun p _ _ => by simp [chartAt_self_eq]⟩, ?_, ?_, ?_⟩
  · exact (scale.contDiff.comp ((contDiff_phase σ).comp
      (contDiff_const.add (contDiff_const.mul contDiff_id)))).contDiffOn
  · simpa [chartAt_self_eq] using hm
  · rw [frameInChart_vectorSpace]
    exact convergesAtEnd_congr_tail (hself fun s => scale (phase σ (c + e * s))) (R₀ := R) hf
  · refine convergesAtEnd_congr_tail (hself fun s => (scale (phase σ (-(c + e * s)))).comp
      (derivWithin (fun s => scale (phase σ (c + e * s))) (Icc 0 1) s)) (R₀ := R) fun p hp hR => ?_
    have hd := scale.hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_phase σ _).scomp p.1 (haff p.1))
    rw [hB p hp hR]
    erw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one p.1 hp.1)]
    refine ContinuousLinearMap.ext fun v => funext fun k => ?_
    generalize c + e * p.1 = θ
    have h1 := congrFun (phase_neg_mul σ θ) k
    simp only [Pi.mul_apply, Pi.one_apply] at h1
    simp [diagI]
    linear_combination (-(σ k * e * I * v k)) * h1

/-- A Whitney triangle between parallels of the products of lines that tends to its corners with
all derivatives has the turning frame as a frame over its class. -/
theorem isOverTriangle_turnedRep {a b c x y v : Fin d → ℂ}
    {u : C(Metric.closedBall (0 : ℂ) 1, Fin d → ℂ)}
    (hu : IsWhitneyTriangle (turnedLine σ 0 a) (turnedLine σ (π / 3) b)
      (turnedLine σ (2 * (π / 3)) c) x y v u)
    (hm : ∀ p ∈ FarFloer.ContactIndependence.triangleStrip, m p = diskExtension u (stripPoint p))
    (hsm : ContDiffOn ℝ ∞ m FarFloer.ContactIndependence.triangleStrip)
    (hx : ConvergesAtEnd m (fun _ => x) (-1)) (hv : ConvergesAtEnd m (fun _ => v) 1)
    (hy : ConvergesAtEnd (m ∘ cornerPoint) (fun _ => y) (-1))
    (hedge : ∀ t : ℝ, m (1, t) ∈ turnedLine σ 0 a ∧
      (t < 0 → m (0, t) ∈ turnedLine σ (π / 3) b) ∧
      (0 < t → m (0, t) ∈ turnedLine σ (2 * (π / 3)) c)) :
    IsOverTriangle (turnedRep σ m) (flat d) (Quot.mk _ ⟨u, hu⟩) := by
  obtain ⟨R, hR2, hS, hR⟩ := exists_turnedPotential_static σ
  obtain ⟨R₀, hR₀⟩ := exists_forall_norm_cornerPoint_lt (show (0 : ℝ) < 1 / 8 by norm_num)
  refine ⟨⟨u, hu, rfl, hm⟩, fun p _ => ⟨?_, ?_⟩, ?_, hS.contDiffOn,
    fun t => ⟨?_, fun ht => ?_, fun ht => ?_⟩,
    hasEnd_turned σ (R := R) (c := π / 3) (e := -(π / 3)) hx (fun p _ hp => ?_)
      (fun p hps hp => ?_),
    hasEnd_turned σ (R := R) (c := 2 * (π / 3)) (e := -(2 * (π / 3))) hv
      (fun p _ hp => ?_) (fun p hps hp => ?_),
    hasEnd_turned σ (R := max R R₀) (c := 2 * (π / 3)) (e := -(π / 3)) hy
      (fun q hs hq => ?_) (fun q hs hq => ?_)⟩
  · exact (scale_comp _ _).trans (by rw [phase_mul_neg, scale_one])
  · exact (scale_comp _ _).trans (by rw [phase_neg_mul, scale_one])
  · intro b hb
    rw [Bundle.contMDiffWithinAt_totalSpace]
    refine ⟨((hsm.comp contDiffOn_fst fun a ha => ha.1) b hb).contMDiffWithinAt, ?_⟩
    simp only [trivializationAt_model_space_apply]
    refine contMDiffWithinAt_iff_contDiffWithinAt.2 (ContDiffWithinAt.clm_apply ?_
      contDiffWithinAt_snd)
    exact (scale.contDiff.comp_contDiffOn ((contDiff_phase σ).comp_contDiffOn
      (contDiffOn_turningAngle.comp contDiffOn_fst fun a ha => ha.1))) b hb
  · show scale (phase σ (turningAngle (1, t))) '' _ = _
    rw [turningAngle_one]; exact tangentVectors_turnedLine σ (hedge t).1
  · show scale (phase σ (turningAngle (0, t))) '' _ = _
    rw [turningAngle_zero.1 ht]; exact tangentVectors_turnedLine σ ((hedge t).2.1 ht)
  · show scale (phase σ (turningAngle (0, t))) '' _ = _
    rw [turningAngle_zero.2 ht]; exact tangentVectors_turnedLine σ ((hedge t).2.2 ht)
  · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at hp
    show scale (phase σ (turningAngle p)) = _
    rw [turningAngle_end.1 (by linarith)]
    congr 2; ring
  · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at hp
    exact (hR p.1 hps.1 p.2).1 (by linarith)
  · simp only [Units.val_one, Int.cast_one] at hp
    show scale (phase σ (turningAngle p)) = _
    rw [turningAngle_end.2 (by linarith)]
    congr 2; ring
  · simp only [Units.val_one, Int.cast_one] at hp
    exact (hR p.1 hps.1 p.2).2.1 (by linarith)
  · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at hq
    have hn := hR₀ q (by linarith [le_max_right R R₀])
    show scale (phase σ (turningAngle (cornerPoint q))) = _
    rw [turningAngle, cornerCut_eq_one ((norm_fst_le _).trans hn.le) ((norm_snd_le _).trans hn.le),
      cornerCoordinate_cornerPoint (by linarith [le_max_left R R₀]) hs.1]
    congr 2; ring
  · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at hq
    show (scaleBy _ (frameStructure (turnedRep σ m) (flat d) (cornerPoint q))).comp
      (turnedPotential σ (cornerPoint q)) = _
    rw [frameStructure_turnedRep]
    exact (hR q.1 hs.1 q.2).2.2 (by linarith [le_max_left R R₀])

/-! ### The linearised equation -/

/-- On a vector space a family of structures read in a chart is the family. -/
theorem familyInChart_vectorSpace (K : ℂ → (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (z w : Fin d → ℂ) (q : ℂ) :
    familyInChart 𝓘(ℝ, Fin d → ℂ) (X := Fin d → ℂ) K z (q, w) = K q w := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp [familyInChart, pathInChart, chartAt_self_eq]
  rfl

/-- On a vector space a family is smooth when it is a smooth function. -/
theorem isSmoothTriangleFamily_vectorSpace
    {K : ℂ → (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hK : ContDiff ℝ ∞ fun p : ℂ × (Fin d → ℂ) => K p.1 p.2) :
    Signs.IsSmoothTriangleFamily (X := Fin d → ℂ) K := by
  intro b hb
  rw [Bundle.contMDiffWithinAt_totalSpace]
  have h1 : ContMDiffWithinAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin d → ℂ).tangent) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun p : ℂ × TangentBundle 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ) => p.2.1)
      (puncturedTriangle ×ˢ Set.univ) b :=
    ((Bundle.contMDiff_proj _).comp contMDiff_snd).contMDiffAt.contMDiffWithinAt
  refine ⟨h1, ?_⟩
  simp only [trivializationAt_model_space_apply]
  have h2 : ContMDiffWithinAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin d → ℂ).tangent) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun p : ℂ × TangentBundle 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ) => (p.2.2 : Fin d → ℂ))
      (puncturedTriangle ×ˢ Set.univ) b :=
    ((contMDiff_snd_tangentBundle_modelSpace (Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)).comp
      contMDiff_snd).contMDiffAt.contMDiffWithinAt
  have h3 : ContMDiffWithinAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin d → ℂ).tangent) 𝓘(ℝ, ℂ) ∞
      (fun p : ℂ × TangentBundle 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ) => p.1)
      (puncturedTriangle ×ˢ Set.univ) b := contMDiff_fst.contMDiffAt.contMDiffWithinAt
  have h4 := (hK.contMDiff.contMDiffAt (x := (b.1, b.2.1))).comp_contMDiffWithinAt b
    (h3.prodMk_space h1)
  exact h4.clm_apply h2

/-- On a vector space the operator of a representative is the linearised equation exactly when,
read in the frame, it carries the field `ν` along the map `u` to the multiple by the weight of
`∂ν/∂s + K ∂ν/∂t + (D_ν K) ∂u/∂t`. -/
theorem isTriangleLinearization_vectorSpace_iff (r : StripRep d (Fin d → ℂ))
    (K : ℂ → (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    IsTriangleLinearization (X := Fin d → ℂ) r K ↔
      ∀ ξ ∈ triangleSections d, ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
        r.frame p (triangleOperator (X := Fin d → ℂ) r K ξ p) = triangleWeight p •
          (fderiv ℝ (fun q => r.frame q (ξ q)) p (1, 0) +
            K (stripPoint p) (r.map p) (fderiv ℝ (fun q => r.frame q (ξ q)) p (0, 1)) +
            fderiv ℝ (K (stripPoint p)) (r.map p) (r.frame p (ξ p)) (fderiv ℝ r.map p (0, 1))) := by
  refine forall₂_congr fun ξ _ => forall₂_congr fun p _ => ?_
  rw [frameInChart_vectorSpace]
  have h1 : (fun e => familyInChart 𝓘(ℝ, Fin d → ℂ) (X := Fin d → ℂ) K (r.map p)
      (stripPoint p, e)) = K (stripPoint p) := funext fun e => familyInChart_vectorSpace K _ e _
  have h2 : (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map q)) = r.map := by
    funext q
    simp [chartAt_self_eq]
  have h3 : extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map p) = r.map p := congrFun h2 p
  rw [h2, h3]
  erw [h1]
  rfl

/-- The derivative of a section read in the standard frame. -/
theorem fderiv_phase_section {ξ : ℝ × ℝ → Fin d → ℂ} {p : ℝ × ℝ} (hξ : DifferentiableAt ℝ ξ p)
    (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ univ) (w : ℝ × ℝ) :
    DifferentiableAt ℝ (fun q => scale (phase σ (turningAngle q)) (ξ q)) p ∧
    fderiv ℝ (fun q => scale (phase σ (turningAngle q)) (ξ q)) p w =
      scale (phase σ (turningAngle p)) (fderiv ℝ ξ p w + fun k =>
        (fderivWithin ℝ turningAngle HeegaardFloer.strip p w : ℝ) * (σ k * I) * ξ p k) := by
  have hn : HeegaardFloer.strip ∈ 𝓝 p := Filter.mem_of_superset
    ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp) fun q hq => ⟨Ioo_subset_Icc_self hq.1, hq.2⟩
  have hm : p ∈ FarFloer.ContactIndependence.triangleStrip :=
    ⟨⟨Ioo_subset_Icc_self hp.1, hp.2⟩, fun h => by
      rw [mem_singleton_iff.1 h] at hp; exact lt_irrefl (0 : ℝ) hp.1.1⟩
  have ht := (differentiableWithinAt_turningAngle hm).differentiableAt hn
  have h1 := scale.hasFDerivAt.comp p
    ((hasDerivAt_phase σ (turningAngle p)).hasFDerivAt.comp p ht.hasFDerivAt)
  have h := h1.clm_apply hξ.hasFDerivAt
  refine ⟨h.differentiableAt, ?_⟩
  rw [fderivWithin_of_mem_nhds hn]
  erw [h.fderiv]
  funext k
  simp
  ring

/-- The frame is one in which the operator is the linearised equation. -/
theorem isTriangleLinearization_turnedRep :
    IsTriangleLinearization (turnedRep σ m) (flat d) := by
  refine (isTriangleLinearization_vectorSpace_iff (turnedRep σ m) fun _ _ => Gauge.mulI d).2
    fun ξ hξ p hp => ?_
  obtain ⟨hm, hn, hd⟩ := differentiableAt_section hξ hp
  rw [show fderiv ℝ (fun _ : Fin d → ℂ => Gauge.mulI d) = 0 from fderiv_const _]
  have e := congrFun (triangleOperator_turnedRep σ m) ξ
  erw [e]
  simp only [Signs.triangleModelOperator, if_pos hm, fderivWithin_of_mem_nhds hn]
  show scale (phase σ (turningAngle p)) _ = triangleWeight p •
    (fderiv ℝ (fun q => scale (phase σ (turningAngle q)) (ξ q)) p (1, 0) +
      Gauge.mulI d (fderiv ℝ (fun q => scale (phase σ (turningAngle q)) (ξ q)) p (0, 1)) + 0)
  rw [(fderiv_phase_section σ hd hp _).2, (fderiv_phase_section σ hd hp _).2]
  funext k
  simp [turnedPotential, turningRate]
  linear_combination (-(triangleWeight p * phase σ (turningAngle p) k *
    (fderivWithin ℝ turningAngle HeegaardFloer.strip p (0, 1) : ℝ) * σ k * ξ p k)) * I_mul_I

/-! ### The kernel -/

/-- A function that is holomorphic in the strip, continuous and real on the edges and tends to zero
at the ends vanishes. -/
theorem eq_zero_of_real_edges {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g (Ioo 0 1 ×ℂ univ))
    (hc : ContinuousOn g (Icc 0 1 ×ℂ univ))
    (hedge : ∀ t : ℝ, (g ⟨0, t⟩).im = 0 ∧ (g ⟨1, t⟩).im = 0)
    (hfar : ∀ ε > 0, ∃ R : ℝ, ∀ z : ℂ, z.re ∈ Icc (0 : ℝ) 1 → R ≤ |z.im| → ‖g z‖ ≤ ε) :
    ∀ z ∈ Ioo 0 1 ×ℂ univ, g z = 0 := by
  set U : Set ℂ := Ioo 0 1 ×ℂ univ
  have hUopen : IsOpen U := isOpen_Ioo.reProdIm isOpen_univ
  have him : ∀ z ∈ U, (g z).im = 0 := by
    intro z hz
    refine abs_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (abs_nonneg _))
    rw [zero_add]
    obtain ⟨R, hR⟩ := hfar ε hε
    set T := max R (|z.im| + 1)
    have hT0 : 0 < T := lt_of_lt_of_le (by positivity) (le_max_right _ _)
    refine abs_im_le_of_frontier (U := Ioo 0 1 ×ℂ Ioo (-T) T)
      ((Metric.isBounded_Ioo _ _).reProdIm (Metric.isBounded_Ioo _ _))
      ⟨hd.mono fun w hw => ⟨hw.1, trivial⟩, hc.mono ?_⟩ (fun w hw => ?_)
      ⟨hz.1, abs_lt.1 (lt_of_lt_of_le (lt_add_one _) (le_max_right _ _))⟩
    · rw [closure_reProdIm, closure_Ioo zero_ne_one]
      exact fun w hw => ⟨hw.1, trivial⟩
    · rw [frontier_reProdIm, closure_Ioo zero_ne_one, closure_Ioo (by linarith),
        frontier_Ioo zero_lt_one, frontier_Ioo (by linarith)] at hw
      rcases hw with ⟨h1, h2⟩ | ⟨h1, -⟩
      · refine (abs_im_le_norm _).trans (hR w h1 ?_)
        rcases h2 with h | h <;> rw [show w.im = _ from h] <;>
          simp only [abs_neg, abs_of_pos hT0] <;> exact le_max_left _ _
      · have e : w = ⟨w.re, w.im⟩ := rfl
        rcases h1 with h | h <;> rw [e, show w.re = _ from h]
        · simp [(hedge w.im).1, hε.le]
        · simp [(hedge w.im).2, hε.le]
  obtain ⟨c, hc'⟩ := eqOn_const_of_im_eq_zero hUopen
    (show Convex ℝ U from ((convex_Ioo 0 1).linear_preimage reLm).inter
      (convex_univ.linear_preimage imLm)).isPreconnected hd him
  have hc0 : c = 0 := norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨R, hR⟩ := hfar ε hε
    rw [zero_add, ← hc' ⟨1 / 2, R⟩ ⟨⟨by norm_num, by norm_num⟩, trivial⟩]
    exact hR ⟨1 / 2, R⟩ ⟨by norm_num, by norm_num⟩ (le_abs_self R))
  exact fun z hz => (hc' z hz).trans hc0

/-- A section is small near the middle corner. -/
theorem exists_norm_section_le {ξ : ℝ × ℝ → Fin d → ℂ} (hξ : ξ ∈ triangleTargets d) {ε : ℝ}
    (hε : 0 < ε) : ∃ η > 0, ∀ p ∈ FarFloer.ContactIndependence.triangleStrip, ‖p‖ < η →
      ‖ξ p‖ ≤ ε := by
  obtain ⟨δ, hδ, C, R₁, hC⟩ := hξ.2.2.2.2 0
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.1 ((((Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul |C|).eventually
      (ge_mem_nhds (by simpa using hε) : Iic ε ∈ 𝓝 (|C| * 0))))
  obtain ⟨η, hη, hη2, hηp⟩ := Signs.exists_cornerCoordinate_lt (max (max R₁ R₂) 1)
  refine ⟨η, hη, fun p hp hn => ?_⟩
  have hq := hηp p hp hn
  have hs : p.1 < 1 / 2 := ((le_abs_self _).trans_lt ((norm_fst_le p).trans_lt hn)).trans hη2
  have hqm := Signs.cornerCoordinate_mem hp hs
  have := hC (cornerCoordinate p) hqm.1 (by
    simp; linarith [le_max_left (max R₁ R₂) 1, le_max_left R₁ R₂])
  rw [norm_iteratedFDerivWithin_zero, Function.comp,
    Signs.cornerPoint_cornerCoordinate hp hs, sub_zero] at this
  refine this.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_nonneg _)).trans ?_)
  refine le_trans ?_ (hR₂ |(cornerCoordinate p).2| ?_)
  · simp
  · rw [abs_of_neg (by linarith [le_max_right (max R₁ R₂) 1])]
    linarith [le_max_left (max R₁ R₂) 1, le_max_right R₁ R₂]

/-- A section is small at the two ends. -/
theorem exists_norm_section_le_end {ξ : ℝ × ℝ → Fin d → ℂ} (hξ : ξ ∈ triangleTargets d) {ε : ℝ}
    (hε : 0 < ε) : ∃ R : ℝ, ∀ p ∈ HeegaardFloer.strip, R ≤ |p.2| → ‖ξ p‖ ≤ ε := by
  obtain ⟨R, -, hR⟩ := Signs.exists_forall_norm_sub_le hξ.2.2.1 hε
  obtain ⟨R', -, hR'⟩ := Signs.exists_forall_norm_sub_le hξ.2.2.2.1 hε
  refine ⟨max R R', fun p hp hpR => ?_⟩
  rcases le_abs'.1 hpR with h | h
  · simpa using hR p hp (by simp; linarith [le_max_left R R'])
  · simpa using hR' p hp (by simp; linarith [le_max_right R R'])

variable {σ}

/-- The cubes of the unit numbers at the angles of the lines are real. -/
theorem im_phase_pow_three (hσ : ∀ k, σ k = 1 ∨ σ k = -1) {φ : ℝ}
    (hφ : φ = 0 ∨ φ = π / 3 ∨ φ = 2 * (π / 3)) {k : Fin d} : (phase σ φ k ^ 3).im = 0 := by
  have h := exp_three_edge _ hφ
  rcases hσ k with h' | h'
  · simpa [phase, h'] using h
  · have e : phase σ φ k = starRingEnd ℂ (exp (φ * I)) := by
      rw [← exp_conj]
      simp [phase, h']
    rw [e, ← map_pow, conj_im, h, neg_zero]

/-- **The linearised operator has no kernel.** -/
theorem eq_zero_of_operator_eq_zero (hσ : ∀ k, σ k = 1 ∨ σ k = -1) {ξ : ℝ × ℝ → Fin d → ℂ}
    (hξ : ξ ∈ triangleSections d)
    (h0 : Signs.triangleModelOperator (turnedPotential σ) ξ = 0) : ξ = 0 := by
  have hξ0 : ξ 0 = 0 := hξ.1.1 0 fun h => h.2 rfl
  have hunit : ∀ θ k, ‖phase σ θ k‖ = 1 := fun θ k => norm_exp_ofReal_mul_I _
  have hpow : ∀ ε : ℝ, 0 < ε → ∀ a : ℂ, ‖a‖ ≤ min ε 1 → ‖a ^ 3‖ ≤ ε := fun ε hε a ha => by
    rw [norm_pow]
    calc ‖a‖ ^ 3 ≤ ‖a‖ ^ 1 :=
          pow_le_pow_of_le_one (norm_nonneg _) (ha.trans (min_le_right _ _)) (by norm_num)
      _ ≤ ε := by rw [pow_one]; exact ha.trans (min_le_left _ _)
  have key : ∀ k, ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ξ p k = 0 := by
    intro k
    set F : ℝ × ℝ → ℂ := fun p => phase σ (turningAngle p) k * ξ p k with hF
    have hFn : ∀ p, ‖F p‖ ≤ ‖ξ p‖ := fun p => by
      rw [hF, norm_mul, hunit, one_mul]
      exact norm_le_pi_norm (ξ p) k
    have hcont : ContinuousOn (fun p => F p ^ 3) HeegaardFloer.strip := by
      intro p hp
      by_cases h : p = 0
      · subst h
        refine Metric.continuousWithinAt_iff.2 fun ε hε => ?_
        obtain ⟨η, hη, hηp⟩ := exists_norm_section_le hξ.1 (show 0 < min (ε / 2) 1 by positivity)
        refine ⟨η, hη, fun q hq hqd => ?_⟩
        rw [show F 0 = 0 by simp [hF, hξ0], zero_pow three_ne_zero, dist_zero_right]
        rw [dist_zero_right] at hqd
        rcases eq_or_ne q 0 with rfl | hq0
        · simp [hF, hξ0, hε]
        · exact (hpow _ (half_pos hε) _ ((hFn q).trans (hηp q ⟨hq, hq0⟩ hqd))).trans_lt
            (half_lt_self hε)
      · have hm : p ∈ FarFloer.ContactIndependence.triangleStrip := ⟨hp, h⟩
        have hw : ContinuousWithinAt (fun p => F p ^ 3)
            FarFloer.ContactIndependence.triangleStrip p :=
          ((((continuous_apply k).comp
            (contDiff_phase σ).continuous).continuousAt.comp_continuousWithinAt
              (contDiffOn_turningAngle.continuousOn p hm))).mul
              ((continuous_apply k).continuousAt.comp_continuousWithinAt
                (hξ.1.2.1.continuousOn p hm)) |>.pow 3
        exact hw.mono_of_mem_nhdsWithin (triangleStrip_mem_nhdsWithin hm)
    have hz := eq_zero_of_real_edges (g := fun z => F (equivRealProd z) ^ 3) ?_
      (hcont.comp equivRealProdCLM.continuous.continuousOn fun z hz => ⟨hz.1, trivial⟩) ?_ ?_
    · intro p hp
      have e := hz (equivRealProd.symm p) ⟨by simpa using hp.1, trivial⟩
      rw [Equiv.apply_symm_apply] at e
      exact (mul_eq_zero.1 (pow_eq_zero_iff three_ne_zero |>.1 e)).resolve_left (exp_ne_zero _)
    · intro z hz
      set p := equivRealProd z with hp
      have hpI : p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := ⟨hz.1, trivial⟩
      obtain ⟨hm, hn, hd⟩ := differentiableAt_section hξ hpI
      have e1 := fderiv_phase_section σ hd hpI (1, 0)
      have e2 := (fderiv_phase_section σ hd hpI (0, 1)).2
      set D := fderiv ℝ (fun q => scale (phase σ (turningAngle q)) (ξ q)) p
      have heq := congrFun h0 p
      unfold Signs.triangleModelOperator at heq
      rw [if_pos hm] at heq
      replace heq := congrFun heq k
      rw [fderivWithin_of_mem_nhds hn] at heq
      simp only [turnedPotential, turningRate, Pi.zero_apply, Pi.smul_apply, Pi.add_apply,
        Gauge.mulI_apply, scale_apply, smul_eq_mul] at heq
      rw [smul_eq_zero_iff_right (Signs.triangleWeight_pos hm.2).ne'] at heq
      have hcr : D (0, 1) k = I * D (1, 0) k := by
        rw [e1.2, e2]
        simp only [scale_apply, Pi.add_apply]
        linear_combination (-I * phase σ (turningAngle p) k) * heq +
          (phase σ (turningAngle p) k * fderiv ℝ ξ p (0, 1) k) * I_mul_I
      have hFd := (hasFDerivAt_pi'.1 e1.1.hasFDerivAt k).comp z
        equivRealProdCLM.toContinuousLinearMap.hasFDerivAt
      have hL : ((ContinuousLinearMap.id ℂ ℂ).smulRight (D (1, 0) k)).restrictScalars ℝ =
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℂ) k).comp D).comp
            equivRealProdCLM.toContinuousLinearMap := by
        refine ContinuousLinearMap.ext fun w => ?_
        show w • D (1, 0) k = D (w.re, w.im) k
        rw [show ((w.re, w.im) : ℝ × ℝ) = w.re • (1, 0) + w.im • (0, 1) by simp, map_add, map_smul,
          map_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hcr, real_smul, real_smul,
          smul_eq_mul]
        linear_combination (-D (1, 0) k) * (re_add_im w)
      exact ((hasFDerivAt_of_restrictScalars ℝ hFd hL).differentiableAt.pow 3
        ).differentiableWithinAt
    · intro t
      have hedge : ∀ s : ℝ, (ξ (s, t) k).im = 0 → (ξ (s, t) k ≠ 0 →
          turningAngle (s, t) = 0 ∨ turningAngle (s, t) = π / 3 ∨
            turningAngle (s, t) = 2 * (π / 3)) → (F (s, t) ^ 3).im = 0 := by
        intro s hr hθ
        rcases eq_or_ne (ξ (s, t) k) 0 with e | e
        · simp [hF, e]
        · rw [hF, mul_pow, mul_im, im_phase_pow_three hσ (hθ e), zero_mul, add_zero,
            show ξ (s, t) k = ((ξ (s, t) k).re : ℂ) from Complex.ext rfl (by simp [hr]),
            ← ofReal_pow, ofReal_im, mul_zero]
      refine ⟨hedge 0 ((hξ.2 t).1 k) fun e => ?_, hedge 1 ((hξ.2 t).2 k) fun _ =>
        Or.inl (turningAngle_one t)⟩
      rcases lt_trichotomy t 0 with h | h | h
      · exact Or.inr (Or.inl (turningAngle_zero.1 h))
      · exact absurd (by rw [h]; exact congrFun hξ0 k) e
      · exact Or.inr (Or.inr (turningAngle_zero.2 h))
    · intro ε hε
      obtain ⟨R, hR⟩ := exists_norm_section_le_end hξ.1 (show 0 < min ε 1 by positivity)
      exact ⟨R, fun z hz hzR => hpow ε hε _ ((hFn _).trans (hR _ ⟨hz, trivial⟩ hzR))⟩
  funext p
  by_cases hp : p ∈ FarFloer.ContactIndependence.triangleStrip
  · have : (𝓝[Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∩ {0}ᶜ] p).NeBot := by
      refine mem_closure_iff_nhdsWithin_neBot.1 ?_
      have hcl : p ∈ closure (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := by
        rw [closure_prod_eq, closure_Ioo zero_ne_one, closure_univ]
        exact ⟨hp.1.1, trivial⟩
      rw [inter_comm]
      exact isOpen_compl_singleton.inter_closure ⟨hp.2, hcl⟩
    exact tendsto_nhds_unique ((hξ.1.2.1.continuousOn p hp).mono fun q (hq : q ∈ Ioo (0 : ℝ) 1 ×ˢ
      (univ : Set ℝ) ∩ {0}ᶜ) =>
        ⟨⟨Ioo_subset_Icc_self hq.1.1, trivial⟩, hq.2⟩)
      ((tendsto_const_nhds (x := (0 : Fin d → ℂ))).congr'
        (eventually_of_mem self_mem_nhdsWithin fun q hq => funext fun k => (key k q hq.1).symm))
  · exact hξ.1.1 p hp

/-! ### The index -/

open FarFloer.Signs (triangleSectionSubmodule triangleTargetSubmodule)

theorem isGeneric_sign (hσ : ∀ k, σ k = 1 ∨ σ k = -1) {e : ℝ}
    (he : FloerAnalysis.Orientation.IsGeneric (d := 1) fun _ => e) :
    FloerAnalysis.Orientation.IsGeneric fun k => σ k * e := fun k n h => by
  change σ k * e = n * π at h
  rcases hσ k with h' | h' <;> rw [h'] at h
  · exact he 0 n (by simpa using h)
  · exact he 0 (-n) (by push_cast; linarith)

/-- **The codimension of the range.**  The operator is injective, and the codimension of its range
is the number of the negative signs. -/
theorem exists_operator_codimension (hσ : ∀ k, σ k = 1 ∨ σ k = -1) (m : ℝ × ℝ → Fin d → ℂ) :
    ∃ A : triangleSectionSubmodule d →ₗ[ℝ] triangleTargetSubmodule d,
      (∀ ξ, (A ξ : ℝ × ℝ → Fin d → ℂ) = triangleOperator (turnedRep σ m) (flat d) ξ) ∧
      Function.Injective A ∧ FiniteDimensional ℝ (triangleTargetSubmodule d ⧸ A.range) ∧
      Module.finrank ℝ (triangleTargetSubmodule d ⧸ A.range) =
        (Finset.univ.filter fun k => σ k = -1).card := by
  obtain ⟨-, -, hS, -⟩ := exists_turnedPotential_static σ
  have ga := isGeneric_sign hσ isGeneric_first
  have gc := isGeneric_sign hσ isGeneric_last
  have hR := Signs.realises_triangleModelMap ga ga gc hS
  have hF := Signs.isFredholm_triangleModelMap hS ga ga gc
  obtain ⟨f, hf⟩ := Signs.exists_isTriangleFraming ga ga gc hS
  have e := (Signs.triangleSpaces d).index_eq_of_isFraming hR hF hf
  have hop := triangleOperator_turnedRep σ m
  have hmaps : ∀ ξ ∈ triangleSectionSubmodule d, triangleOperator (turnedRep σ m) (flat d) ξ ∈
      triangleTargetSubmodule d := fun ξ hξ => hop ▸ hR.mapsTo ⟨ξ, hξ⟩
  have hf' : f.IsFraming (triangleOperator (turnedRep σ m) (flat d)) (triangleSections d)
      (triangleTargets d) (triangleForms d) := by rw [hop]; exact hf
  obtain ⟨-, hcoker, hD⟩ := FarTopology.InstantonClosed.Cylinder.index_eq_of_isFraming
    (Signs.isLinearMap_triangleOperator (turnedRep σ m) (flat d)) hmaps hf'
  set A := FarTopology.InstantonClosed.Cylinder.restrictMap
    (Signs.isLinearMap_triangleOperator (turnedRep σ m) (flat d)) hmaps
  have hinj : Function.Injective A := (injective_iff_map_eq_zero A).2 fun ξ hξ =>
    Subtype.ext (eq_zero_of_operator_eq_zero hσ ξ.2 (by
      rw [← hop]
      exact congrArg Subtype.val hξ))
  refine ⟨A, fun _ => rfl, hinj, hcoker, ?_⟩
  rw [LinearMap.index, LinearMap.ker_eq_bot.2 hinj, finrank_bot, ← e,
    Signs.index_triangleModelMap ga ga gc hS] at hD
  have hπ : ∀ e : ℝ, e * π / π = e := fun e => mul_div_cancel_right₀ e Real.pi_ne_zero
  have hk : ∀ k, ⌊σ k * -(2 * (π / 3)) / π⌋ - ⌊σ k * -(π / 3) / π⌋ - ⌊σ k * -(π / 3) / π⌋ - 1 =
      if σ k = -1 then -1 else 0 := fun k => by
    rw [show σ k * -(2 * (π / 3)) = σ k * -(2 / 3) * π by ring,
      show σ k * -(π / 3) = σ k * -(1 / 3) * π by ring, hπ, hπ]
    rcases hσ k with h | h <;> rw [h]
    · rw [show ⌊(1 : ℝ) * -(2 / 3)⌋ = -1 by norm_num [Int.floor_eq_iff],
        show ⌊(1 : ℝ) * -(1 / 3)⌋ = -1 by norm_num [Int.floor_eq_iff]]
      norm_num
    · rw [show ⌊(-1 : ℝ) * -(2 / 3)⌋ = 0 by norm_num [Int.floor_eq_iff],
        show ⌊(-1 : ℝ) * -(1 / 3)⌋ = 0 by norm_num [Int.floor_eq_iff]]
      norm_num
  have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin d)) = Finset.univ)
    fun k _ => hk k
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hsum
  rw [hsum, Finset.sum_ite] at hD
  simp at hD
  exact_mod_cast hD

/-- In every frame along a triangle that tends to its corners with all derivatives the linearised
operator is onto exactly when no sign is negative. -/
theorem surjOn_operator_iff (hσ : ∀ k, σ k = 1 ∨ σ k = -1) {a b c x y v : Fin d → ℂ}
    {ψ : TriangleClass (turnedLine σ 0 a) (turnedLine σ (π / 3) b) (turnedLine σ (2 * (π / 3)) c)
      x y v} {m : ℝ × ℝ → Fin d → ℂ} (hm : IsOverTriangle (turnedRep σ m) (flat d) ψ)
    {r : StripRep d (Fin d → ℂ)} (hr : IsOverTriangle r (flat d) ψ)
    (hrm : ∀ p ∈ FarFloer.ContactIndependence.triangleStrip, r.map p = m p)
    (hl : IsTriangleLinearization r (flat d)) :
    SurjOn (triangleOperator r (flat d)) (triangleSections d) (triangleTargets d) ↔
      ∀ k, σ k = 1 := by
  have hK : Signs.IsSmoothTriangleFamily (flat d) :=
    isSmoothTriangleFamily_vectorSpace (K := fun _ _ => Gauge.mulI d) contDiff_const
  have h0 := isTriangleLinearization_turnedRep σ m
  obtain ⟨A, hA, -, hfin, hcard⟩ := exists_operator_codimension hσ m
  have h1 : SurjOn (triangleOperator (turnedRep σ m) (flat d)) (triangleSections d)
      (triangleTargets d) ↔ A.range = ⊤ := by
    rw [LinearMap.range_eq_top]
    refine ⟨fun h f => ?_, fun h f hf => ?_⟩
    · obtain ⟨ξ, hξ, e⟩ := h f.2
      exact ⟨⟨ξ, hξ⟩, Subtype.ext ((hA ⟨ξ, hξ⟩).trans e)⟩
    · obtain ⟨ξ, e⟩ := h ⟨f, hf⟩
      exact ⟨ξ, ξ.2, (hA ξ).symm.trans (congrArg Subtype.val e)⟩
  refine Iff.trans ⟨surjOn_of_map_eq hK hr hm (fun p hp => (hrm p hp).symm) hl h0,
    surjOn_of_map_eq hK hm hr hrm h0 hl⟩ ?_
  rw [h1, ← Submodule.Quotient.subsingleton_iff, ← Module.finrank_zero_iff (R := ℝ), hcard,
    Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  refine forall_congr' fun k => ⟨fun h => (hσ k).resolve_right (h (Finset.mem_univ k)),
    fun h _ => by rw [h]; norm_num⟩

/-! ### Triangles between lines through the origin -/

/-- The constant triangle at the origin has the turning frame. -/
theorem exists_isOverTriangle_zero (σ : Fin d → ℝ) :
    ∃ ψ : TriangleClass (turnedLine σ 0 0) (turnedLine σ (π / 3) 0) (turnedLine σ (2 * (π / 3)) 0)
      (0 : Fin d → ℂ) 0 0,
      ContinuousMap.const _ 0 ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) (flat d) ψ ∧
      IsOverTriangle (turnedRep σ fun _ => 0) (flat d) ψ := by
  have h0 : ∀ φ : ℝ, (0 : Fin d → ℂ) ∈ turnedLine σ φ 0 := fun φ k => by simp
  have hconv : ∀ τ : ℤˣ, ConvergesAtEnd (fun _ : ℝ × ℝ => (0 : Fin d → ℂ)) (fun _ => 0) τ :=
    fun τ n => ⟨1, one_pos, 0, 0, fun p _ _ => by simp [iteratedFDerivWithin_fun_zero]⟩
  have hW : IsWhitneyTriangle (turnedLine σ 0 0) (turnedLine σ (π / 3) 0)
      (turnedLine σ (2 * (π / 3)) 0) (0 : Fin d → ℂ) 0 0 (ContinuousMap.const _ 0) :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => h0 _, fun _ _ _ _ => h0 _,
      fun _ _ _ _ => h0 _⟩
  have hc : diskExtension (ContinuousMap.const (Metric.closedBall (0 : ℂ) 1) (0 : Fin d → ℂ)) =
      fun _ => 0 := funext fun z => by unfold diskExtension; split_ifs <;> rfl
  refine ⟨Quot.mk _ ⟨_, hW⟩, ⟨hW, rfl, by rw [hc]; exact contMDiffOn_const, fun z _ => ?_⟩,
    isOverTriangle_turnedRep σ (fun _ => 0) hW (fun p _ => by rw [hc]) contDiffOn_const (hconv _)
      (hconv _) (hconv _) fun t => ⟨h0 _, fun _ => h0 _, fun _ => h0 _⟩⟩
  rw [hc, mfderiv_const]
  exact (map_zero _).symm

/-- The only point that lies on the first two products of lines through the origin is the origin. -/
theorem eq_zero_of_mem_turnedLine (hσ : ∀ k, σ k = 1 ∨ σ k = -1) {x : Fin d → ℂ}
    (h0 : x ∈ turnedLine σ 0 0) (h1 : x ∈ turnedLine σ (π / 3) 0) : x = 0 := by
  funext k
  have e0 := h0 k
  have e1 := h1 k
  simp only [phase, Pi.zero_apply, sub_zero, neg_zero, mul_zero, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, one_mul] at e0 e1
  have hx : x k = ((x k).re : ℂ) := Complex.ext rfl (by simp [e0])
  rw [hx, Complex.im_mul_ofReal, Complex.exp_ofReal_mul_I_im] at e1
  have hs : Real.sin (σ k * -(π / 3)) ≠ 0 := by
    rcases hσ k with h | h <;> rw [h] <;> simp [Real.sin_pi_div_three]
  rw [hx, (mul_eq_zero.1 e1).resolve_left hs]
  simp

/-- The holomorphic triangles between products of lines through the origin are constant. -/
theorem eq_const_of_mem_triangleModuli (hσ : ∀ k, σ k = 1 ∨ σ k = -1) {x y v : Fin d → ℂ}
    {ψ : TriangleClass (turnedLine σ 0 0) (turnedLine σ (π / 3) 0) (turnedLine σ (2 * (π / 3)) 0)
      x y v} {u : C(Metric.closedBall (0 : ℂ) 1, Fin d → ℂ)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) (flat d) ψ) :
    x = 0 ∧ u = ContinuousMap.const _ 0 := by
  obtain ⟨hW, -, hs, hcr⟩ := hu
  obtain ⟨hx, -⟩ := hW.vertices_mem_inter
  have hx0 := eq_zero_of_mem_turnedLine hσ hx.1 hx.2
  refine ⟨hx0, ContinuousMap.ext fun z => funext fun k => ?_⟩
  set f : ℂ → ℂ := fun z => diskExtension u z k ^ 3
  have hval : ∀ z : Metric.closedBall (0 : ℂ) 1, f z = u z k ^ 3 := fun z => by
    simp only [f, diskExtension, dif_pos z.2, Subtype.coe_eta]
  have hd : DifferentiableOn ℂ f (Metric.ball 0 1) := by
    have hs' := contMDiffOn_iff_contDiffOn.1 hs
    refine (contDiffOn_and_fderiv_I_iff.1 ⟨contDiffOn_pi.1 hs' k, fun z hz => ?_⟩).pow 3
    have hD := hasFDerivAt_pi'.1 ((hs'.differentiableOn (by simp)).differentiableAt
      (Metric.isOpen_ball.mem_nhds hz)).hasFDerivAt k
    have h := congrFun (hcr z hz) k
    rw [mfderiv_eq_fderiv] at h
    rw [hD.fderiv]
    exact h
  have hc : ContinuousOn f (Metric.closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (((continuous_apply k).comp u.continuous).pow 3).congr fun z => (hval z).symm
  have hline : ∀ (φ : ℝ), φ = 0 ∨ φ = π / 3 ∨ φ = 2 * (π / 3) → ∀ w ∈ turnedLine σ φ 0,
      (w k ^ 3).im = 0 := fun φ hφ w hw => by
    obtain ⟨r, hr, rfl⟩ := (mem_turnedLine_iff σ).1 hw
    rw [zero_add, scale_apply, mul_pow, Complex.mul_im, im_phase_pow_three hσ hφ,
      show r k = ((r k).re : ℂ) from Complex.ext rfl (by simp [hr k]), ← Complex.ofReal_pow,
      Complex.ofReal_im, mul_zero, zero_mul, add_zero]
  have hconst := eqOn_const_of_im_eq_zero_of_norm_eq_one hc hd fun z hz => by
    have hb : z ∈ Metric.closedBall (0 : ℂ) 1 := by simp [hz]
    rw [hval ⟨z, hb⟩]
    rcases le_total 0 z.re with h | h
    · exact hline 0 (by simp) _ (hW.2.2.2.1 ⟨z, hb⟩ hz h)
    rcases le_total z.im 0 with h' | h'
    · exact hline (π / 3) (by simp) _ (hW.2.2.2.2.1 ⟨z, hb⟩ hz h h')
    · exact hline (2 * (π / 3)) (by simp) _ (hW.2.2.2.2.2 ⟨z, hb⟩ hz h h')
  have hI : (-Complex.I) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  have h0 : f (-Complex.I) = 0 := by
    rw [hval ⟨_, hI⟩, hW.1 ⟨_, hI⟩ rfl, hx0]
    simp
  have := hval z
  rw [hconst z z.2, ← hconst _ hI, h0] at this
  exact (pow_eq_zero_iff three_ne_zero).1 this.symm

theorem sub_mem_turnedLine {φ : ℝ} {a w w' : Fin d → ℂ} (hw : w ∈ turnedLine σ φ a)
    (hw' : w' ∈ turnedLine σ φ a) : w - w' ∈ turnedLine σ φ 0 := fun k => by
  have e : phase σ (-φ) k * ((w - w') k - (0 : Fin d → ℂ) k) =
      phase σ (-φ) k * (w k - a k) - phase σ (-φ) k * (w' k - a k) := by
    simp
    ring
  rw [e, sub_im, hw k, hw' k, sub_zero]

/-- There is at most one holomorphic triangle between three products of lines. -/
theorem eq_of_mem_triangleModuli (hσ : ∀ k, σ k = 1 ∨ σ k = -1) {a b c x y v x' y' v' : Fin d → ℂ}
    {ψ : TriangleClass (turnedLine σ 0 a) (turnedLine σ (π / 3) b) (turnedLine σ (2 * (π / 3)) c)
      x y v}
    {ψ' : TriangleClass (turnedLine σ 0 a) (turnedLine σ (π / 3) b) (turnedLine σ (2 * (π / 3)) c)
      x' y' v'} {u u' : C(Metric.closedBall (0 : ℂ) 1, Fin d → ℂ)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) (flat d) ψ)
    (hu' : u' ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) (flat d) ψ') : u = u' := by
  obtain ⟨hW, -, hs, hcr⟩ := hu
  obtain ⟨hW', -, hs', hcr'⟩ := hu'
  have hw : IsWhitneyTriangle (turnedLine σ 0 0) (turnedLine σ (π / 3) 0)
      (turnedLine σ (2 * (π / 3)) 0) (x - x') (y - y') (v - v') (u - u') :=
    ⟨fun z hz => by simp [hW.1 z hz, hW'.1 z hz], fun z hz => by simp [hW.2.1 z hz, hW'.2.1 z hz],
      fun z hz => by simp [hW.2.2.1 z hz, hW'.2.2.1 z hz],
      fun z hz h => sub_mem_turnedLine (hW.2.2.2.1 z hz h) (hW'.2.2.2.1 z hz h),
      fun z hz h h' => sub_mem_turnedLine (hW.2.2.2.2.1 z hz h h') (hW'.2.2.2.2.1 z hz h h'),
      fun z hz h h' => sub_mem_turnedLine (hW.2.2.2.2.2 z hz h h') (hW'.2.2.2.2.2 z hz h h')⟩
  have hext : diskExtension (u - u') = diskExtension u - diskExtension u' := by
    funext z
    by_cases hz : z ∈ Metric.closedBall (0 : ℂ) 1 <;> simp [diskExtension, hz]
  refine sub_eq_zero.1 (eq_const_of_mem_triangleModuli hσ (u := u - u')
    (ψ := Quot.mk _ ⟨u - u', hw⟩) ⟨hw, rfl, ?_, fun z hz => ?_⟩).2
  · rw [hext]
    exact contMDiffOn_iff_contDiffOn.2 ((contMDiffOn_iff_contDiffOn.1 hs).sub
      (contMDiffOn_iff_contDiffOn.1 hs'))
  · have hd : ∀ {w : C(Metric.closedBall (0 : ℂ) 1, Fin d → ℂ)}, ContMDiffOn 𝓘(ℝ, ℂ)
        𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension w) (Metric.ball 0 1) →
        DifferentiableAt ℝ (diskExtension w) z := fun h =>
      ((contMDiffOn_iff_contDiffOn.1 h).differentiableOn (by simp)).differentiableAt
        (Metric.isOpen_ball.mem_nhds hz)
    have h := hcr z hz
    have h' := hcr' z hz
    rw [mfderiv_eq_fderiv] at h h' ⊢
    rw [hext, fderiv_sub (hd hs) (hd hs')]
    exact (congrArg₂ (fun a b : Fin d → ℂ => a - b) h h').trans (map_sub (Gauge.mulI d) _ _).symm

end Published5.TurnedTriangle

end
