/-
Rectangles between lines through the origin, in the first symmetric product of the plane.
-/
import Canon.HeegaardFloer.Holomorphic.GenericPath
import Canon.Lemmas.ContinuousLog.Basic
import Canon.Lemmas.FloerAnalysis.TRI.Pinch
import Canon.Lemmas.FloerAnalysis.Triangle.PlaneSym
import Canon.Lemmas.HeegaardFloer.PlaneDisk
import Canon.Lemmas.Published5.LinesThroughZero
import Canon.Lemmas.Published5.RectangleIndex
import Canon.Lemmas.Published5.RectangleMultiplicity

/-!
# Lines through the origin

The curves are four different lines through the origin of the plane.  All Whitney rectangles between
them have their corners at the origin and lie in one class, that of the constant rectangle.  Its
index depends on the order of the lines, and it avoids the basepoints off the lines.  The
holomorphic rectangles are constant.

## Main results

* `Published5.ConcurrentLines.forall_rectangleClass_iff`: there is one class.
* `Published5.ConcurrentLines.isRectangleIndex_lineClass`: its index.
* `Published5.ConcurrentLines.isWFreeRectangle_lineClass`: its basepoints.
* `Published5.ConcurrentLines.rectangleModuli_lineClass`: its holomorphic rectangles.
-/

open scoped Manifold ContDiff Topology Real
open Complex Metric Set
open HeegaardFloer HeegaardFloer.ModelDisk HeegaardFloer.PlaneModel FloerAnalysis TriangleModel

noncomputable section

namespace Published5

namespace ConcurrentLines

/-- The real line through the origin at the angle `θ`. -/
def line (θ : ℝ) : Submodule ℝ ℂ :=
  Submodule.span ℝ {Complex.exp (θ * I)}

theorem mem_line_iff {θ : ℝ} {w : ℂ} : w ∈ line θ ↔ ∃ r : ℝ, w = r * Complex.exp (θ * I) := by
  simp only [line, Submodule.mem_span_singleton, Complex.real_smul, eq_comm]

theorem line_ne_top (θ : ℝ) : line θ ≠ ⊤ := fun h => by
  have := finrank_span_singleton (K := ℝ) (Complex.exp_ne_zero (θ * I))
  rw [show Submodule.span ℝ {Complex.exp (θ * I)} = ⊤ from h, finrank_top,
    Complex.finrank_real_complex] at this
  omega

/-- The tangent vectors of a line are its elements. -/
theorem mem_line_of_isTangentVector {θ : ℝ} {p τ : ℂ} (h : IsTangentVector (line θ : Set ℂ) p τ) :
    τ ∈ line θ := by
  obtain ⟨γ, -, hγ, -, hd⟩ := isTangentVector_plane_iff.1 h
  exact closure_minimal (Submodule.span_le.2 (by rintro _ ⟨t, -, rfl⟩; exact hγ t))
    (line θ).closed_of_finiteDimensional
      (range_deriv_subset_closure_span_image γ dense_univ ⟨0, hd.deriv⟩)

/-- At each of its points the tangent vectors of a line are its elements. -/
theorem isTangentVector_line_iff {θ : ℝ} {p τ : ℂ} (hp : p ∈ line θ) :
    IsTangentVector (line θ : Set ℂ) p τ ↔ ∃ r : ℝ, τ = r * Complex.exp (θ * I) := by
  rw [← mem_line_iff]
  exact ⟨mem_line_of_isTangentVector, fun hτ => ⟨fun t => p + t • τ, by simp, fun t =>
    (line θ).add_mem hp ((line θ).smul_mem t hτ), by fun_prop, by
      have := ((hasDerivAt_id (0 : ℝ)).smul_const τ).const_add p
      rwa [one_smul] at this⟩⟩

/-- The angle between two lines, for an angle `Θ` in `(0, π)` that is the difference of theirs up
to a half turn. -/
theorem lineAngle_exp {α β Θ : ℝ} (h0 : 0 < Θ) (hπ : Θ < π) (h : β = α + Θ ∨ β + π = α + Θ) :
    lineAngle (Complex.exp (α * I)) (Complex.exp (β * I)) = Θ ∧
      (Complex.exp (β * I) / Complex.exp (α * I)).im ≠ 0 := by
  have key := lineAngle_exp_mul (Complex.exp_ne_zero (α * I)) h0 hπ
  have hs : (Complex.exp ((α + Θ : ℝ) * I) / Complex.exp (α * I)).im ≠ 0 := by
    rw [← Complex.exp_sub, show ((α + Θ : ℝ) : ℂ) * I - α * I = Θ * I by push_cast; ring,
      Complex.exp_ofReal_mul_I_im]
    exact (Real.sin_pos_of_pos_of_lt_pi h0 hπ).ne'
  rw [← Complex.exp_add, show (Θ : ℂ) * I + α * I = (α + Θ : ℝ) * I by push_cast; ring] at key
  rcases h with rfl | h
  · exact ⟨key, hs⟩
  · have e : Complex.exp ((α + Θ : ℝ) * I) = ((-1 : ℝ) : ℂ) * Complex.exp (β * I) := by
      rw [← h]
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
      ring
    rw [e] at hs key
    have h1 : (Complex.exp (β * I) / Complex.exp (α * I)).im ≠ 0 := by
      rw [mul_div_assoc, Complex.im_ofReal_mul] at hs
      exact right_ne_zero_of_mul hs
    have := lineAngle_real_mul h1 one_ne_zero (neg_ne_zero.2 one_ne_zero)
    rw [Complex.ofReal_one, one_mul, key] at this
    exact ⟨this.symm, h1⟩

/-- The increase of the boundary angle along an arc with values on a line: twice that of an argument
of the trivialisation. -/
theorem sub_eq_of_isBoundaryAngle {θ s t : ℝ} {u : C(closedBall (0 : ℂ) 1, ℂ)}
    {Ψ : ℂ → (Fin 1 → ℂ) →L[ℂ] (Fin 1 → ℂ)} {L : ℂ → ℂ} (hLc : ContinuousOn L (closedBall 0 1))
    (hL : ∀ z ∈ closedBall (0 : ℂ) 1, scalar Ψ z = Complex.exp (L z)) (hst : s ≤ t) {ϑ : ℝ → ℝ}
    (h : IsBoundaryAngle (fun p : Fin 1 → ℂ => p) (single (line θ : Set ℂ)) (planeDisk u) Ψ s t ϑ) :
    ϑ t - ϑ s = 2 * (L (Complex.exp (t * I))).im - 2 * (L (Complex.exp (s * I))).im := by
  have hm : ∀ r : ℝ, Complex.exp (r * I) ∈ closedBall (0 : ℂ) 1 := fun r =>
    mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I _).le
  have key := sub_eq_sub_of_exp_eq (ϑ := fun r => ϑ r - 2 * θ) hst (h.1.sub continuousOn_const)
    (ϑ' := fun r => 2 * (L (Complex.exp (r * I))).im)
    (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn
      (hLc.comp (by fun_prop) fun r _ => hm r))) fun r hr => ?_
  · linarith
  · rw [exp_eq_of_isBoundaryAngle (v := fun _ => Complex.exp (θ * I)) (g := fun _ => 2 * θ) h hr
      (fun τ hτ => mem_line_iff.1 (mem_line_of_isTangentVector hτ)) (by
        rw [← Complex.exp_nat_mul]; push_cast; ring_nf), hL _ (hm r), Complex.norm_exp,
      Complex.ofReal_exp, ← Complex.exp_sub, ← Complex.exp_nat_mul]
    congr 1
    apply Complex.ext <;> simp

/-- Four lines, each as a family of one curve. -/
def lines (θ : Fin 4 → ℝ) (i : Fin 4) : Fin 1 → Set ℂ :=
  single (line (θ i) : Set ℂ)

theorem zero_mem_torus_lines (θ : Fin 4 → ℝ) (i : Fin 4) : pt 0 ∈ torus (lines θ i) :=
  (mk_mem_torus_single_iff _).2 (line (θ i)).zero_mem

/-- The constant rectangle at the origin, of every height, between four lines. -/
theorem isWhitneyRectangle_lines (θ : Fin 4 → ℝ) {h : ℝ} (hh : 0 < h) :
    IsWhitneyRectangle h (torus (lines θ 0)) (torus (lines θ 1)) (torus (lines θ 2))
      (torus (lines θ 3)) (pt 0) (pt 0) (pt 0) (pt 0) (ContinuousMap.const _ (pt 0)) :=
  ⟨hh, ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩,
    fun _ _ _ => zero_mem_torus_lines θ 0, fun _ _ _ => ⟨fun _ => zero_mem_torus_lines θ 1,
      fun _ _ => zero_mem_torus_lines θ 2, fun _ => zero_mem_torus_lines θ 3⟩⟩

/-- The class of the constant rectangle at the origin between four lines, in the first symmetric
product of the plane. -/
def lineClass (θ : Fin 4 → ℝ) : RectangleClass (torus (lines θ 0)) (torus (lines θ 1))
    (torus (lines θ 2)) (torus (lines θ 3)) (pt 0) (pt 0) (pt 0) (pt 0) :=
  Quotient.mk _ ⟨(1, _), isWhitneyRectangle_lines θ one_pos⟩

/-- The angle from the line `i` to the line `j`. -/
def angle (θ : Fin 4 → ℝ) (i j : Fin 4) : ℝ :=
  lineAngle (Complex.exp (θ i * I)) (Complex.exp (θ j * I))

/-- The index of the constant rectangle at the common point of four lines, from the angles between
the lines. -/
theorem isRectangleIndex_lineClass_iff {θ : Fin 4 → ℝ}
    (h : ∀ i j, i < j → (Complex.exp (θ j * I) / Complex.exp (θ i * I)).im ≠ 0) {μ : ℤ} :
    IsRectangleIndex (lines θ 0) (lines θ 1) (lines θ 2) (lines θ 3) (lineClass θ) μ ↔
      π * (μ - 1) = angle θ 0 3 - angle θ 0 1 - angle θ 1 2 - angle θ 2 3 := by
  have hc : ∀ {i j : Fin 4} {Θ : ℝ}, i < j → (IsCornerAngle (fun p : Fin 1 → ℂ => p) (lines θ i)
      (lines θ j) (fun _ => 0) Θ ↔ Θ = angle θ i j) := fun {i j Θ} hij =>
    isCornerAngle_iff_of (line (θ i)).zero_mem (fun τ => isTangentVector_line_iff
      (line (θ i)).zero_mem) (fun τ => isTangentVector_line_iff (line (θ j)).zero_mem) (h i j hij)
  have hp : planeSym (fun _ : Fin 1 => (0 : ℂ)) = pt 0 := CoefficientDiffeomorph.plane_apply 1 _
  have hp' : planeSym.symm (pt 0) = fun _ => 0 := by rw [← hp, planeSym.symm_apply_apply]
  constructor
  · rintro ⟨⟨⟨k, U⟩, hU⟩, -, hμ⟩
    obtain ⟨u, rfl⟩ := exists_eq_symDisk U
    have hk : 0 < k := hU.1
    obtain ⟨h1, h2⟩ := arg_fourthVertex_mem hk
    have hq : planeSym.symm ∘ SymmetricProductSpace.mk = fun p : Fin 1 → ℂ => p := by
      rw [← planeSym_comp]
      exact funext fun p => planeSym.symm_apply_apply p
    have hu : (planeSym.symm.toHomeomorph : C(SymmetricProductSpace ℂ 1, Fin 1 → ℂ)).comp
        (symDisk u) = planeDisk u := ContinuousMap.ext fun z => planeSym.symm_apply_apply _
    have := hasRectangleIndex_comp planeSym.symm hμ
    rw [hq, hu, hp'] at this
    obtain ⟨Ψ, ϑa, ϑb, ϑc, ϑe, Θx, Θy, Θv, Θw, hΨ, ha, he, hc', hb, hx, hy, hv, hw, hμ⟩ := this
    obtain ⟨L, hLc, hL⟩ := ContinuousLog.hasLogOn_of_isCompact_convex (isCompact_closedBall 0 1)
      (convex_closedBall _ _) (continuousOn_scalar hΨ) fun z => scalar_ne_zero hΨ
    have hπ := Real.pi_pos
    rw [sub_eq_of_isBoundaryAngle hLc hL (by linarith) ha,
      sub_eq_of_isBoundaryAngle hLc hL h1.le he, sub_eq_of_isBoundaryAngle hLc hL h2.le hc',
      sub_eq_of_isBoundaryAngle hLc hL (by linarith) hb, (hc (by decide)).1 hx,
      (hc (by decide)).1 hy, (hc (by decide)).1 hv, (hc (by decide)).1 hw,
      exp_three_pi_div_two_mul_I, ModelDisk.exp_neg_pi_div_two_mul_I] at hμ
    linarith
  · intro hμ
    have hb : ∀ i (s t : ℝ), IsBoundaryAngle (fun p : Fin 1 → ℂ => p) (lines θ i)
        (planeDisk (ContinuousMap.const _ 0)) (fun _ => ContinuousLinearMap.id ℂ (Fin 1 → ℂ)) s t
          fun _ => 2 * θ i := fun i s t =>
      PlaneModel.isBoundaryAngle_of continuousOn_const fun t _ => ⟨(line (θ i)).zero_mem,
        (isTangentVector_line_iff (line (θ i)).zero_mem).2 ⟨1, (one_mul _).symm⟩, by
          rw [← Complex.exp_nat_mul]; push_cast; ring_nf⟩
    refine ⟨_, rfl, ?_⟩
    have hu : symDisk (ContinuousMap.const _ 0) =
        ContinuousMap.const (closedBall (0 : ℂ) 1) (pt 0) :=
      ContinuousMap.ext fun z => symDisk_apply _ z
    change HasRectangleIndex _ _ _ _ _ 1 _ _ _ _ (ContinuousMap.const _ (pt 0)) _
    rw [← hu, ← planeSym_comp, ← hp]
    refine hasRectangleIndex_comp planeSym ?_
    exact ⟨_, _, _, _, _, _, _, _, _, (isTrivialization_iff _ _).2 fun _ _ =>
        ⟨⟨ContinuousLinearMap.id ℂ _, ContinuousLinearMap.comp_id _⟩, continuousWithinAt_const⟩,
      hb _ _ _, hb _ _ _, hb _ _ _, hb _ _ _, (hc (by decide)).2 rfl, (hc (by decide)).2 rfl,
      (hc (by decide)).2 rfl, (hc (by decide)).2 rfl, by linarith⟩

/-- The angles between lines in the order of their angles. -/
theorem angle_of_strictMono {θ : Fin 4 → ℝ} (hθ : StrictMono θ) (hπ : θ 3 < θ 0 + π) {i j : Fin 4}
    (hij : i < j) : angle θ i j = θ j - θ i ∧
      (Complex.exp (θ j * I) / Complex.exp (θ i * I)).im ≠ 0 :=
  lineAngle_exp (sub_pos.2 (hθ hij)) (by
    linarith [hθ.monotone (Fin.zero_le i), hθ.monotone (show j ≤ 3 from Fin.le_last j)])
    (Or.inl (add_sub_cancel _ _).symm)

/-- The angles between lines in the reversed order. -/
theorem angle_of_strictAnti {θ : Fin 4 → ℝ} (hθ : StrictAnti θ) (hπ : θ 0 < θ 3 + π) {i j : Fin 4}
    (hij : i < j) : angle θ i j = θ j - θ i + π ∧
      (Complex.exp (θ j * I) / Complex.exp (θ i * I)).im ≠ 0 :=
  lineAngle_exp (by
    linarith [hθ.antitone (Fin.zero_le i), hθ.antitone (show j ≤ 3 from Fin.le_last j)])
    (by linarith [hθ hij]) (Or.inr (by ring))

/-- For lines in the order of their angles the index is one, and for the reversed order it is minus
one. -/
theorem isRectangleIndex_lineClass {θ : Fin 4 → ℝ} {μ : ℤ} :
    (StrictMono θ → θ 3 < θ 0 + π → (IsRectangleIndex (lines θ 0) (lines θ 1) (lines θ 2)
      (lines θ 3) (lineClass θ) μ ↔ μ = 1)) ∧
      (StrictAnti θ → θ 0 < θ 3 + π → (IsRectangleIndex (lines θ 0) (lines θ 1) (lines θ 2)
        (lines θ 3) (lineClass θ) μ ↔ μ = -1)) := by
  constructor
  · intro hθ hπ
    have h := fun (i j : Fin 4) (hij : i < j) => angle_of_strictMono hθ hπ hij
    rw [isRectangleIndex_lineClass_iff fun i j hij => (h i j hij).2, (h 0 3 (by decide)).1,
      (h 0 1 (by decide)).1, (h 1 2 (by decide)).1, (h 2 3 (by decide)).1,
      show θ 3 - θ 0 - (θ 1 - θ 0) - (θ 2 - θ 1) - (θ 3 - θ 2) = 0 by ring, mul_eq_zero,
      or_iff_right Real.pi_ne_zero, sub_eq_zero]
    exact_mod_cast Iff.rfl
  · intro hθ hπ
    have h := fun (i j : Fin 4) (hij : i < j) => angle_of_strictAnti hθ hπ hij
    rw [isRectangleIndex_lineClass_iff fun i j hij => (h i j hij).2, (h 0 3 (by decide)).1,
      (h 0 1 (by decide)).1, (h 1 2 (by decide)).1, (h 2 3 (by decide)).1,
      show θ 3 - θ 0 + π - (θ 1 - θ 0 + π) - (θ 2 - θ 1 + π) - (θ 3 - θ 2 + π) = π * (-2) by ring,
      mul_right_inj' Real.pi_ne_zero, sub_eq_iff_eq_add,
      show (-2 + 1 : ℝ) = ((-1 : ℤ) : ℝ) by norm_num, Int.cast_inj]

/-- Different lines meet in the origin only. -/
theorem eq_pt_zero {θ : Fin 4 → ℝ} {i j : Fin 4}
    (h : (Complex.exp (θ j * I) / Complex.exp (θ i * I)).im ≠ 0) {x : SymmetricProductSpace ℂ 1}
    (hi : x ∈ torus (lines θ i)) (hj : x ∈ torus (lines θ j)) : x = pt 0 := by
  obtain ⟨p, rfl⟩ := SymmetricProductSpace.isQuotientMap_mk.surjective x
  obtain ⟨r, hr⟩ := mem_line_iff.1 ((mk_mem_torus_single_iff p).1 hi)
  obtain ⟨s, hs⟩ := mem_line_iff.1 ((mk_mem_torus_single_iff p).1 hj)
  have h0 : p 0 = 0 := by
    rcases eq_or_ne s 0 with rfl | hs0
    · simpa using hs
    · refine absurd ?_ h
      rw [show Complex.exp (θ j * I) / Complex.exp (θ i * I) = ((r / s : ℝ) : ℂ) by
        rw [div_eq_iff (Complex.exp_ne_zero _), Complex.ofReal_div, div_mul_eq_mul_div, ← hr, hs,
          mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hs0)]]
      exact Complex.ofReal_im _
  exact congrArg SymmetricProductSpace.mk (funext fun k => by rw [Subsingleton.elim k 0, h0])

/-- There is one class of rectangles with the corners at the origin. -/
theorem eq_lineClass (θ : Fin 4 → ℝ) (φ : RectangleClass (torus (lines θ 0)) (torus (lines θ 1))
    (torus (lines θ 2)) (torus (lines θ 3)) (pt 0) (pt 0) (pt 0) (pt 0)) : φ = lineClass θ := by
  induction φ using Quotient.ind with
  | _ r =>
  obtain ⟨⟨k, U⟩, hU⟩ := r
  obtain ⟨u, rfl⟩ := exists_eq_symDisk U
  have hk : 0 < k := hU.1
  have hp : ∀ s : ℝ, IsWhitneyRectangle k (torus (lines θ 0)) (torus (lines θ 1))
      (torus (lines θ 2)) (torus (lines θ 3)) (pt 0) (pt 0) (pt 0) (pt 0) (symDisk (s • u)) := by
    intro s
    have h0 : ∀ {z}, symDisk u z = pt 0 → symDisk (s • u) z = pt 0 := fun {z} h => by
      rw [symDisk_apply] at h ⊢
      have : u z = 0 := congrFun (TorusModel.mk_injective h) 0
      rw [ContinuousMap.smul_apply, this, smul_zero]
    have hm : ∀ {i z}, symDisk u z ∈ torus (lines θ i) → symDisk (s • u) z ∈ torus (lines θ i) :=
      fun {i z} h => by
        rw [symDisk_apply] at h ⊢
        exact (mk_mem_torus_single_iff _).2
          ((line (θ i)).smul_mem s ((mk_mem_torus_single_iff _).1 h))
    obtain ⟨-, ⟨hx, hy, hv, hw⟩, ha, he⟩ := hU
    exact ⟨hk, ⟨fun z hz => h0 (hx z hz), fun z hz => h0 (hy z hz), fun z hz => h0 (hv z hz),
      fun z hz => h0 (hw z hz)⟩, fun z hz hr => hm (ha z hz hr), fun z hz hr =>
        ⟨fun hi => hm ((he z hz hr).1 hi), fun hi hj => hm ((he z hz hr).2.1 hi hj),
          fun hj => hm ((he z hz hr).2.2 hj)⟩⟩
  have hc : Continuous fun t : unitInterval => symDisk ((t : ℝ) • u) :=
    (ContinuousMap.continuous_postcomp _).comp ((ContinuousMap.continuous_postcomp
      (⟨fun w _ => w, by fun_prop⟩ : C(ℂ, Fin 1 → ℂ))).comp (by fun_prop :
        Continuous fun t : unitInterval => (t : ℝ) • u))
  have h := homotopicWith_of_path hc fun t => hp t
  have e0 : symDisk (((0 : unitInterval) : ℝ) • u) = ContinuousMap.const _ (pt 0) :=
    ContinuousMap.ext fun z => by rw [symDisk_apply]; simp
  have e1 : symDisk (((1 : unitInterval) : ℝ) • u) = symDisk u := by simp
  rw [e0, e1] at h
  exact ((rectangleClass_mk_eq_iff (h := ⟨k, hk⟩) (isWhitneyRectangle_lines θ hk) hU).2
    h).symm.trans (mk_slide (h := ⟨k, hk⟩) (k := ⟨1, mem_Ioi.2 one_pos⟩)
      (isWhitneyRectangle_lines θ one_pos))

/-- A property of all classes of rectangles between four different lines is one of this class. -/
theorem forall_rectangleClass_iff {θ : Fin 4 → ℝ}
    (h : ∀ i j, i < j → (Complex.exp (θ j * I) / Complex.exp (θ i * I)).im ≠ 0)
    {Q : ∀ x y v w, RectangleClass (torus (lines θ 0)) (torus (lines θ 1)) (torus (lines θ 2))
      (torus (lines θ 3)) x y v w → Prop} :
    (∀ x y v w φ, Q x y v w φ) ↔ Q _ _ _ _ (lineClass θ) := by
  refine ⟨fun hQ => hQ _ _ _ _ _, fun hQ x y v w φ => ?_⟩
  obtain ⟨hx, hy, hv, hw⟩ : x = pt 0 ∧ y = pt 0 ∧ v = pt 0 ∧ w = pt 0 := by
    induction φ using Quotient.ind with
    | _ r =>
    obtain ⟨⟨k, U⟩, hU⟩ := r
    obtain ⟨f1, f2, f3⟩ := fourthVertex_mem hU.1
    obtain ⟨-, ⟨hx, hy, hv, hw⟩, ha, he⟩ := hU
    have hF : (fourthVertex k).im ≤ 1 := f1 ▸ (le_abs_self _).trans (Complex.abs_im_le_norm _)
    have h1 := hx ⟨-I, by simp⟩ rfl
    have h2 := hy ⟨-1, by simp⟩ rfl
    have h3 := hv ⟨fourthVertex k, mem_closedBall_zero_iff.2 f1.le⟩ rfl
    have h4 := hw ⟨I, by simp⟩ rfl
    refine ⟨eq_pt_zero (h 0 1 (by decide)) (h1 ▸ ha _ (by simp) (by simp))
      (h1 ▸ (he _ (by simp) (by simp)).1 (by simp)), eq_pt_zero (h 1 2 (by decide))
      (h2 ▸ (he _ (by simp) (by simp)).1 (by simp))
      (h2 ▸ (he _ (by simp) (by simp)).2.1 (by simp) (by simpa using f3.le)),
      eq_pt_zero (h 2 3 (by decide)) (h3 ▸ (he _ f1 f2.le).2.1 f3.le le_rfl)
      (h3 ▸ (he _ f1 f2.le).2.2 le_rfl), eq_pt_zero (h 0 3 (by decide))
      (h4 ▸ ha _ (by simp) (by simp)) (h4 ▸ (he _ (by simp) (by simp)).2.2 (by simpa using hF))⟩
  subst hx hy hv hw
  exact eq_lineClass θ φ ▸ hQ

/-- The class avoids basepoints off the lines. -/
theorem isWFreeRectangle_lineClass {θ : Fin 4 → ℝ} {k : ℕ} {p : Fin k → ℂ}
    (hp : ∀ i j, p i ∉ line (θ j)) : IsWFreeRectangle p (lineClass θ) := fun i n => by
  have h0 : IsRectangleMultiplicity (p i) (lineClass θ) 0 := by
    refine ⟨_, rfl, ∅, 0, fun z hz => ?_, by simp, by simp⟩
    simp only [Finset.notMem_empty, iff_false]
    rintro ⟨P, hP, j, hj⟩
    rw [show z = ((⟨z, hz⟩ : closedBall (0 : ℂ) 1) : ℂ) from rfl, Pinch.diskExtension_coe] at hP
    have := congrFun (TorusModel.mk_injective hP) j
    exact hp i 0 (hj ▸ this ▸ (line (θ 0)).zero_mem)
  exact ⟨fun h => (existsUnique_isRectangleMultiplicity (a := lines θ 0) (b := lines θ 1)
    (c := lines θ 2) (e := lines θ 3) (fun _ => hp i 0) (fun _ => hp i 1) (fun _ => hp i 2)
    (fun _ => hp i 3) _).unique h h0, fun h => h ▸ h0⟩

/-- A holomorphic disk with boundary values on the lines and a vertex at the origin is constant. -/
theorem eq_const_of_mem_torus_lines {U : C(closedBall (0 : ℂ) 1, SymmetricProductSpace ℂ 1)}
    (hU : IsHolomorphicDisk 𝓘(ℝ, Fin 1 → ℂ)
      (fun _ => complexStructure (SymmetricProductSpace ℂ 1)) U) (θ : Fin 4 → ℝ)
    (hb : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → ∃ i, U z ∈ torus (lines θ i))
    (hz : U ⟨-I, by simp⟩ = pt 0) : U = ContinuousMap.const _ (pt 0) := by
  obtain ⟨u, rfl⟩ := exists_eq_symDisk U
  have hh := ModuliTransport.isHolomorphicDisk_comp
    (ModuliTransport.intertwines_smul_I (CoefficientDiffeomorph.plane ω).symm) hU
  have he : ((ModuliTransport.realDiffeomorph
      (CoefficientDiffeomorph.plane ω).symm).toHomeomorph :
        C(SymmetricProductSpace ℂ 1, Fin 1 → ℂ)).comp (symDisk u) = planeDisk u :=
    ContinuousMap.ext fun z => by
      have := (CoefficientDiffeomorph.plane ω).symm_apply_apply fun _ => u z
      rw [CoefficientDiffeomorph.plane_apply] at this
      exact (congrArg (CoefficientDiffeomorph.plane ω).symm (symDisk_apply u z)).trans this
  rw [he] at hh
  have h := eqOn_zero_of_mem_lines (MultiplicityUnique.continuousOn_diskExtension u)
    ((isHolomorphicDisk_planeDisk_iff u).1 hh) (L := fun i => line (θ i)) (fun i => line_ne_top _)
    (fun z hz => ?_) (z₀ := -I) (by simp) ?_
  · refine ContinuousMap.ext fun z => ?_
    have := h z.2
    rw [Pinch.diskExtension_coe] at this
    rw [symDisk_apply, this]
    rfl
  · obtain ⟨i, hi⟩ := hb ⟨z, mem_closedBall_zero_iff.2 hz.le⟩ hz
    rw [symDisk_apply, ← Pinch.diskExtension_coe] at hi
    exact ⟨i, (mk_mem_torus_single_iff _).1 hi⟩
  · rw [symDisk_apply, ← Pinch.diskExtension_coe] at hz
    exact congrFun (TorusModel.mk_injective hz) 0

/-- The constant disk is holomorphic. -/
theorem isHolomorphicDisk_const : IsHolomorphicDisk 𝓘(ℝ, Fin 1 → ℂ)
    (fun _ => complexStructure (SymmetricProductSpace ℂ 1)) (ContinuousMap.const _ (pt 0)) := by
  have hc : diskExtension (ContinuousMap.const (closedBall (0 : ℂ) 1) (pt 0)) = fun _ => pt 0 :=
    funext fun z => by unfold diskExtension; split_ifs <;> rfl
  refine ⟨hc ▸ contMDiffOn_const, fun z _ => ?_⟩
  rw [hc, mfderiv_const]
  exact (map_zero _).symm

/-- The holomorphic rectangles between the lines are the constant ones of all heights. -/
theorem rectangleModuli_lineClass (θ : Fin 4 → ℝ) :
    rectangleModuli 𝓘(ℝ, Fin 1 → ℂ) (fun _ _ => complexStructure (SymmetricProductSpace ℂ 1))
      (lineClass θ) = {p | 0 < p.1 ∧ p.2 = ContinuousMap.const _ (pt 0)} := by
  ext ⟨h, U⟩
  constructor
  · rintro ⟨⟨hh, hv, hA, hE⟩, -, hU⟩
    refine ⟨hh, eq_const_of_mem_torus_lines hU θ (fun z hz => ?_) (hv.1 _ rfl)⟩
    rcases le_total 0 (z : ℂ).re with h1 | h1
    · exact ⟨0, hA _ hz h1⟩
    rcases le_total (z : ℂ).im 0 with h2 | h2
    · exact ⟨1, (hE _ hz h1).1 h2⟩
    rcases le_total (z : ℂ).im (fourthVertex h).im with h3 | h3
    · exact ⟨2, (hE _ hz h1).2.1 h2 h3⟩
    · exact ⟨3, (hE _ hz h1).2.2 h3⟩
  · rintro ⟨hh, rfl⟩
    exact ⟨isWhitneyRectangle_lines θ hh, eq_lineClass θ _, isHolomorphicDisk_const⟩

end ConcurrentLines

end Published5

end
