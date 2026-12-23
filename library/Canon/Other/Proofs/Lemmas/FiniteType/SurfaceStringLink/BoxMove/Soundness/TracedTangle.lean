import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Stack
import Canon.Other.Proofs.Lemmas.Braid.Traced.Labels
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The tangle of a traced braid in a box

A traced braid with `p` open strands is drawn inside the box of `p` slots. The braid sits in a
sector about the centre `(p + 1/2, 0, 1/2)` of radii that decrease along the positions: the open
strands go on in their slots, and each closed strand turns round the centre from its lower end
back to its upper end, the higher positions on smaller loops.

## Main definitions

* `Canon.SlabTangle.tracedChart`: the chart of the sector.
* `Canon.SlabTangle.tracedPart`: the part of the tangle of a word with labels in a given set.
* `Canon.SlabTangle.TracedCarries`: a diffeomorphism supported inside the box carries the tangle
  of one word, label by label, to that of another.

## Main results

* `Canon.SlabTangle.isPositiveEmbedding_tracedChart`
* `Canon.SlabTangle.mem_tracedPart`
-/

noncomputable section

open scoped Manifold ContDiff
open Set Function
open Real (smoothTransition)

namespace Canon.SlabTangle

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {κ : Type*} {p n m : ℕ}

/-- The radius of a position: its distance from `p + 1/2` up to `p`, small and positive from
`p + 1/8` on. -/
def tracedRadius (p : ℕ) (x : ℝ) : ℝ :=
  (1 - smoothTransition (8 * (x - p))) * ((p : ℝ) + 1 / 2 - x) +
    smoothTransition (8 * (x - p)) * (Real.exp ((p : ℝ) - x) / 4)

theorem tracedRadius_of_le {x : ℝ} (h : x ≤ p) : tracedRadius p x = (p : ℝ) + 1 / 2 - x := by
  simp [tracedRadius, smoothTransition.zero_of_nonpos (show 8 * (x - p) ≤ 0 by linarith)]

theorem tracedRadius_of_ge {x : ℝ} (h : (p : ℝ) + 1 / 8 ≤ x) :
    tracedRadius p x = Real.exp ((p : ℝ) - x) / 4 := by
  simp [tracedRadius, smoothTransition.one_of_one_le (show 1 ≤ 8 * (x - p) by linarith)]

/-- In the change over the linear radius is the larger one. -/
private theorem exp_div_lt {x : ℝ} (h₀ : (p : ℝ) ≤ x) (h₁ : x ≤ p + 1 / 8) :
    Real.exp ((p : ℝ) - x) / 4 < (p : ℝ) + 1 / 2 - x := by
  have : Real.exp ((p : ℝ) - x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  linarith

theorem tracedRadius_pos (x : ℝ) : 0 < tracedRadius p x := by
  rcases le_or_gt x p with h | h
  · rw [tracedRadius_of_le h]; linarith
  rcases le_or_gt ((p : ℝ) + 1 / 8) x with h' | h'
  · rw [tracedRadius_of_ge h']; positivity
  · have hlin := exp_div_lt (p := p) h.le h'.le
    have he := Real.exp_pos ((p : ℝ) - x)
    have h0 := smoothTransition.nonneg (8 * (x - p))
    have h1 := smoothTransition.le_one (8 * (x - p))
    rw [tracedRadius]
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hlin.le)]

theorem contDiff_tracedRadius (p : ℕ) : ContDiff ℝ ∞ (tracedRadius p) := by
  have hσ : ContDiff ℝ ∞ fun x : ℝ => smoothTransition (8 * (x - p)) :=
    smoothTransition.contDiff.comp (by fun_prop)
  exact ((contDiff_const.sub hσ).mul (by fun_prop)).add (hσ.mul (by fun_prop))

theorem deriv_tracedRadius_neg (x : ℝ) : deriv (tracedRadius p) x < 0 := by
  set s := fun x : ℝ => smoothTransition (8 * (x - p)) with hs
  have hd : HasDerivAt s (deriv smoothTransition (8 * (x - p)) * 8) x := by
    refine (smoothTransition.contDiff.differentiable (n := ∞) (by simp) _).hasDerivAt.comp x ?_
    simpa using ((hasDerivAt_id x).sub_const (p : ℝ)).const_mul 8
  have hl : HasDerivAt (fun x : ℝ => (p : ℝ) + 1 / 2 - x) (-1) x :=
    (hasDerivAt_id x).const_sub _
  have he : HasDerivAt (fun x : ℝ => Real.exp ((p : ℝ) - x) / 4)
      (Real.exp ((p : ℝ) - x) * (-1) / 4) x :=
    (((hasDerivAt_id x).const_sub (p : ℝ)).exp).div_const 4
  have h : HasDerivAt (tracedRadius p)
      ((-(deriv smoothTransition (8 * (x - p)) * 8)) * ((p : ℝ) + 1 / 2 - x) + (1 - s x) * (-1) +
        ((deriv smoothTransition (8 * (x - p)) * 8) * (Real.exp ((p : ℝ) - x) / 4) +
          s x * (Real.exp ((p : ℝ) - x) * (-1) / 4))) x :=
    ((hd.const_sub 1).mul hl).add (hd.mul he)
  rw [h.deriv]
  have hD : 0 ≤ deriv smoothTransition (8 * (x - p)) := smoothTransition.monotone.deriv_nonneg
  have hE := Real.exp_pos ((p : ℝ) - x)
  have h0 : 0 ≤ s x := smoothTransition.nonneg _
  have h1 : s x ≤ 1 := smoothTransition.le_one _
  have key : 0 ≤ deriv smoothTransition (8 * (x - p)) *
      ((p : ℝ) + 1 / 2 - x - Real.exp ((p : ℝ) - x) / 4) := by
    rcases lt_or_ge x p with hx | hx
    · have : deriv smoothTransition (8 * (x - p)) = 0 := by
        rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ))]
        · exact deriv_const _ _
        · filter_upwards [Iio_mem_nhds (show 8 * (x - p) < 0 by linarith)] with y hy
          exact smoothTransition.zero_of_nonpos hy.le
      simp [this]
    rcases lt_or_ge ((p : ℝ) + 1 / 8) x with hx' | hx'
    · have : deriv smoothTransition (8 * (x - p)) = 0 := by
        rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ))]
        · exact deriv_const _ _
        · filter_upwards [Ioi_mem_nhds (show 1 < 8 * (x - p) by linarith)] with y hy
          exact smoothTransition.one_of_one_le hy.le
      simp [this]
    · exact mul_nonneg hD (sub_nonneg.2 (exp_div_lt hx hx').le)
  nlinarith [mul_nonneg (sub_nonneg.2 h1) hE.le, mul_nonneg h0 hE.le,
    mul_le_mul_of_nonneg_left hE.le h0]

theorem strictAnti_tracedRadius (p : ℕ) : StrictAnti (tracedRadius p) :=
  strictAnti_of_deriv_neg deriv_tracedRadius_neg

/-- The chart of the sector: position to radius, height to slope. -/
def tracedChart (p : ℕ) (x : V) : V :=
  !₂[(p : ℝ) + 1 / 2 - tracedRadius p (x 0), x 1,
    1 / 2 + tracedRadius p (x 0) * ((x 2 - 1 / 2) / (6 * ((p : ℝ) + 1)))]

theorem contDiff_tracedChart (p : ℕ) : ContDiff ℝ ∞ (tracedChart p) := by
  have h0 : ContDiff ℝ ∞ fun x : V => tracedRadius p (x 0) :=
    (contDiff_tracedRadius p).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  have h2 : ContDiff ℝ ∞ fun x : V => (x 2 - 1 / 2) / (6 * ((p : ℝ) + 1)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.sub contDiff_const).div_const _
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j
  · simpa [tracedChart] using contDiff_const.sub h0
  · simpa [tracedChart] using (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  · simpa [tracedChart] using contDiff_const.add (h0.mul h2)

theorem injective_tracedChart (p : ℕ) : Injective (tracedChart p) := by
  intro x y h
  have h0 := congrArg (fun v : V => v 0) h
  have h1 := congrArg (fun v : V => v 1) h
  have h2 := congrArg (fun v : V => v 2) h
  simp [tracedChart] at h0 h1 h2
  have e : x 0 = y 0 := (strictAnti_tracedRadius p).injective h0
  rw [e] at h2
  have hp : (6 : ℝ) * ((p : ℝ) + 1) ≠ 0 := by positivity
  have e2 : x 2 = y 2 := by
    have hr := (tracedRadius_pos (p := p) (y 0)).ne'
    field_simp at h2
    linarith
  ext i
  fin_cases i <;> assumption

theorem isPositiveEmbedding_tracedChart (p : ℕ) :
    Skein.IsPositiveEmbedding (standardOrientation 3) (tracedChart p) := by
  refine Skein.isPositiveEmbedding_of_isOrientationPreserving
    (contDiff_tracedChart p).contMDiff (injective_tracedChart p) fun x => ?_
  show PreservesOrientation _ (euclideanOrientation 3) (euclideanOrientation 3)
  rw [preservesOrientation_self_iff_det_pos, Skein.Closure.differential_eq_fderiv]
  have hd := ((contDiff_tracedChart p).differentiable (by simp) x).hasFDerivAt
  have col : ∀ i k : Fin 3, (fderiv ℝ (tracedChart p) x) (EuclideanSpace.single i 1) k =
      deriv (fun t : ℝ => tracedChart p (x + t • EuclideanSpace.single i 1) k) 0 := fun i k => by
    refine (HasDerivAt.deriv ?_).symm
    have hline : HasDerivAt (fun t : ℝ => x + t • EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x
    exact (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt 0
      (HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => x + t • EuclideanSpace.single i (1 : ℝ)) 0
        (by simpa using hd) hline)
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_apply,
    EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe, col]
  have hρ := ((contDiff_tracedRadius p).differentiable (by simp) (x 0)).hasDerivAt
  have h00 : deriv (fun t : ℝ => (p : ℝ) + 1 / 2 - tracedRadius p (x 0 + t)) 0 =
      -deriv (tracedRadius p) (x 0) :=
    HasDerivAt.deriv ((HasDerivAt.comp_const_add (x 0) 0 (by simpa using hρ)).const_sub _)
  have h22 : deriv (fun t : ℝ =>
      1 / 2 + tracedRadius p (x 0) * ((x 2 + t - 1 / 2) / (6 * ((p : ℝ) + 1)))) 0 =
      tracedRadius p (x 0) / (6 * ((p : ℝ) + 1)) := by
    refine HasDerivAt.deriv ?_
    have h := ((((((hasDerivAt_id (0 : ℝ)).const_add (x 2)).sub_const (1 / 2 : ℝ)).div_const
      (6 * ((p : ℝ) + 1))).const_mul (tracedRadius p (x 0)))).const_add (1 / 2 : ℝ)
    exact h.congr_deriv (by ring)
  simp [tracedChart] at h00 h22 ⊢
  rw [h00, h22]
  exact mul_neg_of_neg_of_pos (deriv_tracedRadius_neg (x 0))
    (div_pos (tracedRadius_pos (x 0)) (by positivity))

/-! ### The tangle -/

/-- The loop shape by the cosine of the angle from the negative first axis. -/
def shapeFactor (k : ℝ) : ℝ := 1 + smoothTransition ((k - 3 / 5) / (3 / 10)) * (k⁻¹ - 1)

theorem shapeFactor_of_le {k : ℝ} (h : k ≤ 3 / 5) : shapeFactor k = 1 := by
  simp [shapeFactor, smoothTransition.zero_of_nonpos
    (show (k - 3 / 5) / (3 / 10) ≤ 0 by rw [div_nonpos_iff]; right; constructor <;> linarith)]

theorem contDiff_shapeFactor : ContDiff ℝ ∞ shapeFactor := by
  refine contDiff_iff_contDiffAt.2 fun k => ?_
  rcases lt_or_ge k (1 / 2) with h | h
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with x hx
    exact shapeFactor_of_le (by linarith [hx.out])
  · exact contDiffAt_const.add ((smoothTransition.contDiff.comp (by fun_prop)).contDiffAt.mul
      ((contDiffAt_inv ℝ (by linarith)).sub contDiffAt_const))

theorem shapeFactor_mem {k : ℝ} (hk : k ≤ 1) : shapeFactor k ∈ Icc (1 : ℝ) (5 / 3) := by
  rcases le_or_gt k (3 / 5) with h | h
  · rw [shapeFactor_of_le h]; norm_num
  have h0 := smoothTransition.nonneg ((k - 3 / 5) / (3 / 10))
  have h1 := smoothTransition.le_one ((k - 3 / 5) / (3 / 10))
  have hi : 1 ≤ k⁻¹ := (one_le_inv₀ (by linarith)).2 hk
  have hi' : k⁻¹ ≤ 5 / 3 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  constructor <;> rw [shapeFactor] <;>
    nlinarith [mul_nonneg h0 (sub_nonneg.2 hi), mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hi)]

theorem shapeFactor_of_ge {k : ℝ} (h : 9 / 10 ≤ k) : shapeFactor k = k⁻¹ := by
  simp [shapeFactor, smoothTransition.one_of_one_le
    (show 1 ≤ (k - 3 / 5) / (3 / 10) by rw [le_div_iff₀ (by norm_num)]; linarith)]

/-- The direction at an angle, stretched to run vertically near the negative first axis. -/
def loopShape (θ : ℝ) : ℝ := shapeFactor (-Real.cos θ)

/-- The point at the angle `θ` of the loop of radius `r` round the centre. -/
def loopPoint (p : ℕ) (r θ : ℝ) : V :=
  !₂[(p : ℝ) + 1 / 2 + r * loopShape θ * Real.cos θ, 0,
    1 / 2 + r * loopShape θ * Real.sin θ]

/-- The loop of a closed position, outside the sector of the braid. -/
def returnLoop (p : ℕ) (j : ℕ) : Set V :=
  loopPoint p (tracedRadius p (j + 1)) '' univ \
    tracedChart p '' {v | v 2 ∈ Ioo (0 : ℝ) 1}

/-- The part of the slot of an open position above the sector of the braid. -/
def upperLine (p : ℕ) (i : ℕ) : Set V :=
  (fun z : ℝ => !₂[(i : ℝ) + 1, 0, z]) '' Icc (tracedChart p !₂[(i : ℝ) + 1, 0, 1] 2) 2

/-- The part of the slot of an open position below the sector of the braid. -/
def lowerLine (p : ℕ) (i : ℕ) : Set V :=
  (fun z : ℝ => !₂[(i : ℝ) + 1, 0, z]) '' Icc (-1) (tracedChart p !₂[(i : ℝ) + 1, 0, 0] 2)

/-- The points of the traced tangle of a word that have labels in `s`, the labels being given at
the tops of the positions. -/
def tracedPart (p : ℕ) (w : BraidWord n) (f : ℕ → κ) (s : Set κ) : Set V :=
  (⋃ (q : Fin n) (_ : f q ∈ s), tracedChart p '' (BraidWord.strand w q '' Icc 0 1)) ∪
    (⋃ (q : Fin n) (_ : (q : ℕ) < p ∧ f q ∈ s), upperLine p q) ∪
    (⋃ (q : Fin n) (_ : (q : ℕ) < p ∧
        f (TracedBraid.strandPerm n (BraidGroup.ofWord w) q) ∈ s), lowerLine p q) ∪
    ⋃ (q : Fin n) (_ : p ≤ (q : ℕ) ∧ f q ∈ s), returnLoop p q

theorem mem_tracedPart {w : BraidWord n} {f : ℕ → κ} {s : Set κ} {x : V} :
    x ∈ tracedPart p w f s ↔
      (∃ q : Fin n, f q ∈ s ∧ x ∈ tracedChart p '' (BraidWord.strand w q '' Icc 0 1)) ∨
      (∃ q : Fin n, ((q : ℕ) < p ∧ f q ∈ s) ∧ x ∈ upperLine p q) ∨
      (∃ q : Fin n, ((q : ℕ) < p ∧
        f (TracedBraid.strandPerm n (BraidGroup.ofWord w) q) ∈ s) ∧ x ∈ lowerLine p q) ∨
      ∃ q : Fin n, (p ≤ (q : ℕ) ∧ f q ∈ s) ∧ x ∈ returnLoop p q := by
  simp only [tracedPart, mem_union, mem_iUnion, exists_prop, or_assoc]

/-- A diffeomorphism that is the identity outside the box of `p` slots carries each part of the
tangle of `v` to that of `w`. -/
def TracedCarries (p : ℕ) (v : BraidWord n) (f : ℕ → κ) (w : BraidWord m) (g : ℕ → κ) : Prop :=
  ∃ Φ : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V,
    (∀ x ∉ slotBox p, Φ x = x) ∧ ∀ s : Set κ, Φ '' tracedPart p v f s = tracedPart p w g s

theorem TracedCarries.symm {v : BraidWord n} {f : ℕ → κ} {w : BraidWord m} {g : ℕ → κ}
    (h : TracedCarries p v f w g) : TracedCarries p w g v f := by
  obtain ⟨Φ, hout, hΦ⟩ := h
  refine ⟨Φ.symm, fun x hx => ?_, fun s => ?_⟩
  · conv_lhs => rw [← hout x hx]
    exact Φ.symm_apply_apply x
  · rw [← hΦ s, image_image]
    simp

theorem TracedCarries.trans {l : ℕ} {u : BraidWord l} {e : ℕ → κ} {v : BraidWord n} {f : ℕ → κ}
    {w : BraidWord m} {g : ℕ → κ} (h : TracedCarries p u e v f) (h' : TracedCarries p v f w g) :
    TracedCarries p u e w g := by
  obtain ⟨Φ, hout, hΦ⟩ := h
  obtain ⟨Ψ, hout', hΨ⟩ := h'
  refine ⟨Φ.trans Ψ, fun x hx => ?_, fun s => ?_⟩
  · simp [hout x hx, hout' x hx]
  · rw [show ⇑(Φ.trans Ψ) = Ψ ∘ Φ from rfl, image_comp, hΦ s, hΨ s]

end Canon.SlabTangle
