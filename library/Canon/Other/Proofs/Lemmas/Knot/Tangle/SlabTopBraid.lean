import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabNumbering
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabStraightening
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Exchanging ends below the top face

Below the top face each top end of a slab band is sheared to a new first coordinate, and pushed
to the front or to the back on the way, so that ends that change places cross. The shears keep the
level, so the band stays embedded and its field, pushed by them, stays independent.
-/

noncomputable section

open scoped ContDiff
open Set Filter Topology Function

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n m a l : ℕ} {η : ℝ}

/-- The progress of the exchange at a level: `0` up to `1 - 3η/4` and `1` from `1 - η/2` on. -/
def braidProfile (η z : ℝ) : ℝ := Real.smoothTransition (4 * ((z - (1 - η)) / η) - 1)

/-- The depth of the exchange at a level: positive while it is in progress. -/
def braidBump (η z : ℝ) : ℝ :=
  Real.smoothTransition (8 * ((z - (1 - η)) / η) - 1) *
    Real.smoothTransition (7 - 8 * ((z - (1 - η)) / η))

lemma contDiff_braidProfile (η : ℝ) : ContDiff ℝ ∞ (braidProfile η) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul ((contDiff_id.sub contDiff_const).div_const η)).sub contDiff_const)

lemma contDiff_braidBump (η : ℝ) : ContDiff ℝ ∞ (braidBump η) := by
  have h : ContDiff ℝ ∞ fun z : ℝ => 8 * ((z - (1 - η)) / η) :=
    contDiff_const.mul ((contDiff_id.sub contDiff_const).div_const η)
  exact (Real.smoothTransition.contDiff.comp (h.sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub h))

lemma braidProfile_mem (η z : ℝ) : braidProfile η z ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma braidBump_nonneg (η z : ℝ) : 0 ≤ braidBump η z :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

lemma braid_eq_zero (hη : 0 < η) {z : ℝ} (hz : z ≤ 1 - 7 * η / 8) :
    braidProfile η z = 0 ∧ braidBump η z = 0 := by
  have h : (z - (1 - η)) / η ≤ 1 / 8 := by rw [div_le_iff₀ hη]; linarith
  constructor
  · exact Real.smoothTransition.zero_of_nonpos (by linarith)
  · rw [braidBump, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

lemma braid_top (hη : 0 < η) {z : ℝ} (hz : 1 - η / 8 ≤ z) :
    braidProfile η z = 1 ∧ braidBump η z = 0 := by
  have h : 7 / 8 ≤ (z - (1 - η)) / η := by rw [le_div_iff₀ hη]; linarith
  constructor
  · exact Real.smoothTransition.one_of_one_le (by linarith)
  · rw [braidBump, Real.smoothTransition.zero_of_nonpos (x := 7 - _) (by linarith), mul_zero]

/-- While the exchange is in progress the depth is full. -/
lemma braidBump_eq_one {z : ℝ} (h₀ : braidProfile η z ≠ 0) (h₁ : braidProfile η z ≠ 1) :
    braidBump η z = 1 := by
  have ha : 0 < 4 * ((z - (1 - η)) / η) - 1 :=
    not_le.1 fun h => h₀ (Real.smoothTransition.zero_of_nonpos h)
  have hb : 4 * ((z - (1 - η)) / η) - 1 < 1 :=
    not_le.1 fun h => h₁ (Real.smoothTransition.one_of_one_le h)
  rw [braidBump, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]

/-- The displacement at a level of an end moved by `d` and pushed towards `s`. -/
def endShear (η d s z : ℝ) : E := !₂[braidProfile η z * d, braidBump η z * s, 0]

/-- The derivative of the displacement in the level. -/
def endShearDeriv (η d s z : ℝ) : E :=
  !₂[deriv (braidProfile η) z * d, deriv (braidBump η) z * s, 0]

lemma hasDerivAt_endShear (η d s z : ℝ) :
    HasDerivAt (endShear η d s) (endShearDeriv η d s z) z := by
  have h1 : HasDerivAt (fun z => (braidProfile η z * d) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      ((deriv (braidProfile η) z * d) • EuclideanSpace.single (0 : Fin 3) 1) z :=
    (((contDiff_braidProfile η).differentiable (by simp) z).hasDerivAt.mul_const d).smul_const _
  have h2 : HasDerivAt (fun z => (braidBump η z * s) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
      ((deriv (braidBump η) z * s) • EuclideanSpace.single (1 : Fin 3) 1) z :=
    (((contDiff_braidBump η).differentiable (by simp) z).hasDerivAt.mul_const s).smul_const _
  have e : ∀ x y : ℝ, (!₂[x, y, 0] : E) =
      x • EuclideanSpace.single (0 : Fin 3) 1 + y • EuclideanSpace.single (1 : Fin 3) 1 :=
    fun x y => by ext j; fin_cases j <;> simp
  unfold endShear endShearDeriv
  simp only [e]
  exact h1.add h2

lemma contDiff_endShear (η : ℝ) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => endShear η q.1 q.2.1 q.2.2) ∧
      ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => endShearDeriv η q.1 q.2.1 q.2.2 := by
  have hz : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.2 := contDiff_snd.comp contDiff_snd
  have hs : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.1 := contDiff_fst.comp contDiff_snd
  constructor <;> refine contDiff_euclidean.2 fun j => ?_ <;> fin_cases j
  exacts [((contDiff_braidProfile η).comp hz).mul contDiff_fst,
    ((contDiff_braidBump η).comp hz).mul hs, contDiff_const,
    (((contDiff_infty_iff_deriv.1 (contDiff_braidProfile η)).2).comp hz).mul contDiff_fst,
    (((contDiff_infty_iff_deriv.1 (contDiff_braidBump η)).2).comp hz).mul hs, contDiff_const]

/-- Below the exchange nothing moves. -/
lemma endShear_eq_zero (hη : 0 < η) (d s : ℝ) {z : ℝ} (hz : z < 1 - 7 * η / 8) :
    endShear η d s z = 0 ∧ endShearDeriv η d s z = 0 := by
  have hev : ∀ᶠ w in 𝓝 z, braidProfile η w = 0 ∧ braidBump η w = 0 :=
    eventually_of_mem (Iio_mem_nhds hz) fun w hw => braid_eq_zero hη (le_of_lt hw)
  have h1 : deriv (braidProfile η) z = 0 := by
    rw [EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)) (hev.mono fun w h => h.1)]
    simp
  have h2 : deriv (braidBump η) z = 0 := by
    rw [EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)) (hev.mono fun w h => h.2)]
    simp
  obtain ⟨h3, h4⟩ := braid_eq_zero hη hz.le
  constructor <;> ext j <;> fin_cases j <;> simp [endShear, endShearDeriv, h1, h2, h3, h4]

/-- Above the exchange it is complete. -/
lemma endShear_eq_top (hη : 0 < η) (d s : ℝ) {z : ℝ} (hz : 1 - η / 8 < z) :
    endShear η d s z = EuclideanSpace.single 0 d ∧ endShearDeriv η d s z = 0 := by
  have hev : ∀ᶠ w in 𝓝 z, braidProfile η w = 1 ∧ braidBump η w = 0 :=
    eventually_of_mem (Ioi_mem_nhds hz) fun w hw => braid_top hη (le_of_lt hw)
  have h1 : deriv (braidProfile η) z = 0 := by
    rw [EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ)) (hev.mono fun w h => h.1)]
    simp
  have h2 : deriv (braidBump η) z = 0 := by
    rw [EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)) (hev.mono fun w h => h.2)]
    simp
  obtain ⟨h3, h4⟩ := braid_top hη hz.le
  constructor <;> ext j <;> fin_cases j <;> simp [endShear, endShearDeriv, h1, h2, h3, h4]

open Classical in
/-- The parameters of the shear that acts at a parameter of an arc: the change of the first
coordinate and the direction of the push. -/
def shearData (e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m) (T sgn : Fin a × Fin 2 → ℝ)
    (γ : Fin a ⊕ Fin l → ℝ → E) (i : Fin a) (t : ℝ) : ℝ × ℝ :=
  ∑ b : Fin 2, if (e (i, b)).isRight ∧ slabEndParam b t < 1 / 2 then
    (T (i, b) - γ (.inl i) ((b : ℕ) : ℝ) 0, sgn (i, b)) else 0

/-- The curves with the top ends exchanged. -/
def topBraidCurve (e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m) (η : ℝ) (T sgn : Fin a × Fin 2 → ℝ)
    (γ : Fin a ⊕ Fin l → ℝ → E) : Fin a ⊕ Fin l → ℝ → E
  | .inl i, t => γ (.inl i) t +
      endShear η (shearData e T sgn γ i t).1 (shearData e T sgn γ i t).2 (γ (.inl i) t 2)
  | .inr i, t => γ (.inr i) t

/-- The fields pushed by the shears. -/
def topBraidField (e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m) (η : ℝ) (T sgn : Fin a × Fin 2 → ℝ)
    (γ W : Fin a ⊕ Fin l → ℝ → E) : Fin a ⊕ Fin l → ℝ → E
  | .inl i, t => W (.inl i) t + W (.inl i) t 2 •
      endShearDeriv η (shearData e T sgn γ i t).1 (shearData e T sgn γ i t).2 (γ (.inl i) t 2)
  | .inr i, t => W (.inr i) t

/-- The hypotheses of an exchange: near the top there are only the last pieces of the top ends,
and these, sheared, stay apart. -/
structure IsBraidZone (e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m) (η : ℝ) (T sgn : Fin a × Fin 2 → ℝ)
    (γ : Fin a ⊕ Fin l → ℝ → E) : Prop where
  pos : 0 < η
  zone : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, 1 - η < γ (.inl i) t 2 →
    ∃ b : Fin 2, (e (i, b)).isRight ∧ slabEndParam b t < 1 / 2
  circle : ∀ i t, γ (.inr i) t 2 ≤ 1 - η
  apart : ∀ i j (b b' : Fin 2), ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, (i, b) ≠ (j, b') →
    (e (i, b)).isRight → (e (j, b')).isRight → slabEndParam b s < 1 / 2 →
    slabEndParam b' t < 1 / 2 → 1 - η < γ (.inl i) s 2 → γ (.inl j) t 2 = γ (.inl i) s 2 →
    γ (.inl i) s + endShear η (T (i, b) - γ (.inl i) ((b : ℕ) : ℝ) 0) (sgn (i, b))
        (γ (.inl i) s 2) ≠
      γ (.inl j) t + endShear η (T (j, b') - γ (.inl j) ((b' : ℕ) : ℝ) 0) (sgn (j, b'))
        (γ (.inl i) s 2)

variable {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m} {T sgn : Fin a × Fin 2 → ℝ}
  {γ W : Fin a ⊕ Fin l → ℝ → E}

lemma shearData_eq {i : Fin a} {b : Fin 2} {t : ℝ} (hb : slabEndParam b t < 1 / 2) :
    shearData e T sgn γ i t =
      if (e (i, b)).isRight then (T (i, b) - γ (.inl i) ((b : ℕ) : ℝ) 0, sgn (i, b)) else 0 := by
  classical
  rw [shearData, Finset.sum_eq_single b (fun b' _ hb' => if_neg fun h => ?_) (by simp)]
  · simp only [hb, and_true]
  · linarith [slabEndParam_add_slabEndParam hb' t, h.2]

namespace IsBraidZone

/-- Sheared pieces within `μ` of their first coordinates and `ν` of the picture plane stay apart
if the ends that may meet stay more than `2μ` apart and those pushed apart by more than `2ν`. -/
lemma of_margin {μ ν : ℝ} (hη : 0 < η)
    (hzone : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, 1 - η < γ (.inl i) t 2 → ∃ b : Fin 2,
      (e (i, b)).isRight ∧ slabEndParam b t < 1 / 2 ∧
        |γ (.inl i) t 0 - γ (.inl i) ((b : ℕ) : ℝ) 0| ≤ μ ∧ |γ (.inl i) t 1| ≤ ν)
    (hcircle : ∀ i t, γ (.inr i) t 2 ≤ 1 - η)
    (hgap : ∀ p q, p ≠ q → (e p).isRight → (e q).isRight → ∀ x ∈ Icc (0 : ℝ) 1,
      (sgn p = sgn q ∨ x = 0 ∨ x = 1) → 2 * μ < |(1 - x) * (γ (.inl p.1) ((p.2 : ℕ) : ℝ) 0 -
        γ (.inl q.1) ((q.2 : ℕ) : ℝ) 0) + x * (T p - T q)|)
    (hpush : ∀ p q, (e p).isRight → (e q).isRight → sgn p ≠ sgn q → 2 * ν < |sgn p - sgn q|) :
    IsBraidZone e η T sgn γ := by
  refine ⟨hη, fun i t ht h => (hzone i t ht h).imp fun b hb => ⟨hb.1, hb.2.1⟩, hcircle,
    fun i j b b' s hs t ht hne hr hr' hb hb' hz hz' he => ?_⟩
  have hone : ∀ (i : Fin a) (b : Fin 2) s, s ∈ Icc (0 : ℝ) 1 → slabEndParam b s < 1 / 2 →
      1 - η < γ (.inl i) s 2 → |γ (.inl i) s 0 - γ (.inl i) ((b : ℕ) : ℝ) 0| ≤ μ ∧
        |γ (.inl i) s 1| ≤ ν := fun i b s hs hb hz => by
    obtain ⟨c, -, hc, hX, hY⟩ := hzone i s hs hz
    obtain rfl : c = b := by
      by_contra hcb
      linarith [slabEndParam_add_slabEndParam hcb s]
    exact ⟨hX, hY⟩
  obtain ⟨hX, hY⟩ := hone i b s hs hb hz
  obtain ⟨hX', hY'⟩ := hone j b' t ht hb' (hz'.symm ▸ hz)
  set τ := braidProfile η (γ (.inl i) s 2) with hτdef
  have e0 := congrArg (fun x : E => x 0) he
  have e1 := congrArg (fun x : E => x 1) he
  simp [endShear, ← hτdef] at e0 e1
  have hne' : sgn (i, b) = sgn (j, b') ∨ τ = 0 ∨ τ = 1 → False := fun hor => by
    have hg := hgap (i, b) (j, b') hne hr hr' τ (braidProfile_mem _ _) hor
    simp only at hg
    rw [show (1 - τ) * (γ (.inl i) ((b : ℕ) : ℝ) 0 - γ (.inl j) ((b' : ℕ) : ℝ) 0) +
        τ * (T (i, b) - T (j, b')) = (γ (.inl j) t 0 - γ (.inl j) ((b' : ℕ) : ℝ) 0) -
          (γ (.inl i) s 0 - γ (.inl i) ((b : ℕ) : ℝ) 0) from by linarith] at hg
    linarith [abs_sub (γ (.inl j) t 0 - γ (.inl j) ((b' : ℕ) : ℝ) 0)
      (γ (.inl i) s 0 - γ (.inl i) ((b : ℕ) : ℝ) 0)]
  have hsg : sgn (i, b) ≠ sgn (j, b') := fun h => hne' (.inl h)
  rw [braidBump_eq_one (fun h => hne' (.inr (.inl h))) fun h => hne' (.inr (.inr h)),
    one_mul, one_mul] at e1
  have := hpush (i, b) (j, b') hr hr' hsg
  rw [show sgn (i, b) - sgn (j, b') = γ (.inl j) t 1 - γ (.inl i) s 1 by linarith] at this
  linarith [abs_sub (γ (.inl j) t 1) (γ (.inl i) s 1)]

/-- Around each parameter of an arc one shear acts. -/
lemma exists_shear (hz : IsBraidZone e η T sgn γ) (h : IsSlabBand e γ W) (i : Fin a) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ d s, ∀ᶠ x in 𝓝[Icc 0 1] t,
      topBraidCurve e η T sgn γ (.inl i) x = γ (.inl i) x + endShear η d s (γ (.inl i) x 2) ∧
      topBraidField e η T sgn γ W (.inl i) x =
        W (.inl i) x + W (.inl i) x 2 • endShearDeriv η d s (γ (.inl i) x 2) := by
  by_cases hb : ∃ b : Fin 2, slabEndParam b t < 1 / 2
  · obtain ⟨b, hb⟩ := hb
    refine ⟨(shearData e T sgn γ i t).1, (shearData e T sgn γ i t).2, ?_⟩
    filter_upwards [nhdsWithin_le_nhds
      ((contDiff_slabEndParam b).continuous.continuousAt.eventually_lt continuousAt_const hb)]
      with x hx
    simp only [topBraidCurve, topBraidField, shearData_eq hx, shearData_eq hb]
    exact ⟨trivial, trivial⟩
  · have hzt : γ (.inl i) t 2 < 1 - 7 * η / 8 := by
      by_contra hge
      obtain ⟨b, -, hb'⟩ := hz.zone i t ht (by linarith [hz.pos, not_lt.1 hge])
      exact hb ⟨b, hb'⟩
    have hc : ContinuousWithinAt (fun x => γ (.inl i) x 2) (Icc (0 : ℝ) 1) t :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousAt.comp_continuousWithinAt
        ((h.smooth (.inl i)).continuousOn t ht)
    refine ⟨0, 0, ?_⟩
    filter_upwards [hc.tendsto.eventually_lt_const hzt] with x hx
    simp [topBraidCurve, topBraidField, endShear_eq_zero hz.pos _ _ hx]

/-- At an end the shear is complete. -/
lemma topBraidCurve_end (hz : IsBraidZone e η T sgn γ) (h : IsSlabBand e γ W) (i : Fin a)
    (b : Fin 2) :
    topBraidCurve e η T sgn γ (.inl i) ((b : ℕ) : ℝ) 0 =
        (if (e (i, b)).isRight then T (i, b) else γ (.inl i) ((b : ℕ) : ℝ) 0) ∧
      topBraidCurve e η T sgn γ (.inl i) ((b : ℕ) : ℝ) 1 = γ (.inl i) ((b : ℕ) : ℝ) 1 ∧
      topBraidCurve e η T sgn γ (.inl i) ((b : ℕ) : ℝ) 2 = γ (.inl i) ((b : ℕ) : ℝ) 2 ∧
      topBraidField e η T sgn γ W (.inl i) ((b : ℕ) : ℝ) = W (.inl i) ((b : ℕ) : ℝ) := by
  simp only [topBraidCurve, topBraidField, shearData_eq (b := b) (show slabEndParam b ((b : ℕ) : ℝ)
    < 1 / 2 by simp), (h.end_field i b).1, zero_smul, add_zero]
  cases hr : (e (i, b)).isRight
  · simp [endShear]
  · have h2 : γ (.inl i) ((b : ℕ) : ℝ) 2 = 1 := by
      rw [h.end_height, tangleBoundaryPoint_two, hr]; simp
    obtain ⟨h1, h1'⟩ := braid_top hz.pos (z := γ (.inl i) ((b : ℕ) : ℝ) 2)
      (by linarith [hz.pos])
    simp [endShear, h1, h1']

end IsBraidZone

/-- The exchange gives a slab band, the ends numbered in their new order. -/
theorem IsSlabBand.topBraid {n' m' : ℕ} (h : IsSlabBand e γ W)
    (hz : IsBraidZone e η T sgn γ) {e' : Fin a × Fin 2 ≃ Fin n' ⊕ Fin m'}
    (he : IsEndNumbering (fun p => (e p).isRight)
      (fun p => if (e p).isRight then T p else γ (.inl p.1) ((p.2 : ℕ) : ℝ) 0) e') :
    IsSlabBand e' (topBraidCurve e η T sgn γ) (topBraidField e η T sgn γ W) := by
  have hlevel : ∀ i t, topBraidCurve e η T sgn γ (.inl i) t 2 = γ (.inl i) t 2 := fun i t => by
    simp [topBraidCurve, endShear]
  have hlow : ∀ i t, γ (.inl i) t 2 ≤ 1 - η →
      topBraidCurve e η T sgn γ (.inl i) t = γ (.inl i) t := fun i t hle => by
    obtain ⟨h1, h2⟩ := braid_eq_zero hz.pos (z := γ (.inl i) t 2) (by linarith [hz.pos])
    ext j
    fin_cases j <;> simp [topBraidCurve, endShear, h1, h2]
  have hderiv : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∃ u : E, u 2 = 0 ∧
      HasDerivWithinAt (topBraidCurve e η T sgn γ (.inl i))
        (derivWithin (γ (.inl i)) (Icc 0 1) t + derivWithin (γ (.inl i)) (Icc 0 1) t 2 • u)
        (Icc 0 1) t ∧
      topBraidField e η T sgn γ W (.inl i) t = W (.inl i) t + W (.inl i) t 2 • u := by
    intro i t ht
    obtain ⟨d, s, hev⟩ := hz.exists_shear h i ht
    have hγ := ((h.smooth (.inl i)).differentiableOn (by simp) t ht).hasDerivWithinAt
    have hsum : HasDerivWithinAt (fun x => γ (.inl i) x + endShear η d s (γ (.inl i) x 2))
        (derivWithin (γ (.inl i)) (Icc 0 1) t + derivWithin (γ (.inl i)) (Icc 0 1) t 2 •
          endShearDeriv η d s (γ (.inl i) t 2)) (Icc 0 1) t :=
      (hγ.add ((hasDerivAt_endShear η d s (γ (.inl i) t 2)).scomp_hasDerivWithinAt t
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivWithinAt t
          hγ)) :)
    exact ⟨endShearDeriv η d s (γ (.inl i) t 2), by simp [endShearDeriv],
      hsum.congr_of_eventuallyEq (hev.mono fun x hx => hx.1) (hev.self_of_nhdsWithin ht).1,
      (hev.self_of_nhdsWithin ht).2⟩
  have hsmooth : ∀ i, ContDiffOn ℝ ∞ (topBraidCurve e η T sgn γ (.inl i)) (Icc 0 1) ∧
      ContDiffOn ℝ ∞ (topBraidField e η T sgn γ W (.inl i)) (Icc 0 1) := by
    intro i
    have hzc : ContDiffOn ℝ ∞ (fun x => γ (.inl i) x 2) (Icc (0 : ℝ) 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp_contDiffOn (h.smooth (.inl i))
    have hwc : ContDiffOn ℝ ∞ (fun x => W (.inl i) x 2) (Icc (0 : ℝ) 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp_contDiffOn
        (h.smooth_field (.inl i))
    constructor <;> intro t ht <;> obtain ⟨d, s, hev⟩ := hz.exists_shear h i ht
    · exact (((h.smooth (.inl i)).add ((contDiff_endShear η).1.comp_contDiffOn
        ((contDiffOn_const (c := d)).prodMk ((contDiffOn_const (c := s)).prodMk hzc)))) t
        ht).congr_of_eventuallyEq (hev.mono fun x hx => hx.1) (hev.self_of_nhdsWithin ht).1
    · exact (((h.smooth_field (.inl i)).add
        (hwc.smul ((contDiff_endShear η).2.comp_contDiffOn
          ((contDiffOn_const (c := d)).prodMk ((contDiffOn_const (c := s)).prodMk hzc)))))
            t ht).congr_of_eventuallyEq (hev.mono fun x hx => hx.2) (hev.self_of_nhdsWithin ht).2
  have main : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      topBraidCurve e η T sgn γ (.inl i) s = topBraidCurve e η T sgn γ (.inl j) t →
        γ (.inl i) s = γ (.inl j) t := by
    intro i j s hs t ht he
    have hz' : γ (.inl i) s 2 = γ (.inl j) t 2 := by
      rw [← hlevel i s, ← hlevel j t, he]
    rcases le_or_gt (γ (.inl i) s 2) (1 - η) with hle | hlt
    · rwa [hlow i s hle, hlow j t (hz' ▸ hle)] at he
    obtain ⟨b, hbr, hb⟩ := hz.zone i s hs hlt
    obtain ⟨b', hbr', hb'⟩ := hz.zone j t ht (hz' ▸ hlt)
    simp only [topBraidCurve, shearData_eq hb, shearData_eq hb', hbr, hbr', if_true, ← hz'] at he
    by_cases hpq : (i, b) = (j, b')
    · cases hpq
      exact add_right_cancel he
    · exact absurd he (hz.apart i j b b' s hs t ht hpq hbr hbr' hb hb' hlt hz'.symm)
  have hcirc : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t,
      topBraidCurve e η T sgn γ (.inl i) s = γ (.inr j) t → γ (.inl i) s = γ (.inr j) t := by
    intro i j s _ t he
    have hle : γ (.inl i) s 2 ≤ 1 - η := by
      rw [← hlevel i s, he]; exact hz.circle j t
    rwa [hlow i s hle] at he
  exact
  { smooth := fun c => by
      rcases c with i | i
      exacts [(hsmooth i).1, h.smooth (.inr i)]
    smooth_field := fun c => by
      rcases c with i | i
      exacts [(hsmooth i).2, h.smooth_field (.inr i)]
    periodic := h.periodic
    periodic_field := h.periodic_field
    independent := fun c t ht => by
      rcases c with i | i
      · obtain ⟨u, hu, hv, hw⟩ := hderiv i t ht
        simp only [slabTimes, Sum.elim_inl] at ht ⊢
        rw [hv.derivWithin (uniqueDiffOn_Icc_zero_one t ht), hw]
        have hi := h.independent (.inl i) t ht
        simp only [slabTimes, Sum.elim_inl] at hi
        refine LinearIndependent.pair_iff.2 fun x y he => LinearIndependent.pair_iff.1 hi x y ?_
        have e2 := congrArg (fun z : E => z 2) he
        simp [hu] at e2
        calc x • derivWithin (γ (.inl i)) (Icc 0 1) t + y • W (.inl i) t
            = (x • (derivWithin (γ (.inl i)) (Icc 0 1) t +
                derivWithin (γ (.inl i)) (Icc 0 1) t 2 • u) +
              y • (W (.inl i) t + W (.inl i) t 2 • u)) -
              (x * derivWithin (γ (.inl i)) (Icc 0 1) t 2 + y * W (.inl i) t 2) • u := by module
          _ = 0 := by rw [he, e2, zero_smul, sub_zero]
      · exact h.independent (.inr i) t ht
    eq_imp := fun c d s hs t ht he => by
      rcases c with i | i <;> rcases d with j | j
      · exact h.eq_imp _ _ s hs t ht (main i j s hs t ht he)
      · exact h.eq_imp _ _ s hs t ht (hcirc i j s hs t he)
      · exact h.eq_imp _ _ s hs t ht (hcirc j i t ht s he.symm).symm
      · exact h.eq_imp _ _ s hs t ht he
    arc_mem_slab := fun i t ht => hlevel i t ▸ h.arc_mem_slab i t ht
    circle_mem_slab := h.circle_mem_slab
    end_height := fun i b => by
      rw [hlevel, h.end_height, tangleBoundaryPoint_two, tangleBoundaryPoint_two, he.isRight_eq]
    bottom_strictMono := fun j k hjk => by
      simp only [(hz.topBraidCurve_end h _ _).1]
      exact he.bottom_strictMono hjk
    top_strictMono := fun j k hjk => by
      simp only [(hz.topBraidCurve_end h _ _).1]
      exact he.top_strictMono hjk
    transverse := fun i b => by
      have hb : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp
      obtain ⟨u, hu, hv, -⟩ := hderiv i _ hb
      rw [hv.derivWithin (uniqueDiffOn_Icc_zero_one _ hb)]
      have hf : faceSign (e' (i, b)) = faceSign (e (i, b)) := by
        have h' := he.isRight_eq (i, b)
        revert h'
        rcases e (i, b) with x | x <;> rcases e' (i, b) with y | y <;> simp [faceSign]
      simpa [hu, hf] using h.transverse i b
    end_field := fun i b => by rw [(hz.topBraidCurve_end h i b).2.2.2]; exact h.end_field i b }

/-- The standard points are in the picture plane. -/
lemma tangleBoundaryPoint_one {n m : ℕ} (x : Fin n ⊕ Fin m) : tangleBoundaryPoint x 1 = 0 := by
  cases x <;> simp [tangleBoundaryPoint]

/-- An exchange of standard points to standard points keeps a straight band straight. -/
theorem IsStraightBand.topBraid {n' m' : ℕ} (h : IsStraightBand e γ W)
    (hz : IsBraidZone e η T sgn γ) {e' : Fin a × Fin 2 ≃ Fin n' ⊕ Fin m'}
    (hright : ∀ p, (e' p).isRight = (e p).isRight)
    (hT : ∀ p, tangleBoundaryPoint (e' p) 0 =
      if (e p).isRight then T p else tangleBoundaryPoint (e p) 0) :
    IsStraightBand e' (topBraidCurve e η T sgn γ) (topBraidField e η T sgn γ W) := by
  obtain ⟨η', hη', hs⟩ := h.straight
  have hX : ∀ p : Fin a × Fin 2,
      γ (.inl p.1) ((p.2 : ℕ) : ℝ) 0 = tangleBoundaryPoint (e p) 0 := fun p => by
    rw [(hs p.1 p.2 _ (by simpa using hη')).1]
    simp [endLine]
  have hmono : ∀ {x : Fin n' ⊕ Fin m'}, (if (e (e'.symm x)).isRight then T (e'.symm x) else
      γ (.inl (e'.symm x).1) (((e'.symm x).2 : ℕ) : ℝ) 0) = tangleBoundaryPoint x 0 := fun {x} => by
    rw [hX, ← hT, e'.apply_symm_apply]
  have hband := h.toIsSlabBand.topBraid hz (e' := e') ⟨hright, fun j k hjk => by
      simp only [hmono]; simpa [tangleBoundaryPoint] using hjk,
    fun j k hjk => by simp only [hmono]; simpa [tangleBoundaryPoint] using hjk⟩
  have hloc : ∀ i t, ∃ d s, ∀ᶠ x in 𝓝 t,
      topBraidCurve e η T sgn γ (.inl i) x = γ (.inl i) x + endShear η d s (γ (.inl i) x 2) ∧
      topBraidField e η T sgn γ W (.inl i) x =
        W (.inl i) x + W (.inl i) x 2 • endShearDeriv η d s (γ (.inl i) x 2) := by
    intro i t
    by_cases hb : ∃ b : Fin 2, slabEndParam b t < 1 / 2
    · obtain ⟨b, hb⟩ := hb
      refine ⟨(shearData e T sgn γ i t).1, (shearData e T sgn γ i t).2, ?_⟩
      filter_upwards [(contDiff_slabEndParam b).continuous.continuousAt.eventually_lt
        continuousAt_const hb] with x hx
      simp [topBraidCurve, topBraidField, shearData_eq hx, shearData_eq hb]
    · have h0 := not_exists.1 hb 0
      have h1 := not_exists.1 hb 1
      norm_num [slabEndParam, endDir] at h0 h1
      have ht : t = 1 / 2 := by linarith
      have hzt : γ (.inl i) t 2 < 1 - 7 * η / 8 := by
        by_contra hge
        obtain ⟨b, -, hb'⟩ := hz.zone i t ⟨by linarith, by linarith⟩
          (by linarith [hz.pos, not_lt.1 hge])
        exact hb ⟨b, hb'⟩
      refine ⟨0, 0, ?_⟩
      filter_upwards [((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
        (h.contDiff (.inl i)).continuous).continuousAt.eventually_lt continuousAt_const hzt]
        with x hx
      simp [topBraidCurve, topBraidField,
        endShear_eq_zero hz.pos _ _ (show γ (.inl i) x 2 < 1 - 7 * η / 8 from hx)]
  refine ⟨hband, fun c => ?_, fun c => ?_, min η' (min (η / 16) (1 / 4)),
    lt_min hη' (lt_min (by linarith [hz.pos]) (by norm_num)), fun i b t ht => ?_⟩
  · rcases c with i | i
    · refine contDiff_iff_contDiffAt.2 fun t => ?_
      obtain ⟨d, s, hev⟩ := hloc i t
      exact (((h.contDiff (.inl i)).add ((contDiff_endShear η).1.comp (contDiff_const.prodMk
        (contDiff_const.prodMk ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp
          (h.contDiff (.inl i))))))).contDiffAt).congr_of_eventuallyEq (hev.mono fun x hx => hx.1)
    · exact h.contDiff (.inr i)
  · rcases c with i | i
    · refine contDiff_iff_contDiffAt.2 fun t => ?_
      obtain ⟨d, s, hev⟩ := hloc i t
      exact (((h.contDiff_field (.inl i)).add
        (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp
          (h.contDiff_field (.inl i))).smul ((contDiff_endShear η).2.comp (contDiff_const.prodMk
        (contDiff_const.prodMk ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp
          (h.contDiff (.inl i)))))))).contDiffAt).congr_of_eventuallyEq
            (hev.mono fun x hx => hx.2)
    · exact h.contDiff_field (.inr i)
  · have hm := lt_min_iff.1 ht
    have hm' := lt_min_iff.1 hm.2
    have hb : slabEndParam b t < 1 / 2 := by linarith [slabEndParam_le_of_abs hm'.2]
    obtain ⟨e₁, e₂⟩ := hs i b t hm.1
    have hd : endShear η (shearData e T sgn γ i t).1 (shearData e T sgn γ i t).2
          (γ (.inl i) t 2) =
        EuclideanSpace.single 0
          (tangleBoundaryPoint (e' (i, b)) 0 - tangleBoundaryPoint (e (i, b)) 0) ∧
        W (.inl i) t 2 = 0 := by
      refine ⟨?_, by simp [e₂, sightVector]⟩
      rw [shearData_eq hb, hT]
      cases hr : (e (i, b)).isRight
      · ext j; fin_cases j <;> simp [endShear]
      · have hz' : 1 - η / 8 < γ (.inl i) t 2 := by
          have hf : faceSign (e (i, b)) = -1 := by
            revert hr; cases e (i, b) <;> simp [faceSign]
          simp [e₁, endLine, tangleBoundaryPoint_two, hr, hf]
          linarith [slabEndParam_le_of_abs hm'.1, hz.pos]
        simp only [if_true, ← hX (i, b)]
        exact (endShear_eq_top hz.pos _ _ hz').1
    have hf : faceSign (e' (i, b)) = faceSign (e (i, b)) := by
      have h' := hright (i, b)
      revert h'
      rcases e (i, b) with x | x <;> rcases e' (i, b) with y | y <;> simp [faceSign]
    refine ⟨?_, by simp [topBraidField, e₂, sightVector]⟩
    rw [topBraidCurve, hd.1, e₁]
    have h1 := tangleBoundaryPoint_one (e (i, b))
    have h1' := tangleBoundaryPoint_one (e' (i, b))
    ext j
    fin_cases j <;> simp [endLine, hf, tangleBoundaryPoint_two, hright (i, b), h1, h1']

end Canon
