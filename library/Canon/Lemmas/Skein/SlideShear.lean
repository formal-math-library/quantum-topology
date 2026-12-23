/-
A compactly supported isotopy of `ℝ³` that carries the slide strip on one side of the third
coordinate axis to the slide strip on the other side.
-/
import Canon.Skein.Relative
import Canon.Lemmas.Skein.Fibred.CompactIsotopy
import Canon.Lemmas.Skein.Projections
import Canon.Lemmas.Skein.Pictures
import Canon.Lemmas.Analysis.SmoothWave
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Sliding a strip across the axis of the standard ball

The two strips `Skein.slideStrip (-1)` and `Skein.slideStrip 1` of an arc slide pass on opposite
sides of the third coordinate axis of `ℝ³`.  This file constructs a compactly supported isotopy
of `ℝ³`, supported in the interior of the standard ball, whose last map carries the part of the
first strip in the standard ball onto the part of the second.  The isotopy is a composite of
`120` equal shears in the direction of the second coordinate, each of which moves the points of
the strips by `plateau x / 60`: a single shear of this shape which moved the strip across the
axis would not be injective inside the ball.

## Main results

* `Skein.Fibred.isCompactIsotopy_add_smul`: a family of shears `x ↦ x + c s x • e` whose
  coefficient varies slowly along the lines of direction `e` is a compactly supported isotopy.
* `Skein.Fibred.IsCompactIsotopy.iterate`: the iterates of the maps of a compactly supported
  isotopy form a compactly supported isotopy.
* `Skein.exists_isCompactIsotopy_slideStrip`: the isotopy that slides the strip across the axis.
-/

open scoped ContDiff Topology

open Set

noncomputable section

namespace Skein

open BallStandard

namespace Fibred

/-- A family of shears `x ↦ x + c s x • e` of `ℝ³` is a compactly supported isotopy, if the
coefficient `c` is smooth in the time and the point, vanishes at the time `0` and outside a
compact set, and along every line of direction `e` has a derivative of absolute value at most
`1 / 2`. -/
theorem isCompactIsotopy_add_smul {c : ℝ → E3 → ℝ} {e : E3} {K : Set E3}
    (hc : ContDiff ℝ ∞ fun z : ℝ × E3 => c z.1 z.2) (h0 : ∀ x, c 0 x = 0)
    (hline : ∀ s x t, ∃ d : ℝ, HasDerivAt (fun τ : ℝ => c s (x + τ • e)) d t ∧ |d| ≤ 1 / 2)
    (hK : IsCompact K) (hsupp : ∀ s x, x ∉ K → c s x = 0) :
    IsCompactIsotopy (fun s x => x + c s x • e) K := by
  have hsub : ∀ s x t, |c s (x + t • e) - c s x| ≤ 1 / 2 * |t| := by
    intro s x t
    choose d hd hd' using fun τ => hline s x τ
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun τ : ℝ => c s (x + τ • e)) (f' := d) (s := univ)
      (fun τ _ => (hd τ).hasDerivWithinAt) (fun τ _ => by simpa using hd' τ) convex_univ
      (mem_univ (0 : ℝ)) (mem_univ t)
    simpa using h
  refine isCompactIsotopy_of_injective ?_ ?_ ?_ ?_ hK ?_
  · exact contDiff_snd.add (hc.smul contDiff_const)
  · intro x
    simp [h0]
  · intro s x y hxy
    have hxy' : x + c s x • e = y + c s y • e := hxy
    have hy : y = x + (c s x - c s y) • e := by
      rw [sub_smul, ← add_sub_assoc, hxy', add_sub_cancel_right]
    have h := hsub s x (c s x - c s y)
    rw [← hy, abs_sub_comm] at h
    have hz : c s x - c s y = 0 :=
      abs_eq_zero.1 (by linarith [abs_nonneg (c s x - c s y)])
    rw [hy, hz, zero_smul, add_zero]
  · intro s x
    have hcs : DifferentiableAt ℝ (c s) x :=
      (hc.comp (contDiff_const.prodMk contDiff_id) :
        ContDiff ℝ ∞ fun x : E3 => c s x).differentiable (by simp) x
    have hD : HasFDerivAt (fun x => x + c s x • e)
        (ContinuousLinearMap.id ℝ E3 + (fderiv ℝ (c s) x).smulRight e) x :=
      (hasFDerivAt_id x).add (hcs.hasFDerivAt.smul_const e)
    obtain ⟨d, hd, hd'⟩ := hline s x 0
    have hde : fderiv ℝ (c s) x e = d := by
      have hl : HasDerivAt (fun τ : ℝ => x + τ • e) e 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
      have hc' : HasFDerivAt (c s) (fderiv ℝ (c s) x) (x + (0 : ℝ) • e) := by
        rw [zero_smul, add_zero]
        exact hcs.hasFDerivAt
      exact (hc'.comp_hasDerivAt (0 : ℝ) hl).unique hd
    rw [hD.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hv' : v + fderiv ℝ (c s) x v • e = 0 := hv
    have hv2 : v = -(fderiv ℝ (c s) x v) • e := by
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left hv'
    have ha : fderiv ℝ (c s) x v * (1 + d) = 0 := by
      have h1 := congrArg (fderiv ℝ (c s) x) hv2
      rw [map_smul, hde, smul_eq_mul] at h1
      linarith
    have hd1 : 1 + d ≠ 0 := by
      have := abs_le.1 hd'
      linarith
    rw [hv2, (mul_eq_zero.1 ha).resolve_right hd1, neg_zero, zero_smul]
  · intro s x hx
    rw [hsupp s x hx, zero_smul, add_zero]

/-- The iterates of the maps of a compactly supported isotopy form a compactly supported
isotopy, with the same support. -/
theorem IsCompactIsotopy.iterate {D : ℝ → E3 → E3} {K : Set E3} (h : IsCompactIsotopy D K)
    (n : ℕ) : IsCompactIsotopy (fun s => (D s)^[n]) K := by
  obtain ⟨hsm, h0, hbij, hder, hK, hsupp⟩ := h
  induction n with
  | zero =>
    exact ⟨contDiff_snd, fun x => rfl, fun s => Function.bijective_id,
      fun s x => ⟨ContinuousLinearEquiv.refl ℝ E3, hasFDerivAt_id x⟩, hK, fun s x _ => rfl⟩
  | succ n ih =>
    obtain ⟨hsm', h0', hbij', hder', -, hsupp'⟩ := ih
    refine ⟨?_, fun x => ?_, fun s => ?_, fun s x => ?_, hK, fun s x hx => ?_⟩
    · have he : (fun z : ℝ × E3 => (D z.1)^[n + 1] z.2) =
          fun z => (D z.1)^[n] (D z.1 z.2) := by
        funext z
        rw [Function.iterate_succ_apply]
      rw [he]
      exact hsm'.comp (contDiff_fst.prodMk hsm)
    · show (D 0)^[n + 1] x = x
      rw [Function.iterate_succ_apply, h0]
      exact h0' x
    · show Function.Bijective (D s)^[n + 1]
      rw [Function.iterate_succ]
      exact (hbij' s).comp (hbij s)
    · obtain ⟨f', hf'⟩ := hder s x
      obtain ⟨g', hg'⟩ := hder' s (D s x)
      refine ⟨f'.trans g', ?_⟩
      show HasFDerivAt (D s)^[n + 1] _ x
      rw [Function.iterate_succ]
      exact hg'.comp x hf'
    · show (D s)^[n + 1] x = x
      rw [Function.iterate_succ_apply, hsupp s x hx]
      exact hsupp' s x hx

end Fibred

/-- The derivative of the function `Skein.plateau`. -/
theorem hasDerivAt_plateau (v : ℝ) :
    HasDerivAt plateau (deriv Real.smoothTransition (2 - v * v) * -(2 * v)) v := by
  have h1 : HasDerivAt (fun x : ℝ => 2 - x * x) (-(2 * v)) v := by
    have h2 := ((hasDerivAt_id v).mul (hasDerivAt_id v)).const_sub 2
    have h3 : -(1 * id v + id v * 1) = -(2 * v) := by
      simp only [id]
      ring
    rw [h3] at h2
    exact h2
  exact (Real.hasDerivAt_smoothTransition _).comp v h1

/-- The derivative of the function `Skein.plateau` is at most `45` in absolute value. -/
theorem abs_deriv_plateau_le (v : ℝ) :
    |deriv Real.smoothTransition (2 - v * v) * -(2 * v)| ≤ 45 := by
  by_cases hv : 2 ≤ v * v
  · rw [Real.deriv_smoothTransition_of_nonpos (by linarith), zero_mul, abs_zero]
    norm_num
  · rw [not_le] at hv
    have hv2 : |v| ≤ 3 / 2 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    rw [abs_mul, abs_neg, abs_mul, abs_two,
      abs_of_nonneg (Real.deriv_smoothTransition_nonneg _)]
    have h15 := Real.deriv_smoothTransition_le (2 - v * v)
    have h0 := Real.deriv_smoothTransition_nonneg (2 - v * v)
    nlinarith [abs_nonneg v]

/-- The coefficient of the small shear in the direction of the second coordinate: at the time
`1`, on the plane `z = 0` and where `|y| ≤ 3 / 2`, it is `plateau x / 60`; it vanishes outside
the cube of half-width `5 / 2`. -/
def slideCoeff (s : ℝ) (p : E3) : ℝ :=
  Real.smoothTransition s / 60 * (plateau (p 0) * plateau (p 2) * plateau (2 * p 1 / 3))

/-- The coefficient of the small shear is smooth in the time and the point. -/
theorem contDiff_slideCoeff : ContDiff ℝ ∞ fun z : ℝ × E3 => slideCoeff z.1 z.2 := by
  have hk : ∀ k : Fin 3, ContDiff ℝ ∞ fun z : ℝ × E3 => z.2 k := fun k =>
    (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).contDiff.comp contDiff_snd
  have hpl : ContDiff ℝ ∞ plateau :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.mul contDiff_id))
  unfold slideCoeff
  exact ((Real.smoothTransition.contDiff.comp contDiff_fst).div_const 60).mul
    (((hpl.comp (hk 0)).mul (hpl.comp (hk 2))).mul
      (hpl.comp ((contDiff_const.mul (hk 1)).div_const 3)))

/-- The coefficient of the small shear vanishes outside the cube of half-width `5 / 2`. -/
theorem slideCoeff_of_notMem (s : ℝ) {p : E3} (hp : p ∉ centredCube (5 / 2)) :
    slideCoeff s p = 0 := by
  have hz : ∀ x : ℝ, 2 ≤ x * x → plateau x = 0 := fun x hx =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hp' : ¬ ∀ k : Fin 3, |p k| ≤ 5 / 2 := hp
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ] at hp'
  simp only [Fin.forall_fin_zero, and_true, not_and_or, not_le] at hp'
  unfold slideCoeff
  have hsq : ∀ x : ℝ, 5 / 2 < |x| → 25 / 4 < x * x := fun x hx => by
    rcases lt_abs.1 hx with h | h <;> nlinarith
  rcases hp' with h | h | h
  · rw [hz _ (by linarith [hsq _ h]), zero_mul, zero_mul, mul_zero]
  · have h1 : p 1 = p (Fin.succ 0) := rfl
    rw [hz (2 * p 1 / 3) (by rw [h1]; nlinarith [hsq _ h]), mul_zero, mul_zero]
  · have h2 : p 2 = p (Fin.succ (Fin.succ 0)) := rfl
    rw [hz (p 2) (by rw [h2]; linarith [hsq _ h]), mul_zero, zero_mul, mul_zero]

/-- The small shears `x ↦ x + slideCoeff s x • e₂` form a compactly supported isotopy, supported
in the cube of half-width `5 / 2`. -/
theorem isCompactIsotopy_slideCoeff :
    Fibred.IsCompactIsotopy
      (fun s x => x + slideCoeff s x • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
      (centredCube (5 / 2)) := by
  refine Fibred.isCompactIsotopy_add_smul contDiff_slideCoeff (fun x => ?_) (fun s x t => ?_)
    (isCompact_centredCube (by norm_num)) fun s x hx => slideCoeff_of_notMem s hx
  · unfold slideCoeff
    rw [Real.smoothTransition.zero, zero_div, zero_mul]
  · have hfun : (fun τ : ℝ => slideCoeff s (x + τ • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) =
        fun τ : ℝ => Real.smoothTransition s / 60 *
          (plateau (x 0) * plateau (x 2) * plateau (2 * (x 1 + τ) / 3)) := by
      funext τ
      simp [slideCoeff]
    have hin : HasDerivAt (fun τ : ℝ => 2 * (x 1 + τ) / 3) (2 / 3) t := by
      have h1 := (((hasDerivAt_id t).const_add (x 1)).const_mul 2).div_const 3
      simpa using h1
    have hpl := (hasDerivAt_plateau (2 * (x 1 + t) / 3)).comp t hin
    refine ⟨_, hfun ▸ (hpl.const_mul (plateau (x 0) * plateau (x 2))).const_mul
      (Real.smoothTransition s / 60), ?_⟩
    have hσ0 := Real.smoothTransition.nonneg s
    have hσ1 := Real.smoothTransition.le_one s
    have hA : plateau (x 0) ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    have hB : plateau (x 2) ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    have hd := abs_deriv_plateau_le (2 * (x 1 + t) / 3)
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (div_nonneg hσ0 (by norm_num)),
      abs_of_nonneg hA.1, abs_of_nonneg hB.1, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
    calc Real.smoothTransition s / 60 * (plateau (x 0) * plateau (x 2) *
          (|deriv Real.smoothTransition (2 - 2 * (x 1 + t) / 3 * (2 * (x 1 + t) / 3)) *
            -(2 * (2 * (x 1 + t) / 3))| * (2 / 3)))
        ≤ 1 / 60 * (1 * 1 * (45 * (2 / 3))) := by
          have h1 : Real.smoothTransition s / 60 ≤ 1 / 60 := by linarith
          have h2 : plateau (x 0) * plateau (x 2) ≤ 1 * 1 :=
            mul_le_mul hA.2 hB.2 hB.1 zero_le_one
          have h3 : |deriv Real.smoothTransition (2 - 2 * (x 1 + t) / 3 * (2 * (x 1 + t) / 3)) *
              -(2 * (2 * (x 1 + t) / 3))| * (2 / 3) ≤ 45 * (2 / 3) :=
            mul_le_mul_of_nonneg_right hd (by norm_num)
          exact mul_le_mul h1 (mul_le_mul h2 h3 (mul_nonneg (abs_nonneg _) (by norm_num))
            (by norm_num)) (mul_nonneg (mul_nonneg hA.1 hB.1)
              (mul_nonneg (abs_nonneg _) (by norm_num))) (by norm_num)
      _ = 1 / 2 := by norm_num

/-- On the plane `z = 0`, where `|y| ≤ 3 / 2`, the small shear at the time `s` moves the point
`(x, y, 0)` by `smoothTransition s / 60 * plateau x` in the second coordinate. -/
theorem slideCoeff_plane (s : ℝ) {p : E3} (h2 : p 2 = 0) (h1 : |p 1| ≤ 3 / 2) :
    slideCoeff s p = Real.smoothTransition s / 60 * plateau (p 0) := by
  have ho : ∀ x : ℝ, x * x ≤ 1 → plateau x = 1 := fun x hx =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have h3 : 2 * p 1 / 3 * (2 * p 1 / 3) ≤ 1 := by
    have := abs_le.1 h1
    nlinarith
  unfold slideCoeff
  rw [h2, ho 0 (by norm_num), ho _ h3]
  ring

/-- On the plane `z = 0`, where `|y| ≤ 3 / 2`, the small shear at the time `1` moves the point
`(x, y, 0)` to `(x, y + plateau x / 60, 0)`. -/
theorem slideCoeff_one {p : E3} (h2 : p 2 = 0) (h1 : |p 1| ≤ 3 / 2) :
    slideCoeff 1 p = plateau (p 0) / 60 := by
  rw [slideCoeff_plane 1 h2 h1, Real.smoothTransition.one]
  ring

/-- `n` small shears at the time `s` move the graph of `ε * plateau` in the plane `z = 0`, the
middle line of `Skein.slideStrip ε`, by `n * smoothTransition s / 60 * plateau x`, as long as
`-1 ≤ ε` and `ε + n / 60 ≤ 1`. -/
theorem iterate_slideCoeff_graph (s : ℝ) {ε : ℝ} (hε : -1 ≤ ε) {n : ℕ}
    (hn : ε + (n : ℝ) / 60 ≤ 1) {p : E3} (h2 : p 2 = 0) (h1 : p 1 = ε * plateau (p 0)) :
    (fun x : E3 => x + slideCoeff s x • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))^[n] p =
      p + ((n : ℝ) * Real.smoothTransition s / 60 * plateau (p 0)) •
        EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast at hn
    rw [Function.iterate_succ_apply', ih (by linarith)]
    set q : E3 := p + ((n : ℝ) * Real.smoothTransition s / 60 * plateau (p 0)) •
      EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
    have q0 : q 0 = p 0 := by simp [q]
    have q1 : q 1 = (ε + (n : ℝ) * Real.smoothTransition s / 60) * plateau (p 0) := by
      simp [q, h1]
      ring
    have q2 : q 2 = 0 := by simp [q, h2]
    have hσ0 := Real.smoothTransition.nonneg s
    have hσ1 := Real.smoothTransition.le_one s
    have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
    have hA : |ε + (n : ℝ) * Real.smoothTransition s / 60| ≤ 1 :=
      abs_le.2 ⟨by nlinarith, by nlinarith⟩
    have hq : |q 1| ≤ 1 * 1 := by
      rw [q1, abs_mul]
      refine mul_le_mul hA ?_ (abs_nonneg _) zero_le_one
      rw [plateau, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    rw [slideCoeff_plane s q2 (hq.trans (by norm_num)), q0, add_assoc, ← add_smul]
    congr 2
    push_cast
    ring

/-- The small shear at the time `1` carries the part in the standard ball of the slide strip of
parameter `ε` onto that of the slide strip of parameter `ε + 1 / 60`, for `-1 ≤ ε ≤ 59 / 60`. -/
theorem image_slideStrip_inter_standardBall {ε : ℝ} (h1 : -1 ≤ ε) (h2 : ε ≤ 59 / 60) :
    (fun x : E3 => x + slideCoeff 1 x • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) ''
        (slideStrip ε ∩ standardBall) = slideStrip (ε + 1 / 60) ∩ standardBall := by
  have hy : ∀ (δ : ℝ) (p : E3), |δ| ≤ 1 → |p 1 - δ * plateau (p 0)| ≤ 1 / 4 →
      |p 1| ≤ 5 / 4 := by
    intro δ p hδ hp
    have hpl : plateau (p 0) ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    have hδ' := abs_le.1 hδ
    have hp' := abs_le.1 hp
    exact abs_le.2 ⟨by nlinarith [hpl.1, hpl.2], by nlinarith [hpl.1, hpl.2]⟩
  have hε : |ε| ≤ 1 := abs_le.2 ⟨h1, by linarith⟩
  have hε' : |ε + 1 / 60| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  ext q
  constructor
  · rintro ⟨p, ⟨⟨hp2, hp1⟩, hpB⟩, rfl⟩
    have hpy := hy ε p hε hp1
    have hc := slideCoeff_one hp2 (hpy.trans (by norm_num))
    have e0 : (p + slideCoeff 1 p • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 0 = p 0 := by
      simp
    have e1 : (p + slideCoeff 1 p • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 1 =
        p 1 + plateau (p 0) / 60 := by
      simp [hc]
    have e2 : (p + slideCoeff 1 p • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 2 = 0 := by
      simp [hp2]
    have hstrip : |p 1 + plateau (p 0) / 60 - (ε + 1 / 60) * plateau (p 0)| ≤ 1 / 4 := by
      have : p 1 + plateau (p 0) / 60 - (ε + 1 / 60) * plateau (p 0) =
          p 1 - ε * plateau (p 0) := by ring
      rw [this]
      exact hp1
    refine ⟨⟨e2, ?_⟩, ?_⟩
    · show |(p + slideCoeff 1 p • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 1 -
        (ε + 1 / 60) * plateau ((p + slideCoeff 1 p • EuclideanSpace.single (1 : Fin 3)
          (1 : ℝ)) 0)| ≤ 1 / 4
      rw [e0, e1]
      exact hstrip
    · rw [mem_standardBall_iff, e0, e1, e2]
      rw [mem_standardBall_iff] at hpB
      have h5 : |p 1 + plateau (p 0) / 60| ≤ 5 / 4 := by
        have := hy (ε + 1 / 60) (p + slideCoeff 1 p • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
          hε' (by rw [e0, e1]; exact hstrip)
        rwa [e1] at this
      exact ⟨hpB.1, h5.trans (by norm_num), by norm_num⟩
  · rintro ⟨⟨hq2, hq1⟩, hqB⟩
    have hq1' : |q 1 - (ε + 1 / 60) * plateau (q 0)| ≤ 1 / 4 := hq1
    rw [mem_standardBall_iff] at hqB
    let p : E3 := q + (-(plateau (q 0) / 60)) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
    have p0 : p 0 = q 0 := by simp [p]
    have p1 : p 1 = q 1 - plateau (q 0) / 60 := by
      simp [p]
      ring
    have p2 : p 2 = 0 := by simp [p, hq2]
    have hp1 : |p 1 - ε * plateau (p 0)| ≤ 1 / 4 := by
      have : p 1 - ε * plateau (p 0) = q 1 - (ε + 1 / 60) * plateau (q 0) := by
        rw [p0, p1]
        ring
      rw [this]
      exact hq1'
    have hpy := hy ε p hε hp1
    have hc := slideCoeff_one p2 (hpy.trans (by norm_num))
    refine ⟨p, ⟨⟨p2, hp1⟩, ?_⟩, ?_⟩
    · rw [mem_standardBall_iff, p0, p2]
      exact ⟨hqB.1, hpy.trans (by norm_num), by norm_num⟩
    · show p + slideCoeff 1 p • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) = q
      rw [hc, p0]
      simp only [p]
      rw [add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero]

/-- **Sliding a strip across the axis.**  There is a compactly supported isotopy of `ℝ³`,
supported in the cube of half-width `5 / 2` inside the standard ball, whose map at the time `1`
carries the part in the standard ball of the slide strip on the side `y < 0` of the third
coordinate axis onto the part in the standard ball of the slide strip on the side `y > 0`.  The
middle line of the strip moves in the plane `z = 0`, by `2 * smoothTransition s * plateau x`
at the time `s`. -/
theorem exists_isCompactIsotopy_slideStrip :
    ∃ D : ℝ → E3 → E3, Fibred.IsCompactIsotopy D (centredCube (5 / 2)) ∧
      D 1 '' (slideStrip (-1) ∩ standardBall) = slideStrip 1 ∩ standardBall ∧
      ∀ s p, p 2 = 0 → p 1 = -plateau (p 0) →
        D s p = p + (2 * Real.smoothTransition s * plateau (p 0)) •
          EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
  refine ⟨_, isCompactIsotopy_slideCoeff.iterate 120, ?_, fun s p h2 h1 => ?_⟩
  case refine_2 =>
    rw [iterate_slideCoeff_graph s le_rfl (by norm_num) h2 (by rw [h1, neg_one_mul])]
    congr 2
    push_cast
    ring
  have hn : ∀ n : ℕ, n ≤ 120 →
      (fun x : E3 => x + slideCoeff 1 x • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))^[n] ''
        (slideStrip (-1) ∩ standardBall) = slideStrip (-1 + n / 60) ∩ standardBall := by
    intro n
    induction n with
    | zero =>
      intro _
      simp
    | succ n ih =>
      intro hn
      have hn' : (n : ℝ) ≤ 119 := by exact_mod_cast Nat.le_of_succ_le_succ hn
      rw [Function.iterate_succ', image_comp, ih (Nat.le_of_succ_le hn),
        image_slideStrip_inter_standardBall (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
          (by linarith)]
      congr 2
      push_cast
      ring
  have h := hn 120 le_rfl
  have e : (-1 : ℝ) + ((120 : ℕ) : ℝ) / 60 = 1 := by norm_num
  rw [e] at h
  exact h

end Skein
