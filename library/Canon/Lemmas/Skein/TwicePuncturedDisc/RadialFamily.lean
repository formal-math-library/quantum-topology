/-
Threading along vertically framed knots over plane curves of the twice-punctured disc: change of
heights and radial homotopies.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc.SignedPolar

/-!
# Radial homotopies of plane curves

Moves on a closed curve of the interior of the twice-punctured disc which do not change the
threading of a polynomial along the vertical band over it.

* The heights and the half-height of the band may be changed, as long as at every multiple point
  of the curve the same branch stays on top (`thread_verticalBand_eq_of_heights`).
* **Radial homotopy.**  Let the curve `c₀ = X₀ + (a, b)` turn counterclockwise about the point
  `X₀`, that is `a b' - b a' > 0`, and let `c₁ = X₁ + λ (a, b)` for a positive function `λ`: the
  point of `c₁` is seen from `X₁` in the same direction as the point of `c₀` from `X₀`.  The
  straight-line homotopy between the two curves consists of immersed curves; two of its points
  can only coincide for parameters with the same direction, and this is excluded as soon as the
  one that is further on `c₀` is further on `c₁` as well
  (`thread_verticalKnot_eq_of_radial`).  The curve may wind several times about `X₀`.
* **Curves which wind twice.**  A curve with a small loop inside a big one winds twice about a
  point `X` inside the small loop.  It is written `X + ρ (sin 2α, -cos 2α)` with an increasing
  half-angle `α` which gains `2π` in a period, so that the two passages in one direction are the
  parameters with opposite `(cos α, sin α)`; the big loop is `sin α > 0`, the small one
  `sin α < 0`, and the double point lies straight below `X`, at `sin α = 0`, where the heights
  `-cos α` of the two branches are `1` and `-1`.  Two such curves with the same half-angle, each
  with its small loop inside its big loop, are joined by the straight-line homotopy
  (`thread_verticalKnot_eq_of_doubleAngle`), and the only multiple point of such a curve is its
  double point (`doubleAngle_eq_imp`, `isBandFamily_verticalKnot_doubleAngle`).
-/

open scoped Manifold ContDiff
open Real Set Polynomial TopologicalSpace

noncomputable section

namespace Skein.TwicePuncturedDisc

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- **Change of heights.**  Let `c` be a smooth closed plane curve of period `1` in the interior
of the twice-punctured disc, with nowhere vanishing velocity.  Let `h₀`, `h₁` be smooth heights
of period `1` and `ρ₀`, `ρ₁` positive half-heights such that, whenever two parameters which do
not differ by an integer give the same point of the curve, one of them is more than `2ρ₀` above
the other for `h₀` and more than `2ρ₁` above the other for `h₁`.  Then threading a polynomial
along the vertical band over the curve gives the same element of the skein module for the
heights `h₀` and half-height `ρ₀` as for the heights `h₁` and half-height `ρ₁`. -/
theorem thread_verticalBand_eq_of_heights {c c' : ℝ → EuclideanSpace ℝ (Fin 2)}
    {h₀ h₁ : ℝ → ℝ} {ρ₀ ρ₁ : ℝ} (hc : ContDiff ℝ ∞ c) (hcp : Function.Periodic c 1)
    (hmem : ∀ t, c t ∈ Opens.interior twicePuncturedDisc) (hd : ∀ t, HasDerivAt c (c' t) t)
    (hne : ∀ t, c' t ≠ 0) (hh₀ : ContDiff ℝ ∞ h₀) (hh₁ : ContDiff ℝ ∞ h₁)
    (hh₀p : Function.Periodic h₀ 1) (hh₁p : Function.Periodic h₁ 1) (hρ₀ : 0 < ρ₀)
    (hρ₁ : 0 < ρ₁)
    (hsep : ∀ t t', c t = c t' → (∃ k : ℤ, t' = t + k) ∨
      (2 * ρ₀ < h₀ t - h₀ t' ∧ 2 * ρ₁ < h₁ t - h₁ t') ∨
      (2 * ρ₀ < h₀ t' - h₀ t ∧ 2 * ρ₁ < h₁ t' - h₁ t)) (p : R[X]) :
    threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => p)
        (fun _ => verticalBand (fun t => toDisc (c t)) h₀ ρ₀) =
      threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => p)
        fun _ => verticalBand (fun t => toDisc (c t)) h₁ ρ₁ := by
  have hcoe : (fun t => (toDisc (c t) : EuclideanSpace ℝ (Fin 2))) = c :=
    funext fun t => coe_toDisc (hmem t)
  have hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ fun t => toDisc (c t) :=
    contMDiff_of_contDiff_coe (by rw [hcoe]; exact hc)
  have key := thread_verticalBand_eq_of_family (thickenedOrientation orientation) A (n := 1)
    (γ := fun _ _ t => toDisc (c t))
    (h := fun u _ t => (1 - u) * h₀ t + u * h₁ t)
    (r := fun u _ => (1 - u) * ρ₀ + u * ρ₁)
    (fun _ => hsm.comp (contMDiff_iff_contDiff.2 contDiff_snd))
    (fun _ => by
      have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => h₀ q.2 := hh₀.comp contDiff_snd
      have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => h₁ q.2 := hh₁.comp contDiff_snd
      exact ((contDiff_const.sub contDiff_fst).mul h1).add (contDiff_fst.mul h2))
    (fun _ => by fun_prop)
    (fun u hu _ => by
      rcases eq_or_lt_of_le hu.2 with h1 | h1
      · rw [h1]; simpa using hρ₁
      · have h2 : 0 < (1 - u) * ρ₀ := mul_pos (by linarith) hρ₀
        have h3 : 0 ≤ u * ρ₁ := mul_nonneg hu.1 hρ₁.le
        linarith)
    (fun _ _ t => congrArg toDisc (hcp t))
    (fun u _ t => by simp only [hh₀p t, hh₁p t])
    (fun u _ _ t => mfderiv_ne_zero_of_hasDerivAt_coe (hsm.mdifferentiableAt (by simp))
      (by rw [hcoe]; exact hd t) (hne t))
    (fun u hu i j t t' heq => by
      have hu0 := hu.1
      have hu1 := hu.2
      have key : ∀ d₀ d₁ : ℝ, 2 * ρ₀ < d₀ → 2 * ρ₁ < d₁ →
          (1 - u) * ρ₀ + u * ρ₁ + ((1 - u) * ρ₀ + u * ρ₁) < (1 - u) * d₀ + u * d₁ := by
        intro d₀ d₁ h0 h1
        rcases eq_or_lt_of_le hu1 with h2 | h2
        · rw [h2]; linarith
        · have h3 : 0 < (1 - u) * (d₀ - 2 * ρ₀) := mul_pos (by linarith) (by linarith)
          have h4 : 0 ≤ u * (d₁ - 2 * ρ₁) := mul_nonneg hu0 (by linarith)
          linarith
      rcases hsep t t' (toDisc_injOn (hmem t) (hmem t') heq) with hk | ⟨h0, h1⟩ | ⟨h0, h1⟩
      · exact Or.inl ⟨Subsingleton.elim i j, hk⟩
      · right
        have h2 := key _ _ h0 h1
        have e : (1 - u) * h₀ t + u * h₁ t - ((1 - u) * h₀ t' + u * h₁ t') =
            (1 - u) * (h₀ t - h₀ t') + u * (h₁ t - h₁ t') := by ring
        rw [e]
        exact lt_of_lt_of_le h2 (le_abs_self _)
      · right
        have h2 := key _ _ h0 h1
        have e : (1 - u) * h₀ t + u * h₁ t - ((1 - u) * h₀ t' + u * h₁ t') =
            -((1 - u) * (h₀ t' - h₀ t) + u * (h₁ t' - h₁ t)) := by ring
        rw [e, abs_neg]
        exact lt_of_lt_of_le h2 (le_abs_self _))
    (fun _ _ _ _ => BoundarylessManifold.isInteriorPoint) fun _ => p
  simp only [sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add] at key
  exact key

/-- **Radial homotopy.**  Let `X₀ + (a, b)` be a smooth closed plane curve of period `1` which
turns counterclockwise about `X₀ = (x₀, y₀)`, that is `a b' - b a' > 0`, and let `λ` be a smooth
positive function of period `1`, so that `X₁ + λ (a, b)` is a closed curve seen from
`X₁ = (x₁, y₁)` in the same directions.  Suppose that the straight-line homotopy between the two
curves stays in the interior of the twice-punctured disc, and that for two parameters `t`, `t'`
with the same direction, `(a, b) t' = m (a, b) t` with `m > 0`, which do not differ by an
integer, either `m - 1` and `m λ t' - λ t` are nonzero of the same sign (the point that is
further from `X₀` on the first curve is further from `X₁` on the second), or the heights at `t`
and `t'` are more than `1 / 2` apart.  Then threading a polynomial along the vertically framed
knots over the two curves, with the same heights, gives the same element of the skein module. -/
theorem thread_verticalKnot_eq_of_radial {a b a' b' lam h : ℝ → ℝ} (x₀ y₀ x₁ y₁ : ℝ)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hlam : ContDiff ℝ ∞ lam) (hh : ContDiff ℝ ∞ h)
    (hap : Function.Periodic a 1) (hbp : Function.Periodic b 1)
    (hlamp : Function.Periodic lam 1) (hhp : Function.Periodic h 1)
    (had : ∀ t, HasDerivAt a (a' t) t) (hbd : ∀ t, HasDerivAt b (b' t) t)
    (hcross : ∀ t, 0 < a t * b' t - b t * a' t) (hlampos : ∀ t, 0 < lam t)
    (hmem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t,
      (!₂[(1 - u) * x₀ + u * x₁ + ((1 - u) + u * lam t) * a t,
        (1 - u) * y₀ + u * y₁ + ((1 - u) + u * lam t) * b t] : EuclideanSpace ℝ (Fin 2)) ∈
        Opens.interior twicePuncturedDisc)
    (hsep : ∀ t t' m, 0 < m → a t' = m * a t → b t' = m * b t →
      (∃ k : ℤ, t' = t + k) ∨ 0 < (m - 1) * (m * lam t' - lam t) ∨ 1 / 2 < |h t - h t'|)
    (p : R[X]) :
    threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => p)
        (fun _ => verticalBand (fun t => toDisc !₂[x₀ + a t, y₀ + b t]) h (1 / 4)) =
      threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => p)
        fun _ => verticalBand (fun t => toDisc !₂[x₁ + lam t * a t, y₁ + lam t * b t])
          h (1 / 4) := by
  have hlamd : ∀ t, HasDerivAt lam (deriv lam t) t := fun t =>
    (hlam.differentiable (by simp) t).hasDerivAt
  have hpos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, 0 < (1 - u) + u * lam t := fun u hu t => by
    rcases eq_or_lt_of_le hu.2 with h1 | h1
    · rw [h1]; simpa using hlampos t
    · have h3 : 0 ≤ u * lam t := mul_nonneg hu.1 (hlampos t).le
      linarith
  have key := thread_verticalKnot_eq_of_path A
    (c := fun q : ℝ × ℝ => !₂[(1 - q.1) * x₀ + q.1 * x₁ + ((1 - q.1) + q.1 * lam q.2) * a q.2,
      (1 - q.1) * y₀ + q.1 * y₁ + ((1 - q.1) + q.1 * lam q.2) * b q.2])
    (c' := fun q : ℝ × ℝ => !₂[q.1 * deriv lam q.2 * a q.2 + ((1 - q.1) + q.1 * lam q.2) * a' q.2,
      q.1 * deriv lam q.2 * b q.2 + ((1 - q.1) + q.1 * lam q.2) * b' q.2])
    (h := fun q : ℝ × ℝ => h q.2)
    (by
      have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => lam q.2 := hlam.comp contDiff_snd
      have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => a q.2 := ha.comp contDiff_snd
      have h3 : ContDiff ℝ ∞ fun q : ℝ × ℝ => b q.2 := hb.comp contDiff_snd
      have hf : ContDiff ℝ ∞ fun q : ℝ × ℝ => q.1 := contDiff_fst
      rw [contDiff_euclidean]
      intro i
      fin_cases i
      · simpa using (((contDiff_const.sub hf).mul contDiff_const).add (hf.mul contDiff_const)).add
          (((contDiff_const.sub hf).add (hf.mul h1)).mul h2)
      · simpa using (((contDiff_const.sub hf).mul contDiff_const).add (hf.mul contDiff_const)).add
          (((contDiff_const.sub hf).add (hf.mul h1)).mul h3))
    (hh.comp contDiff_snd)
    (fun u t => by simp only [hap t, hbp t, hlamp t])
    (fun u t => hhp t)
    (fun u t => by
      have h1 : HasDerivAt (fun t => (1 - u) * x₀ + u * x₁ + ((1 - u) + u * lam t) * a t)
          (u * deriv lam t * a t + ((1 - u) + u * lam t) * a' t) t := by
        have := ((((hlamd t).const_mul u).const_add (1 - u)).mul (had t)).const_add
          ((1 - u) * x₀ + u * x₁)
        exact this
      have h2 : HasDerivAt (fun t => (1 - u) * y₀ + u * y₁ + ((1 - u) + u * lam t) * b t)
          (u * deriv lam t * b t + ((1 - u) + u * lam t) * b' t) t := by
        have := ((((hlamd t).const_mul u).const_add (1 - u)).mul (hbd t)).const_add
          ((1 - u) * y₀ + u * y₁)
        exact this
      exact hasDerivAt_euclidean_two h1 h2)
    hmem
    (fun u hu t h0 => by
      obtain ⟨e1, e2⟩ := euclidean_two_eq_iff.1 (h0.trans euclidean_two_zero.symm)
      have hs := hpos u hu t
      have hcr := hcross t
      have : ((1 - u) + u * lam t) * (a t * b' t - b t * a' t) = 0 := by
        linear_combination a t * e2 - b t * e1
      rcases mul_eq_zero.1 this with h1 | h1
      · exact hs.ne' h1
      · exact hcr.ne' h1)
    (fun u hu t t' heq => by
      obtain ⟨e1, e2⟩ := euclidean_two_eq_iff.1 heq
      have hs := hpos u hu t
      have hs' := hpos u hu t'
      set s := (1 - u) + u * lam t with hsdef
      set s' := (1 - u) + u * lam t' with hs'def
      have ea : a t' = s / s' * a t := by
        field_simp
        linarith
      have eb : b t' = s / s' * b t := by
        field_simp
        linarith
      rcases hsep t t' (s / s') (div_pos hs hs') ea eb with hk | hlt | hht
      · exact Or.inl hk
      · exfalso
        have hm : s / s' * s' = s := div_mul_cancel₀ s hs'.ne'
        set m := s / s' with hmdef
        -- `(1 - u) (m - 1) + u (m λ' - λ) = 0`
        have hzero : (1 - u) * (m - 1) + u * (m * lam t' - lam t) = 0 := by
          rw [hsdef, hs'def] at hm
          linear_combination hm
        have hu0 := hu.1
        have hu1 := hu.2
        have h1 : (1 - u) * (m - 1) ^ 2 + u * ((m - 1) * (m * lam t' - lam t)) = 0 := by
          linear_combination (m - 1) * hzero
        have h2 : 0 ≤ (1 - u) * (m - 1) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
        have h3 : 0 ≤ u * ((m - 1) * (m * lam t' - lam t)) := mul_nonneg hu0 hlt.le
        have h4 : u * ((m - 1) * (m * lam t' - lam t)) = 0 := by linarith
        have h5 : (1 - u) * (m - 1) ^ 2 = 0 := by linarith
        have hu' : u = 0 := (mul_eq_zero.1 h4).resolve_right hlt.ne'
        have hm1 : m - 1 ≠ 0 := fun h => by rw [h, zero_mul] at hlt; exact lt_irrefl _ hlt
        rw [hu'] at h5
        have : (m - 1) ^ 2 = 0 := by linarith
        exact hm1 (pow_eq_zero_iff (by norm_num) |>.1 this)
      · exact Or.inr hht)
    p
  simp only [sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add] at key
  exact key

/-! ### Points of the twice-punctured disc -/

/-- A point of the strip `|x| < 1` between the two holes is at distance more than `1` from their
centres `(2, 0)` and `(-2, 0)`. -/
theorem one_lt_of_abs_lt_one {x : ℝ} (y : ℝ) (h : |x| < 1) :
    1 < (x - 2) ^ 2 + y ^ 2 ∧ 1 < (x + 2) ^ 2 + y ^ 2 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  constructor <;> nlinarith [sq_nonneg y]

/-- A point at distance more than `3` from the centre of the disc is at distance more than `1`
from the centres `(2, 0)` and `(-2, 0)` of the two holes. -/
theorem one_lt_of_nine_lt {x y : ℝ} (h : 9 < x ^ 2 + y ^ 2) :
    1 < (x - 2) ^ 2 + y ^ 2 ∧ 1 < (x + 2) ^ 2 + y ^ 2 := by
  constructor
  · by_contra hcon
    rw [not_lt] at hcon
    nlinarith [sq_nonneg y, sq_nonneg (x - 2)]
  · by_contra hcon
    rw [not_lt] at hcon
    nlinarith [sq_nonneg y, sq_nonneg (x + 2)]

/-- A point above the line `y = 1` or below the line `y = -1` is at distance more than `1` from
the centres `(2, 0)` and `(-2, 0)` of the two holes. -/
theorem one_lt_of_one_lt_sq (x : ℝ) {y : ℝ} (h : 1 < y ^ 2) :
    1 < (x - 2) ^ 2 + y ^ 2 ∧ 1 < (x + 2) ^ 2 + y ^ 2 :=
  ⟨by nlinarith [sq_nonneg (x - 2)], by nlinarith [sq_nonneg (x + 2)]⟩

/-- A point of the segment between two points of the open disc of radius `4` which is at
distance more than `1` from the centres `(2, 0)` and `(-2, 0)` of the two holes lies in the
interior of the twice-punctured disc. -/
theorem mk_mem_interior_of_segment {a₀ b₀ a₁ b₁ u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (h₀ : a₀ ^ 2 + b₀ ^ 2 < 16) (h₁ : a₁ ^ 2 + b₁ ^ 2 < 16)
    (h : 1 < ((1 - u) * a₀ + u * a₁ - 2) ^ 2 + ((1 - u) * b₀ + u * b₁) ^ 2 ∧
      1 < ((1 - u) * a₀ + u * a₁ + 2) ^ 2 + ((1 - u) * b₀ + u * b₁) ^ 2) :
    (!₂[(1 - u) * a₀ + u * a₁, (1 - u) * b₀ + u * b₁] : EuclideanSpace ℝ (Fin 2)) ∈
      Opens.interior twicePuncturedDisc := by
  refine mk_mem_interior_twicePuncturedDisc ?_ h.2 h.1
  have hu0 := hu.1
  have hu1 : 0 ≤ 1 - u := sub_nonneg.2 hu.2
  have e : ((1 - u) * a₀ + u * a₁) ^ 2 + ((1 - u) * b₀ + u * b₁) ^ 2 =
      (1 - u) * (a₀ ^ 2 + b₀ ^ 2) + u * (a₁ ^ 2 + b₁ ^ 2) -
        u * (1 - u) * ((a₀ - a₁) ^ 2 + (b₀ - b₁) ^ 2) := by ring
  have h2 : 0 ≤ u * (1 - u) * ((a₀ - a₁) ^ 2 + (b₀ - b₁) ^ 2) :=
    mul_nonneg (mul_nonneg hu0 hu1) (by positivity)
  have h3 : (1 - u) * (a₀ ^ 2 + b₀ ^ 2) + u * (a₁ ^ 2 + b₁ ^ 2) < 16 := by
    rcases eq_or_lt_of_le hu0 with h0 | h0
    · rw [← h0]; linarith
    · nlinarith
  linarith

/-! ### Curves which wind twice -/

/-- Let `α` be an increasing half-angle which gains `2π` in a period.  Two parameters with the
same direction `(sin 2α, -cos 2α)` differ by an integer or have opposite `(cos α, sin α)`. -/
theorem halfAngle_eq_or_antipodal {α α' : ℝ → ℝ} (hαp : ∀ t, α (t + 1) = α t + 2 * π)
    (hαd : ∀ t, HasDerivAt α (α' t) t) (hαpos : ∀ t, 0 < α' t) {t t' : ℝ}
    (hs : sin (2 * α t') = sin (2 * α t)) (hc : cos (2 * α t') = cos (2 * α t)) :
    (∃ k : ℤ, t' = t + k) ∨ (sin (α t') = -sin (α t) ∧ cos (α t') = -cos (α t)) := by
  have hmono : StrictMono α := strictMono_of_deriv_pos fun t => by
    rw [(hαd t).deriv]
    exact hαpos t
  have h1 := sin_sq_add_cos_sq (α t)
  have h1' := sin_sq_add_cos_sq (α t')
  rw [sin_two_mul, sin_two_mul] at hs
  rw [cos_two_mul, cos_two_mul] at hc
  have hcc : (cos (α t') - cos (α t)) * (cos (α t') + cos (α t)) = 0 := by
    linear_combination (1 / 2 : ℝ) * hc
  have hsame : sin (α t') = sin (α t) → cos (α t') = cos (α t) → ∃ k : ℤ, t' = t + k := by
    intro hs hc
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
    refine ⟨k, hmono.injective ?_⟩
    rw [angle_add_int hαp t k]
    linarith
  rcases mul_eq_zero.1 hcc with hc | hc
  · have hc : cos (α t') = cos (α t) := by linarith
    rcases eq_or_ne (cos (α t)) 0 with h0 | h0
    · have hss : (sin (α t') - sin (α t)) * (sin (α t') + sin (α t)) = 0 := by
        rw [hc] at h1'
        linear_combination h1' - h1
      rcases mul_eq_zero.1 hss with hs | hs
      · exact Or.inl (hsame (by linarith) hc)
      · exact Or.inr ⟨by linarith, by rw [hc, h0]; simp⟩
    · refine Or.inl (hsame ?_ hc)
      rw [hc] at hs
      exact mul_right_cancel₀ h0 (mul_left_cancel₀ two_ne_zero (by linarith))
  · have hc : cos (α t') = -cos (α t) := by linarith
    rcases eq_or_ne (cos (α t)) 0 with h0 | h0
    · have hc0 : cos (α t') = cos (α t) := by rw [hc, h0]; simp
      have hss : (sin (α t') - sin (α t)) * (sin (α t') + sin (α t)) = 0 := by
        rw [hc0] at h1'
        linear_combination h1' - h1
      rcases mul_eq_zero.1 hss with hs | hs
      · exact Or.inl (hsame (by linarith) hc0)
      · exact Or.inr ⟨by linarith, hc⟩
    · refine Or.inr ⟨?_, hc⟩
      rw [hc] at hs
      have h2 : -sin (α t') * cos (α t) = sin (α t) * cos (α t) := by linarith
      have := mul_right_cancel₀ h0 h2
      linarith

/-- **Multiple points of a curve which winds twice.**  Let `α` be an increasing half-angle which
gains `2π` in a period and `ρ` a positive radius such that, whenever `sin α > 0` at a parameter
and `(cos α, sin α)` is opposite at a second one, the radius is smaller at the second one.  If two
parameters give the same point `ρ (sin 2α, -cos 2α)`, they differ by an integer or are the two
parameters of the double point: there `sin α = 0` and the two values of `cos α` are opposite. -/
theorem doubleAngle_eq_imp {α α' ρ : ℝ → ℝ} (hαp : ∀ t, α (t + 1) = α t + 2 * π)
    (hαd : ∀ t, HasDerivAt α (α' t) t) (hαpos : ∀ t, 0 < α' t) (hρpos : ∀ t, 0 < ρ t)
    (hin : ∀ t t', 0 < sin (α t) → sin (α t') = -sin (α t) → cos (α t') = -cos (α t) →
      ρ t' < ρ t) {t t' : ℝ}
    (h1 : ρ t' * sin (2 * α t') = ρ t * sin (2 * α t))
    (h2 : ρ t' * cos (2 * α t') = ρ t * cos (2 * α t)) :
    (∃ k : ℤ, t' = t + k) ∨ (sin (α t) = 0 ∧ cos (α t') = -cos (α t)) := by
  have hr := hρpos t
  have hr' := hρpos t'
  have hsq := sin_sq_add_cos_sq (2 * α t)
  have hsq' := sin_sq_add_cos_sq (2 * α t')
  have hρ : ρ t' = ρ t := by
    have e : ρ t' ^ 2 = ρ t ^ 2 := by
      have e1 : ρ t' ^ 2 = (ρ t' * sin (2 * α t')) ^ 2 + (ρ t' * cos (2 * α t')) ^ 2 := by
        linear_combination -(ρ t' ^ 2) * hsq'
      rw [e1, h1, h2]
      linear_combination ρ t ^ 2 * hsq
    exact (pow_left_inj₀ hr'.le hr.le (by norm_num)).1 e
  rw [hρ] at h1 h2
  rcases halfAngle_eq_or_antipodal hαp hαd hαpos (mul_left_cancel₀ hr.ne' h1)
      (mul_left_cancel₀ hr.ne' h2) with hk | ⟨hs, hc⟩
  · exact Or.inl hk
  · refine Or.inr ⟨?_, hc⟩
    rcases lt_trichotomy (sin (α t)) 0 with hneg | hzero | hpos
    · have := hin t' t (by linarith) (by linarith) (by linarith)
      linarith
    · exact hzero
    · have := hin t t' hpos hs hc
      linarith

/-- **A curve which winds twice carries a vertically framed knot.**  Let `α` be a smooth
increasing half-angle which gains `2π` in a period and `ρ` a smooth positive radius of period `1`
such that, whenever `sin α > 0` at a parameter and `(cos α, sin α)` is opposite at a second one,
the radius is smaller at the second one.  If the closed curve `X + ρ (sin 2α, -cos 2α)` lies in
the interior of the twice-punctured disc, the vertically framed knot over it at the heights
`-cos α` is a family of bands. -/
theorem isBandFamily_verticalKnot_doubleAngle {α α' ρ : ℝ → ℝ} (x y : ℝ)
    (hα : ContDiff ℝ ∞ α) (hαp : ∀ t, α (t + 1) = α t + 2 * π)
    (hαd : ∀ t, HasDerivAt α (α' t) t) (hαpos : ∀ t, 0 < α' t)
    (hρ : ContDiff ℝ ∞ ρ) (hρp : Function.Periodic ρ 1) (hρpos : ∀ t, 0 < ρ t)
    (hmem : ∀ t, (!₂[x + ρ t * sin (2 * α t), y - ρ t * cos (2 * α t)] :
      EuclideanSpace ℝ (Fin 2)) ∈ Opens.interior twicePuncturedDisc)
    (hin : ∀ t t', 0 < sin (α t) → sin (α t') = -sin (α t) → cos (α t') = -cos (α t) →
      ρ t' < ρ t) :
    IsBandFamily (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ))
      fun _ : Fin 1 => verticalBand
        (fun t => toDisc !₂[x + ρ t * sin (2 * α t), y - ρ t * cos (2 * α t)])
        (fun t => -cos (α t)) (1 / 4) := by
  have h2α : ContDiff ℝ ∞ fun t => 2 * α t := contDiff_const.mul hα
  have h2αd : ∀ t, HasDerivAt (fun t => 2 * α t) (2 * α' t) t := fun t => (hαd t).const_mul 2
  have hρd : ∀ t, HasDerivAt ρ (deriv ρ t) t := fun t =>
    (hρ.differentiable (by simp) t).hasDerivAt
  have hper2 : ∀ t, 2 * α (t + 1) = 2 * α t + 2 * π + 2 * π := fun t => by
    rw [hαp t]
    ring
  refine isBandFamily_verticalKnot_planeCurve
    (c' := fun t => !₂[deriv ρ t * sin (2 * α t) + ρ t * (cos (2 * α t) * (2 * α' t)),
      -(deriv ρ t * cos (2 * α t) + ρ t * (-sin (2 * α t) * (2 * α' t)))])
    hmem
    (contDiff_euclidean_two (contDiff_const.add (hρ.mul (contDiff_sin.comp h2α)))
      (contDiff_const.sub (hρ.mul (contDiff_cos.comp h2α))))
    (contDiff_cos.comp hα).neg
    (fun t => by simp only [hρp t, hper2 t, sin_add_two_pi, cos_add_two_pi])
    (fun t => by simp only [hαp t, cos_add_two_pi])
    (fun t => hasDerivAt_euclidean_two (((hρd t).mul (h2αd t).sin).const_add x)
      (((hρd t).mul (h2αd t).cos).const_sub y))
    (fun t h0 => ?_) (fun t t' heq => ?_)
  · obtain ⟨e1, e2⟩ := euclidean_two_eq_iff.1 (h0.trans euclidean_two_zero.symm)
    have h1 := sin_sq_add_cos_sq (2 * α t)
    have h2 : 0 < 2 * ρ t * α' t := by
      have := hρpos t
      have := hαpos t
      positivity
    have e : 2 * ρ t * α' t = 0 := by
      linear_combination cos (2 * α t) * e1 + sin (2 * α t) * e2 - 2 * ρ t * α' t * h1
    exact h2.ne' e
  · obtain ⟨e1, e2⟩ := euclidean_two_eq_iff.1 heq
    rcases doubleAngle_eq_imp hαp hαd hαpos hρpos hin (t := t) (t' := t') (by linarith)
        (by linarith) with hk | ⟨hs, hc⟩
    · exact Or.inl hk
    · right
      have h1 := sin_sq_add_cos_sq (α t)
      have e : -cos (α t) - -cos (α t') = -2 * cos (α t) := by
        rw [hc]
        ring
      rw [e]
      rcases mul_self_eq_one_iff.1 (by nlinarith : cos (α t) * cos (α t) = 1) with h | h <;>
        rw [h] <;> norm_num

/-- **Radial homotopy of curves which wind twice.**  Let `α` be a smooth increasing half-angle
which gains `2π` in a period, and let `X₀ + ρ₀ (sin 2α, -cos 2α)` and
`X₁ + ρ₁ (sin 2α, -cos 2α)` be two closed curves with smooth positive radii of period `1`, each
with its small loop inside its big loop: whenever `sin α > 0` at a parameter and `(cos α, sin α)`
is opposite at a second one, the radius is smaller at the second one.  If the straight-line
homotopy between the two curves stays in the interior of the twice-punctured disc, threading a
polynomial along the vertically framed knots over the two curves, at the heights `-cos α`, gives
the same element of the skein module. -/
theorem thread_verticalKnot_eq_of_doubleAngle {α α' ρ₀ ρ₁ : ℝ → ℝ} (x₀ y₀ x₁ y₁ : ℝ)
    (hα : ContDiff ℝ ∞ α) (hαp : ∀ t, α (t + 1) = α t + 2 * π)
    (hαd : ∀ t, HasDerivAt α (α' t) t) (hαpos : ∀ t, 0 < α' t)
    (hρ₀ : ContDiff ℝ ∞ ρ₀) (hρ₁ : ContDiff ℝ ∞ ρ₁) (hρ₀p : Function.Periodic ρ₀ 1)
    (hρ₁p : Function.Periodic ρ₁ 1) (hρ₀pos : ∀ t, 0 < ρ₀ t) (hρ₁pos : ∀ t, 0 < ρ₁ t)
    (hmem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t,
      (!₂[(1 - u) * (x₀ + ρ₀ t * sin (2 * α t)) + u * (x₁ + ρ₁ t * sin (2 * α t)),
        (1 - u) * (y₀ - ρ₀ t * cos (2 * α t)) + u * (y₁ - ρ₁ t * cos (2 * α t))] :
          EuclideanSpace ℝ (Fin 2)) ∈ Opens.interior twicePuncturedDisc)
    (hin₀ : ∀ t t', 0 < sin (α t) → sin (α t') = -sin (α t) → cos (α t') = -cos (α t) →
      ρ₀ t' < ρ₀ t)
    (hin₁ : ∀ t t', 0 < sin (α t) → sin (α t') = -sin (α t) → cos (α t') = -cos (α t) →
      ρ₁ t' < ρ₁ t)
    (p : R[X]) :
    threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => p)
        (fun _ => verticalBand
          (fun t => toDisc !₂[x₀ + ρ₀ t * sin (2 * α t), y₀ - ρ₀ t * cos (2 * α t)])
          (fun t => -cos (α t)) (1 / 4)) =
      threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => p)
        fun _ => verticalBand
          (fun t => toDisc !₂[x₁ + ρ₁ t * sin (2 * α t), y₁ - ρ₁ t * cos (2 * α t)])
          (fun t => -cos (α t)) (1 / 4) := by
  have h2α : ContDiff ℝ ∞ fun t => 2 * α t := contDiff_const.mul hα
  have hs2 : ContDiff ℝ ∞ fun t => sin (2 * α t) := contDiff_sin.comp h2α
  have hc2 : ContDiff ℝ ∞ fun t => cos (2 * α t) := contDiff_cos.comp h2α
  have h2αd : ∀ t, HasDerivAt (fun t => 2 * α t) (2 * α' t) t := fun t => (hαd t).const_mul 2
  have hρ₀d : ∀ t, HasDerivAt ρ₀ (deriv ρ₀ t) t := fun t =>
    (hρ₀.differentiable (by simp) t).hasDerivAt
  have hper2 : ∀ t, 2 * α (t + 1) = 2 * α t + 2 * π + 2 * π := fun t => by
    rw [hαp t]
    ring
  have key := thread_verticalKnot_eq_of_radial A (a := fun t => ρ₀ t * sin (2 * α t))
    (b := fun t => -(ρ₀ t * cos (2 * α t)))
    (a' := fun t => deriv ρ₀ t * sin (2 * α t) + ρ₀ t * (cos (2 * α t) * (2 * α' t)))
    (b' := fun t => -(deriv ρ₀ t * cos (2 * α t) + ρ₀ t * (-sin (2 * α t) * (2 * α' t))))
    (lam := fun t => ρ₁ t / ρ₀ t) (h := fun t => -cos (α t)) x₀ y₀ x₁ y₁
    (hρ₀.mul hs2) (hρ₀.mul hc2).neg (hρ₁.div hρ₀ fun t => (hρ₀pos t).ne')
    (contDiff_cos.comp hα).neg
    (fun t => by simp only [hρ₀p t, hper2 t, sin_add_two_pi])
    (fun t => by simp only [hρ₀p t, hper2 t, cos_add_two_pi])
    (fun t => by simp only [hρ₀p t, hρ₁p t])
    (fun t => by simp only [hαp t, cos_add_two_pi])
    (fun t => (hρ₀d t).mul (h2αd t).sin) (fun t => ((hρ₀d t).mul (h2αd t).cos).neg)
    (fun t => by
      have h1 := sin_sq_add_cos_sq (2 * α t)
      have h2 : 0 < 2 * ρ₀ t ^ 2 * α' t := by
        have := hρ₀pos t
        have := hαpos t
        positivity
      have e : ρ₀ t * sin (2 * α t) *
            -(deriv ρ₀ t * cos (2 * α t) + ρ₀ t * (-sin (2 * α t) * (2 * α' t))) -
          -(ρ₀ t * cos (2 * α t)) *
            (deriv ρ₀ t * sin (2 * α t) + ρ₀ t * (cos (2 * α t) * (2 * α' t))) =
          2 * ρ₀ t ^ 2 * α' t := by
        linear_combination 2 * ρ₀ t ^ 2 * α' t * h1
      rw [e]
      exact h2)
    (fun t => div_pos (hρ₁pos t) (hρ₀pos t))
    (fun u hu t => by
      have h0 := (hρ₀pos t).ne'
      have e : ∀ v : ℝ, (1 - u + u * (ρ₁ t / ρ₀ t)) * (ρ₀ t * v) =
          ((1 - u) * ρ₀ t + u * ρ₁ t) * v := fun v => by
        field_simp
      have e1 : (1 - u) * x₀ + u * x₁ + (1 - u + u * (ρ₁ t / ρ₀ t)) * (ρ₀ t * sin (2 * α t)) =
          (1 - u) * (x₀ + ρ₀ t * sin (2 * α t)) + u * (x₁ + ρ₁ t * sin (2 * α t)) := by
        rw [e]
        ring
      have e2 : (1 - u) * y₀ + u * y₁ + (1 - u + u * (ρ₁ t / ρ₀ t)) * -(ρ₀ t * cos (2 * α t)) =
          (1 - u) * (y₀ - ρ₀ t * cos (2 * α t)) + u * (y₁ - ρ₁ t * cos (2 * α t)) := by
        rw [mul_neg, e]
        ring
      rw [e1, e2]
      exact hmem u hu t)
    (fun t t' m hm ea eb => by
      -- the two parameters have the same direction `(sin 2α, -cos 2α)`
      have hr := hρ₀pos t
      have hr' := hρ₀pos t'
      have hsq := sin_sq_add_cos_sq (2 * α t)
      have hsq' := sin_sq_add_cos_sq (2 * α t')
      have eb' : ρ₀ t' * cos (2 * α t') = m * (ρ₀ t * cos (2 * α t)) := by linarith
      have hm' : ρ₀ t' = m * ρ₀ t := by
        have h1 : ρ₀ t' ^ 2 = (m * ρ₀ t) ^ 2 := by
          have e1 : ρ₀ t' ^ 2 = (ρ₀ t' * sin (2 * α t')) ^ 2 + (ρ₀ t' * cos (2 * α t')) ^ 2 := by
            linear_combination -(ρ₀ t' ^ 2) * hsq'
          rw [e1, ea, eb']
          linear_combination (m * ρ₀ t) ^ 2 * hsq
        exact (pow_left_inj₀ hr'.le (mul_pos hm hr).le (by norm_num)).1 h1
      have hs2' : sin (2 * α t') = sin (2 * α t) := by
        rw [hm'] at ea
        exact mul_left_cancel₀ (mul_pos hm hr).ne' (by linarith)
      have hc2' : cos (2 * α t') = cos (2 * α t) := by
        rw [hm'] at eb'
        exact mul_left_cancel₀ (mul_pos hm hr).ne' (by linarith)
      have hlam : m * (ρ₁ t' / ρ₀ t') - ρ₁ t / ρ₀ t = (ρ₁ t' - ρ₁ t) / ρ₀ t := by
        rw [hm']
        field_simp
      -- so the half-angles have equal or opposite `(cos, sin)`
      rcases halfAngle_eq_or_antipodal hαp hαd hαpos hs2' hc2' with hk | ⟨hs, hc⟩
      · exact Or.inl hk
      · right
        rcases lt_trichotomy (sin (α t)) 0 with hneg | hzero | hpos
        · left
          have hs'' : sin (α t) = -sin (α t') := by linarith
          have hc'' : cos (α t) = -cos (α t') := by linarith
          have g0 := hin₀ t' t (by linarith) hs'' hc''
          have g1 := hin₁ t' t (by linarith) hs'' hc''
          rw [hlam]
          exact mul_pos (by nlinarith) (div_pos (by linarith) hr)
        · right
          have h1 := sin_sq_add_cos_sq (α t)
          have e : -cos (α t) - -cos (α t') = -2 * cos (α t) := by
            rw [hc]
            ring
          rw [e]
          rcases mul_self_eq_one_iff.1 (by nlinarith : cos (α t) * cos (α t) = 1) with h | h <;>
            rw [h] <;> norm_num
        · left
          have g0 := hin₀ t t' hpos hs hc
          have g1 := hin₁ t t' hpos hs hc
          rw [hlam]
          exact mul_pos_of_neg_of_neg (by nlinarith) (div_neg_of_neg_of_pos (by linarith) hr))
    p
  have e₀ : (fun t => toDisc (!₂[x₀ + ρ₀ t * sin (2 * α t), y₀ + -(ρ₀ t * cos (2 * α t))] :
        EuclideanSpace ℝ (Fin 2))) =
      fun t => toDisc !₂[x₀ + ρ₀ t * sin (2 * α t), y₀ - ρ₀ t * cos (2 * α t)] := by
    funext t
    rw [sub_eq_add_neg]
  have e₁ : (fun t => toDisc (!₂[x₁ + ρ₁ t / ρ₀ t * (ρ₀ t * sin (2 * α t)),
        y₁ + ρ₁ t / ρ₀ t * -(ρ₀ t * cos (2 * α t))] : EuclideanSpace ℝ (Fin 2))) =
      fun t => toDisc !₂[x₁ + ρ₁ t * sin (2 * α t), y₁ - ρ₁ t * cos (2 * α t)] := by
    funext t
    have h0 := (hρ₀pos t).ne'
    have e1 : ρ₁ t / ρ₀ t * (ρ₀ t * sin (2 * α t)) = ρ₁ t * sin (2 * α t) := by field_simp
    have e2 : ρ₁ t / ρ₀ t * -(ρ₀ t * cos (2 * α t)) = -(ρ₁ t * cos (2 * α t)) := by field_simp
    rw [e1, e2, sub_eq_add_neg]
  rw [e₀, e₁] at key
  exact key

end Skein.TwicePuncturedDisc
