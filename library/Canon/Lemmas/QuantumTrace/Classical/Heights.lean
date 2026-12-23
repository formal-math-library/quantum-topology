/-
The heights of a vertical knot over a closed curve cut by an ideal triangulation.
-/
import Canon.Lemmas.QuantumTrace.Lead.Transverse
import Canon.Lemmas.Skein.VerticalBandFamily
import Canon.Lemmas.Surface.NormalCurve.StripHomotopy

/-!
# Heights of a vertical knot over a cut curve

Let `γ` be an immersed closed curve of a surface, cut by the edges of an ideal triangulation
into the pieces `γ [t j, t (j + 1)]`, `m` of them in each period, and let the vertical band of
half-width `r` over `γ` with the heights `h` be a knot in the thickened surface: at a double
point of `γ` the two heights differ by more than `2 * r`.  Assume that two pieces which meet
are wholly separated: all the heights on one of them are lower, by more than `2 * r`, than all
the heights on the other.

The heights can then be changed, without changing the isotopy class of the knot, to heights
`η` whose values at the `m` crossing times of a period are pairwise further apart than the
width of the band, pieces which were wholly separated staying so in the same order.  The knot
with the heights `η` is vertically transverse to all the edges at once
(`Skein.StatedTangle.IsJointlyVerticallyTransverse`), which is the position in which the
quantum trace is computed by a state sum over the faces.  The new half-width `ρ` of the band
is arbitrary.

A small change of the heights is not enough: over a simple curve with constant height all the
crossing heights are equal.  The new heights are `c * (h + ε * φ)` for a trigonometric
function `φ` which separates the crossing times, a small `ε`, which makes the crossing heights
distinct and keeps the separated pieces separated, and a large `c`.

## Main results

* `Skein.exists_contDiff_heights_of_strictMono`: the new heights, a statement about functions
  of one real variable.
* `Skein.exists_isotopicB_verticalBand_of_order`: a closed vertical band with double points
  keeps its isotopy class when its heights and half-width are changed, if the order of the
  heights at every double point is kept.
* `Skein.isJointlyVerticallyTransverse_verticalBand_fin_one`: a closed vertical band over a
  curve which crosses a family of sets transversally, with heights further apart than the width
  at different points over one of the sets, is vertically transverse to the family.
* `Surface.IdealTriangulation.IsCutStructure.exists_heights_isotopicB`: the three together, for
  a curve cut by an ideal triangulation.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

/-! ### Finitely many values -/

/-- A function on the integers with a positive period takes finitely many values. -/
theorem finite_range_of_forall_add_eq {α : Type*} {m : ℕ} (hm : 0 < m) {G : ℤ → α}
    (hG : ∀ j, G (j + m) = G j) : (range G).Finite := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hsub : range G ⊆ G '' Ico (0 : ℤ) m := by
    rintro _ ⟨j, rfl⟩
    refine ⟨j % m, ⟨Int.emod_nonneg _ hm'.ne', Int.emod_lt_of_pos _ hm'⟩, ?_⟩
    have e : j % (m : ℤ) = j - (j / m) • (m : ℤ) := by
      rw [Int.emod_def, smul_eq_mul, mul_comm]
    rw [e]
    exact Function.Periodic.sub_zsmul_eq (f := G) hG (j / m)
  exact ((finite_Ico (0 : ℤ) m).image G).subset hsub

/-- A function of two values of a function on the integers with a positive period takes finitely
many values. -/
theorem finite_range_comp_of_forall_add_eq {α β ι : Type*} {m : ℕ} (hm : 0 < m) {G : ℤ → α}
    (hG : ∀ j, G (j + m) = G j) (Φ : α → α → β) (p : ι → ℤ × ℤ) :
    (range fun i => Φ (G (p i).1) (G (p i).2)).Finite := by
  have h := finite_range_of_forall_add_eq hm hG
  refine ((h.prod h).image fun q : α × α => Φ q.1 q.2).subset ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨(G (p i).1, G (p i).2), ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩, rfl⟩

/-- The positive members of a finite set of real numbers are bounded below by a positive
number. -/
theorem exists_pos_forall_pos_le_of_finite {D : Set ℝ} (hD : D.Finite) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d ∈ D, 0 < d → δ ≤ d := by
  by_cases hne : (D ∩ Ioi 0).Nonempty
  · obtain ⟨a, ha, hmin⟩ := exists_min_image (D ∩ Ioi 0) id (hD.subset inter_subset_left) hne
    exact ⟨a, ha.2, fun d hd hpos => hmin d ⟨hd, hpos⟩⟩
  · exact ⟨1, one_pos, fun d hd hpos => absurd ⟨d, hd, hpos⟩ hne⟩

/-- Finitely many affine functions of one real variable, none of them zero, are all different
from zero at some point of any infinite set. -/
theorem exists_mem_forall_add_mul_ne_zero {ι : Type*} {A B : ι → ℝ}
    (hfin : (range fun i => (A i, B i)).Finite) (hne : ∀ i, A i ≠ 0 ∨ B i ≠ 0)
    {U : Set ℝ} (hU : U.Infinite) : ∃ x ∈ U, ∀ i, B i + x * A i ≠ 0 := by
  obtain ⟨x, hxU, hx⟩ := (hU.sdiff (hfin.image fun p : ℝ × ℝ => -p.2 / p.1)).nonempty
  refine ⟨x, hxU, fun i h0 => ?_⟩
  rcases eq_or_ne (A i) 0 with hA | hA
  · rcases hne i with h | h
    · exact h hA
    · rw [hA, mul_zero, add_zero] at h0
      exact h h0
  · refine hx ⟨(A i, B i), ⟨i, rfl⟩, ?_⟩
    change -B i / A i = x
    field_simp
    linarith

/-! ### The new heights -/

/-- **New heights along a closed curve.**  Let `t` be the crossing times of a closed curve of
period `1`, `m` in each period, and `h` a smooth height function of period `1`.  For every
half-width `ρ > 0` there is a smooth height function `η` of period `1` whose values at two
different crossing times of a period are further apart than `2 * ρ`, and such that whenever
the heights `h` on one piece `[t j, t (j + 1)]` are all lower by more than `2 * r` than the
heights on another piece, the heights `η` on the first piece are all lower by more than
`2 * ρ` than the heights on the second.  It is `c * (h + ε * φ)` for a trigonometric function
`φ` which separates the crossing times, a small `ε` and a large `c`. -/
theorem exists_contDiff_heights_of_strictMono {m : ℕ} (hm : 0 < m) {t : ℤ → ℝ}
    (ht : StrictMono t) (htm : ∀ j, t (j + m) = t j + 1) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hper : Function.Periodic h 1) {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) :
    ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ Function.Periodic η 1 ∧
      (∀ j j' : ℤ, (¬ ∃ n : ℤ, j' = j + n * m) → 2 * ρ < |η (t j) - η (t j')|) ∧
      ∀ j j' : ℤ, (∀ u ∈ Icc (t j) (t (j + 1)), ∀ u' ∈ Icc (t j') (t (j' + 1)),
          h u + 2 * r < h u') →
        ∀ u ∈ Icc (t j) (t (j + 1)), ∀ u' ∈ Icc (t j') (t (j' + 1)), η u + 2 * ρ < η u' := by
  -- the crossing times repeat
  have htn : ∀ n j : ℤ, t (j + n * m) = t j + n := by
    intro n
    induction n using Int.induction_on with
    | zero => intro j; simp
    | succ n ih =>
      intro j
      rw [show j + ((n : ℤ) + 1) * m = j + n * m + m by ring, htm, ih]
      push_cast
      ring
    | pred n ih =>
      intro j
      have e := htm (j + (-(n : ℤ) - 1) * m)
      rw [show j + (-(n : ℤ) - 1) * m + m = j + -(n : ℤ) * m by ring, ih] at e
      push_cast at e ⊢
      linarith
  have hnc : ∀ j j' : ℤ, (¬ ∃ n : ℤ, j' = j + n * m) → ∀ n : ℤ, t j' ≠ t j + n :=
    fun j j' hjj n e => hjj ⟨n, ht.injective (by rw [htn, e])⟩
  have hperj : ∀ {α : Type} (g : ℝ → α), Function.Periodic g 1 →
      ∀ j : ℤ, g (t (j + m)) = g (t j) := fun g hg j => by
    rw [htm]
    exact hg _
  let ι := {p : ℤ × ℤ // ¬ ∃ n : ℤ, p.2 = p.1 + n * m}
  -- a trigonometric function which separates the crossing times
  have hcos : Function.Periodic (fun s : ℝ => Real.cos (2 * Real.pi * s)) 1 := by
    intro s
    change Real.cos (2 * Real.pi * (s + 1)) = Real.cos (2 * Real.pi * s)
    rw [mul_add, mul_one, Real.cos_add_two_pi]
  have hsin : Function.Periodic (fun s : ℝ => Real.sin (2 * Real.pi * s)) 1 := by
    intro s
    change Real.sin (2 * Real.pi * (s + 1)) = Real.sin (2 * Real.pi * s)
    rw [mul_add, mul_one, Real.sin_add_two_pi]
  obtain ⟨x, -, hx⟩ : ∃ x ∈ (univ : Set ℝ), ∀ p : ι,
      (Real.cos (2 * Real.pi * t p.1.1) - Real.cos (2 * Real.pi * t p.1.2)) +
        x * (Real.sin (2 * Real.pi * t p.1.1) - Real.sin (2 * Real.pi * t p.1.2)) ≠ 0 := by
    refine exists_mem_forall_add_mul_ne_zero ?_ (fun p => ?_) infinite_univ
    · exact finite_range_comp_of_forall_add_eq hm
        (G := fun j : ℤ => (Real.cos (2 * Real.pi * t j), Real.sin (2 * Real.pi * t j)))
        (fun j => Prod.ext (hperj _ hcos j) (hperj _ hsin j))
        (fun q q' => (q.2 - q'.2, q.1 - q'.1)) (fun p : ι => p.1)
    · by_contra hcon
      rw [not_or, not_not, not_not] at hcon
      have e := Real.Angle.cos_sin_inj (sub_eq_zero.1 hcon.2) (sub_eq_zero.1 hcon.1)
      obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 e
      refine hnc p.1.1 p.1.2 p.2 (-k) ?_
      have h2 : 2 * Real.pi * (t p.1.1 - t p.1.2) = 2 * Real.pi * k := by linarith
      have h3 := mul_left_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) h2
      push_cast
      linarith
  set φ : ℝ → ℝ := fun s => Real.cos (2 * Real.pi * s) + x * Real.sin (2 * Real.pi * s) with hφ
  have hφper : Function.Periodic φ 1 := fun s => by
    change Real.cos (2 * Real.pi * (s + 1)) + x * Real.sin (2 * Real.pi * (s + 1)) =
      Real.cos (2 * Real.pi * s) + x * Real.sin (2 * Real.pi * s)
    rw [show Real.cos (2 * Real.pi * (s + 1)) = Real.cos (2 * Real.pi * s) from hcos s,
      show Real.sin (2 * Real.pi * (s + 1)) = Real.sin (2 * Real.pi * s) from hsin s]
  have hφb : ∀ s, |φ s| ≤ 1 + |x| := fun s => by
    refine (abs_add_le _ _).trans (add_le_add (Real.abs_cos_le_one _) ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg x) (Real.abs_sin_le_one _)
  have hφne : ∀ p : ι, φ (t p.1.1) - φ (t p.1.2) ≠ 0 := fun p e => hx p (by
    rw [← e]
    simp only [hφ]
    ring)
  -- the margin of the wholly separated pieces
  have hcont : Continuous h := hh.continuous
  have hne : ∀ j, (Icc (t j) (t (j + 1))).Nonempty :=
    fun j => nonempty_Icc.2 (ht (lt_add_one j)).le
  have hMx : ∀ j, ∀ u ∈ Icc (t j) (t (j + 1)), h u ≤ sSup (h '' Icc (t j) (t (j + 1))) :=
    fun j u hu => le_csSup (isCompact_Icc.bddAbove_image hcont.continuousOn)
      (mem_image_of_mem h hu)
  have hmn : ∀ j, ∀ u ∈ Icc (t j) (t (j + 1)), sInf (h '' Icc (t j) (t (j + 1))) ≤ h u :=
    fun j u hu => csInf_le (isCompact_Icc.bddBelow_image hcont.continuousOn)
      (mem_image_of_mem h hu)
  have himg : ∀ j : ℤ, h '' Icc (t (j + m)) (t (j + m + 1)) = h '' Icc (t j) (t (j + 1)) := by
    intro j
    rw [show j + (m : ℤ) + 1 = j + 1 + m by ring, htm, htm]
    ext v
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u - 1, ⟨by linarith [hu.1], by linarith [hu.2]⟩,
        (hper (u - 1)).symm.trans (by rw [sub_add_cancel])⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u + 1, ⟨by linarith [hu.1], by linarith [hu.2]⟩, hper u⟩
  obtain ⟨δ, hδ, hδle⟩ := exists_pos_forall_pos_le_of_finite
    (finite_range_comp_of_forall_add_eq hm
      (G := fun j : ℤ => (sSup (h '' Icc (t j) (t (j + 1))), sInf (h '' Icc (t j) (t (j + 1)))))
      (fun j => by simp only [himg]) (fun q q' => q'.2 - q.1 - 2 * r) (fun p : ℤ × ℤ => p))
  have hsepδ : ∀ j j' : ℤ, (∀ u ∈ Icc (t j) (t (j + 1)), ∀ u' ∈ Icc (t j') (t (j' + 1)),
      h u + 2 * r < h u') →
      ∀ u ∈ Icc (t j) (t (j + 1)), ∀ u' ∈ Icc (t j') (t (j' + 1)), h u + 2 * r + δ ≤ h u' := by
    intro j j' hsep u hu u' hu'
    obtain ⟨u₀, hu₀, e₀⟩ := isCompact_Icc.exists_sSup_image_eq (hne j) hcont.continuousOn
    obtain ⟨u₁, hu₁, e₁⟩ := isCompact_Icc.exists_sInf_image_eq (hne j') hcont.continuousOn
    have hpos : 0 < sInf (h '' Icc (t j') (t (j' + 1))) - sSup (h '' Icc (t j) (t (j + 1))) -
        2 * r := by
      rw [e₀, e₁]
      linarith [hsep u₀ hu₀ u₁ hu₁]
    have h1 := hδle _ ⟨(j, j'), rfl⟩ hpos
    linarith [hMx j u hu, hmn j' u' hu']
  -- a small multiple of the trigonometric function makes the crossing heights distinct
  have hB : 0 < 1 + |x| := by positivity
  obtain ⟨ε, hε, hεne⟩ : ∃ ε ∈ Ioo (0 : ℝ) (δ / (2 * (1 + |x|))), ∀ p : ι,
      (h (t p.1.1) - h (t p.1.2)) + ε * (φ (t p.1.1) - φ (t p.1.2)) ≠ 0 := by
    refine exists_mem_forall_add_mul_ne_zero ?_ (fun p => Or.inl (hφne p))
      (Ioo_infinite (by positivity))
    exact finite_range_comp_of_forall_add_eq hm (G := fun j : ℤ => (φ (t j), h (t j)))
      (fun j => Prod.ext (hperj _ hφper j) (hperj _ hper j))
      (fun q q' => (q.1 - q'.1, q.2 - q'.2)) (fun p : ι => p.1)
  obtain ⟨κ, hκ, hκle⟩ := exists_pos_forall_pos_le_of_finite
    (finite_range_comp_of_forall_add_eq hm (G := fun j : ℤ => h (t j) + ε * φ (t j))
      (fun j => by rw [hperj _ hper j, hperj _ hφper j])
      (fun q q' => |q - q'|) (fun p : ι => p.1))
  have hκ' : ∀ p : ι,
      κ ≤ |(h (t p.1.1) + ε * φ (t p.1.1)) - (h (t p.1.2) + ε * φ (t p.1.2))| := fun p =>
    hκle _ ⟨p, rfl⟩ (abs_pos.2 fun e => hεne p (by linarith))
  -- a large factor
  set c : ℝ := ρ / r + 2 * ρ / κ + 1 with hc
  have hc0 : 0 < c := by positivity
  have hc1 : ρ ≤ c * r := by
    have e1 : ρ / r * r = ρ := div_mul_cancel₀ ρ hr.ne'
    have e2 : 0 ≤ (2 * ρ / κ + 1) * r := by positivity
    rw [hc]
    nlinarith
  have hc2 : 2 * ρ < c * κ := by
    have e1 : 2 * ρ / κ * κ = 2 * ρ := div_mul_cancel₀ _ hκ.ne'
    have e2 : 0 < (ρ / r + 1) * κ := by positivity
    rw [hc]
    nlinarith
  refine ⟨fun s => c * (h s + ε * φ s), ?_, ?_, ?_, ?_⟩
  · have hφs : ContDiff ℝ ∞ φ := by
      simp only [hφ]
      fun_prop
    fun_prop
  · intro s
    change c * (h (s + 1) + ε * φ (s + 1)) = c * (h s + ε * φ s)
    rw [hper s, hφper s]
  · intro j j' hjj
    have h1 := hκ' ⟨(j, j'), hjj⟩
    change 2 * ρ < |c * (h (t j) + ε * φ (t j)) - c * (h (t j') + ε * φ (t j'))|
    rw [← mul_sub, abs_mul, abs_of_pos hc0]
    exact hc2.trans_le (mul_le_mul_of_nonneg_left h1 hc0.le)
  · intro j j' hsep u hu u' hu'
    have h1 := hsepδ j j' hsep u hu u' hu'
    have h2 := hφb u
    have h3 := hφb u'
    rw [abs_le] at h2 h3
    have h4 : 2 * ε * (1 + |x|) < δ := by
      have := hε.2
      rw [lt_div_iff₀ (by positivity)] at this
      linarith
    have h5 : 2 * r < (h u' + ε * φ u') - (h u + ε * φ u) := by
      linarith [mul_le_mul_of_nonneg_left h2.2 hε.1.le, mul_le_mul_of_nonneg_left h3.1 hε.1.le]
    change c * (h u + ε * φ u) + 2 * ρ < c * (h u' + ε * φ u')
    linarith [mul_lt_mul_of_pos_left h5 hc0]

/-! ### Vertical bands over a closed curve with double points -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S]

/-- A convex combination of two positive numbers is positive. -/
theorem one_sub_mul_add_mul_pos {u x y : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hx : 0 < x) (hy : 0 < y) :
    0 < (1 - u) * x + u * y := by
  rcases hu.1.eq_or_lt with h0 | h0
  · rw [← h0]
    simpa using hx
  · have h1 := mul_pos h0 hy
    have h2 := mul_nonneg (sub_nonneg.2 hu.2) hx.le
    linarith

/-- **The heights of a closed band with double points can be changed.**  Let the vertical band
of half-width `r` over the closed curve `γ` with the heights `h` be a boundary tangle, swept
out by the stated tangle `K`, and let `η` be smooth heights of period `1` and `ρ > 0` a
half-width such that at two parameters of a double point of `γ` the heights `h`, with the
margin `2 * r`, and the heights `η`, with the margin `2 * ρ`, are in the same order.  Then the
vertical band of half-width `ρ` over `γ` with the heights `η` is a boundary tangle, and `K` is
isotopic to its stated tangle: the heights and the half-width are interpolated along a straight
line. -/
theorem exists_isotopicB_verticalBand_of_order {γ : ℝ → S} {h η : ℝ → ℝ} {r ρ : ℝ}
    (hr : 0 < r) (hρ : 0 < ρ)
    (hpar : IsTangleParam I (I.boundary S) (fun _ : Fin 1 => verticalBand γ h r)
      (fun j : Fin 0 => j.elim0))
    (hη : ContDiff ℝ ∞ η) (hηp : Function.Periodic η 1)
    (hord : ∀ s s', γ s = γ s' → (∃ n : ℤ, s' = s + n) ∨
      (h s + 2 * r < h s' ∧ η s + 2 * ρ < η s') ∨ (h s' + 2 * r < h s ∧ η s' + 2 * ρ < η s))
    {K : StatedSurfaceTangle I S}
    (hK : K.1.1 = bandSet (fun _ : Fin 1 => verticalBand γ h r)) (hK' : ∀ l, K.1.2 l = ∅) :
    ∃ hpar' : IsTangleParam I (I.boundary S) (fun _ : Fin 1 => verticalBand γ η ρ)
        (fun j : Fin 0 => j.elim0),
      K.IsotopicB (StatedTangle.ofParam hpar' fun j _ => j.elim0) := by
  have hb := hpar.1.1
  have hγ := VerticalBandFamily.contMDiff_curve hb
  have hh := VerticalBandFamily.contDiff_height hb
  have hγp := VerticalBandFamily.periodic_curve hb
  have hhp := VerticalBandFamily.periodic_height hb
  have hband : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 =>
      verticalBand γ (fun t => (1 - u) * h t + u * η t) ((1 - u) * r + u * ρ)) := by
    intro u hu
    refine isBandFamily_verticalBand_fin_one (one_sub_mul_add_mul_pos hu hr hρ) hγ (by fun_prop)
      hγp ?_ (VerticalBandFamily.mfderiv_curve_ne_zero hb) (fun s s' e => ?_)
      (VerticalBandFamily.isInteriorPoint_curve hb)
    · intro s
      change (1 - u) * h (s + 1) + u * η (s + 1) = (1 - u) * h s + u * η s
      rw [hhp s, hηp s]
    · rcases hord s s' e with hk | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl hk
      · right
        have h3 := one_sub_mul_add_mul_pos hu (sub_pos.2 h1) (sub_pos.2 h2)
        rw [abs_sub_comm, lt_abs]
        left
        linarith
      · right
        have h3 := one_sub_mul_add_mul_pos hu (sub_pos.2 h1) (sub_pos.2 h2)
        rw [lt_abs]
        left
        linarith
  have h1 : (fun _ : Fin 1 => verticalBand γ (fun t => (1 - (1 : ℝ)) * h t + 1 * η t)
      ((1 - 1) * r + 1 * ρ)) = fun _ : Fin 1 => verticalBand γ η ρ := by
    funext i
    congr 1
    · funext t
      ring
    · ring
  have h0 : (fun _ : Fin 1 => verticalBand γ (fun t => (1 - (0 : ℝ)) * h t + 0 * η t)
      ((1 - 0) * r + 0 * ρ)) = fun _ : Fin 1 => verticalBand γ h r := by
    funext i
    congr 1
    · funext t
      ring
    · ring
  have hpar' : IsTangleParam I (I.boundary S) (fun _ : Fin 1 => verticalBand γ η ρ)
      (fun j : Fin 0 => j.elim0) := by
    rw [← h1]
    exact isTangleParam_of_isBandFamily (hband 1 (right_mem_Icc.2 zero_le_one)) _
  refine ⟨hpar', 1, 0, fun u _ => verticalBand γ (fun t => (1 - u) * h t + u * η t)
      ((1 - u) * r + u * ρ), fun _ j => j.elim0, fun j _ => j.elim0,
    ⟨fun _ => ?_, fun j => j.elim0⟩,
    fun u hu => isTangleParam_of_isBandFamily (hband u hu) _, ?_, ?_⟩
  · exact contMDiff_verticalBand_family (γ := fun q : ℝ × ℝ => γ q.2)
      (hγ.comp (contMDiff_iff_contDiff.2 contDiff_snd))
      (h := fun q : ℝ × ℝ => (1 - q.1) * h q.2 + q.1 * η q.2) (by fun_prop)
      (r := fun u => (1 - u) * r + u * ρ) (by fun_prop)
  · refine Prod.ext ?_ (funext fun l => ?_)
    · change K.1.1 = bandSystemSet (fun _ : Fin 1 =>
        verticalBand γ (fun t => (1 - (0 : ℝ)) * h t + 0 * η t) ((1 - 0) * r + 0 * ρ)) _
      rw [bandSystemSet_fin_zero_right, h0, hK]
    · change K.1.2 l = bandEnds (fun j : Fin 0 => j.elim0) (fun j _ => j.elim0) l
      rw [bandEnds_fin_zero, hK' l]
  · rw [StatedTangle.ofParam_val]
    change _ = (bandSystemSet (fun _ : Fin 1 =>
      verticalBand γ (fun t => (1 - (1 : ℝ)) * h t + 1 * η t) ((1 - 1) * r + 1 * ρ)) _, _)
    rw [h1]

/-- **A closed vertical band is vertically transverse.**  The stated tangle of the vertical
band of half-width `ρ` over a closed curve `γ` with the heights `η` is vertically transverse to
all the sets `c k` at once, if `γ` crosses the `c k` transversally and the heights at two
parameters of `γ` on one `c k` which do not differ by an integer are further apart than
`2 * ρ`. -/
theorem isJointlyVerticallyTransverse_verticalBand_fin_one {ι : Type*} {c : ι → Set S}
    {γ : ℝ → S} {η : ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hpar : IsTangleParam I (I.boundary S) (fun _ : Fin 1 => verticalBand γ η ρ)
      (fun j : Fin 0 => j.elim0))
    (htr : ∀ s k, γ s ∈ c k → IsTransverseAtB I (c k) γ s)
    (hsep : ∀ k s s', γ s ∈ c k → γ s' ∈ c k → (∃ n : ℤ, s' = s + n) ∨ 2 * ρ < |η s - η s'|) :
    (StatedTangle.ofParam hpar fun j _ => j.elim0 :
      StatedSurfaceTangle I S).IsJointlyVerticallyTransverse c := by
  refine ⟨1, 0, _, _, _, hpar, rfl, fun k => ⟨fun i p _ hp => ⟨fun s _ => rfl, ?_, ?_⟩,
    fun j => j.elim0, ?_⟩⟩
  · intro s _ s' _ hss'
    change η p.1 + ρ * s < η p.1 + ρ * s'
    have := mul_lt_mul_of_pos_left hss' hρ
    linarith
  · exact htr p.1 k hp
  · intro p hp q hq hpc hqc hpq
    rw [StatedTangle.ofParam_val, bandSystemSet_fin_zero_right] at hp hq
    obtain ⟨i, t, s, hs, rfl⟩ := hp
    obtain ⟨i', t', s', hs', rfl⟩ := hq
    have hpc' : γ t ∈ c k := hpc
    have hqc' : γ t' ∈ c k := hqc
    have hpq' : η t + ρ * s = η t' + ρ * s' := hpq
    rcases hsep k t t' hpc' hqc' with ⟨n, hn⟩ | hlt
    · have e1 : γ t' = γ t := by
        rw [hn]
        simpa using (VerticalBandFamily.periodic_curve hpar.1.1).int_mul n t
      have e2 : η t' = η t := by
        rw [hn]
        simpa using (VerticalBandFamily.periodic_height hpar.1.1).int_mul n t
      rw [e2] at hpq'
      have e3 : s = s' := mul_left_cancel₀ hρ.ne' (add_left_cancel hpq')
      refine Prod.ext e1.symm ?_
      change η t + ρ * s = η t' + ρ * s'
      rw [e2, e3]
    · exfalso
      have h3 : η t - η t' = ρ * (s' - s) := by linarith
      rw [h3, abs_mul, abs_of_pos hρ] at hlt
      rw [abs_le] at hs hs'
      have h4 : |s' - s| ≤ 2 := by
        rw [abs_le]
        constructor <;> linarith [hs.1, hs.2, hs'.1, hs'.2]
      nlinarith [mul_le_mul_of_nonneg_left h4 hρ.le]

end Skein

namespace Surface.IdealTriangulation

open Skein

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*}

/-- **The heights of a vertical knot over a cut curve.**  Let the closed curve `γ` be cut by
the ideal triangulation `lam` (`IsCutStructure`) and cross its edges transversally, and let
the vertical band of half-width `r` over `γ` with the heights `h` be a boundary tangle, swept
out by the stated tangle `K`, such that two pieces of the curve which meet are wholly
separated: all the heights on one are lower by more than `2 * r` than all the heights on the
other.  Then for every half-width `ρ > 0` there are smooth heights `η` of period `1` such that

* the vertical band of half-width `ρ` over `γ` with the heights `η` is a boundary tangle;
* the heights `η` at two different crossing times of a period are further apart than `2 * ρ`;
* pieces that are wholly separated for `h` and `r` are wholly separated, in the same order,
  for `η` and `ρ`;
* `K` is isotopic to the stated tangle of the new band;
* the stated tangle of the new band is vertically transverse to all the edges at once. -/
theorem IsCutStructure.exists_heights_isotopicB {lam : IdealTriangulation S F E} {γ : ℝ → S}
    {m : ℕ} {t : ℤ → ℝ} {f : ℤ → F} {a b : ℤ → Fin 3} {y : ℤ → ℝ → Fin 3 → ℝ}
    (hcut : lam.IsCutStructure γ m t f a b y) (htr : lam.IsEdgeTransverse γ)
    {h : ℝ → ℝ} {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (hpar : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun _ : Fin 1 => verticalBand γ h r)
      (fun j : Fin 0 => j.elim0))
    (hsep : ∀ j j' : ℤ, ∀ s ∈ Icc (t j) (t (j + 1)), ∀ s' ∈ Icc (t j') (t (j' + 1)),
      γ s = γ s' → (∃ n : ℤ, s' = s + n) ∨
        (∀ u ∈ Icc (t j) (t (j + 1)), ∀ u' ∈ Icc (t j') (t (j' + 1)), h u + 2 * r < h u') ∨
        (∀ u ∈ Icc (t j) (t (j + 1)), ∀ u' ∈ Icc (t j') (t (j' + 1)), h u' + 2 * r < h u))
    {K : StatedSurfaceTangle (𝓡∂ 2) S}
    (hK : K.1.1 = bandSet (fun _ : Fin 1 => verticalBand γ h r)) (hK' : ∀ l, K.1.2 l = ∅) :
    ∃ (η : ℝ → ℝ) (hpar' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S)
        (fun _ : Fin 1 => verticalBand γ η ρ) (fun j : Fin 0 => j.elim0)),
      ContDiff ℝ ∞ η ∧ Function.Periodic η 1 ∧
      (∀ j j' : ℤ, (¬ ∃ n : ℤ, j' = j + n * m) → 2 * ρ < |η (t j) - η (t j')|) ∧
      (∀ j j' : ℤ, (∀ u ∈ Icc (t j) (t (j + 1)), ∀ u' ∈ Icc (t j') (t (j' + 1)),
          h u + 2 * r < h u') →
        ∀ u ∈ Icc (t j) (t (j + 1)), ∀ u' ∈ Icc (t j') (t (j' + 1)), η u + 2 * ρ < η u') ∧
      K.IsotopicB (StatedTangle.ofParam hpar' fun j _ => j.elim0) ∧
      (StatedTangle.ofParam hpar' fun j _ => j.elim0 :
        StatedSurfaceTangle (𝓡∂ 2) S).IsJointlyVerticallyTransverse lam.edgeSet := by
  have hb := hpar.1.1
  obtain ⟨η, hη, hηp, hcross, hpiece⟩ := exists_contDiff_heights_of_strictMono hcut.pos
    hcut.strictMono hcut.t_add (VerticalBandFamily.contDiff_height hb)
    (VerticalBandFamily.periodic_height hb) hr hρ
  have hcover : ∀ s : ℝ, ∃ j : ℤ, s ∈ Icc (t j) (t (j + 1)) := fun s =>
    (hcut.exists_mem_Ico s).imp fun _ hj => Ico_subset_Icc_self hj
  have hord : ∀ s s', γ s = γ s' → (∃ n : ℤ, s' = s + n) ∨
      (h s + 2 * r < h s' ∧ η s + 2 * ρ < η s') ∨ (h s' + 2 * r < h s ∧ η s' + 2 * ρ < η s) := by
    intro s s' e
    obtain ⟨j, hj⟩ := hcover s
    obtain ⟨j', hj'⟩ := hcover s'
    rcases hsep j j' s hj s' hj' e with hn | hlt | hlt
    · exact Or.inl hn
    · exact Or.inr (Or.inl ⟨hlt s hj s' hj', hpiece j j' hlt s hj s' hj'⟩)
    · exact Or.inr (Or.inr ⟨hlt s hj s' hj',
        hpiece j' j (fun u' hu' u hu => hlt u hu u' hu') s' hj' s hj⟩)
  obtain ⟨hpar', hiso⟩ := exists_isotopicB_verticalBand_of_order hr hρ hpar hη hηp hord hK hK'
  refine ⟨η, hpar', hη, hηp, hcross, hpiece, hiso,
    isJointlyVerticallyTransverse_verticalBand_fin_one hρ hpar' (fun s e hs => htr s e hs) ?_⟩
  intro e s s' hs hs'
  obtain ⟨j, rfl⟩ := (hcut.mem_edgeSet_iff s).1 ⟨e, hs⟩
  obtain ⟨j', rfl⟩ := (hcut.mem_edgeSet_iff s').1 ⟨e, hs'⟩
  by_cases hjj : ∃ n : ℤ, j' = j + n * m
  · obtain ⟨n, rfl⟩ := hjj
    exact Or.inl ⟨n, hcut.t_add_mul j n⟩
  · exact Or.inr (hcross j j' hjj)

end Surface.IdealTriangulation
