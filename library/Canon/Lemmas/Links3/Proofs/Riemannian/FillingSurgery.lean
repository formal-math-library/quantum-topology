/-
Fillings with a hyperbolic core as replacements of a piece by a tube.
-/
import Canon.Lemmas.Links3.Proofs.Riemannian.CoreSurgery
import Canon.Lemmas.Links3.Riemannian.WarpedTube
import Canon.Lemmas.Manifold.ImplantOn

/-!
# Every filling with a hyperbolic core is the replacement of a piece by a tube

The data of the replacement of a piece by a tube (`Riemannian.CoreSurgery`) give a filling
(`Published3.Links.CoreSurgery.IsFilling`), see `Published3.Links.CoreSurgery.isFilling`. Here is
the converse: a filling whose solid torus is hyperbolic near its core comes from such data, and its
metric is theirs.

## Main results

* `Published3.Links.CoreSurgery.exists_tubeGluing`: a solid torus with a warped metric, together
  with a collar of its boundary torus, is a `Hyperbolic.TubeGluing`.
* `Published3.Links.CoreSurgery.exists_coreSurgery`: a filling comes from data of a replacement.
-/

open Bundle Set Hyperbolic Metric
open scoped Manifold ContDiff Topology
open _root_.Riemannian (E3 CoreSurgery coord)
open _root_.Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

noncomputable section

namespace Published3.Links.CoreSurgery

/-! ### The solid torus -/

/-- The point of the solid torus with the distance `s.1` from the core and the angles `2π s.2.1` and
`2π s.2.2`. -/
def solid (s : ℝ × ℝ × ℝ) : closedBall (0 : ℂ) 1 × Circle :=
  (Tube.discPoint (projIcc 0 1 zero_le_one s.1) (Circle.exp (2 * Real.pi * s.2.1)),
    Circle.exp (2 * Real.pi * s.2.2))

/-- The coordinates of the solid torus are continuous. -/
theorem continuous_solid : Continuous solid := by
  refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (by fun_prop)
  exact (Complex.continuous_ofReal.comp (continuous_subtype_val.comp
    (continuous_projIcc.comp (by fun_prop)))).mul
      (continuous_subtype_val.comp (Circle.exp.continuous.comp (by fun_prop)))

/-- Two points on the circle agree when their angles differ by an integer. -/
theorem exp_two_pi_eq_iff (a b : ℝ) :
    Circle.exp (2 * Real.pi * a) = Circle.exp (2 * Real.pi * b) ↔ ∃ n : ℤ, b = a + n := by
  rw [eq_comm, Circle.exp_eq_exp]
  refine exists_congr fun n => ?_
  rw [show 2 * Real.pi * a + n * (2 * Real.pi) = 2 * Real.pi * (a + n) by ring]
  exact mul_right_inj' (by positivity)

/-- When two coordinates belong to one point of the solid torus. -/
theorem solid_eq_iff {s s' : ℝ × ℝ × ℝ} (hs : s.1 ∈ Icc (0 : ℝ) 1) (hs' : s'.1 ∈ Icc (0 : ℝ) 1) :
    solid s = solid s' ↔ s'.1 = s.1 ∧
      ∃ m n : ℤ, (s.1 = 0 ∨ s'.2.1 = s.2.1 + m) ∧ s'.2.2 = s.2.2 + n := by
  have e (s : ℝ × ℝ × ℝ) (hs : s.1 ∈ Icc (0 : ℝ) 1) :
      ((solid s).1 : ℂ) = s.1 * (Circle.exp (2 * Real.pi * s.2.1) : ℂ) := by
    rw [solid, Tube.coe_discPoint, projIcc_of_mem _ hs]
  constructor
  · intro h
    have h1 := congrArg (fun q : closedBall (0 : ℂ) 1 × Circle => (q.1 : ℂ)) h
    simp only [e s hs, e s' hs'] at h1
    have h2 := congrArg norm h1
    simp only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hs.1, Real.norm_of_nonneg hs'.1] at h2
    obtain ⟨n, hn⟩ := (exp_two_pi_eq_iff _ _).1 (congrArg Prod.snd h)
    rcases eq_or_ne s.1 0 with h0 | h0
    · exact ⟨h2.symm, 0, n, Or.inl h0, hn⟩
    · rw [← h2] at h1
      obtain ⟨m, hm⟩ := (exp_two_pi_eq_iff _ _).1
        (Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h0) h1))
      exact ⟨h2.symm, m, n, Or.inr hm, hn⟩
  · rintro ⟨h1, m, n, h2, h3⟩
    refine Prod.ext (Subtype.ext ?_) ((exp_two_pi_eq_iff _ _).2 ⟨n, h3⟩)
    rw [e s hs, e s' hs', h1]
    rcases h2 with h2 | h2
    · simp [h2]
    · rw [(exp_two_pi_eq_iff _ _).2 ⟨m, h2⟩]

/-- Every point of the solid torus has coordinates in the unit cube. -/
theorem exists_solid_eq (q : closedBall (0 : ℂ) 1 × Circle) :
    ∃ s ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, solid s = q := by
  have angle (u : Circle) : ∃ a ∈ Icc (0 : ℝ) 1, Circle.exp (2 * Real.pi * a) = u := by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective u
    refine ⟨Int.fract (t / (2 * Real.pi)), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
    have h : t = 2 * Real.pi * (t / (2 * Real.pi)) := by field_simp
    conv_rhs => rw [h]
    exact (exp_two_pi_eq_iff _ _).2 ⟨⌊t / (2 * Real.pi)⌋, (Int.fract_add_floor _).symm⟩
  have hq := mem_closedBall_zero_iff.1 q.1.2
  obtain ⟨b, hb, hbq⟩ := angle q.2
  obtain ⟨a, ha, haq⟩ : ∃ a ∈ Icc (0 : ℝ) 1,
      (‖(q.1 : ℂ)‖ : ℂ) * (Circle.exp (2 * Real.pi * a) : ℂ) = q.1 := by
    rcases eq_or_ne (q.1 : ℂ) 0 with h | h
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [h]⟩
    · have hn : (‖(q.1 : ℂ)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h)
      obtain ⟨a, ha, hu⟩ := angle ⟨q.1 / ‖(q.1 : ℂ)‖, by
        simp [Submonoid.unitSphere, h]⟩
      exact ⟨a, ha, by rw [hu]; exact mul_div_cancel₀ _ hn⟩
  refine ⟨(‖(q.1 : ℂ)‖, a, b), ⟨⟨norm_nonneg _, hq⟩, ha, hb⟩, Prod.ext (Subtype.ext ?_) hbq⟩
  rw [solid, Tube.coe_discPoint, projIcc_of_mem _ ⟨norm_nonneg _, hq⟩]
  exact haq

section Inside

variable {N : Type*} [TopologicalSpace N] {r₀ θ : ℝ} {T : E3 → N}

/-- The cylindrical coordinates in a tube of radius `-r₀` of a point of the solid torus. -/
def tubePoint (r₀ θ : ℝ) (s : ℝ × ℝ × ℝ) : E3 := !₂[r₀ - r₀ * s.1, s.2.1 + θ * s.2.2, s.2.2]

/-- The points of the solid torus are those of the closed tube. -/
theorem tubePoint_mem (hr₀ : r₀ < 0) {s : ℝ × ℝ × ℝ} (hs : s.1 ∈ Icc (0 : ℝ) 1) :
    tubePoint r₀ θ s 0 ∈ Icc r₀ 0 := by
  obtain ⟨h1, h2⟩ := hs
  simp only [tubePoint]
  constructor <;> simp <;> nlinarith

/-- **The solid torus.** Cylindrical coordinates of a tube give an embedding of the solid torus. -/
theorem exists_inside (hr₀ : r₀ < 0) (hc : ContinuousOn T {y | y 0 ∈ Icc r₀ 0})
    (hT : ∀ y y' : E3, y 0 ∈ Icc r₀ 0 → y' 0 ∈ Icc r₀ 0 → (T y = T y' ↔ y' 0 = y 0 ∧
      ∃ m n : ℤ, (y 0 = r₀ ∨ y' 1 = y 1 + m + n * θ) ∧ y' 2 = y 2 + n)) :
    ∃ φ : closedBall (0 : ℂ) 1 × Circle → N, Continuous φ ∧ Function.Injective φ ∧
      ∀ s : ℝ × ℝ × ℝ, s.1 ∈ Icc (0 : ℝ) 1 → φ (solid s) = T (tubePoint r₀ θ s) := by
  have key (s s' : ℝ × ℝ × ℝ) (hs : s.1 ∈ Icc (0 : ℝ) 1) (hs' : s'.1 ∈ Icc (0 : ℝ) 1) :
      T (tubePoint r₀ θ s) = T (tubePoint r₀ θ s') ↔ solid s = solid s' := by
    rw [hT _ _ (tubePoint_mem hr₀ hs) (tubePoint_mem hr₀ hs'), solid_eq_iff hs hs']
    refine and_congr ?_ (exists_congr fun m => exists_congr fun n => and_congr_left fun h => ?_)
    · simp [tubePoint, hr₀.ne]
    · replace h : s'.2.2 = s.2.2 + n := h
      refine or_congr (by simp [tubePoint, hr₀.ne]) ?_
      simp only [tubePoint]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, h]
      constructor <;> intro h' <;> linarith
  choose S hS hSq using exists_solid_eq
  have hφ (s : ℝ × ℝ × ℝ) (hs : s.1 ∈ Icc (0 : ℝ) 1) :
      T (tubePoint r₀ θ (S (solid s))) = T (tubePoint r₀ θ s) :=
    (key _ _ (hS _).1 hs).2 (hSq _)
  refine ⟨fun q => T (tubePoint r₀ θ (S q)), ?_, fun q q' h => ?_, hφ⟩
  · refine continuous_iff_isClosed.2 fun C hC => ?_
    have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    have hcont : Continuous (tubePoint r₀ θ) := by
      unfold tubePoint
      fun_prop
    have h1 : ContinuousOn (fun s => T (tubePoint r₀ θ s))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      hc.comp hcont.continuousOn fun s hs => tubePoint_mem hr₀ hs.1
    have e : (fun q => T (tubePoint r₀ θ (S q))) ⁻¹' C = solid ''
        ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩
          (fun s => T (tubePoint r₀ θ s)) ⁻¹' C) := by
      ext q
      constructor
      · exact fun hq => ⟨S q, ⟨hS q, hq⟩, hSq q⟩
      · rintro ⟨s, ⟨hs, hsC⟩, rfl⟩
        change T (tubePoint r₀ θ (S (solid s))) ∈ C
        rw [hφ s hs.1]
        exact hsC
    rw [e]
    exact ((hK.of_isClosed_subset (h1.preimage_isClosed_of_isClosed hK.isClosed hC)
      inter_subset_left).image continuous_solid).isClosed
  · rw [← hSq q, ← hSq q', ← key _ _ (hS q).1 (hS q').1]
    exact h

end Inside

/-! ### The warping functions -/

/-- A positive function that agrees near zero with another one is changed into a function that
agrees with the other one on the left of a point and is positive on the right. -/
theorem exists_extension {φ ψ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) {κ b c : ℝ}
    (hκ : 0 < κ) (hb : 2 * κ ≤ b) (hc : b < c) (h : ∀ r, |r| < 2 * κ → φ r = ψ r)
    (hpos : ∀ r ∈ Ioo 0 c, 0 < φ r) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ r ≤ κ, f r = ψ r) ∧ (∀ r, 0 ≤ r → r ≤ b → f r = φ r) ∧
      ∀ r, κ < r → 0 < f r := by
  let σ : ℝ → ℝ := fun r => Real.smoothTransition ((r - b) / (c - b))
  have hσ : ContDiff ℝ ∞ σ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hσ0 (r : ℝ) (hr : r ≤ b) : σ r = 0 := Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hσ1 (r : ℝ) (hr : c ≤ r) : σ r = 1 := Real.smoothTransition.one_of_one_le
    ((one_le_div (by linarith)).2 (by linarith))
  let g : ℝ → ℝ := fun r => (1 - σ r) * φ r + σ r
  have hg : ContDiff ℝ ∞ g := ((contDiff_const.sub hσ).mul hφ).add hσ
  have hgφ (r : ℝ) (hr : r ≤ b) : g r = φ r := by simp [g, hσ0 r hr]
  let f : ℝ → ℝ := fun r => if r ≤ κ then ψ r else g r
  have hfψ (r : ℝ) (hr : r < 2 * κ) : f r = ψ r := by
    by_cases h' : r ≤ κ
    · exact if_pos h'
    · exact (if_neg h').trans ((hgφ r (by linarith)).trans (h r (abs_lt.2 ⟨by linarith, hr⟩)))
  have hfg (r : ℝ) (hr : κ < r) : f r = g r := if_neg hr.not_ge
  refine ⟨f, contDiff_iff_contDiffAt.2 fun r => ?_, fun r hr => if_pos hr, fun r h0 hr => ?_,
    fun r hr => ?_⟩
  · rcases lt_or_ge r (2 * κ) with hr | hr
    · exact hψ.contDiffAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Iio.mem_nhds hr) hfψ)
    · exact hg.contDiffAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (show κ < r by linarith)) hfg)
  · rcases lt_or_ge r (2 * κ) with hr' | hr'
    · exact (hfψ r hr').trans (h r (abs_lt.2 ⟨by linarith, hr'⟩)).symm
    · exact (hfg r (by linarith)).trans (hgφ r hr)
  · rw [hfg r hr]
    have h0 := Real.smoothTransition.nonneg ((r - b) / (c - b))
    have h1 := Real.smoothTransition.le_one ((r - b) / (c - b))
    rcases lt_or_ge r c with hr' | hr'
    · have h2 := hpos r ⟨hκ.trans hr, hr'⟩
      change 0 < (1 - σ r) * φ r + σ r
      rcases eq_or_lt_of_le h0 with h3 | h3
      · change 0 = σ r at h3
        rw [← h3]
        simpa using h2
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 h1) h2.le) h3
    · simp [g, hσ1 r hr']

/-! ### The tube -/

/-- The cylindrical coordinates in which the boundary torus is at `0` and the periods are integers,
of a point in those of the tube. -/
def back (r₀ b : ℝ) (z : E3) : E3 := !₂[z 0 + r₀, z 1 / (2 * Real.pi), z 2 / b]

/-- The change of coordinates is smooth. -/
theorem contDiff_back (r₀ b : ℝ) : ContDiff ℝ ∞ (back r₀ b) := by
  refine contDiff_euclidean.2 fun i => ?_
  have h (i : Fin 3) : ContDiff ℝ ∞ fun z : E3 => z i := (coord i).contDiff
  fin_cases i
  · exact (h 0).add contDiff_const
  · exact (h 1).div_const _
  · exact (h 2).div_const _

variable {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N]
  {G' : ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : N => TangentSpace (𝓡 3) x)}

/-- **The tube of a filling.** A solid torus with a warped metric is a solid torus with a collar. -/
theorem exists_tubeGluing {F H : ℝ → ℝ} {r₀ θ ε κ b : ℝ} {T : E3 → N} (hF : ContDiff ℝ ∞ F)
    (hH : ContDiff ℝ ∞ H) (h0 : ∀ r ∈ Ioo r₀ ε, F r ≠ 0 ∧ H r ≠ 0) (hε : 0 < ε) (hκ : 0 < κ)
    (hκr : κ ≤ -r₀) (hb : 0 < b) (hc : ContinuousOn T {y | y 0 ∈ Icc r₀ 0})
    (hT : ∀ y y' : E3, y 0 ∈ Icc r₀ 0 → y' 0 ∈ Icc r₀ 0 → (T y = T y' ↔ y' 0 = y 0 ∧
      ∃ m n : ℤ, (y 0 = r₀ ∨ y' 1 = y 1 + m + n * θ) ∧ y' 2 = y 2 + n))
    (hs : ContMDiffOn (𝓡 3) (𝓡 3) ∞ T {y | y 0 ∈ Ioo r₀ ε})
    (hi : ∀ y, y 0 ∈ Ioo r₀ ε → ∀ u v : E3, G'.inner (T y) (mfderiv (𝓡 3) (𝓡 3) T y u)
      (mfderiv (𝓡 3) (𝓡 3) T y v) = Riemannian.warpedMetric F H y u v) :
    ∃ G : TubeGluing N, G.core = κ ∧ G.R = -r₀ ∧ G.c = 1 ∧ G.shear = 2 * Real.pi * θ ∧
      G.height = b ∧ G.reach < -r₀ + ε ∧ (∀ z, z 0 ∈ Ico 0 G.reach → G.param z = T (back r₀ b z)) ∧
      (∀ z, G.outside z = T (back r₀ b z)) ∧ range G.inside = T '' {y | y 0 ∈ Icc r₀ 0} := by
  have hr₀ : r₀ < 0 := by linarith
  obtain ⟨δ, ⟨hδ, hδε⟩, hcol⟩ := Riemannian.WarpedTube.exists_collar hF hH h0 hr₀ hε hc hT hs hi
  obtain ⟨φ, hφc, hφi, hφ⟩ := exists_inside hr₀ hc hT
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hpolar (z : E3) (hz : z 0 ∈ Icc 0 (-r₀)) :
      φ (Tube.polar (-r₀) 1 (2 * Real.pi * θ) b z) = T (back r₀ b z) := by
    have e1 : Tube.polar (-r₀) 1 (2 * Real.pi * θ) b z =
        solid (z 0 / -r₀, (z 1 - 2 * Real.pi * θ * z 2 / b) / (2 * Real.pi), z 2 / b) := by
      have h1 : 1 * (z 1 - 2 * Real.pi * θ * z 2 / b) =
          2 * Real.pi * ((z 1 - 2 * Real.pi * θ * z 2 / b) / (2 * Real.pi)) := by field_simp
      have h2 : 2 * Real.pi * z 2 / b = 2 * Real.pi * (z 2 / b) := by ring
      simp only [Tube.polar, solid, h1, h2]
    have e2 : tubePoint r₀ θ (z 0 / -r₀, (z 1 - 2 * Real.pi * θ * z 2 / b) / (2 * Real.pi),
        z 2 / b) = back r₀ b z := by
      have := hr₀.ne
      ext i
      fin_cases i
      · simp [tubePoint, back]
        field_simp
        ring
      · simp [tubePoint, back]
        field_simp
        ring
      · rfl
    rw [e1, hφ _ ⟨div_nonneg hz.1 (by linarith), (div_le_one (by linarith)).2 hz.2⟩, e2]
  have hback (z : E3) : back r₀ b z 0 = z 0 + r₀ := rfl
  have hcomp {z z' : E3} {m n : ℤ}
      (h : back r₀ b z' = Riemannian.WarpedTube.shift θ m n (back r₀ b z)) :
      z' 0 = z 0 ∧ z' 1 = z 1 + m * (2 * Real.pi / 1) + n * (2 * Real.pi * θ) ∧
        z' 2 = z 2 + n * b := by
    have h1 : z' 0 + r₀ = z 0 + r₀ := congrArg (fun y : E3 => y 0) h
    have h2 : z' 1 / (2 * Real.pi) = z 1 / (2 * Real.pi) + m + n * θ :=
      congrArg (fun y : E3 => y 1) h
    have h3 : z' 2 / b = z 2 / b + n := congrArg (fun y : E3 => y 2) h
    field_simp at h2 h3
    exact ⟨by linarith, by linarith, by linarith⟩
  have hrange : range φ = T '' {y | y 0 ∈ Icc r₀ 0} := by
    ext p
    constructor
    · rintro ⟨q, rfl⟩
      obtain ⟨s, hs, rfl⟩ := exists_solid_eq q
      exact ⟨_, tubePoint_mem hr₀ hs.1, (hφ s hs.1).symm⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨Tube.polar (-r₀) 1 (2 * Real.pi * θ) b !₂[y 0 - r₀, 2 * Real.pi * y 1, b * y 2], ?_⟩
      rw [hpolar _ ⟨by simpa using hy.1, by simpa using hy.2⟩]
      congr 1
      ext i
      fin_cases i <;> simp [back]
      field_simp
  let G : TubeGluing N :=
    { core := κ
      R := -r₀
      reach := -r₀ + δ / 2
      c := 1
      shear := 2 * Real.pi * θ
      height := b
      inside := φ
      outside := fun z => T (back r₀ b z)
      core_pos := hκ
      core_le := hκr
      lt_reach := by linarith
      c_pos := one_pos
      height_ne := hb.ne'
      continuous_inside := hφc
      injective_inside := hφi
      continuousOn_outside := hs.continuousOn.comp (contDiff_back r₀ b).continuous.continuousOn
        fun z hz => by
          show z 0 + r₀ ∈ Ioo r₀ ε
          exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
      glue := fun z hz => hpolar z ⟨by linarith, hz.le⟩
      outside_eq := fun z z' h0 h1 h0' h1' he => by
        obtain ⟨m, n, h⟩ := hcol _ _ (by rw [hback]; exact ⟨by linarith, by linarith⟩)
          (by rw [hback]; exact ⟨by linarith, by linarith⟩) he
        exact ⟨(hcomp h).1, m, n, (hcomp h).2⟩
      outside_add := fun m n z hz hz' => by
        have e : back r₀ b (z + !₂[0, m * (2 * Real.pi / 1) + n * (2 * Real.pi * θ), n * b]) =
            Riemannian.WarpedTube.shift θ m n (back r₀ b z) := by
          ext i
          fin_cases i
          · simp [back, Riemannian.WarpedTube.shift]
          · simp [back, Riemannian.WarpedTube.shift]
            field_simp
            ring
          · simp [back, Riemannian.WarpedTube.shift]
            field_simp
        rw [e]
        exact Riemannian.WarpedTube.apply_shift hF hH h0 hr₀ hε hT hs hi m n
          (by rw [hback]; exact ⟨by linarith, by linarith⟩)
      outside_notMem := fun z h0 h1 ⟨q, hq⟩ => by
        obtain ⟨s, hs, rfl⟩ := exists_solid_eq q
        rw [hφ s hs.1] at hq
        have h2 := tubePoint_mem (θ := θ) hr₀ hs.1
        obtain ⟨m, n, h⟩ := hcol _ _ (by rw [hback]; exact ⟨by linarith, by linarith⟩)
          ⟨h2.1, h2.2.trans_lt hδ⟩ hq.symm
        have h3 : tubePoint r₀ θ s 0 = z 0 + r₀ := congrArg (fun y : E3 => y 0) h
        linarith [h2.2] }
  refine ⟨G, rfl, rfl, rfl, rfl, rfl, by show -r₀ + δ / 2 < _; linarith, fun z hz => ?_,
    fun z => rfl, hrange⟩
  rcases le_total (z 0) G.R with h | h
  · exact (G.param_of_le h).trans (hpolar z ⟨hz.1, h⟩)
  · exact G.param_of_ge h

omit [T2Space N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N] in
/-- The coordinates of the boundary torus and those of the tube. -/
theorem back_cylinder {G : TubeGluing N} {r₀ : ℝ} (hR : G.R = -r₀) (hc : G.c = 1) (y : E3) :
    back r₀ G.height (cylinder G y) = y := by
  have h := G.height_ne
  ext i
  fin_cases i
  · simp [back, cylinder_apply, hR]
  · simp [back, cylinder_apply, hc]
  · simp [back, cylinder_apply]
    field_simp

omit [T2Space N] in
/-- The metric of the tube in its own coordinates. -/
theorem contMDiffAt_back {F H f h : ℝ → ℝ} {r₀ ε b : ℝ} {T : E3 → N} (hb : b ≠ 0)
    (hs : ContMDiffOn (𝓡 3) (𝓡 3) ∞ T {y | y 0 ∈ Ioo r₀ ε})
    (hi : ∀ y, y 0 ∈ Ioo r₀ ε → ∀ u v : E3, G'.inner (T y) (mfderiv (𝓡 3) (𝓡 3) T y u)
      (mfderiv (𝓡 3) (𝓡 3) T y v) = Riemannian.warpedMetric F H y u v) {z : E3}
    (hz : z 0 ∈ Ioo 0 (-r₀ + ε)) (hf : F (z 0 + r₀) = 2 * Real.pi * f (z 0))
    (hh : H (z 0 + r₀) = b * h (z 0)) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun z => T (back r₀ b z)) z ∧ ∀ u v : E3,
      G'.inner (T (back r₀ b z)) (mfderiv (𝓡 3) (𝓡 3) (fun z => T (back r₀ b z)) z u)
        (mfderiv (𝓡 3) (𝓡 3) (fun z => T (back r₀ b z)) z v) =
          _root_.Riemannian.warpedMetric (fun r => 1 * f r) (fun r => 1 * h r) z u v := by
  have hz' : back r₀ b z 0 ∈ Ioo r₀ ε := by
    show z 0 + r₀ ∈ Ioo r₀ ε
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have ho : IsOpen {y : E3 | y 0 ∈ Ioo r₀ ε} := isOpen_Ioo.preimage (coord 0).continuous
  have hT : ContMDiffAt (𝓡 3) (𝓡 3) ∞ T (back r₀ b z) := hs.contMDiffAt (ho.mem_nhds hz')
  refine ⟨hT.comp z (contDiff_back r₀ b).contMDiff.contMDiffAt, fun u v => ?_⟩
  have e : back r₀ b = fun z => stretch (2 * Real.pi)⁻¹ b⁻¹ z + EuclideanSpace.single 0 r₀ := by
    funext z
    ext i
    fin_cases i <;> simp [back, stretch_apply, div_eq_inv_mul]
  have hd : mfderiv (𝓡 3) (𝓡 3) (fun z => T (back r₀ b z)) z =
      (mfderiv (𝓡 3) (𝓡 3) T (back r₀ b z) : E3 →L[ℝ] _).comp (stretch (2 * Real.pi)⁻¹ b⁻¹) := by
    have h1 : fderiv ℝ (back r₀ b) z = stretch (2 * Real.pi)⁻¹ b⁻¹ := by
      rw [e]
      exact ((stretch _ _).hasFDerivAt.add_const _).fderiv
    rw [← h1, ← mfderiv_eq_fderiv]
    exact mfderiv_comp z (hT.mdifferentiableAt (by simp))
      (((contDiff_back r₀ b).differentiable (by simp) z).mdifferentiableAt)
  rw [hd]
  refine (hi _ hz' (stretch _ _ u) (stretch _ _ v)).trans ?_
  rw [_root_.Riemannian.warpedMetric_apply, stretch_apply, stretch_apply]
  have h0 : back r₀ b z 0 = z 0 + r₀ := rfl
  simp [Riemannian.warpedMetric, h0, hf, hh]
  field_simp

section Piece

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : M => TangentSpace (𝓡 3) x)} {s : Set M}
  {ι : M → N}

omit [T2Space N] in
/-- A map that keeps the metric is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_of_inner (hs : IsOpen s) (hι : ContMDiffOn (𝓡 3) (𝓡 3) ∞ ι s)
    (hi : ∀ x ∈ s, ∀ u v : TangentSpace (𝓡 3) x, G'.inner (ι x) (mfderiv (𝓡 3) (𝓡 3) ι x u)
      (mfderiv (𝓡 3) (𝓡 3) ι x v) = g.inner x u v) {x : M} (hx : x ∈ s) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ι x := by
  let A : E3 →ₗ[ℝ] E3 := (mfderiv (𝓡 3) (𝓡 3) ι x : E3 →L[ℝ] E3).toLinearMap
  have hinj : Function.Injective A := (injective_iff_map_eq_zero A).2 fun u hu => by
    by_contra h
    have h1 := hi x hx u u
    rw [show mfderiv (𝓡 3) (𝓡 3) ι x u = 0 from hu] at h1
    simp only [map_zero] at h1
    exact (g.pos x u h).ne h1
  exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Filter.eventually_of_mem (hs.mem_nhds hx) fun z hz =>
      hι.contMDiffAt (hs.mem_nhds hz))
    ⟨hinj, show Function.Surjective A from LinearMap.surjective_of_injective hinj⟩

omit [T2Space N] in
/-- A map to the image of an open part, followed by the inverse of a map that keeps the metric, is
smooth and pulls the metric back to the same form. -/
theorem contMDiffOn_invFunOn_comp (hs : IsOpen s) (hinj : InjOn ι s)
    (hι : ContMDiffOn (𝓡 3) (𝓡 3) ∞ ι s)
    (hi : ∀ x ∈ s, ∀ u v : TangentSpace (𝓡 3) x, G'.inner (ι x) (mfderiv (𝓡 3) (𝓡 3) ι x u)
      (mfderiv (𝓡 3) (𝓡 3) ι x v) = g.inner x u v) {S : Set E3} (hS : IsOpen S) {q : E3 → N}
    (hq : ContMDiffOn (𝓡 3) (𝓡 3) ∞ q S) (hqs : MapsTo q S (ι '' s)) [Nonempty M] :
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ (fun z => Function.invFunOn ι s (q z)) S ∧
      ∀ z ∈ S, ∀ u v : E3, g.inner (Function.invFunOn ι s (q z))
        (mfderiv (𝓡 3) (𝓡 3) (fun z => Function.invFunOn ι s (q z)) z u)
        (mfderiv (𝓡 3) (𝓡 3) (fun z => Function.invFunOn ι s (q z)) z v) =
          G'.inner (q z) (mfderiv (𝓡 3) (𝓡 3) q z u) (mfderiv (𝓡 3) (𝓡 3) q z v) := by
  have key (z : E3) (hz : z ∈ S) :
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun z => Function.invFunOn ι s (q z)) z := by
    obtain ⟨x, hx, hxz⟩ := hqs hz
    have h1 := (Manifold.isLocalDiffeomorphAt_invFunOn hs hinj hx
      (isLocalDiffeomorphAt_of_inner hs hι hi hx)).contMDiffAt
    rw [hxz] at h1
    exact h1.comp z (hq.contMDiffAt (hS.mem_nhds hz))
  refine ⟨fun z hz => (key z hz).contMDiffWithinAt, fun z hz u v => ?_⟩
  have hm (z : E3) (hz : z ∈ S) : Function.invFunOn ι s (q z) ∈ s ∧
      ι (Function.invFunOn ι s (q z)) = q z :=
    ⟨Function.invFunOn_mem (hqs hz), Function.invFunOn_eq (hqs hz)⟩
  have he : q =ᶠ[𝓝 z] ι ∘ fun z => Function.invFunOn ι s (q z) :=
    Filter.eventually_of_mem (hS.mem_nhds hz) fun w hw => (hm w hw).2.symm
  rw [← hi _ (hm z hz).1, he.mfderiv_eq, mfderiv_comp z
    ((hι.contMDiffAt (hs.mem_nhds (hm z hz).1)).mdifferentiableAt (by simp))
    ((key z hz).mdifferentiableAt (by simp))]
  exact _root_.Riemannian.form_congr G'.inner (hm z hz).2 _ _

end Piece

/-- **Every filling with a hyperbolic core is the replacement of a piece by a tube.** If a manifold
with a metric is obtained from a part of another one by filling in a solid torus with a warped
metric that is hyperbolic near its core, it comes from data of a replacement that keep this part and
have the same solid torus, and its metric is the one that these data determine. -/
theorem exists_coreSurgery {M : Type} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold (𝓡 3) ∞ M]
    {g : ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : M => TangentSpace (𝓡 3) x)} {s : Set M}
    {ι : M → N} {F H : ℝ → ℝ} {r₀ θ b : ℝ} {T : E3 → N}
    (h : IsFilling g s G' ι F H r₀ θ T) (hF : ContDiff ℝ ∞ F)
    (hH : ContDiff ℝ ∞ H) (hpos : ∀ r ∈ Ioc r₀ 0, 0 < F r ∧ 0 < H r) (hb : 0 < b)
    (hcore : ∀ᶠ r in 𝓝 r₀,
      F r = 2 * Real.pi * Real.sinh (r - r₀) ∧ H r = b * Real.cosh (r - r₀)) :
    ∃ P : CoreSurgery g N, IsMetricOf P G' ∧ P.part = s ∧ P.incl = ι ∧ P.tube.R = -r₀ ∧
      P.tube.c * P.tube.shear / (2 * Real.pi) = θ ∧
      (∀ y, y 0 ∈ Icc r₀ 0 → P.tube.param (cylinder P.tube y) = T y) ∧
      ∀ r ∈ Icc r₀ 0, F r = 2 * Real.pi * P.f (r + P.tube.R) ∧
        H r = P.tube.c * |P.tube.height| * P.h (r + P.tube.R) := by
  obtain ⟨hs, hinj, hι, hι', hr₀, hc, hrange, hT, ε₁, hε₁, hTs, hTi⟩ := h
  obtain ⟨ρ, hρ, hρpos⟩ : ∃ ρ > 0, ∀ r, |r| < ρ → 0 < F r ∧ 0 < H r := by
    obtain ⟨hF0, hH0⟩ := hpos 0 ⟨hr₀, le_rfl⟩
    obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff.1
      ((hF.continuous.continuousAt.eventually_const_lt hF0).and
        (hH.continuous.continuousAt.eventually_const_lt hH0))
    exact ⟨ρ, hρ, fun r hr => h (by simpa using hr)⟩
  obtain ⟨κ₀, hκ₀, hcore⟩ := Metric.eventually_nhds_iff.1 hcore
  obtain ⟨ε, hε, hε1, hε2⟩ : ∃ ε > 0, ε ≤ ε₁ ∧ ε ≤ ρ :=
    ⟨min ε₁ ρ, lt_min hε₁ hρ, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨κ, hκ, hκ1, hκ2⟩ : ∃ κ > 0, 2 * κ ≤ κ₀ ∧ 2 * κ ≤ -r₀ :=
    ⟨min κ₀ (-r₀) / 2, by have := lt_min hκ₀ (neg_pos.2 hr₀); linarith,
      by linarith [min_le_left κ₀ (-r₀)], by linarith [min_le_right κ₀ (-r₀)]⟩
  have hpos' (r : ℝ) (hr : r ∈ Ioo r₀ ε) : 0 < F r ∧ 0 < H r := by
    rcases le_or_gt r 0 with h | h
    · exact hpos r ⟨hr.1, h⟩
    · exact hρpos r (by rw [abs_of_pos h]; exact hr.2.trans_le hε2)
  replace hTs : ContMDiffOn (𝓡 3) (𝓡 3) ∞ T {y | y 0 ∈ Ioo r₀ ε} :=
    hTs.mono fun y hy => ⟨hy.1, hy.2.trans_le hε1⟩
  replace hTi : ∀ y : E3, y 0 ∈ Ioo r₀ ε → ∀ u v : E3, G'.inner (T y) (mfderiv (𝓡 3) (𝓡 3) T y u)
      (mfderiv (𝓡 3) (𝓡 3) T y v) = Riemannian.warpedMetric F H y u v :=
    fun y hy => hTi y ⟨hy.1, hy.2.trans_le hε1⟩
  obtain ⟨G, hGκ, hGR, hGc, hGs, hGh, hGr, hGp, hGo, hGi⟩ := exists_tubeGluing hF hH
    (fun r hr => ⟨(hpos' r hr).1.ne', (hpos' r hr).2.ne'⟩) hε hκ (by linarith) hb hc hT hTs hTi
  have hpi := Real.pi_pos
  have hGlt := G.lt_reach
  obtain ⟨f, hf, hf1, hf2, hf3⟩ := exists_extension (φ := fun r => F (r + r₀) / (2 * Real.pi))
    (ψ := Real.sinh) (κ := κ) (b := G.reach) (c := -r₀ + ε)
    ((hF.comp (contDiff_id.add contDiff_const)).div_const _) Real.contDiff_sinh hκ (by linarith) hGr
    (fun r hr => by
      have h := (hcore (y := r + r₀) (by simpa using hr.trans_le hκ1)).1
      rw [h]
      field_simp
      simp)
    (fun r hr => div_pos (hpos' _ ⟨by linarith [hr.1], by linarith [hr.2]⟩).1 (by positivity))
  obtain ⟨k, hk, hk1, hk2, hk3⟩ := exists_extension (φ := fun r => H (r + r₀) / b)
    (ψ := Real.cosh) (κ := κ) (b := G.reach) (c := -r₀ + ε)
    ((hH.comp (contDiff_id.add contDiff_const)).div_const _) Real.contDiff_cosh hκ (by linarith) hGr
    (fun r hr => by
      have h := (hcore (y := r + r₀) (by simpa using hr.trans_le hκ1)).2
      rw [h]
      field_simp
      simp)
    (fun r hr => div_pos (hpos' _ ⟨by linarith [hr.1], by linarith [hr.2]⟩).2 hb)
  have hfF (r : ℝ) (h0 : 0 ≤ r) (hr : r ≤ G.reach) : F (r + r₀) = 2 * Real.pi * f r := by
    rw [hf2 r h0 hr]
    field_simp
  have hkH (r : ℝ) (h0 : 0 ≤ r) (hr : r ≤ G.reach) : H (r + r₀) = b * k r := by
    rw [hk2 r h0 hr]
    field_simp
  -- the tube in its own coordinates
  have hq (z : E3) (hz : z ∈ G.dom) := contMDiffAt_back (f := f) (h := k) hb.ne' hTs hTi
    ⟨hz.1, hz.2.trans hGr⟩ (hfF _ hz.1.le hz.2.le) (hkH _ hz.1.le hz.2.le)
  have hslab : G.slab ⊆ G.dom := fun z hz => ⟨G.R_pos.trans hz.1, hz.2⟩
  have hslabo : IsOpen G.slab := (isOpen_lt continuous_const (coord 0).continuous).inter
    (isOpen_lt (coord 0).continuous continuous_const)
  have hmaps : MapsTo (fun z => T (back r₀ b z)) G.slab (ι '' s) := fun z hz => by
    by_contra h
    refine G.outside_notMem z hz.1 hz.2 ?_
    rw [hGi, hrange, hGo]
    exact h
  have : Nonempty M := by
    obtain ⟨x, -⟩ := hmaps (x := !₂[(G.R + G.reach) / 2, 0, 0])
      ⟨by simp; linarith, by simp; linarith⟩
    exact ⟨x⟩
  obtain ⟨hcol, hcol'⟩ := contMDiffOn_invFunOn_comp hs hinj hι hι' hslabo
    (fun z hz => (hq z (hslab hz)).1.contMDiffWithinAt) hmaps
  let P : CoreSurgery g N :=
    { tube := G
      part := s
      idx := M
      chart := chartAt E3
      incl := ι
      f := f
      h := k
      collar := fun z => Function.invFunOn ι s (T (back r₀ b z))
      isOpen_part := hs
      mem_atlas := fun x => chart_mem_atlas E3 x
      exists_mem_source := fun x _ => ⟨x, mem_chart_source E3 x⟩
      continuousOn_incl := hι.continuousOn
      injOn_incl := hinj
      contDiff_f := hf
      contDiff_h := hk
      eq_hyperbolic := fun r hr => ⟨hf1 r (hr.trans_eq hGκ), hk1 r (hr.trans_eq hGκ)⟩
      f_pos := fun r hr => by
        rcases le_or_gt r κ with h | h
        · exact (hf1 r h).symm ▸ Real.sinh_pos_iff.2 hr
        · exact hf3 r h
      h_pos := fun r => by
        rcases le_or_gt r κ with h | h
        · exact (hk1 r h).symm ▸ Real.cosh_pos r
        · exact hk3 r h
      contMDiffOn_collar := hcol
      mapsTo_collar := fun z hz => Function.invFunOn_mem (hmaps hz)
      incl_collar := fun z hz => (Function.invFunOn_eq (hmaps hz)).trans (hGo z).symm
      inner_collar := fun z hz u v => by
        rw [hGc]
        exact (hcol' z hz u v).trans ((hq z (hslab hz)).2 u v)
      incl_notMem := fun x hx h => by
        rw [hGi, hrange] at h
        exact h ⟨x, hx, rfl⟩
      cover := fun p => by
        rw [hGi, hrange]
        exact em _ }
  refine ⟨P, ⟨fun a => ?_, ?_⟩, rfl, rfl, hGR, ?_, fun y hy => ?_, fun r hr => ?_⟩
  · have hm (y : E3) (hy : y ∈ P.pieceDom a) :
        ContMDiffAt (𝓡 3) (𝓡 3) ∞ ι ((chartAt E3 a).symm y) ∧
          ContMDiffAt (𝓡 3) (𝓡 3) ∞ (chartAt E3 a).symm y :=
      ⟨hι.contMDiffAt (hs.mem_nhds hy.2), contMDiffAt_symm_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas (chart_mem_atlas E3 a)) hy.1⟩
    refine ⟨fun y hy => ((hm y hy).1.comp y (hm y hy).2).contMDiffWithinAt, fun y hy u v => ?_⟩
    have hd : mfderiv (𝓡 3) (𝓡 3) (P.pieceParam a) y =
        (mfderiv (𝓡 3) (𝓡 3) ι ((chartAt E3 a).symm y) : E3 →L[ℝ] _).comp
          (mfderiv (𝓡 3) (𝓡 3) (chartAt E3 a).symm y : E3 →L[ℝ] _) :=
      mfderiv_comp y ((hm y hy).1.mdifferentiableAt (by simp))
        ((hm y hy).2.mdifferentiableAt (by simp))
    rw [hd]
    exact hι' _ hy.2 _ _
  · have he (z : E3) (hz : z ∈ G.dom) : G.param =ᶠ[𝓝 z] fun z => T (back r₀ b z) :=
      Filter.eventually_of_mem (G.isOpen_dom.mem_nhds hz) fun w hw => hGp w ⟨hw.1.le, hw.2⟩
    refine ⟨fun z hz => ((hq z hz).1.congr_of_eventuallyEq (he z hz)).contMDiffWithinAt,
      fun z hz u v => ?_⟩
    change G'.inner (G.param z) (mfderiv (𝓡 3) (𝓡 3) G.param z u)
      (mfderiv (𝓡 3) (𝓡 3) G.param z v) =
        _root_.Riemannian.warpedMetric (fun r => G.c * f r) (fun r => G.c * k r) z u v
    rw [hGc, (he z hz).mfderiv_eq]
    exact (_root_.Riemannian.form_congr G'.inner (he z hz).self_of_nhds _ _).trans
      ((hq z hz).2 u v)
  · change G.c * G.shear / (2 * Real.pi) = θ
    rw [hGc, hGs]
    field_simp
  · refine (hGp _ ⟨?_, ?_⟩).trans (congrArg T ?_)
    · rw [cylinder_zero]
      linarith [hy.1]
    · rw [cylinder_zero]
      linarith [hy.2]
    · rw [← hGh]
      exact back_cylinder hGR hGc y
  · change F r = 2 * Real.pi * f (r + G.R) ∧ H r = G.c * |G.height| * k (r + G.R)
    have h0 : 0 ≤ r + G.R := by linarith [hr.1]
    have h1 : r + G.R ≤ G.reach := by linarith [hr.2]
    rw [hGc, hGh, abs_of_pos hb, one_mul, ← hfF _ h0 h1, ← hkH _ h0 h1, hGR]
    simp

end Published3.Links.CoreSurgery
