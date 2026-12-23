/-
The classes of Whitney disks of the crossed diagram of the shell, by their lifts to the logarithm.
-/
import Canon.Sutured.Models.ShellBigon
import Canon.Models.FloerAnalysis.SineBigonClass

/-!
# Lifts of the disks of the crossed diagram

The logarithm `u + i θ` covers the annulus, and over it the two circles of the crossed diagram are
`u = cos θ` and `u = - cos θ`.  A Whitney disk lifts, two disks whose lifts have the same ends have
the same class, and the Maslov index depends on the sines at the ends alone.

## Main definitions

* `FloerTheory.SuturedShellCount.point`: the tuple of one point with given logarithm.

## Main results

* `FloerTheory.SuturedShellCount.exists_lift`: every disk from a point lifts.
* `FloerTheory.SuturedShellCount.mk_eq_mk_of_lift`: the ends of the lift determine the class.
* `FloerTheory.SuturedShellCount.hasClassMaslovIndex_iff`: the Maslov index of every class.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric Complex HeegaardFloer HeegaardFloer.ModelDisk HeegaardFloer.PlaneModel
open Sutured.Shell

noncomputable section

namespace FloerTheory.SuturedShellCount

attribute [local instance] finrank_real_complex_fact'
attribute [local instance 50] FirstPower.chartedSpace
attribute [local instance] FirstPower.isManifold

/-- The lower circle `u = cos θ`, as a family of one set. -/
abbrev lowerSet : Fin 1 → Set Equator := fun _ => range (equatorCircle 1 0)

/-- The upper circle `u = - cos θ`, as a family of one set, written as in the diagram. -/
abbrev upperSet : Fin 1 → Set Equator := fun _ => range (equatorCircle (-1) (-0))

/-- The upper circle without the sign of zero. -/
theorem upperSet_eq : upperSet = fun _ : Fin 1 => range (equatorCircle (-1) 0) := by
  funext _
  rw [upperSet, neg_zero]

/-- The point of the annulus with a given logarithm. -/
def expPoint (w : ℂ) : Equator := ⟨Complex.exp w, Complex.exp_ne_zero w⟩

/-- The tuple of one point with a given logarithm. -/
def point (w : ℂ) : SymmetricProductSpace Equator 1 := SymmetricProductSpace.mk fun _ => expPoint w

/-- The logarithm of the radius of a point given by its logarithm. -/
theorem logRadius_expPoint (w : ℂ) : logRadius (expPoint w : ℂ) = w.re := by
  simp [expPoint, logRadius, Complex.norm_exp]

/-- The cosine of the argument of a point given by its logarithm. -/
theorem cosArg_expPoint (w : ℂ) : cosArg (expPoint w : ℂ) = Real.cos w.im := by
  simp [expPoint, cosArg, Complex.norm_exp, Complex.exp_re]

/-- The points of a circle `u = a cos θ` by their logarithms. -/
theorem expPoint_mem_range_iff {a : ℝ} {w : ℂ} :
    expPoint w ∈ range (equatorCircle a 0) ↔ w.re = a * Real.cos w.im := by
  rw [mem_range_equatorCircle, logRadius_expPoint, cosArg_expPoint, add_zero]

/-- A point of a circle `u = a cos θ` is the point of the circle at its angle. -/
theorem expPoint_eq_equatorCircle {a : ℝ} {w : ℂ} (h : w.re = a * Real.cos w.im) :
    expPoint w = equatorCircle a 0 (Circle.exp w.im) := by
  refine Subtype.ext ?_
  rw [coe_equatorCircle_exp, ← h]
  exact congrArg Complex.exp (Complex.re_add_im w).symm

/-- The points of the torus of a circle `u = a cos θ` by their logarithms. -/
theorem point_mem_torus_iff {a : ℝ} {w : ℂ} :
    point w ∈ torus (fun _ : Fin 1 => range (equatorCircle a 0)) ↔
      w.re = a * Real.cos w.im := by
  rw [← expPoint_mem_range_iff]
  constructor
  · rintro ⟨p, hp, he⟩
    exact congrFun (FirstPower.mk_injective he) 0 ▸ hp 0
  · exact fun h => ⟨_, fun _ => h, rfl⟩

/-- The points of the torus of the upper circle by their logarithms. -/
theorem point_mem_upper_iff {w : ℂ} : point w ∈ torus upperSet ↔ w.re = -Real.cos w.im := by
  rw [upperSet_eq, point_mem_torus_iff, neg_one_mul]

/-- Two logarithms of one point differ by a multiple of a turn. -/
theorem point_eq_iff {w w' : ℂ} : point w = point w' ↔ ∃ m : ℤ, w = w' + m * (2 * π * I) := by
  refine Iff.trans ⟨fun h => congrArg (fun q : Equator => (q : ℂ))
    (congrFun (FirstPower.mk_injective h) 0), fun h => congrArg SymmetricProductSpace.mk
      (funext fun _ => Subtype.ext h)⟩ Complex.exp_eq_exp_iff_exists_int

/-- The point at `- i`. -/
theorem point_start : point (((-(π / 2) : ℝ) : ℂ) * I) = SymmetricProductSpace.mk bigonStart := by
  refine congrArg SymmetricProductSpace.mk (funext fun k => Subtype.ext ?_)
  simp [expPoint, bigonStart, Complex.exp_neg]

/-- The point at `i`. -/
theorem point_finish : point ((π / 2 : ℝ) * I) = SymmetricProductSpace.mk bigonEnd := by
  refine congrArg SymmetricProductSpace.mk (funext fun k => Subtype.ext ?_)
  simp [expPoint, bigonEnd]

/-! ### Lifts -/

/-- A disk from the point with logarithm `w₀` has a continuous logarithm that starts at `w₀`. -/
theorem exists_lift {w₀ : ℂ} (v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace Equator 1))
    (h0 : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = -I → v z = point w₀) :
    ∃ L : C(closedBall (0 : ℂ) 1, ℂ), (∀ z, v z = point (L z)) ∧
      ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = -I → L z = w₀ := by
  set e := (FirstPower.symmDiffeomorph Equator).toHomeomorph
  obtain ⟨L, hL⟩ := FloerAnalysis.SineBigon.exists_log
    ⟨fun z => ((e.symm (v z) 0 : Equator) : ℂ), by fun_prop⟩ fun z => (e.symm (v z) 0).ne_zero
  set z₀ := circlePt (-(π / 2))
  have hv : ∀ z, v z = point (L z) := fun z => by
    refine (e.apply_symm_apply (v z)).symm.trans (congrArg SymmetricProductSpace.mk
      (funext fun k => Subtype.ext ?_))
    rw [Subsingleton.elim k 0]
    exact (hL z).symm
  obtain ⟨m, hm⟩ := point_eq_iff.1 ((hv z₀).symm.trans (h0 z₀ coe_circlePt_neg_pi_div_two))
  refine ⟨L - ContinuousMap.const _ (m * (2 * π * I)), fun z => (hv z).trans
    (point_eq_iff.2 ⟨m, by simp⟩), fun z hz => ?_⟩
  rw [show z = z₀ from Subtype.ext (hz.trans coe_circlePt_neg_pi_div_two.symm)]
  simp [hm]

/-- On the two boundary arcs a lift of a Whitney disk runs on the two curves. -/
theorem lift_boundary {x y : SymmetricProductSpace Equator 1}
    {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace Equator 1)}
    (hv : IsWhitneyDisk (torus lowerSet) (torus upperSet) x y v)
    {L : C(closedBall (0 : ℂ) 1, ℂ)} (hL : ∀ z, v z = point (L z))
    {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ = 1) :
    (0 ≤ (z : ℂ).re → (L z).re = Real.cos (L z).im) ∧
      ((z : ℂ).re ≤ 0 → (L z).re = -Real.cos (L z).im) := by
  constructor <;> intro h
  · exact (point_mem_torus_iff.1 (hL z ▸ hv.2.2.1 z hz h)).trans (one_mul _)
  · exact point_mem_upper_iff.1 (hL z ▸ hv.2.2.2 z hz h)

/-- **The ends of a lift determine the class.**  Two Whitney disks with lifts that start and end
at the same logarithms have the same class: the straight path between the lifts is corrected along
the two arcs. -/
theorem mk_eq_mk_of_lift {x y : SymmetricProductSpace Equator 1}
    {v v' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace Equator 1)}
    (hv : IsWhitneyDisk (torus lowerSet) (torus upperSet) x y v)
    (hv' : IsWhitneyDisk (torus lowerSet) (torus upperSet) x y v')
    {L L' : C(closedBall (0 : ℂ) 1, ℂ)} (hL : ∀ z, v z = point (L z))
    (hL' : ∀ z, v' z = point (L' z))
    (h₀ : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = -I → L z = L' z)
    (h₁ : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = I → L z = L' z) :
    (Quot.mk _ ⟨v, hv⟩ : WhitneyClass (torus lowerSet) (torus upperSet) x y) =
      Quot.mk _ ⟨v', hv'⟩ := by
  set Θ : unitInterval × closedBall (0 : ℂ) 1 → ℝ := fun p =>
    (1 - (p.1 : ℝ)) * (L p.2).im + p.1 * (L' p.2).im with hΘ
  set D : unitInterval × closedBall (0 : ℂ) 1 → ℝ := fun p => Real.cos (Θ p) -
    (1 - (p.1 : ℝ)) * Real.cos (L p.2).im - p.1 * Real.cos (L' p.2).im with hD
  set U : unitInterval × closedBall (0 : ℂ) 1 → ℝ := fun p => (1 - (p.1 : ℝ)) * (L p.2).re +
    p.1 * (L' p.2).re + D p - 2 * (FloerAnalysis.SineBigon.share (p.2 : ℂ) * D p) with hU
  have hΘc : Continuous Θ := by fun_prop
  have hDc : Continuous D := by fun_prop
  have hcorner : ∀ p : unitInterval × closedBall (0 : ℂ) 1,
      ¬ 0 < 1 - (p.2 : ℂ).im ^ 2 → L p.2 = L' p.2 := fun p hp =>
    (FloerAnalysis.SineBigon.eq_corner hp).elim (h₁ _) (h₀ _)
  have hsame : ∀ p : unitInterval × closedBall (0 : ℂ) 1, L p.2 = L' p.2 →
      Θ p = (L' p.2).im ∧ D p = 0 := fun p h => by
    have e : Θ p = (L' p.2).im := by simp only [hΘ, h]; ring
    exact ⟨e, by simp only [hD, e, h]; ring⟩
  have hD0 : ∀ p : unitInterval × closedBall (0 : ℂ) 1, ¬ 0 < 1 - (p.2 : ℂ).im ^ 2 → D p = 0 :=
    fun p hp => (hsame p (hcorner p hp)).2
  have hUc : Continuous U := by
    have := FloerAnalysis.SineBigon.continuous_share_mul hDc hD0
    fun_prop
  have hbd : ∀ p : unitInterval × closedBall (0 : ℂ) 1, ‖(p.2 : ℂ)‖ = 1 →
      (0 ≤ (p.2 : ℂ).re → U p = Real.cos (Θ p)) ∧
        ((p.2 : ℂ).re ≤ 0 → U p = -Real.cos (Θ p)) := by
    intro p hp
    have hcor : (p.2 : ℂ).re = 0 → D p = 0 := fun h => hD0 p fun h' => by
      have := Complex.normSq_eq_norm_sq (p.2 : ℂ)
      rw [hp, Complex.normSq_apply, h] at this
      nlinarith
    constructor <;> intro hre
    · have hs : FloerAnalysis.SineBigon.share (p.2 : ℂ) * D p = 0 := by
        rcases hre.eq_or_lt with h | h
        · rw [hcor h.symm, mul_zero]
        · rw [FloerAnalysis.SineBigon.share_of_norm_eq_one hp h.ne', if_pos h, zero_mul]
      simp only [hU, hs, (lift_boundary hv hL hp).1 hre, (lift_boundary hv' hL' hp).1 hre]
      simp only [hD]
      ring
    · have hs : FloerAnalysis.SineBigon.share (p.2 : ℂ) * D p = D p := by
        rcases hre.eq_or_lt with h | h
        · rw [hcor h, mul_zero]
        · rw [FloerAnalysis.SineBigon.share_of_norm_eq_one hp h.ne, if_neg (not_lt.2 hre), one_mul]
      simp only [hU, hs, (lift_boundary hv hL hp).2 hre, (lift_boundary hv' hL' hp).2 hre]
      simp only [hD]
      ring
  refine Quot.sound ⟨⟨⟨⟨fun p => point ((U p : ℂ) + (Θ p : ℂ) * I), ?_⟩, fun z => ?_,
    fun z => ?_⟩, fun t => ?_⟩⟩
  · refine SymmetricProductSpace.isQuotientMap_mk.continuous.comp (continuous_pi fun _ => ?_)
    refine Continuous.subtype_mk ?_ _
    fun_prop
  · refine (congrArg point ?_).trans (hL z).symm
    apply Complex.ext <;> simp [hU, hD, hΘ]
  · refine (congrArg point ?_).trans (hL' z).symm
    apply Complex.ext <;> simp [hU, hD, hΘ]
  · have hend : ∀ z : closedBall (0 : ℂ) 1, L z = L' z →
        point ((U (t, z) : ℂ) + (Θ (t, z) : ℂ) * I) = v' z := fun z h => by
      obtain ⟨e1, e2⟩ := hsame (t, z) h
      refine (congrArg point ?_).trans (hL' z).symm
      apply Complex.ext
      · simp [hU, e2, h]
        ring
      · simp [e1]
    refine ⟨fun z hz => (hend z (h₀ z hz)).trans (hv'.1 z hz),
      fun z hz => (hend z (h₁ z hz)).trans (hv'.2.1 z hz), fun z hz hre => ?_, fun z hz hre => ?_⟩
    · refine point_mem_torus_iff.2 ?_
      simpa using (hbd (t, z) hz).1 hre
    · refine point_mem_upper_iff.2 ?_
      simpa using (hbd (t, z) hz).2 hre

/-! ### The Maslov index -/

/-- A crossing at an angle with cosine zero has corner angle a right angle. -/
theorem isCornerAngle_crossing {θ : ℝ} (hθ : Real.cos θ = 0) :
    IsCornerAngle (fun p : Fin 1 → Equator => p) lowerSet upperSet
      (fun _ => equatorCircle 1 0 (Circle.exp θ)) (π / 2) := by
  rw [upperSet_eq]
  have hs : ((Circle.exp θ : Circle) : ℂ).re = 0 := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, hθ]
  have he : equatorCircle 1 0 (Circle.exp θ) = equatorCircle (-1) 0 (Circle.exp θ) :=
    Subtype.ext (by rw [coe_equatorCircle_exp, coe_equatorCircle_exp, hθ]; simp)
  refine ⟨_, fun _ => velocity (equatorCircle 1 0) (Circle.exp θ),
    fun _ => velocity (equatorCircle (-1) 0) (Circle.exp θ), rfl,
    fun k => ⟨mem_range_self _, isTangentVector_equatorCircle 1 (by simp) _,
      velocity_equatorCircle_ne_zero _ _, ?_, velocity_equatorCircle_ne_zero _ _⟩, ?_⟩
  · rw [iUnion_const, he]
    exact isTangentVector_equatorCircle (-1) (by simp) _
  · simp [lineAngle_corner hs]

/-- A disk with a lift has Maslov index half the increase of the sine from the one end to the
other. -/
theorem hasMaslovIndex_of_lift {L : C(closedBall (0 : ℂ) 1, ℂ)}
    {u : C(closedBall (0 : ℂ) 1, Fin 1 → Equator)} (hu : ∀ z k, u z k = expPoint (L z))
    (hα : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → 0 ≤ (z : ℂ).re →
      (L z).re = Real.cos (L z).im)
    (hβ : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ).re ≤ 0 →
      (L z).re = -Real.cos (L z).im)
    {θ₀ θ₁ : ℝ} (hc₀ : Real.cos θ₀ = 0) (hc₁ : Real.cos θ₁ = 0)
    (h₀ : L (circlePt (-(π / 2))) = θ₀ * I) (h₁ : L (circlePt (π / 2)) = θ₁ * I) {μ : ℤ}
    (hμ : 2 * (μ : ℝ) = Real.sin θ₁ - Real.sin θ₀) :
    HasMaslovIndex (fun p : Fin 1 → Equator => p) lowerSet upperSet
      (fun _ => equatorCircle 1 0 (Circle.exp θ₀)) (fun _ => equatorCircle 1 0 (Circle.exp θ₁))
      u μ := by
  rw [upperSet_eq]
  have hext : ∀ t : ℝ, diskExtension u (Complex.exp (t * I)) = u (circlePt t) := by
    intro t
    have h : Complex.exp (t * I) ∈ closedBall (0 : ℂ) 1 := (circlePt t).2
    unfold diskExtension
    rw [dif_pos h]
    rfl
  have hdet : ∀ (t : ℝ) (τ : ℂ),
      (Matrix.of fun i k : Fin 1 => (ContinuousLinearMap.id ℂ (Fin 1 → ℂ))
        (mfderiv (ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℂ)) 𝓘(ℂ, Fin 1 → ℂ)
          (fun p : Fin 1 → Equator => p) (u (circlePt t)) (Pi.single k τ)) i).det = τ :=
    fun t τ => by
      rw [Matrix.det_fin_one, Matrix.of_apply, FirstPower.mfderiv_pi_id]
      exact Pi.single_eq_same (M := fun _ : Fin 1 => ℂ) 0 τ
  set θ : ℝ → ℝ := fun t => (L (circlePt t)).im with hθ
  set ψ : ℝ → ℝ → ℝ := fun a t => θ t + π / 2 + Real.arctan (a * Real.sin (θ t))
  have hθc : Continuous θ := Complex.continuous_im.comp (L.continuous.comp continuous_circlePt)
  have arc : ∀ (a : ℝ) (t : ℝ) (_ : |a| ≠ |(0 : ℝ)|),
      (∀ k, u (circlePt t) k = equatorCircle a 0 (Circle.exp (θ t))) →
      (fun p : Fin 1 → Equator => p) (u (circlePt t)) =
          diskExtension u (Complex.exp (t * I)) ∧
        (∀ k : Fin 1, u (circlePt t) k ∈ range (equatorCircle a 0) ∧
          IsTangentVector (range (equatorCircle a 0)) (u (circlePt t) k)
            (velocity (equatorCircle a 0) (Circle.exp (θ t)))) ∧
        velocity (equatorCircle a 0) (Circle.exp (θ t)) =
          (Matrix.of fun i k : Fin 1 => (ContinuousLinearMap.id ℂ (Fin 1 → ℂ))
            (mfderiv (ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℂ)) 𝓘(ℂ, Fin 1 → ℂ)
              (fun p : Fin 1 → Equator => p) (u (circlePt t))
              (Pi.single k (velocity (equatorCircle a 0) (Circle.exp (θ t))))) i).det ∧
        velocity (equatorCircle a 0) (Circle.exp (θ t)) ≠ 0 ∧
        velocity (equatorCircle a 0) (Circle.exp (θ t)) ^ 2 =
          (‖velocity (equatorCircle a 0) (Circle.exp (θ t))‖ ^ 2 : ℝ) *
            Complex.exp (((2 * ψ a t : ℝ) : ℂ) * I) := by
    intro a t ha he
    refine ⟨(hext t).symm, fun k => ⟨⟨_, (he k).symm⟩, ?_⟩, (hdet t _).symm,
      velocity_equatorCircle_ne_zero _ _, ?_⟩
    · rw [he k]
      exact isTangentVector_equatorCircle a ha _
    · rw [velocity_equatorCircle_exp]
      exact sq_polar (by positivity) _
  refine ⟨fun _ => ContinuousLinearMap.id ℂ (Fin 1 → ℂ), fun t => 2 * ψ 1 t,
    fun t => 2 * ψ (-1) t, π / 2, π / 2, isTrivialization_id _,
    ⟨(by fun_prop), fun t => u (circlePt t),
      fun t _ => velocity (equatorCircle 1 0) (Circle.exp (θ t)),
      fun t => velocity (equatorCircle 1 0) (Circle.exp (θ t)),
      fun t ht => arc 1 t (by simp) fun k => ?_⟩,
    ⟨(by fun_prop), fun t => u (circlePt t),
      fun t _ => velocity (equatorCircle (-1) 0) (Circle.exp (θ t)),
      fun t => velocity (equatorCircle (-1) 0) (Circle.exp (θ t)),
      fun t ht => arc (-1) t (by simp) fun k => ?_⟩,
    upperSet_eq ▸ isCornerAngle_crossing hc₀, upperSet_eq ▸ isCornerAngle_crossing hc₁, ?_⟩
  · rw [hu]
    refine expPoint_eq_equatorCircle ?_
    rw [one_mul]
    exact hα _ (norm_circlePt t) (by rw [re_circlePt]; exact cos_nonneg_of_mem ht)
  · rw [hu]
    refine expPoint_eq_equatorCircle ?_
    rw [neg_one_mul]
    exact hβ _ (norm_circlePt t) (by rw [re_circlePt]; exact cos_nonpos_of_mem ht)
  · have e1 : θ (π / 2) = θ₁ := by simp [hθ, h₁]
    have e2 : θ (-(π / 2)) = θ₀ := by simp [hθ, h₀]
    have e3 : θ (3 * π / 2) = θ₀ := by
      simp only [hθ]
      rw [show circlePt (3 * π / 2) = circlePt (-(π / 2)) from
        Subtype.ext (coe_circlePt_three_pi_div_two.trans coe_circlePt_neg_pi_div_two.symm), h₀]
      simp
    have harc : ∀ x : ℝ, Real.cos x = 0 → Real.arctan (Real.sin x) = π / 4 * Real.sin x := by
      intro x hx
      rcases Real.cos_eq_zero_iff_sin_eq.1 hx with h | h <;> rw [h] <;>
        simp [Real.arctan_neg, Real.arctan_one]
    simp only [ψ, e1, e2, e3, one_mul, neg_one_mul, Real.arctan_neg, harc θ₀ hc₀, harc θ₁ hc₁]
    linear_combination π * hμ

/-- **The Maslov index of every class.**  A class from the crossing at the angle `θ₀` to that at
the angle `θ₁` has the index half the increase of the sine, and no other. -/
theorem hasClassMaslovIndex_iff {θ₀ θ₁ : ℝ} (hc₀ : Real.cos θ₀ = 0) (hc₁ : Real.cos θ₁ = 0)
    (φ : WhitneyClass (torus lowerSet) (torus upperSet) (point (θ₀ * I)) (point (θ₁ * I)))
    (μ : ℤ) :
    HasClassMaslovIndex SymmetricProductSpace.mk lowerSet upperSet φ μ ↔
      2 * (μ : ℝ) = Real.sin θ₁ - Real.sin θ₀ := by
  have key : ∀ μ : ℤ, 2 * (μ : ℝ) = Real.sin θ₁ - Real.sin θ₀ →
      HasClassMaslovIndex SymmetricProductSpace.mk lowerSet upperSet φ μ := by
    intro μ hμ
    induction φ using Quot.ind with
    | _ vh =>
      obtain ⟨v, hv⟩ := vh
      obtain ⟨L, hL, hL₀⟩ := exists_lift v hv.1
      set Φ : (Fin 1 → Equator) ≃ₘ^1⟮𝓘(ℂ, Fin 1 → ℂ), 𝓘(ℂ, Fin 1 → ℂ)⟯
          SymmetricProductSpace Equator 1 :=
        ⟨(FirstPower.symmDiffeomorph Equator).toEquiv,
          (FirstPower.symmDiffeomorph Equator).contMDiff.of_le le_top,
          (FirstPower.symmDiffeomorph Equator).symm.contMDiff.of_le le_top⟩
      set u : C(closedBall (0 : ℂ) 1, Fin 1 → Equator) :=
        ⟨fun z _ => expPoint (L z), continuous_pi fun _ => Continuous.subtype_mk (by fun_prop) _⟩
      obtain ⟨m, hm⟩ := point_eq_iff.1
        ((hL _).symm.trans (hv.2.1 (circlePt (π / 2)) coe_circlePt_pi_div_two))
      have hm' : L (circlePt (π / 2)) = ((θ₁ + m * (2 * π) : ℝ) : ℂ) * I := by
        rw [hm]; push_cast; ring
      have hend : ∀ θ : ℝ, Real.cos θ = 0 → point (θ * I) =
          SymmetricProductSpace.mk (fun _ : Fin 1 => equatorCircle 1 0 (Circle.exp θ)) :=
        fun θ hθ => congrArg SymmetricProductSpace.mk (funext fun _ => by
          refine (expPoint_eq_equatorCircle (a := 1) ?_).trans (by simp)
          simp [hθ])
      have hc₁' : Real.cos (θ₁ + m * (2 * π)) = 0 := by rw [Real.cos_add_int_mul_two_pi, hc₁]
      have h := MaslovTransport.hasMaslovIndex_comp Φ (hasMaslovIndex_of_lift (u := u) (L := L)
        (fun _ _ => rfl) (fun z hz => (lift_boundary hv hL hz).1)
        (fun z hz => (lift_boundary hv hL hz).2) hc₀ hc₁'
        (hL₀ _ coe_circlePt_neg_pi_div_two) hm' (μ := μ)
        (by rw [Real.sin_add_int_mul_two_pi]; exact hμ))
      refine ⟨v, hv, rfl, ?_⟩
      rw [hend θ₀ hc₀, hend θ₁ hc₁]
      have e1 : (fun _ : Fin 1 => equatorCircle 1 0 (Circle.exp (θ₁ + m * (2 * π)))) =
          fun _ : Fin 1 => equatorCircle 1 0 (Circle.exp θ₁) := by
        have : Circle.exp (θ₁ + m * (2 * π)) = Circle.exp θ₁ :=
          Circle.exp_eq_exp.2 ⟨m, rfl⟩
        rw [this]
      rw [e1] at h
      have e2 : (Φ.toHomeomorph : C(_, _)).comp u = v :=
        ContinuousMap.ext fun z => (hL z).symm
      rw [e2] at h
      exact h
  refine ⟨fun h => ?_, key μ⟩
  obtain ⟨μ₀, hμ₀⟩ : ∃ μ₀ : ℤ, 2 * (μ₀ : ℝ) = Real.sin θ₁ - Real.sin θ₀ := by
    rcases Real.cos_eq_zero_iff_sin_eq.1 hc₀ with h₀ | h₀ <;>
      rcases Real.cos_eq_zero_iff_sin_eq.1 hc₁ with h₁ | h₁ <;> rw [h₀, h₁]
    exacts [⟨0, by norm_num⟩, ⟨-1, by norm_num⟩, ⟨1, by norm_num⟩, ⟨0, by norm_num⟩]
  have hab : |(1 : ℝ)| ≠ |(0 : ℝ)| := by simp
  have ha := (Sutured.Shell.diagram 1 0 hab).isCurveFamily_lower
  change CurveFamily.IsCurveFamily (fun _ : Fin 1 => equatorCircle 1 0) at ha
  have hb := (Sutured.Shell.diagram 1 0 hab).isCurveFamily_upper
  change CurveFamily.IsCurveFamily (fun _ : Fin 1 => equatorCircle (-1) (-0)) at hb
  have := (DiagramClasses.existsUnique_hasClassMaslovIndex ha hb
    (fun _ _ s t e => transverse_equatorCircle (a := 1) (b := 0) hab (s := s) (t := t) e)
    φ).unique h (key μ₀ hμ₀)
  rw [this, hμ₀]

end FloerTheory.SuturedShellCount
