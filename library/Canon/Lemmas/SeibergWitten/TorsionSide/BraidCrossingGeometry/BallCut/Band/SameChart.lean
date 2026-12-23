/-
The band of a sum at balls on one component as a quotient of space less circles by a homothety.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.Band.TubeMap

/-!
# The band of one component

When the two balls are on one component, toroidal coordinates with the two centres at the origin
and at infinity, made linear on both balls, turn the two balls into a ball about the origin and
the outside of a ball about it.  The inversion between them becomes a homothety, and the solid
torus less the balls, glued along the spheres, is the quotient by that homothety of space less
the origin and less the translates of one circle around the axis.  The axis is the core.

## Main results

* `SeibergWitten.TorsionSide.BallCut.exists_shellExtension`: a map given on a shell between two
  spheres, alike on the spheres, extended periodically for the homothety.
* `SeibergWitten.TorsionSide.BallCut.exists_twoSideDiffeo`: the chart made linear on both balls.
* `SeibergWitten.TorsionSide.BallCut.BallSum.exists_sameChart`: the coordinates.
-/

open scoped Manifold ContDiff Topology
open Set Filter Knot

noncomputable section

namespace SeibergWitten.TorsionSide.BallCut

attribute [local instance] finrank_real_complex_fact'

private theorem inv_zpow_smul_eq {q : ℝ} (hq : q ≠ 0) (k m : ℤ) (X : ℝ × ℂ) :
    (q ^ m)⁻¹ • X = q ^ (k - m) • ((q ^ k)⁻¹ • X) := by
  rw [smul_smul, zpow_sub₀ hq]
  congr 1
  have := zpow_ne_zero k hq
  field_simp

/-- A point off the origin has one translate in the shell. -/
theorem exists_zpow_mem_shell {q κ : ℝ} (hκ : 0 < κ) (hq : 1 < q) {X : ℝ × ℂ} (hX : X ≠ 0) :
    ∃ k : ℤ, κ ^ 2 ≤ sizeSq ((q ^ k)⁻¹ • X) ∧ sizeSq ((q ^ k)⁻¹ • X) < (q * κ) ^ 2 := by
  have hX' : 0 < sizeSq X := (sizeSq_nonneg X).lt_of_ne' fun h => hX (sizeSq_eq_zero_iff.1 h)
  obtain ⟨k, h1, h2⟩ :=
    exists_mem_Ico_zpow (div_pos hX' (pow_pos hκ 2)) (one_lt_pow₀ hq two_ne_zero)
  have hsq : (q ^ 2) ^ k = (q ^ k) ^ 2 := by rw [sq, sq, mul_zpow]
  have hk : 0 < (q ^ k) ^ 2 := pow_pos (zpow_pos (zero_lt_one.trans hq) k) 2
  rw [zpow_add_one₀ (by positivity), hsq] at h2
  rw [hsq] at h1
  refine ⟨k, ?_⟩
  rw [sizeSq_smul, inv_pow, inv_mul_eq_div, le_div_iff₀ hk, div_lt_iff₀ hk]
  rw [le_div_iff₀ (pow_pos hκ 2)] at h1
  rw [div_lt_iff₀ (pow_pos hκ 2)] at h2
  exact ⟨by linarith, by linarith⟩

/-- Points in a widened shell are translates of each other by one step at most. -/
private theorem zpow_step_cases {q κ : ℝ} (hκ : 0 < κ) (hq : 9 / 4 < q) {Z : ℝ × ℂ} {n : ℤ}
    (hZ : κ ^ 2 ≤ sizeSq Z ∧ sizeSq Z < (q * κ) ^ 2)
    (hn : 4 / 9 * κ ^ 2 < sizeSq (q ^ n • Z) ∧ sizeSq (q ^ n • Z) < 9 / 4 * (q * κ) ^ 2) :
    n = -1 ∨ n = 0 ∨ n = 1 := by
  have hq1 : 1 ≤ q := by linarith
  have hq0 : 0 < q := by linarith
  rw [sizeSq_smul, mul_pow] at hn
  rw [mul_pow] at hZ
  have hκ2 : 0 < κ ^ 2 := pow_pos hκ 2
  have hq2 : 81 / 16 < q ^ 2 := by nlinarith
  by_contra h
  rcases (show 2 ≤ n ∨ n ≤ -2 by omega) with h2 | h2
  · have hp : q ^ 2 ≤ q ^ n := by simpa using zpow_le_zpow_right₀ hq1 h2
    have h1 : (q ^ 2) ^ 2 * κ ^ 2 ≤ (q ^ n) ^ 2 * sizeSq Z :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hp 2) hZ.1 hκ2.le (by positivity)
    nlinarith [mul_pos (pow_pos hq0 2) hκ2]
  · have hp : q ^ n ≤ (q ^ 2)⁻¹ := by
      refine (zpow_le_zpow_right₀ hq1 h2).trans_eq ?_
      rw [zpow_neg]
      norm_cast
    have h1 : (q ^ n) ^ 2 * sizeSq Z ≤ ((q ^ 2)⁻¹) ^ 2 * (q ^ 2 * κ ^ 2) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hp 2) hZ.2.le (sizeSq_nonneg Z) (by positivity)
    rw [show ((q ^ 2)⁻¹) ^ 2 * (q ^ 2 * κ ^ 2) = κ ^ 2 / q ^ 2 by field_simp] at h1
    have h3 : κ ^ 2 / q ^ 2 ≤ 4 / 9 * κ ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith [hn.1]

/-- **A map given on a shell, alike on its two spheres, extended periodically.** -/
theorem exists_shellExtension {W : Type*} (G : ℝ × ℂ → W) {q κ : ℝ} (hκ : 0 < κ) (hq : 9 / 4 < q)
    (hseam : ∀ Z, 4 / 9 * κ ^ 2 < sizeSq Z → sizeSq Z < 9 / 4 * κ ^ 2 → G (q • Z) = G Z) :
    ∃ J : ℝ × ℂ → W, (∀ X, J (q • X) = J X) ∧ ∀ X (m : ℤ),
      4 / 9 * κ ^ 2 < sizeSq ((q ^ m)⁻¹ • X) → sizeSq ((q ^ m)⁻¹ • X) < 9 / 4 * (q * κ) ^ 2 →
        J X = G ((q ^ m)⁻¹ • X) := by
  classical
  have hq0 : 0 < q := by linarith
  let J : ℝ × ℂ → W := fun X => if h : X = 0 then G 0 else
    G ((q ^ (exists_zpow_mem_shell hκ (by linarith : (1 : ℝ) < q) h).choose)⁻¹ • X)
  have key : ∀ X (m : ℤ), 4 / 9 * κ ^ 2 < sizeSq ((q ^ m)⁻¹ • X) →
      sizeSq ((q ^ m)⁻¹ • X) < 9 / 4 * (q * κ) ^ 2 → J X = G ((q ^ m)⁻¹ • X) := by
    intro X m h1 h2
    have hX : X ≠ 0 := fun h => by
      rw [h, smul_zero, sizeSq_eq_zero_iff.2 rfl] at h1
      nlinarith [sq_nonneg κ]
    simp only [J, dif_neg hX]
    set k := (exists_zpow_mem_shell hκ (by linarith : (1 : ℝ) < q) hX).choose
    have hk := (exists_zpow_mem_shell hκ (by linarith : (1 : ℝ) < q) hX).choose_spec
    set Z := (q ^ k)⁻¹ • X
    rw [inv_zpow_smul_eq hq0.ne' k m X] at h1 h2 ⊢
    have hκq : (q * κ) ^ 2 = q ^ 2 * κ ^ 2 := mul_pow q κ 2
    rcases zpow_step_cases hκ hq hk ⟨h1, h2⟩ with hn | hn | hn <;> rw [hn] at h1 h2 ⊢
    · have e : q • (q ^ (-1 : ℤ) • Z) = Z := by
        rw [zpow_neg_one, smul_inv_smul₀ hq0.ne']
      refine (congrArg G e.symm).trans (hseam _ h1 ?_)
      rw [sizeSq_smul, zpow_neg_one, inv_pow, inv_mul_eq_div, div_lt_iff₀ (by positivity)]
      nlinarith [hk.2, mul_pos (pow_pos hq0 2) (pow_pos hκ 2)]
    · rw [zpow_zero, one_smul]
    · rw [zpow_one] at h1 h2 ⊢
      rw [sizeSq_smul, hκq] at h2
      refine (hseam Z ?_ (lt_of_mul_lt_mul_left ?_ (pow_pos hq0 2).le)).symm
      · linarith [hk.1, pow_pos hκ 2]
      · linarith
  refine ⟨J, fun X => ?_, key⟩
  rcases eq_or_ne X 0 with rfl | hX
  · rw [smul_zero]
  obtain ⟨k, h1, h2⟩ := exists_zpow_mem_shell hκ (by linarith : (1 : ℝ) < q) hX
  have e : (q ^ (k + 1))⁻¹ • q • X = (q ^ k)⁻¹ • X := by
    rw [zpow_add_one₀ hq0.ne', smul_smul]
    congr 1
    field_simp
  have h1' : 4 / 9 * κ ^ 2 < sizeSq ((q ^ k)⁻¹ • X) := by linarith [pow_pos hκ 2]
  have h2' : sizeSq ((q ^ k)⁻¹ • X) < 9 / 4 * (q * κ) ^ 2 := by
    linarith [pow_pos (mul_pos hq0 hκ) 2]
  rw [key X k h1' h2', key (q • X) (k + 1) (by rwa [e]) (by rwa [e]), e]

/-- Where the chart is a homothety on the ball of radius `3 / 2`, the image misses the circle, whose
points have size `1`. -/
private theorem ratio_lt {c s κ : ℝ} (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1) (hκ : 0 < κ)
    {f : ℝ × ℂ → Circle × ℂ}
    (hf : ∀ X, sizeSq X ≤ 9 / 4 → 0 < torusChartDen c s (f X) ∧
      torusChartMap c s (f X) = κ • X) :
    9 / 4 * κ ^ 2 < 1 := by
  by_contra h
  have hsize : sizeSq ((-c, (s : ℂ)) : ℝ × ℂ) = 1 := by
    simp [sizeSq, Complex.norm_real, hcs]
  obtain ⟨hd, he⟩ := hf (κ⁻¹ • ((-c, (s : ℂ)) : ℝ × ℂ)) (by
    rw [sizeSq_smul, hsize, inv_pow, mul_one, inv_le_comm₀ (pow_pos hκ 2) (by norm_num)]
    linarith)
  rw [smul_inv_smul₀ hκ.ne'] at he
  have h0 : torusChartDisc c s (torusChartMap c s (f (κ⁻¹ • ((-c, (s : ℂ)) : ℝ × ℂ)))) = 0 := by
    rw [he]
    exact (torusChartDisc_eq_zero_iff hs hcs _).2.2.2 ⟨rfl, by simp [abs_of_pos hs]⟩
  rw [(torusChartMap_identities hs hcs hd).2.2] at h0
  exact absurd h0 (by positivity)

/-- **The toroidal chart made linear on two balls**, the one about the angle `0` and the one
about the missing point, where the chart becomes an inversion. -/
theorem exists_twoSideDiffeo {c s : ℝ} (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1) {δ : ℝ}
    (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) {e : Circle}
    (he : (e : ℂ) = ⟨c ^ 2 - s ^ 2, 2 * c * s⟩)
    (hapart : ∀ X X', sizeSq X ≤ 4 → sizeSq X' ≤ 4 →
      chartBall δ X ≠ coreTurn e (chartBall δ X')) :
    ∃ (Q : (Circle × ℂ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ))
      (κ₀ κ₁ : ℝ), 0 < κ₀ ∧ 0 < κ₁ ∧ 9 / 4 * κ₀ ^ 2 < 1 ∧ 9 / 4 * κ₁ ^ 2 < 1 ∧
        (∀ p, (Q p).2 = 0 ↔ p.2 = 0) ∧ (∀ p : Circle × ℂ, 1 / 2 < ‖p.2‖ → Q p = p) ∧
        (∀ X, sizeSq X ≤ 9 / 4 → 0 < torusChartDen c s (Q (chartBall δ X)) ∧
          torusChartMap c s (Q (chartBall δ X)) = κ₁ • X) ∧
        (∀ X, sizeSq X ≤ 9 / 4 → X ≠ 0 →
          0 < torusChartDen c s (Q (coreTurn e (chartBall δ X))) ∧
          torusChartMap c s (Q (coreTurn e (chartBall δ X))) = κ₀⁻¹ • invertBall X) ∧
        torusChartDen c s (Q (coreTurn e (chartBall δ 0))) = 0 := by
  have hcs' : (-c) ^ 2 + s ^ 2 = 1 := by rwa [neg_sq]
  obtain ⟨Q₁, κ₁, hκ₁, hax₁, hout₁, hlin₁⟩ := exists_sideDiffeo hs hcs hδ hδ4
  obtain ⟨Q₀, κ₀, hκ₀, hax₀, hout₀, hlin₀⟩ := exists_sideDiffeo hs hcs' hδ hδ4
  let A : Set (Circle × ℂ) := chartBall δ '' {X | sizeSq X ≤ 4}
  have hfar : ∀ p : Circle × ℂ, 1 / 2 < ‖p.2‖ → p ∉ A := fun p hp ⟨X, hX, h⟩ => by
    have h' := norm_snd_lt_of_mem_chartBall hδ hX
    rw [h] at h'
    linarith
  have hA : ∀ {P : (Circle × ℂ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ)},
      (∀ p ∉ A, P p = p) → ∀ p ∈ A, P p ∈ A := fun {P} hP p hp => by
    by_contra h
    exact h ((P.injective (hP _ h)).symm ▸ hp)
  have hcore : ∀ {P : (Circle × ℂ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ)},
      IsAxial P → (∀ p ∉ A, P p = p) → ∀ p, (P p).2 = 0 ↔ p.2 = 0 := fun {P} hP hP' p => by
    obtain ⟨k, hk, h⟩ := hP.exists_pos_smul P.injective P.continuous one_pos
      (fun p hp => hP' p (hfar p (by linarith))) p.1 p.2
    simp [h, hk.ne']
  set R := coreTurn e
  have hoff : ∀ p ∈ A, R p ∉ A := by
    rintro _ ⟨X', hX', rfl⟩ ⟨X, hX, h⟩
    exact hapart X X' hX hX' h
  let Q := (R.symm.trans (Q₀.trans R)).trans Q₁
  have hQ : ∀ p, Q p = Q₁ (R (Q₀ (R.symm p))) := fun p => rfl
  have hQ1 : ∀ p ∈ A, Q p = Q₁ p := fun p hp => by
    rw [hQ, hout₀ (R.symm p) (fun h => hoff _ h (by rwa [R.apply_symm_apply])),
      R.apply_symm_apply]
  have hQ0 : ∀ p ∈ A, Q (R p) = R (Q₀ p) := fun p hp => by
    rw [hQ, R.symm_apply_apply, hout₁ _ (hoff _ (hA hout₀ p hp))]
  have hR2 : ∀ p, (R p).2 = p.2 := fun p => rfl
  have hmem : ∀ {X : ℝ × ℂ}, sizeSq X ≤ 9 / 4 → chartBall δ X ∈ A := fun {X} hX =>
    ⟨X, show sizeSq X ≤ 4 by linarith, rfl⟩
  have hone : 0 < torusChartDen (-c) s ((1 : Circle), (0 : ℂ)) := by
    simp [torusChartDen, coreRadius]
    nlinarith
  have hden : ∀ p, torusChartDen c s (R p) = 0 ↔ p = (1, 0) := fun p => by
    rw [(torusChartDen_eq_zero_iff hcs (R p)).2, coreTurn_apply, ← he]
    constructor
    · rintro ⟨h1, h2⟩
      exact Prod.ext (mul_eq_left.1 (Subtype.ext h2)) h1
    · rintro rfl
      simp
  have hQ00 : Q₀ (chartBall δ 0) = (1, 0) := by
    obtain ⟨hd, h⟩ := hlin₀ 0 (by norm_num [sizeSq])
    refine (torusChart hs hcs').injOn hd hone ?_
    show torusChartMap (-c) s _ = torusChartMap (-c) s _
    rw [h, smul_zero]
    exact Prod.ext (by simp [torusChartMap, coreRadius]) (by simp [torusChartMap])
  refine ⟨Q, κ₀, κ₁, hκ₀, hκ₁, ratio_lt hs hcs' hκ₀ hlin₀, ratio_lt hs hcs hκ₁ hlin₁,
    fun p => ?_, fun p hp => ?_, fun X hX => ?_, fun X hX hX0 => ?_, ?_⟩
  · rw [hQ, hcore hax₁ hout₁, hR2, hcore hax₀ hout₀, ← hR2 (R.symm p), R.apply_symm_apply]
  · rw [hQ, hout₀ (R.symm p) (hfar _ (by rw [← hR2 (R.symm p), R.apply_symm_apply]; exact hp)),
      R.apply_symm_apply, hout₁ p (hfar p hp)]
  · rw [hQ1 _ (hmem hX)]
    exact hlin₁ X hX
  · rw [hQ0 _ (hmem hX)]
    obtain ⟨hd, h⟩ := hlin₀ X hX
    have hd' : 0 < torusChartDen c s (R (Q₀ (chartBall δ X))) :=
      (torusChartDen_eq_zero_iff hcs _).1.lt_of_ne' fun h0 => by
        rw [(hden _).1 h0] at h
        refine hX0 ((smul_eq_zero_iff_right hκ₀.ne').1 (h.symm.trans ?_))
        exact Prod.ext (by simp [torusChartMap, coreRadius]) (by simp [torusChartMap])
    refine ⟨hd', ?_⟩
    have h' := invertBall_torusChartMap hs hcs hd' (a := (Q₀ (chartBall δ X)).1) (by
      rw [← he, coreTurn_apply, Circle.coe_mul, mul_comm]) hd
    rw [hR2, Prod.mk.eta, h] at h'
    rw [← invertBall_invertBall (torusChartMap c s _), h', invertBall_smul hκ₀.ne']
  · rw [hQ0 _ (hmem (by norm_num [sizeSq])), hQ00]
    exact (hden _).2 rfl

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- **The quotient by a homothety of space less the translates of a circle**: a map given on a
shell about the circle, alike on the two spheres, extended to it. -/
theorem exists_circlesQuotient {c s q κ : ℝ} (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1) (hκ : 0 < κ)
    (hq : 9 / 4 < q) (hκ1 : 9 / 4 * κ ^ 2 < 1) (hqκ : 9 / 4 < (q * κ) ^ 2) (G : ℝ × ℂ → Y)
    (hseam : ∀ Z, 4 / 9 * κ ^ 2 < sizeSq Z → sizeSq Z < 9 / 4 * κ ^ 2 → G (q • Z) = G Z)
    (hG : ∀ Z, 0 < torusChartDisc c s Z → 4 / 9 * κ ^ 2 < sizeSq Z →
      sizeSq Z < 9 / 4 * (q * κ) ^ 2 → IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ G Z)
    (hinj : InjOn G {Z | 0 < torusChartDisc c s Z ∧ κ ^ 2 ≤ sizeSq Z ∧ sizeSq Z < (q * κ) ^ 2}) :
    ∃ (J : ℝ × ℂ → Y) (Ω : Set (ℝ × ℂ)),
      (∀ X, X ∈ Ω ↔ X ≠ 0 ∧ ∀ k : ℤ, ¬ (X.1 = q ^ k * -c ∧ ‖X.2‖ = q ^ k * s)) ∧ IsOpen Ω ∧
      (∀ X ∈ Ω, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ J X) ∧ (∀ X, J (q • X) = J X) ∧
      (∀ X ∈ Ω, ∀ X' ∈ Ω, J X = J X' → ∃ k : ℤ, X' = q ^ k • X) ∧
      (∀ X ∈ Ω, ∃ (a : ℝ) (Z : ℝ × ℂ), 0 < a ∧ Z = a • X ∧ 0 < torusChartDisc c s Z ∧
        κ ^ 2 ≤ sizeSq Z ∧ sizeSq Z < (q * κ) ^ 2 ∧ J X = G Z) ∧
      ∀ Z, 0 < torusChartDisc c s Z → κ ^ 2 ≤ sizeSq Z → sizeSq Z ≤ (q * κ) ^ 2 →
        Z ∈ Ω ∧ J Z = G Z := by
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  obtain ⟨J, hper, hJ⟩ := exists_shellExtension G hκ hq hseam
  have hcircle : ∀ X (k : ℤ), 0 < torusChartDisc c s ((q ^ k)⁻¹ • X) ↔
      ¬ (X.1 = q ^ k * -c ∧ ‖X.2‖ = q ^ k * s) := fun X k => by
    have hk : 0 < q ^ k := zpow_pos hq0 k
    have h := torusChartDisc_eq_zero_iff hs hcs ((q ^ k)⁻¹ • X)
    rw [h.2.1.lt_iff_ne, ne_comm, ne_eq, h.2.2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      norm_smul, norm_inv, Real.norm_of_nonneg hk.le, inv_mul_eq_iff_eq_mul₀ hk.ne',
      inv_mul_eq_iff_eq_mul₀ hk.ne']
  let Ω : Set (ℝ × ℂ) := {X | X ≠ 0 ∧ ∀ k : ℤ, ¬ (X.1 = q ^ k * -c ∧ ‖X.2‖ = q ^ k * s)}
  let C : ℤ → Set (ℝ × ℂ) := fun k =>
    {X | (4 / 9 * κ ^ 2 < sizeSq ((q ^ k)⁻¹ • X) ∧
      sizeSq ((q ^ k)⁻¹ • X) < 9 / 4 * (q * κ) ^ 2) ∧ 0 < torusChartDisc c s ((q ^ k)⁻¹ • X)}
  have hΩmem : ∀ j, C j ⊆ Ω := fun j X ⟨⟨e1, e2⟩, hd⟩ => by
    refine ⟨fun h => ?_, fun k => (hcircle X k).1 ?_⟩
    · rw [h, smul_zero, sizeSq_eq_zero_iff.2 rfl] at e1
      nlinarith [sq_nonneg κ]
    · refine ((torusChartDisc_eq_zero_iff hs hcs _).2.1).lt_of_ne' fun h0 => ?_
      obtain ⟨h1, h2⟩ := (torusChartDisc_eq_zero_iff hs hcs _).2.2.1 h0
      have hone : sizeSq ((q ^ k)⁻¹ • X) = 1 := by rw [sizeSq, h1, h2, neg_sq, hcs]
      rw [inv_zpow_smul_eq hq0.ne' j k, sizeSq_smul] at hone
      rcases lt_trichotomy (j - k) 0 with hn | hn | hn
      · have hp : q ^ (j - k) ≤ q⁻¹ :=
          (zpow_le_zpow_right₀ hq1.le (by omega : j - k ≤ -1)).trans_eq (zpow_neg_one q)
        have hle := mul_le_mul (pow_le_pow_left₀ (zpow_pos hq0 _).le hp 2) e2.le
          (sizeSq_nonneg _) (by positivity)
        rw [hone, show q⁻¹ ^ 2 * (9 / 4 * (q * κ) ^ 2) = 9 / 4 * κ ^ 2 by field_simp] at hle
        linarith
      · rw [show j = k by omega] at hd
        exact hd.ne' h0
      · have hp : q ≤ q ^ (j - k) :=
          (zpow_one q).symm.trans_le (zpow_le_zpow_right₀ hq1.le (by omega : 1 ≤ j - k))
        have hle := mul_le_mul (pow_le_pow_left₀ hq0.le hp 2) e1.le (by positivity)
          (by positivity)
        rw [hone] at hle
        nlinarith
  have hshell : ∀ X ∈ Ω, ∃ k : ℤ, X ∈ C k ∧ κ ^ 2 ≤ sizeSq ((q ^ k)⁻¹ • X) ∧
      sizeSq ((q ^ k)⁻¹ • X) < (q * κ) ^ 2 := fun X hX => by
    obtain ⟨k, h1, h2⟩ := exists_zpow_mem_shell hκ hq1 hX.1
    exact ⟨k, ⟨⟨by linarith [pow_pos hκ 2], by linarith⟩, (hcircle X k).2 (hX.2 k)⟩, h1, h2⟩
  have hCopen : ∀ k, IsOpen (C k) := fun k => by
    have hc : Continuous fun X : ℝ × ℂ => (q ^ k)⁻¹ • X := continuous_const_smul _
    exact ((isOpen_lt continuous_const (continuous_sizeSq.comp hc)).inter
      (isOpen_lt (continuous_sizeSq.comp hc) continuous_const)).inter
        (isOpen_lt continuous_const ((contDiff_torusChartDisc c s).continuous.comp hc))
  refine ⟨J, Ω, fun X => Iff.rfl, isOpen_iff_mem_nhds.2 fun X hX => ?_, fun X hX => ?_, hper,
    fun X hX X' hX' h => ?_, fun X hX => ?_, fun Z hd h1 h2 => ?_⟩
  · obtain ⟨k, hk, -⟩ := hshell X hX
    exact Filter.mem_of_superset ((hCopen k).mem_nhds hk) (hΩmem k)
  · obtain ⟨k, hk, -⟩ := hshell X hX
    have hev : (fun X' => G ((q ^ k)⁻¹ • X')) =ᶠ[𝓝 X] J := by
      filter_upwards [(hCopen k).mem_nhds hk] with X' hX'
      exact (hJ X' k hX'.1.1 hX'.1.2).symm
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq ?_ hev
    exact IsLocalDiffeomorphAt.comp (𝓡 3) Y
      ((ContinuousLinearEquiv.smulLeft (Units.mk0 (q ^ k)⁻¹
        (inv_ne_zero (zpow_ne_zero k hq0.ne'))) : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ).toDiffeomorph
          |>.isLocalDiffeomorph X) (hG _ hk.2 hk.1.1 hk.1.2)
  · obtain ⟨k, ⟨⟨e1, e2⟩, hd⟩, h1, h2⟩ := hshell X hX
    obtain ⟨k', ⟨⟨e1', e2'⟩, hd'⟩, h1', h2'⟩ := hshell X' hX'
    rw [hJ X k e1 e2, hJ X' k' e1' e2'] at h
    have h4 := hinj ⟨hd, h1, h2⟩ ⟨hd', h1', h2'⟩ h
    refine ⟨k' - k, ?_⟩
    rw [zpow_sub₀ hq0.ne', div_eq_mul_inv, mul_smul, h4,
      smul_inv_smul₀ (zpow_ne_zero k' hq0.ne')]
  · obtain ⟨k, ⟨⟨e1, e2⟩, hd⟩, h1, h2⟩ := hshell X hX
    exact ⟨_, _, inv_pos.2 (zpow_pos hq0 k), rfl, hd, h1, h2, hJ X k e1 e2⟩
  · have hE : 4 / 9 * κ ^ 2 < sizeSq Z ∧ sizeSq Z < 9 / 4 * (q * κ) ^ 2 :=
      ⟨by linarith [pow_pos hκ 2], by linarith⟩
    refine ⟨hΩmem 0 (show Z ∈ C 0 by simpa [C] using And.intro hE hd), ?_⟩
    simpa using hJ Z 0 (by simpa using hE.1) (by simpa using hE.2)

/-- Half the angle of a point of the circle other than `1`. -/
private theorem exists_halfAngle {e : Circle} (he : e ≠ 1) :
    ∃ c s : ℝ, 0 < s ∧ c ^ 2 + s ^ 2 = 1 ∧ (e : ℂ) = ⟨c ^ 2 - s ^ 2, 2 * c * s⟩ := by
  have ha := re_sq_add_im_sq e
  have hre : (e : ℂ).re < 1 := by
    refine lt_of_le_of_ne (by nlinarith [sq_nonneg (e : ℂ).im]) fun h => he ?_
    rw [h] at ha
    have him : (e : ℂ).im = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    exact Subtype.ext (Complex.ext h him)
  set s := √((1 - (e : ℂ).re) / 2)
  have hs : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hs2 : s ^ 2 = (1 - (e : ℂ).re) / 2 := Real.sq_sqrt (by linarith)
  refine ⟨(e : ℂ).im / (2 * s), s, hs, ?_, ?_⟩
  all_goals
    have hc2 : ((e : ℂ).im / (2 * s)) ^ 2 = (1 + (e : ℂ).re) / 2 := by
      rw [div_pow, div_eq_iff (by positivity), mul_pow, hs2]
      linear_combination ha
  · linarith
  · refine Complex.ext ?_ ?_
    · show (e : ℂ).re = _ - _
      linarith
    · show (e : ℂ).im = _
      field_simp

variable [IsManifold (𝓡 3) ∞ Y] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {n : ℕ}
  {L₀ : Link (𝓡 3) M n} {m : ℕ} {T : Tube L₀} {o : Manifold.Orientation (𝓡 3) M}
  {L' : Link (𝓡 3) Y m} {oY : Manifold.Orientation (𝓡 3) Y}

/-- **The band of one component is the quotient by a homothety of space less the origin and the
translates of a circle around the axis.**  Far from the core the quotient is read in toroidal
coordinates centred at the second point. -/
theorem BallSum.exists_sameChart (S : BallSum T o L' oY) (heq : S.comp 0 = S.comp 1) :
    ∃ (J : ℝ × ℂ → Y) (Ω : Set (ℝ × ℂ)) (q c s : ℝ), 1 < q ∧ 0 < s ∧ c ^ 2 + s ^ 2 = 1 ∧
      (∀ X, X ∈ Ω ↔ X ≠ 0 ∧ ∀ k : ℤ, ¬ (X.1 = q ^ k * -c ∧ ‖X.2‖ = q ^ k * s)) ∧ IsOpen Ω ∧
      (∀ X ∈ Ω, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ J X) ∧ (∀ X, J (q • X) = J X) ∧
      (∀ X ∈ Ω, ∀ X' ∈ Ω, J X = J X' → ∃ k : ℤ, X' = q ^ k • X) ∧
      J '' {X | X ∈ Ω ∧ X.2 ≠ 0} = S.toFun '' S.band ∧
      (∀ x : ℝ, x ≠ 0 → ((x, (0 : ℂ)) : ℝ × ℂ) ∈ Ω ∧ J (x, 0) ∈ L'.carrier ∧
        J (x, 0) ∈ S.toFun '' (range (T (S.comp 1)) \ S.openBalls)) ∧
      S.toFun '' ((range (T (S.comp 1)) ∩ L₀.carrier) \ S.openBalls) ⊆
        (fun x : ℝ => J (x, 0)) '' {x | x ≠ 0} ∧
      ∀ (a : Circle) (w : ℂ), 1 / 2 < ‖w‖ → torusChartMap c s (a, w) ∈ Ω ∧
        J (torusChartMap c s (a, w)) = S.toFun (tubeMap T (S.comp 1) (S.base 1) (a, w)) := by
  set δ := S.size with hδdef
  have hδ := S.size_pos
  set φ := S.base 0 - S.base 1 with hφ
  set e := Circle.exp φ with he_def
  have hapart : ∀ X X', sizeSq X ≤ 4 → sizeSq X' ≤ 4 →
      chartBall δ X ≠ coreTurn e (chartBall δ X') := fun X X' hX hX' h => by
    have habs : ∀ {Z : ℝ × ℂ}, sizeSq Z ≤ 4 → |Z.1| ≤ 2 := fun {Z} hZ => by
      have h : Z.1 ^ 2 + ‖Z.2‖ ^ 2 ≤ 4 := hZ
      exact abs_le.2 ⟨by nlinarith [sq_nonneg ‖Z.2‖], by nlinarith [sq_nonneg ‖Z.2‖]⟩
    have h1 : Circle.exp (δ * X.1) = Circle.exp φ * Circle.exp (δ * X'.1) := congrArg Prod.fst h
    rw [← Circle.exp_add] at h1
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h1
    refine absurd (S.apart heq (-k)) (not_lt.2 ?_)
    rw [show S.base 1 - S.base 0 + ((-k : ℤ) : ℝ) * (2 * Real.pi) = δ * X'.1 - δ * X.1 by
      rw [hk, hφ, Int.cast_neg]; ring]
    have h2 := abs_le.1 (habs hX)
    have h2' := abs_le.1 (habs hX')
    rw [abs_le]
    constructor <;> nlinarith [S.size_le]
  obtain ⟨c, s, hs, hcs, he⟩ := exists_halfAngle (e := e) fun h =>
    hapart 0 0 (by norm_num [sizeSq]) (by norm_num [sizeSq])
      (by rw [coreTurn_apply, h, one_mul])
  obtain ⟨Q, κ₀, κ, hκ₀, hκ, hκ₀1, hκ1, hQ0, hQfar, hlow, hhigh, hhigh0⟩ :=
    exists_twoSideDiffeo hs hcs hδ S.size_le he hapart
  set q := (κ₀ * κ)⁻¹ with hq_def
  have hqκ : q * κ = κ₀⁻¹ := by
    rw [hq_def]
    field_simp
  have hq94 : 9 / 4 < q := by
    rw [hq_def, lt_inv_comm₀ (by norm_num) (mul_pos hκ₀ hκ)]
    nlinarith [sq_nonneg (κ₀ - κ)]
  have hq0 : 0 < q := by linarith
  have hqκ2 : 9 / 4 < (q * κ) ^ 2 := by
    rw [hqκ, inv_pow, lt_inv_comm₀ (by norm_num) (pow_pos hκ₀ 2)]
    linarith
  -- the solid torus
  set t := tubeMap T (S.comp 1) (S.base 1) with ht
  have hball1 : ∀ X, ballChart T (S.comp 1) (S.base 1) δ X = t (chartBall δ X) := fun X =>
    ballChart_eq_tubeMap T _ _ _ _
  have hball0 : ∀ X, ballChart T (S.comp 0) (S.base 0) δ X =
      t (coreTurn e (chartBall δ X)) := fun X => by
    rw [ht, coreTurn_apply, chartBall, he_def, ← Circle.exp_add, tubeMap_exp, heq,
      show S.base 1 + (φ + δ * X.1) = S.base 0 + δ * X.1 by rw [hφ]; ring]
    rfl
  have ht_inj : Function.Injective t := fun p p' h => ((tubeMap_eq_iff T).1 h).2
  -- the two families of balls in the chart
  have hmem1 : ∀ p, 0 < torusChartDen c s (Q p) → ∀ A ⊆ {X | sizeSq X ≤ 9 / 4},
      (t p ∈ ballChart T (S.comp 1) (S.base 1) δ '' A ↔
        κ⁻¹ • torusChartMap c s (Q p) ∈ A) := fun p hp A hA => by
    rw [show ballChart T (S.comp 1) (S.base 1) δ = t ∘ chartBall δ from funext hball1, image_comp,
      ht_inj.mem_set_image]
    constructor
    · rintro ⟨X, hX, rfl⟩
      rwa [(hlow X (hA hX)).2, inv_smul_smul₀ hκ.ne']
    · intro hX
      obtain ⟨hd, hm⟩ := hlow _ (hA hX)
      rw [smul_inv_smul₀ hκ.ne'] at hm
      exact ⟨_, hX, Q.injective ((torusChart hs hcs).injOn hd hp hm)⟩
  have hmem0 : ∀ p, 0 < torusChartDen c s (Q p) → ∀ A ⊆ {X | sizeSq X ≤ 9 / 4},
      (t p ∈ ballChart T (S.comp 0) (S.base 0) δ '' A ↔ torusChartMap c s (Q p) ≠ 0 ∧
        invertBall (κ₀ • torusChartMap c s (Q p)) ∈ A) := fun p hp A hA => by
    have hne : ∀ X, coreTurn e (chartBall δ X) = p → X ≠ 0 := fun X h h0 => by
      rw [← h, h0, hhigh0] at hp
      exact lt_irrefl _ hp
    rw [show ballChart T (S.comp 0) (S.base 0) δ = t ∘ coreTurn e ∘ chartBall δ from funext hball0,
      image_comp, ht_inj.mem_set_image]
    constructor
    · rintro ⟨X, hX, h⟩
      have hX0 := hne X h
      rw [← h, show (coreTurn e ∘ chartBall δ) X = coreTurn e (chartBall δ X) from rfl,
        (hhigh X (hA hX) hX0).2, smul_inv_smul₀ hκ₀.ne', invertBall_invertBall]
      refine ⟨smul_ne_zero (inv_ne_zero hκ₀.ne') fun h0 => hX0 ?_, hX⟩
      rw [← invertBall_invertBall X, h0]
      simp [invertBall]
    · rintro ⟨hZ, hX⟩
      have hX0 : invertBall (κ₀ • torusChartMap c s (Q p)) ≠ 0 := fun h0 => by
        refine smul_ne_zero hκ₀.ne' hZ ?_
        rw [← invertBall_invertBall (κ₀ • torusChartMap c s (Q p)), h0]
        simp [invertBall]
      obtain ⟨hd, hm⟩ := hhigh _ (hA hX) hX0
      rw [invertBall_invertBall, inv_smul_smul₀ hκ₀.ne'] at hm
      exact ⟨_, hX, Q.injective ((torusChart hs hcs).injOn hd hp hm)⟩
  -- the sizes
  have hs1 : ∀ (Z : ℝ × ℂ), sizeSq (κ⁻¹ • Z) = sizeSq Z / κ ^ 2 := fun Z => by
    rw [sizeSq_smul, inv_pow, inv_mul_eq_div]
  have hs0 : ∀ (Z : ℝ × ℂ), sizeSq (invertBall (κ₀ • Z)) = (q * κ) ^ 2 / sizeSq Z := fun Z => by
    rw [sizeSq_invertBall, sizeSq_smul, hqκ, mul_inv, inv_pow, div_eq_mul_inv]
  -- the inverse of the chart
  let Φ : ℝ × ℂ → Circle × ℂ := fun Z => Q.symm (torusChartInv c s Z)
  have hΦ : ∀ Z, 0 < torusChartDisc c s Z →
      0 < torusChartDen c s (Q (Φ Z)) ∧ torusChartMap c s (Q (Φ Z)) = Z := fun Z hZ => by
    simp only [Φ, Q.apply_symm_apply]
    exact torusChartMap_torusChartInv hs hcs hZ
  have hΦr : ∀ p, 0 < torusChartDen c s (Q p) → Φ (torusChartMap c s (Q p)) = p := fun p hp => by
    simp only [Φ, torusChartInv_torusChartMap hs hcs hp, Q.symm_apply_apply]
  -- the shell is what the two open balls leave
  have hin : ∀ p, 0 < torusChartDen c s (Q p) →
      κ ^ 2 ≤ sizeSq (torusChartMap c s (Q p)) →
      sizeSq (torusChartMap c s (Q p)) ≤ (q * κ) ^ 2 → t p ∉ S.openBalls := fun p hp h1 h2 h => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    fin_cases j
    · obtain ⟨hne, hX⟩ := (hmem0 p hp _ fun X (hX : sizeSq X < 1) =>
        show sizeSq X ≤ 9 / 4 by linarith).1 hj
      have hX1 : sizeSq (invertBall (κ₀ • torusChartMap c s (Q p))) < 1 := hX
      rw [hs0, div_lt_one (lt_of_lt_of_le (pow_pos hκ 2) h1)] at hX1
      linarith
    · have hX1 : sizeSq (κ⁻¹ • torusChartMap c s (Q p)) < 1 :=
        (hmem1 p hp _ fun X (hX : sizeSq X < 1) => show sizeSq X ≤ 9 / 4 by linarith).1 hj
      rw [hs1, div_lt_one (pow_pos hκ 2)] at hX1
      linarith
  have hout : ∀ p, 0 < torusChartDen c s (Q p) → t p ∉ S.openBalls →
      κ ^ 2 ≤ sizeSq (torusChartMap c s (Q p)) ∧
        sizeSq (torusChartMap c s (Q p)) ≤ (q * κ) ^ 2 := fun p hp hb => by
    constructor <;> by_contra h <;> rw [not_le] at h <;> refine hb (mem_iUnion.2 ?_)
    · refine ⟨1, (hmem1 p hp _ fun X (hX : sizeSq X < 1) =>
        show sizeSq X ≤ 9 / 4 by linarith).2 ?_⟩
      show sizeSq _ < 1
      rwa [hs1, div_lt_one (pow_pos hκ 2)]
    · have hpos := (pow_pos (mul_pos hq0 hκ) 2).trans h
      refine ⟨0, (hmem0 p hp _ fun X (hX : sizeSq X < 1) =>
        show sizeSq X ≤ 9 / 4 by linarith).2 ⟨fun h0 => ?_, ?_⟩⟩
      · rw [h0, sizeSq_eq_zero_iff.2 rfl] at hpos
        exact lt_irrefl _ hpos
      · show sizeSq _ < 1
        rwa [hs0, div_lt_one hpos]
  -- the map on the shell
  let G : ℝ × ℂ → Y := fun Z => S.toFun (t (Φ Z))
  have hseam : ∀ Z, 4 / 9 * κ ^ 2 < sizeSq Z → sizeSq Z < 9 / 4 * κ ^ 2 → G (q • Z) = G Z :=
    fun Z h1 h2 => by
    set X := κ⁻¹ • Z with hX_def
    have hX : 4 / 9 < sizeSq X ∧ sizeSq X < 9 / 4 := by
      rw [hs1, lt_div_iff₀ (pow_pos hκ 2), div_lt_iff₀ (pow_pos hκ 2)]
      exact ⟨h1, h2⟩
    have hi : 4 / 9 < sizeSq (invertBall X) ∧ sizeSq (invertBall X) < 9 / 4 := by
      rw [sizeSq_invertBall, lt_inv_comm₀ (by norm_num) (by linarith),
        inv_lt_comm₀ (by linarith) (by norm_num)]
      exact ⟨by norm_num; exact hX.2, by norm_num; exact hX.1⟩
    have hne : invertBall X ≠ 0 := fun h0 => by
      rw [h0, sizeSq_eq_zero_iff.2 rfl] at hi
      linarith
    obtain ⟨hd1, hm1⟩ := hlow X hX.2.le
    obtain ⟨hd0, hm0⟩ := hhigh (invertBall X) hi.2.le hne
    rw [invertBall_invertBall, show κ₀⁻¹ • X = q • Z by
      rw [← hqκ, mul_smul, hX_def, smul_inv_smul₀ hκ.ne']] at hm0
    rw [hX_def, smul_inv_smul₀ hκ.ne'] at hm1
    show S.toFun (t (Φ (q • Z))) = S.toFun (t (Φ Z))
    rw [← hm0, hΦr _ hd0, ← hm1, hΦr _ hd1, ← hball0, ← hball1,
      S.apply_invert _ (by linarith) (by linarith), invertBall_invertBall]
  have hG : ∀ Z, 0 < torusChartDisc c s Z → 4 / 9 * κ ^ 2 < sizeSq Z →
      sizeSq Z < 9 / 4 * (q * κ) ^ 2 → IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ G Z :=
    fun Z hd h1 h2 => by
    obtain ⟨hp, hm⟩ := hΦ Z hd
    refine IsLocalDiffeomorphAt.comp (𝓡 3) Y
      (IsLocalDiffeomorphAt.comp (𝓡 3) M
        (IsLocalDiffeomorphAt.comp ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)
          (PartialDiffeomorph.isLocalDiffeomorphAt _ _ ∞ (torusChart hs hcs).symm hd)
          (Q.symm.isLocalDiffeomorph _))
        (isLocalDiffeomorph_tubeMap T _ _ _))
      (S.isLocalDiffeomorphAt _ fun h => ?_)
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    fin_cases j
    · obtain ⟨hne, hX⟩ := (hmem0 (Φ Z) hp _ fun X (hX : sizeSq X ≤ 1 / 4) =>
        show sizeSq X ≤ 9 / 4 by linarith).1 hj
      have hX1 : sizeSq (invertBall (κ₀ • Z)) ≤ 1 / 4 := by rw [← hm]; exact hX
      rw [hs0, div_le_iff₀ (lt_trans (by positivity) h1)] at hX1
      linarith [pow_pos (mul_pos hq0 hκ) 2]
    · have hX1 : sizeSq (κ⁻¹ • Z) ≤ 1 / 4 := by
        rw [← hm]
        exact (hmem1 (Φ Z) hp _ fun X (hX : sizeSq X ≤ 1 / 4) =>
          show sizeSq X ≤ 9 / 4 by linarith).1 hj
      rw [hs1, div_le_iff₀ (pow_pos hκ 2)] at hX1
      linarith [pow_pos hκ 2]
  have hinj : InjOn G {Z | 0 < torusChartDisc c s Z ∧ κ ^ 2 ≤ sizeSq Z ∧
      sizeSq Z < (q * κ) ^ 2} := by
    rintro Z ⟨hd, h1, h2⟩ Z' ⟨hd', h1', h2'⟩ h
    have hdom : ∀ W, 0 < torusChartDisc c s W → κ ^ 2 ≤ sizeSq W → sizeSq W < (q * κ) ^ 2 →
        t (Φ W) ∈ (ballChart T (S.comp 0) (S.base 0) δ '' {X | sizeSq X ≤ 1} ∪
          ballChart T (S.comp 1) (S.base 1) δ '' {X | sizeSq X < 1})ᶜ := by
      intro W hW hW1 hW2 hW'
      obtain ⟨hp, hm⟩ := hΦ W hW
      rcases hW' with hW' | hW'
      · obtain ⟨-, hX⟩ := (hmem0 (Φ W) hp _ fun X (hX : sizeSq X ≤ 1) =>
          show sizeSq X ≤ 9 / 4 by linarith).1 hW'
        have hX1 : sizeSq (invertBall (κ₀ • W)) ≤ 1 := by rw [← hm]; exact hX
        rw [hs0, div_le_one (lt_of_lt_of_le (pow_pos hκ 2) hW1)] at hX1
        linarith
      · exact hin (Φ W) hp (by rwa [hm]) (by rw [hm]; exact hW2.le) (mem_iUnion.2 ⟨1, hW'⟩)
    have h3 := ht_inj (S.injOn (hdom Z hd h1 h2) (hdom Z' hd' h1' h2') h)
    rw [← (hΦ Z hd).2, h3, (hΦ Z' hd').2]
  obtain ⟨J, Ω, hΩ, hΩopen, hlocal, hper, hJinj, hshell, hJ⟩ :=
    exists_circlesQuotient hs hcs hκ hq94 hκ1 hqκ2 G hseam hG hinj
  have hpoint : ∀ p, 0 < torusChartDen c s (Q p) → t p ∉ S.openBalls →
      torusChartMap c s (Q p) ∈ Ω ∧ J (torusChartMap c s (Q p)) = S.toFun (t p) :=
    fun p hp hb => by
    obtain ⟨h1, h2⟩ := hout p hp hb
    obtain ⟨h3, h4⟩ :=
      hJ (torusChartMap c s (Q p)) ((torusChart hs hcs).map_source hp) h1 h2
    refine ⟨h3, h4.trans ?_⟩
    show S.toFun (t (Φ _)) = _
    rw [hΦr p hp]
  have hJpoint : ∀ X ∈ Ω, ∃ p, ((p.2 = 0 ↔ X.2 = 0) ∧ t p ∉ S.openBalls) ∧
      J X = S.toFun (t p) := fun X hX => by
    obtain ⟨a, Z, ha, rfl, hd, h1, h2, hJZ⟩ := hshell X hX
    obtain ⟨hp, hm⟩ := hΦ _ hd
    refine ⟨_, ⟨?_, hin _ hp (by rwa [hm]) (by rw [hm]; exact h2.le)⟩, hJZ⟩
    have h3 : (s / torusChartDen c s (Q (Φ (a • X)))) • (Q (Φ (a • X))).2 = a • X.2 :=
      congrArg Prod.snd hm
    rw [← hQ0, ← smul_eq_zero_iff_right ha.ne' (m := X.2), ← h3,
      smul_eq_zero_iff_right (div_pos hs hp).ne']
  have hden : ∀ p : Circle × ℂ, (Q p).2 ≠ 0 → 0 < torusChartDen c s (Q p) := fun p hp2 =>
    (torusChartDen_eq_zero_iff hcs _).1.lt_of_ne' fun h0 =>
      hp2 ((torusChartDen_eq_zero_iff hcs _).2.1 h0).1
  refine ⟨J, Ω, q, c, s, by linarith, hs, hcs, hΩ, hΩopen, hlocal, hper, hJinj, ?_,
    fun x hx => ?_, ?_, fun a w hw => ?_⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨X, ⟨hX, hv⟩, rfl⟩
      obtain ⟨p, ⟨hp0, hpb⟩, hJp⟩ := hJpoint X hX
      exact ⟨t p, ⟨mem_iUnion.2 ⟨1, _, mt hp0.1 hv, rfl⟩, hpb⟩, hJp.symm⟩
    · rintro _ ⟨x, ⟨hx, hxB⟩, rfl⟩
      obtain ⟨j, ⟨θ, w⟩, hw, rfl⟩ := mem_iUnion.1 hx
      have hj : S.comp j = S.comp 1 := by fin_cases j <;> first | exact heq | rfl
      rw [hj] at hxB ⊢
      obtain ⟨p, hp⟩ := (range_tubeMap T (S.comp 1) (S.base 1)).ge ⟨(θ, w), rfl⟩
      have hp2 : (Q p).2 ≠ 0 := fun h0 => hw ((T.injective
        (show T (S.comp 1) (_, p.2) = T (S.comp 1) (θ, w) from hp)).2.1 ▸ (hQ0 p).1 h0)
      rw [← hp] at hxB ⊢
      obtain ⟨h1, h2⟩ := hpoint p (hden p hp2) hxB
      exact ⟨_, ⟨h1, smul_ne_zero (div_pos hs (hden p hp2)).ne' hp2⟩, h2⟩
  · have hΩ0 : ((x, (0 : ℂ)) : ℝ × ℂ) ∈ Ω := (hΩ _).2 ⟨fun h => hx (congrArg Prod.fst h),
      fun k h => (mul_pos (zpow_pos hq0 k) hs).ne' (h.2.symm.trans norm_zero)⟩
    obtain ⟨p, ⟨hp0, hpb⟩, hJp⟩ := hJpoint _ hΩ0
    refine ⟨hΩ0, ?_, t p, ⟨⟨_, rfl⟩, hpb⟩, hJp.symm⟩
    rw [hJp, S.mem_carrier_iff _ (S.notMem_halfBalls hpb)]
    refine mem_iUnion.2 ⟨S.comp 1, Complex.arg ((Circle.exp (S.base 1) * p.1 : Circle) : ℂ),
      (T.core _ _).symm.trans ?_⟩
    rw [ht, tubeMap, hp0.2 rfl]
  · rintro _ ⟨x, ⟨⟨hxT, hxL⟩, hxB⟩, rfl⟩
    obtain ⟨⟨a, w⟩, rfl⟩ := (range_tubeMap T (S.comp 1) (S.base 1)).ge hxT
    obtain rfl : w = 0 := by
      obtain ⟨i, r, hr⟩ := mem_iUnion.1 hxL
      rw [← T.core i r] at hr
      exact (T.injective hr).2.1.symm
    set p : Circle × ℂ := (a, 0)
    have hp : 0 < torusChartDen c s (Q p) :=
      (torusChartDen_eq_zero_iff hcs _).1.lt_of_ne' fun h0 => by
        obtain ⟨e1, e2⟩ := (torusChartDen_eq_zero_iff hcs _).2.1 h0
        obtain ⟨e3, e4⟩ := (torusChartDen_eq_zero_iff hcs _).2.1 hhigh0
        have h : p = coreTurn e (chartBall δ 0) :=
          Q.injective (Prod.ext (Subtype.ext (e2.trans e4.symm)) (e1.trans e3.symm))
        refine hxB (mem_iUnion.2 ⟨0, 0, show sizeSq 0 < 1 by norm_num [sizeSq], ?_⟩)
        rw [hball0, ← h]
    obtain ⟨h1, h2⟩ := hpoint p hp hxB
    have hZ : (torusChartMap c s (Q p)).2 = 0 := by
      show (s / torusChartDen c s (Q p)) • (Q p).2 = 0
      rw [(hQ0 p).2 rfl, smul_zero]
    refine ⟨(torusChartMap c s (Q p)).1, fun h0 => ((hΩ _).1 h1).1 (Prod.ext h0 hZ), ?_⟩
    show J (_, 0) = _
    rw [← hZ, Prod.mk.eta, h2]
  · have hQw : Q (a, w) = (a, w) := hQfar _ hw
    have hw0 : (Q (a, w)).2 ≠ 0 := by
      rw [hQw]
      exact norm_pos_iff.1 (by linarith)
    have hnb : t (a, w) ∉ S.openBalls := fun h => by
      have hsmall : ∀ X : ℝ × ℂ, sizeSq X < 1 → ‖(chartBall δ X).2‖ ≤ 1 / 2 := fun X hX => by
        have := norm_snd_lt_of_mem_chartBall hδ (X := X) (by linarith)
        linarith [S.size_le]
      obtain ⟨j, X, hX, hXe⟩ := mem_iUnion.1 h
      have h1 := hsmall X hX
      fin_cases j
      · erw [hball0] at hXe
        rw [show (chartBall δ X).2 = w from congrArg Prod.snd (ht_inj hXe)] at h1
        linarith
      · erw [hball1] at hXe
        rw [show (chartBall δ X).2 = w from congrArg Prod.snd (ht_inj hXe)] at h1
        linarith
    have h := hpoint (a, w) (hden _ hw0) hnb
    rwa [hQw] at h

end SeibergWitten.TorsionSide.BallCut

end
