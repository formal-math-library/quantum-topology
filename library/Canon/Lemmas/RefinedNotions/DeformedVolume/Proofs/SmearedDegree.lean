/-
The local degree of a small simplex smeared over a cone metric.
-/
import Canon.Lemmas.RefinedNotions.DeformedVolume.Proofs.SmearedMass
import Canon.Lemmas.RefinedNotions.DeformedVolume.Proofs.SmearedValues
import Canon.Manifold3.GromovNorm.Proofs.Smearing.LowerBound

/-!
# The local degree of a smeared simplex

A small simplex is smeared over a cone metric.  The local degree of the cycle that it makes is then
almost a fixed multiple of the volume of the simplex.

## Main results

* `RefinedNotions.abs_sum_localDegree_sub_le`
-/

noncomputable section

open MeasureTheory Measure Set Metric
open Hyperbolic Hyperbolic.Branched Hyperbolic.Branched.LiftedSpace Manifold3.GromovThurston
  Manifold3.Straighten SingularSubdivision
open Canon.UpperHalfSpace3 (lorentzPoint straightVolume hyperbolicMeasure)
open Hyperbolic.UpperHalfSpace (toOther)
open scoped MatrixGroups

namespace RefinedNotions

attribute [local instance] Canon.UpperHalfSpace3.borelSpecialLinear

variable {N : Type*} [MetricSpace N] {K : Set N}
  {S : CompleteStructure ↥Kᶜ} {h : IsLiftCover (coverMap S)}
  {dev : Hyperbolic.UpperHalfSpace → Hyperbolic.UpperHalfSpace} {r r₁ η d : ℝ}
  {cell : LiftedSpace h → Set (LiftedSpace h)} {F : Set (LiftedSpace h)}
  {x : Fin 4 → Canon.UpperHalfSpace3} {T : Finset (Fin 4 → LiftedSpace h)}

/-- The part of a straight simplex in a set has no more volume than the simplex. -/
theorem abs_integral_coneSign_le {w : Fin 4 → Fin 4 → ℝ}
    (hw : ∀ l, Canon.UpperHalfSpace3.IsConeForm (w l)) (B : Set Canon.UpperHalfSpace3) :
    |∫ p in B, (Canon.coneSign w (lorentzPoint p) : ℝ) ∂hyperbolicMeasure| ≤
      |straightVolume w| := by
  set s : ℝ := ((SignType.sign (Matrix.of w).det : ℤ) : ℝ)
  have h : (fun p => |(Canon.coneSign w (lorentzPoint p) : ℝ)|) =
      fun p => s * (Canon.coneSign w (lorentzPoint p) : ℝ) := by
    funext p
    unfold Canon.coneSign
    split_ifs with h
    · rcases lt_trichotomy (Matrix.of w).det 0 with hd | hd | hd <;>
        simp [s, sign_neg, sign_pos, hd]
    · simp
  have hs : |s| ≤ 1 := by
    simp only [s]
    cases SignType.sign (Matrix.of w).det <;> simp
  have hi := Canon.UpperHalfSpace3.integrable_coneSign hw
  refine (abs_integral_le_integral_abs.trans (setIntegral_le_integral hi.abs
    (.of_forall fun _ => abs_nonneg _))).trans ?_
  rw [h, integral_const_mul]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) hs

/-- A small ball of the metric has the volume of a hyperbolic ball. -/
theorem measure_base_ball [MeasurableSpace N] [BorelSpace N]
    (hD : IsDevelopedSpace S.Γ (fun p : LiftedSpace h => toOther (dev p)) (depth h))
    {p₀ : LiftedSpace h} {s : ℝ} (hs : s ≤ depth h p₀)
    (hinj : InjOn (base : LiftedSpace h → N) (ball p₀ s)) :
    (μHE[3] : Measure N) (base '' ball p₀ s) = hyperbolicMeasure (ball (toOther (dev p₀)) s) := by
  let _ : MeasurableSpace (LiftedSpace h) := borel _
  have : BorelSpace (LiftedSpace h) := ⟨rfl⟩
  have : PolishSpace (LiftedSpace h) := inferInstanceAs (PolishSpace Hyperbolic.UpperHalfSpace)
  have hb : ∀ p ∈ ball p₀ s, dist p p₀ < depth h p₀ := fun p hp => (mem_ball.1 hp).trans_le hs
  have h0 : dist p₀ p₀ < depth h p₀ := by rw [dist_self]; exact hD.pos _
  have himg : (fun p : LiftedSpace h => dev p) '' ball p₀ s = ball (dev p₀) s := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact (hD.dist_apply (hb p hp) h0).trans_lt hp
    · exact fun hq => hD.exists_apply_eq hs hq
  rw [(measure_image_of_injOn exists_forall_dist_base_eq measurableSet_ball hinj).2,
    ← measure_image_of_dist_eq (f := fun p : LiftedSpace h => dev p)
      fun a ha b hb' => hD.dist_apply (hb a ha) (hb b hb'), himg,
    ← Hyperbolic.UpperHalfSpace.volume_eq_euclideanHausdorffMeasure,
    ← Hyperbolic.UpperHalfSpace.hyperbolicMeasure_image_toOther measurableSet_ball,
    toOther.image_ball]

section Simplex

variable (hD : IsDevelopedSpace S.Γ (fun p : LiftedSpace h => toOther (dev p)) (depth h))
  {p₀ : LiftedSpace h} {R ρ ρ₁ : ℝ} (hρ₁ : ρ₁ ≤ depth h p₀) {J : C(ball (dev p₀) ρ₁, ↥Kᶜ)}
  (hJ : ∀ (p : LiftedSpace h) (hp : dev p ∈ ball (dev p₀) ρ₁), dist p p₀ < ρ₁ →
    J ⟨dev p, hp⟩ = S.proj p)
  {L : ball (dev p₀) ρ₁ → SChain ↥Kᶜ 3 →ₗ[ℤ] ℝ} {u : Fin 4 → LiftedSpace h}
  (hu : ∀ i j, dist (u i) (u j) ≤ R) (hδ : ∀ i, 2 * R < depth h (u i))
include hD hρ₁ hJ hu hδ

/-- The local degree of a small simplex near a point. -/
theorem localDegree_coverSimplex
    (hL₁ : ∀ (q : ball (dev p₀) ρ₁) (v : Fin 4 → Hyperbolic.UpperHalfSpace)
      (σ : C(Splx 3, ball (dev p₀) ρ₁)),
      (∀ t, (σ t : Hyperbolic.UpperHalfSpace) = straightSimplex v t) → AvoidsFaces v q →
        L q (Finsupp.single (J.comp σ) 1) = orientSign v q)
    (hu₀ : dist (u 0) p₀ + R < ρ₁) {q : ball (dev p₀) ρ₁}
    (hq : AvoidsFaces (fun i => dev (u i)) q) :
    L q (Finsupp.single (coverSimplex dev u) 1) = orientSign (fun i => dev (u i)) q := by
  have hs : ∀ t, dist (developedSimplex (E := LiftedSpace h) dev u t) p₀ < ρ₁ := fun t => by
    have h1 := (hD.apply_developedSimplex hu hδ t).2 0
    have h2 := dist_triangle (developedSimplex (E := LiftedSpace h) dev u t) (u 0) p₀
    linarith
  have hmem : ∀ t, straightSimplex (fun i => dev (u i)) t ∈ ball (dev p₀) ρ₁ := fun t => by
    have h1 := hD.dist_apply ((hs t).trans_le hρ₁) (by rw [dist_self]; exact hD.pos p₀)
    rw [(hD.apply_developedSimplex hu hδ t).1] at h1
    exact h1.trans_lt (hs t)
  let σ : C(Splx 3, ball (dev p₀) ρ₁) :=
    ⟨fun t => ⟨_, hmem t⟩, (straightSimplex fun i => dev (u i)).continuous.subtype_mk _⟩
  have e : J.comp σ = coverSimplex dev u := ContinuousMap.ext fun t => by
    refine Eq.trans (congrArg J (Subtype.ext ?_)) (hJ _ ?_ (hs t))
    · exact (hD.apply_developedSimplex hu hδ t).1.symm
    · exact (congrArg (· ∈ ball (dev p₀) ρ₁) (hD.apply_developedSimplex hu hδ t).1).mpr (hmem t)
  rw [← e]
  exact hL₁ q _ σ (fun t => rfl) hq

/-- The local degree of a small simplex far from a point and its translates. -/
theorem localDegree_coverSimplex_eq_zero
    (hL₀ : ∀ (q : ball (dev p₀) ρ₁) (e : SChain ↥Kᶜ 3),
      (∀ τ ∈ e.support, J q ∉ range τ) → L q e = 0)
    (hfar : ∀ γ : S.Γ, ρ + R ≤ dist (γ • u 0) p₀) {q : ball (dev p₀) ρ₁}
    (hq : dist (q : Hyperbolic.UpperHalfSpace) (dev p₀) < ρ) :
    L q (Finsupp.single (coverSimplex dev u) 1) = 0 := by
  refine hL₀ q _ fun τ hτ => ?_
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hτ)]
  rintro ⟨t, ht⟩
  obtain ⟨p, hp, hpq⟩ := hD.exists_apply_eq hρ₁ q.2
  have hp' : dist p p₀ < ρ := by
    rwa [← hD.dist_apply (hp.trans_le hρ₁) (by rw [dist_self]; exact hD.pos p₀), hpq]
  have h1 : S.proj (developedSimplex (E := LiftedSpace h) dev u t) = S.proj p :=
    ht.trans ((congrArg J (Subtype.ext hpq.symm)).trans (hJ p (hpq ▸ q.2) hp))
  obtain ⟨γ, hγ, hγp⟩ := S.proj_eq_iff_exists_mem.1 h1
  have h2 : (⟨γ, hγ⟩ : S.Γ) • developedSimplex (E := LiftedSpace h) dev u t = p := hγp
  have h3 := hD.dist_smul ⟨γ, hγ⟩ (u 0) (developedSimplex (E := LiftedSpace h) dev u t)
  have h4 := (hD.apply_developedSimplex hu hδ t).2 0
  rw [h2, dist_comm (u 0)] at h3
  linarith [hfar ⟨γ, hγ⟩, dist_triangle ((⟨γ, hγ⟩ : S.Γ) • u 0) p p₀]

end Simplex

/-- **The local degree of a smeared simplex.** -/
theorem abs_sum_localDegree_sub_le (hc : IsCellCover S.Γ (depth h) r η cell)
    (hD : IsDevelopedSpace S.Γ (fun p : LiftedSpace h => toOther (dev p)) (depth h))
    (hη : 0 < η) (hd : 0 < d) (hdr : 2 * (d + 2 * η) < r) (hr : r + d + 3 * η ≤ r₁)
    (hF : ∀ e, ∃! γ : S.Γ, γ • e ∈ F) (hx : ∀ i j, dist (x i) (x j) ≤ d)
    (hT : ∀ κ, κ ∈ T ↔ κ 0 ∈ F ∧ IsNearTuple cell (d + 2 * η) κ) {c : ℝ} (hc0 : 0 < c)
    (hhaar : ∀ (A : Set Canon.UpperHalfSpace3) (q : Canon.UpperHalfSpace3), MeasurableSet A →
      (haar : Measure SL(2, ℂ)).real {g | g • q ∈ A} = c * hyperbolicMeasure.real A)
    {V ε C : ℝ} (hV : 0 ≤ V) (hε : 0 ≤ ε) (hC₀ : 0 ≤ C)
    (hnear : ∀ (g : SL(2, ℂ)) (y : Fin 4 → Canon.UpperHalfSpace3),
      ((∀ i, dist (g • x i) (y i) ≤ η) → |straightVolume (fun i => lorentzPoint (y i)) - V| ≤ ε) ∧
      ((∀ i, dist (g • mirror x i) (y i) ≤ η) →
        |straightVolume (fun i => lorentzPoint (y i)) + V| ≤ ε))
    (hC : ∀ v : Fin 4 → Canon.UpperHalfSpace3, (∀ i j, dist (v i) (v j) ≤ d + 2 * η) →
      |straightVolume fun i => lorentzPoint (v i)| ≤ C)
    {p₀ : LiftedSpace h} {ρ ρ₁ : ℝ} (hρ₁ : r₁ + d + 2 * η + ρ₁ ≤ depth h p₀)
    {J : C(ball (dev p₀) ρ₁, ↥Kᶜ)}
    (hJ : ∀ (p : LiftedSpace h) (hp : dev p ∈ ball (dev p₀) ρ₁), dist p p₀ < ρ₁ →
      J ⟨dev p, hp⟩ = S.proj p) (hinj : Function.Injective J)
    {L : ball (dev p₀) ρ₁ → SChain ↥Kᶜ 3 →ₗ[ℤ] ℝ}
    (hL₀ : ∀ (q : ball (dev p₀) ρ₁) (e : SChain ↥Kᶜ 3),
      (∀ τ ∈ e.support, J q ∉ range τ) → L q e = 0)
    (hL₁ : ∀ (q : ball (dev p₀) ρ₁) (v : Fin 4 → Hyperbolic.UpperHalfSpace)
      (σ : C(Splx 3, ball (dev p₀) ρ₁)),
      (∀ t, (σ t : Hyperbolic.UpperHalfSpace) = straightSimplex v t) → AvoidsFaces v q →
        L q (Finsupp.single (J.comp σ) 1) = orientSign v q)
    (hLz : ∀ z : SChain ↥Kᶜ 3, (∀ τ ∈ (sbdry ↥Kᶜ 2 z).support, Disjoint (range J) (range τ)) →
      ∀ q q', L q z = L q' z)
    (hρ : ρ + 2 * (d + 2 * η) ≤ ρ₁) (q : ball (dev p₀) ρ₁) :
    |(|∑ κ ∈ T, (cellWeight (fun e => (fun p : LiftedSpace h => toOther (dev p)) '' cell e) x κ -
        cellWeight (fun e => (fun p : LiftedSpace h => toOther (dev p)) '' cell e) (mirror x) κ) *
          L q (Finsupp.single (coverSimplex dev κ) 1)| - 2 * c * V)| *
        hyperbolicMeasure.real (ball (toOther (dev p₀)) ρ) ≤
      2 * c * (ε * hyperbolicMeasure.real (ball (toOther (dev p₀)) ρ) +
        (C + V) * (hyperbolicMeasure.real (ball (toOther (dev p₀)) (ρ + 2 * (d + 2 * η))) -
          hyperbolicMeasure.real (ball (toOther (dev p₀)) (ρ - 2 * (d + 2 * η))))) := by
  classical
  obtain ⟨s₀, hs₀, hsign⟩ := exists_coneSign_lorentzPoint
  set R := d + 2 * η with hR
  set D : LiftedSpace h → Canon.UpperHalfSpace3 := fun p => toOther (dev p)
  set W : (Fin 4 → LiftedSpace h) → ℝ := fun κ =>
    cellWeight (fun e => D '' cell e) x κ - cellWeight (fun e => D '' cell e) (mirror x) κ
  set n := ∑ κ ∈ T, W κ * L q (Finsupp.single (coverSimplex dev κ) 1)
  have hηr : η ≤ r := by linarith
  have hp₀ : ρ₁ ≤ depth h p₀ := by linarith
  have hT' : ∀ κ ∈ T, (∀ i j, dist (κ i) (κ j) ≤ R) ∧ ∀ i, 2 * R < depth h (κ i) := fun κ hκ =>
    ⟨((hT κ).1 hκ).2.2, fun i => hdr.trans_le (hc.le_of_nonempty _ (((hT κ).1 hκ).2.1 i))⟩
  -- the degree does not depend on the point
  have hconst : ∀ q', ∑ κ ∈ T, W κ * L q' (Finsupp.single (coverSimplex dev κ) 1) = n :=
      fun q' => by
    have h1 := sum_mul_value_eq_zero hc hD hη.le hd hdr hr hF hx hT (A := (range J)ᶜ)
      (W := L q' - L q) (fun z hz => sub_eq_zero.2 (hLz z (fun τ hτ =>
        disjoint_left.2 fun y hy hy' => hz τ hτ hy' hy) q' q)) fun p hp => ?_
    · simp only [LinearMap.sub_apply, mul_sub, Finset.sum_sub_distrib] at h1
      exact sub_eq_zero.1 h1
    · rintro ⟨q'', hq''⟩
      obtain ⟨p', hp', hpq⟩ := hD.exists_apply_eq hp₀ q''.2
      have h2 := (hJ p' (hpq ▸ q''.2) hp').symm.trans ((congrArg J (Subtype.ext hpq)).trans hq'')
      obtain ⟨γ, hγ, hγp⟩ := S.proj_eq_iff_exists_mem.1 h2
      have h3 := hD.smul_eq ⟨γ, hγ⟩ p'
      rw [show (⟨γ, hγ⟩ : S.Γ) • p' = p from hγp] at h3
      have h4 := hD.le_add_dist p₀ p'
      rw [dist_comm] at h4
      linarith
  -- the degree as a function on the second model
  have hs₀' : (s₀ : ℝ) * s₀ = 1 := by rcases hs₀ with rfl | rfl <;> norm_num
  have hs₀a : |(s₀ : ℝ)| = 1 := by rcases hs₀ with rfl | rfl <;> norm_num
  set B := ball (D p₀) ρ
  have hB : ∀ y ∈ B, dist (toOther.symm y) (dev p₀) < ρ := fun y hy => by
    rw [← toOther.dist_eq, toOther.apply_symm_apply]
    exact hy
  let ℓ : (Fin 4 → LiftedSpace h) → Canon.UpperHalfSpace3 → ℝ := fun κ y =>
    if hy : toOther.symm y ∈ ball (dev p₀) ρ₁ then
      L ⟨_, hy⟩ (Finsupp.single (coverSimplex dev κ) 1) else 0
  have hR0 : 0 ≤ R := by positivity
  have hℓ : ∀ y (hy : y ∈ B) κ, ℓ κ y = L ⟨toOther.symm y, (hB y hy).trans_le (by linarith)⟩
      (Finsupp.single (coverSimplex dev κ) 1) := fun y hy κ => dif_pos _
  have havoid : ∀ v : Fin 4 → Hyperbolic.UpperHalfSpace,
      ∀ᵐ y ∂hyperbolicMeasure, AvoidsFaces v (toOther.symm y) := fun v => by
    refine ae_toOther_symm (P := AvoidsFaces v) (ae_all_iff.2 fun i => ?_)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (volume_straightSimplex_face_eq_zero v i)]
      with q hq t ht
    exact hq ⟨_, AlgebraicTopology.stdFace_apply_self i t, ht⟩
  have hin : ∀ κ ∈ T, ∀ γ : S.Γ, dist (γ • κ 0) p₀ < ρ + R →
      ∀ᵐ y ∂hyperbolicMeasure.restrict B, ℓ κ y =
        s₀ * (Canon.coneSign (fun i => lorentzPoint (D (γ • κ i))) (lorentzPoint y) : ℝ) :=
    fun κ hκ γ hγ => by
      filter_upwards [ae_restrict_mem measurableSet_ball,
        ae_restrict_of_ae (havoid fun i => dev (γ • κ i))] with y hy hya
      have h1 := hsign (fun i => dev (γ • κ i)) (toOther.symm y)
      rw [toOther.apply_symm_apply] at h1
      have h2 := localDegree_coverSimplex hD hp₀ hJ (u := γ • κ)
        (fun i j => (hD.dist_smul γ _ _).trans_le ((hT' κ hκ).1 i j))
        (fun i => ((hT' κ hκ).2 i).trans_eq (hD.smul_eq γ _).symm) hL₁
        (show dist (γ • κ 0) p₀ + R < ρ₁ by linarith)
        (q := ⟨toOther.symm y, (hB y hy).trans_le (by linarith)⟩) hya
      rw [coverSimplex_smul hD (hT' κ hκ).1 (hT' κ hκ).2] at h2
      rw [hℓ y hy, h2, h1]
      push_cast
      rw [← mul_assoc, hs₀', one_mul]
      rfl
  have hout : ∀ κ ∈ T, (∀ γ : S.Γ, ρ + R ≤ dist (γ • κ 0) p₀) → ∀ y ∈ B, ℓ κ y = 0 :=
    fun κ hκ hfar y hy => by
      rw [hℓ y hy]
      exact localDegree_coverSimplex_eq_zero hD hp₀ hJ (hT' κ hκ).1 (hT' κ hκ).2 hL₀ hfar (hB y hy)
  have hint : ∀ κ ∈ T, IntegrableOn (ℓ κ) B hyperbolicMeasure := fun κ hκ => by
    by_cases hκ' : ∃ γ : S.Γ, dist (γ • κ 0) p₀ < ρ + R
    · obtain ⟨γ, hγ⟩ := hκ'
      exact ((Canon.UpperHalfSpace3.integrable_coneSign (isConeForm_vertices
        fun i => D (γ • κ i))).integrableOn.const_mul (s₀ : ℝ)).congr
          ((hin κ hκ γ hγ).mono fun y hy => hy.symm)
    · push Not at hκ'
      exact integrableOn_zero.congr_fun (fun y hy => (hout κ hκ hκ' y hy).symm) measurableSet_ball
  set Ψ : (Fin 4 → LiftedSpace h) → ℝ := fun κ => s₀ * ∫ y in B, ℓ κ y ∂hyperbolicMeasure
  have hΨ : ∀ κ ∈ T, ∀ γ : S.Γ, dist (γ • κ 0) p₀ < ρ + R → Ψ κ =
      ∫ y in B, (Canon.coneSign (fun i => lorentzPoint (D (γ • κ i))) (lorentzPoint y) : ℝ)
        ∂hyperbolicMeasure := fun κ hκ γ hγ => by
    simp only [Ψ]
    rw [integral_congr_ae (hin κ hκ γ hγ), integral_const_mul, ← mul_assoc, hs₀', one_mul]
  have hsum : ∑ κ ∈ T, W κ * Ψ κ = s₀ * n * hyperbolicMeasure.real B := by
    have h1 : ∫ y in B, ∑ κ ∈ T, W κ * ℓ κ y ∂hyperbolicMeasure = n * hyperbolicMeasure.real B := by
      rw [setIntegral_congr_fun measurableSet_ball (g := fun _ => n) fun y hy => ?_,
        setIntegral_const, smul_eq_mul, mul_comm]
      rw [← hconst ⟨toOther.symm y, (hB y hy).trans_le (by linarith)⟩]
      exact Finset.sum_congr rfl fun κ _ => by rw [hℓ y hy]
    rw [integral_finsetSum _ fun κ hκ => (hint κ hκ).const_mul _] at h1
    rw [mul_assoc, ← h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [integral_const_mul]
    ring
  -- the volumes of balls
  let _ : MeasurableSpace N := borel N
  have : BorelSpace N := ⟨rfl⟩
  have hbase : InjOn (base : LiftedSpace h → N) (ball p₀ ρ₁) := fun p hp p' hp' hpp => by
    have hd' : ∀ p ∈ ball p₀ ρ₁, dev p ∈ ball (dev p₀) ρ₁ := fun p hp =>
      (hD.dist_apply ((mem_ball.1 hp).trans_le hp₀)
        (by rw [dist_self]; exact hD.pos p₀)).trans_lt hp
    have h1 : S.proj p = S.proj p' := Subtype.ext hpp
    rw [← hJ p (hd' p hp) hp, ← hJ p' (hd' p' hp') hp'] at h1
    exact hD.eq_of_apply_eq ((mem_ball.1 hp).trans_le hp₀) ((mem_ball.1 hp').trans_le hp₀)
      (congrArg Subtype.val (hinj h1))
  have hvol : ∀ s ≤ ρ₁, (μHE[3] : Measure N) (base '' {p | ∃ γ : S.Γ, dist (γ • p) p₀ < s}) =
      hyperbolicMeasure (ball (D p₀) s) := fun s hs => by
    rw [← measure_base_ball hD (hs.trans hp₀) (hbase.mono (ball_subset_ball hs))]
    congr 1
    ext y
    constructor
    · rintro ⟨p, ⟨γ, hγ⟩, rfl⟩
      exact ⟨γ • p, hγ, congrArg Subtype.val (S.proj_apply_of_mem γ.2 p)⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, ⟨1, by rwa [one_smul]⟩, rfl⟩
  have htop : ∀ s ≤ ρ₁, (μHE[3] : Measure N) (base '' {p | ∃ γ : S.Γ, dist (γ • p) p₀ < s}) ≠ ⊤ :=
    fun s hs => by
      have := isFiniteMeasureOnCompacts_hyperbolicMeasure
      rw [hvol s hs]
      exact measure_ball_lt_top.ne
  set b : ℝ → ℝ := fun s => hyperbolicMeasure.real (ball (D p₀) s)
  have hb : ∀ s ≤ ρ₁, (μHE[3] : Measure N).real (base '' {p | ∃ γ : S.Γ, dist (γ • p) p₀ < s}) =
      b s := fun s hs => congrArg ENNReal.toReal (hvol s hs)
  -- the cells near the point and its translates
  obtain ⟨A, hA⟩ : ∃ A : Set (LiftedSpace h), ∀ e, e ∈ A ↔ ∃ γ : S.Γ, dist (γ • e) p₀ < ρ - R :=
    ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : Set (LiftedSpace h), ∀ e, e ∈ U ↔ ∃ γ : S.Γ, dist (γ • e) p₀ < ρ + R :=
    ⟨_, fun _ => Iff.rfl⟩
  have hinv : ∀ (s : ℝ) (γ : S.Γ) (e : LiftedSpace h), (∃ γ' : S.Γ, dist (γ' • γ • e) p₀ < s) ↔
      ∃ γ' : S.Γ, dist (γ' • e) p₀ < s := fun s γ e =>
    ⟨fun ⟨γ', h1⟩ => ⟨γ' * γ, by rwa [mul_smul]⟩, fun ⟨γ', h1⟩ => ⟨γ' * γ⁻¹, by
      rwa [mul_smul, inv_smul_smul]⟩⟩
  have hAΓ : ∀ (γ : S.Γ) e, γ • e ∈ A ↔ e ∈ A := fun γ e => by rw [hA, hA, hinv]
  have hUΓ : ∀ (γ : S.Γ) e, γ • e ∈ U ↔ e ∈ U := fun γ e => by rw [hU, hU, hinv]
  have hAU : A ⊆ U := fun e he => (hU e).2 (((hA e).1 he).imp fun γ hγ => by linarith)
  have hU₁ : ∀ e ∈ U, r₁ ≤ depth h e := fun e he => by
    obtain ⟨γ, hγ⟩ := (hU e).1 he
    have h1 := hD.le_add_dist p₀ (γ • e)
    rw [hD.smul_eq, dist_comm] at h1
    linarith
  have hDκ : ∀ κ ∈ T, ∀ (γ : S.Γ) i j, dist (D (γ • κ i)) (D (γ • κ j)) ≤ R := fun κ hκ γ i j => by
    have h1 := (hD.dist_smul γ (κ i) (κ j)).trans_le ((hT' κ hκ).1 i j)
    have h2 := (hT' κ hκ).2 j
    exact (hD.dist_map (γ • κ j) _ (mem_ball.2 (h1.trans_lt (by rw [hD.smul_eq]; linarith))) _
      (mem_ball_self (hD.pos _))).trans_le h1
  obtain ⟨Z, hZ⟩ : ∃ Z : Set (LiftedSpace h), ∀ e, e ∈ Z ↔ e ∈ U ∧ e ∉ A :=
    ⟨_, fun _ => Iff.rfl⟩
  have key := hc.abs_sum_mul_sub_le hD (by linarith) hηr hr hF hx hT hhaar (A := A) (Z := Z)
    hAΓ (fun γ e => by rw [hZ, hZ, hAΓ, hUΓ]) (fun e he => hU₁ e (hAU he))
    (fun e he => hU₁ e ((hZ e).1 he).1) hC₀ (V := V) (ε := ε) (Ψ := Ψ)
    (fun κ hκ hκA => ?_) (fun κ hκ _ hκU => ?_) fun κ hκ hκA hκU => ?_
  · rw [hsum] at key
    set t := (hc.finite_fundamental hF).toFinset
    have hηR : η ≤ R := by linarith
    have hcell : ∀ (s : ℝ) (γ : S.Γ) {p e : LiftedSpace h}, p ∈ cell e →
        (dist (γ • p) p₀ < s → dist (γ • e) p₀ < s + R) ∧
          (dist (γ • e) p₀ < s → dist (γ • p) p₀ < s + R) := fun s γ p e hp => by
      have h1 := (hD.dist_smul γ p e).trans_lt (hc.dist_lt hp)
      have h2 := dist_triangle (γ • p) (γ • e) p₀
      have h3 := dist_triangle_left (γ • e) p₀ (γ • p)
      exact ⟨fun _ => by linarith, fun _ => by linarith⟩
    have hA₀ : ∑ e ∈ t with e ∈ A, hyperbolicMeasure.real (D '' cell e) ≤ b ρ := by
      refine (hc.sum_measure_le hD hηr hF (fun e he p hp => ?_) (htop ρ (by linarith))).trans_eq
        (hb ρ (by linarith))
      obtain ⟨γ, hγ⟩ := (hA e).1 he
      exact ⟨γ, by linarith [(hcell _ γ hp).2 hγ]⟩
    have hA₁ : b (ρ - 2 * R) ≤ ∑ e ∈ t with e ∈ A, hyperbolicMeasure.real (D '' cell e) := by
      refine (hb _ (by linarith)).symm.trans_le (hc.le_sum_measure hD hηr hF hAΓ fun p hp => ?_)
      obtain ⟨γ, hγ⟩ := hp
      have h1 := hD.le_add_dist p₀ (γ • p)
      rw [hD.smul_eq, dist_comm] at h1
      obtain ⟨e, he⟩ := hc.exists_mem p (by linarith)
      exact ⟨e, (hA e).2 ⟨γ, by linarith [(hcell _ γ he).1 hγ]⟩, he⟩
    have hU₀ : ∑ e ∈ t with e ∈ A, hyperbolicMeasure.real (D '' cell e) +
        ∑ e ∈ t with e ∈ Z, hyperbolicMeasure.real (D '' cell e) ≤ b (ρ + 2 * R) := by
      refine Eq.trans_le ?_ ((hc.sum_measure_le hD hηr hF (B := U) (fun e he p hp => ?_)
        (htop _ hρ)).trans_eq (hb _ hρ))
      · simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases heA : e ∈ A
        · simp [D, hZ, heA, hAU heA]
        · simp [D, hZ, heA]
      · obtain ⟨γ, hγ⟩ := (hU e).1 he
        exact ⟨γ, by linarith [(hcell _ γ hp).2 hγ]⟩
    have hb₀ : b ρ ≤ b (ρ + 2 * R) := by
      have := isFiniteMeasureOnCompacts_hyperbolicMeasure
      exact measureReal_mono (ball_subset_ball (by linarith)) measure_ball_lt_top.ne
    set μA := ∑ e ∈ t with e ∈ A, hyperbolicMeasure.real (D '' cell e)
    set μZ := ∑ e ∈ t with e ∈ Z, hyperbolicMeasure.real (D '' cell e)
    have hbρ : 0 ≤ b ρ := measureReal_nonneg
    have h1 : |(|n| - 2 * c * V)| * b ρ ≤ |s₀ * n * b ρ - 2 * c * V * b ρ| := by
      have h2 := abs_abs_sub_abs_le_abs_sub (s₀ * n) (2 * c * V)
      rw [abs_mul, hs₀a, one_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * c * V)] at h2
      rw [← sub_mul, abs_mul, abs_of_nonneg hbρ]
      exact mul_le_mul_of_nonneg_right h2 hbρ
    have h2 : |s₀ * n * b ρ - 2 * c * V * b ρ| ≤
        |s₀ * n * b ρ - 2 * c * V * μA| + 2 * c * V * (b ρ - μA) := by
      have h3 := abs_sub_le (s₀ * n * b ρ) (2 * c * V * μA) (2 * c * V * b ρ)
      rwa [abs_sub_comm (2 * c * V * μA), ← mul_sub, abs_of_nonneg
        (mul_nonneg (by positivity) (sub_nonneg.2 hA₀))] at h3
    refine (h1.trans (h2.trans (add_le_add_left key _))).trans ?_
    rw [mul_assoc (2 * c), ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h4 := mul_le_mul_of_nonneg_left hA₀ hε
    have h5 := mul_le_mul_of_nonneg_left (show μZ ≤ b (ρ + 2 * R) - b (ρ - 2 * R) by linarith) hC₀
    have h6 := mul_le_mul_of_nonneg_left
      (show b ρ - μA ≤ b (ρ + 2 * R) - b (ρ - 2 * R) by linarith) hV
    change _ ≤ ε * b ρ + (C + V) * (b (ρ + 2 * R) - b (ρ - 2 * R))
    linarith
  · obtain ⟨γ, hγ⟩ := (hA _).1 hκA
    have h1 : Ψ κ = straightVolume fun i => lorentzPoint (D (γ • κ i)) := by
      rw [hΨ κ hκ γ (by linarith)]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
      by_contra h0
      obtain ⟨t, rfl⟩ := exists_straightOther_eq (v := fun i => D (γ • κ i))
        fun h1 => h0 (by rw [h1, Int.cast_zero])
      refine hy (mem_ball.2 ?_)
      have h2 := dist_straightOther_le (fun i => D (γ • κ i)) (fun l => hDκ κ hκ γ l 0) t
      have h3 := hD.dist_map p₀ _ (mem_ball.2 (show dist (γ • κ 0) p₀ < _ by linarith)) _
        (mem_ball_self (hD.pos p₀))
      have h4 := dist_triangle (straightOther (fun i => D (γ • κ i)) t) (D (γ • κ 0)) (D p₀)
      linarith
    have hw : ∀ y : Fin 4 → Canon.UpperHalfSpace3, cellWeight (fun e => D '' cell e) y κ ≠ 0 →
        ∃ g : SL(2, ℂ), ∀ i, dist (g • y i) (D (γ • κ i)) ≤ η := fun y hy => by
      rw [← (hc.isCellFamily hD hηr).cellWeight_smul y γ] at hy
      exact (hc.exists_dist_lt hD hηr hy).imp fun g hg i => (hg i).le
    rw [h1]
    exact ⟨fun h => (hw x h).elim fun g hg => (hnear g _).1 hg,
      fun h => (hw _ h).elim fun g hg => (hnear g _).2 hg⟩
  · obtain ⟨γ, hγ⟩ := (hU _).1 ((hZ _).1 hκU).1
    rw [hΨ κ hκ γ hγ]
    exact (abs_integral_coneSign_le (isConeForm_vertices _) B).trans (hC _ (hDκ κ hκ γ))
  · have h1 : ∀ γ : S.Γ, ρ + R ≤ dist (γ • κ 0) p₀ := fun γ => not_lt.1 fun h1 =>
      hκU ((hZ _).2 ⟨(hU _).2 ⟨γ, h1⟩, hκA⟩)
    simp only [Ψ]
    rw [setIntegral_eq_zero_of_forall_eq_zero (hout κ hκ h1), mul_zero]

end RefinedNotions
