/-
Reading a neck of a curve in the strip, and the energy against the Dirichlet density.
-/
import Canon.Lemmas.FloerAnalysis.CPT.DerivBounds
import Canon.Lemmas.Symplectic.GromovCompactness.Local.Affine
import Canon.Lemmas.Symplectic.GromovCompactness.Local.Energy

/-!
# Necks in the strip

An annulus of a curve about an interior point, or about a point of the edge of the half plane, is
read in the strip by an affine map.  There the energy and the Dirichlet integral bound each other
up to a constant.

## Main definitions

* `Symplectic.GromovCompactness.neckAnnulus c r R`: the closed square less the open one.
* `Symplectic.GromovCompactness.IsNeckCentre S c R`: an admissible centre.

## Main results

* `Symplectic.GromovCompactness.IsCurveSetting.exists_energy_bounds`: the comparison of integrals.
* `Symplectic.GromovCompactness.IsHolomorphicOn.exists_neck_strip`: the reading in the strip.
-/

open Set Filter Metric MeasureTheory FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace Symplectic.GromovCompactness

/-- The points at distance at least `r` and at most `R` from `c`. -/
def neckAnnulus (c : ℝ × ℝ) (r R : ℝ) : Set (ℝ × ℝ) := closedBall c R \ ball c r

/-- Membership of an annulus. -/
theorem mem_neckAnnulus {c z : ℝ × ℝ} {r R : ℝ} :
    z ∈ neckAnnulus c r R ↔ r ≤ dist z c ∧ dist z c ≤ R := by
  simp [neckAnnulus, mem_closedBall, mem_ball, and_comm, not_lt]

/-- The centre of a neck of outer radius `R` on the side `S`: a point of the edge of the half
plane, or a point whose square of that size is inside. -/
def IsNeckCentre (S : Set (ℝ × ℝ)) (c : ℝ × ℝ) (R : ℝ) : Prop :=
  (S = halfPlane ∧ c.1 = 0) ∨ closedBall c R ⊆ interior S

/-- A centre stays one for a smaller radius. -/
theorem IsNeckCentre.mono {S : Set (ℝ × ℝ)} {c : ℝ × ℝ} {R R' : ℝ} (h : IsNeckCentre S c R)
    (hR : R' ≤ R) : IsNeckCentre S c R' :=
  h.imp id (closedBall_subset_closedBall hR).trans

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {L : Set X} {e : X → W} {Ω : X → W →L[ℝ] W →L[ℝ] ℝ}
  {J : Option ℕ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- On a measurable part of the domain the energy and the Dirichlet integral over the interior of
the strip bound each other. -/
theorem IsCurveSetting.exists_energy_bounds (h : IsCurveSetting L e Ω J) :
    ∃ C > 0, ∀ (i : Option ℕ) (D : Set (ℝ × ℝ)) (v : ℝ × ℝ → X),
      IsHolomorphicOn L (J i) (Icc (0 : ℝ) 1 ×ˢ univ) D v → ∀ A ⊆ D, MeasurableSet A →
        ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ A, ENNReal.ofReal (‖fderiv ℝ (e ∘ v) w‖ ^ 2) ≤
            ENNReal.ofReal C * energyOn Ω e (Icc (0 : ℝ) 1 ×ˢ univ) v A ∧
          energyOn Ω e (Icc (0 : ℝ) 1 ×ˢ univ) v A ≤ ENNReal.ofReal C *
            ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ A, ENNReal.ofReal (‖fderiv ℝ (e ∘ v) w‖ ^ 2) := by
  obtain ⟨c, hc, C, hC, hb⟩ := h.exists_density_bounds
  refine ⟨max c⁻¹ C, lt_max_of_lt_left (inv_pos.2 hc), fun i D v hv A hAD hA => ?_⟩
  have hae : ((Ioo (0 : ℝ) 1 ×ˢ univ ∩ A : Set (ℝ × ℝ))) =ᵐ[volume]
      ((Icc (0 : ℝ) 1 ×ˢ univ ∩ A : Set (ℝ × ℝ))) := by
    refine EventuallyEq.inter ?_ Filter.EventuallyEq.rfl
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc Filter.EventuallyEq.rfl
  have hm : MeasurableSet (Ioo (0 : ℝ) 1 ×ˢ univ ∩ A) :=
    (measurableSet_Ioo.prod MeasurableSet.univ).inter hA
  have hint : ∀ w ∈ Ioo (0 : ℝ) 1 ×ˢ univ ∩ A, w ∈ D ∩ interior (Icc (0 : ℝ) 1 ×ˢ univ) :=
    fun w hw => ⟨hAD hw.2, by rw [interior_strip]; exact hw.1⟩
  rw [energyOn, ← setLIntegral_congr hae, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  constructor <;> refine setLIntegral_mono' hm fun w hw => ?_ <;>
    rw [← ENNReal.ofReal_mul (le_max_of_le_right hC)] <;>
    refine ENNReal.ofReal_le_ofReal ?_
  all_goals
    have hS : Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∈ 𝓝 w := mem_interior_iff_mem_nhds.1 (hint w hw).2
    obtain ⟨h1, h2⟩ :=
      hb i _ D v isSideSet_strip hv w ⟨(hint w hw).1, interior_subset (hint w hw).2⟩
    rw [fderivWithin_of_mem_nhds hS] at h1 h2
  · calc ‖fderiv ℝ (e ∘ v) w‖ ^ 2 = c⁻¹ * (c * ‖fderiv ℝ (e ∘ v) w‖ ^ 2) := by
          rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
      _ ≤ max c⁻¹ C * energyDensity Ω e (Icc (0 : ℝ) 1 ×ˢ univ) v w :=
          mul_le_mul (le_max_left _ _) h1 (mul_nonneg hc.le (sq_nonneg _))
            (le_max_of_le_right hC)
  · exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The image of an annulus by a dilation. -/
theorem affineMap_image_neckAnnulus {t p : ℝ × ℝ} {l r R : ℝ} (hl : 0 < l) :
    affineMap t l '' neckAnnulus p r R = neckAnnulus (affineMap t l p) (l * r) (l * R) := by
  refine subset_antisymm ?_ fun z hz => ?_
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_neckAnnulus] at hx ⊢
    rw [dist_affineMap hl.le]
    exact ⟨mul_le_mul_of_nonneg_left hx.1 hl.le, mul_le_mul_of_nonneg_left hx.2 hl.le⟩
  · obtain ⟨x, rfl⟩ : ∃ x, affineMap t l x = z :=
      ⟨l⁻¹ • (z - t), by simp [smul_inv_smul₀ hl.ne']⟩
    refine ⟨x, ?_, rfl⟩
    rw [mem_neckAnnulus, dist_affineMap hl.le] at hz
    exact mem_neckAnnulus.2 ⟨le_of_mul_le_mul_left hz.1 hl, le_of_mul_le_mul_left hz.2 hl⟩

/-- **A neck in the strip.**  A curve on an annulus about an admissible centre is, after an affine
map, a solution on the strip on an annulus of outer radius a quarter about `(0, 0)` or
`(1 / 2, 0)`; products of distance and derivative, and energies, are unchanged. -/
theorem IsHolomorphicOn.exists_neck_strip {i : Option ℕ} {S D : Set (ℝ × ℝ)} {v : ℝ × ℝ → X}
    (hS : IsCurveSide S) (hv : IsHolomorphicOn L (J i) S D v) {c : ℝ × ℝ} {r R : ℝ} (hR : 0 < R)
    (hc : IsNeckCentre S c R) (hA : neckAnnulus c r R ⊆ D) :
    ∃ (p t : ℝ × ℝ) (D' : Set (ℝ × ℝ)),
      (p = (0, 0) ∨ p = (1 / 2, 0)) ∧ affineMap t (4 * R) p = c ∧
      IsHolomorphicOn L (J i) (Icc (0 : ℝ) 1 ×ˢ univ) D' (v ∘ affineMap t (4 * R)) ∧
      IsStripSolution L (∅ : Set X) (fun _ => J i) D' (v ∘ affineMap t (4 * R)) ∧
      neckAnnulus p (r / (4 * R)) (1 / 4) ⊆ D' ∧
      (∀ x ∈ neckAnnulus p (r / (4 * R)) (1 / 4),
        (affineMap t (4 * R) x ∈ S ↔ x ∈ Icc (0 : ℝ) 1 ×ˢ univ) ∧
        (x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) →
          dist (affineMap t (4 * R) x) c * ‖fderivWithin ℝ (e ∘ v) S (affineMap t (4 * R) x)‖ =
            dist x p * ‖fderivWithin ℝ (e ∘ (v ∘ affineMap t (4 * R)))
              (Icc (0 : ℝ) 1 ×ˢ univ) x‖)) ∧
      ∀ a b, r / (4 * R) ≤ a → b ≤ 1 / 4 →
        energyOn Ω e (Icc (0 : ℝ) 1 ×ˢ univ) (v ∘ affineMap t (4 * R)) (neckAnnulus p a b) =
          energyOn Ω e S v (neckAnnulus c (4 * R * a) (4 * R * b)) := by
  classical
  set l := 4 * R with hl
  have hl0 : 0 < l := by positivity
  obtain ⟨p, U, hp, hUo, hUS, hside⟩ : ∃ (p : ℝ × ℝ) (U : Set (ℝ × ℝ)),
      (p = (0, 0) ∨ p = (1 / 2, 0)) ∧ IsOpen U ∧ closedBall c R ⊆ U ∧
      ∀ x ∈ ball p (1 / 2), affineMap (c - l • p) l x ∈ U →
        (affineMap (c - l • p) l x ∈ S ↔ x ∈ Icc (0 : ℝ) 1 ×ˢ univ) := by
    rcases hc with ⟨rfl, hc0⟩ | hc
    · refine ⟨(0, 0), univ, Or.inl rfl, isOpen_univ, subset_univ _, fun x hx _ => ?_⟩
      rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero, abs_lt] at hx
      simp only [affineMap_apply, halfPlane, mem_prod, mem_Ici, mem_univ, and_true, mem_Icc,
        Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul, hc0, mul_zero, sub_zero, zero_add]
      exact ⟨fun h => ⟨nonneg_of_mul_nonneg_right (by linarith) hl0, by linarith⟩,
        fun h => mul_nonneg hl0.le h.1⟩
    · refine ⟨(1 / 2, 0), interior S, Or.inr rfl, isOpen_interior, hc, fun x hx hxU => ?_⟩
      rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt] at hx
      exact iff_of_true (interior_subset hxU)
        ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, mem_univ _⟩
  set t := c - l • p with ht
  have htp : affineMap t l p = c := by simp [ht]
  set D' := affineMap t l ⁻¹' (D ∩ U) ∩ ball p (1 / 2) with hD'
  have hD'o : IsOpen D' :=
    ((hv.isOpen.inter hUo).preimage (contDiff_affineMap (n := 0)).continuous).inter isOpen_ball
  have hsides : ∀ x ∈ D', affineMap t l x ∈ S ↔ x ∈ Icc (0 : ℝ) 1 ×ˢ univ := fun x hx =>
    hside x hx.2 hx.1.2
  have hv' := hv.comp_affine hl0.ne' hD'o (fun x hx => hx.1.1) hsides
  have hone : ∀ s : ℝ, ((1 : ℝ), s) ∉ D' := fun s hs => by
    have h := hs.2
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt] at h
    rcases hp with rfl | rfl <;> linarith [h.1.2]
  have hann : neckAnnulus p (r / l) (1 / 4) ⊆ D' := fun x hx => by
    rw [mem_neckAnnulus] at hx
    have hd : dist (affineMap t l x) c = l * dist x p := by rw [← htp, dist_affineMap hl0.le]
    have h1 : dist (affineMap t l x) c ≤ R := by rw [hd]; nlinarith
    have h2 : r ≤ dist (affineMap t l x) c := by
      rw [hd, mul_comm]
      exact (div_le_iff₀ hl0).1 hx.1
    exact ⟨⟨hA (mem_neckAnnulus.2 ⟨h2, h1⟩), hUS (mem_closedBall.2 h1)⟩,
      mem_ball.2 (hx.2.trans_lt (by norm_num))⟩
  refine ⟨p, t, D', hp, htp, hv', hv'.isStripSolution hone, hann,
    fun x hx => ⟨hsides x (hann hx), fun hxS => ?_⟩, fun a b ha hb => ?_⟩
  · have hd : dist (affineMap t l x) c = l * dist x p := by rw [← htp, dist_affineMap hl0.le]
    have hSu : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
      (uniqueDiffOn_Icc one_pos).prod uniqueDiffOn_univ
    have hD : fderivWithin ℝ (e ∘ (v ∘ affineMap t l)) (Icc (0 : ℝ) 1 ×ˢ univ) x =
        l • fderivWithin ℝ (e ∘ v) S (affineMap t l x) :=
      ContinuousLinearMap.ext fun y => by
        rw [← Function.comp_assoc, fderivWithin_comp_affine hl0.ne' hD'o hsides hS.isSideSet.uniqueDiffOn hSu
          (e ∘ v) (hann hx) hxS y]
        rfl
    rw [hD, norm_smul, Real.norm_eq_abs, abs_of_pos hl0, hd]
    ring
  · rw [← htp, ← affineMap_image_neckAnnulus hl0]
    exact energyOn_comp_affine hl0 hD'o hsides hS.isSideSet.uniqueDiffOn
      ((uniqueDiffOn_Icc one_pos).prod uniqueDiffOn_univ)
      (measurableSet_Icc.prod MeasurableSet.univ)
      (measurableSet_closedBall.diff measurableSet_ball)
      (fun x hx => hann (by
        rw [mem_neckAnnulus] at hx ⊢
        exact ⟨ha.trans hx.1, hx.2.trans hb⟩))

end Symplectic.GromovCompactness
