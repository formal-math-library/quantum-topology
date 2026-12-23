/-
The centres and scales at which a bubble is seen.
-/
import Canon.Lemmas.Symplectic.GromovCompactness.EnergyMeasure
import Canon.Lemmas.Symplectic.GromovCompactness.Local.Affine
import Canon.Lemmas.Symplectic.GromovCompactness.Rescaling

/-!
# The scale of a bubble

A side is carried to itself by `ζ ↦ c + r • ζ`, `r > 0`, for the centres `c` of the plane, or on
the edge of the half plane.  Such centres and radii chosen by concentration turn a sequence with
one point of concentration into curves on larger and larger squares, whose energy on squares is
the rescaled energy measure.

## Main definition

* `Symplectic.GromovCompactness.scalingCentres S`: the admissible centres.

## Main results

* `Symplectic.GromovCompactness.IsBubbleSeq.exists_isConcentrationScale`: centres and scales.
* `Symplectic.GromovCompactness.eventually_affine_mem_ball`: the squares seen grow without bound.
* `Symplectic.GromovCompactness.eventually_rescale_energyMeasure_eq`: energies of squares seen.
* `Symplectic.GromovCompactness.HasMassAt.hasLimitMass_rescale`: concentrated energy seen.
-/

open Set Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace Symplectic.GromovCompactness

/-- The centres `c` about which positive rescalings carry the side `S` to itself. -/
def scalingCentres (S : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {c | ∀ r > 0, ∀ ζ, affineMap c r ζ ∈ S ↔ ζ ∈ S}

/-- Every point is a centre of the plane. -/
theorem scalingCentres_univ : scalingCentres univ = univ :=
  eq_univ_of_forall fun c r _ ζ => by simp

/-- The centres of the half plane are the points of its edge. -/
theorem scalingCentres_halfPlane : scalingCentres halfPlane = {c | c.1 = 0} := by
  ext c
  constructor
  · intro h
    have h0 : c ∈ halfPlane := by
      simpa [affineMap] using (h 1 one_pos 0).2 (by simp [halfPlane])
    by_contra hne
    have hpos : 0 < c.1 := lt_of_le_of_ne (by simpa [halfPlane] using h0) (Ne.symm hne)
    have h1 := (h (c.1 / 2) (half_pos hpos) ((-1 : ℝ), (0 : ℝ))).1 (by
      simp [affineMap, halfPlane]; linarith)
    simp [halfPlane] at h1
    linarith
  · intro (h : c.1 = 0) r hr ζ
    simp [affineMap, halfPlane, h, hr]

variable {S : Set (ℝ × ℝ)}

/-- The centres form a closed set. -/
theorem IsCurveSide.isClosed_scalingCentres (hS : IsCurveSide S) :
    IsClosed (scalingCentres S) := by
  rcases hS with rfl | rfl
  · rw [scalingCentres_univ]; exact isClosed_univ
  · rw [scalingCentres_halfPlane]; exact isClosed_eq continuous_fst continuous_const

/-- The origin is a centre. -/
theorem IsCurveSide.zero_mem_scalingCentres (hS : IsCurveSide S) : 0 ∈ scalingCentres S := by
  rcases hS with rfl | rfl
  · simp [scalingCentres_univ]
  · simp [scalingCentres_halfPlane]

/-- A centre seen from a centre is a centre. -/
theorem IsCurveSide.affineMap_mem_scalingCentres (hS : IsCurveSide S) {c a : ℝ × ℝ}
    (hc : c ∈ scalingCentres S) (ha : a ∈ scalingCentres S) (r : ℝ) :
    affineMap c r a ∈ scalingCentres S := by
  rcases hS with rfl | rfl
  · simp [scalingCentres_univ]
  · simp only [scalingCentres_halfPlane, mem_ofPred_eq] at hc ha ⊢
    simp [affineMap, hc, ha]

/-- A point of a side that is no centre is an interior point. -/
theorem IsCurveSide.mem_interior_of_notMem (hS : IsCurveSide S) {a : ℝ × ℝ} (ha : a ∈ S)
    (ha' : a ∉ scalingCentres S) : a ∈ interior S := by
  rcases hS with rfl | rfl
  · simp
  · rw [scalingCentres_halfPlane] at ha'
    rw [halfPlane, interior_prod_eq, interior_Ici, interior_univ]
    exact ⟨lt_of_le_of_ne ha.1 (Ne.symm ha'), mem_univ _⟩

/-- The sides have unique derivatives. -/
theorem IsCurveSide.uniqueDiffOn (hS : IsCurveSide S) : UniqueDiffOn ℝ S := by
  rcases hS with rfl | rfl
  · exact uniqueDiffOn_univ
  · exact (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ

/-- The sides are closed. -/
theorem IsCurveSide.isClosed (hS : IsCurveSide S) : IsClosed S := by
  rcases hS with rfl | rfl
  · exact isClosed_univ
  · exact isClosed_Ici.prod isClosed_univ

/-- The squares seen at centres tending to the origin and scales tending to zero eventually lie in
any fixed square about the origin. -/
theorem eventually_affine_mem_ball {p : ℕ → ℝ × ℝ} {δ : ℕ → ℝ} (hp : Tendsto p atTop (𝓝 0))
    (hδ : Tendsto δ atTop (𝓝 0)) {ρ : ℝ} (hρ : 0 < ρ) (a : ℝ × ℝ) (R : ℝ) :
    ∀ᶠ n in atTop, MapsTo (affineMap (p n) (δ n)) (closedBall a R) (ball 0 ρ) := by
  have h : Tendsto (fun n => ‖p n‖ + |δ n| * (‖a‖ + R)) atTop (𝓝 0) := by
    simpa using hp.norm.add (hδ.abs.mul_const (‖a‖ + R))
  filter_upwards [h.eventually_lt_const hρ] with n hn x hx
  rw [mem_ball_zero_iff, affineMap]
  refine lt_of_le_of_lt ?_ hn
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  have hxR : ‖x‖ ≤ ‖a‖ + R := by
    have h1 := mem_closedBall_iff_norm.1 hx
    have h2 : ‖x‖ - ‖a‖ ≤ ‖x - a‖ := norm_sub_norm_le x a
    linarith
  gcongr

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {L : Set X} {e : X → W} {Ω : X → W →L[ℝ] W →L[ℝ] ℝ}

omit [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X] in
/-- **The energy of a square seen at a centre and scale** is the rescaled energy measure of it. -/
theorem eventually_rescale_energyMeasure_eq (hS : IsCurveSide S) {v : ℕ → ℝ × ℝ → X}
    {p : ℕ → ℝ × ℝ} {δ : ℕ → ℝ} (hpC : ∀ n, p n ∈ scalingCentres S) (hδ0 : ∀ n, 0 < δ n)
    (hp : Tendsto p atTop (𝓝 0)) (hδ : Tendsto δ atTop (𝓝 0)) {ρ : ℝ} (hρ : 0 < ρ) (a : ℝ × ℝ)
    (R : ℝ) :
    ∀ᶠ n in atTop, ∀ A ⊆ closedBall a R, MeasurableSet A →
      rescale (p n) (δ n) (energyMeasure Ω e S (ball 0 ρ) (v n)) A =
        energyOn Ω e S (v n ∘ affineMap (p n) (δ n)) A := by
  filter_upwards [eventually_affine_mem_ball hp hδ hρ a R] with n hn A hA hAm
  have hpre : (fun x => (δ n)⁻¹ • (x - p n)) ⁻¹' A = affineMap (p n) (δ n) '' A := by
    ext x
    refine ⟨fun hx => ⟨_, hx, by simp [smul_smul, mul_inv_cancel₀ (hδ0 n).ne']⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩
    simpa [smul_smul, inv_mul_cancel₀ (hδ0 n).ne'] using hy
  have hm : Measurable fun x : ℝ × ℝ => (δ n)⁻¹ • (x - p n) := by fun_prop
  rw [rescale, Measure.map_apply hm hAm,
    energyMeasure_apply_of_subset (v n) (hm hAm) (by rw [hpre]; exact (hn.mono_left hA).image_subset),
    hpre, energyOn_comp_affine (hδ0 n) isOpen_univ (fun ζ _ => hpC n (δ n) (hδ0 n) ζ)
      hS.uniqueDiffOn hS.uniqueDiffOn hS.isClosed.measurableSet hAm (subset_univ A)]

omit [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X] in
/-- Concentrated energy seen at centres and scales is a limit mass of the rescaled measures. -/
theorem HasMassAt.hasLimitMass_rescale (hS : IsCurveSide S) {v : ℕ → ℝ × ℝ → X}
    {p : ℕ → ℝ × ℝ} {δ : ℕ → ℝ} (hpC : ∀ n, p n ∈ scalingCentres S) (hδ0 : ∀ n, 0 < δ n)
    (hp : Tendsto p atTop (𝓝 0)) (hδ : Tendsto δ atTop (𝓝 0)) {ρ : ℝ} (hρ : 0 < ρ) {a : ℝ × ℝ}
    {m : ℝ} (h : HasMassAt Ω e S (fun n => v n ∘ affineMap (p n) (δ n)) a m) :
    HasLimitMass (fun n => rescale (p n) (δ n) (energyMeasure Ω e S (ball 0 ρ) (v n))) a m :=
  fun η hη => by
    obtain ⟨ε₀, hε₀, hm⟩ := h (η / 2) (half_pos hη)
    refine ⟨ε₀, hε₀, fun ε hε => ?_⟩
    filter_upwards [hm ε hε, eventually_rescale_energyMeasure_eq (Ω := Ω) (e := e) (v := v) hS hpC
      hδ0 hp hδ hρ a ε] with n hn heq
    rw [measureReal_def, heq _ Subset.rfl measurableSet_closedBall]
    linarith

variable [IsManifold 𝓘(ℝ, E) ∞ X]
  {J : Option ℕ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {ρ : ℝ}
  {v : ℕ → ℝ × ℝ → X} {w : ℝ × ℝ → X} {m : ℝ}

/-- The energy measures of a sequence with one point of concentration are finite. -/
theorem IsBubbleSeq.isFiniteMeasure (h : IsBubbleSeq L e Ω J S ρ v w m) (n : ℕ) :
    IsFiniteMeasure (energyMeasure Ω e S (ball 0 ρ) (v n)) :=
  isFiniteMeasure_energyMeasure _ (h.finite n)

/-- **Centres and scales of a bubble**: the chosen squares hold all but the amount `κ`. -/
theorem IsBubbleSeq.exists_isConcentrationScale (h : IsBubbleSeq L e Ω J S ρ v w m) {κ : ℝ}
    (hκ : 0 < κ) (hκm : κ < m) :
    ∃ p δ, IsConcentrationScale (fun n => energyMeasure Ω e S (ball 0 ρ) (v n)) (scalingCentres S)
      0 m (m - κ) p δ := by
  have := h.isFiniteMeasure
  exact (h.mass.hasLimitMass (ball_mem_nhds 0 h.pos)).exists_isConcentrationScale
    (fun n => energyMeasure_sphere (v n)) h.side.isClosed_scalingCentres
    h.side.zero_mem_scalingCentres (by linarith) (by linarith)

/-- The curves seen at centres and scales are holomorphic on the squares that fit. -/
theorem IsBubbleSeq.isHolomorphicOn_comp_affine (h : IsBubbleSeq L e Ω J S ρ v w m) (n : ℕ)
    {c : ℝ × ℝ} (hc : c ∈ scalingCentres S) {r : ℝ} (hr : 0 < r) :
    IsHolomorphicOn L (J (some n)) S (affineMap c r ⁻¹' ball 0 ρ) (v n ∘ affineMap c r) :=
  (h.holomorphic n).comp_affine hr.ne'
    (isOpen_ball.preimage (contDiff_affineMap (n := 0)).continuous) (mapsTo_preimage _ _)
    fun ζ _ => hc r hr ζ

end Symplectic.GromovCompactness
