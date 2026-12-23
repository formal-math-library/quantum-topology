/-
Lemmas only: the domain of a disc in a lens.
-/
import Canon.Lemmas.FloerAnalysis.CLS.MovingPointDisk
import Canon.Lemmas.RefinedNotions.OpenBookClass.LensDisc
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.InjectiveDeriv

/-!
# The domain of a disc in a lens

A disc of the symmetric product that moves one point through a lens, once through each point of it,
and keeps the others, passes over a point of the surface as often as the lens does.

## Main results

* `RefinedNotions.OpenBookClass.IsLensDisc.hasMultiplicity`
-/

open Set Metric Function FloerAnalysis.Surgery HeegaardFloer Manifold3 Filter
open scoped Manifold Real Topology

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {F : WindingFrame S d}
  {n : ℕ}

/-- The lens has finitely many points over a point of the surface. -/
theorem finite_lensRegion {L : ℝ} (hL : L ≤ F.s₀) (p : S) :
    {q ∈ lensRegion F n L | F.band F.μ q = p}.Finite := by
  rcases eq_empty_or_nonempty {q ∈ lensRegion F n L | F.band F.μ q = p} with h0 | ⟨q₀, hq₀, hp⟩
  · rw [h0]
    exact finite_empty
  have hb : ∀ q ∈ lensRegion F n L, F.s₀ - n * (2 * π) < q.1 ∧ q.1 < F.s₀ := fun q hq => by
    have h1 := (bumpTurns_mem n q.2).2
    have h2 := hq.2.1
    rw [bumpShift] at h2
    exact ⟨by nlinarith [Real.two_pi_pos], hq.2.2.trans_le hL⟩
  refine ((finite_Icc (-(n : ℤ)) n).image fun k : ℤ => (q₀.1 + k * (2 * π), q₀.2)).subset ?_
  rintro q ⟨hq, hqp⟩
  obtain ⟨h1, k, hk⟩ := (F.isBand F.μ).injective q q₀ hq.1 hq₀.1 (hqp.trans hp.symm)
  refine ⟨k, ?_, Prod.ext (by linarith) h1.symm⟩
  obtain ⟨h2, h3⟩ := hb q hq
  obtain ⟨h4, h5⟩ := hb q₀ hq₀
  have h6 : (k : ℝ) < n := lt_of_mul_lt_mul_right (by linarith) Real.two_pi_pos.le
  have h7 : (-n : ℝ) < k := lt_of_mul_lt_mul_right (by linarith) Real.two_pi_pos.le
  exact ⟨by exact_mod_cast h7.le, by exact_mod_cast h6.le⟩

variable [RiemannSurface S]

/-- A disc that is holomorphic and injective in the band passes each point positively. -/
theorem hasFDerivAt_band {w : ℂ → ℝ × ℝ} {v : ℝ} (hw : IsLensDisc F n v w)
    (hwi : InjOn w (ball 0 1)) {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) :
    ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt
      (fun z => chartAt ℂ (F.band F.μ (w z₀)) (F.band F.μ (w z))) L z₀ ∧ 0 < L.det := by
  set r : ℂ → S := fun z => F.band F.μ (w z)
  set c := chartAt ℂ (r z₀)
  have hr : ContinuousOn r (ball 0 1) := fun z hz =>
    (hw.mdifferentiableAt z hz).continuousAt.continuousWithinAt
  have hwc : ContinuousOn w (ball 0 1) := hw.continuousOn.mono ball_subset_closedBall
  set U : Set ℂ := (ball 0 1 ∩ r ⁻¹' c.source) ∩ (ball 0 1 ∩ w ⁻¹' {q | |q.1 - (w z₀).1| < π})
  have hU : IsOpen U := (hr.isOpen_inter_preimage isOpen_ball c.open_source).inter
    (hwc.isOpen_inter_preimage isOpen_ball
      (isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const))
  have hd : ∀ z ∈ U, DifferentiableAt ℂ (fun z => c (r z)) z := fun z hz =>
    ((mdifferentiableAt_atlas (I := 𝓘(ℂ)) (chart_mem_atlas ℂ _) hz.1.2).comp z
      (hw.mdifferentiableAt z hz.1.1)).differentiableAt
  have hi : InjOn (fun z => c (r z)) U := fun z hz z' hz' h => by
    refine hwi hz.1.1 hz'.1.1 ((F.isBand F.μ).eq_of_abs_lt (hw.mapsTo hz.1.1).1
      (hw.mapsTo hz'.1.1).1 (c.injOn hz.1.2 hz'.1.2 h) ?_)
    obtain ⟨h1, h2⟩ := abs_lt.1 (show |(w z).1 - (w z₀).1| < π from hz.2.2)
    obtain ⟨h3, h4⟩ := abs_lt.1 (show |(w z').1 - (w z₀).1| < π from hz'.2.2)
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  have hz : z₀ ∈ U := ⟨⟨hz₀, mem_chart_source ℂ _⟩, hz₀, by simp [Real.pi_pos]⟩
  have h0 := StableMappingClass.Moduli.deriv_ne_zero_of_injOn hU
    (fun z hz => (hd z hz).differentiableWithinAt) hi hz
  refine ⟨_, (hd z₀ hz).hasDerivAt.hasFDerivAt.restrictScalars ℝ, ?_⟩
  rw [show (ContinuousLinearMap.toSpanSingleton ℂ (deriv (fun z => c (r z)) z₀)).restrictScalars ℝ =
    deriv (fun z => c (r z)) z₀ • ContinuousLinearMap.id ℝ ℂ from
      ContinuousLinearMap.ext fun x => mul_comm _ _, ModelDisk.clm_det_smul]
  rw [show (ContinuousLinearMap.id ℝ ℂ).det = 1 from LinearMap.det_id, mul_one]
  exact Complex.normSq_pos.2 h0

/-- **The domain of a lens disc.**  The disc moves one point through the lens, once through each
point of it. -/
theorem IsLensDisc.hasMultiplicity {σ : Fin d → Circle}
    (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ) {k : ℕ} (hk : k < n) {w : ℂ → ℝ × ℝ}
    (hw : IsLensDisc F n (F.turnsAt (σ F.μ) k) w)
    (hwi : BijOn w (ball 0 1) (lensRegion F n (F.s₀ - 2 * π * F.turnsAt (σ F.μ) k)))
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : ∀ z, u z = SymmetricProductSpace.mk
      (update (fun j => F.wound (bumpShift n) j (σ j)) F.μ (F.band F.μ (w z))))
    {p : S} (hp : p ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n))) :
    HasMultiplicity SymmetricProductSpace.mk p u
      (lensMultiplicity F n (F.s₀ - 2 * π * F.turnsAt (σ F.μ) k) p) := by
  classical
  obtain ⟨e, he⟩ := hσ
  set v := F.turnsAt (σ F.μ) k with hv
  have hvn : v ∈ Ioo (0 : ℝ) n := F.turnsAt_mem_Ioo (he F.μ) hk
  set P : Fin d → S := fun j => F.wound (bumpShift n) j (σ j) with hP
  have heq : ∀ z ∈ closedBall (0 : ℂ) 1, SymmetricProductSpace.mk
      (update P F.μ (F.band F.μ (w z))) = diskExtension u z := fun z hz => by
    rw [diskExtension, dif_pos hz, hu ⟨z, hz⟩]
  have hne : ∀ j, P j ≠ p := fun j h => hp (Or.inr (mem_iUnion.2 ⟨j, σ j, h⟩))
  -- the boundary of the disc is on the circles
  have hbd : ∀ z ∈ sphere (0 : ℂ) 1, F.band F.μ (w z) ≠ p := fun z hz h => by
    have hm := hw.mem hvn (sphere_subset_closedBall hz)
    have h1 : |(w z).2| < 1 := abs_lt.2 ⟨by linarith [hm.1.1, (fallHeight_spec hvn).1.1],
      by linarith [hm.1.2, (returnHeight_spec hvn).1.2]⟩
    rcases le_total 0 z.re with h0 | h0
    · refine hp (Or.inl (mem_iUnion.2 ⟨e F.μ, h ▸ ?_⟩))
      rw [(F.isRadial F.μ).mem_iff _ _ h1, hw.right z hz h0, hv, F.sub_turnsAt]
      have := (F.level_add_mul (-k)).2 (F.core_self_mem_iff.1 (he F.μ))
      push_cast at this
      simpa [sub_eq_add_neg] using this
    · refine hp (Or.inr (h ▸ (F.band_mem_wound_iff (isShift_bumpShift n) h1).2 ⟨0, ?_⟩))
      rw [hw.left z hz h0]
      simp
  set L := F.s₀ - 2 * π * v with hL
  have hL0 : L ≤ F.s₀ := by nlinarith [Real.pi_pos, hvn.1]
  set A : Set (ℝ × ℝ) := {q ∈ lensRegion F n L | F.band F.μ q = p} with hA
  set Z : Set ℂ := {z ∈ ball (0 : ℂ) 1 | F.band F.μ (w z) = p} with hZ
  have hZA : w '' Z = A := by
    refine Subset.antisymm ?_ fun q hq => ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨hwi.mapsTo hz.1, hz.2⟩
    · obtain ⟨z, hz, rfl⟩ := hwi.surjOn hq.1
      exact ⟨z, ⟨hz, hq.2⟩, rfl⟩
  have hZi : InjOn w Z := hwi.injOn.mono fun z hz => hz.1
  have hZf : Z.Finite := .of_finite_image (hZA ▸ finite_lensRegion hL0 p) hZi
  refine ⟨hZf.toFinset, fun _ => 1, fun z hz => ?_, fun z hz => ?_, ?_⟩
  · rw [FloerAnalysis.MovingPoint.exists_apply_eq_iff (ψ := fun z => F.band F.μ (w z)) (h := id)
      heq hz, hZf.mem_toFinset]
    refine ⟨fun ⟨j, hj⟩ => ?_, fun h => ⟨F.μ, (update_self ..).trans h.2⟩⟩
    have hjμ : j = F.μ := by
      by_contra hjμ
      exact hne j (by simpa [hjμ] using hj)
    subst hjμ
    rw [update_self] at hj
    exact ⟨lt_of_le_of_ne hz fun h => hbd z h hj, hj⟩
  · obtain ⟨hz1, hz2⟩ := hZf.mem_toFinset.1 hz
    obtain ⟨L, hL, hdet⟩ := hasFDerivAt_band hw hwi.injOn hz1
    refine ⟨mem_ball_zero_iff.1 hz1, fun Q hQ => ?_, fun z => F.band F.μ (w z), L, hz2,
      (hw.mdifferentiableAt z hz1).continuousAt, ?_, hz2 ▸ hL, Or.inl rfl, by simpa using hdet⟩
    · obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1
        ((heq z (ball_subset_closedBall hz1)).trans hQ.symm)
      refine ⟨τ.symm F.μ, by simp [hτ, hz2], fun j hj => ?_⟩
      rw [hτ, comp_apply] at hj
      by_contra hjne
      have hj' : τ j ≠ F.μ := fun h => hjne (by simp [← h])
      exact hne _ (by simpa [hj'] using hj)
    · filter_upwards [isOpen_ball.mem_nhds hz1] with z' hz'
      exact ⟨_, heq z' (ball_subset_closedBall hz'), F.μ, update_self _ _ _⟩
  · rw [lensMultiplicity, ← hA, ← hZA, hZi.ncard_image, ncard_eq_toFinset_card _ hZf]
    simp

end RefinedNotions.OpenBookClass

end
