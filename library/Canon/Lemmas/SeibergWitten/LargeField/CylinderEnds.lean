/-
The ends of trajectories of the Seiberg-Witten equations with a large perturbation.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.OrbitCylinders
import Canon.Lemmas.SeibergWitten.LargeField.ThickEnergy
import Canon.Lemmas.SeibergWitten.LargeField.TubeDiscs

/-!
# The ends of trajectories are cylinders

Consider a sequence of trajectories with perturbations that tend to infinity. If the zeros of the
spinors lie at late times near closed orbits, with multiplicities, then they are near these times
thick curves that tend to the cylinders over these orbits, with these multiplicities. The same holds
at early times.

## Main result

* `SeibergWitten.LargeField.exists_forall_tendstoCurve`
-/

open Complex EmbeddedContact Filter Manifold Manifold3 MeasureTheory Metric Set Topology
open FurtherProofs.MonopoleKnot SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.LargeField

/-- **One threshold for countably many conditions** on large times. -/
private theorem exists_threshold {P : ℕ → ℕ → ℝ → Prop}
    (h : ∀ k, ∀ᶠ n in atTop, ∀ᶠ s in atTop, P k n s) :
    ∃ b : ℕ → ℝ, ∀ k, ∀ᶠ n in atTop, ∀ s, b n - n ≤ s → P k n s := by
  have h1 (k n : ℕ) : ∃ S : ℝ, (∀ᶠ s in atTop, P k n s) → ∀ s, S ≤ s → P k n s := by
    by_cases h1 : ∀ᶠ s in atTop, P k n s
    · exact (eventually_atTop.1 h1).imp fun S hS _ => hS
    · exact ⟨0, fun h2 => (h1 h2).elim⟩
  choose S hS using h1
  refine ⟨fun n => n + ∑ k ∈ Finset.range (n + 1), |S k n|, fun k => ?_⟩
  filter_upwards [h k, eventually_ge_atTop k] with n h2 h3 s hs
  rw [add_sub_cancel_left] at hs
  refine hS k n h2 s (((le_abs_self _).trans ?_).trans hs)
  exact Finset.single_le_sum (f := fun k => |S k n|) (fun k _ => abs_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le h3))

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)
  [MeasurableSpace Y] [BorelSpace Y] {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
  {z : ℕ → ℝ → MonopoleFloer.Field Y} (hz : ∀ n, IsPath he u v b (r n) (z n))
  (hB : ∀ n, ∃ B, ∀ t y, ‖(z n t).2 y‖ ≤ B ∧
    gradientNorm he u (fun t => (z n t).1) (fun t => (z n t).2) t y ≤ B)
  {D : ℝ} (hD : ∀ n s, ∫ t in s..(s + 1), ∫ y,
    (‖imQ fun k => deriv (fun s => (z n s).1 y k) t‖ ^ 2 +
      r n * ‖deriv (fun s => (z n s).2 y) t‖ ^ 2) ∂frameVolume e ≤ D * r n)
  {τ : ℕ → ℝ × Y → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ}
  (hτ : ∀ n, IsWindingForm he u v (z n) (τ n))
  {c : ℕ → (ℂ → ℝ × Y) → ℤ} (hc : ∀ n, IsDiscCount (smallSet he u v (z n)) (c n) ∧
    IsCountingForm (smallSet he u v (z n)) (c n) (τ n))
  {ι : Type*} [Fintype ι] {T : ι → LinearTube e} (hT : ∀ i, (T i).IsAdapted he u v b)
  (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
  (hb0 : ∀ y, FrameHodge.codifferential he (fun k x => b x k) y = 0)

include hdir hn hb hr hz hB hD hτ hc hT hd hb0 in
/-- **The ends of trajectories** are cylinders over closed orbits. -/
theorem exists_forall_tendstoCurve (hα : IsReebFrame o he α v) (σ : ℤˣ) {p : ι → ℕ} {Λ : ℝ}
    (hp : ∀ δ : ℝ, 0 < δ → (∀ i, δ < (T i).radius) → ∀ᶠ n in atTop, ∀ᶠ s : ℝ in atTop,
      IsNearOrbits T p δ (alphaPath he u v (z n) ((σ : ℤ) * s)) ∧
        |∫ y, (fun k => α y fun _ => e k y) ⬝ᵥ
          MonopoleFloer.starCurvature he u (z n ((σ : ℤ) * s)).1 y ∂frameVolume e| ≤ Λ) :
    ∃ q : Set Y →₀ ℕ, IsOrbitSet α q ∧ (∀ i, q (T i).orbit = p i) ∧
      (∀ C ∈ q.support, ∃ i, C = (T i).orbit) ∧
      ∃ b₀ : ℕ → ℝ, ∀ b : ℕ → ℝ, (∀ n, b₀ n ≤ (σ : ℤ) * b n) →
        (∀ x, IsThickFormAt (leftMul he v) (fun n => smallSet he u v (z n)) τ b x) ∧
          TendstoCurve α (leftMul he v) univ (fun n => smallSet he u v (z n)) c b
            (cylinderWeight q) := by
  obtain ⟨ϕ, hϕ⟩ := Reeb.exists_isReebFlow hα.isContactForm
  -- a radius for all tubes
  obtain ⟨δ, hδ, hδ0⟩ : ∃ δ : ℝ, (∀ i, δ < (T i).radius) ∧ 0 < δ :=
    ((eventually_all.2 fun i => eventually_nhdsWithin_of_eventually_nhds
      (Iio_mem_nhds (T i).radius_pos)).and
        (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  -- the orbit set
  have hcore (i : ι) : range (fun t => T i (t, 0)) = (T i).orbit := by
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨(t, 0), rfl, rfl⟩
    · rintro ⟨⟨t, w⟩, hw, rfl⟩
      exact ⟨t, congrArg (fun w => T i (t, w)) hw.symm⟩
  have horb (i : ι) : (T i).orbit ∈ reebOrbits α :=
    ⟨_, _, LinearTube.isReebOrbit hα (hT i).field_eq, hcore i⟩
  have h0 (i : ι) : ‖((0, 0) : ℝ × ℂ).2‖ < (T i).radius := by simpa using (T i).radius_pos
  have hinj : Function.Injective fun i => (T i).orbit :=
    fun i j (hij : (T i).orbit = (T j).orbit) =>
      (LinearTube.eq_of_mem_orbit hd (h0 i) (hij ▸ ⟨(0, 0), rfl, rfl⟩)).1
  let q : Set Y →₀ ℕ := Finsupp.embDomain ⟨_, hinj⟩ (Finsupp.equivFunOnFinite.symm p)
  have hqp (i : ι) : q (T i).orbit = p i := Finsupp.embDomain_apply_self ⟨_, hinj⟩ _ i
  have hqs (C : Set Y) (hC : C ∈ q.support) : ∃ i, C = (T i).orbit := by
    rw [Finsupp.support_embDomain, Finset.mem_map] at hC
    obtain ⟨i, -, hi⟩ := hC
    exact ⟨i, hi.symm⟩
  obtain ⟨b₀, hb₀⟩ := exists_threshold fun k : ℕ => hp (δ / (k + 1)) (by positivity) fun i =>
    (div_le_self hδ0.le (by linarith [k.cast_nonneg (α := ℝ)])).trans_lt (hδ i)
  refine ⟨q, fun C hC => ?_, hqp, hqs, b₀, fun b hb₁ => ?_⟩
  · obtain ⟨i, rfl⟩ := hqs C hC
    exact horb i
  -- the slices near the times `b n`
  have hnear (k : ℕ) (R : ℝ) : ∀ᶠ n in atTop, ∀ t ∈ Icc (b n - R) (b n + R),
      IsNearOrbits T p (δ / (k + 1)) (alphaPath he u v (z n) t) ∧
        |∫ y, (fun k => α y fun _ => e k y) ⬝ᵥ
          MonopoleFloer.starCurvature he u (z n t).1 y ∂frameVolume e| ≤ Λ := by
    filter_upwards [hb₀ k, tendsto_natCast_atTop_atTop.eventually_ge_atTop R] with n h1 h2 t ht
    have hσ : ((σ : ℤ) : ℝ) = 1 ∨ ((σ : ℤ) : ℝ) = -1 := by
      rcases Int.units_eq_one_or σ with h | h <;> simp [h]
    have h3 := h1 ((σ : ℤ) * t) (by rcases hσ with h | h <;> nlinarith [hb₁ n, ht.1, ht.2])
    rwa [← mul_assoc, show ((σ : ℤ) : ℝ) * (σ : ℤ) = 1 by rcases hσ with h | h <;> simp [h],
      one_mul] at h3
  have hthick := isThickFormAt_of_forall_abs_le hdir hn hb hb0 hr hz hB hD hτ hα (a := b) (Λ := Λ)
    ((hnear 0 1).mono fun n h t ht => (h t ⟨by linarith [ht.1], ht.2⟩).2)
  refine ⟨hthick, tendstoCurve_cylinders hα.isContactForm (isTamedStructure_leftMul hα) hϕ
    (fun n => (hc n).1) (fun x => (hthick x).isThickAt fun n => (hc n).2)
    (finite_range fun i => (T i).orbit) (range_subset_iff.2 horb) (fun C hC => ?_)
    (fun K hK hKS => ?_) ?_⟩
  · obtain ⟨i, rfl⟩ := hqs C hC
    exact mem_range_self i
  · obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn (f := Prod.fst) continuous_fst.continuousOn
    have h1 : ∀ᶠ δ' : ℝ in 𝓝[>] 0, ∀ i, ∀ y ∈ Prod.snd '' K, y ∉ (T i).image δ' :=
      eventually_all.2 fun i => (T i).eventually_forall_notMem_image (hK.image continuous_snd) (by
        rintro _ ⟨x, hx, rfl⟩
        exact hKS x hx _ (mem_range_self i))
    have h2 : Tendsto (fun k : ℕ => δ / (k + 1)) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
      ⟨tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
        .of_forall fun k => by
          have : 0 < δ / ((k : ℝ) + 1) := by positivity
          exact this⟩
    obtain ⟨k, hk⟩ := (h2.eventually h1).exists
    filter_upwards [hnear k R] with n h3 x hx
    have h4 := abs_le.1 (hR x hx)
    exact not_lt.2 ((h3 (x.1 + b n) ⟨by linarith, by linarith⟩).1.le_norm_sq x.2 fun i =>
      hk i x.2 ⟨x, hx, rfl⟩)
  · rintro _ ⟨i, rfl⟩
    obtain ⟨g, hg, hgr, hg1⟩ := exists_contDiff_eventuallyEq_id
      (isOpen_ball (x := (0 : ℂ)) (ε := (T i).radius / δ)) fun ζ hζ => mem_ball_zero_iff.2
        ((mem_closedBall_zero_iff.1 hζ).trans_lt ((one_lt_div hδ0).2 (hδ i)))
    have hr1 (ζ : ℂ) : ‖δ * g ζ‖ < (T i).radius := by
      have h1 := (lt_div_iff₀ hδ0).1 (mem_ball_zero_iff.1 (hgr ζ))
      rwa [norm_mul, norm_real, Real.norm_of_nonneg hδ0.le, mul_comm]
    have hg0 (ζ : ℂ) (hζ : ‖ζ‖ ≤ 1) : g ζ = ζ := (hg1 ζ hζ).self_of_nhds
    refine ⟨fun ζ => (0, T i (0, δ * g ζ)), contMDiff_const.prodMk
      (contMDiffOn_univ.1 ((T i).contMDiffOn.comp (contDiff_const.prodMk
        (contDiff_const.mul hg)).contMDiff.contMDiffOn fun ζ _ => hr1 ζ)),
      ⟨(0, δ * g 0), by simp [hg0], rfl⟩, ?_, ?_, ?_⟩
    · rintro ζ hζ _ ⟨j, rfl⟩ h1
      have h2 := (LinearTube.eq_of_mem_orbit hd (hr1 ζ) h1).2
      simpa [hg0 ζ (mem_closedBall_zero_iff.1 hζ), hδ0.ne'] using h2
    · have h1 : HasFDerivAt (fun ζ => δ * g ζ) (δ • ContinuousLinearMap.id ℝ ℂ) 0 :=
        (((hasFDerivAt_id 0).congr_of_eventuallyEq (hg1 0 (by simp))).const_mul
          (δ : ℂ)).congr_fderiv (ContinuousLinearMap.ext fun w => by simp)
      change EmbeddedContact.intersectionSign α (leafMap ϕ (0, T i (0, δ * g 0))) _ 0 0 = 1
      rw [hg0 0 (by simp), mul_zero]
      exact intersectionSign_tube hα hϕ ((hT i).field_eq _ (h0 i)) (by simp [hg0]) hδ0 h1 0
    · filter_upwards [hnear 0 1] with n h1
      have h2 := (h1 (0 + b n) ⟨by linarith, by linarith⟩).1
      rw [Nat.cast_zero, zero_add, div_one] at h2
      rw [hqp]
      exact h2.count_eq hdir hn hα.contMDiff hα.dotProduct_self (hz n).smooth (hτ n) (hc n).2 hT hd
        hδ hδ0 i (contDiff_const.mul hg) hr1 fun ζ hζ => by rw [hg0 ζ hζ.le]

end SeibergWitten.LargeField
