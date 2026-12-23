/-
The expansion of the vacuum, cut off near closed orbits.
-/
import Canon.Lemmas.FurtherProofs.Manifold.FrameDerivLocal
import Canon.Lemmas.SeibergWitten.LargeField.SeriesBounds
import Canon.Lemmas.SeibergWitten.VortexLine.Cutoff
import Canon.Lemmas.SeibergWitten.VortexLine.Framed
import Canon.Lemmas.SeibergWitten.VortexLine.TubeVacuum

/-!
# The vacuum off closed orbits

In a linear tube about a closed orbit the vacuum is the vortex up to a field that decays. We cut off
the formal solution whose first term is the vacuum near the orbits, where its other terms vanish.

## Main results

* `SeibergWitten.VortexLine.LinearTube.IsAdapted.exists_vacuum_eq`: the vacuum in a tube.
* `SeibergWitten.VortexLine.exists_smooth_series`: the formal solution.
-/

open Complex Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.PlaneVortex
open SeibergWitten.LargeField
open scoped ComplexConjugate ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {κ : ℝ}

/-- The linear vector field of a tube grows slowly. -/
theorem LinearTube.hasSlowGrowth_flow (T : LinearTube e) :
    HasSlowGrowth fun p : ℝ × ℂ => flow (T.rotation p.1) (T.shear p.1) p.2 := by
  have h1 := (HasExpBound.of_periodic T.contDiff_rotation T.period_pos
    T.rotation_add).hasSlowGrowth.clm ofRealCLM
  have h2 := (HasExpBound.of_periodic T.contDiff_shear T.period_pos T.shear_add).hasSlowGrowth
  exact (((HasExpBound.const I).hasSlowGrowth.mul h1).mul .snd).add (h2.mul HasSlowGrowth.snd.conj)

/-- The orbit of a tube is compact. -/
theorem LinearTube.isCompact_orbit (T : LinearTube e) : IsCompact (T '' {p | p.2 = 0}) := by
  have h : T '' {p | p.2 = 0} = T '' (Set.Icc 0 T.period ×ˢ {0}) := by
    refine Set.Subset.antisymm ?_ (Set.image_mono fun p hp => hp.2)
    rintro _ ⟨p, hp : p.2 = 0, rfl⟩
    obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico T.period_pos p.1 0
    refine ⟨(p.1 + k • T.period, p.2), ⟨⟨hk.1, by simpa using hk.2.le⟩, hp⟩, ?_⟩
    have h0 : ‖p.2‖ < T.radius := by rw [hp, norm_zero]; exact T.radius_pos
    refine (T.eq_iff (p.1 + k • T.period, p.2) p h0 h0).2 ⟨rfl, -k, ?_⟩
    simp
  rw [h]
  refine (isCompact_Icc.prod isCompact_singleton).image_of_continuousOn
    (T.contMDiffOn.continuousOn.mono fun p hp => ?_)
  have h0 : p.2 = 0 := hp.2
  rw [Set.mem_ofPred_eq, h0, norm_zero]
  exact T.radius_pos

variable {ι : Type*} {T : ι → LinearTube e} {d : ι → ℕ}

/-- The orbits do not meet the tubes off the orbits. -/
theorem notMem_orbits
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    {i : ι} {p : ℝ × ℂ} (h0 : p.2 ≠ 0) (hp : ‖p.2‖ < (T i).radius) :
    T i p ∉ ⋃ i, T i '' {p | p.2 = 0} := by
  intro h
  obtain ⟨j, p', hp', h1⟩ := Set.mem_iUnion.1 h
  have hp0 : ‖p'.2‖ < (T j).radius := by
    rw [show p'.2 = 0 from hp', norm_zero]
    exact (T j).radius_pos
  rcases eq_or_ne j i with rfl | hij
  · exact h0 (((T j).eq_iff _ _ hp0 hp).1 h1 |>.1.symm.trans hp')
  · exact Set.disjoint_left.1 (hd hij) ⟨p', hp0, h1⟩ ⟨p, hp, rfl⟩

variable [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ}

/-- **The vacuum in a tube** is the vortex plus a decaying field. -/
theorem LinearTube.IsAdapted.exists_vacuum_eq {T : LinearTube e} {m : ℕ} {q α : ℂ → ℂ}
    (hT : T.IsAdapted he u v b) (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (h : IsFramed κ m q α) (hκ : 0 < κ) {S : Set Y} (hS : IsClosed S) {x : MonopoleFloer.Field Y}
    (hx : IsVacuum he u v S x) (hTS : ∀ p : ℝ × ℂ, p.2 ≠ 0 → ‖p.2‖ < T.radius → T p ∉ S)
    (hx' : ∀ p : ℝ × ℂ, p.2 ≠ 0 → ‖p.2‖ < T.radius →
      x.2 (T p) = ⟨0, 0, ((p.2 / ‖p.2‖) ^ m).re, -((p.2 / ‖p.2‖) ^ m).im⟩) :
    ∃ f g : ℝ × ℂ → EuclideanSpace ℂ (Fin 2), HasDecay f ∧ HasDecay g ∧
      ∀ ρ, 0 < ρ → ∀ p : ℝ × ℂ, 1 ≤ ρ * ‖p.2‖ → ‖p.2‖ < T.radius →
        extendedSection (0, (x.1, (ρ * √(2 * κ)) • x.2)) (T p) =
          vortexSection κ q α ρ (T.rotation p.1) (T.shear p.1) p.2 +
            (ρ * √(2 * κ)) • pairValue (f (p.1, ρ * p.2)) (ρ⁻¹ • g (p.1, ρ * p.2)) := by
  obtain ⟨a, c, ha, hc, hac⟩ := h.exists_eq
  have hk : √(2 * κ) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hk' : (√(2 * κ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hk
  have h1 : HasDecay fun p : ℝ × ℂ => (√(2 * κ) : ℂ)⁻¹ * a p.2 := ha.const_mul _
  have h2 := (((HasDecay.mul T.hasSlowGrowth_flow h1.conj).clm reCLM).clm ofRealCLM).const_mul I
  refine ⟨fun p => !₂[(√(2 * κ) : ℂ)⁻¹ * a p.2, c p.2], fun p => !₂[I *
    (((flow (T.rotation p.1) (T.shear p.1) p.2 * conj ((√(2 * κ) : ℂ)⁻¹ * a p.2)).re : ℝ) : ℂ), 0],
    isDecaying_iff.1 (h1.isDecaying hc), isDecaying_iff.1 (h2.isDecaying .zero),
    fun ρ hρ p hp hp' => ?_⟩
  have hp0 : p.2 ≠ 0 := fun h => by simp [h] at hp; linarith
  have hρ' : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
  obtain ⟨h3, h4⟩ := hac (ρ * p.2) (by rwa [norm_mul, norm_real, Real.norm_of_nonneg hρ.le])
  have h5 := hT.form_eq hn hS hx hTS hx' hp0 hp'
  have h6 : (m * I / conj p.2 : ℂ) = ρ * q (ρ * p.2) + ρ * a (ρ * p.2) := by
    rw [← mul_add, h3, map_mul, conj_ofReal]
    have : conj p.2 ≠ 0 := (map_ne_zero _).2 hp0
    field_simp
  have h7 : (p.2 / ‖p.2‖) ^ m = α (ρ * p.2) + c (ρ * p.2) := by
    rw [h4, norm_mul, norm_real, Real.norm_of_nonneg hρ.le]
    have : (‖p.2‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hp0)
    push_cast
    field_simp
  have h8 := hx' p hp0 hp'
  rw [h6] at h5
  rw [h7] at h8
  have h9 : (x.2 (T p)).re = 0 ∧ (x.2 (T p)).imI = 0 ∧
      (x.2 (T p)).imJ = (α (ρ * p.2) + c (ρ * p.2)).re ∧
      (x.2 (T p)).imK = -(α (ρ * p.2) + c (ρ * p.2)).im := by
    rw [h8]
    exact ⟨rfl, rfl, rfl, rfl⟩
  rw [vortexSection]
  generalize √(2 * κ) = k at hk
  refine pair_ext ?_ ?_
  · ext <;> simp [extendedSection_apply, pairValue_components, h5, imQ_re, imQ_imI,
      imQ_imJ, imQ_imK, flow_ofReal_mul]
    all_goals field_simp
    all_goals ring
  · ext <;> simp [extendedSection_apply, pairValue_components, h9]
    all_goals ring

/-- The gradient at a point depends on the germ of the field. -/
theorem gradient_eq_of_eventuallyEq {x x' : MonopoleFloer.Field Y} {y : Y}
    (h1 : x.1 =ᶠ[𝓝 y] x'.1) (h2 : x.2 =ᶠ[𝓝 y] x'.2) (r : ℝ) :
    (gradient he u (perturbation v b r) x).1 y = (gradient he u (perturbation v b r) x').1 y ∧
      (gradient he u (perturbation v b r) x).2 y = (gradient he u (perturbation v b r) x').2 y := by
  have h3 (i j : Fin 3) :
      frameDeriv e i (fun y => x.1 y j) y = frameDeriv e i (fun y => x'.1 y j) y :=
    frameDeriv_eq_of_eventuallyEq (h1.fun_comp fun a => a j) i
  have h4 (i : Fin 3) : frameDeriv e i x.2 y = frameDeriv e i x'.2 y :=
    frameDeriv_eq_of_eventuallyEq h2 i
  simp only [MonopoleFloer.gradient, starCurvature, diracOperator, perturbation, h3, h4,
    h1.eq_of_nhds, h2.eq_of_nhds, and_self]

variable [Fintype ι]

/-- **The expansion of the vacuum**, cut off near the orbits. -/
theorem exists_smooth_series [T2Space Y] [CompactSpace Y] (hT : ∀ i, (T i).IsAdapted he u v b)
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ y, u y ≠ 0)
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)
    (hb0 : ∀ y, FrameHodge.codifferential he (fun k x => b x k) y = 0) {x : MonopoleFloer.Field Y}
    (hx : IsVacuum he u v (⋃ i, T i '' {p | p.2 = 0}) x)
    (hx' : ∀ i, ∀ p : ℝ × ℂ, p.2 ≠ 0 → ‖p.2‖ < (T i).radius → x.2 (T i p) =
      ⟨0, 0, ((p.2 / ‖p.2‖) ^ d i).re, -((p.2 / ‖p.2‖) ^ d i).im⟩) :
    ∃ (a : ℕ → Y → Fin 3 → ℝ) (φ : ℕ → Y → ℍ[ℝ]),
      (∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (a k)) ∧
      (∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (φ k)) ∧
      (∀ i p, ‖p.2‖ < (T i).radius → ∀ n r,
        extendedSection (0, truncatedSeries a φ n r) (T i p) =
          (1 - (T i).cutoff p.2) • extendedSection (0, (x.1, √r • x.2)) (T i p)) ∧
      (∀ y, (∀ i, y ∉ (T i).image (T i).radius) → a 0 y = x.1 y ∧ φ 0 y = x.2 y) ∧
      ∀ n, ∃ C, 0 ≤ C ∧ ∀ r, 1 ≤ r → ∀ y, (∀ i, y ∉ (T i).image (T i).radius) →
        ‖extendedSection (0, gradient he u (perturbation v b r) (truncatedSeries a φ n r)) y‖ ≤
          C * r⁻¹ ^ n := by
  set S := ⋃ i, T i '' {p | p.2 = 0} with hSdef
  have hdir := contMDiff_direction he u hu hu0
  have hS : IsClosed S := isClosed_iUnion_of_finite fun i => (T i).isCompact_orbit.isClosed
  have hTS (i : ι) (p : ℝ × ℂ) (h0 : p.2 ≠ 0) (hp : ‖p.2‖ < (T i).radius) : T i p ∉ S :=
    notMem_orbits hd h0 hp
  obtain ⟨a, φ, ha0, hφ0, hsm, h1, h2, h3⟩ := hx.exists_series hS hu hu0 hb hb0
  have h4 := h3 (⋃ i, (T i).image (T i).radius)
    (isOpen_iUnion fun i => (T i).isOpen_image he le_rfl) fun y hy => by
      obtain ⟨i, p, hp, rfl⟩ := Set.mem_iUnion.1 hy.1
      have h0 : p.2 ≠ 0 := fun h => hy.2 (Set.mem_iUnion.2 ⟨i, p, h, rfl⟩)
      rw [(hT i).starCurvature_eq_zero hdir hS hx (hTS i) (hx' i) h0 hp,
        (hT i).perturbation_eq p hp]
  have h5 (i : ι) (p : ℝ × ℂ) (h0 : p.2 ≠ 0) (hp : ‖p.2‖ < (T i).radius) (k : ℕ) (hk : k ≠ 0) :
      a k (T i p) = 0 ∧ φ k (T i p) = 0 :=
    h4 k hk _ ⟨Set.mem_iUnion.2 ⟨i, p, hp, rfl⟩, hTS i p h0 hp⟩
  have hA (k : ℕ) : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (glue T (a k) 0) :=
    contMDiff_glue he hd (fun _ _ _ => rfl) (fun _ => contDiff_const) fun y hy =>
      ((hsm k).1 y hy).contMDiffAt (hS.isOpen_compl.mem_nhds hy)
  have hΦ (k : ℕ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (glue T (φ k) 0) :=
    contMDiff_glue he hd (fun _ _ _ => rfl) (fun _ => contDiff_const) fun y hy =>
      ((hsm k).2 y hy).contMDiffAt (hS.isOpen_compl.mem_nhds hy)
  refine ⟨fun k => glue T (a k) 0, fun k => glue T (φ k) 0, hA, hΦ, fun i p hp n r => ?_,
    fun y hy => ?_, fun n => ?_⟩
  · have h6 (k : ℕ) : glue T (a k) 0 (T i p) = (1 - (T i).cutoff p.2) • a k (T i p) := by
      rw [glue_apply hd (fun _ _ => rfl) hp]
      simp
    have h7 (k : ℕ) : glue T (φ k) 0 (T i p) = (1 - (T i).cutoff p.2) • φ k (T i p) := by
      rw [glue_apply hd (fun _ _ => rfl) hp]
      simp
    have h8 (k : ℕ) (hk : k ≠ 0) : (1 - (T i).cutoff p.2) • a k (T i p) = 0 ∧
        (1 - (T i).cutoff p.2) • φ k (T i p) = 0 := by
      rcases eq_or_ne p.2 0 with h0 | h0
      · rw [(T i).cutoff_eq_one (by
          rw [h0, norm_zero]
          exact div_nonneg (T i).radius_pos.le (by simp))]
        simp
      · rw [(h5 i p h0 hp k hk).1, (h5 i p h0 hp k hk).2, smul_zero, smul_zero]
        exact ⟨rfl, rfl⟩
    have h9 : (truncatedSeries (fun k => glue T (a k) 0) (fun k => glue T (φ k) 0) n r).1 (T i p) =
        (1 - (T i).cutoff p.2) • x.1 (T i p) := by
      simp only [truncatedSeries, h6]
      rw [Finset.sum_eq_single 0 (fun k _ hk => by rw [(h8 k hk).1, smul_zero]) (by simp), ha0]
      simp
    have h10 : (truncatedSeries (fun k => glue T (a k) 0) (fun k => glue T (φ k) 0) n r).2 (T i p) =
        (1 - (T i).cutoff p.2) • √r • x.2 (T i p) := by
      simp only [truncatedSeries, h7]
      rw [Finset.sum_eq_single 0 (fun k _ hk => by rw [(h8 k hk).2, smul_zero]) (by simp), hφ0,
        pow_zero, one_smul, smul_comm]
    rw [extendedSection_apply, extendedSection_apply, h9, h10]
    refine pair_ext ?_ rfl
    change (1 / 2 : ℝ) • imQ (_ • _) - _ = _ • ((1 / 2 : ℝ) • imQ _ - _)
    rw [imQ_smul, smul_sub, smul_comm (1 / 2 : ℝ)]
    simp
  · have h6 (k : ℕ) :=
      (glue_eventuallyEq (T := T) (V := a k) (F := 0) (fun _ _ _ => rfl) hy).eq_of_nhds
    have h7 (k : ℕ) :=
      (glue_eventuallyEq (T := T) (V := φ k) (F := 0) (fun _ _ _ => rfl) hy).eq_of_nhds
    exact ⟨(h6 0).trans (by rw [ha0]), (h7 0).trans (by rw [hφ0])⟩
  · obtain ⟨K₁, hK₁, h6⟩ := exists_forall_norm_le (f := fun k => glue T (a k) 0)
      (fun k => (hA k).continuous) (n + 1)
    obtain ⟨K₂, hK₂, h7⟩ := exists_forall_norm_le (f := fun k => glue T (φ k) 0)
      (fun k => (hΦ k).continuous) (n + 1)
    refine ⟨3 * (‖imQCLM‖ * ((n + 2 : ℕ) * (K₁ + K₂)) ^ 2), by positivity, fun r hr y hy => ?_⟩
    have hyS : y ∉ S := fun h => by
      obtain ⟨i, p, hp, rfl⟩ := Set.mem_iUnion.1 h
      refine hy i ⟨p, ?_, rfl⟩
      rw [Set.mem_ofPred_eq, show p.2 = 0 from hp, norm_zero]
      exact (T i).radius_pos
    have h8 (k : ℕ) := glue_eventuallyEq (T := T) (V := a k) (F := 0) (fun _ _ _ => rfl) hy
    have h9 (k : ℕ) := glue_eventuallyEq (T := T) (V := φ k) (F := 0) (fun _ _ _ => rfl) hy
    have h10 : (truncatedSeries (fun k => glue T (a k) 0) (fun k => glue T (φ k) 0) n r).1 =ᶠ[𝓝 y]
        (truncatedSeries a φ n r).1 := by
      filter_upwards [(Finset.range (n + 1)).eventually_all.2 fun k _ => h8 k] with z hz
      exact Finset.sum_congr (f := fun k => r⁻¹ ^ k • glue T (a k) 0 z)
        (g := fun k => r⁻¹ ^ k • a k z) rfl fun k hk => congrArg _ (hz k hk)
    have h11 : (truncatedSeries (fun k => glue T (a k) 0) (fun k => glue T (φ k) 0) n r).2 =ᶠ[𝓝 y]
        (truncatedSeries a φ n r).2 := by
      filter_upwards [(Finset.range (n + 1)).eventually_all.2 fun k _ => h9 k] with z hz
      exact congrArg (√r • ·) (Finset.sum_congr (f := fun k => r⁻¹ ^ k • glue T (φ k) 0 z)
        (g := fun k => r⁻¹ ^ k • φ k z) rfl fun k hk => congrArg _ (hz k hk))
    obtain ⟨h12, h13⟩ := gradient_eq_of_eventuallyEq (he := he) (u := u) (v := v) (b := b) h10 h11 r
    rw [extendedSection_apply, h12, h13, ← extendedSection_apply (0,
      gradient he u (perturbation v b r) (truncatedSeries a φ n r))]
    have hsmy (k : ℕ) : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) (a k) y ∧
        MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (φ k) y :=
      ⟨(((hsm k).1 y hyS).contMDiffAt (hS.isOpen_compl.mem_nhds hyS)).mdifferentiableAt (by simp),
        (((hsm k).2 y hyS).contMDiffAt (hS.isOpen_compl.mem_nhds hyS)).mdifferentiableAt (by simp)⟩
    refine norm_gradient_truncatedSeries_section_le (dotProduct_direction_self he u (hu0 y))
      (fun k _ => (hsmy k).1) (fun k _ => (hsmy k).2) (fun k => ?_) (fun m k => h1 m y hyS k)
      (fun m => h2 m y hyS) (fun k hk => ⟨?_, ?_⟩) hr
    · have h14 := inner_imQ_mul_imQ_mul (c := v y) (dotProduct_direction_self he u (hu0 y))
        (hx.norm_eq_one y hyS) k
      rw [hx.imQ_mul y hyS, mul_assoc, imQ_mul_self_of_dotProduct_self
        (dotProduct_direction_self he u (hu0 y)), mul_neg_one, mul_neg, inner_neg_left] at h14
      rw [hφ0]
      exact neg_injective h14
    · rw [← (h8 k).eq_of_nhds]
      exact (h6 k hk y).trans (le_add_of_nonneg_right hK₂)
    · rw [← (h9 k).eq_of_nhds]
      exact (h7 k hk y).trans (le_add_of_nonneg_left hK₁)

end SeibergWitten.VortexLine
