/-
The estimates for variations of the approximate solutions along a surface.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.CoreMass
import Canon.Lemmas.SeibergWitten.VortexEnd.ExistsStart
import Canon.Lemmas.SeibergWitten.VortexEnd.PieceCutoffs
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceParts
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfacePlanes
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceScale
import Canon.Lemmas.SeibergWitten.VortexEnd.TubePieces
import Canon.Lemmas.SeibergWitten.VortexSurface.LargeSection
import Canon.Lemmas.SeibergWitten.VortexSurface.MassivePiece
import Canon.Lemmas.SeibergWitten.VortexSurface.NearPieces
import Canon.Lemmas.SeibergWitten.VortexSurface.SteadyPlane
import Canon.Lemmas.SeibergWitten.ZeroLine.RayEstimate
import Canon.Lemmas.SeibergWitten.ZeroLine.RegionFour
import Canon.Lemmas.SeibergWitten.ZeroLine.ZeroPieces

/-!
# Variations of the approximate solutions along a surface

The perturbation of the Seiberg-Witten equations is a large multiple of a field that moves and has
zeros. We consider an approximate solution with vortices along a surface. The linearised equations
bound slow and fast parts of variations, and small variations that nearly solve the equations. We
cut the surface into parts: the core of the still set, the lines of zeros, the simple part of the
surface, its complement, and the tubes around the multiple orbits.

## Main result

* `SeibergWitten.VortexEnd.StillSet.exists_hasSmallSquares`
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexLine SeibergWitten.VortexSurface
open SeibergWitten.ZeroLine
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v n : ℝ → Y → Fin 3 → ℝ} {K K' τ ρ : ℝ}
  {ξ Λ : ℝ → Y → ℝ} {A φ : ℝ → Y → ℍ[ℝ]}

/-- Pieces with a larger constant. -/
private theorem hasPieces_of_le (h : HasPieces he u v n K τ ρ ξ Λ A φ) (hK : K ≤ K') :
    HasPieces he u v n K' τ ρ ξ Λ A φ := by
  obtain ⟨ι, hι, ξ, l, h1, h2, h3, h4, h5⟩ := h
  refine ⟨ι, hι, ξ, l, h1, h2.trans hK, fun p => (h3 p).trans hK,
    fun V hV => (h4 V hV).trans (by gcongr), fun i => ?_⟩
  obtain ⟨h6, h7, h8, h9, h10, h11⟩ := h5 i
  have h12 (t : ℝ) (y : Y) : Λ t y ≤ 1 * Λ t y := (one_mul _).ge
  exact ⟨h6, h7, fun t y hp => (h8 t y hp).imp (fun h => h.trans (by gcongr))
    fun h => h.trans (by gcongr), h9, h10.mono h6 zero_le_one h12 (by rwa [mul_one]) le_rfl le_rfl,
      h11.mono h6 zero_le_one h12 (by rwa [mul_one]) hK⟩

/-- Thin pieces with a larger constant. -/
private theorem isThinPiece_of_le (h : IsThinPiece he u K ρ A φ ξ) (hK : K ≤ K') (hρ : 0 ≤ ρ) :
    IsThinPiece he u K' ρ A φ ξ := by
  obtain ⟨θ, w, Ω, A', φ', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨θ, w, Ω, A', φ', h1, h2, h3, h4, h5, h6,
    fun t y j => ⟨(h7 t y j).1, (h7 t y j).2.trans hK⟩, h8.mono subset_rfl hK,
      fun t s hs => (h9 t s hs).trans (by gcongr), fun t y hp => (h10 t y hp).imp
        (fun h => h.trans (by gcongr)) (.imp (fun h => h.trans (by gcongr))
          (.imp hK.trans' hK.trans'))⟩

/-- Small squares with a larger constant. -/
private theorem hasSmallSquares_of_le {χ : ℝ → Y → ℝ} (h : HasSmallSquares he u v n K τ ρ χ Λ A φ)
    (hK : K ≤ K') : HasSmallSquares he u v n K' τ ρ χ Λ A φ := by
  intro b V δ R hb hbc hV hδ hKδ hVδ h1 h2 h3
  have hR : 0 ≤ R := (pathMean_nonneg _).trans h1
  obtain ⟨h4, h5, h6⟩ := h b V δ R hb hbc hV hδ ((mul_le_mul_of_nonneg_right hK hδ).trans hKδ) hVδ
    h1 h2 h3
  exact ⟨h4, h5, fun U hU => (h6 U hU).trans (mul_le_mul_of_nonneg_right (by gcongr)
    (add_nonneg (pathMean_nonneg _) (pathMean_nonneg _)))⟩

/-- Small means with a larger constant. -/
private theorem hasSmallMeans_of_le (h : HasSmallMeans he u K Λ A φ) (hK : K ≤ K') :
    HasSmallMeans he u K' Λ A φ := by
  intro b V δ R hb hbc hV hδ hKδ hVδ h1 h2
  have hR : 0 ≤ R := (pathMean_nonneg _).trans h1
  exact (h b V δ R hb hbc hV hδ ((mul_le_mul_of_nonneg_right hK hδ).trans hKδ) hVδ h1 h2).trans
    (by gcongr)

/-- Local estimates on a smaller set. -/
private theorem hasLocalEstimates_of_subset {Ω Ω' : Set (ℝ × Y)} {θ : ℝ}
    (h : HasLocalEstimates he u v n Ω K ρ θ A φ) (hΩ : Ω' ⊆ Ω) :
    HasLocalEstimates he u v n Ω' K ρ θ A φ :=
  have h0 {V : ℝ → Y → SpinorPair} (hV : IsTestField Ω' V) : IsTestField Ω V :=
    ⟨hV.1, hV.2.1, hV.2.2.trans hΩ⟩
  ⟨fun V hV => h.pathFour_sq_le V (h0 hV), fun V hV => h.pathFour_fast_le V (h0 hV),
    fun V hV => h.pathMean_fast_le V (h0 hV)⟩

variable (he u v n K τ ρ ξ Λ A φ) in
/-- The estimates for small variations and for slow and fast parts near the support of `ξ`. -/
private def HasPart : Prop :=
  HasPieces he u v n K τ ρ ξ Λ A φ ∧
    HasLocalEstimates he u v n (tsupport fun p : ℝ × Y => ξ p.1 p.2) K ρ (ρ ^ (2 / 3 : ℝ)) A φ

private theorem HasPart.mono (h : HasPart he u v n K τ ρ ξ Λ A φ) (hK : K ≤ K') (hρ : 0 ≤ ρ) :
    HasPart he u v n K' τ ρ ξ Λ A φ :=
  ⟨hasPieces_of_le h.1 hK, h.2.mono hK hρ le_rfl⟩

variable [T2Space Y] [CompactSpace Y] (hu : ContMDiff (𝓡 3)
  ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)))
  (hu0 : ∀ x, u x ≠ 0)

include hu hu0

/-- **All parts together**, and a nearby unit field. -/
private theorem exists_forall_of_hasPart {ι : Type} [Fintype ι] (K : ℝ) : ∃ C : ℝ,
    ∀ τ : ℝ, 0 < τ → ∀ᶠ ρ : ℝ in atTop, ∀ {v v' n : ℝ → Y → Fin 3 → ℝ} {Λ : ℝ → Y → ℝ}
      {A φ : ℝ → Y → ℍ[ℝ]} {M : ℝ} {ξ : ι → ℝ → Y → ℝ}, Continuous (fun p : ℝ × Y => v p.1 p.2) →
      Continuous (fun p : ℝ × Y => n p.1 p.2) →
      (∀ t y, v t y ⬝ᵥ v t y = 1 ∧ v' t y ⬝ᵥ v' t y = 1 ∧ n t y ⬝ᵥ n t y ≤ 1) →
      (∀ t y, ‖v' t y - v t y‖ ≤ ρ⁻¹) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      (∀ t y, ‖A t y‖ ≤ M ∧ ‖φ t y‖ ≤ M) → (∀ t y, ∑ i, ξ i t y ^ 2 = 1) →
      (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => ξ i p.1 p.2) ∧
        ∀ t y j, |pathDeriv e (ξ i) t y (unit j)| ≤ K) →
      (∀ i, HasPart he u v n K (τ / 4) ρ (ξ i) Λ A φ) →
        HasSmallSquares he u v' n C τ ρ (fun _ _ => 1) Λ A φ ∧ HasSmallMeans he u C Λ A φ ∧
          HasLocalEstimates he u v' n univ C ρ (ρ ^ (2 / 3 : ℝ)) A φ := by
  obtain ⟨K₁, hK₁, h1, hι⟩ : ∃ K₁ : ℝ, 2 * |K| ≤ K₁ ∧ 1 ≤ K₁ ∧ Fintype.card ι ≤ K₁ :=
    ⟨max (2 * |K|) (max 1 (Fintype.card ι)), by simp, by simp, by simp⟩
  have hK : K ≤ K₁ := by linarith [le_abs_self K, abs_nonneg K]
  obtain ⟨C₁, h2⟩ := exists_hasSmallSquares_of_hasPieces (he := he) hu hu0 h1
  obtain ⟨C₂, h3⟩ := exists_hasSmallSquares_of_near_field (he := he) hu hu0
  obtain ⟨C₃, h4⟩ := HasLocalEstimates.exists_of_near_field (he := he) hu hu0
    (37 * Fintype.card ι ^ 2 * K₁ ^ 3)
  refine ⟨max C₁ C₃, fun τ hτ => ?_⟩
  filter_upwards [eventually_ge_atTop 1, (tendsto_rpow_atTop (by positivity : 0 < τ / 4)
    |>.eventually_ge_atTop C₁), (tendsto_rpow_atTop (by positivity : 0 < τ / 2)
    |>.eventually_ge_atTop C₂)] with ρ hρ hC1 hC2
  intro v v' n Λ A φ M ξ hv hn hv1 hvv hA hφ hAφ hξ1 hξ h
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
  have h5 (i : ι) (t : ℝ) (y : Y) : |ξ i t y| ≤ 1 := by
    refine abs_le_one_iff_mul_self_le_one.2 ?_
    rw [← sq, ← hξ1 t y]
    exact Finset.single_le_sum (fun i _ => sq_nonneg (ξ i t y)) (Finset.mem_univ i)
  obtain ⟨h6, h7⟩ := h2 v n (τ / 4) ρ M Λ A φ ξ hρ0 hC1 hv hn hA hφ hAφ hι hξ1
    fun i => hasPieces_of_le (h i).1 hK
  have h8 := h3 hρ hC2 hv hn hv1 hvv (by convert h6 using 1; ring)
  have h9 := HasLocalEstimates.of_cover (he := he) hu hu0 hv hn hA hφ (Ω' := univ)
    (θ := ρ ^ (2 / 3 : ℝ)) (fun i => ((h i).2.mono hK hρ0.le le_rfl)) h1 hρ (by positivity)
    (χ := fun i t y => ξ i t y ^ 2) (fun i => ⟨(contDiff_id.pow 2).comp_contMDiff (hξ i).1,
      inter_subset_left.trans (closure_mono fun p hp => by simpa using hp),
        fun t y j => ⟨?_, ?_⟩⟩) hξ1
  · refine ⟨hasSmallSquares_of_le (by convert h8 using 1; ring) (le_max_left _ _),
      hasSmallMeans_of_le h7 (le_max_left _ _), ?_⟩
    exact (h4 hρ (by positivity) (Real.rpow_le_self_of_one_le hρ (by norm_num)) hv hn hv1 hvv
      h9).mono (le_max_right _ _) hρ0.le le_rfl
  · rw [abs_pow]
    exact (pow_le_one₀ (abs_nonneg _) (h5 i t y)).trans h1
  · rw [pathDeriv_comp (g := fun x => x ^ 2) ((hξ i).1.mdifferentiable (by simp) _) (by fun_prop)]
    have h10 : fderiv ℝ (fun x : ℝ => x ^ 2) (ξ i t y) (pathDeriv e (ξ i) t y (unit j)) =
        2 * (ξ i t y * pathDeriv e (ξ i) t y (unit j)) := by
      simp
      ring
    rw [h10, abs_mul, abs_two, abs_mul]
    have h11 := (hξ i).2 t y j
    nlinarith [h5 i t y, h11, abs_nonneg (ξ i t y), le_abs_self K,
      abs_nonneg (pathDeriv e (ξ i) t y (unit j))]

/-- **Where variations have mass.** -/
private theorem exists_hasPart_of_mass (K : ℝ) : ∃ C : ℝ, ∀ τ : ℝ, 0 < τ → ∀ᶠ ρ : ℝ in atTop,
    ∀ {v n : ℝ → Y → Fin 3 → ℝ} {Λ ξ χ : ℝ → Y → ℝ} {A φ : ℝ → Y → ℍ[ℝ]},
      Continuous (fun p : ℝ × Y => v p.1 p.2) → Continuous (fun p : ℝ × Y => n p.1 p.2) →
      (∀ t y, v t y ⬝ᵥ v t y = 1 ∧ n t y ⬝ᵥ n t y ≤ 1) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => ξ p.1 p.2) →
      (∀ t y j, |ξ t y| ≤ 1 ∧ |pathDeriv e ξ t y (unit j)| ≤ K) →
      (∀ t y, Λ t y ≤ K * ρ) → (∀ t y, (t, y) ∈ tsupport (fun p : ℝ × Y => ξ p.1 p.2) →
        ‖A t y‖ ≤ K * ρ ∧ ‖φ t y‖ ≤ K * ρ ∧ ρ ≤ K * Λ t y ∧ χ t y = 1) →
      (∀ (s : ℝ) (U : ℝ → Y → SpinorPair), s = 1 ∨ s = -1 → IsTestField univ U →
        ρ * pathMean e (fun t y => χ t y • U t y) ≤
          K * (pathMean e U + pathMean e (pathHessian he u s A φ U))) →
        HasPart he u v n C τ ρ ξ Λ A φ := by
  obtain ⟨C, h1⟩ := exists_hasPieces_of_mass (he := he) hu hu0 K
  refine ⟨C, fun τ hτ => ?_⟩
  filter_upwards [eventually_ge_atTop 1, (tendsto_rpow_atTop hτ).eventually_ge_atTop C] with ρ hρ hC
  intro v n Λ ξ χ A φ hv hn hv1 hA hφ hξ hξK hΛ h2 h3
  have h4 := h1 (Λ := Λ) (Ω := tsupport fun p : ℝ × Y => ξ p.1 p.2) hρ hτ hC hv hn hv1 hA hφ hξ hξK
    subset_rfl (fun t y hp => ⟨(h2 t y hp).1, (h2 t y hp).2.1, hΛ t y, (h2 t y hp).2.2.1⟩)
      fun s U hs hU => by
    have h5 : (fun t y => χ t y • U t y) = U := funext₂ fun t y => by
      by_cases hp : (t, y) ∈ tsupport fun p : ℝ × Y => ξ p.1 p.2
      · rw [(h2 t y hp).2.2.2, one_smul]
      · have h6 : U t y = 0 := image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Y => U p.1 p.2)
          (x := (t, y)) fun h => hp (hU.2.2 h)
        rw [h6, smul_zero]
    have h6 := h3 s U hs ⟨hU.1, hU.2.1, subset_univ _⟩
    rwa [h5] at h6
  exact ⟨h4.1, h4.2.mono le_rfl (by linarith) (Real.rpow_le_self_of_one_le hρ (by norm_num))⟩

/-- **Where the pair changes slowly along planes**, and is small on thin sets only. -/
private theorem exists_hasPart_of_isSlowPiece {v : ℝ → Y → Fin 3 → ℝ} (hv : HasBoundedDerivs e v)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (K : ℝ) : ∃ C : ℝ, ∀ τ : ℝ, 0 < τ → ∀ᶠ ρ : ℝ in atTop,
    ∀ {n : ℝ → Y → Fin 3 → ℝ} {Λ ξ : ℝ → Y → ℝ} {A φ : ℝ → Y → ℍ[ℝ]},
      Continuous (fun p : ℝ × Y => n p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      (∀ t y, 0 ≤ Λ t y ∧ Λ t y ≤ K * ρ) →
      (∀ t y, (t, y) ∈ tsupport (fun p : ℝ × Y => ξ p.1 p.2) → ρ ≤ K * Λ t y) →
      IsSlowPiece he u v n K ρ A φ ξ ∧ IsThinPiece he u K ρ A φ ξ →
        HasPart he u v n C τ ρ ξ Λ A φ := by
  obtain ⟨K₁, hK, hK1⟩ := exists_ge_ge K (1 : ℝ)
  have hvl := hv.exists_norm_le
  obtain ⟨C₁, h1⟩ := exists_hasPieces_of_isSlowPiece (he := he) hu hu0 hv.contMDiff hvl hv1 hK1
  obtain ⟨C₂, N, -, h2⟩ := exists_hasSlowEstimates_of_piece (he := he) hu hu0 hv.contMDiff hvl hv1
  refine ⟨max C₁ (C₂ * K₁ ^ N), fun τ hτ => ?_⟩
  filter_upwards [eventually_ge_atTop 1, (tendsto_rpow_atTop hτ).eventually_ge_atTop C₁]
    with ρ hρ hC
  intro n Λ ξ A φ hn hA hφ hΛ hΛ' h
  have hρ0 : 0 ≤ ρ := zero_le_one.trans hρ
  have h3 := h.1.mono hK hρ0
  refine ⟨hasPieces_of_le (h1 n τ ρ A φ ξ Λ hρ hτ hC hA hφ h3 (isThinPiece_of_le h.2 hK hρ0)
    (fun t y => (hΛ t y).2.trans (by gcongr)) fun t y hp => (hΛ' t y hp).trans
      (mul_le_mul_of_nonneg_right hK (hΛ t y).1)) (le_max_left _ _), (hasLocalEstimates_self_iff.2
        (h2 n K₁ ρ A φ ξ hK1 hρ hn hA hφ h3)).mono (le_max_right _ _) hρ0
          (Real.rpow_le_self_of_one_le hρ (by norm_num))⟩

omit hu hu0 in
/-- **Near the lines of zeros of the field.** How near the pair has to be to the solutions on the
planes does not depend on the frame. -/
private theorem exists_hasPart_chart {κ : ℝ} (hκ : 0 < κ) : ∃ ε : ℝ, 0 < ε ∧
    ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y},
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) → (∀ x, u x ≠ 0) →
    ∀ {F : Y → Fin 3 → ℝ} (Z : FlatChart he u F) {D : Set (ℝ × ℂ)} {η η' : Y → ℝ} {M : ℝ} {N : ℕ},
      IsOpen D → D ⊆ Z.region → (∀ p ∈ D, |p.1| ^ N ≤ M * |Z.length p.1|) →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ η → ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ η' → (∀ y, |η y| ≤ 1 ∧ |η' y| ≤ 1) →
      (∀ y ∈ tsupport η, η' y = 1) → tsupport η' ⊆ Z.toFun '' D →
      ∃ C : ℝ, ∀ τ : ℝ, 0 < τ → ∀ᶠ ρ : ℝ in atTop, ∀ {v n : ℝ → Y → Fin 3 → ℝ} {Λ : ℝ → Y → ℝ}
        {A φ : ℝ → Y → ℍ[ℝ]} {g : ℝ → ℂ → ℝ}, Continuous (fun p : ℝ × Y => v p.1 p.2) →
        Continuous (fun p : ℝ × Y => n p.1 p.2) →
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
        IsNearSlices he u Z.line Z.side Z.spin Z.turn Z.region Z.toFun κ ε (ρ ^ 2 * Z.rate)
          (fun t => ρ ^ 2 * Z.length t) g A φ →
        (∀ t, ∀ p ∈ D, ‖v t (Z.toFun p) - Z.line‖ ≤ M * ‖p.2‖ ∧
          (Z.toFun p ∈ tsupport η' → ‖n t (Z.toFun p) + Z.line‖ ≤ M * ‖p.2‖)) →
        (∀ t y, 0 ≤ Λ t y) → (∀ t, ∀ p ∈ D,
          let s := √(fieldSize (ρ ^ 2 * Z.length p.1) (ρ ^ 2 * Z.rate) p.2)
          Λ t (Z.toFun p) ≤ M * s ∧ s ≤ M * Λ t (Z.toFun p)) →
          HasPart he u v n C τ ρ (fun _ => η) Λ A φ := by
  obtain ⟨ε₁, hε₁, h1⟩ := IsNearSlices.exists_hasLocalEstimates (Y := Y) hκ
  obtain ⟨ε₂, hε₂, h2⟩ := IsNearSlices.exists_hasPieces (Y := Y) hκ
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun {e he u} hu hu0 {F} Z {D η η' M N} hD hDZ hN hη hη' hη1
    hηη hη'D => ?_⟩
  have hc : Continuous fun p : ℝ × ℂ => (p, Z.length p.1) := by
    have := Z.isFlatLine.contDiff.continuous
    fun_prop
  obtain ⟨B, hB⟩ := Z.isCompact_closure.exists_bound_of_continuousOn hc.continuousOn
  choose b hb using fun j => (hasBoundedDerivs_const (he := he) hη).exists_norm_le [j]
  choose b' hb' using fun j => (hasBoundedDerivs_const (he := he) hη').exists_norm_le [j]
  have hr : 0 < ‖Z.rate‖ := norm_pos_iff.2 Z.isFlatLine.rate_ne_zero
  obtain ⟨K, hK⟩ : ∃ K, ∀ x ∈ ({1, M, B, B / ‖Z.rate‖, ‖Z.rate‖, ‖Z.rate‖⁻¹, ‖Z.rate‖ * M,
    ∑ j, |b j|, ∑ j, |b' j|} : Finset ℝ), x ≤ K := Finset.exists_le _
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hK
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := hK
  obtain ⟨C₁, h1⟩ := h1 (he := he) hu hu0 K
  obtain ⟨C₂, h2⟩ := h2 (he := he) hu hu0 K N
  refine ⟨max C₁ C₂, fun τ hτ => ?_⟩
  filter_upwards [eventually_ge_atTop 1, (tendsto_rpow_atTop hτ).eventually_ge_atTop C₂]
    with ρ hρ hC
  intro v n Λ A φ g hv hn hA hφ hg hvn hΛ0 hΛ
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
  have hμ : ‖(ρ : ℂ) ^ 2 * Z.rate‖ = ρ ^ 2 * ‖Z.rate‖ := by
    rw [norm_mul, norm_pow, Complex.norm_of_nonneg hρ0.le]
  have hμ1 : ρ ^ 2 ≤ K * ‖(ρ : ℂ) ^ 2 * Z.rate‖ := by
    rw [hμ, mul_left_comm]
    refine le_mul_of_one_le_right (sq_nonneg ρ) ?_
    rwa [← inv_le_iff_one_le_mul₀ hr]
  have hμ2 : ‖(ρ : ℂ) ^ 2 * Z.rate‖ ≤ K * ρ ^ 2 := by
    rw [hμ, mul_comm]
    gcongr
  have hDB (p : ℝ × ℂ) (hp : p ∈ D) : |p.1| ≤ B ∧ ‖p.2‖ ≤ B ∧ |Z.length p.1| ≤ B := by
    have h := hB p (subset_closure (hDZ hp))
    exact ⟨(norm_fst_le p).trans ((norm_fst_le _).trans h),
      (norm_snd_le p).trans ((norm_fst_le _).trans h), (norm_snd_le (p, Z.length p.1)).trans h⟩
  have hD' : IsOpen (D ∩ Z.toFun ⁻¹' {y | η' y ≠ 0}) :=
    (Z.isFlatLine.isFlatRegion.contMDiffOn.continuousOn.mono (hDZ.trans (subset_closure.trans
      Z.closure_subset))).isOpen_inter_preimage hD (isOpen_ne.preimage hη'.continuous)
  have hpiece {ζ : Y → ℝ} (hζ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ζ) (hζ1 : ∀ y, |ζ y| ≤ 1)
      (hζD : tsupport ζ ⊆ Z.toFun '' D)
      (hζK : ∀ t y j, |VortexSurface.pathDeriv e (fun _ => ζ) t y (unit j)| ≤ K) :
      IsZeroPiece e D Z.toFun (ρ ^ 2 * Z.rate) (fun t => ρ ^ 2 * Z.length t) K 1 (fun _ => ζ)
        Λ := by
    refine ⟨hζ.comp contMDiff_snd, fun t y j => ⟨hζ1 y, (one_mul _).trans_le (hζK t y j)⟩,
      fun p hp => hζD (tsupport_comp_subset_preimage ζ continuous_snd hp), 0, fun t p hp _ => ?_⟩
    obtain ⟨h3, h4, h5⟩ := hDB p hp
    refine ⟨by rw [sub_zero, mul_one]; exact h3.trans k3, by rw [mul_one]; exact h4.trans k3, ?_,
      (hΛ t p hp).1.trans (by gcongr), (hΛ t p hp).2.trans
        (mul_le_mul_of_nonneg_right k2 (hΛ0 t _))⟩
    rw [mul_one, hμ, abs_mul, abs_of_nonneg (sq_nonneg ρ), mul_left_comm]
    gcongr
    exact h5.trans ((div_le_iff₀ hr).1 k4)
  have hsum {f : Fin 4 → ℝ} (hf : ∑ j, |f j| ≤ K) (j : Fin 4) : f j ≤ K := (le_abs_self _).trans
    ((Finset.single_le_sum (f := fun j => |f j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)).trans hf)
  have hηD : tsupport η ⊆ Z.toFun '' (D ∩ Z.toFun ⁻¹' {y | η' y ≠ 0}) := fun y hy => by
    have h3 : η' y ≠ 0 := by rw [hηη y hy]; exact one_ne_zero
    obtain ⟨p, hp, rfl⟩ := hη'D (subset_tsupport η' h3)
    exact ⟨p, ⟨hp, h3⟩, rfl⟩
  constructor
  · refine hasPieces_of_le (h2 (hg.mono_set hD hDZ (min_le_right _ _)) hA hφ hv hn hτ hC hρ hμ2 hμ1
      (hpiece hη (fun y => (hη1 y).1) (hηD.trans (image_mono inter_subset_left))
        fun t y j => (hb j t y).trans (hsum k8 j))
      (hpiece hη' (fun y => (hη1 y).2) hη'D fun t y j => (hb' j t y).trans (hsum k9 j)) hηη
        fun t p hp hpη => ⟨?_, (hvn t p hp).1.trans (by gcongr),
          ((hvn t p hp).2 hpη).trans (by gcongr)⟩) (le_max_right _ _)
    rw [hμ, abs_mul, abs_of_nonneg (sq_nonneg ρ)]
    calc ρ ^ 2 * ‖Z.rate‖ * |p.1| ^ N ≤ ρ ^ 2 * ‖Z.rate‖ * (M * |Z.length p.1|) := by
          gcongr
          exact hN p hp
      _ = ‖Z.rate‖ * M * (ρ ^ 2 * |Z.length p.1|) := by ring
      _ ≤ _ := by gcongr
  · refine (hasLocalEstimates_of_subset (h1 (hg.mono_set hD' (inter_subset_left.trans hDZ)
      (min_le_left _ _)) hρ hμ1 hμ2 (fun p hp => ?_) hA hφ hv hn fun t p hp => ?_)
        fun p hp => hηD (tsupport_comp_subset_preimage η continuous_snd hp)).mono (le_max_left _ _)
          hρ0.le le_rfl
    · obtain ⟨-, h4, h5⟩ := hDB p hp.1
      refine ⟨?_, h4.trans k3⟩
      rw [abs_mul, abs_of_nonneg (sq_nonneg ρ), mul_comm]
      gcongr
      exact h5.trans k3
    · exact ⟨(hvn t p hp.1).1.trans (by gcongr), ((hvn t p hp.1).2 (subset_tsupport η' hp.2)).trans
        (by gcongr)⟩

omit hu hu0 in
/-- A field near a large one is large. -/
private theorem norm_le_mul_of_sub {p q : ℍ[ℝ]} {x L ρ : ℝ} (h : ‖p - q‖ ≤ 1) (hq : ‖q‖ ≤ x * ρ)
    (hx : 1 + x ≤ L) (hρ : 1 ≤ ρ) : ‖p‖ ≤ L * ρ := by
  have h2 := norm_le_norm_add_norm_sub' p q
  nlinarith [mul_le_mul_of_nonneg_right hx (zero_le_one.trans hρ)]

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- The vacuum of a still set and its one-form are bounded on the core. -/
private theorem StillSet.exists_norm_vacuum_le {J : Type*} (N : StillSet he u J) : ∃ C, ∀ t,
    ∀ y ∈ N.core, ‖harmonicForm he u (fun _ => N.vacuum) t y‖ ≤ C ∧ ‖N.vacuum y‖ ≤ C := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  obtain ⟨V, hV, hNV, h⟩ := eventually_nhdsSet_iff_exists.1 N.eventually_vacuum
  have h1 : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ N.vacuum V := fun y hy => (h y hy).2.1.contMDiffWithinAt
  obtain ⟨h2, -⟩ := exists_norm_pathError_harmonicForm_le (he := he) hn hn1 one_pos hV
    N.isCompact_core hNV (F := N.field) (b₀ := fun _ => 0) contMDiffOn_const h1
    (fun y hy => (h y hy).2.2.1) fun y hy => (h y hy).2.2.2
  obtain ⟨C, hC⟩ := N.isCompact_core.exists_bound_of_continuousOn (h2.continuousOn.mono hNV)
  obtain ⟨C', hC'⟩ := N.isCompact_core.exists_bound_of_continuousOn (h1.continuousOn.mono hNV)
  refine ⟨max C C', fun t y hy => ⟨?_, (hC' y hy).trans (le_max_right _ _)⟩⟩
  have h3 : harmonicForm he u (fun _ => N.vacuum) t y =
      harmonicForm he u (fun _ => N.vacuum) 0 y := by
    simp only [harmonicForm, pathDirac, deriv_const, Pi.zero_apply]
  exact h3 ▸ (hC y hy).trans (le_max_left _ _)

/-- **In the core of a still set.** -/
private theorem StillSet.exists_hasPart_core {J : Type*} (N : StillSet he u J) {κ : ℝ} (hκ : 0 < κ)
    {η : Y → ℝ} (hη : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ η) (hη1 : ∀ y, |η y| ≤ 1)
    (hηN : tsupport η ⊆ interior N.core) (K : ℝ) : ∃ C : ℝ, ∀ τ : ℝ, 0 < τ → ∀ᶠ ρ : ℝ in atTop,
    ∀ {v n : ℝ → Y → Fin 3 → ℝ} {Λ : ℝ → Y → ℝ} {A φ : ℝ → Y → ℍ[ℝ]},
      Continuous (fun p : ℝ × Y => v p.1 p.2) → Continuous (fun p : ℝ × Y => n p.1 p.2) →
      (∀ t y, v t y ⬝ᵥ v t y = 1 ∧ n t y ⬝ᵥ n t y ≤ 1) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      (∀ t y, 0 ≤ Λ t y ∧ Λ t y ≤ K * ρ ∧ (y ∈ N.core → ρ ≤ K * Λ t y)) →
      (∀ t, ∀ y ∈ N.core, ‖A t y - harmonicForm he u (fun _ => N.vacuum) t y‖ ≤ 1 ∧
        ‖φ t y - (ρ * √(2 * κ)) • N.vacuum y‖ ≤ 1) →
        HasPart he u v n C τ ρ (fun _ => η) Λ A φ := by
  obtain ⟨ζ, hζ0, hζ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 3) (n := ⊤)
    isOpen_interior.isClosed_compl (isClosed_tsupport η) (disjoint_compl_left_iff_subset.2 hηN)
  obtain ⟨C₁, ρ₁, h1⟩ := N.exists_pathMean_smul_le hu hu0 hκ (χ := fun _ => ζ)
    (hasBoundedDerivs_const he ζ.contMDiff) fun t y hy =>
      interior_subset (by_contra fun h => hy (hζ0 h))
  obtain ⟨C₂, h2⟩ := N.exists_norm_vacuum_le hu hu0
  choose b hb using fun j => (hasBoundedDerivs_const (he := he) hη).exists_norm_le [j]
  obtain ⟨L₁, hL₁⟩ := Finite.exists_le b
  obtain ⟨L, hL⟩ : ∃ L, ∀ x ∈ ({K, L₁, C₁, 1 + |C₂|, 1 + √(2 * κ) * |C₂|} : Finset ℝ), x ≤ L :=
    Finset.exists_le _
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hL
  obtain ⟨l1, l2, l3, l4, l5⟩ := hL
  obtain ⟨C, h3⟩ := exists_hasPart_of_mass (he := he) hu hu0 L
  refine ⟨C, fun τ hτ => ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ρ₁, h3 τ hτ] with ρ hρ hρ1 h3
  intro v n Λ A φ hv hn hv1 hA hφ hΛ hAφ
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
  refine h3 (χ := fun _ => ζ) hv hn hv1 hA hφ (hη.comp contMDiff_snd)
    (fun t y j => ⟨hη1 y, (hb j t y).trans ((hL₁ j).trans l2)⟩)
    (fun t y => (hΛ t y).2.1.trans (by gcongr)) (fun t y hp => ?_) fun s U hs hU =>
      (h1 s ρ A φ U hs hρ1 hA hφ hAφ hU).trans
        (mul_le_mul_of_nonneg_right l3 (add_nonneg (pathMean_nonneg _) (pathMean_nonneg _)))
  have h4 : y ∈ tsupport η := tsupport_comp_subset_preimage η continuous_snd hp
  have h5 := interior_subset (hηN h4)
  obtain ⟨h6, h7⟩ := hAφ t y h5
  obtain ⟨h8, h9⟩ := h2 t y h5
  refine ⟨norm_le_mul_of_sub h6 (x := |C₂|) (h8.trans ((le_abs_self C₂).trans
    (le_mul_of_one_le_right (abs_nonneg _) hρ))) l4 hρ, norm_le_mul_of_sub h7 ?_ l5 hρ,
      ((hΛ t y).2.2 h5).trans (mul_le_mul_of_nonneg_right l1 (hΛ t y).1), hζ1 h4⟩
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  calc ρ * √(2 * κ) * ‖N.vacuum y‖ ≤ ρ * √(2 * κ) * |C₂| := by
        gcongr
        exact h9.trans (le_abs_self C₂)
    _ = _ := by ring

/-- **Far from the zeros of a section.** -/
private theorem exists_hasPart_far {v : ℝ → Y → Fin 3 → ℝ} (hv : HasBoundedDerivs e v)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]}
    (hσ : IsNormalSection he u v Ω σ P B) (hσb : HasBoundedDerivs e σ) {κ : ℝ} (hκ : 0 < κ)
    {f : ℂ → ℝ} (hf : IsProfile κ f) {μ : ℝ → Y → ℝ} (hμ : HasBoundedDerivs e μ) {m₀ : ℝ}
    (hm₀ : 0 < m₀) (hμm : ∀ t y, m₀ ≤ μ t y) {χ : ℝ → Y → ℝ} (hχ : HasBoundedDerivs e χ)
    (hχΩ : ∀ t y, χ t y ≠ 0 → (t, y) ∈ Ω) {d : ℝ} (hd : 0 < d) (K : ℝ) :
    ∃ C : ℝ, ∀ τ : ℝ, 0 < τ → ∀ᶠ ρ : ℝ in atTop, ∀ {n : ℝ → Y → Fin 3 → ℝ} {Λ ξ : ℝ → Y → ℝ}
      {A φ : ℝ → Y → ℍ[ℝ]}, Continuous (fun p : ℝ × Y => n p.1 p.2) → (∀ t y, n t y ⬝ᵥ n t y ≤ 1) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => ξ p.1 p.2) →
      (∀ t y j, |ξ t y| ≤ 1 ∧ |VortexSurface.pathDeriv e ξ t y (unit j)| ≤ K) →
      (∀ t y, 0 ≤ Λ t y ∧ Λ t y ≤ K * ρ) →
      (∀ t y, (t, y) ∈ tsupport (fun p : ℝ × Y => ξ p.1 p.2) →
        ρ ≤ K * Λ t y ∧ χ t y = 1 ∧ d ≤ ‖σ t y‖) →
      (∀ t y, (t, y) ∈ Ω → ‖A t y - (vortexForm he u v f ρ P σ t y + strengthForm e v μ t y)‖ ≤ 1 ∧
        ‖φ t y - √(μ t y) • vortexSpinor κ f ρ σ B t y‖ ≤ 1) →
        HasPart he u v n C τ ρ ξ Λ A φ := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  have hF := contDiff_smoothTransition_norm (V := ℍ[ℝ]) hd
  have h1 : HasBoundedDerivs e fun t y => χ t y * (1 - tubeCutoff σ d t y) :=
    (hχ.prodMk he hσb).comp he (Φ := fun x : ℝ × ℍ[ℝ] =>
      x.1 * (1 - Real.smoothTransition (2 - 3 * ‖x.2‖ / d)))
        (contDiff_fst.mul (contDiff_const.sub (hF.comp contDiff_snd)))
  obtain ⟨C₁, ρ₁, h2⟩ := hσ.exists_pathMean_smul_le_of_strength hu hu0 hv hv1 hf hκ hμ hm₀ hμm
    (c := d / 3) (by positivity) h1 fun t y h0 => by
      by_contra! h1
      exact h0 (by rw [tubeCutoff_eq_one hd h1.le, sub_self, mul_zero])
  obtain ⟨C₂, h3⟩ := hσ.exists_norm_vortex_le hn hn1 hv.contMDiff hv.exists_norm_le hv1 hκ hf
  obtain ⟨Q₁, hQ₁⟩ := (hasBoundedDerivs_strengthForm (he := he) hv hμ hm₀ hμm).exists_norm_le []
  obtain ⟨Q₂, hQ₂⟩ := hμ.exists_norm_le []
  obtain ⟨L, hL⟩ : ∃ L, ∀ x ∈ ({K, C₁, 1 + (|C₂| + |Q₁|), 1 + √|Q₂| * |C₂|} : Finset ℝ), x ≤ L :=
    Finset.exists_le _
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hL
  obtain ⟨l1, l2, l3, l4⟩ := hL
  obtain ⟨C, h4⟩ := exists_hasPart_of_mass (he := he) hu hu0 L
  refine ⟨C, fun τ hτ => ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ρ₁, h4 τ hτ] with ρ hρ hρ1 h4
  intro n Λ ξ A φ hnc hnn hA hφ hξ hξK hΛ hξΛ hAφ
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
  refine h4 (χ := fun t y => χ t y * (1 - tubeCutoff σ d t y)) hv.contMDiff.continuous hnc
    (fun t y => ⟨hv1 t y, hnn t y⟩) hA hφ hξ (fun t y j => (hξK t y j).imp_right l1.trans')
    (fun t y => (hΛ t y).2.trans (by gcongr)) (fun t y hp => ?_) fun s U hs hU =>
      (h2 s ρ A φ U hs hρ1 hA hφ (fun t y h0 => hAφ t y (hχΩ t y (left_ne_zero_of_mul h0)))
        hU).trans (mul_le_mul_of_nonneg_right l2 (add_nonneg (pathMean_nonneg _)
          (pathMean_nonneg _)))
  obtain ⟨h5, h6, h7⟩ := hξΛ t y hp
  obtain ⟨h8, h9⟩ := hAφ t y (hχΩ t y (by rw [h6]; exact one_ne_zero))
  obtain ⟨h10, h11⟩ := h3 ρ hρ t y
  refine ⟨norm_le_mul_of_sub h8 ((norm_add_le_of_le h10 (hQ₁ t y)).trans ?_) l3 hρ,
    norm_le_mul_of_sub h9 ?_ l4 hρ, h5.trans (mul_le_mul_of_nonneg_right l1 (hΛ t y).1), ?_⟩
  · nlinarith [le_abs_self C₂, le_abs_self Q₁, abs_nonneg Q₁]
  · rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
    exact mul_le_mul (Real.sqrt_le_sqrt ((le_abs_self _).trans ((hQ₂ t y).trans (le_abs_self _))))
      (h11.trans (mul_le_mul_of_nonneg_right (le_abs_self C₂) hρ0.le)) (norm_nonneg _)
        (Real.sqrt_nonneg _)
  · rw [h6, tubeCutoff_eq_zero hd (h7.trans' (by linarith)), sub_zero, one_mul]

omit hu hu0 in
/-- **The estimates at the start of a surface**: small variations that nearly solve the equations,
and slow and fast parts. How near the start has to be to the solutions on the planes near the zeros
of the field does not depend on the frame. -/
theorem StillSet.exists_hasSmallSquares {κ : ℝ} (hκ : 0 < κ) {f : ℂ → ℝ} (hf : IsProfile κ f) :
    ∃ ε > 0, ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y}, (∀ x, u x ≠ 0) →
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) → ∀ {J ι : Type} [Finite J] [Finite ι]
      {N : StillSet he u J} {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {T : ι → LinearTube e}
      {k m m' : ι → ℕ} {ν : ι → ℝ} {V : Set Y} {Z : Set (ℝ × Y)}
      {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {σ₀ : ℝ → Y → ℍ[ℝ]}
      {l : ℝ}, N.HasSurface v μ T k m m' ν V Z a a' σ₀ → N.IsSlow 1 → 4 ≤ l →
      ∃ S₀ ε' : ℝ, 0 < ε' ∧ ∀ S, S₀ ≤ S → ∃ r₀ > 0, ∀ {r ε₀ d : ℝ} {σ P B : ℝ → Y → ℍ[ℝ]}
        {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}, 0 < r → r ≤ r₀ →
        let Ω := simpleRegion T k m m' (S + l) r (1 / 2) \ {p | p.2 ∈ interior N.carrier}
        IsTransverseSection he u v σ → IsNormalSection he u v Ω σ P B →
        (∀ j, IsSteady e (![σ, P, B] j)) → IsRetraction e σ d foot R →
        IsPositiveMultiple Ω ε₀ σ₀ σ → N.IsContinued (interior N.carrier) v μ σ → ∀ M : ℝ,
        ∃ K : ℝ, ∀ τ : ℝ, 0 < τ → ∃ ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ → ∃ v' n : ℝ → Y → Fin 3 → ℝ,
          ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun p : ℝ × Y => v' p.1 p.2) ∧
          (∀ t y, v' t y ⬝ᵥ v' t y = 1 ∧ n t y ⬝ᵥ n t y ≤ 1) ∧
          Continuous (fun p : ℝ × Y => n p.1 p.2) ∧
          (∀ s ∈ ({-1, 1} : Set ℝ), ∀ t, ρ ^ τ ≤ t →
            v' (s * t) = v' (s * ρ ^ τ) ∧ n (s * t) = n (s * ρ ^ τ)) ∧
          ∀ (w : ℝ → Y → Fin 3 → ℝ) (A φ : ℝ → Y → ℍ[ℝ]), N.IsPerturbation v μ κ ρ 1 0 w →
            (∃ C, ∀ t y, ‖A t y‖ ≤ C ∧ ‖φ t y‖ ≤ C) →
            IsSurfaceStart N v μ T k m m' ν κ ρ S l r 1 ε ε' M f σ P B a a' A φ →
              HasSmallSquares he u v' n K τ ρ (fun _ _ => 1) (localScale w (ρ ^ 2)) A φ ∧
              HasSmallMeans he u K (localScale w (ρ ^ 2)) A φ ∧
              HasLocalEstimates he u v' n univ K ρ (ρ ^ (2 / 3 : ℝ)) A φ := by
  obtain ⟨ε, hε, hchart⟩ := exists_hasPart_chart (Y := Y) hκ
  refine ⟨ε, hε, fun {e he u} hu0 hu {J ι} _ _ {N v μ T k m m' ν V Z a a' σ₀ l} h hN hl => ?_⟩
  have := Fintype.ofFinite J
  have := Fintype.ofFinite ι
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  have hv := h.isSteady_field
  have hv1 := h.dotProduct_self
  have hR (i : ι) := (T i).radius_pos
  obtain ⟨S₃, ha⟩ := h.toIsSurfaceSection.exists_isSheets fun i =>
    (h.disjoint_domain i).mono_left subset_union_left
  have hk (i : ι) (hi : 1 < k i) : 1 < m i ∧ 1 < m' i :=
    ⟨((ha i).2.2 hi).1, ((ha i).2.2 hi).2.1⟩
  obtain ⟨m₀, hm₀, hμm⟩ := h.exists_pos
  obtain ⟨M₀, D, η, η', hη, hη', hη1, hηN, hηC, hD⟩ := h.exists_partition
  obtain ⟨K₀, ρ₀, hK₀, hscale⟩ := h.exists_localScale_le hN hκ hu0
  obtain ⟨S₁, ε', hε', htube⟩ := exists_isSlowPiece_of_isTubeStart (he := he) hu hu0
    hv.toHasBoundedDerivs hv1 hκ (T := T) (k := k) (fun i t => h.isAdapted i t)
    (fun i hi => (hk i hi).1) h.rotation_eq (fun i hi => by simpa using (ha i).1 hi)
    fun i hi => by simpa using (ha i).2.1 hi
  obtain ⟨S₂, hplanes⟩ := StillSet.HasSurface.exists_planes hu hu0 h hl
  refine ⟨max 1 (max S₁ S₂), ε', hε', fun S hS => ?_⟩
  obtain ⟨hS0, hS1, hS2⟩ : 1 ≤ S ∧ S₁ ≤ S ∧ S₂ ≤ S := by simpa using hS
  obtain ⟨r₁, hr₁, hplanes⟩ := hplanes S hS2
  obtain ⟨r₀, hr₀, hr₀1, hr₀T⟩ : ∃ r₀ > 0, r₀ ≤ r₁ ∧ ∀ i, r₀ < (T i).radius / 4 := by
    have h : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ≤ r₁ ∧ ∀ i, r < (T i).radius / 4 :=
      ((eventually_le_nhds hr₁).and (eventually_all.2 fun i =>
        eventually_lt_nhds (by linarith [hR i]))).filter_mono nhdsWithin_le_nhds
    exact (eventually_mem_nhdsWithin.and h).exists
  refine ⟨r₀, hr₀, fun {r ε₀ d σ P B foot R} hr hr' => ?_⟩
  intro Ω hσt hσ hσs hfoot hp hc M
  have hrT (i : ι) : 4 * r < (T i).radius := by linarith [hr₀T i]
  have hσ' : IsSteady e σ := hσs 0
  obtain ⟨m₁, d₁, hm, hm1, hd₁, hdd, hmσ, hmC⟩ :=
    hσ.exists_steady_plane hn hn1 hv hv1 hσ' hfoot.pos
  obtain ⟨K₁, hplanes⟩ := hplanes hr (hr'.trans hr₀1) hσ hp hc hm hm1 hd₁ hmC
    (fun j => ⟨(hD j).1, (hD j).2.1, (hD j).2.2.1⟩) (E := ⋃ j, tsupport (η' j))
    (isClosed_iUnion_of_finite fun j => isClosed_tsupport _)
    (iUnion_mono fun j => (hD j).2.2.2.2.2)
  -- functions that cut off the multiple zeros
  obtain ⟨χ₀, hχ₀, hχ1, hχ2⟩ := exists_simpleCutoff he hk (S := S) (by linarith) hr hrT
    (isClosed_tsupport (η none)) N.isClosed_carrier hηN
  obtain ⟨Ω₁, hΩ₁⟩ : ∃ Ω₁, Ω₁ = simpleRegion T k m m' (S + 7 / 2) r (1 / 2) \
    {p | p.2 ∈ N.carrier} := ⟨_, rfl⟩
  have hΩ : Ω₁ ⊆ Ω := by
    rw [hΩ₁]
    exact sdiff_subset_sdiff (simpleRegion_subset (by linarith) le_rfl le_rfl)
      fun p (hp : p.2 ∈ interior N.carrier) => (interior_subset hp : p.2 ∈ N.carrier)
  have hχΩ (t : ℝ) (y : Y) (h : χ₀ t y ≠ 0) : (t, y) ∈ Ω₁ := hΩ₁ ▸
    ⟨simpleRegion_subset (by linarith) le_rfl le_rfl (hχ1 t y h).1, (hχ1 t y h).2⟩
  -- the parts
  obtain ⟨c, hc0, hcσ⟩ := hσt.exists_le
  have hreg (p : ℝ × Y) (h0 : σ p.1 p.2 = 0) : p ∈ regularSet e σ :=
    mem_regularSet_of_normalVector (hv1 p.1 p.2) (hn1 p.2) fun w hw h1 => by
      have h2 := hcσ p.1 p.2 (by rwa [h0, norm_zero]) w hw
      rw [h1, norm_zero] at h2
      exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h2 hc0)
  obtain ⟨d₂, hd₂, hdd₂, hnear⟩ := exists_isSlowPiece_of_near (he := he) hu hu0
    hv.toHasBoundedDerivs hv1 (hσ.mono hΩ) hf hκ h.isSteady_length.toHasBoundedDerivs hm₀ hμm
    hm.toHasBoundedDerivs (fun t y hp => hmσ t y (hΩ hp))
    (hmC.imp fun C hC t y hp hy => (hC t y (hΩ hp) hy).2) (hfoot.mono hd₁ hdd) hreg hχ₀
    fun p hp => hχΩ p.1 p.2 hp.ne'
  obtain ⟨X, hX1, hX, hXn, hXf, hXt⟩ := exists_pieceCutoffs he hk (T := T) (S := S)
    (r := 6 / 5 * r) (r' := 9 / 5 * r) (α := 11 / 20) (by linarith) (by linarith) (by linarith)
    (by norm_num) (fun i => by linarith [hrT i]) hd₂ hσ'.toHasBoundedDerivs
  let ξ (i : Option J ⊕ Option (Option (ι × Fin 3))) : ℝ → Y → ℝ :=
    i.elim (fun i _ => η (some i)) fun i t y => η none y * X i t y
  have hξ (i : Option J ⊕ Option (Option (ι × Fin 3))) : HasBoundedDerivs e (ξ i) := by
    rcases i with i | i
    · exact hasBoundedDerivs_const he (hη _)
    · exact ((hasBoundedDerivs_const he (hη none)).prodMk he (hX i)).comp he
        (Φ := fun x : ℝ × ℝ => x.1 * x.2) (by fun_prop)
  have hξ1 (t : ℝ) (y : Y) : ∑ i, ξ i t y ^ 2 = 1 := by
    rw [Fintype.sum_sum_type, ← hη1 y, Fintype.sum_option (fun i => η i y ^ 2), add_comm]
    simp only [ξ, Sum.elim_inl, Sum.elim_inr, mul_pow, ← Finset.mul_sum, hX1, mul_one]
  have hξ2 (i : Option J ⊕ Option (Option (ι × Fin 3))) (t : ℝ) (y : Y) : |ξ i t y| ≤ 1 := by
    refine abs_le_one_iff_mul_self_le_one.2 ?_
    rw [← sq, ← hξ1 t y]
    exact Finset.single_le_sum (fun i _ => sq_nonneg (ξ i t y)) (Finset.mem_univ i)
  have hξη (i : Option (Option (ι × Fin 3))) {p : ℝ × Y}
      (hp : p ∈ tsupport fun p : ℝ × Y => ξ (.inr i) p.1 p.2) :
      p.2 ∈ tsupport (η none) ∧ p ∈ tsupport fun p : ℝ × Y => X i p.1 p.2 :=
    ⟨tsupport_comp_subset_preimage (η none) continuous_snd (tsupport_mul_subset_left hp),
      tsupport_mul_subset_right hp⟩
  -- the sizes of the fields
  have hN' (i : Option (Option (ι × Fin 3))) {t : ℝ} {y : Y}
      (hp : (t, y) ∈ tsupport fun p : ℝ × Y => ξ (.inr i) p.1 p.2) : y ∉ N.carrier :=
    disjoint_left.1 hηN (hξη i hp).1
  choose b hb using fun i j => (hξ i).exists_norm_le [j]
  obtain ⟨L₁, hL₁⟩ := Finite.exists_le fun i : (Option J ⊕ Option (Option (ι × Fin 3))) × Fin 4 =>
    b i.1 i.2
  choose q Cq hq using N.exists_pow_le
  obtain ⟨L₂, hL₂⟩ := Finite.exists_le Cq
  obtain ⟨L, hL⟩ : ∃ L, ∀ x ∈ ({1, K₀, K₁, M, M₀, L₁, L₂} : Finset ℝ), x ≤ L := Finset.exists_le _
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hL
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := hL
  -- the estimates for each of the parts
  obtain ⟨K₂, ρ₃, hnear⟩ := hnear L
  obtain ⟨K₃, ρ₄, htube⟩ := htube L
  choose K₄ hchart using fun j => hchart hu hu0 (N.chart j) (M := L) (N := q j) (hD j).1 (hD j).2.1
    (fun p hp => (hq j p (subset_closure ((hD j).2.1 hp))).trans
      (mul_le_mul_of_nonneg_right ((hL₂ j).trans l7) (abs_nonneg _))) (hη _) (hη' j)
    (fun y => ⟨hξ2 (.inl (some j)) 0 y, (hD j).2.2.2.1 y⟩)
    (fun y hy => eventually_nhdsSet_iff_forall.1 (hD j).2.2.2.2.1 y hy |>.self_of_nhds)
    (hD j).2.2.2.2.2
  obtain ⟨L', hL'⟩ : ∃ L', ∀ x ∈ ({L, K₂, K₃} : Finset ℝ), x ≤ L' := Finset.exists_le _
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hL'
  obtain ⟨K₅, hcore⟩ := N.exists_hasPart_core hu hu0 hκ (hη (some none))
    (fun y => hξ2 (.inl none) 0 y) hηC L
  obtain ⟨K₈, hfar⟩ := exists_hasPart_far (he := he) hu hu0 hv.toHasBoundedDerivs hv1 (hσ.mono hΩ)
    hσ'.toHasBoundedDerivs hκ hf h.isSteady_length.toHasBoundedDerivs hm₀ hμm hχ₀ hχΩ
    (d := d₂ / 3) (by positivity) L
  obtain ⟨K₆, hslow⟩ := exists_hasPart_of_isSlowPiece (he := he) hu hu0 hv.toHasBoundedDerivs hv1 L'
  obtain ⟨K₇, hK₇⟩ := Finite.exists_le K₄
  obtain ⟨K, hK⟩ : ∃ K, ∀ x ∈ ({L₁, K₅, K₆, K₇, K₈} : Finset ℝ), x ≤ K := Finset.exists_le _
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hK
  obtain ⟨k1, k2, k3, k4, k5⟩ := hK
  obtain ⟨C, hall⟩ := exists_forall_of_hasPart (he := he) hu hu0
    (ι := Option J ⊕ Option (Option (ι × Fin 3))) K
  refine ⟨C, fun τ hτ => ?_⟩
  have hτ4 : 0 < τ / 4 := by positivity
  obtain ⟨ρ₅, hplanes⟩ := hplanes τ hτ
  obtain ⟨ρ', hρ'⟩ := eventually_atTop.1 ((eventually_ge_atTop (max 1 (max ρ₀ (max ρ₃
    (max ρ₄ ρ₅))))).and ((hv.exists_stop hτ).and ((hall τ hτ).and ((hcore (τ / 4) hτ4).and
      ((hfar (τ / 4) hτ4).and ((hslow (τ / 4) hτ4).and (eventually_all.2 fun j =>
        hchart j (τ / 4) hτ4)))))))
  refine ⟨ρ', fun ρ hρ => ?_⟩
  obtain ⟨h1, ⟨ψ, hψ, hψ1, hψ2⟩, hall, hcore, hfar, hslow, hchart⟩ := hρ' ρ hρ
  obtain ⟨hρ1, r0, r3, r4, r5⟩ : 1 ≤ ρ ∧ ρ₀ ≤ ρ ∧ ρ₃ ≤ ρ ∧ ρ₄ ≤ ρ ∧ ρ₅ ≤ ρ := by simpa using h1
  obtain ⟨n, hnc, hnn, hn2, hn3, hn4, hn5⟩ := hplanes ρ r5
  refine ⟨fun t => v (ψ t), n, hv.contMDiff.comp ((hψ.contMDiff.comp contMDiff_fst).prodMk
    contMDiff_snd), fun t y => ⟨hv1 _ y, hnn t y⟩, hnc, fun s hs t ht =>
      ⟨congrArg v (hψ1 s hs t ht), hn2 s hs t ht⟩, ?_⟩
  rintro w A φ hw ⟨C₀, hAφ⟩ hA
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  obtain ⟨hΛ1, hΛ2, hΛ3⟩ := hscale ρ w r0 hw
  have hΛ0 (t : ℝ) (y : Y) : 0 ≤ localScale w (ρ ^ 2) t y := (localScale_pos (by positivity)).le
  refine hall hv.contMDiff.continuous hnc (fun t y => ⟨hv1 t y, hv1 _ y, hnn t y⟩) hψ2
    hA.contMDiff_form hA.contMDiff_spinor hAφ hξ1 (fun i => ⟨(hξ i).contMDiff, fun t y j =>
      (hb i j t y).trans ((hL₁ (i, j)).trans k1)⟩) fun i => ?_
  have hξL (i : Option J ⊕ Option (Option (ι × Fin 3))) (t : ℝ) (y : Y) (j : Fin 4) :
      |ξ i t y| ≤ 1 ∧ |VortexSurface.pathDeriv e (ξ i) t y (unit j)| ≤ L :=
    ⟨hξ2 i t y, (hb i j t y).trans ((hL₁ (i, j)).trans l6)⟩
  have hΛL {K' : ℝ} (hK : K₀ ≤ K') (t : ℝ) (y : Y) (hy : y ∈ N.core ∨ y ∉ interior N.carrier) :
      ρ ≤ K' * localScale w (ρ ^ 2) t y :=
    (hΛ2 t y hy).trans (mul_le_mul_of_nonneg_right hK (hΛ0 t y))
  have hA1 {t : ℝ} {y : Y} (hp : (t, y) ∈ Ω₁) := hA.norm_sub_le (t, y) (hΩ hp).1 (hΩ hp).2
  have hint (i : Option (Option (ι × Fin 3))) {t : ℝ} {y : Y}
      (hp : (t, y) ∈ tsupport fun p : ℝ × Y => ξ (.inr i) p.1 p.2) : y ∉ interior N.carrier :=
    fun h => hN' i hp (interior_subset h)
  -- far from the zeros
  have hfar (i : Option (Option (ι × Fin 3))) (hi : tsupport (fun p : ℝ × Y => X i p.1 p.2) ⊆
      simpleRegion T k m m' (S + 3 / 2) (6 / 5 * r) (11 / 20) ∩ {p | d₂ / 3 ≤ ‖σ p.1 p.2‖}) :
      HasPart he u v n K (τ / 4) ρ (ξ (.inr i)) (localScale w (ρ ^ 2)) A φ := by
    refine (hfar hnc hnn hA.contMDiff_form hA.contMDiff_spinor (hξ _).contMDiff (hξL _)
      (fun t y => ⟨hΛ0 t y, (hΛ1 t y).trans (by gcongr)⟩) (fun t y hp => ?_)
        fun t y hp => hA1 hp).mono k5 hρ0.le
    obtain ⟨h2, h3⟩ := hξη i hp
    exact ⟨hΛL l2 t y (.inr (hint i hp)), hχ2 t y h2 (hi h3).1, (hi h3).2⟩
  have hslow' (i : Option (Option (ι × Fin 3))) {K' : ℝ} (hK' : K' ≤ L')
      (h : IsSlowPiece he u v n K' ρ A φ (ξ (.inr i)) ∧ IsThinPiece he u K' ρ A φ (ξ (.inr i))) :
      HasPart he u v n K (τ / 4) ρ (ξ (.inr i)) (localScale w (ρ ^ 2)) A φ :=
    (hslow hnc hA.contMDiff_form hA.contMDiff_spinor (fun t y => ⟨hΛ0 t y, (hΛ1 t y).trans
      (mul_le_mul_of_nonneg_right (l2.trans hL'.1) hρ0.le)⟩) (fun t y hp => hΛL (l2.trans hL'.1) t y
        (.inr (hint i hp))) ⟨h.1.mono hK' hρ0.le, isThinPiece_of_le h.2 hK' hρ0.le⟩).mono k3 hρ0.le
  have hT := hA.toIsTubeStart.mono le_rfl l4
  rcases i with (_ | j) | (_ | _ | ⟨i, j⟩)
  · exact (hcore hv.contMDiff.continuous hnc (fun t y => ⟨hv1 t y, hnn t y⟩) hA.contMDiff_form
      hA.contMDiff_spinor (fun t y => ⟨hΛ0 t y, (hΛ1 t y).trans (by gcongr), fun hy =>
        hΛL l2 t y (.inl hy)⟩) hA.norm_sub_vacuum_le).mono k2 hρ0.le
  · obtain ⟨g, hg⟩ := hA.exists_isNearSlices j
    refine (hchart j hv.contMDiff.continuous hnc hA.contMDiff_form hA.contMDiff_spinor hg
      (fun t p hp => ⟨((hD j).2.2.1 t p hp).trans (by gcongr), fun h => (hn4 j t p hp
        (mem_iUnion.2 ⟨j, h⟩)).trans (by gcongr)⟩) hΛ0 fun t p hp => ?_).mono ((hK₇ j).trans k4)
          hρ0.le
    obtain ⟨h2, h3⟩ := hΛ3 j t p (subset_closure ((hD j).2.1 hp))
    exact ⟨h2.trans (by gcongr), h3.trans (mul_le_mul_of_nonneg_right l2 (hΛ0 _ _))⟩
  · refine hslow' none hL'.2.1 (hnear r3 (hξ (.inr none)).contMDiff (hξL _) (fun p hp => ?_)
      fun t y hp hy => ?_)
    · obtain ⟨h2, h3⟩ := hξη none hp
      obtain ⟨h4, h5⟩ := hXn h3
      exact ⟨(hχ2 p.1 p.2 h2 h4).ge, h5⟩
    · obtain ⟨h2, h3⟩ := hA1 hp
      rw [hΩ₁] at hp
      exact ⟨h2.trans l1, h3.trans l1, (hn3 t y hp.1 hp.2).trans (by gcongr)⟩
  · exact hfar _ hXf
  · obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    · by_cases hi : 1 < k i
      · refine hslow' _ hL'.2.2 (htube i r4 hS1 (by linarith) hr (hrT i) hT (hξ _).contMDiff (hξL _)
          (.inl ⟨hi, fun q hq => ((hXt i).1 (hξη _ hq).2).2, fun s p hs hp =>
            ((hn5 i s p).1 hi hs hp).trans (by gcongr)⟩))
      · exact hfar _ fun p hp => absurd ((hXt i).1 hp).1 hi
    · by_cases hi : 1 < m i
      · refine hslow' _ hL'.2.2 (htube i r4 hS1 (by linarith) hr (hrT i) hT (hξ _).contMDiff (hξL _)
          (.inr (.inl ⟨hi, fun q hq => ((hXt i).2.1 (hξη _ hq).2).2, fun s p hs hp =>
            ((hn5 i s p).2.1 hi hs hp).trans (by gcongr)⟩)))
      · exact hfar _ fun p hp => absurd ((hXt i).2.1 hp).1 hi
    · by_cases hi : 1 < m' i
      · refine hslow' _ hL'.2.2 (htube i r4 hS1 (by linarith) hr (hrT i) hT (hξ _).contMDiff (hξL _)
          (.inr (.inr ⟨hi, fun q hq => ((hXt i).2.2 (hξη _ hq).2).2, fun s p hs hp =>
            ((hn5 i s p).2.2 hi hs hp).trans (by gcongr)⟩)))
      · exact hfar _ fun p hp => absurd ((hXt i).2.2 hp).1 hi

end SeibergWitten.VortexEnd
