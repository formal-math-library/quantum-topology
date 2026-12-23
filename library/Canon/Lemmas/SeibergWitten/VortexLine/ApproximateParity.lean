/-
The extended Hessian at approximate solutions respects the parity near the orbits.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Solvable
import Canon.Lemmas.SeibergWitten.VortexLine.ApproximateOperator
import Canon.Lemmas.SeibergWitten.VortexLine.NearApproximate
import Canon.Lemmas.SeibergWitten.VortexLine.OddField

/-!
# The parity at approximate solutions

At an approximate solution of the Seiberg-Witten equations near vortices along closed orbits the
extended Hessian is, near the orbits, the sum of an operator that respects the parity of pairs and
of a bounded one. It is large on even fields and on fields away from the orbits.

## Main result

* `SeibergWitten.VortexLine.exists_isParityOperator`: the extended Hessian and the parity.
-/

open Complex Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.PlaneVortex
open FarTopology.InstantonClosed (FrameFields jetNorm jetNorm_nonneg meanNorm)
open scoped ContDiff Manifold Topology

noncomputable section

namespace SeibergWitten.VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ} {κ : ℝ}
  [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {ι : Type*} [Fintype ι] {T : ι → LinearTube e} {q α : ι → ℂ → ℂ} {d : ι → ℕ}

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The term of order zero of the extended Hessian in a tube. -/
theorem LinearTube.IsAdapted.sliceTerm_eq {T : LinearTube e} (hT : T.IsAdapted he u v b)
    (w : MonopoleFloer.Field Y) {p : ℝ × ℂ} (hp : ‖p.2‖ < T.radius) (V : SpinorPair) :
    sliceTerm u w he (T p) V =
      sliceTerm u 0 he (T p) V + pairTerm (extendedSection (0, w) (T p)) V := by
  rw [sliceTerm_eq_add, hT.direction_eq p hp, pairTerm_apply, extendedSection_apply]
  simp

/-- Even fields near the orbits. -/
theorem exists_le_norm_of_parity (hT : ∀ i, (T i).IsAdapted he u v b)
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hκ : 0 < κ) (h : ∀ i, IsFramed κ (d i) (q i) (α i))
    {η : ι → ℝ → ℂ → EuclideanSpace ℂ (Fin 2)} (hη : ∀ i, IsDecaying (η i)) {n : ι → ℕ}
    (m : ∀ i, Module.Basis (Fin (n i)) ℂ (zeroModes κ (q i) (α i)))
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hu0 : ∀ y, u y ≠ 0)
    (x : MonopoleFloer.Field Y) (C : ℝ) : ∃ K ρ₀ : ℝ, 0 ≤ K ∧ ∀ ρ, ρ₀ ≤ ρ → ∀ w
      (hw : IsApproximate T κ q α x η C ρ w) (Z : FrameFields he SpinorPair),
      (∀ y, parity (Z y) = Z y) → (∀ y ∉ tsupport (innerCutoff T), Z y = 0) →
        ρ * ‖Z‖ + jetNorm e 1 Z ≤ K * ‖sliceOperator hn isSmoothMap_zero hw.smooth Z‖ := by
  have hq (i : ι) : ∃ C, ∀ z, ‖q i z‖ ≤ C := by
    obtain ⟨C, hC⟩ := (h i).exists_connection_le 0
    exact ⟨C, fun z => by simpa using (hC z).1⟩
  obtain ⟨ε, R₀, hε, h1⟩ := exists_le_sliceOperator_add_mode hT hd hκ (fun i => (h i).isVortex) hq m
    hn hu0
  obtain ⟨R, ρ₁, hR, -, h4⟩ := IsApproximate.exists_forall (T := T) (κ := κ) (q := q) (α := α) hη x
    C R₀ hε
  obtain ⟨c, ρ₀, hc, h3⟩ := h1 R hR
  refine ⟨√(2 / c), max 0 (max ρ₀ ρ₁), by positivity, fun ρ hρ w hw Z hZ _ => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨h5, h6⟩ := h4 ρ hρ.2.2 w hw
  have h7 (y : Y) : firstPart (Z y) = 0 := by
    have h8 := congrArg firstPart (hZ y)
    rw [← pairValue_parts (Z y), parity_pairValue, firstPart_pairValue, firstPart_pairValue] at h8
    have h9 : (2 : ℂ) • firstPart (Z y) = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← h8]
      exact neg_add_cancel _
    exact (smul_eq_zero.1 h9).resolve_left two_ne_zero
  have h8 := h3 ρ hρ.2.1 w hw.smooth Z (fun i _ => 0) h5 h6
    (fun i => ⟨continuous_const, fun _ => rfl⟩) fun i t j => by simp [h7]
  have h9 (i : ι) (y : Y) : (T i).extend ((T i).firstField ρ fun t =>
      ∑ j, (0 : Fin (n i) → ℂ) j • (m i j : ℂ → EuclideanSpace ℂ (Fin 2))) y = 0 := by
    have h10 : ((T i).firstField ρ fun t =>
        ∑ j, (0 : Fin (n i) → ℂ) j • (m i j : ℂ → EuclideanSpace ℂ (Fin 2))) = 0 := by
      funext p
      simp [LinearTube.firstField, pairValue_zero]
    rw [h10, LinearTube.extend]
    simp
  simp only [h9, Finset.sum_const_zero, add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, intervalIntegral.integral_zero] at h8
  rw [← FrameFields.norm_eq] at h8
  have h10 : 0 ≤ jetNorm e 1 Z := jetNorm_nonneg _ _
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀ hc]
  nlinarith [sq_nonneg (ρ * ‖Z‖ - jetNorm e 1 Z)]

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The points near the orbits. -/
theorem exists_notMem_image (T : ι → LinearTube e)
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (R : ℝ) :
    ∃ ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ → ∀ y, innerCutoff T y ≠ 1 → ∀ i, y ∉ (T i).image (R / ρ) := by
  obtain ⟨r, hr, hr'⟩ : ∃ r : ℝ, 0 < r ∧ ∀ i, r ≤ (T i).radius := by
    have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ ∀ i, r ≤ (T i).radius :=
      Filter.Eventually.and self_mem_nhdsWithin (Filter.eventually_all.2 fun i =>
        Filter.mem_of_superset (Ioc_mem_nhdsGT (T i).radius_pos) fun _ h => h.2)
    exact h1.exists
  refine ⟨1 + 9 * |R| / r, fun ρ hρ y hy i hi => hy (innerCutoff_eq_one hd (i := i) ?_)⟩
  obtain ⟨p, hp, rfl⟩ := hi
  refine ⟨p, (show ‖p.2‖ < R / ρ from hp).trans_le ?_, rfl⟩
  have h1 : 0 ≤ 9 * |R| / r := by positivity
  have h2 := (div_le_iff₀ hr).1 (show 9 * |R| / r ≤ ρ by linarith)
  rw [div_le_iff₀ (by linarith)]
  nlinarith [hr' i, le_abs_self R]

/-- Fields away from the orbits. -/
theorem exists_le_norm_of_innerCutoff
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hκ : 0 < κ) {η : ι → ℝ → ℂ → EuclideanSpace ℂ (Fin 2)} (hη : ∀ i, IsDecaying (η i))
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hu0 : ∀ y, u y ≠ 0)
    (x : MonopoleFloer.Field Y) (C : ℝ) : ∃ K ρ₀ : ℝ, 0 ≤ K ∧ ∀ ρ, ρ₀ ≤ ρ → ∀ w
      (hw : IsApproximate T κ q α x η C ρ w) (F : FrameFields he SpinorPair),
      (∀ y, innerCutoff T y = 1 → F y = 0) →
        ρ * ‖F‖ ≤ K * ‖sliceOperator hn isSmoothMap_zero hw.smooth F‖ := by
  obtain ⟨ε, c, s₀, hε, hc, h1⟩ := exists_le_sliceOperator_of_massive (he := he) hn hu0
  have hκ' : 0 < √(2 * κ) := by positivity
  obtain ⟨R, ρ₁, -, -, h3⟩ := IsApproximate.exists_forall (T := T) (κ := κ) (q := q) (α := α) hη x
    C 0 (show 0 < min (ε * √(2 * κ)) (ε * (2 * κ)) by positivity)
  obtain ⟨ρ₂, h4⟩ := exists_notMem_image T hd R
  refine ⟨√(1 / (2 * κ * c)), max 0 (max (s₀ / √(2 * κ)) (max ρ₁ ρ₂)), by positivity,
    fun ρ hρ w hw F hF => ?_⟩
  simp only [max_le_iff] at hρ
  have hs : s₀ ≤ ρ * √(2 * κ) := (div_le_iff₀ hκ').1 hρ.2.1
  have h5 := h1 (ρ * √(2 * κ)) hs w hw.smooth F fun y hy => by
    obtain ⟨a1, a2, a3⟩ := (h3 ρ hρ.2.2.1 w hw).2 y (h4 ρ hρ.2.2.2 y fun h => hy (hF y h))
    refine ⟨a1, a2.trans ?_, fun k => (a3 k).trans ?_⟩
    · have := mul_le_mul_of_nonneg_right (min_le_left (ε * √(2 * κ)) (ε * (2 * κ))) hρ.1
      linarith
    · have := mul_le_mul_of_nonneg_right (min_le_right (ε * √(2 * κ)) (ε * (2 * κ))) (sq_nonneg ρ)
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      linarith
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), one_div, inv_mul_eq_div,
    le_div_iff₀ (by positivity)]
  rw [mul_pow, Real.sq_sqrt (by positivity)] at h5
  nlinarith [mul_nonneg hc.le (sq_nonneg (jetNorm e 1 F))]

/-- **The extended Hessian at approximate solutions** respects the parity near the orbits. -/
theorem exists_isParityOperator (hT : ∀ i, (T i).IsAdapted he u v b)
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hκ : 0 < κ) (h : ∀ i, IsFramed κ (d i) (q i) (α i))
    {η : ι → ℝ → ℂ → EuclideanSpace ℂ (Fin 2)} (hη : ∀ i, IsDecaying (η i)) {n : ι → ℕ}
    (m : ∀ i, Module.Basis (Fin (n i)) ℂ (zeroModes κ (q i) (α i)))
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hu0 : ∀ y, u y ≠ 0)
    (x : MonopoleFloer.Field Y) (C : ℝ) : ∃ K ρ₀ : ℝ, 0 ≤ K ∧ ∀ ρ, ρ₀ ≤ ρ → ∀ w
      (hw : IsApproximate T κ q α x η C ρ w), IsParityOperator K ρ (innerCutoff T)
        (oddField T κ q α ρ) (sliceTerm u w he)
          (sliceOperator (he := he) hn isSmoothMap_zero hw.smooth) := by
  obtain ⟨K₁, ρ₁, hK₁, h1⟩ := exists_le_norm_of_parity hT hd hκ h hη m hn hu0 x C
  obtain ⟨K₂, ρ₂, hK₂, h2⟩ := exists_le_norm_of_innerCutoff (q := q) (α := α) hd hκ hη hn hu0 x C
  obtain ⟨K₃, hK₃, h3⟩ := exists_norm_oddField_le he hd h
  obtain ⟨K₄, hK₄, h4⟩ := exists_norm_sub_vortex_le (T := T) (x := x) h hη C
  have hf := contMDiff_totalSpace_of_isLocalFrameOn he
  have h5 := fun k => isCompact_univ.exists_bound_of_continuousOn
    (contMDiff_frameDeriv (hf k) (contMDiff_innerCutoff (T := T) he)).continuous.continuousOn
  choose K₅ hK₅ using h5
  have hZ : Continuous (sliceTerm u 0 he) := (contMDiff_sliceTerm_of_direction hn (x := 0)
    ⟨contMDiff_const, contMDiff_const⟩).continuous
  obtain ⟨K₆, hK₆⟩ := (isCompact_range (hZ.norm (E := SpinorPair →L[ℝ] SpinorPair))).bddAbove
  have h5 : 0 ≤ ∑ k, |K₅ k| := by positivity
  have h6 := abs_nonneg K₆
  refine ⟨K₁ + K₂ + K₃ + 2 * K₄ + ∑ k, |K₅ k| + |K₆|, max 1 (max ρ₁ ρ₂), by positivity,
    fun ρ hρ w hw => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨h7, h8⟩ := h3 ρ (by linarith)
  exact {
    coe_apply := coe_sliceOperator_zero hn hw.smooth
    contMDiff_cutoff := contMDiff_innerCutoff he
    cutoff_mem := innerCutoff_mem hd
    abs_frameDeriv_le k y := by
      have h9 := Finset.single_le_sum (f := fun k => |K₅ k|) (fun k _ => abs_nonneg _)
        (Finset.mem_univ k)
      have h10 := (hK₅ k y trivial).trans (le_abs_self _)
      rw [Real.norm_eq_abs] at h10
      linarith
    contMDiff_field := h7
    parity_field y := (h8 y).1
    norm_field_le y := by
      have h9 : K₃ * ρ ≤ (K₁ + K₂ + K₃ + 2 * K₄ + ∑ k, |K₅ k| + |K₆|) * ρ :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      exact ⟨(h8 y).2.1.trans h9, (h8 y).2.2.trans h9⟩
    norm_sub_le y hy V := by
      obtain ⟨i, p, hp, rfl⟩ := exists_of_mem_tsupport_innerCutoff hd hy
      have hr := (T i).radius_pos
      have h9 : oddField T κ q α ρ (T i p) =
          pairValue !₂[ρ * q i (ρ * p.2), ρ * √(2 * κ) * α i (ρ * p.2)] 0 := by
        refine (sum_extend_apply (F := fun i => (T i).firstField ρ fun _ z =>
          !₂[q i z, √(2 * κ) * α i z]) hd (fun _ _ => rfl) (by linarith)).trans ?_
        rw [LinearTube.firstField, (T i).cutoff_eq_one (by linarith), mul_one]
        refine (map_smul pairEquiv ρ (!₂[q i (ρ * p.2), √(2 * κ) * α i (ρ * p.2)],
          (0 : EuclideanSpace ℂ (Fin 2)))).symm.trans ?_
        rw [Prod.smul_mk, smul_zero]
        refine congrArg (fun x => pairValue x 0) ?_
        ext k
        fin_cases k <;> simp [mul_assoc]
      have h10 := h4 ρ hρ.1 w hw i p (by linarith)
      rw [(hT i).sliceTerm_eq w (by linarith), h9, add_sub_assoc, ← _root_.sub_apply, ← map_sub]
      have h11 : ‖sliceTerm u 0 he (T i p) V‖ ≤ |K₆| * ‖V‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right ((hK₆ ⟨_, rfl⟩).trans (le_abs_self _)) (norm_nonneg _))
      refine (norm_add_le _ _).trans ((add_le_add h11 ((norm_pairTerm_le _ _).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h10 two_pos.le)
          (norm_nonneg _)))).trans ?_)
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    le_even Z hZ h0 := (h1 ρ hρ.2.1 w hw Z hZ h0).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    le_off F hF := (h2 ρ hρ.2.2 w hw F hF).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) }

end SeibergWitten.VortexLine
