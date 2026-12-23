/-
The isotopy of a field that depends on time and has compact support.
-/
import Canon.Lemmas.Manifold.LevelFamily
import Canon.Manifold.CompactIsotopy

/-!
# The isotopy of a field that depends on time

A field on a manifold that depends on time and vanishes outside a compact set at all times has a
flow for all times, an isotopy with compact support.  The field is given on the product of the line
with the manifold, with the first component one.

## Main results

* `Manifold.exists_isotopy_of_timeField`: the isotopy.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- A function that runs with the speed of a cutoff function is a translation where the latter is
one. -/
theorem eq_add_of_hasDerivAt_cutoff {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b)
    {R : ℝ} (h1 : ∀ s ∈ Icc (-R) R, b s = 1) {g : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (b (g t)) t)
    {t : ℝ} (h0 : g 0 ∈ Ioo (-R) R) (ht : g 0 + t ∈ Ioo (-R) R) : g t = g 0 + t := by
  obtain ⟨C, hC⟩ := hb.lipschitzWith_of_hasCompactSupport hc (by simp)
  refine ODE_solution_unique_of_mem_Ioo (v := fun _ => b) (s := fun _ => univ) (K := C)
    (f := g) (g := fun t => g 0 + t) (a := -R - g 0) (b := R - g 0) (t₀ := 0)
    (fun _ _ => hC.lipschitzOnWith) ⟨by linarith [h0.1], by linarith [h0.2]⟩
    (fun s _ => ⟨hg s, mem_univ _⟩) (fun s hs => ⟨?_, mem_univ _⟩) (by simp)
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [h1 _ ⟨by linarith [hs.1], by linarith [hs.2]⟩]
  exact (hasDerivAt_id s).const_add (g 0)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] {W : (p : ℝ × M) → TangentSpace (𝓘(ℝ, ℝ).prod I) p} {K : Set M}

/-- The flow of a field that depends on time, on a bounded interval. -/
theorem exists_timeFlow (hW : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I).tangent ∞
      fun p => (⟨p, W p⟩ : TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M)))
    (h1 : ∀ p, (W p : ℝ × E).1 = 1) (hK : IsCompact K)
    (h0 : ∀ p : ℝ × M, p.2 ∉ K → (W p : ℝ × E).2 = 0) (R : ℝ) :
    ∃ φ θ : ℝ → M → M, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => φ p.1 p.2) ∧
      (∀ t, ContMDiff I I ∞ (θ t)) ∧ (∀ x, φ 0 x = x) ∧ (∀ t, ∀ x ∉ K, φ t x = x) ∧
      (∀ t ∈ Ioo (-R) R, ∀ x, θ t (φ t x) = x ∧ φ t (θ t x) = x) ∧
      ∀ x, IsMIntegralCurveOn (fun t => (t, φ t x)) W (Ioo (-R) R) := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨b, hb, hb1, hb0, -⟩ := exists_contDiff_one_on_Icc (-R) R
  obtain ⟨L, hL, hKL⟩ := exists_compact_superset hK
  obtain ⟨χ, hχ1, hχ0, -⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior I (n := (⊤ : ℕ∞)) hK.isClosed hKL
  have hbc : HasCompactSupport b := .of_support_subset_isCompact (isCompact_Icc (a := -R - 1)
    (b := R + 1)) fun s hs => by_contra fun h => hs (hb0 s h)
  let X : (p : ℝ × M) → TangentSpace (𝓘(ℝ, ℝ).prod I) p := fun p => (b p.1 * χ p.2) • W p
  have hX : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I).tangent ∞
      fun p => (⟨p, X p⟩ : TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M)) :=
    ((hb.contMDiff.comp contMDiff_fst).mul (χ.contMDiff.comp contMDiff_snd)).smul_section hW
  obtain ⟨Θ, hΘ, hΘ0, hΘv, hΘg, -, -, -⟩ := exists_contMDiff_flow hX
    (isCompact_Icc.prod hL : IsCompact (Icc (-R - 1) (R + 1) ×ˢ L))
    (fun p _ => BoundarylessManifold.isInteriorPoint) fun p hp => by
      have h : b p.1 * χ p.2 = 0 := by
        by_cases h : p.1 ∈ Icc (-R - 1) (R + 1)
        · rw [hχ0 p.2 fun h' => hp ⟨h, h'⟩, mul_zero]
        · rw [hb0 _ h, zero_mul]
      exact (congrArg (· • W p) h).trans (zero_smul ℝ _)
  have hX0 : ∀ p : ℝ × M, p.2 ∉ K → (X p : ℝ × E).2 = 0 := fun p hp =>
    (congrArg ((b p.1 * χ p.2) • ·) (h0 p hp)).trans (smul_zero _)
  -- the points outside the compact set do not move
  have hout : ∀ a s, ∀ x ∉ K, (Θ s (a, x)).2 = x := fun a s x hx => by
    have h := snd_eq_of_isMIntegralCurve hK.isClosed hX0 (hΘv (a, x)) (t₀ := 0)
      (by rwa [hΘ0]) s
    rwa [hΘ0] at h
  have hin : ∀ a s, ∀ x ∈ K, (Θ s (a, x)).2 ∈ K := fun a s x hx => by
    by_contra h
    have h' := snd_eq_of_isMIntegralCurve hK.isClosed hX0 (hΘv (a, x)) h 0
    rw [hΘ0] at h'
    exact h (h' ▸ hx)
  have htime : ∀ a s, ∀ x ∈ K, a ∈ Ioo (-R) R → a + s ∈ Ioo (-R) R →
      Θ s (a, x) = (a + s, (Θ s (a, x)).2) := fun a s x hx ha hs => by
    have h := eq_add_of_hasDerivAt_cutoff hb hbc hb1 (g := fun s => (Θ s (a, x)).1)
      (fun t => (IsotopyFlow.hasDerivAt_fst_of_isMIntegralCurve (hΘv (a, x)) t).congr_deriv ?_)
      (t := s) (by simpa [hΘ0] using ha) (by simpa [hΘ0] using hs)
    · simp only [hΘ0] at h
      exact Prod.ext h rfl
    · have h2 : χ (Θ t (a, x)).2 = 1 := hχ1.self_of_nhdsSet _ (hin a t x hx)
      change b (Θ t (a, x)).1 * χ (Θ t (a, x)).2 * (W (Θ t (a, x)) : ℝ × E).1 = _
      rw [h2, h1, mul_one, mul_one]
  refine ⟨fun t x => (Θ t (0, x)).2, fun t x => (Θ (-t) (t, x)).2,
    contMDiff_snd.comp (hΘ.comp (contMDiff_fst.prodMk (contMDiff_const.prodMk contMDiff_snd))),
    fun t => contMDiff_snd.comp (hΘ.comp (contMDiff_const.prodMk
      (contMDiff_const.prodMk contMDiff_id))), fun x => congrArg Prod.snd (hΘ0 (0, x)),
    fun t x hx => hout 0 t x hx,
    fun t ht x => ?_, fun x t ht => ?_⟩
  · have hR : (0 : ℝ) ∈ Ioo (-R) R := ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
    by_cases hx : x ∈ K
    · have h2 := htime 0 t x hx hR (by rwa [zero_add])
      have h3 := htime t (-t) x hx ht (by rwa [add_neg_cancel])
      rw [zero_add] at h2
      rw [add_neg_cancel] at h3
      constructor
      · change (Θ (-t) (t, (Θ t (0, x)).2)).2 = x
        rw [← h2, ← hΘg, neg_add_cancel, hΘ0]
      · change (Θ t (0, (Θ (-t) (t, x)).2)).2 = x
        rw [← h3, ← hΘg, add_neg_cancel, hΘ0]
    · simp only [hout _ _ x hx, and_self]
  · have hR : (0 : ℝ) ∈ Ioo (-R) R := ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
    refine HasMFDerivAt.hasMFDerivWithinAt ?_
    by_cases hx : x ∈ K
    · have h2 : ∀ s ∈ Ioo (-R) R, Θ s (0, x) = (s, (Θ s (0, x)).2) := fun s hs => by
        have h := htime 0 s x hx hR (by rwa [zero_add])
        rwa [zero_add] at h
      have h3 := (hΘv (0, x) t).congr_of_eventuallyEq (f₁ := fun s => (s, (Θ s (0, x)).2))
        (eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs => (h2 s hs).symm)
      refine h3.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
      change (1 : ℝ) • (b (Θ t (0, x)).1 * χ (Θ t (0, x)).2) • (W (Θ t (0, x)) : ℝ × E) =
        (1 : ℝ) • (W (t, (Θ t (0, x)).2) : ℝ × E)
      have h4 : χ (Θ t (0, x)).2 = 1 := hχ1.self_of_nhdsSet _ (hin 0 t x hx)
      have h5 : b (Θ t (0, x)).1 = 1 := by
        rw [h2 t ht]
        exact hb1 t ⟨ht.1.le, ht.2.le⟩
      rw [h4, h5, one_mul, one_smul ℝ (W (Θ t (0, x)) : ℝ × E), ← h2 t ht]
    · have h2 : (fun s : ℝ => (s, (Θ s (0, x)).2)) = fun s => (s, x) :=
        funext fun s => by rw [hout 0 s x hx]
      have h3 := (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) t).prodMk
        (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := I) x t)
      rw [h2]
      refine h3.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
      change ((1 : ℝ), (0 : E)) = (1 : ℝ) • (W (t, x) : ℝ × E)
      rw [one_smul]
      exact Prod.ext (h1 (t, x)).symm (h0 (t, x) hx).symm

/-- **The isotopy of a field that depends on time** and vanishes outside a compact set. -/
theorem exists_isotopy_of_timeField
    (hW : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I).tangent ∞
      fun p => (⟨p, W p⟩ : TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M)))
    (h1 : ∀ p, (W p : ℝ × E).1 = 1) (hK : IsCompact K)
    (h0 : ∀ p : ℝ × M, p.2 ∉ K → (W p : ℝ × E).2 = 0) :
    ∃ ψ : ℝ → M ≃ₘ^∞⟮I, I⟯ M, IsCompactlySupportedIsotopy I ψ ∧
      (∀ x, IsMIntegralCurve (fun t => (t, ψ t x)) W) ∧
      ∀ x, (∀ t, (W (t, x) : ℝ × E).2 = 0) → ∀ t, ψ t x = x := by
  choose φ θ hφ hθ hφ0 hφK hφθ hφW using exists_timeFlow hW h1 hK h0
  have hmem : ∀ t : ℝ, t ∈ Ioo (-(|t| + 1)) (|t| + 1) := fun t =>
    ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  -- an integral curve from the time zero is a line of each of these flows
  have huniq : ∀ {R r : ℝ} {γ : ℝ → M}, IsMIntegralCurveOn (fun t => (t, γ t)) W (Ioo (-r) r) →
      ∀ {t}, t ∈ Ioo (-r) r → t ∈ Ioo (-R) R → φ R t (γ 0) = γ t := fun {R r γ} h {t} hr hR => by
    have h2 : ∀ s ∈ Ioo (-r) r ∩ Ioo (-R) R, s ∈ Ioo (-min r R) (min r R) := fun s hs =>
      ⟨neg_lt.1 (lt_min (neg_lt.1 hs.1.1) (neg_lt.1 hs.2.1)), lt_min hs.1.2 hs.2.2⟩
    have h3 := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (t₀ := 0)
      (h2 0 ⟨⟨by linarith [hr.1, hr.2], by linarith [hr.1, hr.2]⟩,
        by linarith [hR.1, hR.2], by linarith [hR.1, hR.2]⟩) (hW.of_le (by simp))
      ((hφW R (γ 0)).mono
        (Ioo_subset_Ioo (neg_le_neg (min_le_right r R)) (min_le_right r R)))
      (h.mono (Ioo_subset_Ioo (neg_le_neg (min_le_left r R)) (min_le_left r R)))
      (by simp [hφ0]) (h2 t ⟨hr, hR⟩)
    exact congrArg Prod.snd h3
  have hψ : ∀ {R t x}, t ∈ Ioo (-R) R → φ (|t| + 1) t x = φ R t x := fun {R t x} ht => by
    have h2 := huniq (hφW R x) ht (hmem t)
    rwa [hφ0] at h2
  let ψ : ℝ → M ≃ₘ^∞⟮I, I⟯ M := fun t =>
    { toFun := φ (|t| + 1) t
      invFun := θ (|t| + 1) t
      left_inv := fun x => (hφθ _ t (hmem t) x).1
      right_inv := fun x => (hφθ _ t (hmem t) x).2
      contMDiff_toFun := (hφ (|t| + 1)).comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hθ _ t }
  refine ⟨ψ, ⟨fun p => ?_, Diffeomorph.ext fun x => hφ0 _ x, K, hK, fun t x hx => hφK _ t x hx⟩,
    fun x t => ?_, fun x hx t => ?_⟩
  · refine (hφ (|p.1| + 1) p).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds (hmem p.1)] with q hq
    exact hψ hq
  · have h2 := (hφW (|t| + 1) x t (hmem t)).hasMFDerivAt (Ioo_mem_nhds (hmem t).1 (hmem t).2)
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (hmem t).1 (hmem t).2] with s hs
    exact Prod.ext rfl (hψ hs)
  · refine huniq (γ := fun _ => x) (fun s _ => HasMFDerivAt.hasMFDerivWithinAt ?_) (hmem t) (hmem t)
    refine ((hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) s).prodMk (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := I)
      x s)).congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
    change ((1 : ℝ), (0 : E)) = (1 : ℝ) • (W (s, x) : ℝ × E)
    rw [one_smul]
    exact Prod.ext (h1 (s, x)).symm (hx s).symm

end Manifold
