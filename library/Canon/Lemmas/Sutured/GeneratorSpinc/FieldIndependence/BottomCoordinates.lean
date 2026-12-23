/-
The depth and the coordinate across the annuli near the bottom of a sutured manifold.
-/
import Canon.Lemmas.Manifold.HalfLineField
import Canon.Lemmas.Manifold.HalfSpaceBoundaryCollar
import Canon.Lemmas.Manifold.NormalisedField
import Canon.Lemmas.Manifold.PlaneToHalfCylinder
import Canon.Lemmas.Sutured.BoundaryHeight

/-!
# Coordinates near the bottom

On a sutured manifold without tori there are smooth functions `X`, the depth below the boundary,
and `T`, equal to the saturated collar coordinate on the annuli and at most `-1` exactly on `R₋`
along the boundary.  Every smooth function is, near the boundary, bounded below by a value at a
boundary point of equal `T` less a multiple of `X`.

## Main results

* `Sutured.SuturedManifold.exists_bottomCoordinates`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Sutured

attribute [local instance] boundaryCharts isManifold_boundaryCharts

open Manifold (halfLineCoord halfLineMk halfLineInward)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}

/-- **The coordinates near the bottom.** -/
theorem SuturedManifold.exists_bottomCoordinates (γ : SuturedManifold o) (hT : γ.tori = ∅) :
    ∃ X T : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ X ∧ ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ T ∧
      (∀ q, 0 ≤ X q) ∧ (∀ q, X q = 0 ↔ q ∈ (𝓡∂ 3).boundary M) ∧
      (∀ q ∈ (𝓡∂ 3).boundary M, T q ≤ -1 ↔ q ∈ γ.rMinus) ∧
      (∀ q ∈ γ.rMinus, T q = -1 → ∃ i z, q = γ.collar i (z, -1)) ∧
      (∀ q ∈ γ.rPlus, 1 ≤ T q) ∧ (∀ i p, T (γ.collar i p) = Profile.saturate p.2) ∧
      (∀ q ∈ (𝓡∂ 3).boundary M, ∃ r : ℝ, 0 < r ∧ ∀ u : TangentSpace (𝓡∂ 3) q,
        (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) X q u) =
          r * (show EuclideanSpace ℝ (Fin 3) from u) 0) ∧
      ∀ h : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ h →
        ∃ (C : ℝ) (U : Set M), IsOpen U ∧ (𝓡∂ 3).boundary M ⊆ U ∧
          ∀ q ∈ U, ∃ y ∈ (𝓡∂ 3).boundary M, T y = T q ∧ h y - C * X q ≤ h q := by
  classical
  obtain ⟨Tb, -, hTs, -, hTc, -, -, hTp', hTm', hTe, -, -⟩ := γ.exists_boundaryCoordinate hT
  obtain ⟨c, hc, hco, hc0, -⟩ := Manifold.exists_collar_boundary_halfSpace (m := 2) (M := M)
  change EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → M at c
  change IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ c at hc
  have : CompactSpace ((𝓡∂ 3).boundary M) := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 3) (M := M) (n := ∞) (by simp)).isCompact
  let P := EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M
  let x : P → ℝ := fun p => halfLineCoord p.1
  have hx : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ x :=
    Manifold.contMDiff_halfLineCoord.comp contMDiff_fst
  have hx0 : ∀ p : P, 0 ≤ x p := fun p => Manifold.halfLineCoord_nonneg _
  let ρ : ℝ → ℝ := fun r => 1 - Real.smoothTransition (2 * r - 1)
  have hρs : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ (ρ ∘ x) :=
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const))).contMDiff.comp hx
  have hρ1 : ∀ r, r ≤ 1 / 2 → ρ r = 1 := fun r hr => by
    simp only [ρ, Real.smoothTransition.zero_of_nonpos (show 2 * r - 1 ≤ 0 by linarith), sub_zero]
  have hρ0 : ∀ r, 1 ≤ r → ρ r = 0 := fun r hr => by
    simp only [ρ, Real.smoothTransition.one_of_one_le (show 1 ≤ 2 * r - 1 by linarith), sub_self]
  let K : Set P := (halfLineMk '' Icc 0 1) ×ˢ univ
  have hK : IsCompact K :=
    (isCompact_Icc.image Manifold.continuous_halfLineMk).prod isCompact_univ
  have hKρ : ∀ p ∉ K, ρ (x p) = 0 := fun p hp => hρ0 _ (le_of_lt (not_le.1 fun h =>
    hp ⟨⟨x p, ⟨hx0 p, h⟩, Manifold.halfLineMk_coord _⟩, mem_univ _⟩))
  let FX : P → ℝ := fun p => ρ (x p) * (x p - 1)
  let FT : P → ℝ := fun p => ρ (x p) * Tb p.2
  have hFX : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ FX := hρs.mul (hx.sub contMDiff_const)
  have hFT : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ FT := hρs.mul (hTs.comp contMDiff_snd)
  let X : M → ℝ := fun q => 1 + extend c FX 0 q
  let T : M → ℝ := extend c FT 0
  have hXs : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ X := contMDiff_const.add
    (Manifold.contMDiff_extend_zero hc hco.injective hFX hK fun p hp => by simp [FX, hKρ p hp])
  have hTs' : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ T :=
    Manifold.contMDiff_extend_zero hc hco.injective hFT hK fun p hp => by simp [FT, hKρ p hp]
  have hXc : ∀ p : P, x p < 1 / 2 → X (c p) = x p ∧ T (c p) = Tb p.2 := fun p hp => by
    simp [X, T, FX, FT, hco.injective.extend_apply, hρ1 _ hp.le]
  have hbd : ∀ y : (𝓡∂ 3).boundary M, X y = 0 ∧ T y = Tb y := fun y => by
    have h0 : x (halfLineMk 0, y) = 0 := by simp [x]
    have := hXc (halfLineMk 0, y) (by rw [h0]; norm_num)
    rwa [hc0, h0] at this
  have hXnn : ∀ q, 0 ≤ X q ∧ (X q = 0 → q ∈ (𝓡∂ 3).boundary M) := fun q => by
    by_cases hq : q ∈ range c
    · obtain ⟨p, rfl⟩ := hq
      obtain ⟨h1, h2⟩ : 0 ≤ ρ (x p) ∧ ρ (x p) ≤ 1 :=
        ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
          sub_le_self _ (Real.smoothTransition.nonneg _)⟩
      have he : X (c p) = ρ (x p) * x p + (1 - ρ (x p)) := by
        simp only [X, FX, hco.injective.extend_apply]; ring
      refine ⟨by rw [he]; exact add_nonneg (mul_nonneg h1 (hx0 p)) (by linarith), fun h => ?_⟩
      rw [he] at h
      obtain ⟨h3, h4⟩ := (add_eq_zero_iff_of_nonneg (mul_nonneg h1 (hx0 p)) (by linarith)).1 h
      have hp : p.1 = halfLineMk 0 := by
        rw [← Manifold.halfLineMk_coord p.1]
        exact congrArg halfLineMk ((mul_eq_zero.1 h3).resolve_left (by linarith))
      rw [show p = (halfLineMk 0, p.2) from Prod.ext hp rfl, hc0]
      exact p.2.2
    · simp [X, extend_apply' _ _ _ hq]
  refine ⟨X, T, hXs, hTs', fun q => (hXnn q).1, fun q => ⟨(hXnn q).2, fun hq => (hbd ⟨q, hq⟩).1⟩,
    fun q hq => ⟨fun h => ?_, fun h => (hbd ⟨q, hq⟩).2.trans_le (hTm' ⟨q, hq⟩ h)⟩,
    fun q hq h => ?_, fun q hq => ?_, fun i p => ?_, fun q hq => ?_, fun h hh => ?_⟩
  · rw [(hbd ⟨q, hq⟩).2] at h
    by_contra hm
    have hb := γ.boundary_eq.subset hq
    rw [hT, union_empty] at hb
    rcases hb with (hp | hm') | ha
    · linarith [hTp' ⟨q, hq⟩ hp]
    · exact hm hm'
    · obtain ⟨i, p, hp, hpq⟩ := mem_iUnion.1 ha
      rw [show (⟨q, hq⟩ : (𝓡∂ 3).boundary M) = γ.collarToBoundary i p from Subtype.ext hpq.symm,
        hTc, Profile.saturate_of_abs_le (abs_le.2 ⟨by linarith [hp.1], by linarith [hp.2]⟩)] at h
      linarith [hp.1]
  · have hqb : q ∈ (𝓡∂ 3).boundary M := γ.boundary_eq.superset (Or.inl (Or.inl (Or.inr hq)))
    rw [(hbd ⟨q, hqb⟩).2] at h
    obtain ⟨i, z, he | he⟩ := hTe ⟨q, hqb⟩ (by rw [h]; norm_num)
    · exact ⟨i, z, he⟩
    · exfalso
      have := (γ.mem_rMinus_iff i (z, 1)).1 (show γ.collar i (z, 1) ∈ γ.rMinus from he ▸ hq)
      linarith
  · have hqb : q ∈ (𝓡∂ 3).boundary M := γ.boundary_eq.superset (Or.inl (Or.inl (Or.inl hq)))
    rw [(hbd ⟨q, hqb⟩).2]
    exact hTp' ⟨q, hqb⟩ hq
  · exact (hbd (γ.collarToBoundary i p)).2.trans (hTc i p)
  · obtain ⟨hA, hB⟩ := apply_zero_collar_velocity_pos hc hc0 ⟨q, hq⟩
    set p : P := (halfLineMk 0, ⟨q, hq⟩)
    have hcp : c p = q := hc0 _
    let D : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) c p
    set A := D (halfLineInward, 0) 0
    refine ⟨A⁻¹, inv_pos.2 hA, fun u => ?_⟩
    obtain ⟨⟨e, e'⟩, he⟩ := ((hc p).mfderivToContinuousLinearEquiv (by simp)).surjective
      (show TangentSpace (𝓡∂ 3) (c p) from (show EuclideanSpace ℝ (Fin 3) from u))
    change D (e, e') = (show EuclideanSpace ℝ (Fin 3) from u) at he
    have hsplit : e = e 0 • halfLineInward := by
      ext k; fin_cases k; simp [halfLineInward]
    have h0 : (show EuclideanSpace ℝ (Fin 3) from u) 0 = e 0 * A := by
      rw [← he, show ((e, e') : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) =
        e 0 • (halfLineInward, 0) + (0, e') by simpa using hsplit, map_add, map_smul,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, show D (0, e') 0 = 0 from hB e', add_zero]
    have hev : X ∘ c =ᶠ[𝓝 p] x := by
      filter_upwards [hx.continuous.continuousAt.eventually
        (eventually_lt_nhds (show x p < 1 / 2 by simp [p, x]))] with r hr
      exact (hXc r hr).1
    have h1 := mfderiv_comp_apply p ((hXs (c p)).mdifferentiableAt (by simp))
      ((hc.contMDiff p).mdifferentiableAt (by simp)) (e, e')
    have hd : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ) x p
        ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp
          (ContinuousLinearMap.fst ℝ _ (EuclideanSpace ℝ (Fin 2)))) :=
      (Manifold.hasMFDerivAt_halfLineCoord p.1).comp p (hasMFDerivAt_fst p)
    rw [hev.mfderiv_eq, hd.mfderiv] at h1
    have h2 : (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) X (c p) (D (e, e'))) = e 0 := h1.symm
    rw [he, hcp] at h2
    rw [h2, h0, mul_left_comm, inv_mul_cancel₀ (show A ≠ 0 from hA.ne'), mul_one]
  · -- the derivative along the depth is bounded on the collar
    let H : P → ℝ := fun p => h (c p)
    have hH : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ H := hh.comp hc.contMDiff
    let D : P → ℝ := fun p => show ℝ from
      mfderiv ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ) H p (halfLineInward, 0)
    have hD : Continuous D := (contMDiffOn_univ.1 (Manifold.contMDiffOn_mfderiv_apply_field hH
      (Manifold.contMDiff_halfLineInward_prod (J := 𝓡 2)).contMDiffOn)).continuous
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hD.continuousOn
    refine ⟨C, c '' {p | x p < 1 / 2}, hco.isOpenMap _ (isOpen_lt hx.continuous continuous_const),
      fun q hq => ⟨(halfLineMk 0, ⟨q, hq⟩), by simp [x], hc0 _⟩, ?_⟩
    rintro _ ⟨⟨r, y⟩, hp, rfl⟩
    refine ⟨y, y.2, (hbd y).2.trans (hXc _ hp).2.symm, ?_⟩
    rw [(hXc _ hp).1]
    have hder : ∀ s ∈ Icc (0 : ℝ) (x (r, y)), HasDerivWithinAt (fun s => H (halfLineMk s, y))
        (D (halfLineMk s, y)) (Icc 0 (x (r, y))) s := fun s hs => by
      have h1 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod (𝓡 2))
          (fun s => ((halfLineMk s, y) : P)) (Ici 0) s
          (((ContinuousLinearMap.id ℝ ℝ).smulRight halfLineInward).prod 0) :=
        ⟨((Manifold.hasMFDerivWithinAt_halfLineMk hs.1).1.prodMk continuousWithinAt_const),
          (Manifold.hasMFDerivWithinAt_halfLineMk hs.1).2.prodMk
            ((hasMFDerivWithinAt_const y (Ici (0 : ℝ)) s (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 2)).2)⟩
      have h2 := ((hH _).mdifferentiableAt (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt s h1
      have h3 : HasFDerivWithinAt (fun s => H (halfLineMk s, y))
          ((1 : ℝ →L[ℝ] ℝ).smulRight (D (halfLineMk s, y))) (Ici 0) s := by
        refine hasMFDerivWithinAt_iff_hasFDerivWithinAt.1
          (h2.congr_mfderiv (ContinuousLinearMap.ext_ring ?_))
        show mfderiv ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ) H (halfLineMk s, y)
          ((1 : ℝ) • halfLineInward, 0) = (1 : ℝ) • D (halfLineMk s, y)
        rw [one_smul, one_smul]
      simpa using h3.hasDerivWithinAt.mono Icc_subset_Ici_self
    have hbound : ∀ s ∈ Icc (0 : ℝ) (x (r, y)), ‖D (halfLineMk s, y)‖ ≤ C := fun s hs =>
      hC _ ⟨⟨s, ⟨hs.1, hs.2.trans (by linarith [show x (r, y) < 1 / 2 from hp])⟩, rfl⟩, mem_univ _⟩
    have hmv := (convex_Icc (0 : ℝ) (x (r, y))).norm_image_sub_le_of_norm_hasDerivWithin_le hder
      hbound (left_mem_Icc.2 (hx0 _)) (right_mem_Icc.2 (hx0 _))
    simp only [H, x, Manifold.halfLineMk_coord, hc0, sub_zero,
      Real.norm_eq_abs, abs_of_nonneg (Manifold.halfLineCoord_nonneg r)] at hmv
    show h y - C * x (r, y) ≤ h (c (r, y))
    linarith [(abs_le.1 hmv).1]

end Sutured

end
