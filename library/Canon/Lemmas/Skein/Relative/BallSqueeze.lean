/-
Squeezing a coordinate ball inside a region, by an ambient isotopy which fixes the boundary.
-/
import Canon.Lemmas.Skein.Relative.AmbientFix
import Canon.Lemmas.Skein.StripSurgery
import Canon.Lemmas.Skein.SurfaceChart
import Canon.Lemmas.Skein.Wall.BallOff

/-!
# Squeezing a coordinate ball inside a region

Let `φ` be an oriented coordinate ball of a three-manifold `W` whose standard ball lies in the
interior of a region `N`.  The ball is squeezed into any given neighbourhood of its centre
`φ 0` by an ambient isotopy supported inside the interior of `N`, away from the boundary of
`W`: the three coordinates of a slightly larger coordinate ball, still inside the interior of
`N`, are contracted one after the other.

## Main results

* `Skein.IsOrientedBall.exists_injective_range_subset`: an oriented coordinate ball agrees on
  the standard ball with an injective one whose image lies in a given open set containing the
  image of the standard ball.
* `Skein.IsOrientedBall.exists_diffeomorph_family_squeeze`: the squeeze, as a family of
  diffeomorphisms which fix the complement of the interior of the region and the boundary of
  the manifold.
-/

open scoped Manifold ContDiff Topology

open Set Function

noncomputable section

namespace Skein

open BallStandard Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] {o : Manifold.Orientation I W}

/-- An oriented coordinate ball of a Hausdorff manifold agrees on the standard ball with an
oriented coordinate ball which is injective on the whole of `ℝ³` and has its image in a given
open set `V` containing the image of the standard ball. -/
theorem IsOrientedBall.exists_injective_range_subset {φ : E3 → W} (hφ : IsOrientedBall o φ)
    {V : Set W} (hV : IsOpen V) (hφV : φ '' standardBall ⊆ V) :
    ∃ φ' : E3 → W, IsOrientedBall o φ' ∧ Injective φ' ∧ (∀ x ∈ standardBall, φ' x = φ x) ∧
      range φ' ⊆ V := by
  obtain ⟨hφs, hφo, hφi⟩ := hφ
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, E3) I ∞ φ := isLocalDiffeomorph_of_preserves hφs hφo
  have hinjloc : ∀ x, ∃ u ∈ 𝓝 x, InjOn φ u := by
    intro x
    obtain ⟨Φ, hx, hΦ⟩ := hloc x
    exact ⟨Φ.source, Φ.open_source.mem_nhds hx, fun a ha b hb hab =>
      Φ.injOn ha hb (by rw [← hΦ ha, ← hΦ hb, hab])⟩
  have hcomp : IsCompact standardBall := isCompact_centredCube (r := 3) (by norm_num)
  obtain ⟨T, hT, hBT, hTinj⟩ := hφi.exists_isOpen_superset hcomp
    (fun x _ => hφs.continuous.continuousAt) (fun x _ => hinjloc x)
  obtain ⟨δ, hδ, hδT⟩ := exists_centredCube_subset (hT.inter (hV.preimage hφs.continuous))
    fun x hx => ⟨hBT hx, hφV (mem_image_of_mem φ hx)⟩
  have hmem : ∀ x, ballCompress (δ / 2) x ∈ T ∩ φ ⁻¹' V := fun x =>
    hδT fun k => ((abs_ballCompress_lt (half_pos hδ) x k).trans (by linarith)).le
  have hcs : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞ (ballCompress (δ / 2)) :=
    (contDiff_ballCompress _).contMDiff
  refine ⟨fun x => φ (ballCompress (δ / 2) x),
    ⟨hφs.comp hcs, fun x => ?_, fun x hx y hy hxy => ?_⟩,
    fun x y hxy => injective_ballCompress (half_pos hδ) (hTinj (hmem x).1 (hmem y).1 hxy),
    fun x hx => congrArg φ (ballCompress_of_mem_standardBall (half_pos hδ) hx), ?_⟩
  · exact Manifold.Orientation.PreservesAt.comp (f := ballCompress (δ / 2)) (g := φ)
      (hφo _) (preserves_ballCompress (half_pos hδ) x) (hφs.mdifferentiableAt (by simp))
      (hcs.mdifferentiableAt (by simp))
  · have hxy' : φ (ballCompress (δ / 2) x) = φ (ballCompress (δ / 2) y) := hxy
    rw [ballCompress_of_mem_standardBall (half_pos hδ) hx,
      ballCompress_of_mem_standardBall (half_pos hδ) hy] at hxy'
    exact hφi hx hy hxy'
  · rintro _ ⟨x, rfl⟩
    exact (hmem x).2

/-- **The squeeze of a coordinate ball inside a region.**  Let `φ` be an oriented coordinate
ball of a Hausdorff three-manifold whose standard ball lies in the interior of the region `N`,
and `O` an open set which contains the centre `φ 0`.  There are a family of diffeomorphisms
`Θ u` of the manifold, smooth in the time `u` and the point together, which starts at the
identity and fixes at all times every point outside the interior of `N` and every boundary
point of the manifold, and an oriented coordinate ball `φ'` whose standard ball lies in `O`,
such that `Θ 1` carries `φ z` to `φ' z` for every point `z` of the standard ball. -/
theorem IsOrientedBall.exists_diffeomorph_family_squeeze {φ : E3 → W}
    (hφ : IsOrientedBall o φ) {N : Set W} (hφN : φ '' standardBall ⊆ interior N) {O : Set W}
    (hO : IsOpen O) (h0 : φ 0 ∈ O) :
    ∃ (Θ : ℝ → W ≃ₘ⟮I, I⟯ W) (φ' : E3 → W),
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × W => Θ z.1 z.2) ∧ (∀ x, Θ 0 x = x) ∧
      (∀ u, ∀ x ∈ (interior N)ᶜ ∪ I.boundary W, Θ u x = x) ∧ IsOrientedBall o φ' ∧
      (∀ z ∈ standardBall, Θ 1 (φ z) = φ' z) ∧ φ' '' standardBall ⊆ O := by
  obtain ⟨φ₁, hφ₁, hinj, hagree, hrange⟩ :=
    hφ.exists_injective_range_subset isOpen_interior hφN
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, E3) I ∞ φ₁ :=
    isLocalDiffeomorph_of_preserves hφ₁.1 hφ₁.2.1
  have hZ : Disjoint (range φ₁) ((interior N)ᶜ ∪ I.boundary W) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ (hx | hx)
    · exact hx (hrange (mem_range_self x))
    · exact (I.isInteriorPoint_iff_not_isBoundaryPoint _).1
        (StripSurgery.isInteriorPoint_of_isOrientedBall hφ₁ x) hx
  -- a radius for which the small ball lies in `O`
  have hU : IsOpen (φ₁ ⁻¹' O) := hO.preimage hφ₁.1.continuous
  have h0' : (0 : E3) ∈ φ₁ ⁻¹' O := by
    rw [mem_preimage, hagree 0 fun k => by simp]
    exact h0
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hU 0 h0'
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = min (1 / 3 : ℝ) (δ / 12) := ⟨_, rfl⟩
  have hr : 0 < r := by
    rw [hrdef]
    exact lt_min (by norm_num) (by positivity)
  have hr3 : r ≤ 1 / 3 := by
    rw [hrdef]
    exact min_le_left _ _
  -- the three squeezes of the coordinates
  choose h hhs hhid hh0 hhinj hhloc hh1 using
    fun k : Fin 3 => exists_coordSqueeze k hr hr3 (x := 0) (by simp)
  have hD : ∀ k, IsCompactIsotopy (fun s z => h k (s, z)) (centredCube 4) := fun k =>
    isCompactIsotopy_of_injective (hhs k) (hh0 k) (hhinj k)
      (fun s x => by
        have hi : Injective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (fun z => h k (s, z)) x) :=
          ((hhloc k s x).mfderivToContinuousLinearEquiv (by simp)).injective
        rwa [mfderiv_eq_fderiv] at hi)
      (isCompact_centredCube (by norm_num)) (hhid k)
  have step : ∀ (k : Fin 3) (P : E3 → E3),
      IsotopyCarriesFixing I ((interior N)ᶜ ∪ I.boundary W) standardBall
        (fun z => φ₁ (P z)) (fun z => φ₁ (h k (1, P z))) := fun k P =>
    isotopyCarriesFixing_of_isCompactIsotopy hinj hloc (hD k) hZ
      fun z _ => Or.inl ⟨P z, rfl, rfl⟩
  have hcarry := ((step 0 id).trans (step 1 fun z => h 0 (1, z))).trans
    (step 2 fun z => h 1 (1, h 0 (1, z)))
  -- the composition is the contraction on the standard ball
  have hb : ∀ t : ℝ, |t| ≤ 3 → |0 + r * t| ≤ 3 := by
    intro t ht
    rw [zero_add, abs_mul, abs_of_pos hr]
    nlinarith [abs_nonneg t]
  have hmem : ∀ (k : Fin 3), ∀ w ∈ standardBall, h k (1, w) ∈ standardBall := by
    intro k w hw j
    rw [hh1 k w hw j]
    split_ifs
    · exact hb _ (hw k)
    · exact hw j
  have hcomp : ∀ z ∈ standardBall, h 2 (1, h 1 (1, h 0 (1, z))) = r • z := by
    intro z hz
    have h1 := hmem 0 z hz
    have h2 := hmem 1 _ h1
    have e0 := hh1 0 z hz
    have e1 := hh1 1 _ h1
    have e2 := hh1 2 _ h2
    ext j
    fin_cases j
    · change h 2 (1, h 1 (1, h 0 (1, z))) 0 = (r • z) 0
      rw [e2 0, if_neg (by decide), e1 0, if_neg (by decide), e0 0, if_pos rfl]
      simp
    · change h 2 (1, h 1 (1, h 0 (1, z))) 1 = (r • z) 1
      rw [e2 1, if_neg (by decide), e1 1, if_pos rfl, e0 1, if_neg (by decide)]
      simp
    · change h 2 (1, h 1 (1, h 0 (1, z))) 2 = (r • z) 2
      rw [e2 2, if_pos rfl, e1 2, if_neg (by decide), e0 2, if_neg (by decide)]
      simp
  obtain ⟨Θ, hΘ, hΘ0, hΘZ, hΘA⟩ := hcarry.exists_diffeomorph_family
  refine ⟨Θ, fun z => φ₁ (r • z), hΘ, hΘ0, hΘZ, ?_, fun z hz => ?_, ?_⟩
  · have h1 := hφ₁.comp_affine_of_injective hinj 0 hr
    simpa only [zero_add] using h1
  · have h1 : Θ 1 (φ₁ z) = φ₁ (h 2 (1, h 1 (1, h 0 (1, z)))) := hΘA z hz
    rw [← hagree z hz, h1, hcomp z hz]
  · rintro _ ⟨z, hz, rfl⟩
    refine hδU (a := r • z) ?_
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    have h1 : ‖z‖ ≤ 6 := norm_le_six_of_mem_standardBall hz
    have h2 : r ≤ δ / 12 := by
      rw [hrdef]
      exact min_le_right _ _
    have h3 : r * ‖z‖ ≤ δ / 12 * 6 := mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
    linarith

end Skein
