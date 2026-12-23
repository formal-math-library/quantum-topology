/-
Isotopies of framed links of the 3-sphere seen through projections.
-/
import Canon.Lemmas.Skein.SphereProjection
import Canon.Lemmas.Skein.BandIsotopyImage
import Canon.Lemmas.Analysis.SphereGeneralPosition
import Canon.Lemmas.Analysis.PlaneRotation

/-!
# Isotopy in the 3-sphere and isotopy in Euclidean 3-space

Framed links of `ℝ³` which are isotopic in the 3-sphere, after the inverse stereographic
projection, are isotopic in `ℝ³`.  An isotopy of the sphere may pass through the pole; but the
cores of its bands sweep out surfaces only, so that there is a point `p`, as near to the pole as
we wish, which lies on none of them and on neither link.  Rotating `p` to the pole and projecting
from it gives an isotopy in `ℝ³`, because a projection of bands is an isotopy of framed links as
soon as it is an embedding near their cores.

## Main definitions and results

* `Skein.awayFrom p η`: the part of the 3-sphere away from `p` with margin `η`.
* `Skein.FramedLink.ProjIsotopic`: two framed links of the sphere have isotopic images under
  every projection from a point in general position; `Skein.FramedLink.IsotopicB.projIsotopic`.
* `Skein.FramedLink.isotopic_of_isotopic_map_signedStereoInv`: isotopy in the sphere gives
  isotopy in `ℝ³`.
-/

open Set Function Metric
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace Skein

open Knot (stereoInv stereoProj spherePole)

/-- The part of the 3-sphere away from the unit vector `p`: the points whose inner product with
`p` is less than `1 - 2 η`. -/
def awayFrom (p : EuclideanSpace ℝ (Fin 4)) (η : ℝ) :
    Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {y | ⟪(y : EuclideanSpace ℝ (Fin 4)), p⟫_ℝ < 1 - 2 * η}

/-- The part of the sphere away from `p` grows when the margin shrinks. -/
theorem awayFrom_mono (p : EuclideanSpace ℝ (Fin 4)) {η η' : ℝ} (h : η' ≤ η) :
    awayFrom p η ⊆ awayFrom p η' := fun y hy => by
  have hy' : ⟪(y : EuclideanSpace ℝ (Fin 4)), p⟫_ℝ < 1 - 2 * η := hy
  show ⟪(y : EuclideanSpace ℝ (Fin 4)), p⟫_ℝ < 1 - 2 * η'
  linarith

/-- A point of the sphere away from `p` with margin `η` is away from every `q` within `η` of
`p`, with margin `η / 2`. -/
theorem awayFrom_subset_of_norm_sub_le {p q : EuclideanSpace ℝ (Fin 4)} {η : ℝ}
    (h : ‖q - p‖ ≤ η) : awayFrom p η ⊆ awayFrom q (η / 2) := fun y hy => by
  have hy' : ⟪(y : EuclideanSpace ℝ (Fin 4)), p⟫_ℝ < 1 - 2 * η := hy
  show ⟪(y : EuclideanSpace ℝ (Fin 4)), q⟫_ℝ < 1 - 2 * (η / 2)
  have h1 : ⟪(y : EuclideanSpace ℝ (Fin 4)), q⟫_ℝ =
      ⟪(y : EuclideanSpace ℝ (Fin 4)), p⟫_ℝ + ⟪(y : EuclideanSpace ℝ (Fin 4)), q - p⟫_ℝ := by
    rw [← inner_add_right]
    congr 1
    abel
  have h2 : ⟪(y : EuclideanSpace ℝ (Fin 4)), q - p⟫_ℝ ≤
      ‖(y : EuclideanSpace ℝ (Fin 4))‖ * ‖q - p‖ := real_inner_le_norm _ _
  have h3 : ‖(y : EuclideanSpace ℝ (Fin 4))‖ = 1 := by simp
  rw [h3, one_mul] at h2
  linarith

/-- The height of `A y` is the inner product of `y` with the point which the linear isometry `A`
carries to the pole. -/
theorem apply_three_eq_inner (A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : EuclideanSpace ℝ (Fin 4)) :
    (A y) 3 = ⟪y, A.symm (EuclideanSpace.single 3 1)⟫_ℝ := by
  have h : ⟪A y, (EuclideanSpace.single 3 1 : EuclideanSpace ℝ (Fin 4))⟫_ℝ = (A y) 3 := by
    rw [EuclideanSpace.inner_single_right]
    simp
  rw [← h, ← A.inner_map_map y, A.apply_symm_apply]

/-- The set on which the cut-off projection along the rotation `A` is injective is the part of
the sphere away from the point that `A` carries to the pole. -/
theorem setOf_apply_three_lt_eq_awayFrom
    (A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) (η : ℝ) :
    {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (A (y : EuclideanSpace ℝ (Fin 4))) 3 < 1 - 2 * η} =
      awayFrom (A.symm (EuclideanSpace.single 3 1)) η := by
  ext y
  show (A (y : EuclideanSpace ℝ (Fin 4))) 3 < 1 - 2 * η ↔
    ⟪(y : EuclideanSpace ℝ (Fin 4)), A.symm (EuclideanSpace.single 3 1)⟫_ℝ < 1 - 2 * η
  rw [apply_three_eq_inner]

/-- A compact subset of the 3-sphere which misses the unit vector `p` is away from `p` with
some positive margin. -/
theorem exists_subset_awayFrom {C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hC : IsCompact C) {p : EuclideanSpace ℝ (Fin 4)} (hp : ‖p‖ = 1)
    (hCp : ∀ y ∈ C, (y : EuclideanSpace ℝ (Fin 4)) ≠ p) : ∃ η : ℝ, 0 < η ∧ C ⊆ awayFrom p η := by
  have hlt : ∀ y ∈ C, ⟪(y : EuclideanSpace ℝ (Fin 4)), p⟫_ℝ < 1 := by
    intro y hy
    have h3 : ‖(y : EuclideanSpace ℝ (Fin 4))‖ = 1 := by simp
    have hle : ⟪(y : EuclideanSpace ℝ (Fin 4)), p⟫_ℝ ≤ 1 := by
      have := real_inner_le_norm (y : EuclideanSpace ℝ (Fin 4)) p
      rwa [h3, hp, one_mul] at this
    refine lt_of_le_of_ne hle fun h => hCp y hy ?_
    exact (inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) h3 hp).1 h
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, empty_subset _⟩
  · have hcont : Continuous fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        ⟪(y : EuclideanSpace ℝ (Fin 4)), p⟫_ℝ :=
      continuous_subtype_val.inner continuous_const
    obtain ⟨y₀, hy₀, hmax⟩ := hC.exists_isMaxOn hne hcont.continuousOn
    refine ⟨(1 - ⟪(y₀ : EuclideanSpace ℝ (Fin 4)), p⟫_ℝ) / 3, by linarith [hlt y₀ hy₀],
      fun y hy => ?_⟩
    have h1 : ⟪(y : EuclideanSpace ℝ (Fin 4)), p⟫_ℝ ≤ ⟪(y₀ : EuclideanSpace ℝ (Fin 4)), p⟫_ℝ :=
      hmax hy
    show ⟪(y : EuclideanSpace ℝ (Fin 4)), p⟫_ℝ <
      1 - 2 * ((1 - ⟪(y₀ : EuclideanSpace ℝ (Fin 4)), p⟫_ℝ) / 3)
    linarith [hlt y₀ hy₀]

/-- The bands of a framed link of the 3-sphere, as smooth maps of the plane to `ℝ⁴` whose ranges
cover the link. -/
theorem FramedLink.exists_contDiff_cover
    (L : FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ∃ (n : ℕ) (G : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 4)), (∀ i, ContDiff ℝ 1 (G i)) ∧
      ∀ y ∈ (L : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
        ∃ i, (y : EuclideanSpace ℝ (Fin 4)) ∈ range (G i) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  have hL' : (L : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) = bandSet b := hL
  refine ⟨n, fun i q => (b i q : EuclideanSpace ℝ (Fin 4)), fun i => ?_, fun y hy => ?_⟩
  · exact ((contMDiff_coe_sphere.comp (hb.1 i)).contDiff).of_le (by simp)
  · rw [hL'] at hy
    obtain ⟨i, s, t, -, rfl⟩ := hy
    exact ⟨i, (s, t), rfl⟩

/-- Two framed links of the 3-sphere are *isotopic through projections*: there are countably
many `C¹` maps of the plane to `ℝ⁴` such that for every point `p` of the sphere on none of their
ranges both links are away from `p`, with a margin `η`, and their images under every smooth map
of the sphere to `ℝ³` which is an injective immersion away from `p` with margin `η` are isotopic
framed links of `ℝ³`. -/
def FramedLink.ProjIsotopic (L L' : FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    Prop :=
  ∃ (ι : Type) (_ : Countable ι) (G : ι → ℝ × ℝ → EuclideanSpace ℝ (Fin 4)),
    (∀ i, ContDiff ℝ 1 (G i)) ∧
    ∀ p : EuclideanSpace ℝ (Fin 4), ‖p‖ = 1 → (∀ i, p ∉ range (G i)) → ∃ η : ℝ, 0 < η ∧
      (L : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ⊆ awayFrom p η ∧
      (L' : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ⊆ awayFrom p η ∧
      ∀ g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 3),
        ContMDiff (𝓡 3) (𝓡 3) ∞ g → InjOn g (awayFrom p η) →
        (∀ y ∈ awayFrom p η, Injective (mfderiv (𝓡 3) (𝓡 3) g y)) →
        ∀ K K' : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
          (K : Set (EuclideanSpace ℝ (Fin 3))) =
            g '' (L : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) →
          (K' : Set (EuclideanSpace ℝ (Fin 3))) =
            g '' (L' : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) → K.IsotopicB K'

/-- Every framed link of the 3-sphere is isotopic to itself through projections. -/
theorem FramedLink.ProjIsotopic.refl
    (L : FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) : L.ProjIsotopic L := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨n, G, hG, hcov⟩ := L.exists_contDiff_cover
  refine ⟨Fin n, inferInstance, G, hG, fun p hp hpG => ?_⟩
  obtain ⟨η, hη, hLη⟩ := exists_subset_awayFrom L.isCompact_coe hp fun y hy h => by
    obtain ⟨i, hi⟩ := hcov y hy
    exact hpG i (h ▸ hi)
  refine ⟨η, hη, hLη, hLη, fun g _ _ _ K K' hK hK' => ?_⟩
  have : K = K' := FramedLink.ext (hK.trans hK'.symm)
  rw [this]
  exact Relation.EqvGen.refl _

/-- Isotopy through projections is symmetric. -/
theorem FramedLink.ProjIsotopic.symm
    {L L' : FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : L.ProjIsotopic L') : L'.ProjIsotopic L := by
  obtain ⟨ι, hι, G, hG, h⟩ := h
  refine ⟨ι, hι, G, hG, fun p hp hpG => ?_⟩
  obtain ⟨η, hη, hL, hL', hg⟩ := h p hp hpG
  exact ⟨η, hη, hL', hL, fun g h1 h2 h3 K K' hK hK' =>
    Relation.EqvGen.symm _ _ (hg g h1 h2 h3 K' K hK' hK)⟩

/-- Isotopy through projections is transitive. -/
theorem FramedLink.ProjIsotopic.trans
    {L L' L'' : FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : L.ProjIsotopic L') (h' : L'.ProjIsotopic L'') : L.ProjIsotopic L'' := by
  obtain ⟨ι, hι, G, hG, h⟩ := h
  obtain ⟨ι', hι', G', hG', h'⟩ := h'
  refine ⟨ι ⊕ ι', inferInstance, Sum.elim G G', ?_, fun p hp hpG => ?_⟩
  · rintro (i | i)
    · exact hG i
    · exact hG' i
  obtain ⟨η, hη, hL, hL', hg⟩ := h p hp fun i => hpG (Sum.inl i)
  obtain ⟨η', hη', hL₂', hL'', hg'⟩ := h' p hp fun i => hpG (Sum.inr i)
  have hsub : awayFrom p η ⊆ awayFrom p (min η η') := awayFrom_mono p (min_le_left _ _)
  have hsub' : awayFrom p η' ⊆ awayFrom p (min η η') := awayFrom_mono p (min_le_right _ _)
  refine ⟨min η η', lt_min hη hη', hL.trans hsub, hL''.trans hsub',
    fun g h1 h2 h3 K K'' hK hK'' => ?_⟩
  obtain ⟨n, b, hb, hbL'⟩ := L'.exists_bands_image h1 (h2.mono (hL'.trans hsub))
    (fun y hy => h3 y (hsub (hL' hy))) (fun y _ => BoundarylessManifold.isInteriorPoint)
  exact Relation.EqvGen.trans _ _ _
    (hg g h1 (h2.mono hsub) (fun y hy => h3 y (hsub hy)) K ⟨_, n, b, hb, hbL'⟩ hK rfl)
    (hg' g h1 (h2.mono hsub') (fun y hy => h3 y (hsub' hy)) ⟨_, n, b, hb, hbL'⟩ K'' rfl hK'')

/-- During an isotopy of bands of the 3-sphere the two links and the cores of the bands at all times
stay away from every point which lies on none of finitely many surfaces: those swept out by the two
links and by the cores. -/
theorem exists_surfaces_subset_awayFrom {n : ℕ}
    {F : ℝ → Fin n → ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hF : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ fun q : ℝ × ℝ × ℝ => F q.1 i q.2)
    (hband : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily (𝓡 3) (F u)) :
    ∃ G : Fin n ⊕ (Fin n ⊕ Fin n) → ℝ × ℝ → EuclideanSpace ℝ (Fin 4), (∀ i, ContDiff ℝ 1 (G i)) ∧
      ∀ p : EuclideanSpace ℝ (Fin 4), ‖p‖ = 1 → (∀ i, p ∉ range (G i)) → ∃ η : ℝ, 0 < η ∧
        bandSet (F 0) ⊆ awayFrom p η ∧ bandSet (F 1) ⊆ awayFrom p η ∧
          ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, F u i (s, 0) ∈ awayFrom p η := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hu0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hu1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hF' : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (F q.1 i q.2 : EuclideanSpace ℝ (Fin 4)) :=
    fun i => (contMDiff_coe_sphere.comp (hF i)).contDiff
  have hcore : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => (F q.1 i (q.2, 0) : EuclideanSpace ℝ (Fin 4)) :=
    fun i => (hF' i).comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
  have hend : ∀ (u : ℝ) i, ContDiff ℝ ∞ fun q : ℝ × ℝ => (F u i q : EuclideanSpace ℝ (Fin 4)) :=
    fun u i => (hF' i).comp (contDiff_const.prodMk contDiff_id)
  refine ⟨Sum.elim (fun i q => (F 0 i q : EuclideanSpace ℝ (Fin 4)))
      (Sum.elim (fun i q => (F 1 i q : EuclideanSpace ℝ (Fin 4)))
        (fun i q => (F q.1 i (q.2, 0) : EuclideanSpace ℝ (Fin 4)))), ?_, fun p hp hpG => ?_⟩
  · rintro (i | i | i)
    · exact (hend 0 i).of_le (by simp)
    · exact (hend 1 i).of_le (by simp)
    · exact (hcore i).of_le (by simp)
  -- the compact set swept out by the links and the cores
  set C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    (bandSet (F 0) ∪ bandSet (F 1)) ∪
      ⋃ i : Fin n, (fun q : ℝ × ℝ => F q.1 i (q.2, 0)) '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    with hCdef
  have hCc : IsCompact C := by
    have hL : ∀ u ∈ Icc (0 : ℝ) 1, IsCompact (bandSet (F u)) := fun u hu =>
      FramedLink.isCompact_coe ⟨bandSet (F u), n, F u, hband u hu, rfl⟩
    refine ((hL 0 hu0).union (hL 1 hu1)).union (isCompact_iUnion fun i => ?_)
    refine (isCompact_Icc.prod isCompact_Icc).image ?_
    exact (hF i).continuous.comp
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  have hCp : ∀ y ∈ C, (y : EuclideanSpace ℝ (Fin 4)) ≠ p := by
    rintro y ((⟨i, s, t, -, rfl⟩ | ⟨i, s, t, -, rfl⟩) | hy) hyp
    · exact hpG (Sum.inl i) ⟨(s, t), hyp⟩
    · exact hpG (Sum.inr (Sum.inl i)) ⟨(s, t), hyp⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
      obtain ⟨q, -, rfl⟩ := hi
      exact hpG (Sum.inr (Sum.inr i)) ⟨q, hyp⟩
  obtain ⟨η, hη, hCη⟩ := exists_subset_awayFrom hCc hp hCp
  refine ⟨η, hη, fun y hy => hCη (Or.inl (Or.inl hy)), fun y hy => hCη (Or.inl (Or.inr hy)),
    fun u hu i s => ?_⟩
  have hper := apply_add_int_of_periodic ((hband u hu).2.1 i) (-⌊s⌋) s 0
  rw [← hper]
  refine hCη (Or.inr (mem_iUnion.2 ⟨i, (u, s + ((-⌊s⌋ : ℤ) : ℝ)), ⟨hu, ?_⟩, rfl⟩))
  have h2 : s + ((-⌊s⌋ : ℤ) : ℝ) = Int.fract s := by
    rw [Int.cast_neg, ← sub_eq_add_neg, Int.self_sub_floor]
  show s + ((-⌊s⌋ : ℤ) : ℝ) ∈ Icc (0 : ℝ) 1
  rw [h2]
  exact ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩

/-- Framed links of the 3-sphere joined by an isotopy of bands are isotopic through
projections: the point `p` is taken off the two links and off the surfaces swept out by the cores
of the bands during the isotopy. -/
theorem FramedLink.BandIsotopic.projIsotopic
    {L L' : FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : L.BandIsotopic L') : L.ProjIsotopic L' := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨n, F, hF, hband, h0, h1⟩ := h
  obtain ⟨G, hG, hp⟩ := exists_surfaces_subset_awayFrom hF hband
  refine ⟨_, inferInstance, G, hG, fun p hp1 hpG => ?_⟩
  obtain ⟨η, hη, hL, hL', hcore⟩ := hp p hp1 hpG
  exact ⟨η, hη, h0 ▸ hL, h1 ▸ hL', fun g hg hinj hd K K' hK hK' =>
    FramedLink.isotopic_image_of_core_mem hg hinj hd
      (fun y _ => BoundarylessManifold.isInteriorPoint) hF hband hL hL' hcore (h0 ▸ hK) (h1 ▸ hK')⟩

/-- Isotopic framed links of the 3-sphere are isotopic through projections. -/
theorem FramedLink.IsotopicB.projIsotopic
    {L L' : FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : L.IsotopicB L') : L.ProjIsotopic L' :=
  FramedLink.IsotopicB.of_bandIsotopic_le
    ⟨FramedLink.ProjIsotopic.refl, FramedLink.ProjIsotopic.symm, FramedLink.ProjIsotopic.trans⟩
    (fun _ _ h => h.projIsotopic) h

/-- The rotated images in the 3-sphere of a set `K` of `ℝ³` which stays below the cut during the
rotation `R u`, `0 ≤ u ≤ 1`, are projected back to `ℝ³`: this is a smooth family of embeddings of
`K` which starts with the identity. -/
theorem cutoffProjection_family {ε : ℝ} (hε : ε * ε = 1)
    {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hεo : (Manifold.Orientation.euclidean 3).Preserves o (signedStereoInv ε)) {η : ℝ}
    (hη : 0 < η) {R : ℝ → EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hR0 : R 0 = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 4)))
    (hRs : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 4) => R q.1 q.2)
    {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ K,
      (R u (signedStereoInv ε x : EuclideanSpace ℝ (Fin 4))) 3 < 1 - 2 * η) :
    (ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
        cutoffProjection ε η (R p.1) (signedStereoInv ε p.2)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, InjOn (fun x => cutoffProjection ε η (R u) (signedStereoInv ε x)) K) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, Injective
        (mfderiv (𝓡 3) (𝓡 3) (fun x => cutoffProjection ε η (R u) (signedStereoInv ε x)) x)) ∧
      ∀ x ∈ K, cutoffProjection ε η (R 0) (signedStereoInv ε x) = x := by
  refine ⟨?_, fun u hu => (injOn_cutoffProjection hε hη (R u)).comp
    (signedStereoInv_injective hε).injOn fun x hx => hK u hu x hx, fun u hu x hx => ?_,
    fun x hx => ?_⟩
  · have h : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
        ε • cutStereo η (R p.1 (stereoInv (ε • p.2) : EuclideanSpace ℝ (Fin 4))) :=
      ((contDiff_cutStereo hη).comp (hRs.comp (contDiff_fst.prodMk
        (Knot.contDiff_coe_stereoInv.comp
          ((contDiff_const_smul ε).comp contDiff_snd))))).const_smul ε
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact h.contMDiff
  · have hA : o.Preserves o (Manifold.sphereEquiv (R u)) :=
      preserves_sphereEquiv_of_det_pos o (R u) (det_pos_of_path hR0 hRs u)
    have h1 : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
        (cutoffProjection ε η (R u) ∘ signedStereoInv ε) x :=
      Manifold.Orientation.PreservesAt.comp
        (preservesAt_cutoffProjection hε hεo hη hA (hK u hu x hx)) (hεo x)
        ((contMDiff_cutoffProjection ε hη (R u)).mdifferentiableAt (by simp))
        ((contMDiff_signedStereoInv ε).mdifferentiableAt (by simp))
    exact injective_mfderiv_of_preservesAt h1
  · have h3 : (stereoInv (ε • x) : EuclideanSpace ℝ (Fin 4)) 3 < 1 - 2 * η := by
      have h4 := hK 0 (left_mem_Icc.2 zero_le_one) x hx
      rw [hR0] at h4
      exact h4
    show ε • cutStereo η (R 0 (stereoInv (ε • x) : EuclideanSpace ℝ (Fin 4))) = x
    rw [hR0]
    show ε • cutStereo η (stereoInv (ε • x) : EuclideanSpace ℝ (Fin 4)) = x
    rw [cutStereo_of_le hη (le_of_lt h3), Knot.stereoProj_stereoInv, smul_smul, hε, one_smul]

/-- A framed link of `ℝ³` whose image in the 3-sphere stays below the cut during a rotation
`R u`, `0 ≤ u ≤ 1`, starting at the identity, is isotopic to the image of its image in the sphere
under the cut-off projection along `R 1`. -/
theorem FramedLink.exists_isotopic_image_cutoffProjection {ε : ℝ} (hε : ε * ε = 1)
    {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hεo : (Manifold.Orientation.euclidean 3).Preserves o (signedStereoInv ε)) {η : ℝ}
    (hη : 0 < η) {R : ℝ → EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hR0 : R 0 = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 4)))
    (hRs : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 4) => R q.1 q.2)
    (K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (hK : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ (K : Set (EuclideanSpace ℝ (Fin 3))),
      (R u (signedStereoInv ε x : EuclideanSpace ℝ (Fin 4))) 3 < 1 - 2 * η) :
    ∃ K' : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)), K.IsotopicB K' ∧
      (K' : Set (EuclideanSpace ℝ (Fin 3))) =
        cutoffProjection ε η (R 1) ''
          (signedStereoInv ε '' (K : Set (EuclideanSpace ℝ (Fin 3)))) := by
  have hu1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨hF, hinj, hd, hid⟩ := cutoffProjection_family hε hεo hη hR0 hRs hK
  have hint : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ (K : Set (EuclideanSpace ℝ (Fin 3))),
      (𝓡 3).IsInteriorPoint (cutoffProjection ε η (R u) (signedStereoInv ε x)) :=
    fun _ _ _ _ => BoundarylessManifold.isInteriorPoint
  obtain ⟨n, b, hb, himg⟩ := K.exists_bands_image
    ((contMDiff_cutoffProjection ε hη (R 1)).comp (contMDiff_signedStereoInv ε)) (hinj 1 hu1)
    (hd 1 hu1) (hint 1 hu1)
  refine ⟨⟨_, n, b, hb, himg⟩, (FramedLink.bandIsotopic_of_family (L := K)
    (fun u x => cutoffProjection ε η (R u) (signedStereoInv ε x)) hF hinj hd hint ?_ rfl).isotopic,
    image_comp _ _ _⟩
  exact ((image_congr hid).trans (image_id' _)).symm

/-- Near the pole there is a point which lies on none of countably many surfaces.  It is rotated to
the pole, and the points of a compact set which does not contain the pole stay below the pole during
the rotation. -/
theorem exists_rotation_of_surfaces {C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hC : IsCompact C)
    (hCN : ∀ y ∈ C, (y : EuclideanSpace ℝ (Fin 4)) ≠ EuclideanSpace.single 3 1) {ι : Type}
    [Countable ι] {G : ι → ℝ × ℝ → EuclideanSpace ℝ (Fin 4)} (hG : ∀ i, ContDiff ℝ 1 (G i)) :
    ∃ (R : ℝ → EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) (η : ℝ),
      R 0 = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 4)) ∧
      (ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 4) => R q.1 q.2) ∧ 0 < η ∧
      (∀ i, (R 1).symm (EuclideanSpace.single 3 1) ∉ range (G i)) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ y ∈ C, (R u (y : EuclideanSpace ℝ (Fin 4))) 3 < 1 - 2 * η := by
  have hN : ‖(EuclideanSpace.single 3 1 : EuclideanSpace ℝ (Fin 4))‖ = 1 := by simp
  obtain ⟨η₀, hη₀, hCη₀⟩ := exists_subset_awayFrom hC hN hCN
  obtain ⟨p, hpn, hpd, hpG⟩ := GeneralPosition.exists_mem_sphere_notMem_range (F := ℝ × ℝ) hG
    (by rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]; norm_num) hN
    (lt_min one_pos hη₀)
  have hpN : p ≠ -EuclideanSpace.single 3 1 := by
    intro hh
    rw [hh, dist_eq_norm] at hpd
    have h2 : ‖-(EuclideanSpace.single 3 1 : EuclideanSpace ℝ (Fin 4)) - EuclideanSpace.single 3 1‖
        = 2 := by
      rw [show -(EuclideanSpace.single 3 1 : EuclideanSpace ℝ (Fin 4)) - EuclideanSpace.single 3 1 =
        (-2 : ℝ) • (EuclideanSpace.single 3 1 : EuclideanSpace ℝ (Fin 4)) by module, norm_smul, hN]
      norm_num
    rw [h2] at hpd
    exact absurd (hpd.trans_le (min_le_left _ _)) (by norm_num)
  obtain ⟨R, hR0, hR1, hRs, -, hRN⟩ := InnerProductGeometry.exists_rotation_path hN hpn hpN
  refine ⟨R, η₀ / 2, hR0, hRs, half_pos hη₀, fun i => ?_, fun u hu y hy => ?_⟩
  · rw [← hR1, LinearIsometryEquiv.symm_apply_apply]
    exact hpG i
  · have h1 : ‖(R u).symm (EuclideanSpace.single 3 1) - EuclideanSpace.single 3 1‖ ≤ η₀ := by
      refine (hRN u hu).trans ?_
      rw [← dist_eq_norm]
      exact (hpd.trans_le (min_le_right _ _)).le
    have h2 := awayFrom_subset_of_norm_sub_le h1 (hCη₀ hy)
    rw [← setOf_apply_three_lt_eq_awayFrom] at h2
    exact h2

/-- The inverse stereographic projection misses the pole. -/
theorem signedStereoInv_ne_pole (ε : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (signedStereoInv ε x : EuclideanSpace ℝ (Fin 4)) ≠ EuclideanSpace.single 3 1 := by
  intro hx
  have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) hx
  simp only [PiLp.single_apply, if_true] at h3
  exact Knot.stereoInv_apply_three_ne_one (ε • x) h3

/-- **Isotopy in the 3-sphere gives isotopy in `ℝ³`.**  Framed links of `ℝ³` whose images under
the (signed) inverse stereographic projection are isotopic in the 3-sphere are isotopic in `ℝ³`:
a point near the pole which lies on neither link nor on the surfaces swept out by the cores
during the isotopy is rotated to the pole, and the isotopy is projected from it. -/
theorem FramedLink.isotopic_of_isotopic_map_signedStereoInv {ε : ℝ} (hε : ε * ε = 1)
    {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hεo : (Manifold.Orientation.euclidean 3).Preserves o (signedStereoInv ε))
    {K₀ K₁ : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (h : (K₀.map (signedStereoInv ε) :
      FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).IsotopicB
        (K₁.map (signedStereoInv ε))) : K₀.IsotopicB K₁ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hj := contMDiff_signedStereoInv ε
  have hjinj := signedStereoInv_injective hε
  have hc₀ : ((K₀.map (signedStereoInv ε) :
      FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) : Set _) =
      signedStereoInv ε '' (K₀ : Set (EuclideanSpace ℝ (Fin 3))) :=
    FramedLink.coe_map hj hjinj hεo K₀
  have hc₁ : ((K₁.map (signedStereoInv ε) :
      FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) : Set _) =
      signedStereoInv ε '' (K₁ : Set (EuclideanSpace ℝ (Fin 3))) :=
    FramedLink.coe_map hj hjinj hεo K₁
  obtain ⟨ι, hι, G, hG, hp⟩ := h.projIsotopic
  set L₀ : FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    K₀.map (signedStereoInv ε) with hL₀def
  set L₁ : FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    K₁.map (signedStereoInv ε) with hL₁def
  obtain ⟨R, η₀, hR0, hRs, hη₀, hpG, hstay⟩ :=
    exists_rotation_of_surfaces (L₀.isCompact_coe.union L₁.isCompact_coe) (by
      rintro y (hy | hy)
      · rw [hc₀] at hy
        obtain ⟨x, -, rfl⟩ := hy
        exact signedStereoInv_ne_pole ε x
      · rw [hc₁] at hy
        obtain ⟨x, -, rfl⟩ := hy
        exact signedStereoInv_ne_pole ε x) hG
  obtain ⟨η₁, hη₁, hL₀, hL₁, hg⟩ := hp _ (by simp) hpG
  have hη : 0 < min η₀ η₁ := lt_min hη₀ hη₁
  have hstay' : ∀ u ∈ Icc (0 : ℝ) 1,
      ∀ y ∈ (L₀ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∪ L₁,
      (R u (y : EuclideanSpace ℝ (Fin 4))) 3 < 1 - 2 * min η₀ η₁ := fun u hu y hy =>
    (hstay u hu y hy).trans_le (by linarith [min_le_left η₀ η₁])
  obtain ⟨K₀', hK₀, hK₀'⟩ := K₀.exists_isotopic_image_cutoffProjection hε hεo hη hR0 hRs
    fun u hu x hx => hstay' u hu _ (Or.inl (hc₀ ▸ mem_image_of_mem _ hx))
  obtain ⟨K₁', hK₁, hK₁'⟩ := K₁.exists_isotopic_image_cutoffProjection hε hεo hη hR0 hRs
    fun u hu x hx => hstay' u hu _ (Or.inr (hc₁ ▸ mem_image_of_mem _ hx))
  have hA : o.Preserves o (Manifold.sphereEquiv (R 1)) :=
    preserves_sphereEquiv_of_det_pos o (R 1) (det_pos_of_path hR0 hRs 1)
  have hsub : awayFrom ((R 1).symm (EuclideanSpace.single 3 1)) η₁ ⊆
      {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (R 1 (y : EuclideanSpace ℝ (Fin 4))) 3 < 1 - 2 * min η₀ η₁} := by
    rw [setOf_apply_three_lt_eq_awayFrom]
    exact awayFrom_mono _ (min_le_right _ _)
  have hmid : K₀'.IsotopicB K₁' :=
    hg (cutoffProjection ε (min η₀ η₁) (R 1)) (contMDiff_cutoffProjection ε hη (R 1))
      ((injOn_cutoffProjection hε hη (R 1)).mono hsub)
      (fun y hy => injective_mfderiv_of_preservesAt
        (preservesAt_cutoffProjection hε hεo hη hA (hsub hy)))
      K₀' K₁' (by rw [hK₀', hc₀]) (by rw [hK₁', hc₁])
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ hK₀ hmid)
    (Relation.EqvGen.symm _ _ hK₁)

end Skein
