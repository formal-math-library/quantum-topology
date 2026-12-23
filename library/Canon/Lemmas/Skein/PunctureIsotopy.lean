/-
Isotopy of framed links in the complement of a point.
-/
import Canon.Lemmas.Skein.OpensRestrict
import Canon.Lemmas.Skein.BandGerm
import Canon.Lemmas.Skein.Cable
import Canon.Skein.Functoriality
import Canon.Lemmas.Analysis.SmoothPush
import Canon.Lemmas.Manifold.ChartExtension
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Isotopy of framed links in the complement of a point

Framed links of a manifold of dimension at least three which miss a point `x₀` and are isotopic
in the manifold are isotopic in the complement of `x₀`.  The bands of an isotopy may sweep over
`x₀`, but their cores sweep out surfaces only, and so do the links through which a chain of
isotopies passes.  Hence there is a point `x₁`, as near to `x₀` as we wish, on none of them; the
bands can be made thin, uniformly along each isotopy, so that they all miss `x₁`, and a
diffeomorphism supported near `x₀` which fixes the two given links carries `x₁` to `x₀`.

## Main results

* `Skein.FramedLink.bandIsotopic_opens_of_forall_mem`: an isotopy of bands all of whose bands lie
  in an open subset is an isotopy of bands of the open subset.
* `Skein.FramedLink.isotopicB_opens_of_core_mem`: an isotopy of bands whose end links and whose
  cores lie in an open subset joins framed links that are isotopic in the open subset.
* `Skein.IsThinAt`, `Skein.isThinAt_iUnion_range`: sets which, read in the chart at a point, have
  Hausdorff dimension less than the dimension of the manifold; in dimension at least three the
  ranges of countably many smooth maps of the plane form such a set.
* `Skein.FramedLink.PushIsotopic`, `Skein.FramedLink.IsotopicB.pushIsotopic`: isotopic framed
  links have isotopic images in an open subset under every embedding of the manifold into itself
  that carries a suitable thin set into the open subset.
* `Skein.FramedLink.isotopicB_of_isotopicB_map_val_compl_singleton`: isotopy in the manifold
  gives isotopy in the complement of a point.
-/

open Set Function Metric
open scoped Manifold ContDiff Topology

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-! ### Isotopies of bands inside an open subset -/

/-- A smooth one-parameter family of families of bands of `M` whose bands lie in the open subset
`U` for all times in `[0, 1]` joins the framed links of `U` whose images it sweeps out at the
times `0` and `1` by an isotopy of bands of `U`. -/
theorem FramedLink.bandIsotopic_opens_of_forall_mem {n : ℕ} {F : ℝ → Fin n → ℝ × ℝ → M}
    (hF : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => F q.1 i q.2)
    (hband : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily I (F u)) {U : TopologicalSpace.Opens M}
    (h : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s t, |t| ≤ 1 → F u i (s, t) ∈ U)
    {K K' : FramedLink I U} (hK : Subtype.val '' (K : Set U) = bandSet (F 0))
    (hK' : Subtype.val '' (K' : Set U) = bandSet (F 1)) : K.BandIsotopic K' := by
  obtain ⟨G, hGs, hG, hG0, hG1⟩ := exists_bands_opens_of_family hF hband h
  refine ⟨n, G, hGs, fun u _ => hG u, ?_, ?_⟩
  · exact Set.image_injective.2 Subtype.val_injective (hK.trans (image_val_bandSet hG0).symm)
  · exact Set.image_injective.2 Subtype.val_injective (hK'.trans (image_val_bandSet hG1).symm)

/-- Let `F u`, `u ∈ [0, 1]`, be a continuous one-parameter family of maps of the strip, of
period `1` in the first variable, whose core curves lie in the open set `U`.  Then the points of
the strips near the cores are sent into `U`, uniformly in `u`. -/
theorem exists_pos_forall_mem_of_core_mem {n : ℕ} {F : ℝ → Fin n → ℝ × ℝ → M}
    (hF : ∀ i, Continuous fun q : ℝ × ℝ × ℝ => F q.1 i q.2)
    (hper : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s t, F u i (s + 1, t) = F u i (s, t)) {U : Set M}
    (hU : IsOpen U) (hcore : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, F u i (s, 0) ∈ U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s t, |t| < ε → F u i (s, t) ∈ U := by
  have hV : IsOpen (⋂ i, (fun q : ℝ × ℝ × ℝ => F q.1 i q.2) ⁻¹' U) :=
    isOpen_iInter_of_finite fun i => hU.preimage (hF i)
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ))) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_singleton)
  have hKV : Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ)) ⊆
      ⋂ i, (fun q : ℝ × ℝ × ℝ => F q.1 i q.2) ⁻¹' U := by
    rintro ⟨u, s, t⟩ ⟨hu, -, ht⟩
    have ht0 : t = 0 := ht
    subst ht0
    exact mem_iInter.2 fun i => hcore u hu i s
  obtain ⟨δ, hδ, hδV⟩ := hK.exists_thickening_subset_open hV hKV
  refine ⟨δ, hδ, fun u hu i s t ht => ?_⟩
  have hmem : (u, Int.fract s, t) ∈ Metric.thickening δ
      (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ))) := by
    rw [Metric.mem_thickening_iff]
    refine ⟨(u, Int.fract s, 0), ⟨hu, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, rfl⟩, ?_⟩
    rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, Real.dist_eq, sub_zero]
    exact max_lt hδ (max_lt hδ ht)
  have h1 := mem_iInter.1 (hδV hmem) i
  have h2 := apply_add_int_of_periodic (hper u hu i) ⌊s⌋ (Int.fract s) t
  rw [Int.fract_add_floor] at h2
  rw [h2]
  exact h1

/-- A smooth one-parameter family of families of bands, made thinner by a factor depending
smoothly on the time, is smooth in the time and the two variables of the bands together. -/
theorem contMDiff_thinBand_family {n : ℕ} {F : ℝ → Fin n → ℝ × ℝ → M}
    (hF : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => F q.1 i q.2) {w : ℝ → ℝ}
    (hw : ContDiff ℝ ∞ w) (i : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => thinBand (w q.1) (F q.1) i q.2 := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (q.1, (q.2.1, w q.1 * q.2.2)) :=
    contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
      ((hw.comp contDiff_fst).mul (contDiff_snd.comp contDiff_snd)))
  have h2 : (fun q : ℝ × ℝ × ℝ => thinBand (w q.1) (F q.1) i q.2) =
      (fun q : ℝ × ℝ × ℝ => F q.1 i q.2) ∘ fun q : ℝ × ℝ × ℝ => (q.1, (q.2.1, w q.1 * q.2.2)) := by
    funext q
    simp [thinBand, widthAffine]
  rw [h2]
  exact (hF i).comp h1.contMDiff

/-- **Isotopy inside an open subset from the cores.**  Let `F u` be an isotopy of bands of `M`
and `U` an open subset of `M` containing the bands at the times `0` and `1` and the core curves
at all times of `[0, 1]`.  Then the framed links of `U` swept out at the times `0` and `1` are
isotopic in `U`.  Nothing is asked of the bands at the intermediate times away from their
cores. -/
theorem FramedLink.isotopicB_opens_of_core_mem {n : ℕ} {F : ℝ → Fin n → ℝ × ℝ → M}
    (hF : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => F q.1 i q.2)
    (hband : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily I (F u)) {U : TopologicalSpace.Opens M}
    (h0 : bandSet (F 0) ⊆ U) (h1 : bandSet (F 1) ⊆ U)
    (hcore : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, F u i (s, 0) ∈ U)
    {K K' : FramedLink I U} (hK : Subtype.val '' (K : Set U) = bandSet (F 0))
    (hK' : Subtype.val '' (K' : Set U) = bandSet (F 1)) : K.IsotopicB K' := by
  have := K.isManifold
  have := K.t2Space
  have hu0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hu1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨ε, hε, hεU⟩ := exists_pos_forall_mem_of_core_mem (fun i => (hF i).continuous)
    (fun u hu => (hband u hu).2.1) U.isOpen hcore
  set w : ℝ := min (ε / 2) 1 with hw
  have hw0 : 0 < w := lt_min (half_pos hε) one_pos
  have hwε : w < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hw1 : w ≤ 1 := min_le_right _ _
  -- the thin bands at the two ends, as framed links of `U`
  have hthin : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s t, |t| ≤ 1 → thinBand w (F u) i (s, t) ∈ U := by
    intro u hu i s t ht
    rw [thinBand_apply]
    refine hεU u hu i s _ ?_
    rw [abs_mul, abs_of_pos hw0]
    exact lt_of_le_of_lt (mul_le_of_le_one_right hw0.le ht) hwε
  obtain ⟨b₀, hb₀, hb₀e⟩ := ((hband 0 hu0).thinBand hw0 hw1).exists_opens (hthin 0 hu0)
  obtain ⟨b₁, hb₁, hb₁e⟩ := ((hband 1 hu1).thinBand hw0 hw1).exists_opens (hthin 1 hu1)
  set K₀ : FramedLink I U := ⟨bandSet b₀, n, b₀, hb₀, rfl⟩ with hK₀
  set K₁ : FramedLink I U := ⟨bandSet b₁, n, b₁, hb₁, rfl⟩ with hK₁
  have hK₀e : Subtype.val '' (K₀ : Set U) = bandSet (thinBand w (F 0)) := image_val_bandSet hb₀e
  have hK₁e : Subtype.val '' (K₁ : Set U) = bandSet (thinBand w (F 1)) := image_val_bandSet hb₁e
  -- the thin bands move inside `U`
  have e01 : K₀.BandIsotopic K₁ :=
    FramedLink.bandIsotopic_opens_of_forall_mem (F := fun u => thinBand w (F u))
      (fun i => contMDiff_thinBand_family hF contDiff_const i)
      (fun u hu => (hband u hu).thinBand hw0 hw1) hthin hK₀e hK₁e
  -- each end link shrinks to its thin bands inside itself
  have hshrink : ∀ v ∈ Icc (0 : ℝ) 1, bandSet (F v) ⊆ U → ∀ K K₀ : FramedLink I U,
      Subtype.val '' (K : Set U) = bandSet (F v) →
      Subtype.val '' (K₀ : Set U) = bandSet (thinBand w (F v)) → K.BandIsotopic K₀ := by
    intro v hv hvU K K₀ hK hK₀
    have hpos : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (1 - u) + u * w ∧ (1 - u) + u * w ≤ 1 := by
      intro u hu
      constructor
      · rcases hu.1.eq_or_lt with h0 | h0
        · rw [← h0]
          norm_num
        · have := mul_pos h0 hw0
          linarith [hu.2]
      · have := mul_le_mul_of_nonneg_left hw1 hu.1
        linarith
    refine FramedLink.bandIsotopic_opens_of_forall_mem
      (F := fun u => thinBand ((1 - u) + u * w) (F v))
      (fun i => ?_) (fun u hu => (hband v hv).thinBand (hpos u hu).1 (hpos u hu).2)
      (fun u hu i s t ht => ?_) ?_ ?_
    · have hc : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
          fun q : ℝ × ℝ × ℝ => (v, q.2) :=
        contMDiff_iff_contDiff.2 (contDiff_const.prodMk contDiff_snd)
      exact contMDiff_thinBand_family (F := fun _ => F v) (fun i => (hF i).comp hc)
        (w := fun u => (1 - u) + u * w) (by fun_prop) i
    · rw [thinBand_apply]
      refine hvU ⟨i, s, _, ?_, rfl⟩
      rw [abs_mul, abs_of_pos (hpos u hu).1]
      exact (mul_le_of_le_one_right (hpos u hu).1.le ht).trans (hpos u hu).2
    · rw [hK]
      simp [thinBand_one]
    · rw [hK₀]
      simp
  exact Relation.EqvGen.trans _ _ _ (hshrink 0 hu0 h0 K K₀ hK hK₀e).isotopic
    (Relation.EqvGen.trans _ _ _ e01.isotopic
      (Relation.EqvGen.symm _ _ (hshrink 1 hu1 h1 K' K₁ hK' hK₁e).isotopic))

/-- The underlying set of the image of a framed link of an open subset under the inclusion is the
image of its underlying set. -/
theorem FramedLink.coe_map_subtype_val [IsManifold I ∞ M] [T2Space M]
    {U : TopologicalSpace.Opens M} (L : FramedLink I U) :
    ((L.map (Subtype.val : U → M) : FramedLink I M) : Set M) = Subtype.val '' (L : Set U) := by
  obtain ⟨n, b, hb, -, hL⟩ := L.exists_bands_subtype_val
  exact FramedLink.coe_ofSet ⟨n, b, hb, hL⟩

end Skein

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-! ### Thin sets -/

omit [FiniteDimensional ℝ E] in
/-- Read in the chart at `x₀`, the range of a smooth map of the plane into a manifold has
Hausdorff dimension at most two. -/
theorem dimH_image_extChartAt_range_le {g : ℝ × ℝ → M}
    (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ g) (x₀ : M) :
    dimH (extChartAt 𝓘(ℝ, E) x₀ '' (range g ∩ (extChartAt 𝓘(ℝ, E) x₀).source)) ≤ 2 := by
  set ψ := extChartAt 𝓘(ℝ, E) x₀ with hψ
  have himg : ψ '' (range g ∩ ψ.source) = (ψ ∘ g) '' (g ⁻¹' ψ.source) := by
    ext y
    constructor
    · rintro ⟨x, ⟨⟨q, rfl⟩, hq⟩, rfl⟩
      exact ⟨q, hq, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨g q, ⟨⟨q, rfl⟩, hq⟩, rfl⟩
  have hsm : ContDiffOn ℝ ∞ (ψ ∘ g) (g ⁻¹' ψ.source) := contDiffOn_extChartAt_comp hg x₀
  have hDo : IsOpen (g ⁻¹' ψ.source) := isOpen_preimage_extChartAt_source hg.continuous x₀
  rw [himg]
  refine (dimH_image_le_of_locally_lipschitzOn fun q hq => ?_).trans ?_
  · have hat : ContDiffAt ℝ 1 (ψ ∘ g) q :=
      ((hsm q hq).contDiffAt (hDo.mem_nhds hq)).of_le (by simp)
    obtain ⟨C, t, ht, hlip⟩ := hat.exists_lipschitzOnWith
    exact ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, hlip⟩
  · calc dimH (g ⁻¹' ψ.source) ≤ dimH (univ : Set (ℝ × ℝ)) := dimH_mono (subset_univ _)
      _ = Module.finrank ℝ (ℝ × ℝ) := Real.dimH_univ_eq_finrank _
      _ = 2 := by simp [Module.finrank_prod]

/-- The subset `Z` of the manifold `M` is *thin at* `x₀`: the part of `Z` in the domain of the
chart at `x₀`, read in this chart, has Hausdorff dimension less than the dimension of `M`.  Every
neighbourhood of `x₀` then contains points outside `Z`. -/
def IsThinAt (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] (x₀ : M) (Z : Set M) : Prop :=
  dimH (extChartAt 𝓘(ℝ, E) x₀ '' (Z ∩ (extChartAt 𝓘(ℝ, E) x₀).source)) < Module.finrank ℝ E

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The union of two sets that are thin at `x₀` is thin at `x₀`. -/
theorem IsThinAt.union {x₀ : M} {Z Z' : Set M} (h : IsThinAt E x₀ Z) (h' : IsThinAt E x₀ Z') :
    IsThinAt E x₀ (Z ∪ Z') := by
  unfold IsThinAt at h h' ⊢
  rw [union_inter_distrib_right, image_union, dimH_union]
  exact max_lt h h'

omit [FiniteDimensional ℝ E] in
/-- In a manifold of dimension at least three, the union of the ranges of countably many smooth
maps of the plane is thin at every point. -/
theorem isThinAt_iUnion_range (hE : 2 < Module.finrank ℝ E) {ι : Type*} [Countable ι]
    {g : ι → ℝ × ℝ → M} (hg : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (g i)) (x₀ : M) :
    IsThinAt E x₀ (⋃ i, range (g i)) := by
  unfold IsThinAt
  rw [iUnion_inter, image_iUnion, dimH_iUnion]
  refine lt_of_le_of_lt (iSup_le fun i => dimH_image_extChartAt_range_le (hg i) x₀) ?_
  exact_mod_cast hE

/-! ### Isotopy after a push -/

/-- Two framed links `L`, `L'` of `M` are *isotopic after every push into* the open subset `U`:
there is a set `Z`, thin at `x₀` and containing both links, such that for every smooth injective
map `φ` of `M` into itself with injective differentials which sends `Z` into `U`, the framed
links of `U` with the images `φ '' L` and `φ '' L'` are isotopic in `U`. -/
def FramedLink.PushIsotopic (U : TopologicalSpace.Opens M) (x₀ : M)
    (L L' : FramedLink 𝓘(ℝ, E) M) : Prop :=
  ∃ Z : Set M, IsThinAt E x₀ Z ∧ (L : Set M) ⊆ Z ∧ (L' : Set M) ⊆ Z ∧
    ∀ φ : M → M, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ → Injective φ →
      (∀ y, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ y)) → (∀ y ∈ Z, φ y ∈ U) →
      ∀ K K' : FramedLink 𝓘(ℝ, E) U, Subtype.val '' (K : Set U) = φ '' (L : Set M) →
        Subtype.val '' (K' : Set U) = φ '' (L' : Set M) → K.IsotopicB K'

omit [FiniteDimensional ℝ E] in
/-- In a manifold of dimension at least three, every framed link is isotopic to itself after
every push. -/
theorem FramedLink.PushIsotopic.refl (hE : 2 < Module.finrank ℝ E) (U : TopologicalSpace.Opens M)
    (x₀ : M) (L : FramedLink 𝓘(ℝ, E) M) : L.PushIsotopic U x₀ L := by
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  have hL' : (L : Set M) = bandSet b := hL
  have hsub : (L : Set M) ⊆ ⋃ i, range (b i) := by
    rw [hL']
    rintro x ⟨i, s, t, -, rfl⟩
    exact mem_iUnion.2 ⟨i, ⟨(s, t), rfl⟩⟩
  refine ⟨⋃ i, range (b i), isThinAt_iUnion_range hE hb.1 x₀, hsub, hsub,
    fun φ _ _ _ _ K K' hK hK' => ?_⟩
  have hKK' : K = K' :=
    FramedLink.ext (Set.image_injective.2 Subtype.val_injective (hK.trans hK'.symm))
  rw [hKK']
  exact Relation.EqvGen.refl _

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- Isotopy after every push is symmetric. -/
theorem FramedLink.PushIsotopic.symm {U : TopologicalSpace.Opens M} {x₀ : M}
    {L L' : FramedLink 𝓘(ℝ, E) M} (h : L.PushIsotopic U x₀ L') : L'.PushIsotopic U x₀ L := by
  obtain ⟨Z, hZ, hL, hL', h⟩ := h
  exact ⟨Z, hZ, hL', hL, fun φ h1 h2 h3 h4 K K' hK hK' =>
    Relation.EqvGen.symm _ _ (h φ h1 h2 h3 h4 K' K hK' hK)⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- Isotopy after every push is transitive. -/
theorem FramedLink.PushIsotopic.trans {U : TopologicalSpace.Opens M} {x₀ : M}
    {L L' L'' : FramedLink 𝓘(ℝ, E) M} (h : L.PushIsotopic U x₀ L')
    (h' : L'.PushIsotopic U x₀ L'') : L.PushIsotopic U x₀ L'' := by
  obtain ⟨Z, hZ, hL, hL', h⟩ := h
  obtain ⟨Z', hZ', hL₂', hL'', h'⟩ := h'
  refine ⟨Z ∪ Z', hZ.union hZ', hL.trans subset_union_left, hL''.trans subset_union_right,
    fun φ h1 h2 h3 h4 K K'' hK hK'' => ?_⟩
  have := K.isManifold
  have := K.t2Space
  -- the middle link, pushed by `φ`, is a framed link of `U`
  obtain ⟨n, b, hb, hbL'⟩ := L'.exists_bands_image h1 h2.injOn (fun y _ => h3 y)
    (fun y _ => BoundarylessManifold.isInteriorPoint)
  have hbU : ∀ i s t, |t| ≤ 1 → b i (s, t) ∈ U := by
    intro i s t ht
    have hmem : b i (s, t) ∈ φ '' (L' : Set M) := by
      rw [hbL']
      exact ⟨i, s, t, ht, rfl⟩
    obtain ⟨y, hy, hyb⟩ := hmem
    rw [← hyb]
    exact h4 y (Or.inl (hL' hy))
  obtain ⟨b', hb', hb'e⟩ := hb.exists_opens hbU
  have hK' : Subtype.val '' ((⟨bandSet b', n, b', hb', rfl⟩ : FramedLink 𝓘(ℝ, E) U) : Set U) =
      φ '' (L' : Set M) := (image_val_bandSet hb'e).trans hbL'.symm
  exact Relation.EqvGen.trans _ _ _
    (h φ h1 h2 h3 (fun y hy => h4 y (Or.inl hy)) K _ hK hK')
    (h' φ h1 h2 h3 (fun y hy => h4 y (Or.inr hy)) _ K'' hK' hK'')

omit [FiniteDimensional ℝ E] in
/-- In a manifold of dimension at least three, framed links joined by an isotopy of bands are
isotopic after every push: the thin set is made of the bands at the two ends and of the surfaces
swept out by the cores. -/
theorem FramedLink.BandIsotopic.pushIsotopic (hE : 2 < Module.finrank ℝ E)
    (U : TopologicalSpace.Opens M) (x₀ : M) {L L' : FramedLink 𝓘(ℝ, E) M}
    (h : L.BandIsotopic L') : L.PushIsotopic U x₀ L' := by
  obtain ⟨n, F, hF, hband, h0, h1⟩ := h
  have hu0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hu1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- the three families of surfaces
  set G : Fin n ⊕ (Fin n ⊕ Fin n) → ℝ × ℝ → M :=
    Sum.elim (fun i => F 0 i) (Sum.elim (fun i => F 1 i) fun i q => F q.1 i (q.2, 0)) with hG
  have hGs : ∀ j, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (G j) := by
    rintro (i | i | i)
    · exact (hband 0 hu0).1 i
    · exact (hband 1 hu1).1 i
    · have hc : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
          fun q : ℝ × ℝ => (q.1, (q.2, (0 : ℝ))) :=
        contMDiff_iff_contDiff.2 (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
      exact (hF i).comp hc
  have hL : (L : Set M) ⊆ ⋃ j, range (G j) := by
    rw [h0]
    rintro x ⟨i, s, t, -, rfl⟩
    exact mem_iUnion.2 ⟨Sum.inl i, ⟨(s, t), rfl⟩⟩
  have hL' : (L' : Set M) ⊆ ⋃ j, range (G j) := by
    rw [h1]
    rintro x ⟨i, s, t, -, rfl⟩
    exact mem_iUnion.2 ⟨Sum.inr (Sum.inl i), ⟨(s, t), rfl⟩⟩
  refine ⟨⋃ j, range (G j), isThinAt_iUnion_range hE hGs x₀, hL, hL',
    fun φ hφ hinj hd hφU K K' hK hK' => ?_⟩
  refine FramedLink.isotopicB_opens_of_core_mem (F := fun u i p => φ (F u i p))
    (fun i => hφ.comp (hF i))
    (fun u hu => (hband u hu).comp_of_injOn hφ hinj.injOn (fun y _ => hd y)
      fun y _ => BoundarylessManifold.isInteriorPoint) ?_ ?_ (fun u hu i s => ?_) ?_ ?_
  · rw [bandSet_comp, ← h0]
    rintro _ ⟨y, hy, rfl⟩
    exact hφU y (hL hy)
  · rw [bandSet_comp, ← h1]
    rintro _ ⟨y, hy, rfl⟩
    exact hφU y (hL' hy)
  · exact hφU _ (mem_iUnion.2 ⟨Sum.inr (Sum.inr i), ⟨(u, s), rfl⟩⟩)
  · rw [hK, bandSet_comp, ← h0]
  · rw [hK', bandSet_comp, ← h1]

omit [FiniteDimensional ℝ E] in
/-- In a manifold of dimension at least three, isotopic framed links are isotopic after every
push. -/
theorem FramedLink.IsotopicB.pushIsotopic (hE : 2 < Module.finrank ℝ E)
    (U : TopologicalSpace.Opens M) (x₀ : M) {L L' : FramedLink 𝓘(ℝ, E) M}
    (h : L.IsotopicB L') : L.PushIsotopic U x₀ L' :=
  FramedLink.IsotopicB.of_bandIsotopic_le
    ⟨FramedLink.PushIsotopic.refl hE U x₀, FramedLink.PushIsotopic.symm,
      FramedLink.PushIsotopic.trans⟩
    (fun _ _ h => h.pushIsotopic hE U x₀) h

/-! ### The complement of a point -/

/-- A homeomorphism of a space which is the identity outside a set `K` maps `K` into itself. -/
theorem _root_.Homeomorph.apply_mem_of_eq_self {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X)
    {K : Set X} (h : ∀ y, y ∉ K → T y = y) {y : X} (hy : y ∈ K) : T y ∈ K := by
  by_contra hTy
  have h1 : T y = y := T.injective (h (T y) hTy)
  rw [h1] at hTy
  exact hTy hy

/-- **Isotopy in the complement of a point.**  Let `M` be a Hausdorff manifold of dimension at
least three, modelled on a vector space, and `x₀` a point of `M`.  Framed links of the complement
of `x₀` whose images in `M` are isotopic are isotopic in the complement of `x₀`. -/
theorem FramedLink.isotopicB_of_isotopicB_map_val_compl_singleton [T2Space M]
    (hE : 2 < Module.finrank ℝ E) {x₀ : M} {U : TopologicalSpace.Opens M}
    (hU : (U : Set M) = {x₀}ᶜ) {L₀ L₁ : FramedLink 𝓘(ℝ, E) U}
    (h : (L₀.map (Subtype.val : U → M) : FramedLink 𝓘(ℝ, E) M).IsotopicB
      (L₁.map Subtype.val)) : L₀.IsotopicB L₁ := by
  obtain ⟨Z, hZ, hZ₀, hZ₁, hpush⟩ := h.pushIsotopic hE U x₀
  rw [FramedLink.coe_map_subtype_val] at hZ₀ hZ₁
  simp only [FramedLink.coe_map_subtype_val] at hpush
  set ψ := extChartAt 𝓘(ℝ, E) x₀ with hψ
  set C : Set M := Subtype.val '' (L₀ : Set U) ∪ Subtype.val '' (L₁ : Set U) with hC
  have hCc : IsClosed C :=
    ((L₀.isCompact_coe.image continuous_subtype_val).union
      (L₁.isCompact_coe.image continuous_subtype_val)).isClosed
  have hx₀C : x₀ ∉ C := by
    rintro (⟨y, -, hy⟩ | ⟨y, -, hy⟩)
    · have := y.2
      rw [← SetLike.mem_coe, hU, hy] at this
      exact this rfl
    · have := y.2
      rw [← SetLike.mem_coe, hU, hy] at this
      exact this rfl
  -- a ball of the chart at `x₀` whose points are off the two links
  have hB : IsOpen (ψ.target ∩ ψ.symm ⁻¹' Cᶜ) :=
    (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target x₀)
      hCc.isOpen_compl
  have hcB : ψ x₀ ∈ ψ.target ∩ ψ.symm ⁻¹' Cᶜ := by
    refine ⟨mem_extChartAt_target x₀, ?_⟩
    show ψ.symm (ψ x₀) ∉ C
    rw [ψ.left_inv (mem_extChartAt_source x₀)]
    exact hx₀C
  obtain ⟨ρ, hρ, hρB⟩ := Metric.isOpen_iff.1 hB _ hcB
  -- a point of this ball off the thin set
  obtain ⟨y₁, hy₁Z, hy₁ρ⟩ := (dense_compl_of_dimH_lt_finrank hZ).exists_mem_open isOpen_ball
    (⟨ψ x₀, mem_ball_self hρ⟩ : (ball (ψ x₀) ρ).Nonempty)
  -- the push of this point to the centre
  have hseg : segment ℝ y₁ (ψ x₀) ⊆ ball (ψ x₀) ρ :=
    (convex_ball _ _).segment_subset hy₁ρ (mem_ball_self hρ)
  obtain ⟨Kc, T, hKc, hKcρ, hT, hTy₁⟩ := SmoothPush.exists_isPush_segment isOpen_ball hseg
  have hKt : Kc ⊆ ψ.target := fun y hy => (hρB (hKcρ hy)).1
  have hTsymm : ∀ y, y ∉ Kc → T.symm y = y := fun y hy => by
    rw [Homeomorph.symm_apply_eq, hT.eq_self y hy]
  set φ : M → M := Manifold.chartExtend 𝓘(ℝ, E) x₀ Kc T with hφ
  set φ' : M → M := Manifold.chartExtend 𝓘(ℝ, E) x₀ Kc T.symm with hφ'
  have hφs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ := by
    have h1 := Manifold.contMDiff_chartExtend (I := 𝓘(ℝ, E)) (V := ℝ) (a := x₀) hKc hKt
      (g := fun p : ℝ × E => T p.2) (hT.contDiff.comp contDiff_snd)
      (fun _ y hy => hT.eq_self y hy) (fun _ y hy => T.apply_mem_of_eq_self hT.eq_self hy)
    exact h1.comp (contMDiff_const.prodMk contMDiff_id : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E))
      ∞ fun x : M => ((0 : ℝ), x))
  have hφ's : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ' := by
    have h1 := Manifold.contMDiff_chartExtend (I := 𝓘(ℝ, E)) (V := ℝ) (a := x₀) hKc hKt
      (g := fun p : ℝ × E => T.symm p.2) (hT.contDiff_symm.comp contDiff_snd)
      (fun _ y hy => hTsymm y hy) (fun _ y hy => T.symm.apply_mem_of_eq_self hTsymm hy)
    exact h1.comp (contMDiff_const.prodMk contMDiff_id : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E))
      ∞ fun x : M => ((0 : ℝ), x))
  have hinv : ∀ x, φ' (φ x) = x :=
    Manifold.chartExtend_chartExtend hKt (fun y hy => T.apply_mem_of_eq_self hT.eq_self hy)
      T.symm_apply_apply
  have hφinj : Injective φ := LeftInverse.injective hinv
  have hφd : ∀ y, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ y) := fun y =>
    injective_mfderiv_of_leftInverse (hφs.mdifferentiableAt (by simp))
      (hφ's.mdifferentiableAt (by simp)) hinv
  -- the push carries the point to `x₀` and fixes the two links
  have hy₁t : y₁ ∈ ψ.target := (hρB hy₁ρ).1
  have hφx₁ : φ (ψ.symm y₁) = x₀ := by
    rw [hφ, Manifold.chartExtend_of_mem_source hT.eq_self (ψ.map_target hy₁t),
      ψ.right_inv hy₁t, hTy₁, ψ.left_inv (mem_extChartAt_source x₀)]
  have hφC : ∀ x ∈ C, φ x = x := by
    intro x hx
    refine Manifold.chartExtend_of_notMem ?_
    rintro ⟨y, hy, rfl⟩
    exact (hρB (hKcρ hy)).2 hx
  have hφZ : ∀ y ∈ Z, φ y ∈ U := by
    intro y hy
    rw [← SetLike.mem_coe, hU]
    intro hyx₀
    have hyx₁ : y = ψ.symm y₁ := hφinj ((mem_singleton_iff.1 hyx₀).trans hφx₁.symm)
    refine hy₁Z ⟨y, ⟨hy, ?_⟩, ?_⟩
    · rw [hyx₁]
      exact ψ.map_target hy₁t
    · rw [hyx₁, ψ.right_inv hy₁t]
  refine hpush φ hφs hφinj hφd hφZ L₀ L₁ ?_ ?_
  · rw [image_congr fun x hx => hφC x (Or.inl hx), image_id']
  · rw [image_congr fun x hx => hφC x (Or.inr hx), image_id']

end Skein
