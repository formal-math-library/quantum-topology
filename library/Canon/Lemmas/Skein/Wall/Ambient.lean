/-
Ambient moves of boundary tangles: interior diffeotopies of the thickened surface, and thinning
of the bands.
-/
import Canon.Lemmas.Skein.BandFamilyMap
import Canon.Lemmas.Skein.TangleStack

/-!
# Ambient moves of boundary tangles

A boundary tangle of a thickened surface `S × ℝ` is moved most easily by moving the whole space.
An *interior diffeotopy* is a jointly smooth family of maps `Φ u` of a manifold into itself which
starts at the identity and whose members, for `0 ≤ u ≤ 1`, are injective immersions that move
interior points only, to interior points.  The boundary points stay where they are; so the ends
of a boundary tangle, their heights and their labels are not touched, and the image of a boundary
tangle is a boundary tangle, isotopic to the first one.

The bands of a boundary tangle can also be *thinned*: the band over the parameter `t` is replaced
by its middle part of relative width `ρ t`, the full width being kept at the ends.  This is an
isotopy, too.

## Main definitions

* `Skein.IsInteriorDiffeotopy J Φ`: the family `Φ` is an interior diffeotopy.
* `Skein.thinMap ρ`: the map `(t, s) ↦ (t, ρ t * s)` of the strip.

## Main results

* `Skein.IsTangleParam.comp_diffeotopy`: an interior diffeotopy carries a parametrisation of a
  boundary tangle to a parametrisation of a boundary tangle.
* `Skein.StatedTangle.exists_isotopicB_image`: the image of a stated boundary tangle under the
  end of an interior diffeotopy is a stated boundary tangle isotopic to it, with the same ends.
* `Skein.IsTangleParam.thin`: thinning.
* `Skein.StatedTangle.isotopicB_thin_comp_diffeotopy`: thinning followed by the end of an
  interior diffeotopy, as one isotopy.
-/

open Set Function
open scoped Manifold ContDiff Topology

namespace Skein

section Diffeotopy

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H') {M : Type*} [TopologicalSpace M]
  [ChartedSpace H' M]

/-- The family of maps `Φ u : M → M` is an **interior diffeotopy**: the map `(u, x) ↦ Φ u x` is
smooth, `Φ 0` is the identity, and for `0 ≤ u ≤ 1` the map `Φ u` is injective, its differential
is injective at every point, and it moves interior points only, to interior points. -/
structure IsInteriorDiffeotopy (Φ : ℝ → M → M) : Prop where
  /-- The family is jointly smooth. -/
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞ fun q : ℝ × M => Φ q.1 q.2
  /-- The family starts at the identity. -/
  zero : Φ 0 = id
  /-- The maps of the family are injective. -/
  injective : ∀ u ∈ Icc (0 : ℝ) 1, Injective (Φ u)
  /-- The maps of the family are immersions. -/
  injective_mfderiv : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, Injective (mfderiv J J (Φ u) x)
  /-- The maps of the family move interior points only, to interior points. -/
  isInteriorPoint : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, Φ u x ≠ x →
    J.IsInteriorPoint x ∧ J.IsInteriorPoint (Φ u x)

namespace IsInteriorDiffeotopy

variable {J} {Φ : ℝ → M → M}

/-- Each map of an interior diffeotopy is smooth. -/
theorem contMDiff_apply (h : IsInteriorDiffeotopy J Φ) (u : ℝ) : ContMDiff J J ∞ (Φ u) :=
  h.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)

/-- An interior diffeotopy fixes the boundary points. -/
theorem apply_of_mem_boundary (h : IsInteriorDiffeotopy J Φ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    {x : M} (hx : x ∈ J.boundary M) : Φ u x = x := by
  by_contra hne
  exact (J.isInteriorPoint_iff_not_isBoundaryPoint x).1 (h.isInteriorPoint u hu x hne).1 hx

/-- An interior diffeotopy sends a point to an interior point exactly when the point is an
interior point. -/
theorem isInteriorPoint_apply_iff (h : IsInteriorDiffeotopy J Φ) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) {x : M} : J.IsInteriorPoint (Φ u x) ↔ J.IsInteriorPoint x := by
  by_cases hx : Φ u x = x
  · rw [hx]
  · exact iff_of_true (h.isInteriorPoint u hu x hx).2 (h.isInteriorPoint u hu x hx).1

/-- An interior diffeotopy sends a point to a boundary point exactly when the point is a
boundary point. -/
theorem apply_mem_boundary_iff (h : IsInteriorDiffeotopy J Φ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    {x : M} : Φ u x ∈ J.boundary M ↔ x ∈ J.boundary M := by
  rw [← ModelWithCorners.compl_interior, mem_compl_iff, mem_compl_iff]
  exact not_congr (h.isInteriorPoint_apply_iff hu)

variable {n m : ℕ} {c : Fin n → ℝ × ℝ → M} {a : Fin m → ℝ × ℝ → M}

/-- An interior diffeotopy carries a system of bands to a system of bands. -/
theorem isBandSystem_comp (h : IsInteriorDiffeotopy J Φ) (hc : IsBandSystem J c a) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : IsBandSystem J (fun i => Φ u ∘ c i) (fun j => Φ u ∘ a j) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
  refine ⟨h1.comp_of_injOn (h.contMDiff_apply u) (h.injective u hu).injOn
      (fun x _ => h.injective_mfderiv u hu x) fun x hx => ?_,
    fun j => (h.contMDiff_apply u).comp_contMDiffOn (h2 j), fun j p hp => ?_,
    fun j j' p hp p' hp' heq => h4 j j' p hp p' hp' (h.injective u hu heq),
    fun j p hp => (h.apply_mem_boundary_iff hu).trans (h5 j p hp), ?_⟩
  · obtain ⟨i, s, t, ht, rfl⟩ := hx
    exact (h.isInteriorPoint_apply_iff hu).2 (h1.2.2.2.2 i s t ht)
  · have hd : MDifferentiableAt J J (Φ u) (a j p) :=
      (h.contMDiff_apply u).mdifferentiableAt (by simp)
    rw [mfderiv_comp_mfderivWithin p hd (((h2 j).mdifferentiableOn (by simp)) p hp)
      (TangleStack.uniqueMDiffOn_bandRect p hp)]
    exact (h.injective_mfderiv u hu _).comp (h3 j p hp)
  · rw [TangleStack.bandSet_comp, TangleStack.arcBandSet_comp]
    exact (disjoint_image_iff (h.injective u hu)).2 h6

/-- The images of a system of bands under the maps of an interior diffeotopy form a smooth
deformation of systems of bands. -/
theorem isSmoothBandDeformation_comp (h : IsInteriorDiffeotopy J Φ) (hc : IsBandSystem J c a) :
    IsSmoothBandDeformation J (fun u i => Φ u ∘ c i) (fun u j => Φ u ∘ a j) := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · exact h.contMDiff.comp
      (contDiff_fst.contMDiff.prodMk ((hc.1.1 i).comp contDiff_snd.contMDiff))
  · refine h.contMDiff.comp_contMDiffOn
      (contDiff_fst.contMDiff.contMDiffOn.prodMk
        ((hc.2.1 j).comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2))

end IsInteriorDiffeotopy

end Diffeotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {L : Type*} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- The points of the ends of the rectangles of a system of bands are boundary points. -/
theorem IsBandSystem.end_mem_boundary (h : IsBandSystem (I.prod 𝓘(ℝ, ℝ)) c a) (j : Fin m)
    {t : ℝ} (ht : t ∈ ({0, 1} : Set ℝ)) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    a j (t, s) ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := by
  have hp : (t, s) ∈ bandRect := by
    rcases ht with rfl | rfl
    · exact ⟨⟨le_rfl, zero_le_one⟩, hs⟩
    · exact ⟨⟨zero_le_one, le_rfl⟩, hs⟩
  exact (h.2.2.2.2.1 j (t, s) hp).2 ht

/-- A boundary point of a system of bands is fixed by an interior diffeotopy. -/
theorem IsInteriorDiffeotopy.apply_end {Φ : ℝ → S × ℝ → S × ℝ}
    (hΦ : IsInteriorDiffeotopy (I.prod 𝓘(ℝ, ℝ)) Φ) (h : IsBandSystem (I.prod 𝓘(ℝ, ℝ)) c a)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (j : Fin m) {t : ℝ} (ht : t ∈ ({0, 1} : Set ℝ)) {s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) : Φ u (a j (t, s)) = a j (t, s) :=
  hΦ.apply_of_mem_boundary hu (h.end_mem_boundary j ht hs)

/-- An interior diffeotopy of the thickened surface carries a parametrisation of a boundary
tangle to a parametrisation of a boundary tangle: the boundary points, in particular the ends,
do not move. -/
theorem IsTangleParam.comp_diffeotopy {Φ : ℝ → S × ℝ → S × ℝ}
    (hΦ : IsInteriorDiffeotopy (I.prod 𝓘(ℝ, ℝ)) Φ) (h : IsTangleParam I X c a) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : IsTangleParam I X (fun i => Φ u ∘ c i) (fun j => Φ u ∘ a j) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨hΦ.isBandSystem_comp h1 hu, fun j t ht s hs => ?_, fun j t ht => ?_, ?_⟩
  · show (Φ u (a j (t, s))).1 ∈ X ∧ (Φ u (a j (t, s))).1 = (Φ u (a j (t, 0))).1
    rw [hΦ.apply_end h1 hu j ht hs, hΦ.apply_end h1 hu j ht h0]
    exact h2 j t ht s hs
  · refine (h3 j t ht).congr fun s hs => ?_
    show (a j (t, s)).2 = (Φ u (a j (t, s))).2
    rw [hΦ.apply_end h1 hu j ht hs]
  · rw [TangleStack.bandSystemSet_comp]
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpb hqb hpq hheight
    have hpb' := (hΦ.apply_mem_boundary_iff hu).1 hpb
    have hqb' := (hΦ.apply_mem_boundary_iff hu).1 hqb
    rw [hΦ.apply_of_mem_boundary hu hpb'] at hpq hheight ⊢
    rw [hΦ.apply_of_mem_boundary hu hqb'] at hpq hheight ⊢
    exact h4 p hp q hq hpb' hqb' hpq hheight

/-- The labelled ends of the rectangles of a boundary tangle are not moved by an interior
diffeotopy. -/
theorem IsTangleParam.bandEnds_comp_diffeotopy {Φ : ℝ → S × ℝ → S × ℝ}
    (hΦ : IsInteriorDiffeotopy (I.prod 𝓘(ℝ, ℝ)) Φ) (h : IsTangleParam I X c a) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (σ : Fin m → Bool → L) :
    bandEnds (fun j => Φ u ∘ a j) σ = bandEnds a σ := by
  have h0 : (0 : ℝ) ∈ ({0, 1} : Set ℝ) := Or.inl rfl
  have h1 : (1 : ℝ) ∈ ({0, 1} : Set ℝ) := Or.inr rfl
  funext l
  ext p
  simp only [bandEnds, mem_ofPred_eq, comp_apply]
  refine exists_congr fun j => exists_congr fun s => and_congr_right fun hs => ?_
  rw [hΦ.apply_end h.1 hu j h0 hs, hΦ.apply_end h.1 hu j h1 hs]

/-- The image of a stated boundary tangle under the end of an interior diffeotopy of the
thickened surface is a stated boundary tangle isotopic to it, with the same labelled ends. -/
theorem StatedTangle.exists_isotopicB_image (T : StatedTangle I X L) {Φ : ℝ → S × ℝ → S × ℝ}
    (hΦ : IsInteriorDiffeotopy (I.prod 𝓘(ℝ, ℝ)) Φ) :
    ∃ T' : StatedTangle I X L, T.IsotopicB T' ∧ T'.1.1 = Φ 1 '' T.1.1 ∧ T'.1.2 = T.1.2 := by
  obtain ⟨n, m, c, a, σ, ht, hB, he⟩ := T.2
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hB' : Φ 1 '' T.1.1 = bandSystemSet (fun i => Φ 1 ∘ c i) (fun j => Φ 1 ∘ a j) := by
    rw [TangleStack.bandSystemSet_comp, hB]
  have he' : T.1.2 = bandEnds (fun j => Φ 1 ∘ a j) σ := by
    rw [ht.bandEnds_comp_diffeotopy hΦ h11, he]
  refine ⟨⟨(Φ 1 '' T.1.1, T.1.2), n, m, _, _, σ, ht.comp_diffeotopy hΦ h11, hB', he'⟩,
    ⟨n, m, fun u i => Φ u ∘ c i, fun u j => Φ u ∘ a j, σ, hΦ.isSmoothBandDeformation_comp ht.1,
      fun u hu => ht.comp_diffeotopy hΦ hu, ?_, ?_⟩, rfl, rfl⟩
  · refine Prod.ext ?_ ?_
    · show T.1.1 = bandSystemSet (fun i => Φ 0 ∘ c i) (fun j => Φ 0 ∘ a j)
      rw [TangleStack.bandSystemSet_comp, hΦ.zero, image_id, hB]
    · show T.1.2 = bandEnds (fun j => Φ 0 ∘ a j) σ
      rw [ht.bandEnds_comp_diffeotopy hΦ h01, he]
  · exact Prod.ext hB' he'

/-! ### Thinning the bands -/

/-- The thinning map of the strip for the width function `ρ`: the point `(t, s)` goes to
`(t, ρ t * s)`. -/
def thinMap (ρ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, ρ p.1 * p.2)

/-- The thinning map is smooth. -/
theorem contDiff_thinMap {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) : ContDiff ℝ ∞ (thinMap ρ) :=
  contDiff_fst.prodMk ((hρ.comp contDiff_fst).mul contDiff_snd)

/-- The thinning map for a width in `(0, 1]` maps the rectangle into itself. -/
theorem thinMap_mem_bandRect {ρ : ℝ → ℝ} (h01 : ∀ t, ρ t ∈ Ioc (0 : ℝ) 1) {p : ℝ × ℝ}
    (hp : p ∈ bandRect) : thinMap ρ p ∈ bandRect := by
  obtain ⟨h1, h2⟩ := hp
  have h3 := h01 p.1
  have h4 : |ρ p.1 * p.2| ≤ 1 := by
    rw [abs_mul, abs_of_pos h3.1]
    exact mul_le_one₀ h3.2 (abs_nonneg _) (abs_le.2 ⟨h2.1, h2.2⟩)
  exact ⟨h1, (abs_le.1 h4).1, (abs_le.1 h4).2⟩

/-- The differential of the thinning map for a positive width is injective. -/
theorem injective_mfderiv_thinMap {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hpos : ∀ t, 0 < ρ t)
    (p : ℝ × ℝ) : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (thinMap ρ) p) := by
  have hg : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1, q.2 / ρ q.1) :=
    contDiff_fst.prodMk (contDiff_snd.div (hρ.comp contDiff_fst) fun q => (hpos q.1).ne')
  refine injective_mfderiv_of_leftInverse (g := fun q : ℝ × ℝ => (q.1, q.2 / ρ q.1))
    ((contDiff_thinMap hρ).contMDiff.mdifferentiableAt (by simp))
    (hg.contMDiff.mdifferentiableAt (by simp)) fun q => ?_
  simp only [thinMap]
  rw [mul_div_cancel_left₀ _ (hpos q.1).ne']

/-- The set swept out by the middle parts of the annuli of a family of bands lies in the set
swept out by the family. -/
theorem bandSet_thin_subset {N : Type*} {b : Fin n → ℝ × ℝ → N} {ρc : Fin n → ℝ → ℝ}
    (h01 : ∀ i t, ρc i t ∈ Ioc (0 : ℝ) 1) :
    bandSet (fun i => b i ∘ thinMap (ρc i)) ⊆ bandSet b := by
  rintro x ⟨i, s, t, ht, rfl⟩
  refine ⟨i, s, ρc i s * t, ?_, rfl⟩
  rw [abs_mul, abs_of_pos (h01 i s).1]
  exact mul_le_one₀ (h01 i s).2 (abs_nonneg _) ht

/-- The set swept out by the middle parts of the rectangles of a family of bands with ends lies
in the set swept out by the family. -/
theorem arcBandSet_thin_subset {N : Type*} {d : Fin m → ℝ × ℝ → N} {ρa : Fin m → ℝ → ℝ}
    (h01 : ∀ j t, ρa j t ∈ Ioc (0 : ℝ) 1) :
    arcBandSet (fun j => d j ∘ thinMap (ρa j)) ⊆ arcBandSet d := by
  intro x hx
  obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hx
  exact mem_iUnion.2 ⟨j, thinMap (ρa j) p, thinMap_mem_bandRect (h01 j) hp, rfl⟩

section Thin

variable {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {b : Fin n → ℝ × ℝ → M} {d : Fin m → ℝ × ℝ → M} {ρc : Fin n → ℝ → ℝ} {ρa : Fin m → ℝ → ℝ}

/-- The middle parts of the annuli of a family of bands, of relative width given by periodic
functions with values in `(0, 1]`, form a family of bands. -/
theorem IsBandFamily.thin (hb : IsBandFamily J b) (hρ : ∀ i, ContDiff ℝ ∞ (ρc i))
    (hper : ∀ i t, ρc i (t + 1) = ρc i t) (h01 : ∀ i t, ρc i t ∈ Ioc (0 : ℝ) 1) :
    IsBandFamily J (fun i => b i ∘ thinMap (ρc i)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hb
  have habs : ∀ i s t, |t| ≤ 1 → |ρc i s * t| ≤ 1 := fun i s t ht => by
    rw [abs_mul, abs_of_pos (h01 i s).1]
    exact mul_le_one₀ (h01 i s).2 (abs_nonneg _) ht
  refine ⟨fun i => (h1 i).comp (contDiff_thinMap (hρ i)).contMDiff, fun i s t => ?_,
    fun i s t ht => ?_, fun i j s t s' t' ht ht' heq => ?_,
    fun i s t ht => h5 i s _ (habs i s t ht)⟩
  · show b i (s + 1, ρc i (s + 1) * t) = b i (s, ρc i s * t)
    rw [hper i s, h2 i s]
  · have hd1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) J (b i) (thinMap (ρc i) (s, t)) :=
      (h1 i).mdifferentiableAt (by simp)
    have hd2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (thinMap (ρc i)) (s, t) :=
      (contDiff_thinMap (hρ i)).contMDiff.mdifferentiableAt (by simp)
    rw [mfderiv_comp (s, t) hd1 hd2]
    exact (h3 i s _ (habs i s t ht)).comp
      (injective_mfderiv_thinMap (hρ i) (fun t => (h01 i t).1) (s, t))
  · obtain ⟨rfl, h6, k, rfl⟩ := h4 i j s _ s' _ (habs i s t ht) (habs j s' t' ht') heq
    have h7 : ρc i (s + k) = ρc i s := by
      have := (show Function.Periodic (ρc i) 1 from hper i).int_mul k s
      rwa [mul_one] at this
    rw [h7] at h6
    exact ⟨rfl, mul_left_cancel₀ (h01 i s).1.ne' h6, k, rfl⟩

/-- The middle parts of the bands of a system of bands, of relative width given by functions
with values in `(0, 1]`, periodic for the annuli, form a system of bands. -/
theorem IsBandSystem.thin (h : IsBandSystem J b d) (hρc : ∀ i, ContDiff ℝ ∞ (ρc i))
    (hper : ∀ i t, ρc i (t + 1) = ρc i t) (hc01 : ∀ i t, ρc i t ∈ Ioc (0 : ℝ) 1)
    (hρa : ∀ j, ContDiff ℝ ∞ (ρa j)) (ha01 : ∀ j t, ρa j t ∈ Ioc (0 : ℝ) 1) :
    IsBandSystem J (fun i => b i ∘ thinMap (ρc i)) (fun j => d j ∘ thinMap (ρa j)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hmaps : ∀ j, MapsTo (thinMap (ρa j)) bandRect bandRect := fun j p hp =>
    thinMap_mem_bandRect (ha01 j) hp
  refine ⟨h1.thin hρc hper hc01,
    fun j => (h2 j).comp (contDiff_thinMap (hρa j)).contMDiff.contMDiffOn (hmaps j),
    fun j p hp => ?_, fun j j' p hp p' hp' heq => ?_, fun j p hp => h5 j _ (hmaps j hp),
    h6.mono (bandSet_thin_subset hc01) (arcBandSet_thin_subset ha01)⟩
  · have hd1 : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) J (d j) bandRect (thinMap (ρa j) p) :=
      ((h2 j).mdifferentiableOn (by simp)) _ (hmaps j hp)
    have hd2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (thinMap (ρa j)) p :=
      (contDiff_thinMap (hρa j)).contMDiff.mdifferentiableAt (by simp)
    have hu := TangleStack.uniqueMDiffOn_bandRect p hp
    rw [mfderivWithin_comp p hd1 hd2.mdifferentiableWithinAt (hmaps j) hu,
      mfderivWithin_eq_mfderiv hu hd2]
    exact (h3 j _ (hmaps j hp)).comp
      (injective_mfderiv_thinMap (hρa j) (fun t => (ha01 j t).1) p)
  · obtain ⟨rfl, h7⟩ := h4 j j' _ (hmaps j hp) _ (hmaps j' hp') heq
    have h8 : p.1 = p'.1 := (Prod.ext_iff.1 h7).1
    have h9 : ρa j p.1 * p.2 = ρa j p'.1 * p'.2 := (Prod.ext_iff.1 h7).2
    rw [← h8] at h9
    exact ⟨rfl, Prod.ext h8 (mul_left_cancel₀ (ha01 j p.1).1.ne' h9)⟩

end Thin

/-- The middle parts of the bands of a boundary tangle, of relative width given by functions
with values in `(0, 1]`, periodic for the closed components and equal to `1` at the two ends of
the other components, form a boundary tangle. -/
theorem IsTangleParam.thin (h : IsTangleParam I X c a) {ρc : Fin n → ℝ → ℝ}
    {ρa : Fin m → ℝ → ℝ} (hρc : ∀ i, ContDiff ℝ ∞ (ρc i)) (hper : ∀ i t, ρc i (t + 1) = ρc i t)
    (hc01 : ∀ i t, ρc i t ∈ Ioc (0 : ℝ) 1) (hρa : ∀ j, ContDiff ℝ ∞ (ρa j))
    (ha01 : ∀ j t, ρa j t ∈ Ioc (0 : ℝ) 1) (ha0 : ∀ j, ρa j 0 = 1) (ha1 : ∀ j, ρa j 1 = 1) :
    IsTangleParam I X (fun i => c i ∘ thinMap (ρc i)) (fun j => a j ∘ thinMap (ρa j)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hend : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), ∀ s, (a j ∘ thinMap (ρa j)) (t, s) = a j (t, s) := by
    rintro j t (rfl | rfl) s
    · simp [thinMap, ha0 j]
    · simp [thinMap, ha1 j]
  have hsub : bandSystemSet (fun i => c i ∘ thinMap (ρc i)) (fun j => a j ∘ thinMap (ρa j)) ⊆
      bandSystemSet c a :=
    union_subset_union (bandSet_thin_subset hc01) (arcBandSet_thin_subset ha01)
  refine ⟨h1.thin hρc hper hc01 hρa ha01, fun j t ht s hs => ?_, fun j t ht => ?_,
    fun p hp q hq => h4 p (hsub hp) q (hsub hq)⟩
  · have e1 := hend j t ht s
    have e0 := hend j t ht 0
    show ((a j ∘ thinMap (ρa j)) (t, s)).1 ∈ X ∧
      ((a j ∘ thinMap (ρa j)) (t, s)).1 = ((a j ∘ thinMap (ρa j)) (t, 0)).1
    rw [e1, e0]
    exact h2 j t ht s hs
  · refine (h3 j t ht).congr fun s _ => ?_
    show (a j (t, s)).2 = ((a j ∘ thinMap (ρa j)) (t, s)).2
    rw [hend j t ht s]

/-- The labelled ends of the rectangles are not changed by thinning, if the full width is kept
at the ends. -/
theorem bandEnds_thin {N : Type*} {d : Fin m → ℝ × ℝ → N} {ρa : Fin m → ℝ → ℝ}
    (ha0 : ∀ j, ρa j 0 = 1) (ha1 : ∀ j, ρa j 1 = 1) (σ : Fin m → Bool → L) :
    bandEnds (fun j => d j ∘ thinMap (ρa j)) σ = bandEnds d σ := by
  funext l
  ext p
  simp only [bandEnds, mem_ofPred_eq, comp_apply, thinMap, ha0, ha1, one_mul]

/-- The width function of the thinning isotopy at the time `u`: it is `1` for `u ≤ 0` and `ρ`
for `u ≥ 1`. -/
noncomputable def thinWidth (ρ : ℝ → ℝ) (u t : ℝ) : ℝ :=
  1 - Real.smoothTransition u * (1 - ρ t)

/-- The width functions of the thinning isotopy take their values in `(0, 1]`. -/
theorem thinWidth_mem_Ioc {ρ : ℝ → ℝ} (h01 : ∀ t, ρ t ∈ Ioc (0 : ℝ) 1) (u t : ℝ) :
    thinWidth ρ u t ∈ Ioc (0 : ℝ) 1 := by
  have h1 := Real.smoothTransition.nonneg u
  have h2 := Real.smoothTransition.le_one u
  obtain ⟨h3, h4⟩ := h01 t
  unfold thinWidth
  constructor
  · nlinarith
  · nlinarith

/-- The width functions of the thinning isotopy depend smoothly on the time and the parameter
together. -/
theorem contDiff_thinWidth {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (q.2.1, thinWidth ρ q.1 q.2.1 * q.2.2) := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.1 := contDiff_fst.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.2 := contDiff_snd.comp contDiff_snd
  exact h1.prodMk ((contDiff_const.sub
    ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      (contDiff_const.sub (hρ.comp h1)))).mul h2)

/-- **Thinning followed by an interior diffeotopy is an isotopy.**  The image, under the end
of an interior diffeotopy of the thickened surface, of the stated boundary tangle made of the
middle parts of the bands of a stated boundary tangle is isotopic to that tangle: the bands are
thinned while the diffeotopy runs. -/
theorem StatedTangle.isotopicB_thin_comp_diffeotopy (h : IsTangleParam I X c a)
    (σ : Fin m → Bool → L) {ρc : Fin n → ℝ → ℝ} {ρa : Fin m → ℝ → ℝ}
    (hρc : ∀ i, ContDiff ℝ ∞ (ρc i)) (hper : ∀ i t, ρc i (t + 1) = ρc i t)
    (hc01 : ∀ i t, ρc i t ∈ Ioc (0 : ℝ) 1) (hρa : ∀ j, ContDiff ℝ ∞ (ρa j))
    (ha01 : ∀ j t, ρa j t ∈ Ioc (0 : ℝ) 1) (ha0 : ∀ j, ρa j 0 = 1) (ha1 : ∀ j, ρa j 1 = 1)
    {Φ : ℝ → S × ℝ → S × ℝ} (hΦ : IsInteriorDiffeotopy (I.prod 𝓘(ℝ, ℝ)) Φ)
    {T T' : StatedTangle I X L} (hT : T.1 = (bandSystemSet c a, bandEnds a σ))
    (hT' : T'.1 = (bandSystemSet (fun i => Φ 1 ∘ c i ∘ thinMap (ρc i))
        (fun j => Φ 1 ∘ a j ∘ thinMap (ρa j)),
      bandEnds (fun j => Φ 1 ∘ a j ∘ thinMap (ρa j)) σ)) : T.IsotopicB T' := by
  have hsm : ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ → ∀ u, ContDiff ℝ ∞ (thinWidth ρ u) := fun ρ hρ u =>
    contDiff_const.sub (contDiff_const.mul (contDiff_const.sub hρ))
  have hz : ∀ ρ : ℝ → ℝ, thinMap (thinWidth ρ 0) = id := fun ρ => by
    funext p
    simp [thinMap, thinWidth, Real.smoothTransition.zero]
  have ho : ∀ ρ : ℝ → ℝ, thinWidth ρ 1 = ρ := fun ρ => by
    funext t
    simp [thinWidth, Real.smoothTransition.one]
  have hthin : ∀ u, IsTangleParam I X (fun i => c i ∘ thinMap (thinWidth (ρc i) u))
      fun j => a j ∘ thinMap (thinWidth (ρa j) u) := by
    intro u
    refine h.thin (fun i => hsm _ (hρc i) u) (fun i t => ?_)
      (fun i => thinWidth_mem_Ioc (hc01 i) u) (fun j => hsm _ (hρa j) u)
      (fun j => thinWidth_mem_Ioc (ha01 j) u) (fun j => ?_) (fun j => ?_)
    · simp only [thinWidth, hper i t]
    · simp only [thinWidth, ha0 j, sub_self, mul_zero, sub_zero]
    · simp only [thinWidth, ha1 j, sub_self, mul_zero, sub_zero]
  refine ⟨n, m, fun u i => Φ u ∘ c i ∘ thinMap (thinWidth (ρc i) u),
    fun u j => Φ u ∘ a j ∘ thinMap (thinWidth (ρa j) u), σ, ⟨fun i => ?_, fun j => ?_⟩,
    fun u hu => (hthin u).comp_diffeotopy hΦ hu, ?_, ?_⟩
  · exact hΦ.contMDiff.comp (contDiff_fst.contMDiff.prodMk
      ((h.1.1.1 i).comp (contDiff_thinWidth (hρc i)).contMDiff))
  · refine hΦ.contMDiff.comp_contMDiffOn (contDiff_fst.contMDiff.contMDiffOn.prodMk
      ((h.1.2.1 j).comp (contDiff_thinWidth (hρa j)).contMDiff.contMDiffOn fun q hq => ?_))
    exact thinMap_mem_bandRect (thinWidth_mem_Ioc (ha01 j) q.1) hq.2
  · rw [hT]
    simp only [hz, comp_id, hΦ.zero, id_comp]
  · rw [hT']
    simp only [ho]

end Skein
