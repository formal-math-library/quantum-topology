/-
Lemmas on parallel cables of framed links.
-/
import Canon.Skein.Cable
import Canon.Lemmas.Skein.CableBands
import Canon.Lemmas.Skein.CableInvariance

/-!
# Parallel cables: the underlying set and independence of the parametrisation

Lemmas about `Skein.cable`, `Skein.parallelStrip` and `Skein.FramedLink.ofSet`.  The geometry is
in `Canon.Lemmas.Skein.CableBands` and `Canon.Lemmas.Skein.CableInvariance`, which do not refer
to these definitions.

## Main results

* `Skein.FramedLink.coe_ofSet`, `Skein.FramedLink.ofSet_coe`, `Skein.FramedLink.coe_ofSet_subset`:
  the underlying set of `FramedLink.ofSet I S`.
* `Skein.parallelStrip_zero`, `Skein.parallelStrip_one`, `Skein.parallelStrip_two`,
  `Skein.mem_parallelStrip_iff_Icc`, `Skein.parallelStrip_subset`: the parallel strips.
* `Skein.bandSet_cableBands`, `Skein.coe_cable`: the underlying set of the parallel cable of a
  family of bands.
* `Skein.cable_one`, `Skein.cable_zero`, `Skein.coe_cable_subset`: first values and properties.
* `Skein.FramedLink.cable_bandIsotopic`: the parallel cable is joined by an isotopy of bands to
  the framed link made of any other `k i` disjoint parallel sub-bands of the `i`-th band.
* `Skein.FramedLink.isotopic_cable_of_band_eq`: two families of bands with the same bands have
  isotopic cables.
* `Skein.FramedLink.exists_equiv_isotopic_cable`, `Skein.FramedLink.isotopic_cable_const`: two
  families of bands sweeping out the same set have isotopic cables, once their bands are matched.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-! ### The framed link with a given underlying set -/

/-- The underlying set of `FramedLink.ofSet I S` is `S` when `S` is swept out by bands. -/
theorem FramedLink.coe_ofSet [T2Space M] [IsManifold I ∞ M] {S : Set M}
    (h : ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M), IsBandFamily I b ∧ S = bandSet b) :
    ((FramedLink.ofSet I S : FramedLink I M) : Set M) = S := by
  unfold FramedLink.ofSet
  rw [dif_pos h]
  rfl

/-- The underlying set of `FramedLink.ofSet I S` is always contained in `S`. -/
theorem FramedLink.coe_ofSet_subset [T2Space M] [IsManifold I ∞ M] (S : Set M) :
    ((FramedLink.ofSet I S : FramedLink I M) : Set M) ⊆ S := by
  unfold FramedLink.ofSet
  split_ifs with h
  · exact subset_rfl
  · exact empty_subset S

/-- A framed link is recovered from its underlying set. -/
theorem FramedLink.ofSet_coe [T2Space M] [IsManifold I ∞ M] (L : FramedLink I M) : FramedLink.ofSet
    I
    (L : Set M) = L :=
  FramedLink.ext (FramedLink.coe_ofSet L.exists_bands)

/-- The framed link with empty underlying set is the empty link. -/
theorem FramedLink.ofSet_empty [T2Space M] [IsManifold I ∞ M] : FramedLink.ofSet I (∅ : Set M) =
    ∅ :=
  FramedLink.ofSet_coe (∅ : FramedLink I M)

/-- The framed link swept out by a family of bands. -/
theorem FramedLink.coe_ofSet_bandSet [T2Space M] [IsManifold I ∞ M] {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b) :
    ((FramedLink.ofSet I (bandSet b) : FramedLink I M) : Set M) = bandSet b :=
  FramedLink.coe_ofSet ⟨n, b, hb, rfl⟩

/-! ### Parallel strips -/

/-- Membership in `parallelStrip k` in terms of `stripCentre` and `stripWidth`. -/
theorem mem_parallelStrip {k : ℕ} {t : ℝ} :
    t ∈ parallelStrip k ↔ ∃ j : ℕ, j < k ∧ |t - stripCentre k j| ≤ stripWidth k :=
  Iff.rfl

/-- The `k` parallel strips as closed intervals: the `j`-th is
`[-1 + 4 * j / (2 * k - 1), -1 + (4 * j + 2) / (2 * k - 1)]`. -/
theorem mem_parallelStrip_iff_Icc {k : ℕ} {t : ℝ} :
    t ∈ parallelStrip k ↔ ∃ j : ℕ, j < k ∧
      t ∈ Icc (-1 + 4 * (j : ℝ) / (2 * (k : ℝ) - 1)) (-1 + (4 * (j : ℝ) + 2) / (2 * (k : ℝ) - 1)) :=
  mem_parallelStrip.trans exists_strip_iff_Icc

/-- No parallel strips: `parallelStrip 0` is empty. -/
theorem parallelStrip_zero : parallelStrip 0 = ∅ := by
  ext t
  rw [mem_parallelStrip, exists_strip_zero_iff]
  simp

/-- One parallel strip is the whole interval `[-1, 1]`. -/
theorem parallelStrip_one : parallelStrip 1 = {t | |t| ≤ 1} := by
  ext t
  rw [mem_parallelStrip, exists_strip_one_iff]
  rfl

/-- Two parallel strips are the outer thirds of `[-1, 1]`. -/
theorem parallelStrip_two : parallelStrip 2 = Icc (-1) (-1 / 3) ∪ Icc (1 / 3) 1 := by
  ext t
  rw [mem_parallelStrip, exists_strip_two_iff]

/-- The parallel strips are symmetric about the middle of the band. -/
theorem neg_mem_parallelStrip_iff {k : ℕ} {t : ℝ} : -t ∈ parallelStrip k ↔ t ∈ parallelStrip k :=
  exists_strip_neg_iff

/-- All parallel strips lie in `[-1, 1]`. -/
theorem parallelStrip_subset (k : ℕ) : parallelStrip k ⊆ {t | |t| ≤ 1} := by
  rintro t ⟨j, hj, h⟩
  exact abs_le_one_of_strip hj h

/-! ### The underlying set of a cable -/

omit [TopologicalSpace M] in
/-- The bands of the parallel cable sweep out the images of the parallel strips. -/
theorem bandSet_cableBands {n : ℕ} (b : Fin n → ℝ × ℝ → M) (k : Fin n → ℕ) :
    bandSet (cableBands b k) = {x | ∃ i s t, t ∈ parallelStrip (k i) ∧ b i (s, t) = x} :=
  bandSet_cableBands_eq b k

/-- The underlying set of the parallel cable of a family of bands is the union of the images of
the parallel strips. -/
theorem coe_cable [T2Space M] [IsManifold I ∞ M] {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b)
    (k : Fin n → ℕ) :
    ((cable I b k : FramedLink I M) : Set M) =
      {x | ∃ i s t, t ∈ parallelStrip (k i) ∧ b i (s, t) = x} :=
  FramedLink.coe_ofSet ⟨_, cableBands b k, hb.cableBands k, (bandSet_cableBands b k).symm⟩

/-- The underlying set of the parallel cable of a family of bands is swept out by the parallel
sub-bands. -/
theorem coe_cable_eq_bandSet_cableBands [T2Space M] [IsManifold I ∞ M] {n : ℕ}
    {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b)
    (k : Fin n → ℕ) : ((cable I b k : FramedLink I M) : Set M) = bandSet (cableBands b k) :=
  (coe_cable hb k).trans (bandSet_cableBands b k).symm

/-- The parallel cable is contained in the original bands, whatever the maps `b`. -/
theorem coe_cable_subset [T2Space M] [IsManifold I ∞ M] {n : ℕ} (b : Fin n → ℝ × ℝ → M)
    (k : Fin n → ℕ) :
    ((cable I b k : FramedLink I M) : Set M) ⊆ bandSet b := by
  refine (FramedLink.coe_ofSet_subset _).trans ?_
  rintro x ⟨i, s, t, ht, rfl⟩
  exact ⟨i, s, t, parallelStrip_subset _ ht, rfl⟩

/-- Taking every component once gives back the framed link swept out by the bands. -/
theorem coe_cable_one [T2Space M] [IsManifold I ∞ M] {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b) :
    ((cable I b fun _ => 1 : FramedLink I M) : Set M) = bandSet b := by
  rw [coe_cable hb]
  simp only [parallelStrip_one]
  rfl

/-- Taking every component once gives back the framed link swept out by the bands. -/
theorem cable_one [T2Space M] [IsManifold I ∞ M] {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b)
    (L : FramedLink I M)
    (hL : (L : Set M) = bandSet b) : cable I b (fun _ => 1) = L :=
  FramedLink.ext ((coe_cable_one hb).trans hL.symm)

/-- Taking no copy of any component gives the empty link, whatever the maps `b`. -/
theorem cable_zero [T2Space M] [IsManifold I ∞ M] {n : ℕ} (b : Fin n → ℝ × ℝ → M) : cable I b
    (fun _ => 0) =
    ∅ := by
  have h : {x | ∃ (i : Fin n) (s t : ℝ), t ∈ parallelStrip 0 ∧ b i (s, t) = x} = (∅ : Set M) := by
    ext x
    simp [parallelStrip_zero]
  unfold cable
  rw [h]
  exact FramedLink.ofSet_empty

/-- The parallel cable does not depend on the placement of the parallel strips, up to isotopy:
it is joined by an isotopy of bands to the framed link made, for every `i`, of any `k i`
sub-bands of the `i`-th band over disjoint intervals `[u i j, v i j]`, `j < k i`, inside
`[-1, 1]`, listed in increasing order. -/
theorem FramedLink.cable_bandIsotopic [T2Space M] [IsManifold I ∞ M] {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b)
    (k : Fin n → ℕ) (u v : Fin n → ℕ → ℝ) (huv : ∀ i, ∀ j < k i, u i j < v i j)
    (hlo : ∀ i, ∀ j < k i, -1 ≤ u i j) (hhi : ∀ i, ∀ j < k i, v i j ≤ 1)
    (hord : ∀ i, ∀ j' < k i, ∀ j < j', v i j < u i j') (L : FramedLink I M)
    (hL : (L : Set M) =
      ⋃ i, b i '' (univ ×ˢ ⋃ j ∈ Finset.range (k i), Icc (u i j) (v i j))) :
    (cable I b k).BandIsotopic L :=
  FramedLink.bandIsotopic_cableBands hb k u v huv hlo hhi hord (cable I b k) L
    (coe_cable_eq_bandSet_cableBands hb k) hL

/-! ### The cable does not depend on the parametrisation of the bands -/

variable [IsManifold I ∞ M] [T2Space M]

/-- **The cable does not depend on the parametrisation of the bands.**  If two families of bands
in a Hausdorff manifold have the same bands, as subsets of the manifold, then their parallel
cables are isotopic, for all numbers of copies. -/
theorem FramedLink.isotopic_cable_of_band_eq {n : ℕ} {b b' : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b) (hb' : IsBandFamily I b') (h : ∀ i, band b i = band b' i)
    (k : Fin n → ℕ) : (cable I b' k).IsotopicB (cable I b k) :=
  FramedLink.isotopic_cableBands_of_band_eq hb hb' h k _ _
    (coe_cable_eq_bandSet_cableBands hb' k) (coe_cable_eq_bandSet_cableBands hb k)

/-- **The cable depends only on the framed link.**  If two families of bands in a Hausdorff
manifold sweep out the same set, there is a bijection between their bands, matching the bands
which are the same subsets, such that the parallel cables of the two families are isotopic
whenever matching bands are taken the same number of times. -/
theorem FramedLink.exists_equiv_isotopic_cable {n n' : ℕ} {b : Fin n → ℝ × ℝ → M}
    {b' : Fin n' → ℝ × ℝ → M} (hb : IsBandFamily I b) (hb' : IsBandFamily I b')
    (h : bandSet b = bandSet b') :
    ∃ e : Fin n ≃ Fin n', (∀ i, band b i = band b' (e i)) ∧
      ∀ k : Fin n' → ℕ, (cable I b' k).IsotopicB (cable I b fun i => k (e i)) := by
  obtain ⟨e, he, hk⟩ := FramedLink.exists_equiv_isotopic_cableBands hb hb' h
  exact ⟨e, he, fun k => hk k _ _ (coe_cable_eq_bandSet_cableBands hb' k)
    (coe_cable_eq_bandSet_cableBands hb _)⟩

/-- If two families of bands in a Hausdorff manifold sweep out the same set, then taking every
band `m` times gives isotopic cables. -/
theorem FramedLink.isotopic_cable_const {n n' : ℕ} {b : Fin n → ℝ × ℝ → M}
    {b' : Fin n' → ℝ × ℝ → M} (hb : IsBandFamily I b) (hb' : IsBandFamily I b')
    (h : bandSet b = bandSet b') (m : ℕ) :
    (cable I b' fun _ => m).IsotopicB (cable I b fun _ => m) := by
  obtain ⟨e, -, he⟩ := FramedLink.exists_equiv_isotopic_cable hb hb' h
  exact he fun _ => m

end Skein
