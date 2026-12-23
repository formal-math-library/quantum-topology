import Canon.Skein.FramedLink
import Canon.Lemmas.Topology.FinitePieces
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Connected.PathConnected

/-!
# The number of components of a framed link

The number of components of a framed link is the number of connected components of its
underlying set.  In a Hausdorff manifold it equals the number of bands of any band family
sweeping out the link, and it is unchanged by homeomorphisms of the ambient manifold and by
isotopy.

The file also contains elementary facts on the bands of a band family, on their lengthwise pieces
(`Skein.strip`) and on their cross-sections (`Skein.crossSection`).
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The `i`-th band of a family: the image of the strip `ℝ × [-1, 1]`. -/
def band {n : ℕ} (b : Fin n → ℝ × ℝ → M) (i : Fin n) : Set M :=
  b i '' (univ ×ˢ Icc (-1) 1)

omit [TopologicalSpace M] in
/-- The set swept out by a family of bands is the union of the bands. -/
theorem bandSet_eq_iUnion {n : ℕ} (b : Fin n → ℝ × ℝ → M) : bandSet b = ⋃ i, band b i := by
  ext x
  simp [bandSet, band, abs_le]

/-- A lengthwise piece of the `i`-th band of a family: the image of the rectangle
`[u, v] × [-1, 1]`. -/
def strip {n : ℕ} (b : Fin n → ℝ × ℝ → M) (i : Fin n) (u v : ℝ) : Set M :=
  b i '' (Icc u v ×ˢ Icc (-1) 1)

/-- A cross-section of the `i`-th band of a family: the image of the segment `{u} × [-1, 1]`. -/
def crossSection {n : ℕ} (b : Fin n → ℝ × ℝ → M) (i : Fin n) (u : ℝ) : Set M :=
  b i '' ({u} ×ˢ Icc (-1) 1)

omit [TopologicalSpace M] in
/-- A strip of a band is contained in the band. -/
theorem strip_subset_band {n : ℕ} (b : Fin n → ℝ × ℝ → M) (i : Fin n) (u v : ℝ) :
    strip b i u v ⊆ band b i :=
  image_mono (prod_mono (subset_univ _) subset_rfl)

omit [TopologicalSpace M] in
/-- A strip contains the cross-section at its left end. -/
theorem crossSection_subset_strip_left {n : ℕ} (b : Fin n → ℝ × ℝ → M) (i : Fin n) {u v : ℝ}
    (h : u ≤ v) : crossSection b i u ⊆ strip b i u v :=
  image_mono (prod_mono (singleton_subset_iff.mpr (left_mem_Icc.mpr h)) subset_rfl)

omit [TopologicalSpace M] in
/-- A strip contains the cross-section at its right end. -/
theorem crossSection_subset_strip_right {n : ℕ} (b : Fin n → ℝ × ℝ → M) (i : Fin n) {u v : ℝ}
    (h : u ≤ v) : crossSection b i v ⊆ strip b i u v :=
  image_mono (prod_mono (singleton_subset_iff.mpr (right_mem_Icc.mpr h)) subset_rfl)

omit [TopologicalSpace M] in
/-- A cross-section of a band is not empty. -/
theorem crossSection_nonempty {n : ℕ} (b : Fin n → ℝ × ℝ → M) (i : Fin n) (u : ℝ) :
    (crossSection b i u).Nonempty :=
  ⟨b i (u, 0), (u, 0), ⟨rfl, by norm_num⟩, rfl⟩

omit [TopologicalSpace M] in
/-- Two consecutive strips of a band make up one strip. -/
theorem strip_union_strip {n : ℕ} (b : Fin n → ℝ × ℝ → M) (i : Fin n) {u v w : ℝ} (h : u ≤ v)
    (h' : v ≤ w) : strip b i u v ∪ strip b i v w = strip b i u w := by
  unfold strip
  rw [← image_union, ← union_prod, Icc_union_Icc_eq_Icc h h']

namespace IsBandFamily

variable {n : ℕ} {b : Fin n → ℝ × ℝ → M}

/-- Each map of a band family is continuous. -/
theorem continuous (hb : IsBandFamily I b) (i : Fin n) : Continuous (b i) :=
  (hb.1 i).continuous

/-- Periodicity of a band family in the first variable, for integer shifts. -/
theorem apply_add_int (hb : IsBandFamily I b) (i : Fin n) (s t : ℝ) (k : ℤ) :
    b i (s + k, t) = b i (s, t) := by
  have hnat : ∀ (m : ℕ) (s : ℝ), b i (s + m, t) = b i (s, t) := by
    intro m
    induction m with
    | zero => intro s; simp
    | succ m ih =>
      intro s
      have := hb.2.1 i (s + m) t
      rw [← ih s, ← this]
      push_cast
      ring_nf
  obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
  · exact_mod_cast hnat m s
  · have := hnat m (s + ((-(m : ℤ) : ℤ) : ℝ))
    rw [← this]
    push_cast
    ring_nf

/-- A band is the image of the compact rectangle `[0, 1] × [-1, 1]`. -/
theorem band_eq_image_Icc (hb : IsBandFamily I b) (i : Fin n) :
    band b i = b i '' (Icc 0 1 ×ˢ Icc (-1) 1) := by
  apply subset_antisymm
  · rintro x ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
    refine ⟨(Int.fract s, t), ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ht⟩, ?_⟩
    have := hb.apply_add_int i (Int.fract s) t ⌊s⌋
    rw [Int.fract_add_floor] at this
    exact this.symm
  · exact image_mono (prod_mono (subset_univ _) subset_rfl)

/-- A band is compact. -/
theorem isCompact_band (hb : IsBandFamily I b) (i : Fin n) : IsCompact (band b i) := by
  rw [hb.band_eq_image_Icc i]
  exact (isCompact_Icc.prod isCompact_Icc).image (hb.continuous i)

/-- A band is connected. -/
theorem isConnected_band (hb : IsBandFamily I b) (i : Fin n) : IsConnected (band b i) := by
  have h1 : IsConnected (univ ×ˢ Icc (-1 : ℝ) 1 : Set (ℝ × ℝ)) :=
    isConnected_univ.prod (isConnected_Icc (by norm_num))
  exact h1.image _ (hb.continuous i).continuousOn

/-- Distinct bands of a band family are disjoint. -/
theorem pairwise_disjoint_band (hb : IsBandFamily I b) : Pairwise (Disjoint on band b) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  rintro x ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩ ⟨⟨s', t'⟩, ⟨-, ht'⟩, h⟩
  exact hij (hb.2.2.2.1 j i s' t' s t (abs_le.mpr ht') (abs_le.mpr ht) h).1.symm

/-- In a Hausdorff manifold, the connected components of the set swept out by a band family
correspond to the bands; in particular there are as many of them as bands. -/
theorem card_connectedComponents [T2Space M] (hb : IsBandFamily I b) :
    Nat.card (ConnectedComponents (bandSet b)) = n := by
  rw [bandSet_eq_iUnion, FinitePieces.card_connectedComponents hb.isConnected_band
    (fun i => (hb.isCompact_band i).isClosed) hb.pairwise_disjoint_band, Nat.card_fin]

/-- A strip of a band is compact. -/
theorem isCompact_strip (hb : IsBandFamily I b) (i : Fin n) (u v : ℝ) :
    IsCompact (strip b i u v) :=
  (isCompact_Icc.prod isCompact_Icc).image (hb.continuous i)

/-- A strip of a band is connected. -/
theorem isConnected_strip (hb : IsBandFamily I b) (i : Fin n) {u v : ℝ} (h : u ≤ v) :
    IsConnected (strip b i u v) :=
  ((isConnected_Icc h).prod (isConnected_Icc (by norm_num))).image _
    (hb.continuous i).continuousOn

/-- A strip of a band is unchanged when its interval is translated by an integer. -/
theorem strip_add_int (hb : IsBandFamily I b) (i : Fin n) (u v : ℝ) (k : ℤ) :
    strip b i (u + k) (v + k) = strip b i u v := by
  ext x
  constructor
  · rintro ⟨⟨s, t⟩, ⟨⟨hs1, hs2⟩, ht⟩, rfl⟩
    refine ⟨(s - k, t), ⟨⟨by linarith, by linarith⟩, ht⟩, ?_⟩
    have := hb.apply_add_int i (s - k) t k
    rw [sub_add_cancel] at this
    exact this.symm
  · rintro ⟨⟨s, t⟩, ⟨⟨hs1, hs2⟩, ht⟩, rfl⟩
    exact ⟨(s + k, t), ⟨⟨by linarith, by linarith⟩, ht⟩, hb.apply_add_int i s t k⟩

/-- A cross-section of a band is unchanged when its position is translated by an integer. -/
theorem crossSection_add_int (hb : IsBandFamily I b) (i : Fin n) (u : ℝ) (k : ℤ) :
    crossSection b i (u + k) = crossSection b i u := by
  ext x
  constructor
  · rintro ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
    rw [mem_singleton_iff] at hs
    subst hs
    exact ⟨(u, t), ⟨rfl, ht⟩, (hb.apply_add_int i u t k).symm⟩
  · rintro ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
    rw [mem_singleton_iff] at hs
    subst hs
    exact ⟨(s + k, t), ⟨rfl, ht⟩, hb.apply_add_int i s t k⟩

/-- A band is the strip over any interval of length `1`. -/
theorem band_eq_strip (hb : IsBandFamily I b) (i : Fin n) (u : ℝ) :
    band b i = strip b i u (u + 1) := by
  apply subset_antisymm
  · rintro x ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
    refine ⟨(u + Int.fract (s - u), t), ⟨⟨?_, ?_⟩, ht⟩, ?_⟩
    · linarith [Int.fract_nonneg (s - u)]
    · linarith [(Int.fract_lt_one (s - u)).le]
    · have := hb.apply_add_int i (u + Int.fract (s - u)) t ⌊s - u⌋
      rw [add_assoc, Int.fract_add_floor] at this
      rw [← this]
      congr 2
      ring
  · exact strip_subset_band b i u (u + 1)

/-- Strips of different bands are disjoint. -/
theorem disjoint_strip_of_ne (hb : IsBandFamily I b) {i j : Fin n} (hij : i ≠ j) (u v a a' : ℝ) :
    Disjoint (strip b i u v) (strip b j a a') :=
  (hb.pairwise_disjoint_band hij).mono (strip_subset_band b i u v) (strip_subset_band b j a a')

/-- A strip over `[u, v]` meets a strip over `[a, a']` of the same band only in its two end
cross-sections, if the open interval `(u, v)` lies in a gap between two consecutive integer
translates of `[a, a']`. -/
theorem strip_inter_strip_subset (hb : IsBandFamily I b) (i : Fin n) {u v a a' : ℝ} {m : ℤ}
    (h1 : a' + m ≤ u) (h2 : v ≤ a + m + 1) :
    strip b i u v ∩ strip b i a a' ⊆ crossSection b i u ∪ crossSection b i v := by
  rintro x ⟨⟨⟨s, t⟩, ⟨⟨hs1, hs2⟩, ht⟩, rfl⟩, ⟨⟨s', t'⟩, ⟨⟨hs1', hs2'⟩, ht'⟩, h⟩⟩
  obtain ⟨-, rfl, k, hk⟩ := hb.2.2.2.1 i i s' t' s t (abs_le.mpr ht') (abs_le.mpr ht) h
  -- `s = s' + k`, `s' ∈ [a, a']`, `s ∈ [u, v]`
  have hk1 : (m : ℝ) ≤ k := by linarith
  have hk2 : (k : ℝ) ≤ m + 1 := by linarith
  have hk1' : m ≤ k := by exact_mod_cast hk1
  have hk2' : k ≤ m + 1 := by exact_mod_cast hk2
  rcases eq_or_lt_of_le hk1' with rfl | hlt
  · left
    exact ⟨(u, t'), ⟨rfl, ht⟩, by rw [show u = s by linarith]⟩
  · right
    have hkm : k = m + 1 := by omega
    subst hkm
    push_cast at hk
    exact ⟨(v, t'), ⟨rfl, ht⟩, by rw [show v = s by linarith]⟩

/-- Two strips of the same band are disjoint if the first lies strictly inside a gap between two
consecutive integer translates of the interval of the second. -/
theorem disjoint_strip (hb : IsBandFamily I b) (i : Fin n) {u v a a' : ℝ} {m : ℤ}
    (h1 : a' + m < u) (h2 : v < a + m + 1) : Disjoint (strip b i u v) (strip b i a a') := by
  rw [Set.disjoint_left]
  rintro x ⟨⟨s, t⟩, ⟨⟨hs1, hs2⟩, ht⟩, rfl⟩ ⟨⟨s', t'⟩, ⟨⟨hs1', hs2'⟩, ht'⟩, h⟩
  obtain ⟨-, -, k, hk⟩ := hb.2.2.2.1 i i s' t' s t (abs_le.mpr ht') (abs_le.mpr ht) h
  have hk1 : (m : ℝ) < k := by linarith
  have hk2 : (k : ℝ) < m + 1 := by linarith
  have hk1' : m < k := by exact_mod_cast hk1
  have hk2' : k < m + 1 := by exact_mod_cast hk2
  omega

end IsBandFamily

namespace FramedLink

/-- The number of components of a framed link: the number of connected components of its
underlying set (zero if there are infinitely many, which does not happen in a Hausdorff
manifold). -/
def numComponentsB (L : FramedLink I M) : ℕ :=
  Nat.card (ConnectedComponents (L : Set M))

/-- In a Hausdorff manifold, a framed link swept out by a family of `n` bands has `n`
components. -/
theorem numComponents_eq [T2Space M] {L : FramedLink I M} {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b) (hL : (L : Set M) = bandSet b) : L.numComponentsB = n := by
  unfold numComponentsB
  rw [hL]
  exact hb.card_connectedComponents

/-- The empty link has no components. -/
theorem numComponents_empty [IsManifold I ∞ M] [T2Space M] : (∅ : FramedLink I M).numComponentsB = 0 := by
  unfold numComponentsB
  have : IsEmpty (ConnectedComponents ((∅ : FramedLink I M) : Set M)) := by
    rw [coe_empty]
    exact ⟨fun c => c.exists_rep.elim fun x _ => x.2.elim⟩
  exact Nat.card_of_isEmpty

end FramedLink

end Skein
