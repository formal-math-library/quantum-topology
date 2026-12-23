/-
The bands of a parallel cable: sub-bands over the parallel strips.
-/
import Canon.Skein.FramedLink
import Canon.Lemmas.Skein.SubBand
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The bands of a parallel cable

Inside the strip `ℝ × [-1, 1]` of a band, `k` parallel strips are cut out by dividing `[-1, 1]`
into `2 * k - 1` intervals of equal length and keeping every other one, starting with the first.
The `j`-th kept interval has midpoint `Skein.stripCentre k j` and half-length `Skein.stripWidth k`.
This file proves the arithmetic of these intervals and shows that the corresponding sub-bands of
a family of bands form a family of bands, which can be moved to any other placement of disjoint
sub-bands by an isotopy of bands.  Nothing here refers to the definition of the parallel cable,
whose conditions are written out.

## Main results

* `Skein.isBandFamily_of_Icc`, `Skein.bandSet_eq_setOf_Icc`: families of bands with the strip
  written as `ℝ × Set.Icc (-1) 1`.
* `Skein.stripCentre`, `Skein.stripWidth` and the position of the parallel strips:
  `Skein.neg_one_le_stripCentre_sub`, `Skein.stripCentre_add_le_one`,
  `Skein.stripCentre_add_lt_sub`.
* `Skein.exists_strip_zero_iff`, `Skein.exists_strip_one_iff`, `Skein.exists_strip_two_iff`:
  no strip, the whole interval, the two outer thirds; `Skein.exists_strip_neg_iff`: the strips
  are symmetric about the middle.
* `Skein.cableBands`, `Skein.IsBandFamily.cableBands`, `Skein.bandSet_cableBands_eq`: the parallel
  sub-bands of a family of bands form a family of bands and sweep out the images of the parallel
  strips.
* `Skein.bandSet_cableBands_comp`, `Skein.bandSet_cableBands_append`: the parallel sub-bands of
  the image of a family under a map, and of two families put together.
* `Skein.FramedLink.bandIsotopic_cableBands`: they are joined by an isotopy of bands to any other
  system of `k i` disjoint sub-bands of the `i`-th band, listed in increasing order.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-! ### Families of bands over the interval `[-1, 1]` -/

/-- The conditions defining a family of bands, with the strip written as `ℝ × Set.Icc (-1) 1`. -/
theorem isBandFamily_of_Icc {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (h : (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (b i)) ∧
      (∀ i s t, b i (s + 1, t) = b i (s, t)) ∧
      (∀ i s t, t ∈ Icc (-1 : ℝ) 1 → Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, t))) ∧
      (∀ i j s t s' t', t ∈ Icc (-1 : ℝ) 1 → t' ∈ Icc (-1 : ℝ) 1 → b i (s, t) = b j (s', t') →
        i = j ∧ t = t' ∧ ∃ k : ℤ, s' = s + k) ∧
      ∀ i s t, t ∈ Icc (-1 : ℝ) 1 → I.IsInteriorPoint (b i (s, t))) :
    IsBandFamily I b :=
  ⟨h.1, h.2.1, fun i s t ht => h.2.2.1 i s t (abs_le.1 ht),
    fun i j s t s' t' ht ht' => h.2.2.2.1 i j s t s' t' (abs_le.1 ht) (abs_le.1 ht'),
    fun i s t ht => h.2.2.2.2 i s t (abs_le.1 ht)⟩

omit [TopologicalSpace M] in
/-- The subset swept out by a family of bands, with the strip written as
`ℝ × Set.Icc (-1) 1`. -/
theorem bandSet_eq_setOf_Icc {n : ℕ} (b : Fin n → ℝ × ℝ → M) :
    bandSet b = {x | ∃ i s t, t ∈ Icc (-1 : ℝ) 1 ∧ b i (s, t) = x} := by
  ext x
  simp only [bandSet, mem_ofPred_eq, mem_Icc, abs_le]

/-- The interval `[-1, 1]`, written with the absolute value, is convex. -/
theorem convex_abs_le_one : Convex ℝ {t : ℝ | |t| ≤ 1} := by
  have h : {t : ℝ | |t| ≤ 1} = Icc (-1) 1 := by
    ext t
    simp only [mem_ofPred_eq, mem_Icc, abs_le]
  rw [h]
  exact convex_Icc _ _

/-! ### Parallel strips -/

/-- The midpoint of the `j`-th of the `k` intervals of the `k` parallel strips inside `[-1, 1]`. -/
noncomputable def stripCentre (k j : ℕ) : ℝ := -1 + (4 * (j : ℝ) + 1) / (2 * (k : ℝ) - 1)

/-- The half-length of each of the `k` intervals of the `k` parallel strips inside `[-1, 1]`. -/
noncomputable def stripWidth (k : ℕ) : ℝ := 1 / (2 * (k : ℝ) - 1)

/-- The number `2 * k - 1` of subintervals is positive for `k ≥ 1`. -/
theorem two_mul_natCast_sub_one_pos {k : ℕ} (hk : 0 < k) : (0 : ℝ) < 2 * (k : ℝ) - 1 := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  linarith

/-- The parallel strips have positive width. -/
theorem stripWidth_pos {k : ℕ} (hk : 0 < k) : 0 < stripWidth k :=
  one_div_pos.2 (two_mul_natCast_sub_one_pos hk)

/-- The lower end of the `j`-th of `k` parallel strips. -/
theorem stripCentre_sub_width {k : ℕ} (hk : 0 < k) (j : ℕ) :
    stripCentre k j - stripWidth k = -1 + 4 * (j : ℝ) / (2 * (k : ℝ) - 1) := by
  have h := (two_mul_natCast_sub_one_pos hk).ne'
  unfold stripCentre stripWidth
  field_simp
  ring

/-- The upper end of the `j`-th of `k` parallel strips. -/
theorem stripCentre_add_width {k : ℕ} (hk : 0 < k) (j : ℕ) :
    stripCentre k j + stripWidth k = -1 + (4 * (j : ℝ) + 2) / (2 * (k : ℝ) - 1) := by
  have h := (two_mul_natCast_sub_one_pos hk).ne'
  unfold stripCentre stripWidth
  field_simp
  ring

/-- The parallel strips lie above `-1`. -/
theorem neg_one_le_stripCentre_sub {k j : ℕ} (hj : j < k) :
    -1 ≤ stripCentre k j - stripWidth k := by
  have hk : 0 < k := by omega
  rw [stripCentre_sub_width hk j]
  have h := two_mul_natCast_sub_one_pos hk
  have : 0 ≤ 4 * (j : ℝ) / (2 * (k : ℝ) - 1) := by positivity
  linarith

/-- The parallel strips lie below `1`. -/
theorem stripCentre_add_le_one {k j : ℕ} (hj : j < k) : stripCentre k j + stripWidth k ≤ 1 := by
  have hk : 0 < k := by omega
  rw [stripCentre_add_width hk j]
  have h := two_mul_natCast_sub_one_pos hk
  have hjk : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
  have : (4 * (j : ℝ) + 2) / (2 * (k : ℝ) - 1) ≤ 2 := by
    rw [div_le_iff₀ h]
    linarith
  linarith

/-- Different parallel strips are disjoint: the `j`-th lies strictly below the `j'`-th for
`j < j'`. -/
theorem stripCentre_add_lt_sub {k j j' : ℕ} (hk : 0 < k) (hjj : j < j') :
    stripCentre k j + stripWidth k < stripCentre k j' - stripWidth k := by
  rw [stripCentre_add_width hk j, stripCentre_sub_width hk j']
  have h := two_mul_natCast_sub_one_pos hk
  have hjj' : (j : ℝ) + 1 ≤ j' := by exact_mod_cast hjj
  have : (4 * (j : ℝ) + 2) / (2 * (k : ℝ) - 1) < 4 * (j' : ℝ) / (2 * (k : ℝ) - 1) := by
    apply div_lt_div_of_pos_right _ h
    linarith
  linarith

/-- The `k` parallel strips as closed intervals around their midpoints. -/
theorem exists_strip_iff_exists_Icc {k : ℕ} {t : ℝ} :
    (∃ j : ℕ, j < k ∧ |t - stripCentre k j| ≤ stripWidth k) ↔ ∃ j < k,
      t ∈ Icc (stripCentre k j - stripWidth k) (stripCentre k j + stripWidth k) := by
  refine exists_congr fun j => and_congr_right fun _ => ?_
  rw [abs_le, mem_Icc]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The `k` parallel strips as closed intervals: the `j`-th is
`[-1 + 4 * j / (2 * k - 1), -1 + (4 * j + 2) / (2 * k - 1)]`. -/
theorem exists_strip_iff_Icc {k : ℕ} {t : ℝ} :
    (∃ j : ℕ, j < k ∧ |t - stripCentre k j| ≤ stripWidth k) ↔ ∃ j : ℕ, j < k ∧
      t ∈ Icc (-1 + 4 * (j : ℝ) / (2 * (k : ℝ) - 1)) (-1 + (4 * (j : ℝ) + 2) / (2 * (k : ℝ) - 1)) := by
  refine exists_congr fun j => and_congr_right fun hj => ?_
  have hk : 0 < k := by omega
  rw [← stripCentre_sub_width hk j, ← stripCentre_add_width hk j, abs_le, mem_Icc]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- There is no parallel strip for `k = 0`. -/
theorem exists_strip_zero_iff {t : ℝ} :
    (∃ j : ℕ, j < 0 ∧ |t - stripCentre 0 j| ≤ stripWidth 0) ↔ False := by
  simp

/-- One parallel strip is the whole interval `[-1, 1]`. -/
theorem exists_strip_one_iff {t : ℝ} :
    (∃ j : ℕ, j < 1 ∧ |t - stripCentre 1 j| ≤ stripWidth 1) ↔ |t| ≤ 1 := by
  simp [stripCentre, stripWidth]
  norm_num

/-- Two parallel strips are the outer thirds of `[-1, 1]`. -/
theorem exists_strip_two_iff {t : ℝ} :
    (∃ j : ℕ, j < 2 ∧ |t - stripCentre 2 j| ≤ stripWidth 2) ↔
      t ∈ Icc (-1 : ℝ) (-1 / 3) ∪ Icc (1 / 3 : ℝ) 1 := by
  rw [exists_strip_iff_Icc]
  constructor
  · rintro ⟨j, hj, h1, h2⟩
    interval_cases j
    · left
      norm_num at h1 h2 ⊢
      exact ⟨h1, by linarith⟩
    · right
      norm_num at h1 h2 ⊢
      exact ⟨by linarith, by linarith⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine ⟨0, by norm_num, ?_, ?_⟩ <;> norm_num <;> linarith
    · refine ⟨1, by norm_num, ?_, ?_⟩ <;> norm_num <;> linarith

/-- The parallel strips are symmetric about the middle of the band. -/
theorem exists_strip_neg_iff {k : ℕ} {t : ℝ} :
    (∃ j : ℕ, j < k ∧ |-t - stripCentre k j| ≤ stripWidth k) ↔
      ∃ j : ℕ, j < k ∧ |t - stripCentre k j| ≤ stripWidth k := by
  have key : ∀ t : ℝ, (∃ j : ℕ, j < k ∧ |t - stripCentre k j| ≤ stripWidth k) →
      ∃ j : ℕ, j < k ∧ |-t - stripCentre k j| ≤ stripWidth k := by
    rintro t ⟨j, hj, h⟩
    refine ⟨k - 1 - j, by omega, ?_⟩
    have hk : (0 : ℝ) < 2 * (k : ℝ) - 1 := two_mul_natCast_sub_one_pos (by omega)
    have hc : ((k - 1 - j : ℕ) : ℝ) = (k : ℝ) - 1 - j := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    have e : -t - stripCentre k (k - 1 - j) = -(t - stripCentre k j) := by
      have e2 : (4 * ((k : ℝ) - 1 - j) + 1) / (2 * (k : ℝ) - 1) =
          2 - (4 * (j : ℝ) + 1) / (2 * (k : ℝ) - 1) := by
        rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hk.ne']
        ring
      unfold stripCentre
      rw [hc, e2]
      ring
    rw [e, abs_neg]
    exact h
  exact ⟨fun h => by simpa using key _ h, key t⟩

/-- All parallel strips lie in `[-1, 1]`. -/
theorem abs_le_one_of_strip {k j : ℕ} {t : ℝ} (hj : j < k)
    (h : |t - stripCentre k j| ≤ stripWidth k) : |t| ≤ 1 := by
  have h1 := neg_one_le_stripCentre_sub hj
  have h2 := stripCentre_add_le_one hj
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-! ### The bands of a cable -/

omit [TopologicalSpace M] in
/-- The union of the images of the parallel strips, as a union of images of closed strips. -/
theorem setOf_strip_eq_iUnion {n : ℕ} (b : Fin n → ℝ × ℝ → M) (k : Fin n → ℕ) :
    {x | ∃ i s t, (∃ j : ℕ, j < k i ∧ |t - stripCentre (k i) j| ≤ stripWidth (k i)) ∧
        b i (s, t) = x} =
      ⋃ i, b i '' (univ ×ˢ ⋃ j ∈ Finset.range (k i),
        Icc (stripCentre (k i) j - stripWidth (k i)) (stripCentre (k i) j + stripWidth (k i))) := by
  ext x
  simp only [mem_ofPred_eq, mem_iUnion, mem_image, mem_prod, mem_univ, true_and, Prod.exists,
    Finset.mem_range, exists_strip_iff_exists_Icc, exists_prop]

/-- The bands of the parallel cable: the family of all sub-bands of the bands `b i` over the
`k i` parallel strips, indexed by `Fin (∑ i, k i)`. -/
noncomputable def cableBands {n : ℕ} (b : Fin n → ℝ × ℝ → M) (k : Fin n → ℕ) :
    Fin (∑ i, k i) → ℝ × ℝ → M :=
  subBandFamily b k (-1) 1 (fun i j => stripCentre (k i) j - stripWidth (k i))
    fun i j => stripCentre (k i) j + stripWidth (k i)

/-- The parallel sub-bands of a family of bands form a family of bands. -/
theorem IsBandFamily.cableBands {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (k : Fin n → ℕ) : IsBandFamily I (cableBands b k) := by
  refine isBandFamily_of_Icc (bandConditions_subBandFamily (W := {t : ℝ | |t| ≤ 1})
    (by norm_num) hb k _ _ (fun i j hj => ?_) (fun i j hj t ht => ?_)
    fun i j hj j' hj' hne => ?_)
  · have := stripWidth_pos (lt_of_le_of_lt (Nat.zero_le _) hj)
    linarith
  · have h1 := neg_one_le_stripCentre_sub hj
    have h2 := stripCentre_add_le_one hj
    change |t| ≤ 1
    rw [abs_le]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · have hk : 0 < k i := lt_of_le_of_lt (Nat.zero_le _) hj
    rcases lt_or_gt_of_ne hne with h | h
    · exact disjoint_Icc_of_lt (stripCentre_add_lt_sub hk h)
    · exact (disjoint_Icc_of_lt (stripCentre_add_lt_sub hk h)).symm

omit [TopologicalSpace M] in
/-- The bands of the parallel cable sweep out the images of the parallel strips. -/
theorem bandSet_cableBands_eq {n : ℕ} (b : Fin n → ℝ × ℝ → M) (k : Fin n → ℕ) :
    bandSet (cableBands b k) =
      {x | ∃ i s t, (∃ j : ℕ, j < k i ∧ |t - stripCentre (k i) j| ≤ stripWidth (k i)) ∧
        b i (s, t) = x} := by
  rw [bandSet_eq_setOf_Icc, setOf_strip_eq_iUnion]
  refine setOf_subBandFamily (by norm_num) b k _ _ fun i j hj => ?_
  have := stripWidth_pos (lt_of_le_of_lt (Nat.zero_le _) hj)
  linarith

omit [TopologicalSpace M] in
/-- The parallel sub-bands of the composites `g ∘ b i` sweep out the image under `g` of the set
swept out by the parallel sub-bands of the bands `b i`. -/
theorem bandSet_cableBands_comp {N : Type*} (g : M → N) {n : ℕ} (b : Fin n → ℝ × ℝ → M)
    (k : Fin n → ℕ) :
    bandSet (cableBands (fun i p => g (b i p)) k) = g '' bandSet (cableBands b k) := by
  rw [bandSet_cableBands_eq, bandSet_cableBands_eq]
  ext x
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨b i (s, t), ⟨i, s, t, ht, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨i, s, t, ht, rfl⟩, rfl⟩
    exact ⟨i, s, t, ht, rfl⟩

omit [TopologicalSpace M] in
/-- The parallel sub-bands of two families of bands put together sweep out the union of the sets
swept out by the parallel sub-bands of each family. -/
theorem bandSet_cableBands_append {n n' : ℕ} (b : Fin n → ℝ × ℝ → M) (b' : Fin n' → ℝ × ℝ → M)
    (k : Fin (n + n') → ℕ) :
    bandSet (cableBands (Fin.append b b') k) =
      bandSet (cableBands b fun i => k (Fin.castAdd n' i)) ∪
        bandSet (cableBands b' fun j => k (Fin.natAdd n j)) := by
  simp only [bandSet_cableBands_eq]
  ext x
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    induction i using Fin.addCases with
    | left i => exact Or.inl ⟨i, s, t, ht, by rw [Fin.append_left]⟩
    | right j => exact Or.inr ⟨j, s, t, ht, by rw [Fin.append_right]⟩
  · rintro (⟨i, s, t, ht, rfl⟩ | ⟨j, s, t, ht, rfl⟩)
    · exact ⟨Fin.castAdd n' i, s, t, ht, by rw [Fin.append_left]⟩
    · exact ⟨Fin.natAdd n j, s, t, ht, by rw [Fin.append_right]⟩

/-- The placement of the parallel strips does not matter up to isotopy: a framed link swept out
by the parallel sub-bands of a family of bands is joined by an isotopy of bands to the framed
link made, for every `i`, of any `k i` sub-bands of the `i`-th band over disjoint intervals
`[u i j, v i j]`, `j < k i`, inside `[-1, 1]`, listed in increasing order. -/
theorem FramedLink.bandIsotopic_cableBands {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b) (k : Fin n → ℕ) (u v : Fin n → ℕ → ℝ)
    (huv : ∀ i, ∀ j < k i, u i j < v i j)
    (hlo : ∀ i, ∀ j < k i, -1 ≤ u i j) (hhi : ∀ i, ∀ j < k i, v i j ≤ 1)
    (hord : ∀ i, ∀ j' < k i, ∀ j < j', v i j < u i j') (L₀ L : FramedLink I M)
    (hL₀ : (L₀ : Set M) = bandSet (cableBands b k))
    (hL : (L : Set M) =
      ⋃ i, b i '' (univ ×ˢ ⋃ j ∈ Finset.range (k i), Icc (u i j) (v i j))) :
    L₀.BandIsotopic L := by
  have hmem : ∀ x : ℝ, -1 ≤ x → x ≤ 1 → x ∈ {t : ℝ | |t| ≤ 1} := by
    intro x h1 h2
    change |x| ≤ 1
    exact abs_le.2 ⟨h1, h2⟩
  obtain ⟨F, hsm, hband, h0, h1⟩ := exists_deformation_subBandFamily (I := I) convex_abs_le_one
    (show (-1 : ℝ) < 1 by norm_num) hb k
    (fun i j => stripCentre (k i) j - stripWidth (k i))
    (fun i j => stripCentre (k i) j + stripWidth (k i)) u v
    (fun i j hj => by
      have := stripWidth_pos (lt_of_le_of_lt (Nat.zero_le _) hj)
      linarith) huv
    (fun i j hj => hmem _ (neg_one_le_stripCentre_sub hj) (by
      have := stripWidth_pos (lt_of_le_of_lt (Nat.zero_le _) hj)
      have := stripCentre_add_le_one hj
      linarith))
    (fun i j hj => hmem _ (by
      have := stripWidth_pos (lt_of_le_of_lt (Nat.zero_le _) hj)
      have := neg_one_le_stripCentre_sub hj
      linarith) (stripCentre_add_le_one hj))
    (fun i j hj => hmem _ (hlo i j hj) ((huv i j hj).le.trans (hhi i j hj)))
    (fun i j hj => hmem _ ((hlo i j hj).trans (huv i j hj).le) (hhi i j hj))
    (fun i j' hj' j hjj => stripCentre_add_lt_sub (lt_of_le_of_lt (Nat.zero_le _) hj') hjj) hord
  refine ⟨_, F, hsm, fun τ hτ => isBandFamily_of_Icc (hband τ hτ), ?_, ?_⟩
  · rw [hL₀, bandSet_cableBands_eq, bandSet_eq_setOf_Icc, h0, setOf_strip_eq_iUnion]
  · rw [hL, bandSet_eq_setOf_Icc, h1]

end Skein
