/-
The generating function of plane partitions with three legs and the topological vertex.
-/
import Canon.Lemmas.TopologicalVertex.Evaluation
import Canon.Lemmas.TopologicalVertex.Slices
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Plane partitions and the topological vertex

The series `Z (l, m, n) = ∑ t ^ (2 |π|)` over the configurations with legs `l`, `m`, `n` is
invariant under cyclic permutations.  Slicing and sorting show that it is a series depending only
on `n` times a sum of products of skew Schur functions at `q^(n+ρ)` and `q^(n'+ρ)`; the former is
found by rotating the legs `(∅, ∅, n)`.  The result is that `Z (μ, λ, ν)` is the vertex
`C (λ, μ, ν)` up to a factor symmetric in the three diagrams.

## Main results

* `TopologicalVertex.configSeries_rotate`: the cyclic symmetry of the series.
* `TopologicalVertex.configSeries_eq_vertexSeries`: the comparison with the vertex.
-/

noncomputable section

open Filter HahnSeries SymmetricFunction YoungDiagram

namespace TopologicalVertex

attribute [local instance] fintypeInterlaces fintypeLe

/-! ### Finiteness -/

/-- Twice the volume, the exponent of `t`. -/
def doubleVolume (l m n : YoungDiagram) (π : Configuration l m n) : ℤ := 2 * π.volume

/-- The series of the configurations with three given legs. -/
def configSeries (l m n : YoungDiagram) : LaurentSeries ℚ := series (doubleVolume l m n)

/-- Each coordinate of a further box is bounded by the number of further boxes and the sizes of
the legs. -/
theorem coordinate_le {l m n : YoungDiagram} (π : Configuration l m n) {x y z : ℕ}
    (h : (x, y, z) ∈ π.carrier \ (legOne l ∪ legTwo m ∪ legThree n)) :
    x ≤ (π.carrier \ (legOne l ∪ legTwo m ∪ legThree n)).ncard + m.rowLen 0 + n.colLen 0 := by
  set X := m.rowLen 0 + n.colLen 0 with hX
  by_contra hgt
  set E := π.carrier \ (legOne l ∪ legTwo m ∪ legThree n) with hE
  have hsub : ((Finset.Icc X x).image fun a => (a, y, z) : Set (ℕ × ℕ × ℕ)) ⊆ E := by
    intro p hp
    simp only [Finset.coe_image, Set.mem_image, Finset.coe_Icc, Set.mem_Icc] at hp
    obtain ⟨a, ⟨ha, ha'⟩, rfl⟩ := hp
    refine ⟨π.isLowerSet (Prod.mk_le_mk.2 ⟨ha', le_rfl⟩) h.1, ?_⟩
    rintro ((h1 | h2) | h3)
    · exact h.2 (Or.inl (Or.inl h1))
    · have := (mem_iff_lt_rowLen.1 h2 : a < m.rowLen z)
      have := m.rowLen_anti 0 z z.zero_le
      omega
    · have := (mem_iff_lt_colLen.1 h3 : a < n.colLen y)
      have := n.colLen_anti 0 y y.zero_le
      omega
  have := Set.ncard_le_ncard hsub π.finite
  rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ fun _ _ e => congrArg Prod.fst e,
    Nat.card_Icc] at this
  omega

/-- Twice the volume is an admissible weight. -/
theorem admissible_doubleVolume (l m n : YoungDiagram) : Admissible (doubleVolume l m n) := by
  intro b
  set U := legOne l ∪ legTwo m ∪ legThree n with hU
  set X := (b + 2 * overlap l m n).toNat + (l.rowLen 0 + l.colLen 0 + m.rowLen 0 + m.colLen 0 +
    n.rowLen 0 + n.colLen 0) with hX
  set B : Set (ℕ × ℕ × ℕ) :=
    ((Finset.range (X + 1) ×ˢ (Finset.range (X + 1) ×ˢ Finset.range (X + 1)) :
      Finset (ℕ × ℕ × ℕ)) : Set (ℕ × ℕ × ℕ)) with hB
  refine Set.Finite.of_finite_image (f := fun π => π.carrier \ U)
    (Set.Finite.subset (s := B.powerset) (Finset.finite_toSet _).powerset ?_) ?_
  · rintro _ ⟨π, hπ, rfl⟩
    rintro ⟨x, y, z⟩ hp
    simp only [Set.mem_ofPred_eq, doubleVolume, Configuration.volume, ← hU] at hπ
    have hy : (y, z, x) ∈ ((Configuration.rotate m n l) π).carrier \
        (legOne m ∪ legTwo n ∪ legThree l) := by
      rw [← Configuration.preimage_rot_union m n l]
      exact hp
    have hz : (z, x, y) ∈ ((Configuration.rotate l m n).symm π).carrier \
        (legOne n ∪ legTwo l ∪ legThree m) := by
      refine ⟨hp.1, fun hmem => hp.2 ?_⟩
      rw [hU, ← Configuration.preimage_rot_union l m n]
      exact hmem
    have h1 := coordinate_le π hp
    have h2 := coordinate_le _ hy
    have h3 := coordinate_le _ hz
    have e2 : (((Configuration.rotate m n l) π).carrier \
        (legOne m ∪ legTwo n ∪ legThree l)).ncard = (π.carrier \ U).ncard := by
      rw [← Configuration.preimage_rot_union m n l]
      exact Set.ncard_preimage_of_injective_subset_range (f := Configuration.rot) (s := π.carrier \ U)
        Configuration.rot.injective (by simp)
    have e3 : (((Configuration.rotate l m n).symm π).carrier \
        (legOne n ∪ legTwo l ∪ legThree m)).ncard = (π.carrier \ U).ncard := by
      rw [hU, ← Configuration.preimage_rot_union l m n]
      exact (Set.ncard_preimage_of_injective_subset_range Configuration.rot.injective
        (by simp) (s := _ \ _)).symm.trans (congrArg Set.ncard (by ext p; simp [Configuration.rotate]))
    rw [e2] at h2
    rw [e3] at h3
    rw [hU] at h2 h3 hπ
    simp only [hB, Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
    omega
  · intro π _ π' _ h
    refine Configuration.ext ?_
    rw [← Set.sdiff_union_of_subset π.legs_subset, ← Set.sdiff_union_of_subset π'.legs_subset]
    exact congrArg (· ∪ U) h

/-- **The cyclic symmetry of the series.** -/
theorem configSeries_rotate (l m n : YoungDiagram) :
    configSeries n l m = configSeries l m n :=
  ((series_congr (Configuration.rotate l m n)
    (fun π => congrArg (2 * ·) (Configuration.volume_rotate π))
    (admissible_doubleVolume n l m)).2).symm

/-- The series of the chains of slices between two diagrams. -/
def sliceSeries (n a b : YoungDiagram) : LaurentSeries ℚ :=
  series fun s : Slices n a b => s.weight

/-- The configurations and the chains of slices. -/
theorem sliceSeries_transpose (l m n : YoungDiagram) :
    Admissible (fun s : Slices n l m.transpose => s.weight) ∧
      configSeries l m n = single (-legShift l - legShift m.transpose) 1 *
        sliceSeries n l m.transpose := by
  set c := -legShift l - legShift m.transpose with hc
  have h : ∀ π : Configuration l m n,
      ((slicesEquiv l m n) π).weight + c = doubleVolume l m n π := fun π => by
    rw [doubleVolume, two_mul_volume]
    change (toSlices π).weight + c = _
    rw [hc]
    ring
  obtain ⟨h1, h2⟩ := series_congr (slicesEquiv l m n)
    (v := fun s => s.weight + c) h (admissible_doubleVolume l m n)
  have h3 : Admissible (fun s : Slices n l m.transpose => s.weight) := by
    simpa using h1.add_const (-c)
  refine ⟨h3, ?_⟩
  rw [configSeries, ← h2, series_add_const h3, mul_comm]
  rfl

/-! ### The word of a window -/

/-- The members of a window word. -/
theorem mem_shrinks_windowWord {ν : YoungDiagram} {β : ℤ} : ∀ {k : ℕ} {l : ℤ},
    β ∈ shrinks (windowWord ν l k) ↔ ∃ c, l ≤ c ∧ c < l + k ∧ ¬ IsGrow ν c ∧ β = 2 * c + 1
  | 0, l => by
    simp only [windowWord, shrinks, List.not_mem_nil, false_iff, not_exists]
    rintro c ⟨h1, h2, -⟩
    omega
  | k + 1, l => by
    have ih := mem_shrinks_windowWord (ν := ν) (β := β) (k := k) (l := l + 1)
    simp only [windowWord, stepAt]
    by_cases h : IsGrow ν l
    · simp only [if_pos h, shrinks, ih]
      refine exists_congr fun c => ⟨fun ⟨a, b, d, e⟩ => ⟨by omega, by omega, d, e⟩,
        fun ⟨a, b, d, e⟩ => ⟨?_, by omega, d, e⟩⟩
      rcases a.lt_or_eq with hlt | heq
      · omega
      · exact absurd h (heq ▸ d)
    · simp only [if_neg h, shrinks, List.mem_cons, ih]
      refine ⟨?_, fun ⟨c, a, b, d, e⟩ => ?_⟩
      · rintro (rfl | ⟨c, a, b, d, e⟩)
        · exact ⟨l, le_rfl, by omega, h, rfl⟩
        · exact ⟨c, by omega, by omega, d, e⟩
      · rcases a.lt_or_eq with hlt | heq
        · exact Or.inr ⟨c, by omega, by omega, d, e⟩
        · exact Or.inl (by omega)

/-- The members of a window word that grow. -/
theorem mem_grows_windowWord {ν : YoungDiagram} {α : ℤ} : ∀ {k : ℕ} {l : ℤ},
    α ∈ grows (windowWord ν l k) ↔ ∃ c, l ≤ c ∧ c < l + k ∧ IsGrow ν c ∧ α = -(2 * c + 1)
  | 0, l => by
    simp only [windowWord, grows, List.not_mem_nil, false_iff, not_exists]
    rintro c ⟨h1, h2, -⟩
    omega
  | k + 1, l => by
    have ih := mem_grows_windowWord (ν := ν) (α := α) (k := k) (l := l + 1)
    simp only [windowWord, stepAt]
    by_cases h : IsGrow ν l
    · simp only [if_pos h, grows, List.mem_cons, ih]
      refine ⟨?_, fun ⟨c, a, b, d, e⟩ => ?_⟩
      · rintro (rfl | ⟨c, a, b, d, e⟩)
        · exact ⟨l, le_rfl, by omega, h, rfl⟩
        · exact ⟨c, by omega, by omega, d, e⟩
      · rcases a.lt_or_eq with hlt | heq
        · exact Or.inr ⟨c, by omega, by omega, d, e⟩
        · exact Or.inl (by omega)
    · simp only [if_neg h, grows, ih]
      refine exists_congr fun c => ⟨fun ⟨a, b, d, e⟩ => ⟨by omega, by omega, d, e⟩,
        fun ⟨a, b, d, e⟩ => ⟨?_, by omega, d, e⟩⟩
      rcases a.lt_or_eq with hlt | heq
      · omega
      · exact absurd (heq ▸ d) h

/-- A window word sorts, and its exponents do not repeat. -/
theorem good_windowWord (ν : YoungDiagram) : ∀ (k : ℕ) (l : ℤ),
    Good (windowWord ν l k) ∧ (shrinks (windowWord ν l k)).Nodup ∧
      (grows (windowWord ν l k)).Nodup
  | 0, _ => ⟨trivial, List.nodup_nil, List.nodup_nil⟩
  | k + 1, l => by
    obtain ⟨h1, h2, h3⟩ := good_windowWord ν k (l + 1)
    simp only [windowWord, stepAt]
    by_cases h : IsGrow ν l
    · simp only [if_pos h, Good, shrinks, grows, List.nodup_cons]
      refine ⟨⟨fun β hβ => ?_, h1⟩, h2, fun hmem => ?_, h3⟩
      · obtain ⟨c, hc, -, -, rfl⟩ := mem_shrinks_windowWord.1 hβ
        omega
      · obtain ⟨c, hc, -, -, he⟩ := mem_grows_windowWord.1 hmem
        omega
    · simp only [if_neg h, Good, shrinks, grows, List.nodup_cons]
      refine ⟨h1, ⟨fun hmem => ?_, h2⟩, h3⟩
      obtain ⟨c, hc, -, -, he⟩ := mem_shrinks_windowWord.1 hmem
      omega

/-- The boundary steps back after the diagonal `c` exactly if `c = ν_x - x - 1` for some row. -/
theorem isGrow_iff (ν : YoungDiagram) (c : ℤ) :
    IsGrow ν c ↔ ∃ x : ℕ, (ν.rowLen x : ℤ) - x - 1 = c := by
  constructor
  · intro h
    refine ⟨start ν (c + 1), ?_⟩
    have h1 := (start_le_iff (ν := ν) (c := c + 1)).1 le_rfl
    have h2 : ¬ start ν c ≤ start ν (c + 1) := by
      unfold IsGrow at h
      omega
    rw [start_le_iff] at h2
    omega
  · rintro ⟨x, hx⟩
    have h1 : start ν (c + 1) ≤ x := start_le_iff.2 (by omega)
    have h2 : ¬ start ν c ≤ x := by rw [start_le_iff]; omega
    have := start_succ ν c
    unfold IsGrow
    omega

/-- It does not step back exactly if `c = j - ν'_j` for some column. -/
theorem not_isGrow_iff (ν : YoungDiagram) (c : ℤ) :
    ¬ IsGrow ν c ↔ ∃ j : ℕ, (j : ℤ) - ν.colLen j = c := by
  constructor
  · intro h
    have hs := start_cases ν c
    rcases hs with ⟨hg, -⟩ | ⟨-, hs⟩
    · exact absurd hg h
    · have h1 := start_add_nonneg ν c
      refine ⟨((start ν c : ℤ) + c).toNat, ?_⟩
      have hout : (start ν c, ((start ν c : ℤ) + c).toNat) ∉ ν := by
        rw [mem_iff_lt_rowLen]
        have := (start_le_iff (ν := ν) (c := c)).1 le_rfl
        omega
      rw [mem_iff_lt_colLen] at hout
      have hin : ν.colLen ((start ν c : ℤ) + c).toNat = start ν c := by
        refine le_antisymm (not_lt.1 hout) ?_
        rcases Nat.eq_zero_or_pos (start ν c) with h0 | hpos
        · omega
        · have hup : ¬ start ν (c + 1) ≤ start ν c - 1 := by omega
          rw [start_le_iff] at hup
          have hmem : (start ν c - 1, ((start ν c : ℤ) + c).toNat) ∈ ν := by
            rw [mem_iff_lt_rowLen]
            omega
          have := mem_iff_lt_colLen.1 hmem
          omega
      rw [hin]
      omega
  · rintro ⟨j, hj⟩ hg
    obtain ⟨x, hx⟩ := (isGrow_iff ν c).1 hg
    by_cases h : (x, j) ∈ ν
    · have := mem_iff_lt_rowLen.1 h
      have := mem_iff_lt_colLen.1 h
      omega
    · have h1 := h
      rw [mem_iff_lt_rowLen] at h1
      rw [mem_iff_lt_colLen] at h
      omega

/-- The exponents of `q^(ν+ρ)` are distinct. -/
theorem nodup_exponentList (ν : YoungDiagram) (N : ℕ) : (exponentList ν N).Nodup := by
  refine List.nodup_ofFn.2 fun a b h => ?_
  rcases lt_trichotomy a b with hlt | heq | hgt
  · exact absurd h (shiftedExponent_lt ν hlt).ne
  · exact heq
  · exact absurd h (shiftedExponent_lt ν hgt).ne'

/-- The sorted exponents of a window. -/
theorem perm_windowWord (ν : YoungDiagram) {N : ℕ} (h : ν.colLen 0 ≤ N) (h' : ν.rowLen 0 ≤ N) :
    (shrinks (windowWord ν (-(N : ℤ)) (2 * N))).Perm (exponentList ν.transpose N) ∧
      (grows (windowWord ν (-(N : ℤ)) (2 * N))).Perm (exponentList ν N) := by
  obtain ⟨-, hn, hn'⟩ := good_windowWord ν (2 * N) (-(N : ℤ))
  constructor
  · refine (List.perm_ext_iff_of_nodup hn (nodup_exponentList _ _)).2 fun β => ?_
    simp only [mem_shrinks_windowWord, exponentList, List.mem_ofFn, shiftedExponent,
      rowLen_transpose, not_isGrow_iff]
    constructor
    · rintro ⟨c, h1, h2, ⟨j, hj⟩, rfl⟩
      refine ⟨⟨j, ?_⟩, by change 2 * (j : ℤ) + 1 - 2 * ν.colLen j = _; omega⟩
      by_contra hge
      have h0 : ν.colLen j = 0 := by
        rw [← rowLen_transpose]
        exact rowLen_eq_zero (by rw [colLen_transpose]; omega)
      omega
    · rintro ⟨j, rfl⟩
      have := ν.colLen_anti 0 j (Nat.zero_le _)
      have := j.2
      exact ⟨(j : ℤ) - ν.colLen j, by omega, by push_cast; omega, ⟨j, rfl⟩, by ring⟩
  · refine (List.perm_ext_iff_of_nodup hn' (nodup_exponentList _ _)).2 fun α => ?_
    simp only [mem_grows_windowWord, exponentList, List.mem_ofFn, shiftedExponent, isGrow_iff]
    constructor
    · rintro ⟨c, h1, h2, ⟨x, hx⟩, rfl⟩
      refine ⟨⟨x, ?_⟩, by change 2 * (x : ℤ) + 1 - 2 * ν.rowLen x = _; omega⟩
      by_contra hge
      have h0 : ν.rowLen x = 0 := rowLen_eq_zero (by omega)
      omega
    · rintro ⟨x, rfl⟩
      have := ν.rowLen_anti 0 x (Nat.zero_le _)
      have := x.2
      exact ⟨(ν.rowLen x : ℤ) - x - 1, by omega, by push_cast; omega, ⟨x, rfl⟩, by ring⟩

/-! ### The series of the chains -/

/-- The sum of products of skew Schur functions at `q^(ν'+ρ)` and `q^(ν+ρ)`. -/
def skewSum (ν a b : YoungDiagram) : LaurentSeries ℚ :=
  ∑ η : {η // η ≤ a}, shiftedEvalSeries ν.transpose (skewSchur ℚ a η.1) *
    shiftedEvalSeries ν (skewSchur ℚ b η.1)

/-- The series of the chains between arbitrary ends. -/
theorem sliceSeries_eq (ν a b : YoungDiagram) :
    sliceSeries ν a b = sliceSeries ν ⊥ ⊥ * skewSum ν a b := by
  have hadm : ∀ a b, Admissible (fun s : Slices ν a b => s.weight) := fun a b => by
    have := (sliceSeries_transpose a b.transpose ν).1
    rwa [transpose_transpose] at this
  set f : YoungDiagram → YoungDiagram → ℕ → LaurentSeries ℚ := fun a b N =>
    series fun s : {s : Slices ν a b // Stable N a b s.slice} => s.1.weight with hf
  have hlim : ∀ a b, IsLimit (f a b) (sliceSeries ν a b) ∧ BoundedBelow (f a b) := fun a b =>
    ⟨isLimit_series_subtype (hadm a b) _ fun s => by
      obtain ⟨N, hN⟩ := s.stable
      exact eventually_atTop.2 ⟨N, fun M hM => hN.mono hM⟩,
      boundedBelow_series_subtype (hadm a b) _⟩
  have hval : ∀ N a b, f a b N =
      series (Path.weight (windowWord ν (-(N : ℤ)) (2 * N)) a b) := fun N a b => by
    obtain ⟨e, he⟩ := exists_stableEquiv ν a b N
    exact (series_congr e he ((hadm a b).comp Subtype.val_injective)).2.symm
  set g : ℕ → LaurentSeries ℚ := fun N => ∑ η : {η // η ≤ a},
    listSkew (exponentList ν.transpose N) a η.1 * listSkew (exponentList ν N) b η.1 with hg
  have hgl : IsLimit g (skewSum ν a b) :=
    IsLimit.sum _ fun η _ => (isLimit_listSkew ν.transpose a η.1).1.mul
      (isLimit_listSkew ν b η.1).1 (isLimit_listSkew ν.transpose a η.1).2
      (isLimit_listSkew ν b η.1).2
  have hgb : BoundedBelow g := BoundedBelow.sum _ fun η _ =>
    (isLimit_listSkew ν.transpose a η.1).2.mul (isLimit_listSkew ν b η.1).2
  have key : ∀ᶠ N in atTop, f ⊥ ⊥ N * g N = f a b N := by
    filter_upwards [eventually_ge_atTop (max (ν.colLen 0) (ν.rowLen 0))] with N hN
    obtain ⟨hp, hp'⟩ := perm_windowWord ν (le_trans (le_max_left _ _) hN)
      (le_trans (le_max_right _ _) hN)
    rw [hval, hval, (series_word (good_windowWord ν _ _).1 a b).2]
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun η _ => ?_)
    rw [listSkew_perm hp, listSkew_perm hp']
  exact (hlim a b).1.unique (((hlim ⊥ ⊥).1.mul hgl (hlim ⊥ ⊥).2 hgb).congr' key)

/-- The empty diagram is its own transpose. -/
theorem transpose_bot : (⊥ : YoungDiagram).transpose = ⊥ :=
  le_bot_iff.1 fun _ hc => absurd (mem_transpose.1 hc) (notMem_bot _)

/-- The empty diagram has no rows. -/
theorem colLen_bot (j : ℕ) : (⊥ : YoungDiagram).colLen j = 0 := by
  rw [← rowLen_transpose, transpose_bot, rowLen_bot]

/-- The empty diagram does not shift the volume. -/
theorem legShift_bot : legShift ⊥ = 0 := by
  rw [legShift, colLen_bot, Finset.sum_range_zero]

/-- The series of a configuration by the slices and skew Schur functions. -/
theorem configSeries_eq (l m n : YoungDiagram) :
    configSeries l m n = single (-legShift l - legShift m.transpose) 1 *
      (sliceSeries n ⊥ ⊥ * skewSum n l m.transpose) := by
  rw [(sliceSeries_transpose l m n).2, sliceSeries_eq]

/-- A skew sum with one empty end is a single Schur function. -/
theorem skewSum_bot (ν a : YoungDiagram) :
    skewSum ν a ⊥ = shiftedEvalSeries ν.transpose (schur ℚ a) ∧
      skewSum ν ⊥ a = shiftedEvalSeries ν (schur ℚ a) := by
  have hone : ∀ ν, shiftedEvalSeries ν (schur ℚ ⊥) = 1 := fun ν => by
    have : IsEmpty (Fin ((⊥ : YoungDiagram).colLen 0)) := by
      rw [colLen_bot]
      infer_instance
    rw [schur, Matrix.det_isEmpty, map_one]
  constructor
  · rw [skewSum, Fintype.sum_eq_single (⟨⊥, bot_le⟩ : {η // η ≤ a}) fun η hη => ?_]
    · rw [skewSchur_bot, skewSchur_bot, hone, mul_one]
    · rw [skewSchur, skewSchur, if_neg (show ¬ η.1 ≤ ⊥ from fun h =>
        hη (Subtype.ext (le_bot_iff.1 h))), map_zero, mul_zero]
  · rw [skewSum, Fintype.sum_eq_single (⟨⊥, bot_le⟩ : {η : YoungDiagram // η ≤ ⊥})
      fun η hη => absurd (Subtype.ext (le_bot_iff.1 η.2)) hη]
    rw [skewSchur_bot, skewSchur_bot, hone, one_mul]

/-- The series of the chains between empty ends, in terms of that for the empty diagram. -/
theorem sliceSeries_bot (n : YoungDiagram) :
    sliceSeries n ⊥ ⊥ = single (-legShift n) 1 *
      (sliceSeries ⊥ ⊥ ⊥ * shiftedEvalSeries ⊥ (schur ℚ n)) ∧
    sliceSeries n ⊥ ⊥ = single (-legShift n.transpose) 1 *
      (sliceSeries ⊥ ⊥ ⊥ * shiftedEvalSeries ⊥ (schur ℚ n.transpose)) := by
  have h0 : configSeries ⊥ ⊥ n = sliceSeries n ⊥ ⊥ := by
    rw [(sliceSeries_transpose ⊥ ⊥ n).2, transpose_bot, legShift_bot, neg_zero, sub_zero,
      single_zero_one, one_mul]
  have h1 := configSeries_rotate ⊥ ⊥ n
  have h2 := configSeries_rotate n ⊥ ⊥
  refine ⟨?_, ?_⟩
  · rw [← h0, ← h1, configSeries_eq n ⊥ ⊥]
    simp only [transpose_bot, legShift_bot, sub_zero, (skewSum_bot ⊥ n).1]
  · rw [← h0, ← h1, ← h2, configSeries_eq ⊥ n ⊥]
    simp only [legShift_bot, neg_zero, zero_sub, (skewSum_bot ⊥ n.transpose).2]

/-- The series of the chains of the empty diagram is not zero. -/
theorem sliceSeries_bot_ne_zero : sliceSeries ⊥ ⊥ ⊥ ≠ 0 := by
  intro h
  have hadm : Admissible (fun s : Slices (⊥ : YoungDiagram) ⊥ ⊥ => s.weight) := by
    have := (sliceSeries_transpose ⊥ ⊥ ⊥).1
    rwa [transpose_bot] at this
  let s₀ : Slices (⊥ : YoungDiagram) ⊥ ⊥ :=
    ⟨fun _ => ⊥, fun c => stepAt_rel_self _ c _, ⟨0, fun _ _ => rfl, fun _ _ => rfl⟩⟩
  have h1 := coeff_series hadm s₀.weight
  rw [show series (fun s : Slices (⊥ : YoungDiagram) ⊥ ⊥ => s.weight) = 0 from h,
    HahnSeries.coeff_zero] at h1
  have : Finite {s : Slices (⊥ : YoungDiagram) ⊥ ⊥ // s.weight = s₀.weight} :=
    ((hadm s₀.weight).subset fun s hs => le_of_eq hs).to_subtype
  have : Nonempty {s : Slices (⊥ : YoungDiagram) ⊥ ⊥ // s.weight = s₀.weight} := ⟨⟨s₀, rfl⟩⟩
  exact Nat.card_pos.ne' (Nat.cast_eq_zero.1 h1.symm)

/-- The shift of a transpose is the sum of the squares of the rows. -/
theorem legShift_transpose (μ : YoungDiagram) :
    legShift μ.transpose = ∑ i ∈ Finset.range (μ.colLen 0), (μ.rowLen i : ℤ) ^ 2 := by
  have h1 : ∀ ν : YoungDiagram, legShift ν = ∑ c ∈ ν.cells, (2 * (c.1 : ℤ) + 1) := fun ν => by
    rw [legShift, cells_eq_sigma ν le_rfl, Finset.sum_map, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_comm]
  have h2 : ∀ r : ℕ, ∑ j ∈ Finset.range r, (2 * (j : ℤ) + 1) = (r : ℤ) ^ 2 := fun r => by
    induction r with
    | zero => simp
    | succ r ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  rw [h1, show μ.transpose.cells = μ.cells.map (Equiv.prodComm ℕ ℕ).toEmbedding from rfl,
    Finset.sum_map, cells_eq_sigma μ le_rfl, Finset.sum_map, Finset.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => h2 _

/-- The framing number by the shifts. -/
theorem kappa_eq (μ : YoungDiagram) : μ.kappa = legShift μ.transpose - legShift μ := by
  rw [kappa, legShift_transpose, legShift, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The finite sum of the vertex. -/
theorem vertexSeries_eq (lam μ ν : YoungDiagram) :
    vertexSeries lam μ ν = single (-(lam.kappa + ν.kappa)) 1 *
      shiftedEvalSeries ⊥ (schur ℚ ν.transpose) * skewSum ν μ lam.transpose := by
  classical
  rw [vertexSeries]
  congr 1
  rw [skewSum, finsum_eq_sum_of_support_subset _
    (s := (Finset.univ : Finset {η // η ≤ μ}).map ⟨Subtype.val, Subtype.val_injective⟩) ?_,
    Finset.sum_map]
  · exact Finset.sum_congr rfl fun η _ => mul_comm _ _
  · intro η hη
    simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Finset.coe_univ, Set.image_univ,
      Subtype.range_coe_subtype, Set.mem_ofPred_eq]
    by_contra hle
    exact hη (by simp [skewSchur, if_neg hle])

/-- **The series of the configurations is the vertex up to a symmetric factor.** -/
theorem configSeries_eq_vertexSeries (lam μ ν : YoungDiagram) :
    configSeries μ lam ν = single (-(legShift lam + legShift μ + legShift ν)) 1 *
      (sliceSeries ⊥ ⊥ ⊥ * vertexSeries lam μ ν) := by
  rw [configSeries_eq, (sliceSeries_bot ν).2, vertexSeries_eq]
  have e : single (-legShift μ - legShift lam.transpose) (1 : ℚ) *
      single (-legShift ν.transpose) 1 =
      single (-(legShift lam + legShift μ + legShift ν)) 1 *
        single (-(lam.kappa + ν.kappa)) 1 := by
    rw [single_mul_single, single_mul_single, one_mul, kappa_eq, kappa_eq]
    refine congrArg (fun a : ℤ => single a (1 : ℚ)) ?_
    ring
  linear_combination (sliceSeries ⊥ ⊥ ⊥ * shiftedEvalSeries ⊥ (schur ℚ ν.transpose) *
    skewSum ν μ lam.transpose) * e

/-- **The vertex is invariant under a cyclic permutation.** -/
theorem vertexSeries_shift (lam μ ν : YoungDiagram) :
    vertexSeries lam μ ν = vertexSeries μ ν lam := by
  have h1 := configSeries_eq_vertexSeries lam μ ν
  have h2 := configSeries_eq_vertexSeries μ ν lam
  rw [configSeries_rotate μ lam ν, h1,
    show legShift μ + legShift ν + legShift lam = legShift lam + legShift μ + legShift ν by ring]
    at h2
  exact mul_left_cancel₀ sliceSeries_bot_ne_zero
    (mul_left_cancel₀ (single_ne_zero one_ne_zero) h2)

end TopologicalVertex
