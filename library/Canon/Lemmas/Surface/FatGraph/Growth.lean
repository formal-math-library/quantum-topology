/-
The growth of a fat map of a graph to itself.
-/
import Canon.Lemmas.PerronFrobenius.SubInvariant
import Canon.Lemmas.Surface.FatGraph.Moves

/-!
# The growth of a fat map

The growth is the sub-invariant radius of the matrix of the map, which is indexed by the darts
and commutes with the reversal; so the statements about non-negative matrices transfer.

* `Surface.FatGraph.FatMap.growth_eq`: the growth is the radius of the matrix.
* `Surface.FatGraph.FatMap.one_le_growth`: it is at least `1`.
* `Surface.FatGraph.FatMap.exists_superWidths`: left super-eigenvectors above the growth.
* `Surface.FatGraph.FatMap.IsIrreducible.exists_lengths` and
  `Surface.FatGraph.FatMap.IsIrreducible.exists_widths`: eigenvectors of an irreducible map.
* `Surface.FatGraph.FatMap.IsIrreducible.growth_lt`: strict monotonicity.
* `Surface.FatGraph.FatMap.IsIrreducible.growth_lt_of_sublist`: leaving out letters.
* `Surface.FatGraph.exists_growth_min`: among maps of bounded size some growth is least.
-/

noncomputable section

open scoped Classical Matrix

namespace Surface

namespace FatGraph

variable {G H : FatGraph}

/-- Reversing an edge path counts every reversed dart as often. -/
theorem count_revWalk (G : FatGraph) (l : List G.Dart) (e : G.Dart) :
    (G.revWalk l).count (G.τ e) = l.count e := by
  rw [revWalk, List.count_map_of_injective _ _ (Function.Involutive.injective G.τ_τ),
    List.count_reverse]

namespace FatMap

variable (g : FatMap G G)

theorem matrix_nonneg (g : FatMap G H) (d : G.Dart) (e : H.Dart) : 0 ≤ g.matrix d e :=
  Nat.cast_nonneg _

theorem matrix_τ (g : FatMap G H) (d : G.Dart) (e : H.Dart) :
    g.matrix (G.τ d) (H.τ e) = g.matrix d e := by
  simp [matrix, g.word_τ, count_revWalk]

theorem matrix_ne_zero_iff {g : FatMap G H} {d : G.Dart} {e : H.Dart} :
    g.matrix d e ≠ 0 ↔ e ∈ g.word d := by
  simp [matrix, List.count_eq_zero]

theorem stretch_eq_mulVec (g : FatMap G H) (w : H.Dart → ℝ) (d : G.Dart) :
    g.stretch w d = (g.matrix *ᵥ w) d := by
  rw [stretch, Finset.sum_list_map_count]
  simp only [Matrix.mulVec, dotProduct, matrix, nsmul_eq_mul]
  exact Finset.sum_subset (Finset.subset_univ _) fun e _ he => by
    simp [List.count_eq_zero.2 (fun h => he (List.mem_toFinset.2 h))]

theorem sum_matrix_row (g : FatMap G H) (d : G.Dart) :
    ∑ e, g.matrix d e = (g.word d).length := by
  simpa [stretch, Matrix.mulVec, dotProduct] using (g.stretch_eq_mulVec (fun _ => 1) d).symm

theorem one_le_sum_matrix_row (g : FatMap G H) (d : G.Dart) : 1 ≤ ∑ e, g.matrix d e := by
  rw [sum_matrix_row]
  exact_mod_cast List.length_pos_of_ne_nil (g.word_ne_nil d)

theorem growthLE_iff {r : ℝ} : g.GrowthLE r ↔ g.matrix.SubInvariant r := by
  constructor
  · rintro ⟨w, ⟨hw, -⟩, h⟩
    exact ⟨w, hw, fun d => (g.stretch_eq_mulVec w d).ge.trans (h d)⟩
  · intro h
    obtain ⟨w, hw, hwτ, h⟩ := h.exists_symmetric G.τ_τ g.matrix_τ
    exact ⟨w, ⟨hw, hwτ⟩, fun d => (g.stretch_eq_mulVec w d).le.trans (h d)⟩

theorem growth_eq : g.growth = g.matrix.subInvariantRadius := by
  simp only [growth, Matrix.subInvariantRadius, growthLE_iff]

theorem GrowthLE.mono {g : FatMap G G} {r r' : ℝ} (h : g.GrowthLE r) (hr : r ≤ r') :
    g.GrowthLE r' :=
  g.growthLE_iff.2 (Matrix.SubInvariant.mono (g.growthLE_iff.1 h) hr)

theorem growth_le [Nonempty G.Dart] {g : FatMap G G} {r : ℝ} (h : g.GrowthLE r) : g.growth ≤ r :=
  g.growth_eq.trans_le (Matrix.subInvariantRadius_le g.matrix_nonneg (g.growthLE_iff.1 h))

theorem growth_eq_zero [IsEmpty G.Dart] : g.growth = 0 := by
  rw [g.growth_eq, Matrix.subInvariantRadius_eq_zero]

theorem one_le_growth [Nonempty G.Dart] : 1 ≤ g.growth :=
  g.growth_eq ▸ Matrix.one_le_subInvariantRadius g.matrix_nonneg g.one_le_sum_matrix_row

/-- A map on some of the darts, running at most as often over each dart, grows at most as
fast. -/
theorem growth_le_of_matrix_le {G' : FatGraph} (g' : FatMap G' G') {ι : G'.Dart → G.Dart}
    (hι : Function.Injective ι) (hle : ∀ d e, g'.matrix d e ≤ g.matrix (ι d) (ι e)) :
    g'.growth ≤ g.growth := by
  rw [growth_eq, growth_eq]
  exact Matrix.subInvariantRadius_mono g'.matrix_nonneg g.matrix_nonneg hι hle

/-- The growth is the least factor for the transposed matrix as well. -/
theorem growth_eq_transpose : g.growth = g.matrixᵀ.subInvariantRadius := by
  rw [Matrix.subInvariantRadius_transpose g.matrix_nonneg, g.growth_eq]

/-- Above the growth there are positive widths of which the images give no more than `r`
times as much over each dart. -/
theorem exists_superWidths {g : FatMap G G} {r : ℝ} (hr : g.growth < r) :
    ∃ v, G.IsLength v ∧ ∀ e, ∑ d, v d * g.matrix d e ≤ r * v e := by
  obtain ⟨v, hv, hvτ, h⟩ :=
    (Matrix.subInvariant_of_lt (g.growth_eq_transpose ▸ hr)).exists_symmetric G.τ_τ
      fun d e => g.matrix_τ e d
  refine ⟨v, ⟨hv, hvτ⟩, fun e => le_of_eq_of_le ?_ (h e)⟩
  simp [Matrix.mulVec, dotProduct, mul_comm]

theorem isIrreducibleUnder {g : FatMap G G} (h : g.IsIrreducible) :
    g.matrix.IsIrreducibleUnder G.τ :=
  fun A hne hτA hA => h A hne hτA fun d hd e he => hA d hd e (matrix_ne_zero_iff.2 he)

/-- An irreducible map multiplies suitable lengths of the edges exactly by its growth. -/
theorem IsIrreducible.exists_lengths {g : FatMap G G} (h : g.IsIrreducible) :
    ∃ w, G.IsLength w ∧ ∀ d, g.stretch w d = g.growth * w d := by
  obtain ⟨w, hw, hwτ, he⟩ :=
    (isIrreducibleUnder h).exists_eigenvector g.matrix_nonneg G.τ_τ g.matrix_τ
  exact ⟨w, ⟨hw, hwτ⟩, fun d => by rw [stretch_eq_mulVec, he, growth_eq]; rfl⟩

/-- An irreducible map multiplies suitable widths of the edges exactly by its growth. -/
theorem IsIrreducible.exists_widths {g : FatMap G G} (h : g.IsIrreducible) :
    ∃ v, G.IsLength v ∧ ∀ e, ∑ d, v d * g.matrix d e = g.growth * v e := by
  obtain ⟨v, hv, hvτ, he⟩ :
      ∃ v, (∀ d, 0 < v d) ∧ (∀ d, v (G.τ d) = v d) ∧
        g.matrixᵀ *ᵥ v = g.matrixᵀ.subInvariantRadius • v :=
    ((isIrreducibleUnder h).transpose G.τ_τ).exists_eigenvector
      (fun d e => g.matrix_nonneg e d) G.τ_τ fun d e => g.matrix_τ e d
  refine ⟨v, ⟨hv, hvτ⟩, fun e => ?_⟩
  have := congrFun he e
  rw [← g.growth_eq_transpose] at this
  simpa [Matrix.mulVec, dotProduct, mul_comm] using this

/-- An irreducible map runs over every edge. -/
theorem IsIrreducible.exists_mem_word {g : FatMap G G} (h : g.IsIrreducible) (e : G.Dart) :
    ∃ d, e ∈ g.word d := by
  obtain ⟨v, ⟨hv, -⟩, he⟩ := h.exists_widths
  have : Nonempty G.Dart := ⟨e⟩
  by_contra hcon
  have h0 : ∀ d, g.matrix d e = 0 := fun d =>
    not_not.1 fun hne => hcon ⟨d, matrix_ne_zero_iff.1 hne⟩
  have := he e
  simp only [h0, mul_zero, Finset.sum_const_zero] at this
  exact absurd this.symm (mul_pos (one_pos.trans_le g.one_le_growth) (hv e)).ne'

/-- An irreducible map of growth `1` sends every edge to one edge. -/
theorem IsIrreducible.length_word_eq_one {g : FatMap G G} (h : g.IsIrreducible)
    (hg : g.growth = 1) (d : G.Dart) : (g.word d).length = 1 := by
  obtain ⟨v, ⟨hv, -⟩, he⟩ := h.exists_widths
  simp only [hg, one_mul] at he
  have hsum : ∑ d, v d * ((g.word d).length : ℝ) = ∑ d, v d := by
    simp only [← sum_matrix_row, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => he e
  have hone : ∀ d, (1 : ℝ) ≤ (g.word d).length := fun d => by
    exact_mod_cast List.length_pos_of_ne_nil (g.word_ne_nil d)
  have hd := (Finset.sum_eq_sum_iff_of_le fun i _ => le_mul_of_one_le_right (hv i).le (hone i)).1
    hsum.symm d (Finset.mem_univ d)
  have h1 : ((g.word d).length : ℝ) = 1 :=
    mul_left_cancel₀ (hv d).ne' (hd.symm.trans (mul_one _).symm)
  exact_mod_cast h1

/-- Strict monotonicity of the growth: a map on some of the darts running at most as often over
each dart as an irreducible one, and not on all the darts or somewhere less often, grows
strictly slower. -/
theorem IsIrreducible.growth_lt [Nonempty G.Dart] {g : FatMap G G} (h : g.IsIrreducible)
    {G' : FatGraph} (g' : FatMap G' G') {ι : G'.Dart → G.Dart} (hι : Function.Injective ι)
    (hιτ : ∀ d, ι (G'.τ d) = G.τ (ι d)) (hle : ∀ d e, g'.matrix d e ≤ g.matrix (ι d) (ι e))
    (hne : ¬ Function.Surjective ι ∨ ∃ d e, g'.matrix d e < g.matrix (ι d) (ι e)) :
    g'.growth < g.growth := by
  have hpos : 0 < g.matrix.subInvariantRadius :=
    g.growth_eq ▸ one_pos.trans_le g.one_le_growth
  rw [g'.growth_eq, g.growth_eq]
  exact (isIrreducibleUnder h).subInvariantRadius_lt g.matrix_nonneg G.τ_τ g.matrix_τ hpos
    g'.matrix_nonneg g'.matrix_τ hι hιτ hle hne

/-- Images with some letters left out run at most as often over each dart. -/
theorem matrix_le_of_sublist {G' : FatGraph} (g' : FatMap G' G') {ι : G'.Dart → G.Dart}
    (hι : Function.Injective ι) {d : G'.Dart}
    (h : ((g'.word d).map ι).Sublist (g.word (ι d))) (e : G'.Dart) :
    g'.matrix d e ≤ g.matrix (ι d) (ι e) := by
  have := h.count_le (ι e)
  rw [List.count_map_of_injective _ _ hι] at this
  simpa [matrix] using this

/-- A map on some of the darts whose images are images of `g` with letters left out grows at
most as fast. -/
theorem growth_le_of_sublist {G' : FatGraph} (g' : FatMap G' G') {ι : G'.Dart → G.Dart}
    (hι : Function.Injective ι) (h : ∀ d, ((g'.word d).map ι).Sublist (g.word (ι d))) :
    g'.growth ≤ g.growth :=
  g.growth_le_of_matrix_le g' hι fun d => g.matrix_le_of_sublist g' hι (h d)

/-- Leaving out letters of the images of an irreducible map, or darts, makes the growth
strictly smaller. -/
theorem IsIrreducible.growth_lt_of_sublist [Nonempty G.Dart] {g : FatMap G G}
    (hg : g.IsIrreducible) {G' : FatGraph} (g' : FatMap G' G') {ι : G'.Dart → G.Dart}
    (hι : Function.Injective ι) (hιτ : ∀ d, ι (G'.τ d) = G.τ (ι d))
    (h : ∀ d, ((g'.word d).map ι).Sublist (g.word (ι d)))
    (hne : ¬ Function.Surjective ι ∨ ∃ d, (g'.word d).length < (g.word (ι d)).length) :
    g'.growth < g.growth := by
  refine hg.growth_lt g' hι hιτ (fun d => g.matrix_le_of_sublist g' hι (h d)) ?_
  by_cases hs : Function.Surjective ι
  · obtain ⟨d, hd⟩ := hne.resolve_left (not_not.2 hs)
    refine Or.inr ⟨d, ?_⟩
    by_contra! hge
    have hsum : (∑ e, g.matrix (ι d) e) ≤ ∑ e, g'.matrix d e := by
      rw [← (Equiv.ofBijective ι ⟨hι, hs⟩).sum_comp fun e => g.matrix (ι d) e]
      exact Finset.sum_le_sum fun e _ => hge e
    rw [sum_matrix_row, sum_matrix_row] at hsum
    exact absurd hsum (not_le.2 (by exact_mod_cast hd))
  · exact Or.inl hs

/-- The growth is the radius of a natural matrix. -/
theorem growth_mem_natRadius {K : ℕ} (hK : Nat.card G.Dart ≤ K) :
    ∃ k ≤ K, ∃ M : Matrix (Fin k) (Fin k) ℕ,
      (M.map ((↑) : ℕ → ℝ)).subInvariantRadius = g.growth := by
  let e := (Fintype.equivFin G.Dart).symm
  refine ⟨Fintype.card G.Dart, Nat.card_eq_fintype_card (α := G.Dart) ▸ hK,
    fun i j => (g.word (e i)).count (e j), ?_⟩
  rw [g.growth_eq, ← Matrix.subInvariantRadius_submatrix_equiv e g.matrix]
  rfl

end FatMap

/-- Among self-maps of graphs with at most `K` darts the growths below a bound are finitely
many. -/
theorem finite_growth (K : ℕ) (Λ : ℝ) :
    {r : ℝ | r ≤ Λ ∧
      ∃ (G : FatGraph) (g : FatMap G G), Nat.card G.Dart ≤ K ∧ g.growth = r}.Finite :=
  (Matrix.finite_natRadius K Λ).subset fun _ ⟨hr, _, g, hK, hg⟩ =>
    ⟨hr, hg ▸ g.growth_mem_natRadius hK⟩

/-- In a non-empty family of self-maps of graphs with at most `K` darts some growth is least. -/
theorem exists_growth_min {K : ℕ} (P : ∀ G : FatGraph, FatMap G G → Prop)
    (hP : ∃ G g, P G g ∧ Nat.card G.Dart ≤ K) :
    ∃ G g, P G g ∧ Nat.card G.Dart ≤ K ∧
      ∀ G' g', P G' g' → Nat.card G'.Dart ≤ K → g.growth ≤ g'.growth := by
  obtain ⟨G₀, g₀, hP₀, hK₀⟩ := hP
  have hfin : {r : ℝ | r ≤ g₀.growth ∧
      ∃ G g, P G g ∧ Nat.card G.Dart ≤ K ∧ g.growth = r}.Finite :=
    (finite_growth K g₀.growth).subset fun r ⟨hr, G, g, _, hK, hg⟩ => ⟨hr, G, g, hK, hg⟩
  obtain ⟨r, ⟨hr, G, g, hPg, hK, rfl⟩, hmin⟩ :=
    hfin.exists_minimal ⟨g₀.growth, le_rfl, G₀, g₀, hP₀, hK₀, rfl⟩
  refine ⟨G, g, hPg, hK, fun G' g' hP' hK' => ?_⟩
  rcases le_total g.growth g'.growth with h | h
  · exact h
  · exact hmin ⟨h.trans hr, G', g', hP', hK', rfl⟩ h

end FatGraph

end Surface

end
