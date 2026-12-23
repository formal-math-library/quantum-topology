/-
Attaching a band along two arcs of a boundary circle of a surface of finite type.
-/
import Canon.Lemmas.Surface.MarkedNormalForm
import Canon.Lemmas.Surface.MarkedDisc
import Canon.Lemmas.Surface.ConvexHoles
import Canon.Lemmas.Surface.CircleCap
import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Attaching a band along two arcs of one boundary circle

Let `A` be a marked piece: a surface of type `(g, n + 1, 0)` with one boundary circle given as a
closed chain.  The main result of this file is

* `Surface.IsMarked.union_band`: a band glued to `A` along two sides of the chain (both sides of
  the band being reversed sides of `A`) adds one boundary circle: the marked circle is replaced
  by two circles, each made of one of the two complementary parts of the chain and one free side
  of the band.

It is proved in the normal form of `A` (`Surface.IsMarked.exists_homeomorph_compl_discs`): the
band is mapped into the removed round disc, onto the part between two chords
(`Surface.IsMarked.exists_homeomorph_disc`), so that what remains of the hole is two open convex
sets (`Surface.isOfType_compl_convex_holes`).  The file has three parts:

* the chains: `Surface.IsClosedChain.append_band`, `Surface.IsClosedChain.disjoint_band`, the two
  closed chains left by a band on a closed chain;
* the model: `Surface.bandRegion`, the part of the closed unit disc between two chords, is a
  marked disc (`Surface.isMarked_bandRegion`), and the two caps it leaves have disjoint closures
  (`Surface.disjoint_closure_openCap`);
* the gluing.
-/

open Set Function Metric Topology

noncomputable section

namespace Surface

variable {X : Type*} [TopologicalSpace X]

section Splice

variable {c c' k₁ k₂ : C(unitInterval, X)} {P₁ P₂ : List C(unitInterval, X)}

/-- In the chain `c :: P₁ ++ c' :: P₂` the arc of index `i + 1` is the `i`-th arc of `P₁`. -/
theorem getElem_succ_cons_append_left (i : ℕ) (hi : i < P₁.length) :
    (c :: P₁ ++ c' :: P₂)[i + 1]'(by simp; omega) = P₁[i] := by
  simp [List.getElem_append_left hi]

/-- In the chain `c :: P₁ ++ c' :: P₂` the arc of index `P₁.length + 1` is `c'`. -/
theorem getElem_cons_append_cons_length :
    (c :: P₁ ++ c' :: P₂)[P₁.length + 1]'(by simp) = c' := by
  simp

/-- In the chain `c :: P₁ ++ c' :: P₂` the arc of index `P₁.length + 2 + j` is the `j`-th arc
of `P₂`. -/
theorem getElem_cons_append_cons_right (j : ℕ) (hj : j < P₂.length) :
    (c :: P₁ ++ c' :: P₂)[P₁.length + 2 + j]'(by simp; omega) = P₂[j] := by
  have h1 : P₁.length + 2 + j = (P₁.length + 1 + j) + 1 := by omega
  simp only [h1, List.cons_append, List.getElem_cons_succ]
  rw [List.getElem_append_right (by omega)]
  have h2 : P₁.length + 1 + j - P₁.length = j + 1 := by omega
  simp only [h2, List.getElem_cons_succ]

/-! ### The boundary chain of a band -/

/-- The end points of the free sides of a band: the boundary chain `reverse c`, `k₁`,
`reverse c'`, `k₂` runs from the end of `c` to its beginning, along `k₁` to the end of `c'`,
back to the beginning of `c'` and along `k₂` to the end of `c`. -/
theorem IsClosedChain.band_endpoints
    (hB : IsClosedChain [reverseArc c, k₁, reverseArc c', k₂]) :
    k₁ 0 = c 0 ∧ k₁ 1 = c' 1 ∧ k₂ 0 = c' 0 ∧ k₂ 1 = c 1 := by
  obtain ⟨_, -, hnext, h3, -⟩ := isClosedChain_iff.1 hB
  have h0 := hnext 0 (by simp)
  have h1 := hnext 1 (by simp)
  have h2 := hnext 2 (by simp)
  simp [reverseArc_apply] at h0 h1 h2 h3
  exact ⟨h0.symm, h1, h2.symm, h3⟩

/-- The free side `k₂` of a band meets the attaching arc `c` only at its end, the end of
`c`. -/
theorem IsClosedChain.band_right_eq_fst
    (hB : IsClosedChain [reverseArc c, k₁, reverseArc c', k₂]) {t u : unitInterval}
    (h : k₂ t = c u) : t = 1 ∧ u = 1 := by
  have h1 : ([reverseArc c, k₁, reverseArc c', k₂][0]) (unitInterval.symm u) =
      ([reverseArc c, k₁, reverseArc c', k₂][3]) t := by
    simp [reverseArc_apply, h]
  obtain ⟨-, -, -, -, hsep⟩ := isClosedChain_iff.1 hB
  rcases hsep 0 3 (by norm_num) (by simp) _ _ h1 with ⟨-, -, h2⟩ | ⟨h3, h4, -, -⟩
  · omega
  · exact ⟨h4, by simpa using congrArg unitInterval.symm h3⟩

/-- The free side `k₂` of a band meets the attaching arc `c'` only at its beginning, the
beginning of `c'`. -/
theorem IsClosedChain.band_right_eq_snd
    (hB : IsClosedChain [reverseArc c, k₁, reverseArc c', k₂]) {t u : unitInterval}
    (h : k₂ t = c' u) : t = 0 ∧ u = 0 := by
  have h1 : ([reverseArc c, k₁, reverseArc c', k₂][2]) (unitInterval.symm u) =
      ([reverseArc c, k₁, reverseArc c', k₂][3]) t := by
    simp [reverseArc_apply, h]
  obtain ⟨-, -, -, -, hsep⟩ := isClosedChain_iff.1 hB
  rcases hsep 2 3 (by norm_num) (by simp) _ _ h1 with ⟨h3, h4, -⟩ | ⟨-, -, h2, -⟩
  · exact ⟨h4, by simpa using congrArg unitInterval.symm h3⟩
  · omega

/-- The free side `k₁` of a band meets the attaching arc `c` only at its beginning, the
beginning of `c`. -/
theorem IsClosedChain.band_left_eq_fst
    (hB : IsClosedChain [reverseArc c, k₁, reverseArc c', k₂]) {t u : unitInterval}
    (h : k₁ t = c u) : t = 0 ∧ u = 0 := by
  have h1 : ([reverseArc c, k₁, reverseArc c', k₂][0]) (unitInterval.symm u) =
      ([reverseArc c, k₁, reverseArc c', k₂][1]) t := by
    simp [reverseArc_apply, h]
  obtain ⟨-, -, -, -, hsep⟩ := isClosedChain_iff.1 hB
  rcases hsep 0 1 (by norm_num) (by simp) _ _ h1 with ⟨h3, h4, -⟩ | ⟨-, -, -, h2⟩
  · exact ⟨h4, by simpa using congrArg unitInterval.symm h3⟩
  · simp at h2

/-- The free side `k₁` of a band meets the attaching arc `c'` only at its end, the end of
`c'`. -/
theorem IsClosedChain.band_left_eq_snd
    (hB : IsClosedChain [reverseArc c, k₁, reverseArc c', k₂]) {t u : unitInterval}
    (h : k₁ t = c' u) : t = 1 ∧ u = 1 := by
  have h1 : ([reverseArc c, k₁, reverseArc c', k₂][1]) t =
      ([reverseArc c, k₁, reverseArc c', k₂][2]) (unitInterval.symm u) := by
    simp [reverseArc_apply, h]
  obtain ⟨-, -, -, -, hsep⟩ := isClosedChain_iff.1 hB
  rcases hsep 1 2 (by norm_num) (by simp) _ _ h1 with ⟨h3, h4, -⟩ | ⟨-, -, h2, -⟩
  · exact ⟨h3, by simpa using congrArg unitInterval.symm h4⟩
  · omega

/-- The two free sides of a band are disjoint. -/
theorem IsClosedChain.band_left_ne_right
    (hB : IsClosedChain [reverseArc c, k₁, reverseArc c', k₂]) (s t : unitInterval) :
    k₁ s ≠ k₂ t := by
  intro h
  have h1 : ([reverseArc c, k₁, reverseArc c', k₂][1]) s =
      ([reverseArc c, k₁, reverseArc c', k₂][3]) t := by
    simpa using h
  obtain ⟨-, -, -, -, hsep⟩ := isClosedChain_iff.1 hB
  rcases hsep 1 3 (by norm_num) (by simp) _ _ h1 with ⟨-, -, h2⟩ | ⟨-, -, h2, -⟩ <;> omega

/-! ### A chain with two distinguished arcs -/

/-- An arc of the first part of the chain `c :: P₁ ++ c' :: P₂` meets `c` only as its
successor: it is the first arc of `P₁` and begins where `c` ends. -/
theorem IsClosedChain.left_eq_head (hA : IsClosedChain (c :: P₁ ++ c' :: P₂)) {i : ℕ}
    (hi : i < P₁.length) {s u : unitInterval} (h : P₁[i] s = c u) : i = 0 ∧ s = 0 ∧ u = 1 := by
  have hlen : (c :: P₁ ++ c' :: P₂).length = P₁.length + P₂.length + 2 := by simp; omega
  have h1 : ((c :: P₁ ++ c' :: P₂)[0]) u = ((c :: P₁ ++ c' :: P₂)[i + 1]'(by omega)) s := by
    rw [getElem_succ_cons_append_left i hi, h]
    rfl
  obtain ⟨-, -, -, -, hsep⟩ := isClosedChain_iff.1 hA
  rcases hsep 0 (i + 1) (by omega) (by omega) _ _ h1 with ⟨h3, h4, h2⟩ | ⟨-, -, -, h2⟩
  · exact ⟨by omega, h4, h3⟩
  · omega

/-- An arc of the first part of the chain `c :: P₁ ++ c' :: P₂` meets `c'` only as its
predecessor: it is the last arc of `P₁` and ends where `c'` begins. -/
theorem IsClosedChain.left_eq_mid (hA : IsClosedChain (c :: P₁ ++ c' :: P₂)) {i : ℕ}
    (hi : i < P₁.length) {s u : unitInterval} (h : P₁[i] s = c' u) :
    i + 1 = P₁.length ∧ s = 1 ∧ u = 0 := by
  have hlen : (c :: P₁ ++ c' :: P₂).length = P₁.length + P₂.length + 2 := by simp; omega
  have h1 : ((c :: P₁ ++ c' :: P₂)[i + 1]'(by omega)) s =
      ((c :: P₁ ++ c' :: P₂)[P₁.length + 1]'(by omega)) u := by
    rw [getElem_succ_cons_append_left i hi, getElem_cons_append_cons_length, h]
  obtain ⟨-, -, -, -, hsep⟩ := isClosedChain_iff.1 hA
  rcases hsep (i + 1) (P₁.length + 1) (by omega) (by omega) _ _ h1 with
    ⟨h3, h4, h2⟩ | ⟨-, -, h2, -⟩
  · exact ⟨by omega, h3, h4⟩
  · omega

/-- An arc of the second part of the chain `c :: P₁ ++ c' :: P₂` meets `c` only as its
predecessor: it is the last arc of `P₂` and ends where `c` begins. -/
theorem IsClosedChain.right_eq_head (hA : IsClosedChain (c :: P₁ ++ c' :: P₂)) {j : ℕ}
    (hj : j < P₂.length) {t u : unitInterval} (h : P₂[j] t = c u) :
    j + 1 = P₂.length ∧ t = 1 ∧ u = 0 := by
  have hlen : (c :: P₁ ++ c' :: P₂).length = P₁.length + P₂.length + 2 := by simp; omega
  have h1 : ((c :: P₁ ++ c' :: P₂)[0]) u =
      ((c :: P₁ ++ c' :: P₂)[P₁.length + 2 + j]'(by omega)) t := by
    rw [getElem_cons_append_cons_right j hj, h]
    rfl
  obtain ⟨-, -, -, -, hsep⟩ := isClosedChain_iff.1 hA
  rcases hsep 0 (P₁.length + 2 + j) (by omega) (by omega) _ _ h1 with
    ⟨-, -, h2⟩ | ⟨h3, h4, -, h2⟩
  · omega
  · exact ⟨by omega, h4, h3⟩

/-- An arc of the second part of the chain `c :: P₁ ++ c' :: P₂` meets `c'` only as its
successor: it is the first arc of `P₂` and begins where `c'` ends. -/
theorem IsClosedChain.right_eq_mid (hA : IsClosedChain (c :: P₁ ++ c' :: P₂)) {j : ℕ}
    (hj : j < P₂.length) {t u : unitInterval} (h : P₂[j] t = c' u) : j = 0 ∧ t = 0 ∧ u = 1 := by
  have hlen : (c :: P₁ ++ c' :: P₂).length = P₁.length + P₂.length + 2 := by simp; omega
  have h1 : ((c :: P₁ ++ c' :: P₂)[P₁.length + 1]'(by omega)) u =
      ((c :: P₁ ++ c' :: P₂)[P₁.length + 2 + j]'(by omega)) t := by
    rw [getElem_cons_append_cons_right j hj, getElem_cons_append_cons_length, h]
  obtain ⟨-, -, -, -, hsep⟩ := isClosedChain_iff.1 hA
  rcases hsep (P₁.length + 1) (P₁.length + 2 + j) (by omega) (by omega) _ _ h1 with
    ⟨h3, h4, h2⟩ | ⟨-, -, h2, -⟩
  · exact ⟨by omega, h4, h3⟩
  · omega

/-- The arcs of the two parts of the chain `c :: P₁ ++ c' :: P₂` are disjoint. -/
theorem IsClosedChain.left_ne_right (hA : IsClosedChain (c :: P₁ ++ c' :: P₂)) {i j : ℕ}
    (hi : i < P₁.length) (hj : j < P₂.length) (s t : unitInterval) : P₁[i] s ≠ P₂[j] t := by
  intro h
  have hlen : (c :: P₁ ++ c' :: P₂).length = P₁.length + P₂.length + 2 := by simp; omega
  have h1 : ((c :: P₁ ++ c' :: P₂)[i + 1]'(by omega)) s =
      ((c :: P₁ ++ c' :: P₂)[P₁.length + 2 + j]'(by omega)) t := by
    rw [getElem_cons_append_cons_right j hj, getElem_succ_cons_append_left i hi, h]
  obtain ⟨-, -, -, -, hsep⟩ := isClosedChain_iff.1 hA
  rcases hsep (i + 1) (P₁.length + 2 + j) (by omega) (by omega) _ _ h1 with
    ⟨-, -, h2⟩ | ⟨-, -, h2, -⟩ <;> omega

/-- Two arcs of the first part of the chain `c :: P₁ ++ c' :: P₂` meet only if they are
consecutive. -/
theorem IsClosedChain.left_eq_left (hA : IsClosedChain (c :: P₁ ++ c' :: P₂)) {i j : ℕ}
    (hj : j < P₁.length) (hij : i < j) {s t : unitInterval}
    (h : (P₁[i]'(hij.trans hj)) s = P₁[j] t) : j = i + 1 ∧ s = 1 ∧ t = 0 := by
  have hlen : (c :: P₁ ++ c' :: P₂).length = P₁.length + P₂.length + 2 := by simp; omega
  have h1 : ((c :: P₁ ++ c' :: P₂)[i + 1]'(by omega)) s =
      ((c :: P₁ ++ c' :: P₂)[j + 1]'(by omega)) t := by
    rw [getElem_succ_cons_append_left j hj, getElem_succ_cons_append_left i (hij.trans hj), h]
  obtain ⟨-, -, -, -, hsep⟩ := isClosedChain_iff.1 hA
  rcases hsep (i + 1) (j + 1) (by omega) (by omega) _ _ h1 with ⟨h3, h4, h2⟩ | ⟨-, -, h2, -⟩
  · exact ⟨by omega, h3, h4⟩
  · omega

/-! ### The two chains left by a band -/

/-- If a band with boundary chain `reverse c`, `k₁`, `reverse c'`, `k₂` is attached to the chain
`c :: P₁ ++ c' :: P₂`, then `P₁` is not empty: otherwise `k₂` would be a loop. -/
theorem IsClosedChain.left_ne_nil_of_band (hA : IsClosedChain (c :: P₁ ++ c' :: P₂))
    (hB : IsClosedChain [reverseArc c, k₁, reverseArc c', k₂]) : P₁ ≠ [] := by
  rintro rfl
  obtain ⟨-, -, h3, h4⟩ := hB.band_endpoints
  obtain ⟨-, -, hnext, -, -⟩ := isClosedChain_iff.1 hA
  have h1 : c 1 = c' 0 := hnext 0 (by simp)
  have h5 : k₂ 0 = k₂ 1 := by rw [h3, h4, h1]
  exact zero_ne_one (hB.injective k₂ (by simp) h5)

/-- If a band with boundary chain `reverse c`, `k₁`, `reverse c'`, `k₂` is attached to the chain
`c :: P₁ ++ c' :: P₂`, then `P₂` is not empty: otherwise `k₁` would be a loop. -/
theorem IsClosedChain.right_ne_nil_of_band (hA : IsClosedChain (c :: P₁ ++ c' :: P₂))
    (hB : IsClosedChain [reverseArc c, k₁, reverseArc c', k₂]) : P₂ ≠ [] := by
  rintro rfl
  obtain ⟨h1, h2, -, -⟩ := hB.band_endpoints
  obtain ⟨_, -, -, h3, -⟩ := isClosedChain_iff.1 hA
  have h4 : (c :: P₁ ++ [c']).length - 1 = P₁.length + 1 := by simp
  simp only [h4, getElem_cons_append_cons_length] at h3
  have h5 : k₁ 0 = k₁ 1 := by
    rw [h1, h2, h3]
    rfl
  exact zero_ne_one (hB.injective k₁ (by simp) h5)

/-- **The chain left on one side of a band.**  If a band with boundary chain `reverse c`, `k₁`,
`reverse c'`, `k₂` is attached to the closed chain `c :: P₁ ++ c' :: P₂`, and an arc of `P₁`
meets the free side `k₂` only on `c` or `c'`, then `P₁` followed by `k₂` is a closed chain. -/
theorem IsClosedChain.append_band (hA : IsClosedChain (c :: P₁ ++ c' :: P₂))
    (hB : IsClosedChain [reverseArc c, k₁, reverseArc c', k₂])
    (hcap : ∀ (i : ℕ) (hi : i < P₁.length) (s t : unitInterval),
      P₁[i] s = k₂ t → P₁[i] s ∈ range c ∪ range c') :
    IsClosedChain (P₁ ++ [k₂]) := by
  have hm : 0 < P₁.length := List.length_pos_iff.2 (hA.left_ne_nil_of_band hB)
  have hlen : (c :: P₁ ++ c' :: P₂).length = P₁.length + P₂.length + 2 := by simp; omega
  have hlen' : (P₁ ++ [k₂]).length = P₁.length + 1 := by simp
  obtain ⟨-, -, hk0, hk1⟩ := hB.band_endpoints
  have e1 : ∀ (i : ℕ) (hi : i < P₁.length), (P₁ ++ [k₂])[i]'(by omega) = P₁[i] :=
    fun i hi => List.getElem_append_left hi
  have e2 : (P₁ ++ [k₂])[P₁.length]'(by omega) = k₂ := by simp
  obtain ⟨-, -, hnextA, -, -⟩ := isClosedChain_iff.1 hA
  refine isClosedChain_iff.2 ⟨by omega, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rcases Nat.lt_or_ge i P₁.length with hi' | hi'
    · rw [e1 i hi']
      exact hA.injective _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.getElem_mem hi')))
    · have hi2 : i = P₁.length := by omega
      subst hi2
      rw [e2]
      exact hB.injective _ (by simp)
  · intro i hi
    rcases Nat.lt_or_ge (i + 1) P₁.length with hi' | hi'
    · rw [e1 i (by omega), e1 (i + 1) hi']
      have h1 := hnextA (i + 1) (by omega)
      rwa [getElem_succ_cons_append_left i (by omega),
        getElem_succ_cons_append_left (i + 1) hi'] at h1
    · have hi2 : i + 1 = P₁.length := by omega
      have h1 := hnextA (i + 1) (by omega)
      rw [getElem_succ_cons_append_left i (by omega)] at h1
      simp only [hi2, getElem_cons_append_cons_length] at h1
      rw [e1 i (by omega), h1]
      simp only [hi2, e2]
      exact hk0.symm
  · have h1 := hnextA 0 (by omega)
    rw [getElem_succ_cons_append_left 0 hm] at h1
    have h2 : (P₁ ++ [k₂]).length - 1 = P₁.length := by omega
    simp only [h2, e2]
    rw [e1 0 hm, ← h1, hk1]
    rfl
  · intro i j hij hj s t hst
    rcases Nat.lt_or_ge j P₁.length with hj' | hj'
    · rw [e1 i (by omega), e1 j hj'] at hst
      obtain ⟨h1, h2, h3⟩ := hA.left_eq_left hj' hij hst
      exact Or.inl ⟨h2, h3, h1⟩
    · have hj2 : j = P₁.length := by omega
      subst hj2
      rw [e1 i hij, e2] at hst
      rcases hcap i hij s t hst with ⟨u, hu⟩ | ⟨u, hu⟩
      · obtain ⟨h1, h2, h3⟩ := hA.left_eq_head hij hu.symm
        subst h3
        have h4 := (hB.band_right_eq_fst (hst.symm.trans hu.symm)).1
        exact Or.inr ⟨h2, h4, h1, by omega⟩
      · obtain ⟨h1, h2, h3⟩ := hA.left_eq_mid hij hu.symm
        have h4 := (hB.band_right_eq_snd (hst.symm.trans hu.symm)).1
        exact Or.inl ⟨h2, h4, by omega⟩

/-- **The two chains left by a band are disjoint.**  If a band with boundary chain `reverse c`,
`k₁`, `reverse c'`, `k₂` is attached to the closed chain `c :: P₁ ++ c' :: P₂`, and the two
chains meet only on `c` and `c'`, then the chain of `P₁` and `k₂` is disjoint from the chain of
`P₂` and `k₁`. -/
theorem IsClosedChain.disjoint_band (hA : IsClosedChain (c :: P₁ ++ c' :: P₂))
    (hB : IsClosedChain [reverseArc c, k₁, reverseArc c', k₂])
    (hcap : ∀ x ∈ ⋃ d ∈ c :: P₁ ++ c' :: P₂, range d,
      x ∈ ⋃ d ∈ [reverseArc c, k₁, reverseArc c', k₂], range d → x ∈ range c ∪ range c') :
    Disjoint (⋃ d ∈ P₁ ++ [k₂], range d) (⋃ d ∈ P₂ ++ [k₁], range d) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  simp only [mem_iUnion, exists_prop] at hx hx'
  obtain ⟨d, hd, s, rfl⟩ := hx
  obtain ⟨d', hd', t, ht⟩ := hx'
  have hmemA : ∀ e ∈ P₁ ++ P₂, ∀ u : unitInterval,
      e u ∈ ⋃ d ∈ c :: P₁ ++ c' :: P₂, range d := by
    intro e he u
    simp only [mem_iUnion, exists_prop]
    refine ⟨e, ?_, u, rfl⟩
    rcases List.mem_append.1 he with he | he
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ he)
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ he))
  have hmemB : ∀ e ∈ [k₁, k₂], ∀ u : unitInterval,
      e u ∈ ⋃ d ∈ [reverseArc c, k₁, reverseArc c', k₂], range d := by
    intro e he u
    simp only [mem_iUnion, exists_prop]
    refine ⟨e, ?_, u, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he ⊢
    tauto
  rcases List.mem_append.1 hd with hd | hd <;> rcases List.mem_append.1 hd' with hd' | hd'
  · -- an arc of `P₁` and an arc of `P₂`
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hd
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hd'
    exact hA.left_ne_right hi hj s t ht.symm
  · -- an arc of `P₁` and `k₁`
    rw [List.mem_singleton] at hd'
    subst hd'
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hd
    have h1 := hcap _ (hmemA _ (List.mem_append_left _ (List.getElem_mem hi)) s)
      (ht ▸ hmemB d' (by simp) t)
    rcases h1 with ⟨u, hu⟩ | ⟨u, hu⟩
    · obtain ⟨-, -, h3⟩ := hA.left_eq_head hi hu.symm
      have h4 := (hB.band_left_eq_fst (ht.trans hu.symm)).2
      rw [h3] at h4
      exact one_ne_zero h4
    · obtain ⟨-, -, h3⟩ := hA.left_eq_mid hi hu.symm
      have h4 := (hB.band_left_eq_snd (ht.trans hu.symm)).2
      rw [h3] at h4
      exact zero_ne_one h4
  · -- `k₂` and an arc of `P₂`
    rw [List.mem_singleton] at hd
    subst hd
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hd'
    have h1 := hcap _ (ht ▸ hmemA _ (List.mem_append_right _ (List.getElem_mem hj)) t)
      (hmemB d (by simp) s)
    rcases h1 with ⟨u, hu⟩ | ⟨u, hu⟩
    · obtain ⟨-, -, h3⟩ := hA.right_eq_head hj (ht.trans hu.symm)
      have h4 := (hB.band_right_eq_fst hu.symm).2
      rw [h3] at h4
      exact zero_ne_one h4
    · obtain ⟨-, -, h3⟩ := hA.right_eq_mid hj (ht.trans hu.symm)
      have h4 := (hB.band_right_eq_snd hu.symm).2
      rw [h3] at h4
      exact one_ne_zero h4
  · -- `k₂` and `k₁`
    rw [List.mem_singleton] at hd hd'
    subst hd hd'
    exact hB.band_left_ne_right t s ht

end Splice

/-! ### The region between two chords -/

section Model

/-- The part of the closed unit disc between the chord from the angle `a₁` to the angle `a₂` and
the chord from the angle `a₃` to the angle `2π`: what is left of the disc when the open caps
over the arcs from `a₁` to `a₂` and from `a₃` to `2π` are removed. -/
def bandRegion (a₁ a₂ a₃ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {v | ‖v‖ ≤ 1 ∧ capFun a₁ a₂ v ≤ 0 ∧ capFun a₃ (2 * Real.pi) v ≤ 0}

/-- The boundary chain of the region between two chords: the arc from `a₁` back to `0`, the
chord from `0` to `a₃`, the arc from `a₃` back to `a₂`, and the chord from `a₂` to `a₁`. -/
def bandChain (a₁ a₂ a₃ : ℝ) : List C(unitInterval, EuclideanSpace ℝ (Fin 2)) :=
  [reverseArc (planeArc 0 a₁), chordArc (anglePoint 0) (anglePoint a₃),
    reverseArc (planeArc a₂ a₃), chordArc (anglePoint a₂) (anglePoint a₁)]

variable {a₁ a₂ a₃ : ℝ}

/-- The point of the unit circle at the angle `0` is the point at the angle `2π`. -/
theorem anglePoint_zero_eq : anglePoint 0 = anglePoint (2 * Real.pi) := by
  rw [← anglePoint_add_two_pi 0, zero_add]

/-- A reversed arc of the unit circle at the parameter `s`. -/
theorem reverseArc_planeArc_apply (θ₀ θ₁ : ℝ) (s : unitInterval) :
    reverseArc (planeArc θ₀ θ₁) s = anglePoint ((s : ℝ) * θ₀ + (1 - (s : ℝ)) * θ₁) := by
  rw [reverseArc_apply, planeArc_apply, unitInterval.coe_symm_eq]
  congr 1
  ring

/-- The function of the first chord is negative at a point of the unit circle whose angle lies
strictly between `a₂` and `a₁ + 2π`; the angle may be given up to `2π`. -/
theorem capFun_fst_neg (h12 : a₁ ≤ a₂) {θ : ℝ}
    (h : (a₂ < θ ∧ θ < a₁ + 2 * Real.pi) ∨ (a₂ < θ + 2 * Real.pi ∧ θ < a₁)) :
    capFun a₁ a₂ (anglePoint θ) < 0 := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact capFun_anglePoint_neg h12 h1 h2
  · rw [← anglePoint_add_two_pi θ]
    exact capFun_anglePoint_neg h12 h1 (by linarith)

/-- The function of the second chord is negative at a point of the unit circle whose angle lies
strictly between `0` and `a₃`. -/
theorem capFun_snd_neg (h3 : a₃ ≤ 2 * Real.pi) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < a₃) :
    capFun a₃ (2 * Real.pi) (anglePoint θ) < 0 := by
  rw [← anglePoint_add_two_pi θ]
  exact capFun_anglePoint_neg h3 (by linarith) (by linarith)

/-- The function of the second chord vanishes at the angle `0`. -/
theorem capFun_snd_zero : capFun a₃ (2 * Real.pi) (anglePoint 0) = 0 := by
  rw [anglePoint_zero_eq, capFun_anglePoint_right]

/-- The function of the first chord is negative on the second chord. -/
theorem capFun_fst_chord_neg (h1 : 0 < a₁) (h12 : a₁ < a₂) (h23 : a₂ < a₃)
    (h3 : a₃ < 2 * Real.pi) (s : unitInterval) :
    capFun a₁ a₂ (chordArc (anglePoint 0) (anglePoint a₃) s) < 0 := by
  have hpi := Real.pi_pos
  have hA : capFun a₁ a₂ (anglePoint 0) < 0 :=
    capFun_fst_neg h12.le (Or.inr ⟨by linarith, h1⟩)
  have hB : capFun a₁ a₂ (anglePoint a₃) < 0 :=
    capFun_fst_neg h12.le (Or.inl ⟨h23, by linarith⟩)
  rw [capFun_chordArc]
  have h0 := s.2.1
  have h1' := s.2.2
  rcases h0.eq_or_lt with h | h
  · rw [← h]
    simpa using hA
  · have := mul_neg_of_pos_of_neg h hB
    have := mul_nonpos_of_nonneg_of_nonpos (by linarith : (0 : ℝ) ≤ 1 - s) hA.le
    linarith

/-- The function of the second chord is not positive on the first chord. -/
theorem capFun_snd_chord_nonpos (h1 : 0 < a₁) (h12 : a₁ < a₂) (h23 : a₂ < a₃)
    (h3 : a₃ < 2 * Real.pi) (s : unitInterval) :
    capFun a₃ (2 * Real.pi) (chordArc (anglePoint a₂) (anglePoint a₁) s) ≤ 0 := by
  have hA : capFun a₃ (2 * Real.pi) (anglePoint a₂) < 0 :=
    capFun_snd_neg h3.le (by linarith) h23
  have hB : capFun a₃ (2 * Real.pi) (anglePoint a₁) < 0 :=
    capFun_snd_neg h3.le h1 (by linarith)
  rw [capFun_chordArc]
  have := mul_nonpos_of_nonneg_of_nonpos s.2.1 hB.le
  have := mul_nonpos_of_nonneg_of_nonpos (by linarith [s.2.2] : (0 : ℝ) ≤ 1 - s) hA.le
  linarith

/-- The function of the first chord vanishes on the first chord. -/
theorem capFun_fst_chord (s : unitInterval) :
    capFun a₁ a₂ (chordArc (anglePoint a₂) (anglePoint a₁) s) = 0 := by
  rw [capFun_chordArc, capFun_anglePoint_left, capFun_anglePoint_right]
  ring

/-- The function of the second chord vanishes on the second chord. -/
theorem capFun_snd_chord (s : unitInterval) :
    capFun a₃ (2 * Real.pi) (chordArc (anglePoint 0) (anglePoint a₃) s) = 0 := by
  rw [capFun_chordArc, capFun_anglePoint_left, capFun_snd_zero]
  ring

/-- **The boundary of the region between two chords is a closed chain.** -/
theorem isClosedChain_bandChain (h1 : 0 < a₁) (h12 : a₁ < a₂) (h23 : a₂ < a₃)
    (h3 : a₃ < 2 * Real.pi) : IsClosedChain (bandChain a₁ a₂ a₃) := by
  have hpi := Real.pi_pos
  have hne03 : anglePoint 0 ≠ anglePoint a₃ := fun h =>
    absurd (anglePoint_injective_of_abs_lt (by rw [abs_lt]; constructor <;> linarith) h)
      (by linarith)
  have hne21 : anglePoint a₂ ≠ anglePoint a₁ := fun h =>
    absurd (anglePoint_injective_of_abs_lt (by rw [abs_lt]; constructor <;> linarith) h)
      (by linarith)
  have hκ₁ := injective_chordArc hne03
  have hκ₂ := injective_chordArc hne21
  refine isClosedChain_four ?_ hκ₁ ?_ hκ₂ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact injective_reverseArc_iff.2
      (injective_planeArc (by linarith) (by rw [abs_lt]; constructor <;> linarith))
  · exact injective_reverseArc_iff.2
      (injective_planeArc (by linarith) (by rw [abs_lt]; constructor <;> linarith))
  · simp [reverseArc_planeArc_apply]
  · simp [reverseArc_planeArc_apply]
  · simp [reverseArc_planeArc_apply]
  · simp [reverseArc_planeArc_apply]
  · -- the first arc and the chord from `0` to `a₃`
    intro s t hst
    rw [reverseArc_planeArc_apply] at hst
    have hs0 := s.2.1
    have hs1 := s.2.2
    have h4 : ¬ (0 < (s : ℝ) * 0 + (1 - (s : ℝ)) * a₁) := by
      intro hpos
      have := capFun_snd_neg h3.le hpos (by nlinarith)
      rw [hst, capFun_snd_chord] at this
      exact lt_irrefl _ this
    have h5 : (s : ℝ) = 1 := by
      by_contra hne
      exact h4 (by nlinarith [lt_of_le_of_ne hs1 hne])
    have h6 : s = 1 := Subtype.ext h5
    subst h6
    refine ⟨rfl, hκ₁ ?_⟩
    rw [← hst]
    simp
  · -- the chord from `0` to `a₃` and the second arc
    intro s t hst
    rw [reverseArc_planeArc_apply] at hst
    have ht0 := t.2.1
    have ht1 := t.2.2
    have h4 : ¬ ((t : ℝ) * a₂ + (1 - (t : ℝ)) * a₃ < a₃) := by
      intro hlt
      have := capFun_snd_neg h3.le (by nlinarith) hlt
      rw [← hst, capFun_snd_chord] at this
      exact lt_irrefl _ this
    have h5 : (t : ℝ) = 0 := by
      by_contra hne
      exact h4 (by nlinarith [lt_of_le_of_ne ht0 (Ne.symm hne)])
    have h6 : t = 0 := Subtype.ext h5
    subst h6
    refine ⟨hκ₁ ?_, rfl⟩
    rw [hst]
    simp
  · -- the second arc and the chord from `a₂` to `a₁`
    intro s t hst
    rw [reverseArc_planeArc_apply] at hst
    have hs0 := s.2.1
    have hs1 := s.2.2
    have h4 : ¬ (a₂ < (s : ℝ) * a₂ + (1 - (s : ℝ)) * a₃) := by
      intro hlt
      have := capFun_fst_neg h12.le (Or.inl ⟨hlt, by nlinarith⟩)
      rw [hst, capFun_fst_chord] at this
      exact lt_irrefl _ this
    have h5 : (s : ℝ) = 1 := by
      by_contra hne
      exact h4 (by nlinarith [lt_of_le_of_ne hs1 hne])
    have h6 : s = 1 := Subtype.ext h5
    subst h6
    refine ⟨rfl, hκ₂ ?_⟩
    rw [← hst]
    simp
  · -- the first arc and the chord from `a₂` to `a₁`
    intro s t hst
    rw [reverseArc_planeArc_apply] at hst
    have hs0 := s.2.1
    have hs1 := s.2.2
    have h4 : ¬ ((s : ℝ) * 0 + (1 - (s : ℝ)) * a₁ < a₁) := by
      intro hlt
      have := capFun_fst_neg h12.le (Or.inr ⟨by nlinarith, hlt⟩)
      rw [hst, capFun_fst_chord] at this
      exact lt_irrefl _ this
    have h5 : (s : ℝ) = 0 := by
      by_contra hne
      exact h4 (by nlinarith [lt_of_le_of_ne hs0 (Ne.symm hne)])
    have h6 : s = 0 := Subtype.ext h5
    subst h6
    refine ⟨rfl, hκ₂ ?_⟩
    rw [← hst]
    simp
  · -- the two arcs
    intro s t hst
    rw [reverseArc_planeArc_apply, reverseArc_planeArc_apply] at hst
    have hs0 := s.2.1
    have hs1 := s.2.2
    have ht0 := t.2.1
    have ht1 := t.2.2
    have h4 := anglePoint_injective_of_abs_lt (by
      rw [abs_lt]
      constructor <;> nlinarith) hst
    nlinarith
  · -- the two chords
    intro s t hst
    have := capFun_fst_chord_neg h1 h12 h23 h3 s
    rw [hst, capFun_fst_chord] at this
    exact lt_irrefl _ this

/-- The points of the unit circle at the angles from `0` to `a₁` and from `a₂` to `a₃` belong to
the region between the two chords. -/
theorem anglePoint_mem_bandRegion (h1 : 0 < a₁) (h12 : a₁ < a₂) (h23 : a₂ < a₃)
    (h3 : a₃ < 2 * Real.pi) {θ : ℝ} (h : (0 ≤ θ ∧ θ ≤ a₁) ∨ (a₂ ≤ θ ∧ θ ≤ a₃)) :
    anglePoint θ ∈ bandRegion a₁ a₂ a₃ := by
  have hpi := Real.pi_pos
  refine ⟨by simp, ?_, ?_⟩
  · rcases h with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · rw [← anglePoint_add_two_pi θ]
      exact capFun_anglePoint_nonpos h12.le (by linarith) (by linarith)
    · exact capFun_anglePoint_nonpos h12.le h4 (by linarith)
  · rw [← anglePoint_add_two_pi θ]
    rcases h with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · exact capFun_anglePoint_nonpos h3.le (by linarith) (by linarith)
    · exact capFun_anglePoint_nonpos h3.le (by linarith) (by linarith)

/-- The region between two chords is convex. -/
theorem convex_bandRegion (a₁ a₂ a₃ : ℝ) : Convex ℝ (bandRegion a₁ a₂ a₃) := by
  have h : bandRegion a₁ a₂ a₃ = closedBall 0 1 ∩
      ({v | capFun a₁ a₂ v ≤ 0} ∩ {v | capFun a₃ (2 * Real.pi) v ≤ 0}) := by
    ext v
    simp [bandRegion]
  rw [h]
  exact (convex_closedBall 0 1).inter
    ((convex_setOf_capFun_nonpos _ _).inter (convex_setOf_capFun_nonpos _ _))

/-- The region between two chords is compact. -/
theorem isCompact_bandRegion (a₁ a₂ a₃ : ℝ) : IsCompact (bandRegion a₁ a₂ a₃) := by
  have h : bandRegion a₁ a₂ a₃ = closedBall 0 1 ∩
      ({v | capFun a₁ a₂ v ≤ 0} ∩ {v | capFun a₃ (2 * Real.pi) v ≤ 0}) := by
    ext v
    simp [bandRegion]
  rw [h]
  exact (isCompact_closedBall 0 1).inter_right
    ((isClosed_le (continuous_capFun _ _) continuous_const).inter
      (isClosed_le (continuous_capFun _ _) continuous_const))

/-- The region between two chords has interior points. -/
theorem interior_bandRegion_nonempty (h1 : 0 < a₁) (h12 : a₁ < a₂) (h23 : a₂ < a₃)
    (h3 : a₃ < 2 * Real.pi) : (interior (bandRegion a₁ a₂ a₃)).Nonempty := by
  have hpi := Real.pi_pos
  set u := anglePoint (a₁ / 2) with hu
  set v := anglePoint ((a₂ + a₃) / 2) with hv
  have hne : u ≠ v := fun h =>
    absurd (anglePoint_injective_of_abs_lt (by rw [abs_lt]; constructor <;> linarith) h)
      (by linarith)
  set W : Set (EuclideanSpace ℝ (Fin 2)) :=
    ball 0 1 ∩ ({w | capFun a₁ a₂ w < 0} ∩ {w | capFun a₃ (2 * Real.pi) w < 0}) with hW
  have hWo : IsOpen W := isOpen_ball.inter
    ((isOpen_lt (continuous_capFun _ _) continuous_const).inter
      (isOpen_lt (continuous_capFun _ _) continuous_const))
  have hWs : W ⊆ bandRegion a₁ a₂ a₃ := by
    rintro w ⟨hw1, hw2, hw3⟩
    exact ⟨(mem_ball_zero_iff.1 hw1).le, le_of_lt hw2, le_of_lt hw3⟩
  refine ⟨(1 - (1 / 2 : ℝ)) • u + (1 / 2 : ℝ) • v, interior_maximal hWs hWo ⟨?_, ?_, ?_⟩⟩
  · refine openSegment_subset_ball_of_ne (x := u) (y := v) ?_ ?_ hne
      ⟨1 - 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    · simp [hu]
    · simp [hv]
  · show capFun a₁ a₂ _ < 0
    rw [capFun_segment]
    have hA : capFun a₁ a₂ u < 0 := capFun_fst_neg h12.le (Or.inr ⟨by linarith, by linarith⟩)
    have hB : capFun a₁ a₂ v < 0 := capFun_fst_neg h12.le (Or.inl ⟨by linarith, by linarith⟩)
    linarith
  · show capFun a₃ (2 * Real.pi) _ < 0
    rw [capFun_segment]
    have hA : capFun a₃ (2 * Real.pi) u < 0 := capFun_snd_neg h3.le (by linarith) (by linarith)
    have hB : capFun a₃ (2 * Real.pi) v < 0 := capFun_snd_neg h3.le (by linarith) (by linarith)
    linarith

/-- **The region between two chords is a marked disc**, with the arcs and chords of its boundary
as chain. -/
theorem isMarked_bandRegion (h1 : 0 < a₁) (h12 : a₁ < a₂) (h23 : a₂ < a₃)
    (h3 : a₃ < 2 * Real.pi) : IsMarked (bandRegion a₁ a₂ a₃) (bandChain a₁ a₂ a₃) 0 0 := by
  have hpi := Real.pi_pos
  have hsub : ∀ d ∈ bandChain a₁ a₂ a₃, ∀ s : unitInterval,
      d s ∈ bandRegion a₁ a₂ a₃ ∧ (‖d s‖ = 1 ∨ capFun a₁ a₂ (d s) = 0 ∨
        capFun a₃ (2 * Real.pi) (d s) = 0) := by
    intro d hd s
    have hs0 := s.2.1
    have hs1 := s.2.2
    simp only [bandChain, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · rw [reverseArc_planeArc_apply]
      exact ⟨anglePoint_mem_bandRegion h1 h12 h23 h3 (Or.inl ⟨by nlinarith, by nlinarith⟩),
        Or.inl (norm_anglePoint _)⟩
    · exact ⟨⟨norm_chordArc_le (by simp) (by simp) s,
        (capFun_fst_chord_neg h1 h12 h23 h3 s).le, (capFun_snd_chord s).le⟩,
        Or.inr (Or.inr (capFun_snd_chord s))⟩
    · rw [reverseArc_planeArc_apply]
      exact ⟨anglePoint_mem_bandRegion h1 h12 h23 h3 (Or.inr ⟨by nlinarith, by nlinarith⟩),
        Or.inl (norm_anglePoint _)⟩
    · exact ⟨⟨norm_chordArc_le (by simp) (by simp) s, (capFun_fst_chord s).le,
        capFun_snd_chord_nonpos h1 h12 h23 h3 s⟩, Or.inr (Or.inl (capFun_fst_chord s))⟩
  refine ⟨isOfType_of_convex (convex_bandRegion _ _ _) (isCompact_bandRegion _ _ _)
    (interior_bandRegion_nonempty h1 h12 h23 h3), isClosedChain_bandChain h1 h12 h23 h3,
    fun d hd => ?_, fun a ha => ?_⟩
  · rintro _ ⟨s, rfl⟩
    exact (hsub d hd s).1
  · simp only [mem_iUnion, exists_prop] at ha
    obtain ⟨d, hd, s, hs⟩ := ha
    refine not_isPlanarAt_of_mem_closure_compl a.2 (isPlanarAt_euclideanSpace _) ?_
    rw [← hs]
    rcases (hsub d hd s).2 with h | h | h
    · refine closure_mono ?_ (mem_closure_compl_closedBall h)
      intro w hw hw'
      exact hw (mem_closedBall_zero_iff.2 hw'.1)
    · refine closure_mono ?_ (mem_closure_setOf_capFun_pos h.ge)
      intro w hw hw'
      exact absurd hw'.2.1 (not_le.2 hw)
    · refine closure_mono ?_ (mem_closure_setOf_capFun_pos h.ge)
      intro w hw hw'
      exact absurd hw'.2.2 (not_le.2 hw)

/-- The region between two chords meets the unit circle in the two arcs of its boundary. -/
theorem mem_range_planeArc_of_mem_bandRegion (h1 : 0 < a₁) (h12 : a₁ < a₂) (h23 : a₂ < a₃)
    (h3 : a₃ < 2 * Real.pi) {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ bandRegion a₁ a₂ a₃)
    (hn : ‖v‖ = 1) : v ∈ range (planeArc 0 a₁) ∪ range (planeArc a₂ a₃) := by
  have hpi := Real.pi_pos
  obtain ⟨θ, ⟨h0, h2⟩, rfl⟩ := exists_anglePoint_eq hn
  obtain ⟨-, hF1, hF2⟩ := hv
  rcases le_or_gt θ a₁ with h4 | h4
  · exact Or.inl (anglePoint_mem_range_planeArc h1 h0 h4)
  · rcases lt_or_ge θ a₂ with h5 | h5
    · exact absurd hF1 (not_le.2 (capFun_anglePoint_pos (by linarith) h4 h5))
    · rcases le_or_gt θ a₃ with h6 | h6
      · exact Or.inr (anglePoint_mem_range_planeArc h23 h5 h6)
      · exact absurd hF2 (not_le.2 (capFun_anglePoint_pos (by linarith) h6 h2))

/-- The closed caps over the arcs from `a₁` to `a₂` and from `a₃` to `2π` are disjoint. -/
theorem disjoint_closure_openCap (h1 : 0 < a₁) (h12 : a₁ < a₂) (h23 : a₂ < a₃)
    (h3 : a₃ < 2 * Real.pi) :
    Disjoint (closure (openCap a₁ a₂)) (closure (openCap a₃ (2 * Real.pi))) := by
  have hpi := Real.pi_pos
  rw [Set.disjoint_left]
  intro v hv hv'
  obtain ⟨hn, hF1⟩ := closure_openCap_subset _ _ hv
  obtain ⟨-, hF2⟩ := closure_openCap_subset _ _ hv'
  -- the chord from `0` to `a₂` separates the two caps
  have e1 := sin_mul_capFun 0 a₁ a₂ v
  have e2 := sin_mul_capFun a₂ a₃ (2 * Real.pi) v
  have e3 : capFun a₂ (2 * Real.pi) v = -capFun 0 a₂ v := by
    have := capFun_add_two_pi 0 a₂ v
    rwa [zero_add] at this
  have s1 : 0 < Real.sin ((a₂ - a₁) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have s2 : 0 < Real.sin ((a₂ - 0) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have s3 : 0 < Real.sin ((a₁ - 0) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have s4 : 0 < Real.sin ((2 * Real.pi - a₃) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have s5 : 0 < Real.sin ((2 * Real.pi - a₂) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have s6 : 0 < Real.sin ((a₃ - a₂) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have t1 : 0 ≤ 1 - (v 0 * Real.cos a₂ + v 1 * Real.sin a₂) := by
    linarith [mul_cos_add_mul_sin_le_one hn a₂]
  have t2 : 0 ≤ 1 - (v 0 * Real.cos (2 * Real.pi) + v 1 * Real.sin (2 * Real.pi)) := by
    linarith [mul_cos_add_mul_sin_le_one hn (2 * Real.pi)]
  rw [e3] at e2
  have g1 : 0 ≤ Real.sin ((a₂ - a₁) / 2) * capFun 0 a₂ v := by
    rw [e1]
    positivity
  have g2 : 0 ≤ Real.sin ((2 * Real.pi - a₃) / 2) * -capFun 0 a₂ v := by
    rw [e2]
    positivity
  have g3 : capFun 0 a₂ v = 0 := by
    have g1' : 0 ≤ capFun 0 a₂ v := by
      by_contra hneg
      nlinarith
    have g2' : 0 ≤ -capFun 0 a₂ v := by
      by_contra hneg
      nlinarith
    linarith
  rw [g3, mul_zero] at e1
  rw [g3, neg_zero, mul_zero] at e2
  have u1 : 1 - (v 0 * Real.cos a₂ + v 1 * Real.sin a₂) = 0 := by
    have := mul_nonneg s2.le hF1
    have := mul_nonneg s3.le t1
    have h : Real.sin ((a₁ - 0) / 2) * (1 - (v 0 * Real.cos a₂ + v 1 * Real.sin a₂)) = 0 := by
      linarith
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h s3.ne'
    · exact h
  have u2 : 1 - (v 0 * Real.cos (2 * Real.pi) + v 1 * Real.sin (2 * Real.pi)) = 0 := by
    have := mul_nonneg s5.le hF2
    have := mul_nonneg s6.le t2
    have h : Real.sin ((a₃ - a₂) / 2) *
        (1 - (v 0 * Real.cos (2 * Real.pi) + v 1 * Real.sin (2 * Real.pi))) = 0 := by
      linarith
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h s6.ne'
    · exact h
  have w1 : v = anglePoint a₂ := eq_anglePoint_of_mul_cos_add_mul_sin_eq_one hn (by linarith)
  have w2 : v = anglePoint (2 * Real.pi) :=
    eq_anglePoint_of_mul_cos_add_mul_sin_eq_one hn (by linarith)
  have := anglePoint_injective_of_abs_lt (by rw [abs_lt]; constructor <;> linarith)
    (w1.symm.trans w2)
  linarith

end Model

/-! ### The gluing -/

section Gluing

/-- **One side of a band attached along two arcs of one boundary circle.**  Let `A` be a marked
piece with chain `c :: P₁ ++ c' :: P₂` and `B` a marked disc with chain `reverse c`, `k₁`,
`reverse c'`, `k₂`, in a Hausdorff space, meeting exactly in the arcs `c` and `c'`.  Then
`A ∪ B` is a marked piece of type `(g, n + 2, 0)` with the chain `P₁ ++ [k₂]`. -/
theorem IsMarked.union_band_left [T2Space X] {A B : Set X} {c c' k₁ k₂ : C(unitInterval, X)}
    {P₁ P₂ : List C(unitInterval, X)} {g n : ℕ} (hA : IsMarked A (c :: P₁ ++ c' :: P₂) g n)
    (hB : IsMarked B [reverseArc c, k₁, reverseArc c', k₂] 0 0)
    (hAB : A ∩ B = range c ∪ range c') :
    IsMarked (A ∪ B) (P₁ ++ [k₂]) g (n + 1) := by
  classical
  have hpi := Real.pi_pos
  have hm : 0 < P₁.length :=
    List.length_pos_iff.2 (hA.isClosedChain.left_ne_nil_of_band hB.isClosedChain)
  have hq : 0 < P₂.length :=
    List.length_pos_iff.2 (hA.isClosedChain.right_ne_nil_of_band hB.isClosedChain)
  have hlen : (c :: P₁ ++ c' :: P₂).length = P₁.length + P₂.length + 2 := by simp; omega
  -- the arcs `c` and `c'` lie in both pieces
  have hcA : ∀ s, c s ∈ A := fun s => hA.subset c (by simp) (mem_range_self s)
  have hc'A : ∀ s, c' s ∈ A := fun s => hA.subset c' (by simp) (mem_range_self s)
  have hcB : ∀ s, c s ∈ B := fun s =>
    (hAB ▸ Or.inl (mem_range_self s) : c s ∈ A ∩ B).2
  have hc'B : ∀ s, c' s ∈ B := fun s =>
    (hAB ▸ Or.inr (mem_range_self s) : c' s ∈ A ∩ B).2
  have hk₂B : ∀ s, k₂ s ∈ B := fun s => hB.subset k₂ (by simp) (mem_range_self s)
  have hP₁A : ∀ (i : ℕ) (hi : i < P₁.length) (s : unitInterval), P₁[i] s ∈ A := fun i hi s =>
    hA.subset _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.getElem_mem hi)))
      (mem_range_self s)
  -- the normal form of `A`
  obtain ⟨D, H, hD, hDd, hH⟩ := hA.exists_homeomorph_compl_discs
  have hDd1 : Pairwise (fun i j => Disjoint (D i '' closedBall 0 1) (D j '' closedBall 0 1)) :=
    fun i j hij => (hDd hij).mono (image_mono (closedBall_subset_closedBall (by norm_num)))
      (image_mono (closedBall_subset_closedBall (by norm_num)))
  -- the angles
  set r : ℝ := ((c :: P₁ ++ c' :: P₂).length : ℝ) with hr
  have hr' : r = (P₁.length : ℝ) + (P₂.length : ℝ) + 2 := by
    rw [hr, hlen]
    push_cast
    ring
  have hm' : (1 : ℝ) ≤ (P₁.length : ℝ) := by exact_mod_cast hm
  have hq' : (1 : ℝ) ≤ (P₂.length : ℝ) := by exact_mod_cast hq
  have hr0 : 0 < r := by rw [hr']; positivity
  have hang : ∀ x y : ℝ, x ≤ y → 2 * Real.pi * x / r ≤ 2 * Real.pi * y / r := fun x y hxy =>
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hxy (by positivity)) hr0.le
  have hang' : ∀ x y : ℝ, x < y → 2 * Real.pi * x / r < 2 * Real.pi * y / r := fun x y hxy =>
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hxy (by positivity)) hr0
  set a₁ : ℝ := 2 * Real.pi * 1 / r with ha₁
  set a₂ : ℝ := 2 * Real.pi * ((P₁.length : ℝ) + 1) / r with ha₂
  set a₃ : ℝ := 2 * Real.pi * ((P₁.length : ℝ) + 2) / r with ha₃
  have h2π : 2 * Real.pi * r / r = 2 * Real.pi := mul_div_cancel_right₀ _ hr0.ne'
  have h1 : 0 < a₁ := by
    rw [ha₁]
    positivity
  have h12 : a₁ < a₂ := hang' _ _ (by linarith)
  have h23 : a₂ < a₃ := hang' _ _ (by linarith)
  have h3 : a₃ < 2 * Real.pi := by
    rw [← h2π]
    exact hang' _ _ (by rw [hr']; linarith)
  -- the arcs of `A` in the normal form
  have keyH : ∀ (i : ℕ) (hi : i < (c :: P₁ ++ c' :: P₂).length) (s : unitInterval) (x : X)
      (hx : x ∈ A), x = (c :: P₁ ++ c' :: P₂)[i] s →
      (H ⟨x, hx⟩ : standard g) = D 0 (anglePoint (2 * Real.pi * ((i : ℝ) + s) / r)) := by
    rintro i hi s x hx rfl
    exact hH i hi s hx
  have hHc : ∀ s, (H ⟨c s, hcA s⟩ : standard g) = D 0 (planeArc 0 a₁ s) := by
    intro s
    rw [keyH 0 (by simp) s (c s) (hcA s) rfl, planeArc_apply]
    congr 2
    rw [ha₁]
    push_cast
    ring
  have hHc' : ∀ s, (H ⟨c' s, hc'A s⟩ : standard g) = D 0 (planeArc a₂ a₃ s) := by
    intro s
    rw [keyH (P₁.length + 1) (by simp) s (c' s) (hc'A s)
      (by rw [getElem_cons_append_cons_length]), planeArc_apply]
    congr 2
    rw [ha₂, ha₃]
    push_cast
    ring
  have hHP : ∀ (i : ℕ) (hi : i < P₁.length) (s : unitInterval), ∃ θ, a₁ ≤ θ ∧ θ ≤ a₂ ∧
      (H ⟨P₁[i] s, hP₁A i hi s⟩ : standard g) = D 0 (anglePoint θ) := by
    intro i hi s
    refine ⟨2 * Real.pi * (((i + 1 : ℕ) : ℝ) + s) / r, ?_, ?_, ?_⟩
    · refine hang _ _ ?_
      push_cast
      linarith [s.2.1, (Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    · refine hang _ _ ?_
      have : ((i + 1 : ℕ) : ℝ) ≤ (P₁.length : ℝ) := by exact_mod_cast hi
      linarith [s.2.2]
    · exact keyH (i + 1) (by simp; omega) s _ _ (by rw [getElem_succ_cons_append_left i hi])
  -- the band in the plane model
  have hZ := isMarked_bandRegion h1 h12 h23 h3
  obtain ⟨ψ, hψ⟩ := hB.exists_homeomorph_disc hZ rfl
  have keyψ : ∀ (i : ℕ) (hi : i < 4) (s : unitInterval) (x : X) (hx : x ∈ B),
      x = [reverseArc c, k₁, reverseArc c', k₂][i] s →
      (ψ ⟨x, hx⟩ : EuclideanSpace ℝ (Fin 2)) = (bandChain a₁ a₂ a₃)[i] s := by
    rintro i hi s x hx rfl
    exact hψ i hi s hx
  have hψc : ∀ s, (ψ ⟨c s, hcB s⟩ : EuclideanSpace ℝ (Fin 2)) = planeArc 0 a₁ s := by
    intro s
    rw [keyψ 0 (by norm_num) (unitInterval.symm s) (c s) (hcB s) (by simp [reverseArc_apply])]
    simp [bandChain, reverseArc_apply]
  have hψc' : ∀ s, (ψ ⟨c' s, hc'B s⟩ : EuclideanSpace ℝ (Fin 2)) = planeArc a₂ a₃ s := by
    intro s
    rw [keyψ 2 (by norm_num) (unitInterval.symm s) (c' s) (hc'B s) (by simp [reverseArc_apply])]
    simp [bandChain, reverseArc_apply]
  have hψk₂ : ∀ s, (ψ ⟨k₂ s, hk₂B s⟩ : EuclideanSpace ℝ (Fin 2)) =
      chordArc (anglePoint a₂) (anglePoint a₁) s := by
    intro s
    rw [keyψ 3 (by norm_num) s (k₂ s) (hk₂B s) (by simp)]
    simp [bandChain]
  -- the two maps as maps of the whole space
  let Hx : X → standard g := fun x => if h : x ∈ A then (H ⟨x, h⟩ : standard g) else D 0 0
  let ψx : X → EuclideanSpace ℝ (Fin 2) := fun x =>
    if h : x ∈ B then (ψ ⟨x, h⟩ : EuclideanSpace ℝ (Fin 2)) else 0
  have hHx : ∀ (x : X) (h : x ∈ A), Hx x = (H ⟨x, h⟩ : standard g) := fun x h => dif_pos h
  have hψx : ∀ (x : X) (h : x ∈ B), ψx x = (ψ ⟨x, h⟩ : EuclideanSpace ℝ (Fin 2)) :=
    fun x h => dif_pos h
  have hHxc : ContinuousOn Hx A := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : A.domRestrict Hx = fun a : ↥A => (H a : standard g) := funext fun a => hHx a a.2
    rw [this]
    exact continuous_subtype_val.comp H.continuous
  have hψxc : ContinuousOn ψx B := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : B.domRestrict ψx = fun a : ↥B => (ψ a : EuclideanSpace ℝ (Fin 2)) :=
      funext fun a => hψx a a.2
    rw [this]
    exact continuous_subtype_val.comp ψ.continuous
  have hHxK : ∀ x ∈ A, Hx x ∈ (⋃ j, D j '' ball 0 1)ᶜ := fun x h => by
    rw [hHx x h]
    exact (H ⟨x, h⟩).2
  have hψxZ : ∀ x ∈ B, ψx x ∈ bandRegion a₁ a₂ a₃ := fun x h => by
    rw [hψx x h]
    exact (ψ ⟨x, h⟩).2
  have hHxinj : ∀ x ∈ A, ∀ x' ∈ A, Hx x = Hx x' → x = x' := by
    intro x hx x' hx' h
    rw [hHx x hx, hHx x' hx'] at h
    exact congrArg Subtype.val (H.injective (Subtype.ext h))
  have hψxinj : ∀ x ∈ B, ∀ x' ∈ B, ψx x = ψx x' → x = x' := by
    intro x hx x' hx' h
    rw [hψx x hx, hψx x' hx'] at h
    exact congrArg Subtype.val (ψ.injective (Subtype.ext h))
  -- the glued map
  let G : X → standard g := fun x => if x ∈ A then Hx x else D 0 (ψx x)
  have hGA : ∀ x ∈ A, G x = Hx x := fun x h => if_pos h
  have hGB : ∀ x ∈ B, G x = D 0 (ψx x) := by
    intro x hxB
    by_cases hxA : x ∈ A
    · rw [hGA x hxA]
      have hx : x ∈ range c ∪ range c' := hAB ▸ (⟨hxA, hxB⟩ : x ∈ A ∩ B)
      rcases hx with ⟨s, rfl⟩ | ⟨s, rfl⟩
      · rw [hHx _ (hcA s), hψx _ (hcB s), hHc, hψc]
      · rw [hHx _ (hc'A s), hψx _ (hc'B s), hHc', hψc']
    · exact if_neg hxA
  have hGc : ContinuousOn G (A ∪ B) :=
    (hHxc.congr hGA).union_of_isClosed (((hD 0).continuous.comp_continuousOn hψxc).congr hGB)
      hA.isCompact.isClosed hB.isCompact.isClosed
  -- the two holes left by the band
  let U : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) := ![openCap a₁ a₂, openCap a₃ (2 * Real.pi)]
  have hUmem : ∀ z : EuclideanSpace ℝ (Fin 2),
      z ∈ ⋃ i, U i ↔ z ∈ openCap a₁ a₂ ∨ z ∈ openCap a₃ (2 * Real.pi) := by
    intro z
    simp only [mem_iUnion, Fin.exists_fin_two]
    rfl
  have hUd : Pairwise (fun i j => Disjoint (closure (U i)) (closure (U j))) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact disjoint_closure_openCap h1 h12 h23 h3
    · exact (disjoint_closure_openCap h1 h12 h23 h3).symm
    · exact absurd rfl hij
  have hne : (openCap a₁ a₂).Nonempty := openCap_nonempty h12 (by linarith)
  have hT := isOfType_compl_convex_holes D hD hDd1 U
    (fun i => by fin_cases i <;> exact isOpen_openCap _ _)
    (fun i => by fin_cases i <;> exact convex_openCap _ _)
    (fun i => by
      fin_cases i
      · exact hne
      · exact openCap_nonempty h3 (by linarith))
    (fun i => by fin_cases i <;> exact closure_openCap_subset_closedBall _ _) hUd
  -- the image of the glued map
  have hKT : ∀ y ∈ (⋃ j, D j '' ball 0 1)ᶜ,
      y ∈ ((⋃ j : Fin n, D j.succ '' ball 0 1) ∪ D 0 '' ⋃ i, U i)ᶜ := by
    intro y hy hy'
    apply hy
    rcases hy' with hy' | ⟨z, hz, rfl⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hy'
      exact mem_iUnion.2 ⟨j.succ, hj⟩
    · refine mem_iUnion.2 ⟨0, z, ?_, rfl⟩
      rcases (hUmem z).1 hz with h | h <;> exact h.1
  have hZT : ∀ z ∈ bandRegion a₁ a₂ a₃,
      D 0 z ∈ ((⋃ j : Fin n, D j.succ '' ball 0 1) ∪ D 0 '' ⋃ i, U i)ᶜ := by
    rintro z ⟨hz1, hz2, hz3⟩ hy
    rcases hy with hy | ⟨z', hz', he⟩
    · obtain ⟨j, w, hw, he⟩ := mem_iUnion.1 hy
      exact Set.disjoint_left.1 (hDd1 (Fin.succ_ne_zero j).symm)
        ⟨z, mem_closedBall_zero_iff.2 hz1, rfl⟩ ⟨w, ball_subset_closedBall hw, he⟩
    · have := (hD 0).injective he
      subst this
      rcases (hUmem z').1 hz' with h | h
      · exact absurd h.2 (not_lt.2 hz2)
      · exact absurd h.2 (not_lt.2 hz3)
  have hTsub : ∀ y ∈ ((⋃ j : Fin n, D j.succ '' ball 0 1) ∪ D 0 '' ⋃ i, U i)ᶜ,
      y ∈ (⋃ j, D j '' ball 0 1)ᶜ ∨ ∃ z ∈ bandRegion a₁ a₂ a₃, D 0 z = y := by
    intro y hy
    by_cases hyK : y ∈ ⋃ j, D j '' ball 0 1
    · right
      obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.1 hyK
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · refine ⟨z, ⟨(mem_ball_zero_iff.1 hz).le, ?_, ?_⟩, rfl⟩
        · by_contra hcon
          exact hy (Or.inr ⟨z, (hUmem z).2 (Or.inl ⟨hz, not_le.1 hcon⟩), rfl⟩)
        · by_contra hcon
          exact hy (Or.inr ⟨z, (hUmem z).2 (Or.inr ⟨hz, not_le.1 hcon⟩), rfl⟩)
      · exact (hy (Or.inl (mem_iUnion.2 ⟨j', z, hz, rfl⟩))).elim
    · exact Or.inl hyK
  have hmaps : ∀ x ∈ A ∪ B, G x ∈ ((⋃ j : Fin n, D j.succ '' ball 0 1) ∪ D 0 '' ⋃ i, U i)ᶜ := by
    rintro x (hx | hx)
    · rw [hGA x hx]
      exact hKT _ (hHxK x hx)
    · rw [hGB x hx]
      exact hZT _ (hψxZ x hx)
  -- a point of the band mapped outside the open disc lies on `c` or `c'`
  have hkey : ∀ x ∈ B, G x ∈ (⋃ j, D j '' ball 0 1)ᶜ → x ∈ A := by
    intro x hx hGx
    rw [hGB x hx] at hGx
    have hz := hψxZ x hx
    have hn : ‖ψx x‖ = 1 :=
      le_antisymm hz.1 (not_lt.1 fun hlt =>
        hGx (mem_iUnion.2 ⟨0, ψx x, mem_ball_zero_iff.2 hlt, rfl⟩))
    rcases mem_range_planeArc_of_mem_bandRegion h1 h12 h23 h3 hz hn with ⟨s, hs⟩ | ⟨s, hs⟩
    · have : x = c s := hψxinj x hx (c s) (hcB s) (by rw [hψx _ (hcB s), hψc, hs])
      rw [this]
      exact hcA s
    · have : x = c' s := hψxinj x hx (c' s) (hc'B s) (by rw [hψx _ (hc'B s), hψc', hs])
      rw [this]
      exact hc'A s
  have hinj : InjOn G (A ∪ B) := by
    have injA : ∀ x ∈ A, ∀ x' ∈ A, G x = G x' → x = x' := fun x hx x' hx' h =>
      hHxinj x hx x' hx' (by rw [← hGA x hx, ← hGA x' hx', h])
    have injB : ∀ x ∈ B, ∀ x' ∈ B, G x = G x' → x = x' := fun x hx x' hx' h =>
      hψxinj x hx x' hx' ((hD 0).injective (by rw [← hGB x hx, ← hGB x' hx', h]))
    have hGK : ∀ x ∈ A, G x ∈ (⋃ j, D j '' ball 0 1)ᶜ := fun x hx => by
      rw [hGA x hx]
      exact hHxK x hx
    rintro x (hx | hx) x' (hx' | hx') h
    · exact injA x hx x' hx' h
    · exact injA x hx x' (hkey x' hx' (h ▸ hGK x hx)) h
    · exact injA x (hkey x hx (h ▸ hGK x' hx')) x' hx' h
    · exact injB x hx x' hx' h
  have hsurj : ∀ y ∈ ((⋃ j : Fin n, D j.succ '' ball 0 1) ∪ D 0 '' ⋃ i, U i)ᶜ,
      ∃ x ∈ A ∪ B, G x = y := by
    intro y hy
    rcases hTsub y hy with hyK | ⟨z, hz, rfl⟩
    · refine ⟨(H.symm ⟨y, hyK⟩ : X), Or.inl (H.symm ⟨y, hyK⟩).2, ?_⟩
      rw [hGA _ (H.symm ⟨y, hyK⟩).2, hHx _ (H.symm ⟨y, hyK⟩).2]
      simp
    · refine ⟨(ψ.symm ⟨z, hz⟩ : X), Or.inr (ψ.symm ⟨z, hz⟩).2, ?_⟩
      rw [hGB _ (ψ.symm ⟨z, hz⟩).2, hψx _ (ψ.symm ⟨z, hz⟩).2]
      simp
  -- the homeomorphism
  let f : ↥(A ∪ B) → ↥((⋃ j : Fin n, D j.succ '' ball 0 1) ∪ D 0 '' ⋃ i, U i)ᶜ :=
    fun x => ⟨G x, hmaps x x.2⟩
  have hf : Continuous f := (continuousOn_iff_continuous_domRestrict.1 hGc).subtype_mk _
  have hfb : Bijective f := by
    constructor
    · intro x x' h
      exact Subtype.ext (hinj x.2 x'.2 (congrArg Subtype.val h))
    · rintro ⟨y, hy⟩
      obtain ⟨x, hx, rfl⟩ := hsurj y hy
      exact ⟨⟨x, hx⟩, rfl⟩
  have : CompactSpace ↥(A ∪ B) :=
    isCompact_iff_compactSpace.1 (hA.isCompact.union hB.isCompact)
  let e : ↥(A ∪ B) ≃ₜ ↥((⋃ j : Fin n, D j.succ '' ball 0 1) ∪ D 0 '' ⋃ i, U i)ᶜ :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfb) hf
  have he : ∀ a : ↥(A ∪ B), (e a : standard g) = G a := fun a => rfl
  -- the points mapped to the frontier of the first hole are not planar
  have hfr : ∀ (a : ↥(A ∪ B)) (v : EuclideanSpace ℝ (Fin 2)), G a = D 0 v →
      v ∈ frontier (openCap a₁ a₂) → ¬ IsPlanarAt a := by
    intro a v hv hvf
    rw [← isPlanarAt_homeomorph_iff e]
    refine (hT.2 (e a)).2 (Or.inr ⟨v, mem_iUnion.2 ⟨0, hvf⟩, ?_⟩)
    rw [he, hv]
  refine ⟨hT.1.of_homeomorph e.symm, hA.isClosedChain.append_band hB.isClosedChain ?_, ?_, ?_⟩
  · intro i hi s t hst
    exact hAB ▸ (⟨hP₁A i hi s, hst ▸ hk₂B t⟩ : P₁[i] s ∈ A ∩ B)
  · intro d hd
    rcases List.mem_append.1 hd with hd | hd
    · exact (hA.subset d (List.mem_cons_of_mem _ (List.mem_append_left _ hd))).trans
        subset_union_left
    · rw [List.mem_singleton.1 hd]
      exact (hB.subset k₂ (by simp)).trans subset_union_right
  · intro a ha
    simp only [mem_iUnion, exists_prop] at ha
    obtain ⟨d, hd, s, hs⟩ := ha
    rcases List.mem_append.1 hd with hd | hd
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
      obtain ⟨θ, hθ1, hθ2, hθ⟩ := hHP i hi s
      refine hfr a (anglePoint θ) ?_ (mem_frontier_openCap hne (by simp)
        (capFun_anglePoint_nonneg (by linarith) hθ1 hθ2) (Or.inl (norm_anglePoint θ)))
      rw [← hs, hGA _ (hP₁A i hi s), hHx _ (hP₁A i hi s), hθ]
    · rw [List.mem_singleton.1 hd] at hs
      refine hfr a (chordArc (anglePoint a₂) (anglePoint a₁) s) ?_ (mem_frontier_openCap hne
        (norm_chordArc_le (by simp) (by simp) s) (capFun_fst_chord s).ge
        (Or.inr (capFun_fst_chord s)))
      rw [← hs, hGB _ (hk₂B s), hψx _ (hk₂B s), hψk₂]

/-- **Attaching a band along two arcs of one boundary circle.**  Let `A` be a marked piece of
type `(g, n + 1, 0)` with chain `c :: P₁ ++ c' :: P₂` and `B` a marked disc with chain
`reverse c`, `k₁`, `reverse c'`, `k₂`, in a Hausdorff space, meeting exactly in the arcs `c` and
`c'`.  Then `A ∪ B` is a marked piece of type `(g, n + 2, 0)` for each of the two chains
`P₁ ++ [k₂]` and `P₂ ++ [k₁]`, and these two boundary circles are disjoint. -/
theorem IsMarked.union_band [T2Space X] {A B : Set X} {c c' k₁ k₂ : C(unitInterval, X)}
    {P₁ P₂ : List C(unitInterval, X)} {g n : ℕ} (hA : IsMarked A (c :: P₁ ++ c' :: P₂) g n)
    (hB : IsMarked B [reverseArc c, k₁, reverseArc c', k₂] 0 0)
    (hAB : A ∩ B = range c ∪ range c') :
    IsMarked (A ∪ B) (P₁ ++ [k₂]) g (n + 1) ∧ IsMarked (A ∪ B) (P₂ ++ [k₁]) g (n + 1) ∧
      Disjoint (⋃ d ∈ P₁ ++ [k₂], range d) (⋃ d ∈ P₂ ++ [k₁], range d) := by
  refine ⟨hA.union_band_left hB hAB, ?_, hA.isClosedChain.disjoint_band hB.isClosedChain ?_⟩
  · have hrot : (c :: P₁ ++ c' :: P₂).rotate (P₁.length + 1) = c' :: P₂ ++ c :: P₁ :=
      List.rotate_append_length_eq (c :: P₁) (c' :: P₂)
    have hA' : IsMarked A (c' :: P₂ ++ c :: P₁) g n := hrot ▸ hA.rotate (P₁.length + 1)
    have hB' : IsMarked B [reverseArc c', k₂, reverseArc c, k₁] 0 0 := hB.rotate 2
    exact hA'.union_band_left hB' (hAB.trans (union_comm _ _))
  · intro x hx hx'
    simp only [mem_iUnion, exists_prop] at hx hx'
    obtain ⟨d, hd, hxd⟩ := hx
    obtain ⟨d', hd', hxd'⟩ := hx'
    exact hAB ▸ (⟨hA.subset d hd hxd, hB.subset d' hd' hxd'⟩ : x ∈ A ∩ B)

end Gluing

end Surface
