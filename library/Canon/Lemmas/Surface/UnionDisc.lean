/-
Attaching a disc along one arc of a boundary circle of a surface of finite type.
-/
import Canon.Lemmas.Surface.MarkedNormalForm
import Canon.Lemmas.Surface.MarkedDisc
import Canon.Lemmas.Surface.ConvexHoles
import Canon.Lemmas.Surface.CircleCap
import Canon.Lemmas.Surface.TypeUnion
import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Attaching a disc along one arc of a boundary circle

Let `A` be a marked piece: a surface of type `(g, n + 1, 0)` with one boundary circle given as a
closed chain.

* `Surface.IsMarked.union_disc`: a marked disc glued to `A` along one side of the chain (the
  side of the disc being the reversed side of `A`) does not change the type; the new boundary
  circle is the chain of the remaining sides of `A` followed by the remaining sides of the disc.

It is proved in the normal form of `A` (`Surface.IsMarked.exists_homeomorph_compl_discs`): the
attached disc is mapped into the removed round disc, onto the part cut off by one chord
(`Surface.IsMarked.exists_homeomorph_disc`), so that what remains of the hole is an open convex
set (`Surface.isOfType_compl_convex_holes`).  The steps:

* `Surface.IsClosedChain.append_of_cons`: the chains `c :: P` and `reverse c :: Q` join to the
  closed chain `P ++ Q`;
* `Surface.IsMarked.not_isPlanarAt_union`: the points of `P ++ Q` are not planar in the union;
* `Surface.closedCap`, `Surface.isMarked_closedCap`: the closed cap of the unit disc over an arc
  of the unit circle is a marked disc, with the chain made of the reversed arc and the chord; what
  it leaves of the open unit disc is the open cap over the complementary arc
  (`Surface.openCap`);
* `Surface.nonempty_homeomorph_union_range`: two embeddings of compact sets which agree exactly
  on the common part paste to an embedding of the union;
* `Surface.IsMarked.isOfType_union_disc`: the type of the union.
-/

open Set Function Metric Topology

noncomputable section

namespace Surface

variable {X : Type*} [TopologicalSpace X]

/-! ### General topology -/

/-- The set of planar points of a space is open. -/
theorem isOpen_setOf_isPlanarAt : IsOpen {x : X | IsPlanarAt x} := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨e, he⟩
  exact Filter.mem_of_superset (e.open_source.mem_nhds he) fun y hy => ⟨e, hy⟩

/-- A closed subset of the unit interval that contains its interior points is everything. -/
theorem eq_univ_of_isClosed_of_Ioo_subset {S : Set unitInterval} (hS : IsClosed S)
    (h : ∀ s : unitInterval, 0 < (s : ℝ) → (s : ℝ) < 1 → s ∈ S) : S = univ := by
  have hd : Dense {s : unitInterval | 0 < (s : ℝ) ∧ (s : ℝ) < 1} := by
    rw [Subtype.dense_iff]
    have : (Subtype.val '' {s : unitInterval | 0 < (s : ℝ) ∧ (s : ℝ) < 1}) = Ioo (0 : ℝ) 1 := by
      ext x
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact hs
      · intro hx
        exact ⟨⟨x, hx.1.le, hx.2.le⟩, hx, rfl⟩
    rw [this, closure_Ioo zero_ne_one]
  refine eq_univ_of_forall fun s => ?_
  have := hd.closure_eq ▸ mem_univ s
  exact closure_minimal (fun t ht => h t ht.1 ht.2) hS this

/-- Planarity at a point of `B` off the closed set `A` is the same in `B` and in `A ∪ B`. -/
theorem isPlanarAt_union_iff_right {A B : Set X} (hA : IsClosed A) {x : X} (hxB : x ∈ B)
    (hxA : x ∉ A) :
    IsPlanarAt (⟨x, Or.inr hxB⟩ : ↥(A ∪ B)) ↔ IsPlanarAt (⟨x, hxB⟩ : ↥B) := by
  have h₁ : IsOpenEmbedding (inclusion (sdiff_subset : B \ A ⊆ B)) :=
    isOpenEmbedding_inclusion_diff hA _ subset_union_left
  have h₂ : IsOpenEmbedding (inclusion (sdiff_subset.trans subset_union_right : B \ A ⊆ A ∪ B)) :=
    isOpenEmbedding_inclusion_diff hA _ (union_comm A B).subset
  exact (isPlanarAt_iff_of_isOpenEmbedding h₂ (x := ⟨x, hxB, hxA⟩)).trans
    (isPlanarAt_iff_of_isOpenEmbedding h₁ (x := ⟨x, hxB, hxA⟩)).symm

/-! ### Joining two closed chains along a common arc -/

/-- In a closed chain `c :: P`, an arc of `P` meets `c` only at an end: the first arc of `P`
begins where `c` ends and the last one ends where `c` begins. -/
theorem IsClosedChain.eq_of_cons {c : C(unitInterval, X)} {P : List C(unitInterval, X)}
    (h : IsClosedChain (c :: P)) {i : ℕ} (hi : i < P.length) {s u : unitInterval}
    (hsu : P[i] s = c u) :
    (i = 0 ∧ s = 0 ∧ u = 1) ∨ (i + 1 = P.length ∧ s = 1 ∧ u = 0) := by
  obtain ⟨-, -, -, -, hsep⟩ := isClosedChain_iff.1 h
  have hlen : (c :: P).length = P.length + 1 := List.length_cons
  rcases hsep 0 (i + 1) (by omega) (by omega) u s (by simpa using hsu.symm) with
    ⟨h1, h2, h3⟩ | ⟨h1, h2, -, h3⟩
  · exact Or.inl ⟨by omega, h2, h1⟩
  · exact Or.inr ⟨by omega, h2, h1⟩

/-- **Joining two closed chains along a common arc.**  If `c :: P` and `reverse c :: Q` are
closed chains, and an arc of `P` and an arc of `Q` meet only in points of `c`, then `P ++ Q` is
a closed chain. -/
theorem IsClosedChain.append_of_cons {c : C(unitInterval, X)} {P Q : List C(unitInterval, X)}
    (hP : IsClosedChain (c :: P)) (hQ : IsClosedChain (reverseArc c :: Q))
    (hPQ : ∀ p ∈ P, ∀ q ∈ Q, range p ∩ range q ⊆ range c) : IsClosedChain (P ++ Q) := by
  obtain ⟨hp2, -, hnextP, hlastP, hsepP⟩ := isClosedChain_iff.1 hP
  obtain ⟨hq2, -, hnextQ, hlastQ, hsepQ⟩ := isClosedChain_iff.1 hQ
  have hlenP : (c :: P).length = P.length + 1 := List.length_cons
  have hlenQ : (reverseArc c :: Q).length = Q.length + 1 := List.length_cons
  have hp : 1 ≤ P.length := by omega
  have hq : 1 ≤ Q.length := by omega
  have hlen : (P ++ Q).length = P.length + Q.length := List.length_append
  -- the junctions
  have hPQ0 : ∀ (i : ℕ) (hi : i + 1 = P.length), (P[i]'(by omega)) 1 = (Q[0]'(by omega)) 0 := by
    intro i hi
    have e : (c :: P).length - 1 = i + 1 := by omega
    have h1 := hlastP
    have h2 := hnextQ 0 (by omega)
    simp only [e, List.getElem_cons_succ, List.getElem_cons_zero] at h1 h2
    rw [h1, ← h2, reverseArc_apply, unitInterval.symm_one]
  have hQP0 : ∀ (i : ℕ) (hi : i + 1 = Q.length), (Q[i]'(by omega)) 1 = (P[0]'(by omega)) 0 := by
    intro i hi
    have e : (reverseArc c :: Q).length - 1 = i + 1 := by omega
    have h1 := hlastQ
    have h2 := hnextP 0 (by omega)
    simp only [e, List.getElem_cons_succ, List.getElem_cons_zero] at h1 h2
    rw [h1, ← h2, reverseArc_apply, unitInterval.symm_zero]
  refine isClosedChain_iff.2 ⟨by omega, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rcases List.mem_append.1 (List.getElem_mem hi) with hd | hd
    · exact hP.injective _ (List.mem_cons_of_mem _ hd)
    · exact hQ.injective _ (List.mem_cons_of_mem _ hd)
  · intro i hi
    rcases Nat.lt_or_ge (i + 1) P.length with h1 | h1
    · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
      have := hnextP (i + 1) (by omega)
      simpa only [List.getElem_cons_succ] using this
    · rcases Nat.lt_or_ge i P.length with h2 | h2
      · rw [List.getElem_append_left h2, List.getElem_append_right h1]
        have h3 : i + 1 - P.length = 0 := by omega
        simp only [h3]
        exact hPQ0 i (by omega)
      · rw [List.getElem_append_right h2, List.getElem_append_right h1]
        have h3 : i + 1 - P.length = i - P.length + 1 := by omega
        simp only [h3]
        have := hnextQ (i - P.length + 1) (by omega)
        simpa only [List.getElem_cons_succ] using this
  · rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
    have h3 : (P ++ Q).length - 1 - P.length = Q.length - 1 := by omega
    simp only [h3]
    exact hQP0 (Q.length - 1) (by omega)
  · intro i j hij hj s t hst
    rcases Nat.lt_or_ge j P.length with h1 | h1
    · rw [List.getElem_append_left (by omega), List.getElem_append_left h1] at hst
      rcases hsepP (i + 1) (j + 1) (by omega) (by omega) s t
        (by simpa only [List.getElem_cons_succ] using hst) with ⟨h2, h3, h4⟩ | ⟨-, -, h2, -⟩
      · exact Or.inl ⟨h2, h3, by omega⟩
      · omega
    · rcases Nat.lt_or_ge i P.length with h2 | h2
      · rw [List.getElem_append_left h2, List.getElem_append_right h1] at hst
        have hjq : j - P.length < Q.length := by omega
        have hx : P[i] s ∈ range c :=
          hPQ _ (List.getElem_mem h2) _ (List.getElem_mem hjq) ⟨mem_range_self s, t, hst.symm⟩
        obtain ⟨u, hu⟩ := hx
        have hu' : Q[j - P.length] t = reverseArc c (unitInterval.symm u) := by
          rw [reverseArc_apply, unitInterval.symm_symm, hu, hst]
        rcases hP.eq_of_cons h2 hu.symm with ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩ <;>
          rcases hQ.eq_of_cons (by omega) hu' with ⟨h6, h7, h8⟩ | ⟨h6, h7, h8⟩
        · rw [h5, unitInterval.symm_one] at h8
          exact absurd h8 (by simp)
        · exact Or.inr ⟨h4, h7, h3, by omega⟩
        · exact Or.inl ⟨h4, h7, by omega⟩
        · rw [h5, unitInterval.symm_zero] at h8
          exact absurd h8 (by simp)
      · rw [List.getElem_append_right h2, List.getElem_append_right h1] at hst
        rcases hsepQ (i - P.length + 1) (j - P.length + 1) (by omega) (by omega) s t
          (by simpa only [List.getElem_cons_succ] using hst) with ⟨h3, h4, h5⟩ | ⟨-, -, h3, -⟩
        · exact Or.inl ⟨h3, h4, by omega⟩
        · omega

/-! ### The chain of the union consists of non-planar points -/

/-- The points of the chain `P ++ Q` are not planar in `A ∪ D`, for two marked pieces `A` and
`D` with chains `c :: P` and `reverse c :: Q` that meet exactly in the arc `c`. -/
theorem IsMarked.not_isPlanarAt_union [T2Space X] {A D : Set X} {c : C(unitInterval, X)}
    {P Q : List C(unitInterval, X)} {g n g' n' : ℕ} (hA : IsMarked A (c :: P) g n)
    (hD : IsMarked D (reverseArc c :: Q) g' n') (hAD : A ∩ D = range c) (a : ↥(A ∪ D))
    (ha : (a : X) ∈ ⋃ d ∈ P ++ Q, range d) : ¬ IsPlanarAt a := by
  have hAc : IsClosed A := hA.isCompact.isClosed
  have hDc : IsClosed D := hD.isCompact.isClosed
  simp only [mem_iUnion, exists_prop] at ha
  obtain ⟨d, hd, s₀, hs₀⟩ := ha
  have hdAD : range d ⊆ A ∪ D := by
    rcases List.mem_append.1 hd with hd | hd
    · exact (hA.subset d (List.mem_cons_of_mem _ hd)).trans subset_union_left
    · exact (hD.subset d (List.mem_cons_of_mem _ hd)).trans subset_union_right
  set γ : unitInterval → ↥(A ∪ D) := fun s => ⟨d s, hdAD (mem_range_self s)⟩ with hγ
  have hγc : Continuous γ := (map_continuous d).subtype_mk _
  have hcl : IsClosed {s | ¬ IsPlanarAt (γ s)} :=
    (isOpen_setOf_isPlanarAt.preimage hγc).isClosed_compl
  have hall : {s | ¬ IsPlanarAt (γ s)} = univ := by
    refine eq_univ_of_isClosed_of_Ioo_subset hcl fun s hs0 hs1 => ?_
    rcases List.mem_append.1 hd with hd | hd
    · have hsA : d s ∈ A := hA.subset d (List.mem_cons_of_mem _ hd) (mem_range_self s)
      have hsD : d s ∉ D := by
        intro hsD
        obtain ⟨u, hu⟩ : d s ∈ range c := hAD ▸ ⟨hsA, hsD⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
        rcases hA.isClosedChain.eq_of_cons hi hu.symm with ⟨-, h, -⟩ | ⟨-, h, -⟩
        · simp [h] at hs0
        · simp [h] at hs1
      show ¬ IsPlanarAt (⟨d s, Or.inl hsA⟩ : ↥(A ∪ D))
      rw [isPlanarAt_union_iff hDc hsA hsD]
      exact hA.not_isPlanarAt ⟨d s, hsA⟩
        (mem_iUnion₂.2 ⟨d, List.mem_cons_of_mem _ hd, mem_range_self s⟩)
    · have hsD : d s ∈ D := hD.subset d (List.mem_cons_of_mem _ hd) (mem_range_self s)
      have hsA : d s ∉ A := by
        intro hsA
        obtain ⟨u, hu⟩ : d s ∈ range c := hAD ▸ ⟨hsA, hsD⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
        have hu' : Q[i] s = reverseArc c (unitInterval.symm u) := by
          rw [reverseArc_apply, unitInterval.symm_symm, hu]
        rcases hD.isClosedChain.eq_of_cons hi hu' with ⟨-, h, -⟩ | ⟨-, h, -⟩
        · simp [h] at hs0
        · simp [h] at hs1
      show ¬ IsPlanarAt (⟨d s, Or.inr hsD⟩ : ↥(A ∪ D))
      rw [isPlanarAt_union_iff_right hAc hsD hsA]
      exact hD.not_isPlanarAt ⟨d s, hsD⟩
        (mem_iUnion₂.2 ⟨d, List.mem_cons_of_mem _ hd, mem_range_self s⟩)
  have h1 : ¬ IsPlanarAt (γ s₀) := (hall ▸ mem_univ s₀ : s₀ ∈ {s | ¬ IsPlanarAt (γ s)})
  rwa [show γ s₀ = a from Subtype.ext hs₀] at h1

/-! ### The closed cap over an arc of the unit circle -/

/-- The closed cap over the arc from the angle `a` to the angle `b`: the points of the closed
unit disc at which the function of the chord from `a` to `b` is not negative. -/
def closedCap (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  closedBall 0 1 ∩ {v | 0 ≤ capFun a b v}

/-- The closed cap is compact. -/
theorem isCompact_closedCap (a b : ℝ) : IsCompact (closedCap a b) :=
  (isCompact_closedBall 0 1).inter_right (isClosed_le continuous_const (continuous_capFun a b))

/-- The closed cap is convex. -/
theorem convex_closedCap (a b : ℝ) : Convex ℝ (closedCap a b) := by
  refine (convex_closedBall 0 1).inter ?_
  have h : {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ capFun a b v} =
      {v | capFun b (a + 2 * Real.pi) v ≤ 0} := by
    ext v
    simp only [mem_ofPred_eq, capFun_add_two_pi, neg_nonpos]
  rw [h]
  exact convex_setOf_capFun_nonpos b (a + 2 * Real.pi)

/-- The open cap lies in the closed cap. -/
theorem openCap_subset_closedCap (a b : ℝ) : openCap a b ⊆ closedCap a b := by
  intro v hv
  have h2 : 0 < capFun a b v := hv.2
  exact ⟨ball_subset_closedBall hv.1, h2.le⟩

/-- The closed cap over an arc of positive length less than `2π` has an interior point. -/
theorem interior_closedCap_nonempty {a b : ℝ} (h1 : a < b) (h2 : b - a < 2 * Real.pi) :
    (interior (closedCap a b)).Nonempty :=
  (openCap_nonempty h1 h2).mono
    (interior_maximal (openCap_subset_closedCap a b) (isOpen_openCap a b))

/-- The arc lies in the closed cap over it. -/
theorem planeArc_mem_closedCap {a b : ℝ} (h1 : a ≤ b) (h2 : b - a ≤ 2 * Real.pi)
    (s : unitInterval) : planeArc a b s ∈ closedCap a b := by
  have h0 := s.2.1
  have h0' := s.2.2
  rw [planeArc_apply]
  exact ⟨by rw [mem_closedBall_zero_iff, norm_anglePoint],
    capFun_anglePoint_nonneg h2 (by nlinarith) (by nlinarith)⟩

/-- The function of a chord vanishes on the chord. -/
theorem capFun_chordArc_anglePoint (a b : ℝ) (s : unitInterval) :
    capFun a b (chordArc (anglePoint a) (anglePoint b) s) = 0 := by
  rw [capFun_chordArc, capFun_anglePoint_left, capFun_anglePoint_right, mul_zero, mul_zero,
    add_zero]

/-- The chord lies in the closed cap. -/
theorem chordArc_mem_closedCap (a b : ℝ) (s : unitInterval) :
    chordArc (anglePoint a) (anglePoint b) s ∈ closedCap a b :=
  ⟨mem_closedBall_zero_iff.2 (norm_chordArc_le (norm_anglePoint a).le (norm_anglePoint b).le s),
    (capFun_chordArc_anglePoint a b s).ge⟩

/-- The end points of an arc of positive length less than `2π` are different. -/
theorem anglePoint_ne_of_lt {a b : ℝ} (h1 : a < b) (h2 : b - a < 2 * Real.pi) :
    anglePoint a ≠ anglePoint b := fun h =>
  h1.ne (anglePoint_injective_of_abs_lt (by rw [abs_lt]; constructor <;> linarith) h)

/-- The reversed arc followed by its chord is a closed chain. -/
theorem isClosedChain_closedCap {a b : ℝ} (h1 : a < b) (h2 : b - a < 2 * Real.pi) :
    IsClosedChain [reverseArc (planeArc a b), chordArc (anglePoint a) (anglePoint b)] := by
  have harc : Injective (planeArc a b) :=
    injective_planeArc h1.ne (by rw [abs_lt]; constructor <;> linarith)
  have hch : Injective (chordArc (anglePoint a) (anglePoint b)) :=
    injective_chordArc (anglePoint_ne_of_lt h1 h2)
  refine isClosedChain_iff.2 ⟨le_rfl, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hi' : i = 0 ∨ i = 1 := by
      simp only [List.length_cons, List.length_nil] at hi
      omega
    rcases hi' with rfl | rfl
    · exact injective_reverseArc_iff.2 harc
    · exact hch
  · intro i hi
    obtain rfl : i = 0 := by simpa using hi
    show reverseArc (planeArc a b) 1 = chordArc (anglePoint a) (anglePoint b) 0
    rw [reverseArc_apply, unitInterval.symm_one, planeArc_zero, chordArc_zero]
  · show chordArc (anglePoint a) (anglePoint b) 1 = reverseArc (planeArc a b) 0
    rw [reverseArc_apply, unitInterval.symm_zero, planeArc_one, chordArc_one]
  · intro i j hij hj s t hst
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by
      simp only [List.length_cons, List.length_nil] at hj
      omega
    have hst' : planeArc a b (unitInterval.symm s) =
        chordArc (anglePoint a) (anglePoint b) t := hst
    have h0 : capFun a b (planeArc a b (unitInterval.symm s)) = 0 := by
      rw [hst', capFun_chordArc_anglePoint]
    rw [planeArc_apply] at h0
    have hσ0 := (unitInterval.symm s).2.1
    have hσ1 := (unitInterval.symm s).2.2
    have hσ : ((unitInterval.symm s : unitInterval) : ℝ) = 0 ∨
        ((unitInterval.symm s : unitInterval) : ℝ) = 1 := by
      by_contra hcon
      rw [not_or] at hcon
      have h3 := lt_of_le_of_ne hσ0 (Ne.symm hcon.1)
      have h4 := lt_of_le_of_ne hσ1 hcon.2
      have := capFun_anglePoint_pos h2.le
        (θ := (1 - ((unitInterval.symm s : unitInterval) : ℝ)) * a + (unitInterval.symm s) * b)
        (by nlinarith) (by nlinarith)
      linarith
    rcases hσ with h | h
    · have hs : unitInterval.symm s = 0 := Subtype.ext h
      have h5 : chordArc (anglePoint a) (anglePoint b) 0 =
          chordArc (anglePoint a) (anglePoint b) t := by
        rw [chordArc_zero, ← hst', hs, planeArc_zero]
      refine Or.inl ⟨?_, (hch h5).symm, rfl⟩
      rw [← unitInterval.symm_symm s, hs, unitInterval.symm_zero]
    · have hs : unitInterval.symm s = 1 := Subtype.ext h
      have h5 : chordArc (anglePoint a) (anglePoint b) 1 =
          chordArc (anglePoint a) (anglePoint b) t := by
        rw [chordArc_one, ← hst', hs, planeArc_one]
      refine Or.inr ⟨?_, (hch h5).symm, rfl, rfl⟩
      rw [← unitInterval.symm_symm s, hs, unitInterval.symm_one]

/-- The closed cap is not planar at its points on the unit circle and on the chord. -/
theorem not_isPlanarAt_closedCap {a b : ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ closedCap a b) (h : ‖z‖ = 1 ∨ capFun a b z = 0) :
    ¬ IsPlanarAt (⟨z, hz⟩ : ↥(closedCap a b)) := by
  refine not_isPlanarAt_of_mem_closure_compl hz (isPlanarAt_euclideanSpace z) ?_
  rcases h with h | h
  · exact closure_mono (compl_subset_compl.2 inter_subset_left) (mem_closure_compl_closedBall h)
  · have h1 : 0 ≤ capFun b (a + 2 * Real.pi) z := by rw [capFun_add_two_pi, h, neg_zero]
    refine closure_mono ?_ (mem_closure_setOf_capFun_pos h1)
    intro v hv hv'
    have h2 : 0 < capFun b (a + 2 * Real.pi) v := hv
    have h3 : 0 ≤ capFun a b v := hv'.2
    rw [capFun_add_two_pi] at h2
    linarith

/-- **The closed cap is a marked disc.**  The closed cap of the unit disc over an arc of the unit
circle of positive length less than `2π` is a marked disc, with the chain made of the reversed
arc and the chord. -/
theorem isMarked_closedCap {a b : ℝ} (h1 : a < b) (h2 : b - a < 2 * Real.pi) :
    IsMarked (closedCap a b)
      [reverseArc (planeArc a b), chordArc (anglePoint a) (anglePoint b)] 0 0 := by
  refine ⟨isOfType_of_convex (convex_closedCap a b) (isCompact_closedCap a b)
    (interior_closedCap_nonempty h1 h2), isClosedChain_closedCap h1 h2, ?_, ?_⟩
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · rw [range_reverseArc]
      rintro _ ⟨s, rfl⟩
      exact planeArc_mem_closedCap h1.le h2.le s
    · rintro _ ⟨s, rfl⟩
      exact chordArc_mem_closedCap a b s
  · rintro ⟨z, hz⟩ hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, iUnion_iUnion_eq_or_left,
      iUnion_iUnion_eq_left, mem_union, range_reverseArc] at hmem
    rcases hmem with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · exact not_isPlanarAt_closedCap hz (Or.inl (by rw [planeArc_apply, norm_anglePoint]))
    · exact not_isPlanarAt_closedCap hz (Or.inr (capFun_chordArc_anglePoint a b s))

/-- A point of the closed cap on the unit circle is a point of the arc. -/
theorem mem_range_planeArc_of_mem_closedCap {a b : ℝ} (h1 : a < b) (h2 : b - a < 2 * Real.pi)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ closedCap a b) (hn : ‖z‖ = 1) :
    z ∈ range (planeArc a b) := by
  have h := ((isMarked_closedCap h1 h2).not_isPlanarAt_iff_of_disc ⟨z, hz⟩).1
    (not_isPlanarAt_closedCap hz (Or.inl hn))
  simp only [List.mem_cons, List.not_mem_nil, or_false, iUnion_iUnion_eq_or_left,
    iUnion_iUnion_eq_left, mem_union, range_reverseArc] at h
  rcases h with h | ⟨s, rfl⟩
  · exact h
  · by_cases hs : s = 0 ∨ s = 1
    · rcases hs with rfl | rfl
      · exact ⟨0, by rw [planeArc_zero, chordArc_zero]⟩
      · exact ⟨1, by rw [planeArc_one, chordArc_one]⟩
    · rw [not_or] at hs
      have h3 : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 fun h' => hs.1 (Subtype.ext h'.symm)
      have h4 : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 fun h' => hs.2 (Subtype.ext h')
      have h5 : ‖(1 - (s : ℝ)) • anglePoint a + (s : ℝ) • anglePoint b‖ < 1 :=
        norm_combo_lt_of_ne (norm_anglePoint a).le (norm_anglePoint b).le
          (anglePoint_ne_of_lt h1 h2) (by linarith) h3 (by ring)
      rw [chordArc_apply] at hn
      exact absurd hn h5.ne

/-- The closed cap over an arc is disjoint from the open cap over the complementary arc. -/
theorem disjoint_closedCap_openCap (a b : ℝ) :
    Disjoint (closedCap a b) (openCap b (a + 2 * Real.pi)) := by
  rw [disjoint_left]
  intro v hv hv'
  have h1 : 0 ≤ capFun a b v := hv.2
  have h2 : 0 < capFun b (a + 2 * Real.pi) v := hv'.2
  rw [capFun_add_two_pi] at h2
  linarith

/-- The closed cap over an arc and the open cap over the complementary arc cover the open unit
disc. -/
theorem ball_subset_closedCap_union_openCap (a b : ℝ) :
    ball 0 1 ⊆ closedCap a b ∪ openCap b (a + 2 * Real.pi) := by
  intro v hv
  rcases le_or_gt 0 (capFun a b v) with h | h
  · exact Or.inl ⟨ball_subset_closedBall hv, h⟩
  · refine Or.inr ⟨hv, ?_⟩
    show 0 < capFun b (a + 2 * Real.pi) v
    rw [capFun_add_two_pi]
    linarith

/-! ### Pasting -/

/-- **Pasting two embeddings.**  Let `A` and `B` be compact subsets of a Hausdorff space and
`f`, `k` continuous injective maps of `A` and of `B` into a Hausdorff space such that
`f a = k b` exactly when `a` and `b` are the same point.  Then `A ∪ B` is homeomorphic to the
union of the two ranges. -/
theorem nonempty_homeomorph_union_range [T2Space X] {Y : Type*} [TopologicalSpace Y]
    [T2Space Y] {A B : Set X} (hA : IsCompact A) (hB : IsCompact B) {f : ↥A → Y} {k : ↥B → Y}
    (hf : Continuous f) (hk : Continuous k) (hfi : Injective f) (hki : Injective k)
    (hfk : ∀ (a : ↥A) (b : ↥B), f a = k b ↔ (a : X) = b) :
    Nonempty (↥(A ∪ B) ≃ₜ ↥(range f ∪ range k)) := by
  classical
  set F : ↥(A ∪ B) → Y := fun x =>
    if h : (x : X) ∈ A then f ⟨x, h⟩ else k ⟨x, x.2.resolve_left h⟩ with hF
  have hFA : ∀ (x : ↥(A ∪ B)) (h : (x : X) ∈ A), F x = f ⟨x, h⟩ := fun x h => dif_pos h
  have hFB : ∀ (x : ↥(A ∪ B)) (h : (x : X) ∈ B), F x = k ⟨x, h⟩ := by
    intro x h
    by_cases hxA : (x : X) ∈ A
    · rw [hFA x hxA]
      exact (hfk ⟨x, hxA⟩ ⟨x, h⟩).2 rfl
    · exact dif_neg hxA
  have hFc : Continuous F := by
    have h1 : ContinuousOn F (Subtype.val ⁻¹' A) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have h : (Subtype.val ⁻¹' A).domRestrict F =
          fun x : ↥(Subtype.val ⁻¹' A : Set ↥(A ∪ B)) => f ⟨x.1, x.2⟩ :=
        funext fun x => hFA x.1 x.2
      rw [h]
      exact hf.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    have h2 : ContinuousOn F (Subtype.val ⁻¹' B) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have h : (Subtype.val ⁻¹' B).domRestrict F =
          fun x : ↥(Subtype.val ⁻¹' B : Set ↥(A ∪ B)) => k ⟨x.1, x.2⟩ :=
        funext fun x => hFB x.1 x.2
      rw [h]
      exact hk.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    have h3 := h1.union_of_isClosed h2 (hA.isClosed.preimage continuous_subtype_val)
      (hB.isClosed.preimage continuous_subtype_val)
    have h4 : (Subtype.val ⁻¹' A ∪ Subtype.val ⁻¹' B : Set ↥(A ∪ B)) = univ :=
      eq_univ_of_forall fun x => x.2
    rw [h4] at h3
    exact continuousOn_univ.1 h3
  have hFi : Injective F := by
    intro x y hxy
    rcases x.2 with hx | hx <;> rcases y.2 with hy | hy
    · rw [hFA x hx, hFA y hy] at hxy
      have h := congrArg Subtype.val (hfi hxy)
      exact Subtype.ext h
    · rw [hFA x hx, hFB y hy] at hxy
      exact Subtype.ext ((hfk _ _).1 hxy)
    · rw [hFB x hx, hFA y hy] at hxy
      exact Subtype.ext ((hfk _ _).1 hxy.symm).symm
    · rw [hFB x hx, hFB y hy] at hxy
      have h := congrArg Subtype.val (hki hxy)
      exact Subtype.ext h
  have hFr : range F = range f ∪ range k := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      rcases x.2 with hx | hx
      · exact Or.inl ⟨_, (hFA x hx).symm⟩
      · exact Or.inr ⟨_, (hFB x hx).symm⟩
    · rintro (⟨a, rfl⟩ | ⟨b, rfl⟩)
      · exact ⟨⟨a, Or.inl a.2⟩, hFA _ a.2⟩
      · exact ⟨⟨b, Or.inr b.2⟩, hFB _ b.2⟩
  have : CompactSpace ↥(A ∪ B) := isCompact_iff_compactSpace.1 (hA.union hB)
  have e : ↥(A ∪ B) ≃ₜ ↥(range F) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective F hFi) (hFc.subtype_mk _)
  exact ⟨e.trans (Homeomorph.setCongr hFr)⟩

/-! ### The union -/

/-- The union of a marked piece and a marked disc glued along one arc has the type of the
piece. -/
theorem IsMarked.isOfType_union_disc [T2Space X] {A D : Set X} {c : C(unitInterval, X)}
    {P Q : List C(unitInterval, X)} {g n : ℕ} (hA : IsMarked A (c :: P) g n)
    (hD : IsMarked D (reverseArc c :: Q) 0 0) (hAD : A ∩ D = range c) :
    IsOfType ↥(A ∪ D) g (n + 1) 0 := by
  have hr : 2 ≤ P.length + 1 := hA.isClosedChain.two_le
  have hq : 0 < Q.length := by
    have := hD.isClosedChain.two_le
    simp only [List.length_cons] at this
    omega
  -- the angle of the first arc of the circle
  have hr' : (2 : ℝ) ≤ ((P.length + 1 : ℕ) : ℝ) := by exact_mod_cast hr
  set θ : ℝ := 2 * Real.pi / ((P.length + 1 : ℕ) : ℝ) with hθ
  have hθ0 : 0 < θ := div_pos (by positivity) (by linarith)
  have hθ1 : θ - 0 < 2 * Real.pi := by
    rw [sub_zero, hθ, div_lt_iff₀ (by linarith)]
    nlinarith [Real.pi_pos]
  -- the model of the disc: the closed cap over the first arc of the circle
  have hZ₂ := isMarked_closedCap hθ0 hθ1
  have hZ : IsMarked (closedCap 0 θ) (reverseArc (planeArc 0 θ) ::
      subdivideArc Q.length (chordArc (anglePoint 0) (anglePoint θ))) 0 0 := by
    have h := (isMarked_subdivideArc_iff (A := closedCap 0 θ)
      (l₁ := [reverseArc (planeArc 0 θ)]) (l₂ := [])
      (c := chordArc (anglePoint 0) (anglePoint θ)) (m := Q.length) hq (by simp) (g := 0)
      (n := 0)).2 hZ₂
    simpa only [List.append_nil, List.cons_append, List.nil_append] using h
  obtain ⟨e, he⟩ := hD.exists_homeomorph_disc hZ (by simp [subdivideArc])
  obtain ⟨Dm, H, hDo, hDd, hH⟩ := hA.exists_homeomorph_compl_discs
  -- the two homeomorphisms on the common arc
  have hcA : ∀ t, c t ∈ A := fun t => hA.subset c List.mem_cons_self (mem_range_self t)
  have hcD : ∀ t, c t ∈ D := fun t => by
    have := hD.subset _ List.mem_cons_self (mem_range_self (unitInterval.symm t))
    rwa [reverseArc_apply, unitInterval.symm_symm] at this
  have hHc : ∀ t, (H ⟨c t, hcA t⟩ : standard g) = Dm 0 (planeArc 0 θ t) := by
    intro t
    rw [show (⟨c t, hcA t⟩ : ↥A) = ⟨(c :: P)[0] t, hcA t⟩ from rfl, hH 0 (Nat.succ_pos _) t (hcA t),
      planeArc_apply]
    show Dm 0 (circlePlane (Circle.exp (2 * Real.pi * (((0 : ℕ) : ℝ) + t) /
      ((P.length + 1 : ℕ) : ℝ)))) = Dm 0 (circlePlane (Circle.exp ((1 - (t : ℝ)) * 0 + t * θ)))
    congr 3
    rw [hθ, Nat.cast_zero]
    ring
  have hec : ∀ t, (e ⟨c t, hcD t⟩ : EuclideanSpace ℝ (Fin 2)) = planeArc 0 θ t := by
    intro t
    have hx : (reverseArc c :: Q)[0] (unitInterval.symm t) = c t := by
      rw [List.getElem_cons_zero, reverseArc_apply, unitInterval.symm_symm]
    have hs : (reverseArc c :: Q)[0] (unitInterval.symm t) ∈ D := hx ▸ hcD t
    have h1 := he 0 (Nat.succ_pos _) (unitInterval.symm t) hs
    have h2 : (⟨c t, hcD t⟩ : ↥D) = ⟨(reverseArc c :: Q)[0] (unitInterval.symm t), hs⟩ :=
      Subtype.ext hx.symm
    rw [h2, h1, List.getElem_cons_zero, reverseArc_apply, unitInterval.symm_symm]
  -- the pasted map
  set f : ↥A → standard g := fun a => (H a : standard g) with hf
  set k : ↥D → standard g := fun d => Dm 0 (e d : EuclideanSpace ℝ (Fin 2)) with hk
  have hfc : Continuous f := continuous_subtype_val.comp H.continuous
  have hkc : Continuous k := (hDo 0).continuous.comp (continuous_subtype_val.comp e.continuous)
  have hfi : Injective f := Subtype.val_injective.comp H.injective
  have hki : Injective k := (hDo 0).injective.comp (Subtype.val_injective.comp e.injective)
  have hfk : ∀ (a : ↥A) (b : ↥D), f a = k b ↔ (a : X) = b := by
    intro a b
    constructor
    · intro hab
      have hz : (e b : EuclideanSpace ℝ (Fin 2)) ∈ closedCap 0 θ := (e b).2
      have hnb : (e b : EuclideanSpace ℝ (Fin 2)) ∉ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
        intro hb
        have h1 : (H a : standard g) ∈ (⋃ j, Dm j '' ball 0 1)ᶜ := (H a).2
        exact h1 (mem_iUnion.2 ⟨0, (e b : EuclideanSpace ℝ (Fin 2)), hb, hab.symm⟩)
      have hn1 : ‖(e b : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.1 hz.1)
          (not_lt.1 fun h => hnb (mem_ball_zero_iff.2 h))
      obtain ⟨t, ht⟩ := mem_range_planeArc_of_mem_closedCap hθ0 hθ1 hz hn1
      have h3 : b = ⟨c t, hcD t⟩ := e.injective (Subtype.ext (by rw [hec t, ht]))
      have h5 : a = ⟨c t, hcA t⟩ :=
        H.injective (Subtype.ext (by rw [hHc t, ht]; exact hab))
      rw [h5, h3]
    · intro hab
      have hx : (a : X) ∈ A ∩ D := ⟨a.2, hab ▸ b.2⟩
      rw [hAD] at hx
      obtain ⟨t, ht⟩ := hx
      have h5 : a = ⟨c t, hcA t⟩ := Subtype.ext ht.symm
      have h3 : b = ⟨c t, hcD t⟩ := Subtype.ext (hab ▸ ht.symm)
      show (H a : standard g) = Dm 0 (e b : EuclideanSpace ℝ (Fin 2))
      rw [h5, h3, hHc t, hec t]
  obtain ⟨Φ⟩ := nonempty_homeomorph_union_range hA.isCompact hD.isCompact hfc hkc hfi hki hfk
  -- the range of the pasted map
  have hrf : range f = (⋃ j, Dm j '' ball 0 1)ᶜ := by
    ext y
    constructor
    · rintro ⟨a, rfl⟩
      exact (H a).2
    · intro hy
      exact ⟨H.symm ⟨y, hy⟩, by simp [hf]⟩
  have hrk : range k = Dm 0 '' closedCap 0 θ := by
    ext y
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨e b, (e b).2, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨e.symm ⟨z, hz⟩, by simp [hk]⟩
  have hW : range f ∪ range k = ((⋃ j : Fin n, Dm j.succ '' ball 0 1) ∪
      Dm 0 '' ⋃ _ : Fin 1, openCap θ (0 + 2 * Real.pi))ᶜ := by
    rw [hrf, hrk, iUnion_const]
    ext y
    constructor
    · rintro (hy | ⟨z, hz, rfl⟩)
      · rintro (hy' | ⟨z, hz, rfl⟩)
        · obtain ⟨j, hj⟩ := mem_iUnion.1 hy'
          exact hy (mem_iUnion.2 ⟨j.succ, hj⟩)
        · exact hy (mem_iUnion.2 ⟨0, z, hz.1, rfl⟩)
      · rintro (hy' | ⟨z', hz', hzz'⟩)
        · obtain ⟨j, w, hw, hwz⟩ := mem_iUnion.1 hy'
          have hdis := hDd (Fin.succ_ne_zero j).symm
          have h1 : Dm 0 z ∈ Dm 0 '' closedBall 0 2 :=
            ⟨z, closedBall_subset_closedBall one_le_two hz.1, rfl⟩
          have h2 : Dm 0 z ∈ Dm j.succ '' closedBall 0 2 :=
            ⟨w, closedBall_subset_closedBall one_le_two (ball_subset_closedBall hw), hwz⟩
          exact disjoint_left.1 hdis h1 h2
        · obtain rfl := (hDo 0).injective hzz'
          exact disjoint_left.1 (disjoint_closedCap_openCap 0 θ) hz hz'
    · intro hy
      by_cases hy' : y ∈ ⋃ j, Dm j '' ball 0 1
      · obtain ⟨j, w, hw, rfl⟩ := mem_iUnion.1 hy'
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · rcases ball_subset_closedCap_union_openCap 0 θ hw with hw' | hw'
          · exact Or.inr ⟨w, hw', rfl⟩
          · have h1 : Dm 0 w ∈ (⋃ j : Fin n, Dm j.succ '' ball 0 1) ∪
                Dm 0 '' openCap θ (0 + 2 * Real.pi) := Or.inr ⟨w, hw', rfl⟩
            exact absurd h1 hy
        · have h1 : Dm j'.succ w ∈ (⋃ j : Fin n, Dm j.succ '' ball 0 1) ∪
              Dm 0 '' openCap θ (0 + 2 * Real.pi) := Or.inl (mem_iUnion.2 ⟨j', w, hw, rfl⟩)
          exact absurd h1 hy
      · exact Or.inl hy'
  have hholes := (isOfType_compl_convex_holes (g := g) (n := n) (r := 1) Dm hDo
    (fun i j hij => (hDd hij).mono (image_mono (closedBall_subset_closedBall one_le_two))
      (image_mono (closedBall_subset_closedBall one_le_two)))
    (fun _ => openCap θ (0 + 2 * Real.pi)) (fun _ => isOpen_openCap _ _)
    (fun _ => convex_openCap _ _) (fun _ => openCap_nonempty (by linarith) (by linarith))
    (fun _ => closure_openCap_subset_closedBall _ _)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)).1
  exact hholes.of_homeomorph (Φ.trans (Homeomorph.setCongr hW)).symm

/-- **A disc attached along one arc.**  Let `A` be a marked piece with chain `c :: P` and `D` a
marked disc with chain `reverse c :: Q`, in a Hausdorff space, meeting exactly in the arc `c`.
Then `A ∪ D` is a marked piece of the same type, with chain `P ++ Q`. -/
theorem IsMarked.union_disc [T2Space X] {A D : Set X} {c : C(unitInterval, X)}
    {P Q : List C(unitInterval, X)} {g n : ℕ} (hA : IsMarked A (c :: P) g n)
    (hD : IsMarked D (reverseArc c :: Q) 0 0) (hAD : A ∩ D = range c) :
    IsMarked (A ∪ D) (P ++ Q) g n := by
  refine ⟨hA.isOfType_union_disc hD hAD, ?_, ?_, hA.not_isPlanarAt_union hD hAD⟩
  · refine hA.isClosedChain.append_of_cons hD.isClosedChain fun p hp q hq => ?_
    rw [← hAD]
    exact inter_subset_inter (hA.subset p (List.mem_cons_of_mem _ hp))
      (hD.subset q (List.mem_cons_of_mem _ hq))
  · intro d hd
    rcases List.mem_append.1 hd with hd | hd
    · exact (hA.subset d (List.mem_cons_of_mem _ hd)).trans subset_union_left
    · exact (hD.subset d (List.mem_cons_of_mem _ hd)).trans subset_union_right

end Surface
