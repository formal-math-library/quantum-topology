/-
The model of a vertex of a simple polyhedron in coordinates.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.Shadow.Fan
import Canon.Topology.ThreeManifold.Shadow.Basic

/-!
# The model of a vertex

A point of the cone over the edges of a tetrahedron has four coordinates, the weights of the
corners, of which at least two vanish.

## Main results

* `SimplePolyhedron.vertexPoint`, `vertexCoord`: the points and their coordinates.
* `SimplePolyhedron.isFan_vertex`, `isFan_ray`: six sectors and four rays meet at `0`.
-/

noncomputable section

open Set Topology Filter TuraevViro

namespace SimplePolyhedron

/-- The point with the weights `a` of the corners. -/
def vertexPoint (a : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![a 0 + a 1 - a 2 - a 3, a 0 - a 1 + a 2 - a 3, a 0 - a 1 - a 2 + a 3]

/-- The four linear forms that the corners define. -/
def vertexForm (y : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![(y 0 + y 1 + y 2) / 4, (y 0 - y 1 - y 2) / 4, (-y 0 + y 1 - y 2) / 4, (-y 0 - y 1 + y 2) / 4]

/-- The least of the four forms. -/
def vertexMin (y : Fin 3 → ℝ) : ℝ :=
  min (min (vertexForm y 0) (vertexForm y 1)) (min (vertexForm y 2) (vertexForm y 3))

/-- The weight of the corner `i`. -/
def vertexCoord (y : Fin 3 → ℝ) (i : Fin 4) : ℝ := vertexForm y i - vertexMin y

theorem continuous_vertexForm (i : Fin 4) : Continuous fun y => vertexForm y i := by
  unfold vertexForm
  fin_cases i <;> simp <;> fun_prop

theorem continuous_vertexMin : Continuous vertexMin :=
  ((continuous_vertexForm 0).min (continuous_vertexForm 1)).min
    ((continuous_vertexForm 2).min (continuous_vertexForm 3))

theorem continuous_vertexCoord (i : Fin 4) : Continuous fun y => vertexCoord y i :=
  (continuous_vertexForm i).sub continuous_vertexMin

theorem continuous_vertexPoint : Continuous vertexPoint := by
  unfold vertexPoint
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp <;> fun_prop

theorem vertexMin_le (y : Fin 3 → ℝ) (i : Fin 4) : vertexMin y ≤ vertexForm y i := by
  unfold vertexMin
  fin_cases i <;> simp

theorem vertexCoord_nonneg (y : Fin 3 → ℝ) (i : Fin 4) : 0 ≤ vertexCoord y i :=
  sub_nonneg.2 (vertexMin_le y i)

theorem vertexPoint_vertexCoord (y : Fin 3 → ℝ) : vertexPoint (vertexCoord y) = y := by
  funext i
  fin_cases i <;> simp [vertexPoint, vertexCoord, vertexForm] <;> ring

theorem vertexForm_vertexPoint (a : Fin 4 → ℝ) (i : Fin 4) :
    vertexForm (vertexPoint a) i = a i - (∑ j, a j) / 4 := by
  fin_cases i <;> simp [vertexPoint, vertexForm, Fin.sum_univ_four] <;> ring

/-- At least two of the weights vanish. -/
def IsSectorVector (a : Fin 4 → ℝ) : Prop := (∀ i, 0 ≤ a i) ∧ ∃ k l, k ≠ l ∧ a k = 0 ∧ a l = 0

theorem vertexCoord_vertexPoint {a : Fin 4 → ℝ} (h : ∀ i, 0 ≤ a i) {k : Fin 4} (hk : a k = 0) :
    vertexCoord (vertexPoint a) = a := by
  have hm : vertexMin (vertexPoint a) = -(∑ j, a j) / 4 := by
    refine le_antisymm ((vertexMin_le _ k).trans_eq ?_) ?_
    · rw [vertexForm_vertexPoint, hk]
      ring
    · simp only [vertexMin, vertexForm_vertexPoint, le_min_iff]
      have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  funext i
  rw [vertexCoord, hm, vertexForm_vertexPoint]
  ring

theorem vertexPoint_eq {a : Fin 4 → ℝ} : vertexPoint a = ∑ i, a i • tetVertex i := by
  funext i
  fin_cases i <;> simp [vertexPoint, tetVertex, Fin.sum_univ_four] <;> ring

theorem mem_vertex_iff {y : Fin 3 → ℝ} :
    y ∈ LocalModel.vertex.carrier ↔ IsSectorVector (vertexCoord y) := by
  constructor
  · intro hy
    simp only [LocalModel.carrier, mem_iUnion, mem_ofPred_eq] at hy
    obtain ⟨i, j, hij, α, β, hα, hβ, rfl⟩ := hy
    have h : α • tetVertex i + β • tetVertex j = vertexPoint (Pi.single i α + Pi.single j β) := by
      rw [vertexPoint_eq]
      simp [Pi.single_apply, add_smul, Finset.sum_add_distrib]
    have hpos : ∀ k, 0 ≤ (Pi.single i α + Pi.single j β : Fin 4 → ℝ) k := fun k => by
      simp only [Pi.add_apply, Pi.single_apply]
      split_ifs <;> linarith
    obtain ⟨k, l, hkl, h1, h2, h3, h4⟩ :
        ∃ k l, k ≠ l ∧ k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j := by
      clear h hpos
      revert i j
      decide
    have hk : (Pi.single i α + Pi.single j β : Fin 4 → ℝ) k = 0 := by simp [h1, h2]
    have hl : (Pi.single i α + Pi.single j β : Fin 4 → ℝ) l = 0 := by simp [h3, h4]
    rw [h, vertexCoord_vertexPoint hpos hk]
    exact ⟨hpos, k, l, hkl, hk, hl⟩
  · rintro ⟨h, k, l, hkl, hk, hl⟩
    obtain ⟨i, j, hij, hij'⟩ : ∃ i j, i ≠ j ∧ ∀ m, m ≠ i → m ≠ j → m = k ∨ m = l := by
      clear hk hl
      revert k l
      decide
    simp only [LocalModel.carrier, mem_iUnion, mem_ofPred_eq]
    refine ⟨i, j, hij, vertexCoord y i, vertexCoord y j, h i, h j, ?_⟩
    conv_lhs => rw [← vertexPoint_vertexCoord y, vertexPoint_eq]
    rw [← Finset.sum_pair (f := fun m => vertexCoord y m • tetVertex m) hij]
    refine (Finset.sum_subset (Finset.subset_univ _) fun m _ hm => ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    rcases hij' m hm.1 hm.2 with rfl | rfl
    · rw [hk, zero_smul]
    · rw [hl, zero_smul]

theorem vertexPoint_mem {a : Fin 4 → ℝ} (h : IsSectorVector a) :
    vertexPoint a ∈ LocalModel.vertex.carrier := by
  obtain ⟨k, l, -, hk, -⟩ := h.2
  rw [mem_vertex_iff, vertexCoord_vertexPoint h.1 hk]
  exact h

theorem vertexPoint_zero : vertexPoint 0 = 0 := by
  funext i
  fin_cases i <;> simp [vertexPoint]

/-- The centre of the model. -/
def vertexZero : LocalModel.vertex.carrier :=
  ⟨0, vertexPoint_zero ▸ vertexPoint_mem ⟨fun _ => le_rfl, 0, 1, by decide, rfl, rfl⟩⟩

/-- The points with positive weights at the corners in `s` and no others. -/
def vertexSheet (s : Finset (Fin 4)) : Set LocalModel.vertex.carrier :=
  {y | ∀ i, 0 < vertexCoord y i ↔ i ∈ s}

theorem eq_of_mem_vertexSheet {s t : Finset (Fin 4)} {y : LocalModel.vertex.carrier}
    (hs : y ∈ vertexSheet s) (ht : y ∈ vertexSheet t) : s = t :=
  Finset.ext fun i => (hs i).symm.trans (ht i)

theorem isSectorVector_of_card {s : Finset (Fin 4)} (hs : s.card ≤ 2) {a : Fin 4 → ℝ}
    (h : ∀ i, 0 ≤ a i) (h' : ∀ i, i ∉ s → a i = 0) : IsSectorVector a := by
  have : 1 < (Finset.univ \ s).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ s)]
    simp
    omega
  obtain ⟨k, hk, l, hl, hkl⟩ := Finset.one_lt_card.1 this
  exact ⟨h, k, l, hkl, h' k (Finset.mem_sdiff.1 hk).2, h' l (Finset.mem_sdiff.1 hl).2⟩

theorem image_vertexSheet {s : Finset (Fin 4)} (hs : s.card ≤ 2) :
    Subtype.val '' vertexSheet s =
      {y | ∃ a : Fin 4 → ℝ, (∀ i ∈ s, 0 < a i) ∧ (∀ i, i ∉ s → a i = 0) ∧ y = vertexPoint a} := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨vertexCoord z, fun i hi => (hz i).2 hi, fun i hi => ?_,
      (vertexPoint_vertexCoord _).symm⟩
    exact le_antisymm (not_lt.1 fun h => hi ((hz i).1 h)) (vertexCoord_nonneg _ _)
  · rintro ⟨a, h, h', rfl⟩
    have hv : IsSectorVector a := isSectorVector_of_card hs (fun i => by
      by_cases hi : i ∈ s
      exacts [(h i hi).le, (h' i hi).ge]) h'
    obtain ⟨k, l, -, hk, -⟩ := hv.2
    refine ⟨⟨_, vertexPoint_mem hv⟩, fun i => ?_, rfl⟩
    show 0 < vertexCoord (vertexPoint a) i ↔ _
    rw [vertexCoord_vertexPoint hv.1 hk]
    exact ⟨fun hi => by_contra fun hn => hi.ne' (h' i hn), h i⟩

theorem convex_image_vertexSheet {s : Finset (Fin 4)} (hs : s.card ≤ 2) :
    Convex ℝ (Subtype.val '' vertexSheet s) := by
  rw [image_vertexSheet hs]
  rintro _ ⟨x, hx, hx', rfl⟩ _ ⟨y, hy, hy', rfl⟩ a b ha hb hab
  refine ⟨a • x + b • y, fun i hi => ?_, fun i hi => by simp [hx' i hi, hy' i hi], ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha
    · have : b = 1 := by linarith
      subst this
      linarith [hy i hi]
    · nlinarith [mul_pos ha (hx i hi), mul_nonneg hb (hy i hi).le]
  · funext i
    fin_cases i <;> simp [vertexPoint] <;> ring

theorem vertexZero_mem_closure {s : Finset (Fin 4)} (hs : s.card ≤ 2) :
    vertexZero ∈ closure (vertexSheet s) := by
  refine mem_closure_iff_seq_limit.2 ?_
  set u : ℝ → Fin 4 → ℝ := fun r i => if i ∈ s then r else 0
  have hc : Continuous fun r : ℝ => vertexPoint (u r) := by
    refine continuous_vertexPoint.comp (continuous_pi fun i => ?_)
    simp only [u]
    split_ifs
    exacts [continuous_id, continuous_const]
  have hmem : ∀ n : ℕ, vertexPoint (u (1 / ((n : ℝ) + 1))) ∈ Subtype.val '' vertexSheet s :=
    fun n => image_vertexSheet hs ▸ ⟨_, fun i hi => by simp only [if_pos hi]; positivity,
      fun i hi => if_neg hi, rfl⟩
  choose y hy hyv using hmem
  refine ⟨y, hy, tendsto_subtype_rng.2 ?_⟩
  simp only [hyv]
  refine (hc.tendsto' 0 _ ?_).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have : u 0 = 0 := funext fun i => by simp [u]
  rw [this, vertexPoint_zero]
  rfl

/-- The set of the corners with a positive weight. -/
theorem exists_mem_vertexSheet (y : LocalModel.vertex.carrier) :
    ∃ s : Finset (Fin 4), s.card ≤ 2 ∧ y ∈ vertexSheet s := by
  classical
  refine ⟨Finset.univ.filter fun i => 0 < vertexCoord y i, ?_, fun i => by simp⟩
  obtain ⟨-, k, l, hkl, hk, hl⟩ := mem_vertex_iff.1 y.2
  have : (Finset.univ.filter fun i => 0 < vertexCoord (y : Fin 3 → ℝ) i) ⊆
      Finset.univ \ {k, l} := fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and,
      not_or]
    exact ⟨fun h => hi.ne' (h ▸ hk), fun h => hi.ne' (h ▸ hl)⟩
  refine (Finset.card_le_card this).trans ?_
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair hkl]
  simp

/-- The points with the positive weights at the corners in `s` and perhaps at others. -/
theorem isOpen_vertexCoord_pos (s : Finset (Fin 4)) :
    IsOpen {y : LocalModel.vertex.carrier | ∀ i ∈ s, 0 < vertexCoord y i} := by
  simp only [Set.ofPred_forall]
  exact isOpen_biInter_finset fun i _ =>
    isOpen_lt continuous_const ((continuous_vertexCoord i).comp continuous_subtype_val)

/-- **Sheets with the same number of corners meet at the centre**: six sectors for the number two,
four rays for the number one. -/
theorem isFan_vertex {n : ℕ} (hn : n ≤ 2) :
    IsFan vertexZero fun s : {s : Finset (Fin 4) // s.card = n} => vertexSheet s.1 := by
  refine isFan_of_convex (fun s => convex_image_vertexSheet (s.2.trans_le hn))
    (fun s => vertexZero_mem_closure (s.2.trans_le hn))
    (fun s t y hs ht => Subtype.ext (eq_of_mem_vertexSheet hs ht)) fun s =>
      ⟨_, isOpen_vertexCoord_pos s.1, fun y hy i hi => (hy i).2 hi, ?_⟩
  rintro t ⟨y, hy, hy'⟩
  refine Subtype.ext (Finset.eq_of_subset_of_card_le (fun i hi => (hy' i).1 (hy i hi)) ?_)
  rw [s.2, t.2]

end SimplePolyhedron
