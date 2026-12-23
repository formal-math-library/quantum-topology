/-
The pairs of pants of a surface triangulated by a pants pattern, as subsets of the surface.
-/
import Canon.Lemmas.Surface.IdealRealization.Cusp
import Canon.Lemmas.Surface.IdealRealization.PantsWalls
import Canon.Lemmas.Surface.PuncturedFacewise

/-!
# The pairs of pants of a surface triangulated by a pants pattern

Let `T` be a triangulation of the surface `S` by the pattern `Q` of pairs of pants, and `μ c` the
mass at the vertex of the pants curve `c`
(`Surface.PuncturedIdealTriangulation.exists_pantsWalls`): the curve `c` is `{z | μ c z = 1}` and
`{z | 1 / 2 < μ c z}` is its collar.

* `Surface.PuncturedIdealTriangulation.pantsInterior`: the interior of a pair of pants, the
  points of its five triangles off the pants curves.
* `Surface.PuncturedIdealTriangulation.pantsCollar`: a pair of pants with the collars of its
  three curves.
* `Surface.PuncturedIdealTriangulation.frontArc`: the label of the front arc of a pair of pants
  between two of its ports.
* `Surface.PuncturedIdealTriangulation.isOpen_pantsInterior`,
  `Surface.PuncturedIdealTriangulation.closure_pantsInterior_subset`: the interior of a pair of
  pants is open, and its closure adds only points of the pants curves.
* `Surface.PuncturedIdealTriangulation.exists_curve_eq_of_mem_pantsInterior`,
  `Surface.PuncturedIdealTriangulation.faceMap_mem_pantsCollar`: a point of a pair of pants has
  mass only at its three curves, and lies in the pair of pants with its collars.
* `Surface.PuncturedIdealTriangulation.mem_pantsCollar_of_forall_mem_iUnion`: a path inside
  the collars does not leave a pair of pants with its collars.
-/

open Set

namespace Surface

namespace PuncturedIdealTriangulation

variable {P Γ : Type*} {S : Type*} [TopologicalSpace S] {V : Set S}

/-- The interior of the pair of pants `p`: the points of its five triangles off the pants
curves (`μ c` the mass at the curve `c`). -/
def pantsInterior (T : PuncturedIdealTriangulation S V (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool))
    (μ : Γ → S → ℝ) (p : P) : Set S :=
  {z | (∃ f x, T.faceMap (p, f) x = z) ∧ ∀ c, μ c z ≠ 1}

/-- The pair of pants `p` with the collars of its three curves. -/
def pantsCollar (T : PuncturedIdealTriangulation S V (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool))
    (Q : PantsPattern P Γ) (μ : Γ → S → ℝ) (p : P) : Set S :=
  T.pantsInterior μ p ∪ ⋃ j, {z | 1 / 2 < μ (Q.curve p j) z}

/-- The label of the front arc of the pair of pants `p` between the ports `i` and `k`: the
front arc from the port `i` to the port `i + 1` if `k = i + 1`, the front arc from the port `k`
to the port `i` otherwise. -/
def frontArc (p : P) (i k : Fin 3) : Γ ⊕ P × Fin 3 × Bool :=
  .inr (p, if k = i + 1 then i else k, false)

variable {T : PuncturedIdealTriangulation S V (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)}
  {Q : PantsPattern P Γ} {μ : Γ → S → ℝ} {p : P}

/-- The interior of a pair of pants lies in the pair of pants with its collars. -/
theorem pantsInterior_subset_pantsCollar : T.pantsInterior μ p ⊆ T.pantsCollar Q μ p :=
  subset_union_left

/-- The collar of a curve of a pair of pants lies in the pair of pants with its collars. -/
theorem setOf_lt_subset_pantsCollar (j : Fin 3) :
    {z | 1 / 2 < μ (Q.curve p j) z} ⊆ T.pantsCollar Q μ p :=
  (subset_iUnion (fun j => {z | 1 / 2 < μ (Q.curve p j) z}) j).trans subset_union_right

/-- A pair of pants with its collars lies in the union of its interior and all the collars. -/
theorem pantsCollar_subset : T.pantsCollar Q μ p ⊆ T.pantsInterior μ p ∪ ⋃ c, {z | 1 / 2 < μ c z} :=
  union_subset_union_right _ (iUnion_subset fun j =>
    subset_iUnion (fun c => {z | 1 / 2 < μ c z}) (Q.curve p j))

/-! ### The pairs of pants as open sets -/

section Mass

variable [DecidableEq Γ]
  (T : PuncturedIdealTriangulation S V (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool))
  {Q : PantsPattern P Γ} {μ : Γ → S → ℝ}
  (hμ : ∀ c f x, μ c (T.faceMap f x) = ∑ k, if Q.vert f k = c then (x : Fin 3 → ℝ) k else 0)

include hμ

/-- The mass at a pants curve is continuous. -/
theorem continuous_of_mass (c : Γ) : Continuous (μ c) := by
  have h : Continuous fun z => μ c (T.toHomeomorph z) := by
    refine ClosedRealization.isQuotientMap_mk.continuous_iff.2 ?_
    change Continuous fun a : (_ : P × (Bool ⊕ Fin 3)) × stdSimplex ℝ (Fin 3) =>
      μ c (T.faceMap a.1 a.2)
    simp only [hμ]
    refine continuous_sigma fun f => continuous_finsetSum _ fun k _ => ?_
    by_cases hk : Q.vert f k = c
    · simp only [hk, if_true]
      exact (continuous_apply k).comp continuous_subtype_val
    · simp only [hk, if_false]
      exact continuous_const
  exact (h.comp T.toHomeomorph.symm.continuous).congr fun z => by simp

/-- The masses of a point at two pants curves add up to at most `1`. -/
theorem add_le_one_of_mass {c c' : Γ} (h : c ≠ c') (z : S) : μ c z + μ c' z ≤ 1 := by
  obtain ⟨f, x, rfl⟩ := T.exists_faceMap_eq z
  rw [hμ, hμ, ← Finset.sum_add_distrib]
  have h1 : ∑ k, (x : Fin 3 → ℝ) k = 1 := x.2.2
  rw [← h1]
  refine Finset.sum_le_sum fun k _ => ?_
  have h0 : 0 ≤ (x : Fin 3 → ℝ) k := x.2.1 k
  by_cases hk : Q.vert f k = c
  · rw [if_pos hk, if_neg (fun h' => h (hk.symm.trans h')), add_zero]
  · rw [if_neg hk, zero_add]
    split_ifs
    · exact le_rfl
    · exact h0

/-- A point of a triangle of the pair of pants `p` has positive mass only at the curves of
`p`. -/
theorem exists_curve_eq_of_pos_mass {p : P} {f : Bool ⊕ Fin 3} {x : stdSimplex ℝ (Fin 3)}
    {d : Γ} (hd : 0 < μ d (T.faceMap (p, f) x)) : ∃ j, Q.curve p j = d := by
  rw [hμ] at hd
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd.ne'
  have hv : Q.vert (p, f) k = d := by
    by_contra h
    exact hk (if_neg h)
  exact ⟨_, by rw [← hv, PantsPattern.vert_eq]⟩

/-- A point of the interior of the pair of pants `p` has positive mass only at the curves of
`p`. -/
theorem exists_curve_eq_of_mem_pantsInterior {p : P} {z : S} (hz : z ∈ T.pantsInterior μ p)
    {d : Γ} (hd : 0 < μ d z) : ∃ j, Q.curve p j = d := by
  obtain ⟨⟨f, x, rfl⟩, -⟩ := hz
  exact T.exists_curve_eq_of_pos_mass hμ hd

/-- The five triangles of a pair of pants lie in the pair of pants with its collars. -/
theorem faceMap_mem_pantsCollar (p : P) (f : Bool ⊕ Fin 3) (x : stdSimplex ℝ (Fin 3)) :
    T.faceMap (p, f) x ∈ T.pantsCollar Q μ p := by
  by_cases h : ∃ c, μ c (T.faceMap (p, f) x) = 1
  · obtain ⟨c, hc⟩ := h
    obtain ⟨j, rfl⟩ := T.exists_curve_eq_of_pos_mass hμ (d := c) (by rw [hc]; exact one_pos)
    refine setOf_lt_subset_pantsCollar j ?_
    change 1 / 2 < μ (Q.curve p j) (T.faceMap (p, f) x)
    rw [hc]
    norm_num
  · exact Or.inl ⟨⟨f, x, rfl⟩, fun c hc => h ⟨c, hc⟩⟩

/-- A path inside the collars which starts in a pair of pants with its collars ends in it. -/
theorem mem_pantsCollar_of_forall_mem_iUnion {p : P} {a b : S} (q : Path a b)
    (hq : ∀ t, q t ∈ ⋃ c, {z : S | 1 / 2 < μ c z}) (ha : a ∈ T.pantsCollar Q μ p) :
    b ∈ T.pantsCollar Q μ p := by
  -- the path stays in the collar in which it starts
  obtain ⟨c, hc⟩ := mem_iUnion.1 (hq 0)
  have hc0 : 1 / 2 < μ c a := by simpa using hc
  have hopen : ∀ c', IsOpen {t : unitInterval | 1 / 2 < μ c' (q t)} := fun c' =>
    isOpen_lt continuous_const ((T.continuous_of_mass hμ c').comp q.continuous)
  have hcompl : {t : unitInterval | 1 / 2 < μ c (q t)}ᶜ =
      ⋃ c' ∈ {c' : Γ | c' ≠ c}, {t : unitInterval | 1 / 2 < μ c' (q t)} := by
    ext t
    constructor
    · intro ht
      obtain ⟨c', hc'⟩ := mem_iUnion.1 (hq t)
      exact mem_iUnion₂.2 ⟨c', fun h => ht (h ▸ hc'), hc'⟩
    · intro ht ht'
      obtain ⟨c', hne, hc'⟩ := mem_iUnion₂.1 ht
      have h1 := T.add_le_one_of_mass hμ hne (q t)
      have h2 : 1 / 2 < μ c' (q t) := hc'
      have h3 : 1 / 2 < μ c (q t) := ht'
      linarith
  have hclopen : IsClopen {t : unitInterval | 1 / 2 < μ c (q t)} :=
    ⟨isOpen_compl_iff.1 (hcompl ▸ isOpen_biUnion fun c' _ => hopen c'), hopen c⟩
  have huniv := hclopen.eq_univ ⟨0, by simpa using hc0⟩
  have hb : 1 / 2 < μ c b := by
    have h1 : (1 : unitInterval) ∈ {t : unitInterval | 1 / 2 < μ c (q t)} := huniv ▸ mem_univ _
    simpa using h1
  -- this collar is one of the three collars of the pair of pants
  have hj : ∃ j, Q.curve p j = c := by
    rcases ha with ha | ha
    · exact T.exists_curve_eq_of_mem_pantsInterior hμ ha (by linarith)
    · obtain ⟨j, hj⟩ := mem_iUnion.1 ha
      refine ⟨j, ?_⟩
      by_contra hne
      have h1 := T.add_le_one_of_mass hμ hne a
      have h2 : 1 / 2 < μ (Q.curve p j) a := hj
      linarith
  obtain ⟨j, rfl⟩ := hj
  exact setOf_lt_subset_pantsCollar j hb

end Mass

section Interior

variable [DecidableEq Γ] [Finite Γ]
  (T : PuncturedIdealTriangulation S V (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool))
  (Q : PantsPattern P Γ) (hT : T.side = Q.side) {μ : Γ → S → ℝ}
  (hμ : ∀ c f x, μ c (T.faceMap f x) = ∑ k, if Q.vert f k = c then (x : Fin 3 → ℝ) k else 0)

include hT hμ

/-- A continuous function which does not vanish on the interior of the pair of pants `p`, and
vanishes on the pants curves and on the triangles of the other pairs of pants: on the triangles
of `p`, the product of the numbers `1 - μ c` over the pants curves `c`. -/
private theorem exists_continuous_ne_zero (p : P) :
    ∃ ν : S → ℝ, Continuous ν ∧ (∀ z ∈ T.pantsInterior μ p, ν z ≠ 0) ∧
      ∀ f x, ν (T.faceMap f x) ≠ 0 → f.1 = p ∧ ∀ c, μ c (T.faceMap f x) ≠ 1 := by
  classical
  cases nonempty_fintype Γ
  have hcont : ∀ f : P × (Bool ⊕ Fin 3), Continuous fun q : Unit × stdSimplex ℝ (Fin 3) =>
      if f.1 = p then ∏ c, (1 - μ c (T.faceMap f q.2)) else 0 := by
    intro f
    split_ifs
    · refine continuous_finsetProd _ fun c _ => continuous_const.sub ?_
      simp only [hμ]
      refine continuous_finsetSum _ fun k _ => ?_
      split_ifs
      · exact (continuous_apply k).comp (continuous_subtype_val.comp continuous_snd)
      · exact continuous_const
    · exact continuous_const
  -- two glued points lie in the same pair of pants, or on a pants curve
  have hglue : ∀ a b : (_ : P × (Bool ⊕ Fin 3)) × stdSimplex ℝ (Fin 3),
      ClosedSideGlued T.side a b →
      (if a.1.1 = p then ∏ c, (1 - μ c (T.faceMap a.1 a.2)) else 0) =
        if b.1.1 = p then ∏ c, (1 - μ c (T.faceMap b.1 b.2)) else 0 := by
    intro a b hab
    have hz : T.faceMap a.1 a.2 = T.faceMap b.1 b.2 :=
      congrArg T.toHomeomorph (ClosedRealization.mk_eq_mk_of_glued hab)
    obtain ⟨k, l, -, hside, hp, -, -, -⟩ := hab
    rw [hT] at hside
    rcases PantsPattern.side_eq_side_iff.1 hside with ⟨j, j', e1, -, -⟩ | ⟨e1, -⟩
    · have h1 : μ (Q.curve a.1.1 j) (T.faceMap a.1 a.2) = 1 := by
        have h3 : ∑ i, (a.2 : Fin 3 → ℝ) i = 1 := a.2.2.2
        rw [IdealRealization.sum_cyclic _ k, hp, add_zero] at h3
        rw [hμ, IdealRealization.sum_cyclic _ k, hp, PantsPattern.vert_eq,
          PantsPattern.vert_eq, (PantsPattern.localPort_of_localSide_eq_inl _ _ k j e1).1,
          (PantsPattern.localPort_of_localSide_eq_inl _ _ k j e1).2, if_pos rfl, if_pos rfl]
        simpa using h3
      have h0 : ∏ c, (1 - μ c (T.faceMap a.1 a.2)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (Q.curve a.1.1 j)) (by rw [h1, sub_self])
      rw [← hz, h0, ite_self, ite_self]
    · rw [← hz, e1]
  obtain ⟨Φ, hΦ, hΦf⟩ := T.exists_continuous_prod_of_faces (Y := Unit)
    (fun _ f x => if f.1 = p then ∏ c, (1 - μ c (T.faceMap f x)) else 0) hcont
    fun _ a b hab => hglue a b hab
  refine ⟨fun z => Φ ((), z), hΦ.comp (continuous_const.prodMk continuous_id), ?_,
    fun f x h => ?_⟩
  · rintro _ ⟨⟨f, x, rfl⟩, hz⟩
    change Φ ((), T.faceMap (p, f) x) ≠ 0
    rw [hΦf, if_pos rfl]
    exact Finset.prod_ne_zero_iff.2 fun c _ => sub_ne_zero.2 (hz c).symm
  · change Φ ((), T.faceMap f x) ≠ 0 at h
    rw [hΦf] at h
    have hf : f.1 = p := by
      by_contra hne
      exact h (if_neg hne)
    rw [if_pos hf] at h
    exact ⟨hf, fun c hc => h (Finset.prod_eq_zero (Finset.mem_univ c) (by rw [hc, sub_self]))⟩

/-- The interior of a pair of pants is open. -/
theorem isOpen_pantsInterior (p : P) : IsOpen (T.pantsInterior μ p) := by
  obtain ⟨ν, hν, h1, h2⟩ := exists_continuous_ne_zero T Q hT hμ p
  have key : T.pantsInterior μ p = {z | ν z ≠ 0} := by
    refine Subset.antisymm h1 fun z hz => ?_
    obtain ⟨f, x, rfl⟩ := T.exists_faceMap_eq z
    obtain ⟨hf, hc⟩ := h2 f x hz
    exact ⟨⟨f.2, x, by rw [← hf]⟩, hc⟩
  rw [key]
  exact isOpen_ne_fun hν continuous_const

/-- The closure of the interior of a pair of pants adds only points of the pants curves. -/
theorem closure_pantsInterior_subset (p : P) :
    closure (T.pantsInterior μ p) ⊆ T.pantsInterior μ p ∪ ⋃ c, {z | μ c z = 1} := by
  intro z hz
  by_cases hc : ∃ c, μ c z = 1
  · obtain ⟨c, hc⟩ := hc
    exact Or.inr (mem_iUnion.2 ⟨c, hc⟩)
  · -- off the curves the point lies in the interior of a pair of pants, which meets that of `p`
    left
    obtain ⟨f, x, rfl⟩ := T.exists_faceMap_eq z
    have hmem : T.faceMap f x ∈ T.pantsInterior μ f.1 :=
      ⟨⟨f.2, x, rfl⟩, fun c h => hc ⟨c, h⟩⟩
    obtain ⟨w, ⟨⟨g, y, rfl⟩, -⟩, hw⟩ :=
      mem_closure_iff.1 hz _ (T.isOpen_pantsInterior Q hT hμ f.1) hmem
    obtain ⟨ν, -, h1, h2⟩ := exists_continuous_ne_zero T Q hT hμ p
    have hf : f.1 = p := (h2 (f.1, g) y (h1 _ hw)).1
    rw [← hf]
    exact hmem

end Interior

end PuncturedIdealTriangulation

end Surface
