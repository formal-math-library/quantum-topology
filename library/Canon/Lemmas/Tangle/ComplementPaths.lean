/-
Paths in the complement of a tangle that are homotopic along segments, and the complement of the
vertical strands.
-/
import Canon.Tangle.Complement
import Canon.Lemmas.Tangle.StrandExamples
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Paths in the complement of a tangle

A loop in a set of points of space, all of whose points can be joined to the base point by
segments in the set, is homotopic to the constant loop; two paths with the same end points whose
points at equal times can be joined by segments in the set are homotopic, for instance two paths
in a convex part of the set; and a continuous map of space carries homotopic paths to homotopic
paths. The complement of the vertical strands consists of the points of the box off the vertical
lines in the plane `y = 0` over the points of the strands.
-/

open Set unitInterval

noncomputable section

namespace TangleB

/-- The segment from a point to itself is constant. -/
theorem segPoint_self (x : ℝ × ℝ × ℝ) (t : ℝ) : segPoint x x t = x := by
  ext <;> simp [segPoint] <;> ring

/-- A loop in a set `S`, all of whose points can be joined to the base point by segments in
`S`, is homotopic to the constant loop. -/
theorem homotopic_refl_of_segPoint_mem {S : Set (ℝ × ℝ × ℝ)} {x : S} (γ : Path x x)
    (h : ∀ t s : I, segPoint (γ t).1 x.1 s ∈ S) : γ.Homotopic (Path.refl x) := by
  refine ⟨{ toFun := fun q => ⟨segPoint (γ q.2).1 x.1 q.1, h q.2 q.1⟩
            continuous_toFun := ?_
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · refine Continuous.subtype_mk ?_ _
    unfold segPoint
    fun_prop
  · intro t
    ext <;> simp [segPoint]
  · intro t
    ext <;> simp [segPoint]
  · intro s t ht
    rcases ht with rfl | rfl
    · apply Subtype.ext
      simp [segPoint_self]
    · apply Subtype.ext
      simp [segPoint_self]

/-- Two paths in a set `S` with the same end points, such that the segments between their
points at equal times lie in `S`, are homotopic. -/
theorem homotopic_of_segPoint_mem {S : Set (ℝ × ℝ × ℝ)} {x y : S} (γ₁ γ₂ : Path x y)
    (h : ∀ t s : I, segPoint (γ₁ t).1 (γ₂ t).1 s ∈ S) : γ₁.Homotopic γ₂ := by
  refine ⟨{ toFun := fun q => ⟨segPoint (γ₁ q.2).1 (γ₂ q.2).1 q.1, h q.2 q.1⟩
            continuous_toFun := ?_
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · refine Continuous.subtype_mk ?_ _
    unfold segPoint
    fun_prop
  · intro t
    ext <;> simp [segPoint]
  · intro t
    ext <;> simp [segPoint]
  · intro s t ht
    rcases ht with rfl | rfl
    · apply Subtype.ext
      simp [segPoint_self]
    · apply Subtype.ext
      simp [segPoint_self]

/-- A point of a segment, as a convex combination of its end points. -/
theorem segPoint_eq_smul (x y : ℝ × ℝ × ℝ) (t : ℝ) : segPoint x y t = (1 - t) • x + t • y := by
  ext <;> simp [segPoint]

/-- The points of a segment between two points of a convex set lie in the set. -/
theorem segPoint_mem_of_convex {K : Set (ℝ × ℝ × ℝ)} (hK : Convex ℝ K) {x y : ℝ × ℝ × ℝ}
    (hx : x ∈ K) (hy : y ∈ K) (t : I) : segPoint x y t ∈ K := by
  rw [segPoint_eq_smul]
  exact hK hx hy (sub_nonneg.2 t.2.2) t.2.1 (by ring)

/-- Two paths with the same end points in a convex subset of a set `S` are homotopic in `S`. -/
theorem homotopic_of_mem_convex {S K : Set (ℝ × ℝ × ℝ)} (hK : Convex ℝ K) (hKS : K ⊆ S)
    {x y : S} (γ₁ γ₂ : Path x y) (h₁ : ∀ t, (γ₁ t).1 ∈ K) (h₂ : ∀ t, (γ₂ t).1 ∈ K) :
    γ₁.Homotopic γ₂ :=
  homotopic_of_segPoint_mem γ₁ γ₂ fun t s => hKS (by
    rw [segPoint_eq_smul]
    exact hK (h₁ t) (h₂ t) (sub_nonneg.2 s.2.2) s.2.1 (by ring))

/-- The images of two homotopic paths under a continuous map of space that maps the set `S`
into the set `S'` are homotopic in `S'`. -/
theorem homotopic_of_comp {S S' : Set (ℝ × ℝ × ℝ)} {x y : S} {x' y' : S'} {γ₁ γ₂ : Path x y}
    {δ₁ δ₂ : Path x' y'} {F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hF : Continuous F)
    (hFS : ∀ q ∈ S, F q ∈ S') (h : γ₁.Homotopic γ₂) (h₁ : ∀ t, (δ₁ t).1 = F (γ₁ t).1)
    (h₂ : ∀ t, (δ₂ t).1 = F (γ₂ t).1) : δ₁.Homotopic δ₂ := by
  obtain ⟨H⟩ := h
  refine ⟨{ toFun := fun q => ⟨F (H q).1, hFS _ (H q).2⟩
            continuous_toFun := ?_
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · exact Continuous.subtype_mk (hF.comp (continuous_subtype_val.comp H.continuous)) _
  · intro t
    apply Subtype.ext
    simp [h₁]
  · intro t
    apply Subtype.ext
    simp [h₂]
  · intro s t ht
    rcases ht with rfl | rfl
    · apply Subtype.ext
      show F (H (s, 0)).1 = ((δ₁ : C(I, S')) 0 : ℝ × ℝ × ℝ)
      rw [H.source]
      have := h₁ 0
      rw [γ₁.source] at this
      rw [← this]
      rfl
    · apply Subtype.ext
      show F (H (s, 1)).1 = ((δ₁ : C(I, S')) 1 : ℝ × ℝ × ℝ)
      rw [H.target]
      have := h₁ 1
      rw [γ₁.target] at this
      rw [← this]
      rfl

/-- The points of a concatenation of two paths lie in a set that contains the points of both. -/
theorem trans_mem {X : Type*} [TopologicalSpace X] {x y z : X} {γ : Path x y} {γ' : Path y z}
    {s : Set X} (h : ∀ t, γ t ∈ s) (h' : ∀ t, γ' t ∈ s) (t : I) : (γ.trans γ') t ∈ s := by
  rw [Path.trans_apply]
  split_ifs
  · exact h _
  · exact h' _

/-- If two pairs of paths in two sets correspond under a map of space, so do their
concatenations. -/
theorem trans_val_eq {S S' : Set (ℝ × ℝ × ℝ)} {x y z : S} {x' y' z' : S'} {γ : Path x y}
    {γ' : Path y z} {δ : Path x' y'} {δ' : Path y' z'} {F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (h : ∀ t, (δ t).1 = F (γ t).1) (h' : ∀ t, (δ' t).1 = F (γ' t).1) (t : I) :
    ((δ.trans δ') t).1 = F ((γ.trans γ') t).1 := by
  simp only [Path.trans_apply]
  split_ifs
  · exact h _
  · exact h' _

section Vertical

variable {n : ℕ} (h : ℝ) (hh : 0 < h) (p : Fin n → ℝ) (hp : Function.Injective p)
  (hpw : ∀ i, p i ∈ Ioo (0 : ℝ) 1)

/-- The vertical strands lie in the plane `y = 0`. -/
theorem verticalStrands_carrier_snd {q : ℝ × ℝ × ℝ}
    (hq : q ∈ (verticalStrands 1 h one_pos hh p hp hpw).carrier) : q.2.1 = 0 := by
  rcases hq with hm | hm
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    obtain ⟨t, -, rfl⟩ := hi
    rw [verticalStrands_arc]
  · obtain ⟨j, -⟩ := mem_iUnion.1 hm
    exact j.elim0

/-- The complement of the vertical strands: the points of the box that do not lie in the plane
`y = 0` over one of the points `p i`. -/
theorem mem_complement_verticalStrands_iff {q : ℝ × ℝ × ℝ} :
    q ∈ (verticalStrands 1 h one_pos hh p hp hpw).complement ↔
      q ∈ Icc (0 : ℝ) 1 ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) h) ∧ ¬(q.2.1 = 0 ∧ ∃ i, q.1 = p i) := by
  constructor
  · rintro ⟨hq', hn⟩
    have hq : q ∈ Icc (0 : ℝ) 1 ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) h) := hq'
    refine ⟨hq, fun ⟨h0, i, hi⟩ => hn (Or.inl (mem_iUnion.2 ⟨i, 1 - q.2.2 / h, ⟨?_, ?_⟩, ?_⟩))⟩
    · have := div_le_one_of_le₀ hq.2.2.2 hh.le
      linarith
    · have := div_nonneg hq.2.2.1 hh.le
      linarith
    · rw [verticalStrands_arc]
      ext
      · exact hi.symm
      · exact h0.symm
      · show h * (1 - (1 - q.2.2 / h)) = q.2.2
        field_simp
        ring
  · rintro ⟨hq, hn⟩
    refine ⟨hq, fun hm => hn ⟨verticalStrands_carrier_snd h hh p hp hpw hm, ?_⟩⟩
    rcases hm with hm | hm
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      obtain ⟨t, -, rfl⟩ := hi
      exact ⟨i, by rw [verticalStrands_arc]⟩
    · obtain ⟨j, -⟩ := mem_iUnion.1 hm
      exact j.elim0

end Vertical

end TangleB
