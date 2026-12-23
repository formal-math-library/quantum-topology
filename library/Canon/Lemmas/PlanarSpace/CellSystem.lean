/-
Classes of Jordan curves whose cells can be cut along crosscuts.
-/
import Canon.Lemmas.Jordan.Theta

/-!
# Systems of cells

Many arguments about the closed cells of Jordan curves in the plane use only that a cell can be cut
along a crosscut into two cells.  A *cell system* in a space is a class of Jordan curves, each with
an inside, that has this property.

## Main definitions and results

* `Jordan.IsCutOf`: the arc `L` is a crosscut of the curve `J`, and `J₁`, `J₂` are the two arcs of
  `J` between the ends of `L`.
* `Jordan.IsCellSystem`: a class of Jordan curves with insides, closed under crosscuts.
* `Jordan.DivisibleOf`: the cell of `J` can be cut by successive crosscuts into cells whose boundary
  curves have a given property.
* `Jordan.IsDecompositionOf`: a list of curves of the class bounds cells that cover the cell of `J`
  and overlap only along their boundary curves.
* `Jordan.IsDecompositionOf.cut`: cutting one cell of a decomposition along a crosscut gives a
  decomposition.
-/

open Set

namespace Jordan

section Defs

variable {E : Type*} [TopologicalSpace E]

/-- The arc `L` is a crosscut of `J` between its points `p` and `q`, for the inside given by `ins`,
and `J₁`, `J₂` are the two arcs of `J` between these points. -/
structure IsCutOf (ins : Set E → Set E) (J J₁ J₂ L : Set E) (p q : E) : Prop where
  left : IsArc J₁ p q
  right : IsArc J₂ p q
  union_eq : J₁ ∪ J₂ = J
  inter_eq : J₁ ∩ J₂ = {p, q}
  arc : IsArc L p q
  subset : L ⊆ ins J ∪ {p, q}

/-- A class `𝒥` of Jordan curves, each with an inside `ins J` that is open and forms a compact cell
together with the curve, such that crosscuts with given end points exist and cut the cell of a
curve of the class into the cells of two curves of the class. -/
structure IsCellSystem (𝒥 : Set E → Prop) (ins : Set E → Set E) : Prop where
  isJordanCurve {J : Set E} (hJ : 𝒥 J) : IsJordanCurve J
  isOpen {J : Set E} (hJ : 𝒥 J) : IsOpen (ins J)
  disjoint {J : Set E} (hJ : 𝒥 J) : Disjoint (ins J) J
  isCompact {J : Set E} (hJ : 𝒥 J) : IsCompact (ins J ∪ J)
  subset_of_isOpen {J S : Set E} (hJ : 𝒥 J) (hS : IsOpen S) (h : S ⊆ ins J ∪ J) : S ⊆ ins J
  exists_crosscut {J : Set E} (hJ : 𝒥 J) {p q : E} (hp : p ∈ J) (hq : q ∈ J) (hpq : p ≠ q) :
    ∃ L, IsArc L p q ∧ L ⊆ ins J ∪ {p, q}
  cut {J J₁ J₂ L : Set E} {p q : E} (hJ : 𝒥 J) (h : IsCutOf ins J J₁ J₂ L p q) :
    𝒥 (J₁ ∪ L) ∧ 𝒥 (J₂ ∪ L) ∧ Disjoint (ins (J₁ ∪ L)) (ins (J₂ ∪ L)) ∧
      ins J = ins (J₁ ∪ L) ∪ ins (J₂ ∪ L) ∪ (L \ {p, q})

/-- The cell of the curve `J` can be cut by successive crosscuts into cells whose boundary curves
satisfy `Φ`. -/
inductive DivisibleOf (ins : Set E → Set E) (Φ : Set E → Prop) : Set E → Prop
  | leaf {J : Set E} : Φ J → DivisibleOf ins Φ J
  | cut {J J₁ J₂ L : Set E} {p q : E} : IsCutOf ins J J₁ J₂ L p q → DivisibleOf ins Φ (J₁ ∪ L) →
      DivisibleOf ins Φ (J₂ ∪ L) → DivisibleOf ins Φ J

end Defs

section Cut

variable {E : Type*} [TopologicalSpace E] {𝒥 : Set E → Prop} {ins : Set E → Set E}
  {J J₁ J₂ L : Set E} {p q : E}

namespace IsCutOf

/-- The two arcs of the curve can be exchanged. -/
theorem symm (h : IsCutOf ins J J₁ J₂ L p q) : IsCutOf ins J J₂ J₁ L p q :=
  ⟨h.right, h.left, by rw [union_comm]; exact h.union_eq, by rw [inter_comm]; exact h.inter_eq,
    h.arc, h.subset⟩

/-- The first arc lies on the curve. -/
theorem left_subset (h : IsCutOf ins J J₁ J₂ L p q) : J₁ ⊆ J := h.union_eq ▸ subset_union_left

/-- The second arc lies on the curve. -/
theorem right_subset (h : IsCutOf ins J J₁ J₂ L p q) : J₂ ⊆ J := h.union_eq ▸ subset_union_right

/-- The first end of the crosscut lies on the curve. -/
theorem left_mem (h : IsCutOf ins J J₁ J₂ L p q) : p ∈ J := h.left_subset h.left.left_mem

/-- The second end of the crosscut lies on the curve. -/
theorem right_mem (h : IsCutOf ins J J₁ J₂ L p q) : q ∈ J := h.left_subset h.left.right_mem

/-- A crosscut lies in the cell. -/
theorem arc_subset_cell (h : IsCutOf ins J J₁ J₂ L p q) : L ⊆ ins J ∪ J := by
  intro x hx
  rcases h.subset hx with hx | hx
  · exact Or.inl hx
  · rcases hx with rfl | rfl
    · exact Or.inr h.left_mem
    · exact Or.inr h.right_mem

/-- The open crosscut lies inside the curve. -/
theorem arc_sdiff_subset (h : IsCutOf ins J J₁ J₂ L p q) : L \ {p, q} ⊆ ins J := by
  rintro x ⟨hx, hx'⟩
  rcases h.subset hx with hx | hx
  · exact hx
  · exact absurd hx hx'

end IsCutOf

namespace IsCellSystem

/-- The inside of the first of the two new curves lies inside the old one. -/
theorem ins_left_subset (hS : IsCellSystem 𝒥 ins) (hJ : 𝒥 J) (h : IsCutOf ins J J₁ J₂ L p q) :
    ins (J₁ ∪ L) ⊆ ins J := by
  rw [(hS.cut hJ h).2.2.2]
  exact subset_union_left.trans subset_union_left

/-- The cell of the first of the two new curves lies in the old cell. -/
theorem cell_left_subset (hS : IsCellSystem 𝒥 ins) (hJ : 𝒥 J) (h : IsCutOf ins J J₁ J₂ L p q) :
    ins (J₁ ∪ L) ∪ (J₁ ∪ L) ⊆ ins J ∪ J :=
  union_subset ((hS.ins_left_subset hJ h).trans subset_union_left)
    (union_subset (h.left_subset.trans subset_union_right) h.arc_subset_cell)

/-- The two cells cut off by a crosscut cover the cell. -/
theorem cell_union (hS : IsCellSystem 𝒥 ins) (hJ : 𝒥 J) (h : IsCutOf ins J J₁ J₂ L p q) :
    ins (J₁ ∪ L) ∪ (J₁ ∪ L) ∪ (ins (J₂ ∪ L) ∪ (J₂ ∪ L)) = ins J ∪ J := by
  refine Subset.antisymm
    (union_subset (hS.cell_left_subset hJ h) (hS.cell_left_subset hJ h.symm)) ?_
  rintro x (hx | hx)
  · rw [(hS.cut hJ h).2.2.2] at hx
    rcases hx with (hx | hx) | hx
    · exact Or.inl (Or.inl hx)
    · exact Or.inr (Or.inl hx)
    · exact Or.inl (Or.inr (Or.inr hx.1))
  · rw [← h.union_eq] at hx
    rcases hx with hx | hx
    · exact Or.inl (Or.inr (Or.inl hx))
    · exact Or.inr (Or.inr (Or.inl hx))

/-- The inside of one of the two new curves does not meet the cell of the other. -/
theorem disjoint_ins_cell (hS : IsCellSystem 𝒥 ins) (hJ : 𝒥 J) (h : IsCutOf ins J J₁ J₂ L p q) :
    Disjoint (ins (J₁ ∪ L)) (ins (J₂ ∪ L) ∪ (J₂ ∪ L)) := by
  rw [disjoint_left]
  rintro x hx (hx' | hx' | hx')
  · exact (hS.cut hJ h).2.2.1.le_bot ⟨hx, hx'⟩
  · exact (hS.disjoint hJ).le_bot ⟨hS.ins_left_subset hJ h hx, h.right_subset hx'⟩
  · exact (hS.disjoint (hS.cut hJ h).1).le_bot ⟨hx, Or.inr hx'⟩

end IsCellSystem

/-! ### Divisibility -/

/-- Cells of a subdivision may be subdivided further. -/
theorem DivisibleOf.bind {Φ Ψ : Set E → Prop} (hS : IsCellSystem 𝒥 ins) (hJ : 𝒥 J)
    (h : DivisibleOf ins Φ J)
    (hΦ : ∀ K, 𝒥 K → ins K ∪ K ⊆ ins J ∪ J → Φ K → DivisibleOf ins Ψ K) : DivisibleOf ins Ψ J := by
  induction h with
  | leaf hΦJ => exact hΦ _ hJ Subset.rfl hΦJ
  | cut hc _ _ ih₁ ih₂ =>
    exact DivisibleOf.cut hc
      (ih₁ (hS.cut hJ hc).1 fun K hK hsub hΦK =>
        hΦ K hK (hsub.trans (hS.cell_left_subset hJ hc)) hΦK)
      (ih₂ (hS.cut hJ hc).2.1 fun K hK hsub hΦK =>
        hΦ K hK (hsub.trans (hS.cell_left_subset hJ hc.symm)) hΦK)

/-- The property of the final cells may be weakened, using that they lie in the original cell. -/
theorem DivisibleOf.mono {Φ Ψ : Set E → Prop} (hS : IsCellSystem 𝒥 ins) (hJ : 𝒥 J)
    (h : DivisibleOf ins Φ J) (hΦ : ∀ K, 𝒥 K → ins K ∪ K ⊆ ins J ∪ J → Φ K → Ψ K) :
    DivisibleOf ins Ψ J :=
  h.bind hS hJ fun K hK hsub hΦK => DivisibleOf.leaf (hΦ K hK hsub hΦK)

/-! ### Decompositions into cells -/

/-- The curves of the list `l` belong to the class, their cells cover the cell of `J`, and the
inside of each does not meet the cell of any other. -/
def IsDecompositionOf (𝒥 : Set E → Prop) (ins : Set E → Set E) (J : Set E) (l : List (Set E)) :
    Prop :=
  (∀ K ∈ l, 𝒥 K) ∧ ⋃ K ∈ l, (ins K ∪ K) = ins J ∪ J ∧
    l.Pairwise fun K K' => Disjoint (ins K) (ins K' ∪ K') ∧ Disjoint (ins K') (ins K ∪ K)

omit [TopologicalSpace E] in
/-- The decomposition with one cell. -/
theorem isDecompositionOf_singleton (hJ : 𝒥 J) : IsDecompositionOf 𝒥 ins J [J] := by
  refine ⟨fun K hK => ?_, ?_, List.pairwise_singleton _ _⟩
  · rw [List.mem_singleton] at hK
    exact hK ▸ hJ
  · simp

omit [TopologicalSpace E] in
/-- The cells of a decomposition lie in the cell. -/
theorem IsDecompositionOf.cell_subset {l : List (Set E)} (h : IsDecompositionOf 𝒥 ins J l)
    {K : Set E} (hK : K ∈ l) : ins K ∪ K ⊆ ins J ∪ J := by
  rw [← h.2.1]
  exact subset_biUnion_of_mem (u := fun K : Set E => ins K ∪ K) hK

/-- Cutting one cell of a decomposition along a crosscut gives a decomposition. -/
theorem IsDecompositionOf.cut {l₁ l₂ : List (Set E)} {K K₁ K₂ : Set E} (hS : IsCellSystem 𝒥 ins)
    (h : IsDecompositionOf 𝒥 ins J (l₁ ++ K :: l₂)) (hc : IsCutOf ins K K₁ K₂ L p q) :
    IsDecompositionOf 𝒥 ins J (l₁ ++ (K₁ ∪ L) :: (K₂ ∪ L) :: l₂) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hK : 𝒥 K := h1 K (by simp)
  refine ⟨fun K' hK' => ?_, ?_, ?_⟩
  · simp only [List.mem_append, List.mem_cons] at hK' h1
    rcases hK' with hK' | rfl | rfl | hK'
    · exact h1 K' (Or.inl hK')
    · exact (hS.cut hK hc).1
    · exact (hS.cut hK hc).2.1
    · exact h1 K' (Or.inr (Or.inr hK'))
  · rw [← h2]
    ext x
    simp only [List.mem_append, List.mem_cons, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨K', hK' | rfl | rfl | hK', hx⟩
      · exact ⟨K', Or.inl hK', hx⟩
      · exact ⟨K, Or.inr (Or.inl rfl), hS.cell_left_subset hK hc hx⟩
      · exact ⟨K, Or.inr (Or.inl rfl), hS.cell_left_subset hK hc.symm hx⟩
      · exact ⟨K', Or.inr (Or.inr hK'), hx⟩
    · rintro ⟨K', hK' | rfl | hK', hx⟩
      · exact ⟨K', Or.inl hK', hx⟩
      · rw [← hS.cell_union hK hc] at hx
        rcases hx with hx | hx
        · exact ⟨_, Or.inr (Or.inl rfl), hx⟩
        · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), hx⟩
      · exact ⟨K', Or.inr (Or.inr (Or.inr hK')), hx⟩
  · rw [List.pairwise_append] at h3 ⊢
    obtain ⟨h31, h32, h33⟩ := h3
    rw [List.pairwise_cons] at h32
    obtain ⟨h321, h322⟩ := h32
    refine ⟨h31, ?_, ?_⟩
    · rw [List.pairwise_cons, List.pairwise_cons]
      refine ⟨?_, ⟨fun K' hK' => ?_, h322⟩⟩
      · intro K' hK'
        rw [List.mem_cons] at hK'
        rcases hK' with rfl | hK'
        · exact ⟨hS.disjoint_ins_cell hK hc, by
            simpa only [union_comm] using hS.disjoint_ins_cell hK hc.symm⟩
        · exact ⟨(h321 K' hK').1.mono_left (hS.ins_left_subset hK hc),
            (h321 K' hK').2.mono_right (hS.cell_left_subset hK hc)⟩
      · exact ⟨(h321 K' hK').1.mono_left (hS.ins_left_subset hK hc.symm),
          (h321 K' hK').2.mono_right (hS.cell_left_subset hK hc.symm)⟩
    · intro A hA B hB
      simp only [List.mem_cons] at hB
      rcases hB with rfl | rfl | hB
      · exact ⟨(h33 A hA K (List.mem_cons_self ..)).1.mono_right (hS.cell_left_subset hK hc),
          (h33 A hA K (List.mem_cons_self ..)).2.mono_left (hS.ins_left_subset hK hc)⟩
      · exact ⟨(h33 A hA K (List.mem_cons_self ..)).1.mono_right (hS.cell_left_subset hK hc.symm),
          (h33 A hA K (List.mem_cons_self ..)).2.mono_left (hS.ins_left_subset hK hc.symm)⟩
      · exact h33 A hA B (List.mem_cons_of_mem _ hB)

end Cut

end Jordan
