import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.Connected
import Canon.Other.Proofs.Lemmas.FiniteType.LieWeight.VertexForm

/-!
# Evaluations of Jacobi diagrams as sums over labellings

The value of a diagram is a sum over labellings of its ends by basis vectors. For diagrams obtained
by rewiring, the sums differ only in the value of the vertex and leg forms and a rearrangement sign.
-/

namespace Canon.FiniteType

open Module

theorem sum_eq_zero_of_pair {α I M : Type*} [Fintype α] [DecidableEq α] [Fintype I]
    [AddCommMonoid M] {x y : α} (hxy : x ≠ y) (Z : (α → I) → M)
    (h : ∀ i, ∑ a, ∑ c, Z (Function.update (Function.update i x a) y c) = 0) :
    ∑ i, Z i = 0 := by
  classical
  let r : (α → I) → ({z // z ≠ x ∧ z ≠ y} → I) := fun i z => i z
  rw [← Finset.sum_fiberwise Finset.univ r Z]
  refine Finset.sum_eq_zero fun j _ => ?_
  rcases (Finset.univ.filter fun i => r i = j).eq_empty_or_nonempty with he | ⟨i₀, hi₀⟩
  · rw [he, Finset.sum_empty]
  · refine Eq.trans ?_ (h i₀)
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_nbij' (fun i => (i x, i y))
      (fun q => Function.update (Function.update i₀ x q.1) y q.2) (fun _ _ => Finset.mem_univ _)
      ?_ ?_ ?_ ?_
    · intro q _
      simp only [Finset.mem_filter_univ] at hi₀ ⊢
      rw [← hi₀]
      funext z
      simp [r, z.2.1, z.2.2]
    · intro i hi
      simp only [Finset.mem_filter_univ] at hi₀ hi
      funext z
      by_cases hzy : z = y
      · simp [hzy]
      · by_cases hzx : z = x
        · simp [hzx, hxy]
        · simpa [hzx, hzy, r] using congrFun (hi₀.trans hi.symm) ⟨z, hzx, hzy⟩
    · intro q _
      simp [hxy]
    · intro i hi
      simp only [Finset.mem_filter_univ] at hi₀ hi
      congr 1
      funext z
      by_cases hzy : z = y
      · simp [hzy]
      · by_cases hzx : z = x
        · simp [hzx, hxy]
        · simpa [hzx, hzy, r] using congrFun (hi.trans hi₀.symm) ⟨z, hzx, hzy⟩

namespace JacobiDiagram

variable {X : Skeleton} {C : Type*} (D : JacobiDiagram X C)
  {K L : Type*} [Field K] [AddCommGroup L] [Module K L] {g : LieSuperalgebra K L}
  {B : LinearMap.BilinForm K L} {k : ℕ} (o : Fin k ≃ (Σ x, Fin (D.numPoints x)) ⊕ Fin D.numLegs)

/-- The place of an end in the row. -/
def rowRank (a : D.Ends) : ℕ := (D.rowEquiv o).symm a

theorem rowRank_vertexEnd (w : Fin D.numVertices) (i : Fin 3) :
    D.rowRank o (vertexEnd w i) = 3 * w + i := by
  simp [rowRank, rowEquiv]
  omega

theorem rowRank_outer (q : Fin k) : D.rowRank o (.inr (o q)) = D.numVertices * 3 + q := by
  simp [rowRank, rowEquiv]

theorem rowRank_injective : Function.Injective (D.rowRank o) := fun _ _ h =>
  (D.rowEquiv o).symm.injective (Fin.ext h)

variable {I : Type*} [Fintype I] [DecidableEq I] (b : Basis I K L) (p : I → ZMod 2)

/-- The forms at the vertices and at the univalent vertices, on a labelling of the ends. -/
noncomputable def labelForm (g : LieSuperalgebra K L) (B : LinearMap.BilinForm K L)
    (Ψ : MultilinearMap K (fun _ : Fin k => L) K) (i : D.Ends → I) : K :=
  (∏ w, g.vertexForm B fun j => b (i (vertexEnd w j))) * Ψ fun q => b (i (.inr (o q)))

/-- The Casimir entries at the edges, each read from the end ranked first by `Q`. -/
noncomputable def edgeWeight (B : LinearMap.BilinForm K L) (Q : D.Ends → ℕ) (i : D.Ends → I) :
    K :=
  ∏ a with Q a < Q (D.mate a), (LinearMap.BilinForm.toMatrix b B)⁻¹ (i a) (i (D.mate a))

omit [Fintype I] [DecidableEq I] in
theorem blockForm_rowEquiv (Ψ : MultilinearMap K (fun _ : Fin k => L) K) (i : D.Ends → I) :
    blockForm (g.vertexForm B) D.numVertices Ψ (b ∘ i ∘ D.rowEquiv o) =
      D.labelForm o b g B Ψ i := by
  simp [blockForm_apply, labelForm, rowEquiv]

variable [FiniteDimensional K L] {b} {p}

/-- The value of a rewired diagram, as a sum over labellings of the ends of the original one. -/
theorem lieValue_rewire (hb : IsHomogeneousBasis g.toSuperGrading b p) (hB : g.IsMetric B)
    (h : Equiv.Perm D.Ends) {Q : D.Ends → ℕ} (hQ : IsAdjacentRanking D.mate Q)
    (Ψ : MultilinearMap K (fun _ : Fin k => L) K) :
    (D.rewire h).lieValue g B o Ψ = ∑ i : D.Ends → I,
      orderSign K (D.rowRank o) Q (p ∘ i) * D.edgeWeight b B Q i *
        (orderSign K (D.rowRank o) (D.rowRank o ∘ h) (p ∘ i) *
          D.labelForm o b g B Ψ (i ∘ h.symm)) := by
  have hword : ∀ x y : Fin (D.numVertices * 3 + k),
      s(x, (D.rowEquiv o).symm ((D.rewire h).mate (D.rowEquiv o x))) =
          s(y, (D.rowEquiv o).symm ((D.rewire h).mate (D.rowEquiv o y))) ↔
        h.symm (D.rowEquiv o x) = h.symm (D.rowEquiv o y) ∨
          D.mate (h.symm (D.rowEquiv o x)) = h.symm (D.rowEquiv o y) := by
    intro x y
    simp only [rewire, Sym2.eq_iff, EmbeddingLike.apply_eq_iff_eq]
    constructor
    · rintro (⟨rfl, _⟩ | ⟨_, h₂⟩)
      · exact .inl rfl
      · refine .inr ?_
        rw [← h₂, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    · rintro (rfl | h₂)
      · exact .inl ⟨rfl, rfl⟩
      · refine .inr ⟨?_, ?_⟩
        · rw [← h₂, mate_mate, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
        · rw [h₂, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  have hchord : IsChordWord fun x : Fin (D.numVertices * 3 + k) =>
      s(x, (D.rowEquiv o).symm ((D.rewire h).mate (D.rowEquiv o x))) := by
    intro x
    refine ⟨(D.rowEquiv o).symm (h (D.mate (h.symm (D.rowEquiv o x)))), ⟨fun e => ?_, ?_⟩, ?_⟩
    · rw [Equiv.symm_apply_eq, ← Equiv.eq_symm_apply] at e
      exact D.mate_ne _ e
    · exact (hword _ _).2 (.inr (by simp))
    · rintro y ⟨hyx, hy⟩
      rcases (hword _ _).1 hy with e | e
      · exact absurd ((D.rowEquiv o).injective (h.symm.injective e)) hyx
      · simp [← e]
  change contract g.toSuperGrading B (fun x => s(x, (D.rowEquiv o).symm
    ((D.rewire h).mate (D.rowEquiv o x)))) (blockForm (g.vertexForm B) D.numVertices Ψ) = _
  rw [← contractInBasis_eq_contract hb hB.nondegenerate hchord]
  rw [contractInBasis_eq_sum_pairing hb hB.nondegenerate hB.even hB.supersymm
    D.mate_involutive D.mate_ne ((D.rowEquiv o).trans h.symm) hword hQ]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hF : blockForm (g.vertexForm B) D.numVertices Ψ (b ∘ i ∘ (D.rowEquiv o).trans h.symm) =
      D.labelForm o b g B Ψ (i ∘ h.symm) := D.blockForm_rowEquiv o b Ψ (i ∘ h.symm)
  have hO : orderSign K ((D.rowEquiv o).trans h.symm).symm Q (p ∘ i) =
      orderSign K (D.rowRank o) Q (p ∘ i) *
        orderSign K (D.rowRank o) (D.rowRank o ∘ h) (p ∘ i) := by
    rw [orderSign_congr (π := ⇑((D.rowEquiv o).trans h.symm).symm) (π' := Q)
      (π₁ := D.rowRank o ∘ h) (π₁' := Q) (fun _ _ => Fin.lt_def) (fun _ _ => Iff.rfl), mul_comm,
          orderSign_comm (D.rowRank o) (D.rowRank o ∘ h),
      orderSign_mul ((D.rowRank_injective o).comp h.injective) (D.rowRank_injective o) hQ.1]
  exact (congrArg₂ (· * ·) (congrArg₂ (· * ·) hO rfl) hF).trans (by rw [edgeWeight]; ring)

/-- The value of a diagram as a sum over labellings of its ends. -/
theorem lieValue_eq_sum (hb : IsHomogeneousBasis g.toSuperGrading b p) (hB : g.IsMetric B)
    {Q : D.Ends → ℕ} (hQ : IsAdjacentRanking D.mate Q)
    (Ψ : MultilinearMap K (fun _ : Fin k => L) K) :
    D.lieValue g B o Ψ = ∑ i : D.Ends → I,
      orderSign K (D.rowRank o) Q (p ∘ i) * D.edgeWeight b B Q i *
        D.labelForm o b g B Ψ i := by
  refine (D.lieValue_rewire o hb hB 1 hQ Ψ).trans (Finset.sum_congr rfl fun i _ => ?_)
  simp [Equiv.Perm.one_def]

omit [Fintype I] [DecidableEq I] [FiniteDimensional K L] in
theorem labelForm_eq_zero (hb : IsHomogeneousBasis g.toSuperGrading b p) (hB : g.IsMetric B)
    (Ψ : MultilinearMap K (fun _ : Fin k => L) K) {i : D.Ends → I} {w : Fin D.numVertices}
    (hw : ∑ j, p (i (vertexEnd w j)) ≠ 0) : D.labelForm o b g B Ψ i = 0 :=
  mul_eq_zero_of_left
    (Finset.prod_eq_zero (Finset.mem_univ w) (hB.vertexForm_eq_zero (fun _ => hb _) hw)) _

omit [FiniteDimensional K L] in
/-- Equal parities at partners and even vertices leave an even total at the univalent vertices. -/
theorem sum_outer_eq_zero {s : D.Ends → ZMod 2} (hs : ∀ a, s (D.mate a) = s a)
    (hv : ∀ w, ∑ j, s (vertexEnd w j) = 0) : ∑ q, s (.inr (o q)) = 0 := by
  have h : ∑ a, s a = 0 := Finset.sum_involution (fun a _ => D.mate a)
    (fun a _ => by rw [hs, CharTwo.add_self_eq_zero]) (fun a _ _ => D.mate_ne a)
    (fun a _ => Finset.mem_univ _) fun a _ => D.mate_mate a
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_eq_zero fun w _ => hv w,
    zero_add] at h
  exact (o.sum_comp fun a => s (.inr a)).trans h

end JacobiDiagram

end Canon.FiniteType
