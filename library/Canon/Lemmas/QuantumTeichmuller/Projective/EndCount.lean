import Canon.Lemmas.FareySet.AdjacencyMutation
import Canon.Lemmas.QuantumTeichmuller.Projective.MonomialMap
import Canon.Lemmas.QuantumTeichmuller.SymmetryAction
import Canon.QuantumTeichmuller.CuspElements

/-!
# The numbers of ends under exchanges and symmetries

Between triangulations without self-folded triangle the monomial map of a diagonal exchange
carries the vector of the numbers of ends at a puncture to the one of the first triangulation, and
re-indexing and symmetries of the Farey set permute these vectors.

## Main results

* `FareySet.IdealTriangulation.IsFlip.monomialMap_cuspEndCount`: exchanges.
* `FareySet.IdealTriangulation.cuspEndCount_reindex`,
  `FareySet.IdealTriangulation.cuspEndCount_map`: re-indexing and symmetries.
-/

open QuantumTeichmuller

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

open Classical in
/-- The monomial map of a diagonal exchange carries the numbers of ends at a puncture along. -/
theorem IsFlip.monomialMap_cuspEndCount [Fintype ι] [DecidableEq ι] [IsFareyAction G C]
    {T T' : IdealTriangulation G p cusp ι} {k : ι} (hf : T.IsFlip T' k)
    (hT : ∀ j, T.cornerCount j j = 0) (hT' : ∀ j, T'.cornerCount j j = 0) (c : C) :
    monomialMap (Matrix.of T.adjacency) k (fun e => (T'.cuspEndCount c e : ℝ)) =
      fun e => (T.cuspEndCount c e : ℝ) := by
  have hoff : ∀ l, l ≠ k → T'.cuspEndCount c l = T.cuspEndCount c l := by
    intro l hl
    obtain ⟨s, hs⟩ := T.exists_label_eq l
    induction s using Sym2.ind with
    | _ x y => rw [T.cuspEndCount_eq c hs, T'.cuspEndCount_eq c ((hf.2 _ l hl).mp hs)]
  funext r
  rw [monomialMap_apply]
  rcases eq_or_ne r k with rfl | hr
  swap
  · simp [hr, hoff r hr]
  obtain ⟨v₁, v₂, v₃, v₄, a, b, c', d, hq, -, hi, -, ⟨ha, hb, hc, hd⟩, -⟩ := hf.exists_square
  have hi' := hf.label_diagonal hq hi
  have hmax : ∀ l, max (Matrix.of T.adjacency l r) 0 = (T.cornerCount l r : ℤ) := by
    intro l
    rcases hf.cornerCount_eq_zero_or hT hT' l with h | h <;> simp [adjacency, h]
  have hkey : ∑ l ∈ Finset.univ.erase r,
      (T'.cuspEndCount c l : ℝ) * ((max (Matrix.of T.adjacency l r) 0 : ℤ) : ℝ) =
      (T.cuspEndCount c b : ℝ) + (T.cuspEndCount c d : ℝ) := by
    calc _ = ∑ l ∈ Finset.univ.erase r, (T.cuspEndCount c l : ℝ) * (T.cornerCount l r : ℝ) :=
          Finset.sum_congr rfl fun l hl => by
            rw [hoff l (Finset.ne_of_mem_erase hl), hmax]
            norm_num
      _ = ∑ l, (T.cuspEndCount c l : ℝ) * (T.cornerCount l r : ℝ) :=
          Finset.sum_erase _ (by simp [hT r])
      _ = _ := by
          simp [hq.cornerCount_right hi hb hd, mul_add, Finset.sum_add_distrib]
  rw [if_pos rfl, if_pos rfl, hkey, T'.cuspEndCount_eq c hi', T.cuspEndCount_eq c hi,
    T.cuspEndCount_eq c hb, T.cuspEndCount_eq c hd]
  push_cast
  ring

/-- Re-indexing permutes the numbers of ends. -/
theorem cuspEndCount_reindex (T : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι) (c : C)
    (i : ι) : (T.reindex α).cuspEndCount c i = T.cuspEndCount c (α i) := by
  obtain ⟨s, hs⟩ := T.exists_label_eq (α i)
  induction s using Sym2.ind with
  | _ a b =>
    rw [T.cuspEndCount_eq c hs, (T.reindex α).cuspEndCount_eq c (a := a) (b := b) (i := i) (by
      show (T.label s(a, b)).map α.symm = _
      rw [hs, Option.map_some, Equiv.symm_apply_apply])]

/-- A symmetry carries the numbers of ends at a puncture to those at its image. -/
theorem cuspEndCount_map (T : IdealTriangulation G p cusp ι) (φ : orderNormalizer G C) (c : C)
    (i : ι) : (φ • T).cuspEndCount ((φ : Equiv.Perm C) c) i = T.cuspEndCount c i := by
  classical
  obtain ⟨s, hs⟩ := T.exists_label_eq i
  induction s using Sym2.ind with
  | _ a b =>
    have horbit : ∀ x : C, (φ : Equiv.Perm C) x ∈ MulAction.orbit G ((φ : Equiv.Perm C) c) ↔
        x ∈ MulAction.orbit G c := by
      refine fun x => ⟨?_, ?_⟩
      · rintro ⟨g', hg'⟩
        obtain ⟨g, hg⟩ := φ.2.2.2 g'
        exact ⟨g, (φ : Equiv.Perm C).injective ((hg c).trans hg')⟩
      · rintro ⟨g, rfl⟩
        obtain ⟨g', hg'⟩ := φ.2.2.1 g
        exact ⟨g', (hg' c).symm⟩
    rw [T.cuspEndCount_eq _ hs,
      (φ • T).cuspEndCount_eq _ ((smul_label_mk_apply φ T a b).trans hs)]
    simp only [horbit]

end IdealTriangulation

end FareySet
