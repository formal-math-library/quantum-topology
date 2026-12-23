/-
The associated graded object of the filtered grid complex of a knot.
-/
import Canon.Lemmas.Grid.MonomialModel
import Canon.Lemmas.MixedLemmas.KnotFloer.LevelPart

/-!
# The associated graded object of the grid complex of a knot

For a grid diagram with one component the Alexander filtration is indexed by the rational numbers,
and the differential of minus grid homology is the part of the differential of the grid complex
that keeps the levels.

## Main results

* `MixedLemmas.KnotFloer.isGradedPart_gridDifferential`.
-/

open FloerAnalysis.Link

namespace MixedLemmas.KnotFloer

variable {n : ℕ} (G : Grid.Diagram n)

/-- The levels of the grid complex consist of the monomials within them. -/
theorem mem_alexanderFiltration_iff [Subsingleton G.Component] (c : G.Component) (s : ℚ)
    (v : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) :
    v ∈ G.alexanderFiltration (ZMod 2) (fun _ => s) ↔
      v ∈ monomialSpan fun x m => monomialLevel G.comp G.alexander x m c ≤ s := by
  rw [G.mem_alexanderFiltration_iff (ZMod 2)]
  refine ⟨fun h x m hm => h x m (MvPolynomial.mem_support_iff.2 hm) c, fun h x m hm c' => ?_⟩
  rw [Subsingleton.elim c' c]
  exact h x m (MvPolynomial.mem_support_iff.1 hm)

/-- **The associated graded object of the grid complex of a knot.** -/
theorem isGradedPart_gridDifferential [Subsingleton G.Component] (c : G.Component) :
    IsGradedPart (fun s => monomialSpan fun x m => monomialLevel G.comp G.alexander x m c ≤ s)
      (fun s => monomialSpan fun x m => monomialLevel G.comp G.alexander x m c < s)
      (G.gridDifferential (ZMod 2) fun _ => 1).toAddMonoidHom
      (G.minusDifferential (ZMod 2) fun _ => 1).toAddMonoidHom
      (levelPart fun x m => monomialLevel G.comp G.alexander x m c) := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  refine isGradedPart_of_single (fun x y m hm => ?_) fun x y m hm => ?_
  · rw [G.minusDifferential_eq _ _ (Grid.isSignFunction_of_two_eq_zero h2 _)] at hm
    have hx : (Finsupp.single x 1 : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) ∈
        G.bigradedPiece (ZMod 2) (G.maslov x - 1 + 1) (G.alexander x) :=
      Submodule.subset_span ⟨x, 0, by simp [Grid.Diagram.generatorDegree], by simp⟩
    exact congrFun (congrArg Prod.snd (G.generatorDegree_eq_of_mem_bigradedPiece _
      (G.gradedDifferential_mem_bigradedPiece _ _ hx) y m hm)) c
  · rw [LinearMap.sub_apply, G.minusDifferential_eq _ _ (Grid.isSignFunction_of_two_eq_zero h2 _),
      G.gridDifferential_of_two_eq_zero _ _ h2] at hm
    have hx : (Finsupp.single x 1 : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) ∈
        G.alexanderFiltration (ZMod 2) (G.alexander x) :=
      Submodule.subset_span ⟨x, 0, by simp, by simp⟩
    obtain ⟨c', hc'⟩ := G.exists_le_of_mem_iSup_alexanderFiltration _
      (G.differential_sub_gradedDifferential_mem _ _ hx) y m hm
    rw [Subsingleton.elim c' c] at hc'
    exact hc'.trans_lt (sub_one_lt _)

end MixedLemmas.KnotFloer
