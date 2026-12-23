/-
The resolution of the designed grid over the field with two elements.
-/
import Canon.Lemmas.Dowlin.DesignedModel
import Canon.Lemmas.TopologicalTheories.KH.Unoriented.DesignedWeights
import Canon.Lemmas.TopologicalTheories.KH.Unoriented.Value

/-!
# The resolution of the designed grid over the field with two elements

The family of the skein cone on the designed grid of a braid word, resolved at every block, is a
square-zero matrix over the polynomials in the columns that never lowers the state of the closure
diagram of the changed word (`FarTopology.KH.skewMatrix_mul_self`,
`FarTopology.KH.designedVertex_le_of_ne_zero`).  With all variables at zero it is equivalent to
the tilde complex of the grid of the word (`FarTopology.KH.matrixEquiv_map_skewMatrix`).

## Main declarations

* `FarTopology.KH.arcsTwo`, `FarTopology.KH.skewMatrix`.
-/

open Finset Function Grid Grid.BraidGrid Dowlin
open MvPolynomial (X)

noncomputable section

namespace FarTopology.KH

variable {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The variables of the columns on the arcs of the closure diagram of the changed word. -/
def arcsTwo : DesignedRing w →ₐ[ZMod 2]
    MvPolynomial (Braid.closureDiagram (flipWord w)).Edge (ZMod 2) :=
  MvPolynomial.aeval fun i => X (colArc w (flipWord w) i)

/-- The image of the variable of a column. -/
theorem arcsTwo_X (i : Fin (size w)) : arcsTwo w (X i) = X (colArc w (flipWord w) i) :=
  MvPolynomial.aeval_X _ i

/-- Every polynomial in the arcs comes from the columns. -/
theorem arcsTwo_surjective : Surjective (arcsTwo w) := fun p => by
  induction p using MvPolynomial.induction_on with
  | C r => exact ⟨MvPolynomial.C r, MvPolynomial.aeval_C _ r⟩
  | add p q hp hq =>
    obtain ⟨a, rfl⟩ := hp
    obtain ⟨b, rfl⟩ := hq
    exact ⟨a + b, map_add _ a b⟩
  | mul_X p e hp =>
    obtain ⟨a, rfl⟩ := hp
    obtain ⟨i, rfl⟩ := colArc_surjective w (flipWord w) (length_flipWord w) e
    exact ⟨a * X i, by rw [map_mul, arcsTwo_X]⟩

variable (f : Fin (size w) → DesignedRing w) (a : Fin w.length → DesignedRing w) (hm : 0 < m)
  (S : SignAssignment (size w))

/-- The family of the skein cone on the designed grid, resolved at every block, each showing its
crossing. -/
def skewMatrix : Matrix ((Fin w.length → Fin 3) × Equiv.Perm (Fin (size w)))
    ((Fin w.length → Fin 3) × Equiv.Perm (Fin (size w))) (DesignedRing w) :=
  (skewFamily (skewGrid w f hm) (blockScalar w a) S).total 1 (sgn w)

/-- The matrix never lowers a state. -/
theorem designedVertex_le_of_ne_zero (x y : (Fin w.length → Fin 3) × Equiv.Perm (Fin (size w)))
    (h : skewMatrix w f a hm S x y ≠ 0)
    (c : (Braid.closureDiagram (flipWord w)).Crossing) (hc : designedVertex w x c = true) :
    designedVertex w y c = true := by
  by_contra hy
  refine h (Family.total_eq_zero_of_not_le _ _ _ x y fun hle => hy ?_)
  exact Bool.eq_true_of_true_le (hc ▸ hle (c.cast (length_flipWord w)))

variable {w f a} (h : IsSkewWeights w f a)
include h

/-- **The matrix squares to zero.** -/
theorem skewMatrix_mul_self : skewMatrix w f a hm S * skewMatrix w f a hm S = 0 := by
  rw [skewMatrix, Family.total_mul_self, totalOmega_skewFamily _ _ _ fun t => !sgn w t]
  simp only [Bool.not_not, skewWeightAt_skewGrid, potential_markForm h, zero_smul]

/-- With all variables at zero the weights of the crossings vanish on the marks and are one
elsewhere. -/
theorem eval_zero_skewWeightAt (p : Fin (size w) × Fin (size w)) :
    MvPolynomial.eval 0 (skewWeightAt (skewGrid w f hm) (RingHom.id _) (blockScalar w a) (sgn w)
        (fun t => skewSlope (skewGrid w f hm) t (!sgn w t)) p) =
      if p.2 = (diagram w (crossings w)).O p.1 ∨ p.2 = (diagram w (crossings w)).X p.1 then 0
      else 1 := by
  have h0 : ∀ q : DesignedRing w, q.IsHomogeneous 1 →
      MvPolynomial.eval (0 : Fin (size w) → ZMod 2) q = 0 := fun q hq => by
    rw [MvPolynomial.eval_zero]
    exact hq.coeff_eq_zero (by simp)
  have hg : ∀ t, MvPolynomial.eval (0 : Fin (size w) → ZMod 2) (blockScalar w a t) = 0 :=
      fun t => by
    rw [blockScalar, map_add, h0 _ (h.isHomogeneous_a t)]
    simp
  have he : ∀ t, MvPolynomial.eval (0 : Fin (size w) → ZMod 2)
      (skewSlope (skewGrid w f hm) t (!sgn w t)) = 0 := fun t => by
    cases sgn w t <;>
      simp [skewSlope, lowerRow_skewGrid, leftCol_skewGrid, rightCol_skewGrid]
  obtain ⟨x, i⟩ := p
  simp only [skewWeightAt, cornersWeight, Pi.mul_apply, comp_apply, RingHom.id_apply,
    Finset.prod_apply, map_mul, map_prod, map_cornerWeight, map_skewValues, hg, he]
  show MvPolynomial.eval 0 (skewOutside w f (x, i)) * _ = _
  by_cases hb : ∃ t, x ∈ pointCols (blockPoint w t) ∧ i ∈ pointRows (blockPoint w t)
  · obtain ⟨t, hx, hi⟩ := hb
    rw [skewOutside, if_pos ⟨t, hx, hi⟩, map_one, one_mul,
      Fintype.prod_eq_single t fun t' hne => ?_]
    · obtain ⟨e, rfl⟩ := (mem_pointCols_blockPoint w).1 hx
      obtain ⟨u, rfl⟩ := (mem_pointRows_blockPoint w).1 hi
      have hO : rowIdx w (.block t u) ≠ (diagram w (crossings w)).O (colIdx w (.exit t e)) :=
        fun h => diagram_O_exit_notMem w _ t e (h ▸ hi)
      show cornerWeight (colE w t, rowN w t) _ _ = _
      simp only [hO, false_or, diagram_X, rowX, crossings, cornerWeight, predCircle_colE,
        predCircle_rowN]
      simp only [colE, colW, rowN, rowS, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq,
        Col.exit.injEq, Row.block.injEq, true_and, skewValues]
      cases sgn w t <;> cases e <;> cases u <;> simp
    · have hd : x ∉ pointCols (blockPoint w t') := fun h' =>
        disjoint_left.1 (disjoint_pointCols_blockPoint w hne) h' hx
      simp only [pointCols, mem_insert, mem_singleton, not_or] at hd
      show cornerWeight (blockPoint w t') _ _ = _
      simp [cornerWeight, Prod.ext_iff, hd.1, hd.2]
  · rw [skewOutside, if_neg hb, Finset.prod_eq_one fun t _ => ?_, mul_one]
    · unfold xWeight
      have hO : (diagram w (oriented w)).O = (diagram w (crossings w)).O := rfl
      rw [hO]
      by_cases h₁ : i = (diagram w (crossings w)).O x
      · simp [h₁]
      by_cases ho : IsOutside w x
      · have hX : (diagram w (oriented w)).X x = (diagram w (crossings w)).X x := by
          obtain ⟨c, rfl⟩ := (colIdx w).surjective x
          rcases c with k | ⟨t, k⟩ | ⟨t, e⟩ | k
          case exit => exact absurd ((mem_pointCols_blockPoint w).2 ⟨e, rfl⟩) (ho t)
          all_goals simp [diagram_X, rowX]
        have hf : MvPolynomial.eval (0 : Fin (size w) → ZMod 2) (f x) = 0 :=
          markForm_of_isOutside (f := f) (a := a) ho ▸ h0 _ (h.isHomogeneous_markForm x)
        simp only [h₁, if_false, false_or, hX]
        split_ifs
        · exact hf
        · exact map_one _
      · rw [IsOutside, not_forall] at ho
        obtain ⟨t, ht⟩ := ho
        obtain ⟨e, rfl⟩ := (mem_pointCols_blockPoint w).1 (not_not.1 ht)
        have hne : ∀ r, i ≠ (diagram w r).X (colIdx w (.exit t e)) := fun r h' =>
          hb ⟨t, not_not.1 ht, h' ▸ diagram_X_exit_mem w _ t e⟩
        simp [h₁, hne]
    · show cornerWeight (blockPoint w t) _ _ = _
      refine cornerWeight_eq_one _ ?_
      have hd : x ∈ pointCols (blockPoint w t) → i ∉ pointRows (blockPoint w t) :=
        fun hx hi => hb ⟨t, hx, hi⟩
      simp only [pointCols, pointRows, mem_insert, mem_singleton, not_or] at hd
      simp only [pointCols, pointRows, mem_insert, mem_singleton]
      tauto

/-- **With all variables at zero the resolution is equivalent to the tilde complex.** -/
theorem matrixEquiv_map_skewMatrix :
    MatrixEquiv ((skewMatrix w f a hm S).map (MvPolynomial.eval (0 : Fin (size w) → ZMod 2)))
      (weightedMatrix S fun p => if p.2 = (diagram w (crossings w)).O p.1 ∨
        p.2 = (diagram w (crossings w)).X p.1 then (0 : ZMod 2) else 1) := by
  have hval : ((skewFamily (skewGrid w f hm) (blockScalar w a) S).value 1 (sgn w)).map
      (MvPolynomial.eval (0 : Fin (size w) → ZMod 2)) = weightedMatrix S fun p =>
        if p.2 = (diagram w (crossings w)).O p.1 ∨
          p.2 = (diagram w (crossings w)).X p.1 then (0 : ZMod 2) else 1 := by
    rw [Family.value, map_skewFamily_mat, weightedMatrix_map]
    refine congrArg _ (funext fun p => ?_)
    rw [← eval_zero_skewWeightAt hm h p, Function.comp_apply]
    congr 3
    · exact RingHom.ext fun q => MvPolynomial.eval_C q
    · exact funext fun t => (MvPolynomial.eval_X t).trans (one_mul _)
  rw [← hval]
  exact (matrixEquiv_total_value _ 1 (sgn w)).map _

end FarTopology.KH

end
