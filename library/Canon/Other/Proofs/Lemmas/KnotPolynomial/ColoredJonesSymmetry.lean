import Canon.Other.Proofs.KnotPolynomial.ColoredJones
import Canon.Other.Proofs.Lemmas.Knot.Cable.Symmetry
import Canon.Other.Proofs.Lemmas.KnotPolynomial.AdequateColoredJones
import Canon.Other.Proofs.Lemmas.KnotPolynomial.StateSum

/-!
# Symmetries of the coloured Jones polynomial

Renumbering the crossings or reversing every component leaves the coloured Jones polynomials of
a diagram alone, and the mirror image replaces `A` by `A⁻¹`, so that the highest and the lowest
degree in `q` change places and signs.
-/

noncomputable section

namespace Canon

open LaurentPolynomial Finset

/-- Inverting the variable turns the lowest degree in `q` into minus the highest. -/
theorem maxQDegree_invert (p : ℤ[T;T⁻¹]) : maxQDegree (invert p) = -minQDegree p := by
  have : invert (invert p) = p := by ext n; simp
  rw [maxQDegree, minQDegree, this, neg_div, neg_neg]

/-- Inverting the variable turns the highest degree in `q` into minus the lowest. -/
theorem minQDegree_invert (p : ℤ[T;T⁻¹]) : minQDegree (invert p) = -maxQDegree p := by
  rw [maxQDegree, minQDegree, neg_div]

namespace UnorientedDiagram

variable (D : UnorientedDiagram)

/-- The weight of a state as a product over the crossings. -/
theorem prod_T_eq_T_state (B : Finset (Fin D.numCrossings)) :
    ∏ c, (T (if c ∈ B then -1 else 1) : ℤ[T;T⁻¹]) = T ((D.numCrossings : ℤ) - 2 * B.card) := by
  have hB : B.card ≤ D.numCrossings := by simpa using B.card_le_univ
  simp only [apply_ite T, Finset.prod_ite, Finset.prod_const, T_pow, ← T_add]
  congr 1
  rw [filter_mem_eq_inter, univ_inter, filter_not, filter_mem_eq_inter, univ_inter,
    card_univ_diff, Fintype.card_fin]
  push_cast [Nat.cast_sub hB]
  ring

/-- The bracket after a quarter turn at the crossings where `u` holds: the same state sum with
`A` and `A⁻¹` exchanged at these crossings. -/
theorem kauffmanBracket_rotate_ite (u : Fin D.numCrossings → Bool) :
    (D.rotate fun c => if u c then 1 else 0).kauffmanBracket =
      ∑ B : Finset (Fin D.numCrossings),
        (∏ c, T (if decide (c ∈ B) = u c then 1 else -1)) * circleValue ^ D.stateCircles B := by
  classical
  have hflip : ∀ B : Finset (Fin D.numCrossings),
      symmDiff (symmDiff B (univ.filter fun c => u c = true)) (univ.filter fun c => u c = true) =
        B :=
    fun B => symmDiff_symmDiff_cancel_right _ _
  refine Fintype.sum_equiv ⟨fun B => symmDiff B (univ.filter fun c => u c = true),
    fun B => symmDiff B (univ.filter fun c => u c = true), hflip, hflip⟩ _ _
    fun (B : Finset (Fin D.numCrossings)) => ?_
  show T ((D.numCrossings : ℤ) - 2 * B.card) *
      circleValue ^ (D.rotate fun c => if u c then 1 else 0).stateCircles B =
    (∏ c, T (if decide (c ∈ symmDiff B (univ.filter fun c => u c = true)) = u c then 1 else -1)) *
      circleValue ^ D.stateCircles (symmDiff B (univ.filter fun c => u c = true))
  rw [stateCircles_rotate _ B (symmDiff B (univ.filter fun c => u c = true)) fun c => ?_]
  · refine congrArg (· * _) ((D.prod_T_eq_T_state B).symm.trans (prod_congr rfl fun c _ => ?_))
    by_cases hB : c ∈ B <;> cases hu : u c <;> simp [hB, hu, mem_symmDiff]
  · cases hu : u c <;> simp [hu, mem_symmDiff, Xor]

end UnorientedDiagram

namespace LinkDiagram

variable {D D' : LinkDiagram} {r : Bool}

namespace Symmetry

section

variable {u : Fin D.numCrossings → Bool} (h : Symmetry D D' u r)

include h

/-- Without orientations, a symmetry identifies a diagram, turned by a quarter at the crossings
where it exchanges the layers, with the other one. -/
theorem isIso_toUnorientedDiagram :
    (D.toUnorientedDiagram.rotate fun c => if u c then 1 else 0).IsIso D'.toUnorientedDiagram := by
  refine ⟨h.numFreeCircles_eq, h.crossingEquiv,
    fun c => if u c then decide (D.isPositive c ≠ r) else r, fun x => ?_⟩
  set R := D.rotateSlots fun c => if u c then 1 else 0
  have key : ∀ y : Fin D.numCrossings × Fin 4, h.slotMap (R y) = (h.crossingEquiv y.1,
      y.2 + if (if u y.1 then decide (D.isPositive y.1 ≠ r) else r) then 2 else 0) := by
    rintro ⟨c, s⟩
    refine (h.slotMap_apply c (s + if u c then 1 else 0)).trans ?_
    cases D.isPositive c <;> cases u c <;> cases r <;> fin_cases s <;> rfl
  refine Eq.trans (key (R.symm (D.edge (R x)))).symm ?_
  rw [Equiv.apply_symm_apply, h.slotMap_edge]
  exact congrArg D'.edge (key x)

/-- The bracket of the image of a diagram exchanges `A` and `A⁻¹` at the crossings whose layers
are exchanged. -/
theorem kauffmanBracket_eq_sum :
    D'.kauffmanBracket = ∑ B : Finset (Fin D.numCrossings),
      (∏ c, T (if decide (c ∈ B) = u c then 1 else -1)) * circleValue ^ D.stateCircles B :=
  h.isIso_toUnorientedDiagram.kauffmanBracket_eq.symm.trans
    (D.toUnorientedDiagram.kauffmanBracket_rotate_ite u)

/-- Along a matching of the components that follows the visits of a symmetry, the coloured
bracket of matching colourings is the Chebyshev combination of the state sums of the cables, with
`A` and `A⁻¹` exchanged in the grids of the crossings whose layers are exchanged. -/
theorem coloredBracket_eq_sum {κ : D.Component ≃ D'.Component}
    (hκ : ∀ v, κ (D.componentAt v) = D'.componentAt (h.visitMap v)) (c : D.Component → ℤ) :
    D'.coloredBracket (c ∘ κ.symm) =
      ∑ j ∈ Fintype.piFinset fun i => (Polynomial.Chebyshev.S ℤ (c i)).support,
        C (∏ i, (Polynomial.Chebyshev.S ℤ (c i)).coeff (j i)) *
          ∑ B : Finset (Fin (D.cable j).numCrossings),
            (∏ x, T (if decide (x ∈ B) = u ((D.cableNumbering j).symm x).1 then 1 else -1)) *
              circleValue ^ (D.cable j).stateCircles B := by
  refine Finset.sum_bij' (fun j _ => j ∘ κ) (fun j _ => j ∘ κ.symm) (fun j hj => ?_)
    (fun j hj => ?_) (fun j _ => by ext; simp) (fun j _ => by ext; simp) fun j _ => ?_
  · rw [Fintype.mem_piFinset] at hj ⊢
    intro i
    simpa using hj (κ i)
  · rw [Fintype.mem_piFinset] at hj ⊢
    exact fun i => hj (κ.symm i)
  · obtain ⟨s⟩ := h.nonempty_cable hκ (j ∘ κ)
    have hs := s.kauffmanBracket_eq_sum
    rw [show (j ∘ κ) ∘ κ.symm = j by ext; simp] at hs
    rw [hs]
    refine congrArg (fun z => C z * _) (Fintype.prod_equiv κ.symm _ _ fun i => ?_)
    simp

/-- A symmetry matches the components so that the coloured bracket of matching colourings is
the Chebyshev combination of the state sums of the cables, with `A` and `A⁻¹` exchanged in the
grids of the crossings whose layers are exchanged. -/
theorem exists_coloredBracket_eq_sum : ∃ κ : D.Component ≃ D'.Component, ∀ c : D.Component → ℤ,
    D'.coloredBracket (c ∘ κ.symm) =
      ∑ j ∈ Fintype.piFinset fun i => (Polynomial.Chebyshev.S ℤ (c i)).support,
        C (∏ i, (Polynomial.Chebyshev.S ℤ (c i)).coeff (j i)) *
          ∑ B : Finset (Fin (D.cable j).numCrossings),
            (∏ x, T (if decide (x ∈ B) = u ((D.cableNumbering j).symm x).1 then 1 else -1)) *
              circleValue ^ (D.cable j).stateCircles B :=
  let ⟨_, hκ⟩ := h.exists_componentEquiv
  ⟨_, h.coloredBracket_eq_sum hκ⟩

end

variable {u : Bool} (h : Symmetry D D' (fun _ => u) r)

include h

/-- A symmetry keeps the bracket, up to inverting the variable when it exchanges the layers. -/
theorem kauffmanBracket_eq :
    D'.kauffmanBracket = if u then invert D.kauffmanBracket else D.kauffmanBracket := by
  rw [h.kauffmanBracket_eq_sum]
  cases u
  · refine sum_congr rfl fun B _ => congrArg (· * _) ?_
    rw [← D.toUnorientedDiagram.prod_T_eq_T_state B]
    exact prod_congr rfl fun c _ => by by_cases hB : c ∈ B <;> simp [hB]
  · exact (D.toUnorientedDiagram.kauffmanBracket_rotate_ite fun _ => true).symm.trans
      D.toUnorientedDiagram.kauffmanBracket_mirror

/-- A symmetry keeps the writhe, up to sign when it exchanges the layers. -/
theorem writhe_eq : D'.writhe = if u then -D.writhe else D.writhe := by
  have key : ∀ c, D'.sign (h.crossingEquiv c) = if u then -D.sign c else D.sign c := fun c => by
    simp only [sign, h.isPositive_eq c]
    cases D.isPositive c <;> cases u <;> rfl
  cases u
  · exact (Fintype.sum_equiv h.crossingEquiv _ _ fun c => (key c).symm).symm
  · refine Eq.trans ?_ (Finset.sum_neg_distrib D.sign)
    exact (Fintype.sum_equiv h.crossingEquiv _ _ fun c => (key c).symm).symm

/-- Along a matching of the components that follows the visits of a symmetry, the coloured
brackets of matching colourings agree, up to inverting the variable when it exchanges the
layers. -/
theorem coloredBracket_eq {κ : D.Component ≃ D'.Component}
    (hκ : ∀ v, κ (D.componentAt v) = D'.componentAt (h.visitMap v)) (c : D.Component → ℤ) :
    D'.coloredBracket (c ∘ κ.symm) =
      if u then invert (D.coloredBracket c) else D.coloredBracket c := by
  have hj : ∀ j : D.Component → ℕ, (∑ B : Finset (Fin (D.cable j).numCrossings),
      (∏ x, T (if decide (x ∈ B) = u then 1 else -1)) *
        circleValue ^ (D.cable j).stateCircles B) =
      if u then invert (D.cable j).kauffmanBracket else (D.cable j).kauffmanBracket := fun j => by
    cases u
    · refine sum_congr rfl fun B _ => congrArg (· * _) ?_
      rw [← (D.cable j).toUnorientedDiagram.prod_T_eq_T_state B]
      exact prod_congr rfl fun x _ => by by_cases hB : x ∈ B <;> simp [hB]
    · exact ((D.cable j).toUnorientedDiagram.kauffmanBracket_rotate_ite fun _ => true).symm.trans
        (D.cable j).toUnorientedDiagram.kauffmanBracket_mirror
  rw [h.coloredBracket_eq_sum hκ c]
  simp only [hj]
  cases u
  · rfl
  · simp [coloredBracket, decoratedBracket, map_sum, map_mul]

/-- A symmetry matches the components so that the coloured brackets of matching colourings
agree, up to inverting the variable when it exchanges the layers. -/
theorem exists_coloredBracket_eq : ∃ κ : D.Component ≃ D'.Component, ∀ c : D.Component → ℤ,
    D'.coloredBracket (c ∘ κ.symm) =
      if u then invert (D.coloredBracket c) else D.coloredBracket c :=
  let ⟨_, hκ⟩ := h.exists_componentEquiv
  ⟨_, h.coloredBracket_eq hκ⟩

/-- A symmetry keeps the coloured Jones polynomials, up to inverting the variable when it
exchanges the layers. -/
theorem coloredJones_eq (n : ℤ) :
    D'.coloredJones n = if u then invert (D.coloredJones n) else D.coloredJones n := by
  obtain ⟨κ, hκ⟩ := h.exists_coloredBracket_eq
  have hb : (D'.coloredBracket fun _ => n - 1) = _ := hκ fun _ => n - 1
  rw [coloredJones, coloredJones, hb, h.writhe_eq]
  cases u
  · rfl
  · have hs : ((n - 1) * (1 + -D.writhe)).negOnePow = ((n - 1) * (1 + D.writhe)).negOnePow :=
      Int.negOnePow_eq_iff _ _ |>.2 ⟨-((n - 1) * D.writhe), by ring⟩
    simp only [if_true, map_mul, invert_C, invert_T, hs, mul_neg]

end Symmetry

/-- Diagrams that differ in the numbering of the crossings have the same coloured brackets. -/
theorem IsIso.exists_coloredBracket_eq (h : D.IsIso D') : ∃ κ : D.Component ≃ D'.Component,
    ∀ c : D.Component → ℤ, D'.coloredBracket (c ∘ κ.symm) = D.coloredBracket c :=
  let ⟨s⟩ := Symmetry.nonempty_of_isIso h
  s.exists_coloredBracket_eq

/-- Diagrams that differ in the numbering of the crossings have the same coloured Jones
polynomials. -/
theorem IsIso.coloredJones_eq (h : D.IsIso D') (n : ℤ) : D.coloredJones n = D'.coloredJones n :=
  let ⟨s⟩ := Symmetry.nonempty_of_isIso h
  (s.coloredJones_eq n).symm

variable (D)

/-- Reversing every component does not change the coloured brackets. -/
theorem exists_coloredBracket_reverse : ∃ κ : D.Component ≃ D.reverse.Component,
    ∀ c : D.Component → ℤ, D.reverse.coloredBracket (c ∘ κ.symm) = D.coloredBracket c :=
  (Symmetry.ofReverse D).exists_coloredBracket_eq

/-- Reversing every component does not change the coloured Jones polynomials. -/
theorem coloredJones_reverse (n : ℤ) : D.reverse.coloredJones n = D.coloredJones n :=
  (Symmetry.ofReverse D).coloredJones_eq n

/-- The coloured brackets of the mirror image are those of the diagram at `A⁻¹`. -/
theorem exists_coloredBracket_mirror : ∃ κ : D.Component ≃ D.mirror.Component,
    ∀ c : D.Component → ℤ, D.mirror.coloredBracket (c ∘ κ.symm) = invert (D.coloredBracket c) :=
  (Symmetry.ofMirror D).exists_coloredBracket_eq

/-- The coloured Jones polynomials of the mirror image are those of the diagram at `A⁻¹`. -/
theorem coloredJones_mirror (n : ℤ) : D.mirror.coloredJones n = invert (D.coloredJones n) :=
  (Symmetry.ofMirror D).coloredJones_eq n

/-- The highest reduced degree of the mirror image is minus the lowest one of the diagram. -/
theorem reducedColoredJonesMaxDegree_mirror (n : ℕ) :
    D.mirror.reducedColoredJonesMaxDegree n = -D.reducedColoredJonesMinDegree n := by
  have hb : maxQDegree (bracketQInt n) = -minQDegree (bracketQInt n) := by
    conv_lhs => rw [← invert_bracketQInt (n : ℤ)]
    rw [maxQDegree_invert]
  rw [reducedColoredJonesMaxDegree, reducedColoredJonesMinDegree, coloredJones_mirror,
    maxQDegree_invert, hb]
  ring

/-- The lowest reduced degree of the mirror image is minus the highest one of the diagram. -/
theorem reducedColoredJonesMinDegree_mirror (n : ℕ) :
    D.mirror.reducedColoredJonesMinDegree n = -D.reducedColoredJonesMaxDegree n := by
  have hb : minQDegree (bracketQInt n) = -maxQDegree (bracketQInt n) := by
    conv_lhs => rw [← invert_bracketQInt (n : ℤ)]
    rw [minQDegree_invert]
  rw [reducedColoredJonesMaxDegree, reducedColoredJonesMinDegree, coloredJones_mirror,
    minQDegree_invert, hb]
  ring

end LinkDiagram

end Canon
