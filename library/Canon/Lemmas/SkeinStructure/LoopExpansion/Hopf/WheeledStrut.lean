import Canon.Lemmas.Jacobi.GaussianParts.ColouredDiffOp
import Canon.Lemmas.Jacobi.GaussianParts.StrutPower
import Canon.Lemmas.Jacobi.Wheeling.AllColours
import Canon.Lemmas.Jacobi.Wheeling.DoublingPairing
import Canon.Lemmas.RingTheory.GradedCompletion
import Canon.Lemmas.SkeinStructure.LoopExpansion.Hopf.StrutTaylor

/-!
# Wheeling the exponential of the strut between two colours

For two different colours `x` and `z` the wheeling map at `x` turns the exponential of the strut
between them, times a series at `z`, into the same product times the wheels element at `z`: each
wheel glues all its legs to struts, and so moves to `z`.

## Main results

* `SkeinStructure.LoopExpansion.wheelingMap_quadraticExp_strut`: the statement.
* `SkeinStructure.LoopExpansion.wheelingOver_quadraticExp_inverse`: for two colours, with the
  inverse of the wheels element at one end.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Jacobi Jacobi.TangleSpace Jacobi.GaussianParts
open Jacobi.TangleDiagram (struts)

variable {k : Type*} [Field k] [CharZero k] {p : ℕ}

omit [CharZero k] in
/-- The strut between two different colours, as the parallel struts with one strut. -/
theorem of_struts_one_eq_colouredStrut {z x : Colour p} (hzx : z ≠ x) :
    of k (colourKinds p) (struts z x hzx 1) = colouredStrut k z x := by
  refine (TangleSpace.of_iso (TangleDiagram.Iso.of_pair
    (D := struts z x hzx 1) (E := SmallDiagram.strandChord z x) (Equiv.refl _)
    (show (struts z x hzx 1).L ≃ (SmallDiagram.strandChord z x).L from
      (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2))
    (fun l => ?_) fun s => ?_)).symm
  · rcases l with ⟨v, -⟩ | (l | l)
    · exact v.elim
    all_goals fin_cases l; rfl
  · refine SiteKind.SameLegs.of_eq _ ?_
    by_cases h1 : s = z
    · subst h1
      simp [TangleDiagram.struts_legs_left, SmallDiagram.strandChord, hzx]
      rfl
    · by_cases h2 : s = x
      · subst h2
        simp [TangleDiagram.struts_legs_right, SmallDiagram.strandChord, h1]
        rfl
      · simp [TangleDiagram.struts_legs_of_ne _ _ _ _ h1 h2, SmallDiagram.strandChord, h1, h2]

omit [CharZero k] in
/-- The coloured strut has no direction. -/
theorem colouredStrut_comm (z x : Colour p) : colouredStrut k x z = colouredStrut k z x := by
  refine TangleSpace.of_iso (TangleDiagram.Iso.of_pair (Equiv.refl _)
    (show (SmallDiagram.strandChord x z).L ≃ (SmallDiagram.strandChord z x).L from
      (Equiv.swap 0 1 : Fin 2 ≃ Fin 2))
    (fun l => ?_) fun s => ?_)
  · rcases l with ⟨v, -⟩ | l
    · exact v.elim
    · fin_cases l <;> rfl
  · change List.Perm _ _
    simp only [SmallDiagram.strandChord, List.map_append]
    split_ifs
    all_goals first
      | exact List.Perm.refl _
      | exact List.Perm.swap _ _ []

/-- The term of degree `n` of the exponential of the strut between two different colours is the
class of `n` parallel struts, divided by `n!`. -/
theorem component_quadraticExp_strut {z x : Colour p} (hzx : z ≠ x) (n : ℕ) :
    GradedCompletion.component _ n
        (quadraticExp (Matrix.single z x (1 : k) + Matrix.single x z 1)) =
      (n.factorial : k)⁻¹ • of k (colourKinds p) (struts z x hzx n) := by
  have : Fact (∀ s, colourKinds p s = SiteKind.interval ∨
      colourKinds p s = SiteKind.asterisk) :=
    ⟨colourKinds_free p⟩
  have hsum : ∑ a, ∑ b, (Matrix.single z x (1 : k) + Matrix.single x z 1 :
      Matrix (Colour p) (Colour p) k) a b •
      colouredStrut k a b = (2 : k) • colouredStrut k z x := by
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
    simp [Matrix.single_apply, ite_smul, ite_and, colouredStrut_comm x z, two_smul]
  rw [component_quadraticExp, hsum, smul_pow, smul_smul, mul_assoc, ← mul_pow,
    inv_mul_cancel₀ two_ne_zero, one_pow, mul_one, of_struts_eq_pow,
    of_struts_one_eq_colouredStrut]

/-- **Wheeling moves to the other end of a strut.** At a colour `x` the wheeling map sends the
exponential of the strut between `x` and `z` times a series at `z` to its product with the
wheels element at `z`. -/
theorem wheelingMap_quadraticExp_strut {z x : Colour p} (hzx : z ≠ x)
    (b : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))) (d : ℕ) :
    wheelingMap k x (Or.inl rfl) (GradedCompletion.component _ d
        (quadraticExp (Matrix.single z x (1 : k) + Matrix.single x z 1) *
          GradedCompletion.map (atColour k z) (atColour_mem_degreePart z) b)) =
      GradedCompletion.component _ d
        (quadraticExp (Matrix.single z x (1 : k) + Matrix.single x z 1) * wheelsColour k z *
          GradedCompletion.map (atColour k z) (atColour_mem_degreePart z) b) := by
  have : Fact (∀ s, colourKinds p s = SiteKind.interval ∨
      colourKinds p s = SiteKind.asterisk) :=
    ⟨colourKinds_free p⟩
  set E := quadraticExp (Matrix.single z x (1 : k) + Matrix.single x z 1)
  set B := GradedCompletion.map (atColour k z) (atColour_mem_degreePart z) b
  have hE : ∀ i, GradedCompletion.component _ i E =
      (i.factorial : k)⁻¹ • of k (colourKinds p) (struts z x hzx i) :=
    component_quadraticExp_strut hzx
  have hcol : ∀ c : OpenSpace k, colourHom k (colourKinds p) z rfl c = atColour k z c := fun c =>
    (colourHom_apply _ _ _ _ _).trans (union_one_eq_atColour z c)
  have hfree : ∀ j, legFree (colourKinds p) x (Or.inl rfl) (GradedCompletion.component _ j B) =
      GradedCompletion.component _ j B := fun j => by
    rw [GradedCompletion.component_map, ← hcol]
    exact legFree_colourHom _ _ (Or.inl rfl) rfl hzx.symm _
  -- the operator of one term of the wheels element on one term of the exponential
  have hdiff : ∀ e i, diffOp k x (Or.inl rfl) (GradedCompletion.component _ e (wheelsElement k))
      (GradedCompletion.component _ i E) =
      if e ≤ i then GradedCompletion.component _ (i - e) E *
        GradedCompletion.component _ e (wheelsColour k z) else 0 := by
    intro e i
    rw [hE, map_smul, diffOp_struts rfl rfl hzx (component_wheelsElement_mem_balancedPart k e),
      smul_smul, hcol, ← GradedCompletion.component_map (atColour k z)
        (atColour_mem_degreePart z), map_atColour_wheelsElement]
    split_ifs with h
    · rw [hE, smul_mul_assoc]
      congr 1
      rw [← Nat.factorial_mul_descFactorial h, Nat.cast_mul, mul_inv, mul_assoc,
        inv_mul_cancel₀
          (Nat.cast_ne_zero.2 (Nat.descFactorial_eq_zero_iff_lt.not.2 (not_lt.2 h))),
        mul_one]
    · rw [Nat.descFactorial_eq_zero_iff_lt.2 (not_le.1 h), Nat.cast_zero, mul_zero, zero_smul]
  rw [wheelingMap_eq_diffOpUpTo k x (Or.inl rfl)
      (GaussianParts.degreePart_le_legsLE x d (GradedCompletion.component_mem d _)),
    diffOpUpTo_apply, LinearMap.sum_apply, GradedCompletion.component_mul,
    GradedCompletion.component_mul]
  simp only [map_sum, diffOp_mul_of_legFree_eq _ x (Or.inl rfl) _ _ (hfree _), hdiff]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq1 : q.1 ≤ d := Nat.le.intro (Finset.mem_antidiagonal.1 hq)
  rw [← Finset.sum_mul, GradedCompletion.component_mul]
  congr 1
  rw [← Finset.sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j =>
      GradedCompletion.component _ i E * GradedCompletion.component _ j (wheelsColour k z)),
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr ?_ fun e he => ?_
  · ext e
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  · rw [Finset.mem_range] at he
    rw [Nat.succ_sub_one, Nat.sub_sub_self (Nat.lt_succ_iff.1 he)]

/-- Wheeling both colours of the exponential of a strut, with the inverse of the wheels element
at the colour `0`, leaves the exponential times the wheels element at the colour `1`. -/
theorem wheelingOver_quadraticExp_inverse (d : ℕ) :
    wheelingOver k (colourKinds 2) (List.finRange 2) (fun _ _ => Or.inl rfl)
        (GradedCompletion.component _ d
          (quadraticExp (!![0, 1; 1, 0] : Matrix (Colour 2) (Colour 2) k) *
            GradedCompletion.map (atColour k 0) (atColour_mem_degreePart 0)
              (Ring.inverse (wheelsElement k)))) =
      GradedCompletion.component _ d
        (quadraticExp (!![0, 1; 1, 0] : Matrix (Colour 2) (Colour 2) k) * wheelsColour k 1) := by
  have hS : (!![0, 1; 1, 0] : Matrix (Colour 2) (Colour 2) k) =
      Matrix.single 0 1 1 + Matrix.single 1 0 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  have hΩ := Ring.mul_inverse_cancel _ (GradedCompletion.isUnit_of_component_zero_eq_one _
    (Jacobi.component_zero_wheelsElement k))
  have h1 : GradedCompletion.map (atColour k (1 : Colour 2)) (atColour_mem_degreePart 1) 1 = 1 :=
    map_one _
  simp only [show List.finRange 2 = [(0 : Fin 2), 1] from rfl, wheelingOver_cons,
    wheelingOver_nil, LinearMap.comp_id, LinearMap.comp_apply]
  rw [hS, wheelingMap_quadraticExp_strut (show (0 : Colour 2) ≠ 1 by decide), mul_assoc,
    ← map_atColour_wheelsElement 0, ← map_mul, hΩ, map_one, mul_one,
    ← mul_one (quadraticExp _), ← h1, add_comm,
    wheelingMap_quadraticExp_strut (show (1 : Colour 2) ≠ 0 by decide), h1, mul_one, mul_one]

end SkeinStructure.LoopExpansion
