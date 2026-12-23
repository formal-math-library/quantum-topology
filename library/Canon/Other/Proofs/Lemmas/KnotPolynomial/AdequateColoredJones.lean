import Canon.Other.Proofs.KnotPolynomial.ColoredJones
import Canon.Other.Proofs.Lemmas.Knot.Cable.Grid
import Canon.Other.Proofs.Lemmas.KnotPolynomial.AdequateBracket
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ChebyshevTopTerm
import Canon.Other.Proofs.Lemmas.KnotPolynomial.JonesSpecialValues

/-!
# Brackets of uniform cables and quantum integers

The bracket of the `m`-cable of an `A`-adequate diagram has the highest term `± A^(m² c + 2 m s_A)`.
The coloured bracket of a knot diagram is the Chebyshev combination of the brackets of these
cables, and the quantum integer `[n]` has the highest term `A^(2 (n - 1))`.
-/

open LaurentPolynomial Finset

namespace Canon

namespace UnorientedDiagram

variable (D : UnorientedDiagram)

theorem card_component_eq_numComponents : Fintype.card D.Component = D.numComponents := by
  simp only [Component, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin, numComponents]
  rfl

end UnorientedDiagram

namespace LinkDiagram

variable {D : LinkDiagram}

/-- The coloured bracket of a knot diagram as a combination of the brackets of its uniform
cables. -/
theorem coloredBracket_eq_sum_cable (hD : D.IsKnotDiagram) (N : ℤ) :
    (D.coloredBracket fun _ => N) = (Polynomial.Chebyshev.S ℤ N).sum fun m a =>
      LaurentPolynomial.C a * (D.cable fun _ => m).kauffmanBracket := by
  have hcard : Fintype.card D.Component = 1 :=
    (UnorientedDiagram.card_component_eq_numComponents _).trans hD
  obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.1 hcard
  rw [coloredBracket, decoratedBracket, Polynomial.sum_def]
  refine Finset.sum_bij' (fun j _ => j i₀) (fun m _ => fun _ => m)
    (fun j hj => Fintype.mem_piFinset.1 hj i₀) (fun m hm => Fintype.mem_piFinset.2 fun _ => hm)
    (fun j _ => funext fun i => by rw [hi₀ i]) (fun m _ => rfl) fun j _ => ?_
  rw [Fintype.prod_eq_single i₀ fun i hi => absurd (hi₀ i) hi,
    show (fun _ : D.Component => j i₀) = j from funext fun i => by rw [hi₀ i]]

theorem cable_zero_kauffmanBracket (D : LinkDiagram) :
    (D.cable fun _ => 0).kauffmanBracket = 1 := by
  have h0 : (D.cable fun _ => 0).numCrossings = 0 := by
    show (∑ c, D.strandCopies (fun _ => 0) (c, false) * D.strandCopies (fun _ => 0) (c, true)) = 0
    exact Finset.sum_eq_zero fun c _ => Nat.mul_zero _
  have hf : (D.cable fun _ => 0).numFreeCircles = 0 :=
    Finset.sum_eq_zero fun i _ => rfl
  have he : IsEmpty (Fin (D.cable fun _ => 0).numCrossings) := by rw [h0]; infer_instance
  rw [UnorientedDiagram.kauffmanBracket, Fintype.sum_subsingleton _ ∅]
  simp [UnorientedDiagram.stateCircles, numClassesUnder, univ_eq_empty, h0, hf]

/-- The highest term of the bracket of a cable of an `A`-adequate diagram. -/
theorem hasTopTerm_kauffmanBracket_cable (hA : D.IsAAdequate) (m : ℕ) :
    HasTopTerm (D.cable fun _ => m).kauffmanBracket
      (m ^ 2 * D.numCrossings + 2 * m * D.stateCircles ∅ : ℤ)
      ((-1) ^ (m * D.stateCircles ∅)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [cable_zero_kauffmanBracket]
    simpa using hasTopTerm_C_mul_T (1 : ℤ) 0
  · have : NeZero m := ⟨hm.ne'⟩
    have h := D.isGridCable_cable m
    have ht := (h.isAAdequate hA).hasTopTerm_kauffmanBracket
    convert ht using 1
    · rw [h.stateCircles_empty, show ((D.cable fun _ => m).numCrossings : ℤ) =
        (m : ℤ) ^ 2 * D.numCrossings by exact_mod_cast h.numCrossings_eq]
      push_cast
      ring
    · rw [h.stateCircles_empty]

end LinkDiagram

theorem bracketUnit_zpow (z : ℤ) :
    (((isUnit_T (R := ℤ) 2).unit ^ z : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) = T (2 * z) := by
  induction z using Int.induction_on with
  | zero => simp
  | succ z ih => rw [zpow_add_one, Units.val_mul, ih, IsUnit.unit_spec, ← T_add]; ring_nf
  | pred z ih =>
    rw [zpow_sub_one, Units.val_mul, ih]
    have hinv : (((isUnit_T (R := ℤ) 2).unit⁻¹ : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) = T (-2) := by
      refine Units.inv_eq_of_mul_eq_one_right ?_
      rw [IsUnit.unit_spec, ← T_add]; simp
    rw [hinv, ← T_add]; ring_nf

theorem invert_bracketQInt (n : ℤ) : invert (bracketQInt n) = bracketQInt n := by
  have key : ∀ k : ℕ, invert (qNat (isUnit_T (R := ℤ) 2).unit k) =
      qNat (isUnit_T (R := ℤ) 2).unit k := by
    intro k
    rw [qNat, map_sum]
    refine (Finset.sum_range_reflect _ k).symm.trans (Finset.sum_congr rfl fun j hj => ?_)
    have hj := Finset.mem_range.1 hj
    rw [bracketUnit_zpow, bracketUnit_zpow, invert_T]
    congr 1
    push_cast [Nat.cast_sub (show j ≤ k - 1 by omega), Nat.cast_sub (show 1 ≤ k by omega)]
    ring
  rw [bracketQInt, qInt]
  split <;> simp [map_neg, key]

/-- The highest term of the quantum integer. -/
theorem hasTopTerm_bracketQInt {n : ℕ} (hn : 1 ≤ n) :
    HasTopTerm (bracketQInt n) (2 * ((n - 1 : ℕ) : ℤ)) 1 := by
  rw [bracketQInt, qInt, if_pos (Int.natCast_nonneg n), Int.natAbs_natCast, qNat]
  have h := hasTopTerm_sum (Finset.range n)
    (f := fun j : ℕ =>
      (((isUnit_T (R := ℤ) 2).unit ^ ((n : ℤ) - 1 - 2 * j) : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]))
    (d := 2 * ((n - 1 : ℕ) : ℤ)) (a := fun j => if j = 0 then 1 else 0) fun j hj => ?_
  · simpa [Finset.mem_range, (by omega : 0 < n)] using h
  · have ht := hasTopTerm_C_mul_T (1 : ℤ) (2 * ((n : ℤ) - 1 - 2 * j))
    simp only [map_one, one_mul] at ht
    rw [bracketUnit_zpow]
    split_ifs with h0
    · subst h0
      convert ht using 1
      push_cast [Nat.cast_sub hn]
      ring
    · exact ht.of_lt (by omega)

namespace LinkDiagram

variable {D : LinkDiagram}

/-- A linear function of `n` is at most a multiple of `n` for `n ≥ 1`. -/
theorem exists_abs_linear_le (u v : ℚ) : ∃ C : ℚ, ∀ n : ℕ, 1 ≤ n → |u * n + v| ≤ C * n := by
  refine ⟨|u| + |v|, fun n hn => ?_⟩
  have hn' : (1 : ℚ) ≤ n := by exact_mod_cast hn
  calc |u * n + v| ≤ |u * n| + |v| := abs_add_le _ _
    _ ≤ |u| * n + |v| * n := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℚ) ≤ n)]
      nlinarith [abs_nonneg v]
    _ = (|u| + |v|) * n := by ring

theorem one_le_stateCircles_of_isKnotDiagram (hD : D.IsKnotDiagram)
    (B : Finset (Fin D.numCrossings)) : 1 ≤ D.stateCircles B :=
  D.one_le_stateCircles (le_of_eq hD.symm) B

end LinkDiagram

end Canon
