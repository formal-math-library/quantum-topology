import Canon.Other.Proofs.KnotPolynomial.ColoredJones
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.ChebyshevQuantumInteger
import Canon.Other.Proofs.Lemmas.Knot.Cable.Grid
import Canon.Other.Proofs.Lemmas.Knot.DiagramExamples
import Canon.Other.Proofs.Lemmas.KnotPolynomial.StateSum
import Canon.Other.Proofs.Lemmas.QuantumGroup.QBinomial

/-!
# Small coloured Jones polynomials

The coloured Jones polynomial of the circle in every colour, the coloured bracket in colour two,
and the colour-two polynomial of the trefoil diagram.
-/

namespace Canon.LinkDiagram

open LaurentPolynomial

/-- A cable of the crossingless circle is that many circles. -/
theorem kauffmanBracket_cable_circle (j : (LinkDiagram.circles 1).Component → ℕ) :
    ((LinkDiagram.circles 1).cable j).kauffmanBracket =
      circleValue ^ j (Sum.inr ⟨0, Nat.one_pos⟩) := by
  have hn : ((LinkDiagram.circles 1).cable j).numCrossings = 0 := by
    simp [LinkDiagram.cable, LinkDiagram.ofSuccessor, LinkDiagram.circles,
        UnorientedDiagram.circles]
  have hf : ((LinkDiagram.circles 1).cable j).numFreeCircles = j (Sum.inr ⟨0, Nat.one_pos⟩) := by
    have hu : ∀ i : (LinkDiagram.circles 1).Component, i = Sum.inr ⟨0, Nat.one_pos⟩ := by
      rintro (⟨S, hS⟩ | ⟨k, hk⟩)
      · obtain ⟨x, -, -⟩ := Finset.mem_image.1 hS
        exact x.1.elim0
      · exact congrArg Sum.inr (Fin.ext (Nat.lt_one_iff.1 hk))
    show ∑ i ∈ Finset.univ.filter _, j i = _
    rw [Finset.filter_true_of_mem fun i _ v _ => v.1.elim0]
    refine (Finset.sum_eq_single _ (fun i _ h => absurd (hu i) h) fun h =>
        absurd (Finset.mem_univ _) h)
  have hz : ∀ (D : UnorientedDiagram), D.numCrossings = 0 →
      D.kauffmanBracket = circleValue ^ D.numFreeCircles := by
    intro D hD
    have : IsEmpty (Fin D.numCrossings) := by rw [hD]; exact Fin.isEmpty
    rw [UnorientedDiagram.kauffmanBracket, Fintype.sum_unique]
    have hc : D.stateCircles default = D.numFreeCircles := by
      have h0 : numClassesUnder D.edge (D.smoothPartner default) = 0 := by
        rw [numClassesUnder, Finset.card_eq_zero, Finset.image_eq_empty]
        exact Finset.eq_empty_of_forall_notMem fun x _ => isEmptyElim x.1
      simp [UnorientedDiagram.stateCircles, h0]
    rw [hc, Finset.card_eq_zero.2 (Finset.eq_empty_of_isEmpty _), hD]
    simp
  rw [hz _ hn, hf]

/-- The coloured bracket of the circle is the Chebyshev polynomial at the circle value. -/
theorem coloredBracket_circle (c : ℤ) :
    ((LinkDiagram.circles 1).coloredBracket fun _ => c) =
      (Polynomial.Chebyshev.S ℤ c).eval₂ (LaurentPolynomial.C (R := ℤ)) circleValue := by
  set i₀ : (LinkDiagram.circles 1).Component := Sum.inr ⟨0, Nat.one_pos⟩ with hi₀
  have hu : ∀ i : (LinkDiagram.circles 1).Component, i = i₀ := by
    rintro (⟨S, hS⟩ | ⟨k, hk⟩)
    · obtain ⟨x, -, -⟩ := Finset.mem_image.1 hS
      exact x.1.elim0
    · exact congrArg Sum.inr (Fin.ext (Nat.lt_one_iff.1 hk))
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, LinkDiagram.coloredBracket,
    LinkDiagram.decoratedBracket]
  refine Finset.sum_bij (fun j _ => j i₀) (fun j hj => Fintype.mem_piFinset.1 hj i₀)
    (fun a _ b _ h => funext fun i => by rw [hu i]; exact h)
    (fun m hm => ⟨fun _ => m, Fintype.mem_piFinset.2 fun _ => hm, rfl⟩) fun j _ => ?_
  rw [kauffmanBracket_cable_circle, Finset.prod_eq_single i₀ (fun i _ h => absurd (hu i) h)
    (fun h => absurd (Finset.mem_univ _) h)]

/-- The coloured Jones polynomial of the circle is the quantum integer. -/
theorem coloredJones_circle (m : ℕ) :
    (LinkDiagram.circles 1).coloredJones (m + 1 : ℕ) = bracketQInt (m + 1 : ℕ) := by
  have hw : (LinkDiagram.circles 1).writhe = 0 := by
    exact Finset.sum_eq_zero fun c _ => c.elim0
  have hc : circleValue = -(((isUnit_T (R := ℤ) 2).unit : LaurentPolynomial ℤ) +
      (((isUnit_T (R := ℤ) 2).unit)⁻¹ : (LaurentPolynomial ℤ)ˣ)) := by
    have hinv : ((((isUnit_T (R := ℤ) 2).unit)⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) =
        T (-2) := by
      rw [← Units.mul_eq_one_iff_inv_eq, IsUnit.unit_spec, ← T_add]; simp
    rw [hinv, IsUnit.unit_spec, circleValue]; ring
  rw [LinkDiagram.coloredJones, hw, coloredBracket_circle, ← Polynomial.eval_map,
    show (LaurentPolynomial.C : ℤ →+* LaurentPolynomial ℤ) =
      algebraMap ℤ _ from RingHom.ext_int _ _,
    Polynomial.Chebyshev.map_S, hc, show ((m + 1 : ℕ) : ℤ) - 1 = m by push_cast; ring,
    chebyshevS_eval_neg_eq_qInt, bracketQInt]
  rcases Nat.even_or_odd m with he | ho
  · simp [Int.negOnePow_even _ ((Int.even_coe_nat m).2 he), he.neg_one_pow]
  · simp [Int.negOnePow_odd _ (Int.odd_coe_nat m |>.2 ho), ho.neg_one_pow]

/-- The reduced coloured Jones polynomial of the circle is one. -/
theorem reducedColoredJones_circle (m : ℕ) :
    (LinkDiagram.circles 1).reducedColoredJones (m + 1 : ℕ) = 1 := by
  rw [LinkDiagram.reducedColoredJones, coloredJones_circle, div_self]
  rw [bracketQInt, map_qInt]
  refine qInt_ne_zero _ ?_
  simp only [Units.coe_map, MonoidHom.coe_coe, IsUnit.unit_spec, intLaurentToRatFunc,
    LaurentPolynomial.eval₂_T, zpow_ofNat, Units.val_pow_eq_pow_val, Units.val_mk0, ← pow_mul,
    ← RatFunc.algebraMap_X, ← map_pow]
  rw [← map_one (algebraMap (Polynomial ℚ) (RatFunc ℚ)),
    (RatFunc.algebraMap_injective ℚ).ne_iff]
  intro h
  simpa using congrArg Polynomial.natDegree h

/-- A cable with one parallel of each component is the diagram itself, renumbered. -/
theorem cable_one_isIso (D : LinkDiagram) :
    D.toUnorientedDiagram.IsIso (D.cable fun _ => 1).toUnorientedDiagram := by
  obtain ⟨hf, φ, hedge, -, -⟩ := D.isGridCable_cable (m := 1)
  refine ⟨by simpa using hf.symm, ⟨fun c => φ.symm (c, 0, 0), fun y => (φ y).1,
    fun c => by simp, fun y => ?_⟩, fun _ => false, ?_⟩
  · show φ.symm ((φ y).1, 0, 0) = y
    rw [show ((φ y).1, (0 : Fin 1), (0 : Fin 1)) = φ y from
      Prod.ext rfl (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))]
    simp
  intro ψ x
  have key := hedge x 0 (φ.symm (x.1, 0, 0), x.2) (Prod.ext
    ((φ.apply_symm_apply _).trans (Prod.ext rfl (Prod.ext (Subsingleton.elim _ _)
      (Subsingleton.elim _ _))))
    rfl)
  simp only [ψ, Bool.false_eq_true, if_false, add_zero, Equiv.coe_fn_mk]
  refine Prod.ext (φ.injective ?_) (congrArg Prod.snd key).symm
  rw [Equiv.apply_symm_apply]
  have h1 : (φ ((D.cable fun _ => 1).edge (φ.symm (x.1, 0, 0), x.2)).1).1 = (D.edge x).1 :=
    congrArg (fun z => z.1.1) key
  exact Prod.ext h1.symm (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))

/-- In colour two the coloured bracket is the bracket. -/
theorem coloredBracket_one_eq_kauffmanBracket (D : LinkDiagram) :
    (D.coloredBracket fun _ => 1) = D.kauffmanBracket := by
  rw [LinkDiagram.coloredBracket, LinkDiagram.decoratedBracket]
  simp only [Polynomial.Chebyshev.S_one, Polynomial.support_X, Fintype.piFinset_singleton]
  simp [(cable_one_isIso D).kauffmanBracket_eq]

/-- The bracket of the positive trefoil diagram. -/
theorem kauffmanBracket_trefoil :
    LinkDiagram.trefoil.kauffmanBracket = (T (-7) - T (-3) - T 5) * circleValue := by
  have hs : ∀ B : Finset (Fin LinkDiagram.trefoil.toUnorientedDiagram.numCrossings),
      LinkDiagram.trefoil.toUnorientedDiagram.stateCircles B =
        ![2, 1, 2, 3] ⟨B.card % 4, Nat.mod_lt _ (by norm_num)⟩ := by
    simp only [UnorientedDiagram.stateCircles_eq_card_least]
    decide +kernel
  have hb : ∀ f : Finset (Fin 3) → ℤ[T;T⁻¹], ∑ B, f B =
      f ∅ + f {0} + f {1} + f {2} + f {0, 1} + f {0, 2} + f {1, 2} + f {0, 1, 2} := by
    intro f
    rw [show (Finset.univ : Finset (Finset (Fin 3))) =
      {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} from by decide]
    repeat' rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    ring
  rw [UnorientedDiagram.kauffmanBracket]
  simp only [hs]
  refine (hb _).trans ?_
  simp only [LinkDiagram.trefoil, LinkDiagram.twoBraid, circleValue, Finset.card_empty,
    Finset.card_singleton, Finset.card_pair (show (0 : Fin 3) ≠ 1 by decide),
    Finset.card_pair (show (0 : Fin 3) ≠ 2 by decide),
    Finset.card_pair (show (1 : Fin 3) ≠ 2 by decide),
    show ({0, 1, 2} : Finset (Fin 3)).card = 3 from rfl]
  norm_num
  simp only [pow_succ, pow_zero, one_mul, mul_sub, sub_mul, mul_neg, neg_mul, ← T_add]
  norm_num
  ring

/-- The reduced coloured Jones polynomial of the trefoil in colour two. -/
theorem reducedColoredJones_trefoil_two :
    LinkDiagram.trefoil.reducedColoredJones 2 =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X ^ 12 + Polynomial.X ^ 4 - 1) /
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X ^ 16) := by
  have hw : LinkDiagram.trefoil.writhe = 3 := by decide
  have h2 : bracketQInt 2 = T 2 + T (-2) := by
    show qInt _ ((2 : ℕ) : ℤ) = _
    rw [qInt_natCast, qNat_two, IsUnit.unit_spec]
    congr 1
    rw [← Units.mul_eq_one_iff_inv_eq, IsUnit.unit_spec, ← T_add]
    simp
  have hJ : LinkDiagram.trefoil.coloredJones 2 =
      (T (-4) + T (-12) - T (-16)) * bracketQInt 2 := by
    rw [LinkDiagram.coloredJones, hw, show (2 : ℤ) - 1 = 1 by norm_num,
        coloredBracket_one_eq_kauffmanBracket,
      kauffmanBracket_trefoil, h2]
    rw [circleValue, show ((1 * (1 + 3) : ℤ).negOnePow : ℤ) = 1 from rfl, map_one, one_mul]
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_neg, neg_mul, ← T_add]
    norm_num only
    ring
  rw [LinkDiagram.reducedColoredJones, hJ, map_mul, mul_div_assoc, div_self, mul_one]
  · simp only [intLaurentToRatFunc, map_add, map_sub, LaurentPolynomial.eval₂_T, map_pow,
      RatFunc.algebraMap_X, map_one, Units.val_zpow_eq_zpow_val, Units.val_mk0]
    field_simp [RatFunc.X_ne_zero]
  · rw [bracketQInt, map_qInt]
    show qInt _ ((2 : ℕ) : ℤ) ≠ 0
    refine qInt_ne_zero _ ?_
    simp only [Units.coe_map, MonoidHom.coe_coe, IsUnit.unit_spec, intLaurentToRatFunc,
      LaurentPolynomial.eval₂_T, zpow_ofNat, Units.val_pow_eq_pow_val, Units.val_mk0, ← pow_mul,
      ← RatFunc.algebraMap_X, ← map_pow]
    rw [← map_one (algebraMap (Polynomial ℚ) (RatFunc ℚ)),
      (RatFunc.algebraMap_injective ℚ).ne_iff]
    intro h
    simpa using congrArg Polynomial.natDegree h

/-- In colour one the reduced coloured Jones polynomial of every diagram is one. -/
theorem reducedColoredJones_one (D : LinkDiagram) : D.reducedColoredJones 1 = 1 := by
  have hB : ∀ E : UnorientedDiagram, E.numCrossings = 0 → E.numFreeCircles = 0 →
      E.kauffmanBracket = 1 := by
    intro E hD hF
    have : IsEmpty (Fin E.numCrossings) := by rw [hD]; exact Fin.isEmpty
    rw [UnorientedDiagram.kauffmanBracket, Fintype.sum_unique]
    have h0 : numClassesUnder E.edge (E.smoothPartner default) = 0 := by
      rw [numClassesUnder, Finset.card_eq_zero, Finset.image_eq_empty]
      exact Finset.eq_empty_of_forall_notMem fun x _ => isEmptyElim x.1
    rw [UnorientedDiagram.stateCircles, h0, hF,
      Finset.card_eq_zero.2 (Finset.eq_empty_of_isEmpty _), hD]
    simp
  have hz : (D.cable fun _ => 0).kauffmanBracket = 1 := by
    refine hB _ ?_ ?_
    · show ∑ c, D.strandCopies (fun _ => 0) (c, false) * D.strandCopies (fun _ => 0) (c, true) = 0
      simp [strandCopies]
    · show ∑ i ∈ Finset.univ.filter _, (fun _ => 0) i = 0
      simp
  have hc : (D.coloredBracket fun _ => 0) = 1 := by
    rw [coloredBracket, decoratedBracket]
    simp only [Polynomial.Chebyshev.S_zero]
    rw [show ((1 : Polynomial ℤ).support) = {0} by
      rw [← Polynomial.C_1, Polynomial.support_C one_ne_zero], Fintype.piFinset_singleton]
    simp [hz]
  have hq : bracketQInt 1 = 1 := by
    show qInt _ ((1 : ℕ) : ℤ) = 1
    rw [qInt_natCast, qNat_one]
  rw [reducedColoredJones, coloredJones, show (1 : ℤ) - 1 = 0 by norm_num, hc, hq]
  simp

end Canon.LinkDiagram
