import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.Assembly
import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.CableLoops
import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.GridLetters
import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.Network

/-!
# The bracket of a cable as a state sum over letters

If the loops of all states of a cable, weighted by `A` to the number of `A`-smoothings less that
of `B`-smoothings, sum to the state sum over letters, the bracket of the cable is that state sum
times a circle for each parallel of a free circle. When this holds for every cable, the coloured
Jones function of the diagram is the state sum on irreducible modules, hence q-holonomic.
-/

noncomputable section

namespace Canon.QHolonomicity

open LaurentPolynomial Loops

theorem val_laurentVariable_zpow (k : ℤ) : ((laurentVariable ^ k : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) = T k :=
    by
  obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [zpow_natCast, Units.val_pow_eq_pow_val, laurentVariable, IsUnit.unit_spec, T_pow, mul_one]
  · rw [zpow_neg, zpow_natCast]
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [Units.val_pow_eq_pow_val, laurentVariable, IsUnit.unit_spec, T_pow, ← T_add, ← T_zero]
    congr 1
    ring

theorem circleValue_eq_laurentVariable :
    circleValue = -(laurentVariable : ℤ[T;T⁻¹]) ^ 2 - (↑laurentVariable⁻¹ : ℤ[T;T⁻¹]) ^ 2 := by
  rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_natCast,
    ← zpow_neg_one, ← zpow_mul, val_laurentVariable_zpow, val_laurentVariable_zpow]
  rfl

/-- The bracket of a cable is the state sum over letters and a circle for each free parallel. -/
theorem kauffmanBracket_cable_eq {D : LinkDiagram} {j : D.Component → ℕ}
    {s : Fin D.numCrossings × Bool → ℤ}
    (h : ∑ B : Finset (Fin (D.cable j).numCrossings),
        ((laurentVariable ^ (((D.cable j).numCrossings : ℤ) - 2 * B.card) : (ℤ[T;T⁻¹])ˣ) :
          ℤ[T;T⁻¹]) *
          (-(laurentVariable : ℤ[T;T⁻¹]) ^ 2 - (↑laurentVariable⁻¹ : ℤ[T;T⁻¹]) ^ 2) ^
            loops modelEdge (modelPairing D j B) Finset.univ =
      cableStateSum laurentVariable D s j) :
    (D.cable j).kauffmanBracket =
      circleValue ^ (∑ k, j (Sum.inr k)) * cableStateSum laurentVariable D s j := by
  rw [kauffmanBracket_cable, freeParallels_eq_sum, ← h]
  simp only [val_laurentVariable_zpow, ← circleValue_eq_laurentVariable]

section Map

variable {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (A : Rˣ)

theorem map_crossingWeight (pos : Bool) (u l u' l' : Bool) :
    φ (crossingWeight A pos u l u' l') = crossingWeight (Units.map φ A) pos u l u' l' := by
  cases pos <;> simp [crossingWeight, apply_ite φ]

theorem map_rowWeight (pos : Bool) : ∀ {n : ℕ} (u : Bool) (l : Fin n → Bool) (u' : Bool)
    (l' : Fin n → Bool), φ (rowWeight A pos u l u' l') =
      rowWeight (Units.map φ A) pos u l u' l'
  | 0, u, l, u', l' => by simp [rowWeight, apply_ite φ]
  | n + 1, u, l, u', l' => by
    cases pos <;> simp [rowWeight, map_crossingWeight φ A, map_rowWeight]

theorem map_gridWeight (pos : Bool) : ∀ {m n : ℕ} (u : Fin m → Bool) (l : Fin n → Bool)
    (u' : Fin m → Bool) (l' : Fin n → Bool), φ (gridWeight A pos u l u' l') =
      gridWeight (Units.map φ A) pos u l u' l'
  | 0, n, u, l, u', l' => by simp [gridWeight, apply_ite φ]
  | m + 1, n, u, l, u', l' => by
    cases pos <;> simp [gridWeight, map_sum, map_rowWeight φ A, map_gridWeight]

theorem map_cableStateSum (D : LinkDiagram) (s : Fin D.numCrossings × Bool → ℤ)
    (j : D.Component → ℕ) :
    φ (cableStateSum A D s j) = cableStateSum (Units.map φ A) D s j := by
  have e : Units.map (φ : R →* S) (-A ^ 2) = -Units.map (φ : R →* S) A ^ 2 :=
    Units.ext (by simp)
  simp only [cableStateSum, map_sum, map_mul, map_prod, map_gridWeight]
  refine Finset.sum_congr rfl fun w _ => congrArg (_ * ·) (Finset.prod_congr rfl fun v _ => ?_)
  rw [← MonoidHom.coe_coe, ← Units.coe_map, map_zpow]
  exact congrArg (fun u : Sˣ => ((u ^ _ : Sˣ) : S)) e

end Map

theorem map_laurentVariable : Units.map intLaurentToRatFunc laurentVariable = bracketUnit :=
  Units.ext ((intLaurentToRatFunc_T 1).trans (by rw [zpow_one]))

/-- The state sum on irreducible modules, continued to all integers, at natural dimensions. -/
theorem network_irreducible_eq_irreducibleStateSum {K : Type*} [Field K] {A : Kˣ}
    (hA : ∀ k : ℤ, A ^ k = 1 → k = 0) (D : LinkDiagram) (s : Fin D.numCrossings × Bool → ℤ)
    (n : D.Component → ℕ) :
    network D A s (fun i => WeightModule.irreducible A (n i)) =
      irreducibleStateSum A D s (fun i => (n i : ℤ)) *
        ∏ k, qInt (-A ^ 2) (n (Sum.inr k) : ℤ) := by
  have hafter : ∀ (w : ∀ v, Fin (n (D.componentAt v))) v,
      ((after (X := fun i => Fin (n i)) w v : ℕ) : ℤ) = (w (D.nextVisit v) : ℕ) := by
    intro w v
    have key : ∀ {i i' : D.Component} (e : i = i') (x : Fin (n i)),
        ((e ▸ x : Fin (n i')) : ℕ) = x := by
      rintro i _ rfl x
      rfl
    exact congrArg Nat.cast (key _ _)
  rw [network, irreducibleStateSum_natCast]
  refine congrArg₂ (· * ·) (Finset.sum_congr rfl fun w _ => ?_)
    (Finset.prod_congr rfl fun k _ => circleTrace_irreducible A _)
  rw [networkTerm, irreducibleStateTerm]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun c _ => ?_)
    (Finset.prod_congr rfl fun v _ => ?_)
  · rw [WeightModule.braiding_irreducible hA, hafter, hafter]
  · simp [WeightModule.irreducible]

/-- If the brackets of all cables of a diagram are state sums over letters, turned by the same
exponents, its coloured bracket is the state sum on irreducible modules. -/
theorem intLaurentToRatFunc_coloredBracket (D : LinkDiagram)
    (s : Fin D.numCrossings × Bool → ℤ)
    (h : ∀ j : D.Component → ℕ, (D.cable j).kauffmanBracket =
      circleValue ^ (∑ k, j (Sum.inr k)) * cableStateSum laurentVariable D s j)
    (n : D.Component → ℕ) :
    intLaurentToRatFunc (D.coloredBracket fun i => (n i : ℤ) - 1) =
      network D bracketUnit s (fun i => WeightModule.irreducible bracketUnit (n i)) := by
  rw [network_irreducible (forall_pow_ne_one bracketUnit_zpow_inj), LinkDiagram.coloredBracket,
    LinkDiagram.decoratedBracket, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h, map_mul, map_mul, map_cableStateSum, map_laurentVariable, map_pow,
    circleValue_eq_laurentVariable, Finset.prod_pow_eq_pow_sum, eq_intCast, map_intCast]
  simp only [map_sub, map_neg, map_pow, ← map_laurentVariable, Units.coe_map, Units.coe_map_inv,
    MonoidHom.coe_coe]
  push_cast
  ring

/-- If the brackets of all cables of a diagram are state sums over letters, turned by the same
exponents, its coloured Jones function is q-holonomic. -/
theorem isQHolonomic_coloredJonesFunction_of_cable {p : ℕ} (D : LinkDiagram)
    (e : Fin p ≃ D.Component) (s : Fin D.numCrossings × Bool → ℤ)
    (h : ∀ j : D.Component → ℕ, (D.cable j).kauffmanBracket =
      circleValue ^ (∑ k, j (Sum.inr k)) * cableStateSum laurentVariable D s j) :
    IsQHolonomic (D.coloredJonesFunction e) :=
  isQHolonomic_coloredJonesFunction_of D e s fun n => by
    rw [intLaurentToRatFunc_coloredBracket D s h n,
      network_irreducible_eq_irreducibleStateSum bracketUnit_zpow_inj]

/-- If the loops of every cable are sums over letters turned by the same exponents, the coloured
Jones function is q-holonomic. -/
theorem isQHolonomic_coloredJonesFunction_of_hasModelWeight {p : ℕ} (D : LinkDiagram)
    (e : Fin p ≃ D.Component) (d : Fin D.numCrossings × Bool → ℤ)
    (h : ∀ j : D.Component → ℕ, HasModelWeight (j := j) laurentVariable d) :
    IsQHolonomic (D.coloredJonesFunction e) :=
  isQHolonomic_coloredJonesFunction_of_cable D e (portTurning D d) fun j =>
    kauffmanBracket_cable_eq (sum_states_eq_cableStateSum laurentVariable d (h j))

end Canon.QHolonomicity

end
