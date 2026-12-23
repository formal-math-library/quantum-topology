import Canon.Other.Proofs.KnotPolynomial.Conway
import Canon.Other.Proofs.Lemmas.Knot.ProjectionComponents
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ConwayAlexander.Cube
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.Uniqueness

/-!
# The Conway polynomial as a minor of the colouring matrix of a diagram

For a knot diagram the minor of the colouring matrix at any visit, at `t = T²`, is a power of
`T²` times the Conway polynomial in `z = T - T⁻¹`. As it is even in `T`, the Conway polynomial of
a knot is symmetric in `T` and `T⁻¹`.
-/

noncomputable section

open scoped LaurentPolynomial

namespace Canon

open LaurentPolynomial

namespace LinkDiagram

variable {D : LinkDiagram}

/-- A knot diagram with a crossing is one cycle of visits and has no free circle. -/
lemma numCycles_visitPerm_eq_one (hk : D.IsKnotDiagram) (v₀ : Fin D.numCrossings × Bool) :
    SkeinState.numCycles D.visitPerm = 1 ∧ D.numFreeCircles = 0 := by
  have h : SkeinState.numCycles D.visitPerm + D.numFreeCircles = 1 :=
    D.numComponents_eq_numCycles.symm.trans hk
  have hpos : 0 < SkeinState.numCycles D.visitPerm :=
    have : Nonempty (Quotient (Equiv.Perm.SameCycle.setoid D.visitPerm)) := ⟨Quotient.mk _ v₀⟩
    Nat.card_pos
  omega

/-- The minor at a visit is an even power of `u` times the skein value. -/
theorem exists_det_cutMatrix_eq {R : Type*} [CommRing R] (u : Rˣ) {z : R}
    (hz : z = (u : R) - ↑u⁻¹) {g : ℕ → R}
    (hg : ∀ c, 1 ≤ c → z * g (c + 1) = ((↑(1 : Rˣ)⁻¹ : R) - ↑(1 : Rˣ)) * g c) (hg₁ : g 1 = 1)
    (hg₂ : ∀ c, 2 ≤ c → g c = 0) (hD : D.IsPlanar) (hk : D.IsKnotDiagram)
    (v₀ : Fin D.numCrossings × Bool) :
    ∃ k : ℤ, (SkeinState.cutMatrix (u ^ 2) v₀ D.visitPerm Finset.univ D.upperVisit).det =
      ↑(u ^ (2 * k)) * D.skeinValue hg := by
  obtain ⟨h₁, h₀⟩ := numCycles_visitPerm_eq_one hk v₀
  obtain ⟨r, ts, hts⟩ := SkeinState.exists_isTraversal_cons D.visitPerm v₀
  obtain rfl : ts = [] := by simpa [h₁] using hts.length_eq
  have h := SkeinState.cutDet_eq_mul u hz (g := fun c => g (c + D.numFreeCircles))
    (by simpa [h₀] using hg₁) (fun c hc => hg₂ _ (by omega))
    (isSkeinFunction_skeinFunction hg D.numCrossings D.numFreeCircles) (D.isFlat_visitPerm hD)
    (by simp) hts D.upperVisit
  set W := SkeinState.ascendingWrithe Finset.univ (v₀ :: r)
  set w := SkeinState.stateWrithe Finset.univ D.upperVisit
  obtain ⟨k, hk'⟩ : (2 : ℤ) ∣ W - w := by
    simp only [W, w, SkeinState.ascendingWrithe, SkeinState.stateWrithe, ← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun x _ => by
      unfold SkeinState.crossingSign
      split_ifs <;> decide
  refine ⟨k, ?_⟩
  have h' : ↑(u ^ w) * (SkeinState.cutMatrix (u ^ 2) v₀ D.visitPerm Finset.univ D.upperVisit).det =
      ↑(u ^ W) * D.skeinValue hg := h
  calc _ = ↑(u ^ (-w)) * (↑(u ^ w) *
      (SkeinState.cutMatrix (u ^ 2) v₀ D.visitPerm Finset.univ D.upperVisit).det) := by
        rw [← mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel]; simp
    _ = _ := by
        rw [h', ← mul_assoc, ← Units.val_mul, ← zpow_add, ← hk', neg_add_eq_sub]

end LinkDiagram

/-- The powers of the unit `T` are the powers of `T`. -/
lemma unit_T_zpow (m n : ℤ) :
    (((isUnit_T (R := ℤ) m).unit ^ n : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (n * m) := by
  obtain ⟨j, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast, Units.val_pow_eq_pow_val, IsUnit.unit_spec, T_pow]
  · rw [zpow_neg, zpow_natCast]
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, T_pow, ← T_add, ← T_zero]
    congr 1
    ring

/-- The values of the Conway skein function on trivial diagrams. -/
def conwayTrivialValue (c : ℕ) : ℤ[T;T⁻¹] := if c = 1 then 1 else 0

lemma conwayTrivialValue_rule (c : ℕ) (hc : 1 ≤ c) :
    conwayToAlexander Polynomial.X * conwayTrivialValue (c + 1) =
      ((↑(1 : ℤ[T;T⁻¹]ˣ)⁻¹ : ℤ[T;T⁻¹]) - ↑(1 : ℤ[T;T⁻¹]ˣ)) * conwayTrivialValue c := by
  simp [conwayTrivialValue, show c ≠ 0 by omega]

lemma conwayToAlexander_X : conwayToAlexander Polynomial.X = (T 1 - T (-1) : ℤ[T;T⁻¹]) :=
  Polynomial.aeval_X _

lemma isLeftRegular_conwayToAlexander_X :
    IsLeftRegular (conwayToAlexander Polynomial.X : ℤ[T;T⁻¹]) := by
  refine (IsRegular.of_ne_zero fun h => ?_).left
  rw [conwayToAlexander_X, sub_eq_zero] at h
  have := AddMonoidAlgebra.single_left_inj (R := ℤ) one_ne_zero |>.1 h
  omega

/-- With the change of variable, a Conway invariant is the skein value of any diagram. -/
theorem IsConwayInvariant.conwayToAlexander_eq_skeinValue {C : NonemptyLinkType → Polynomial ℤ}
    (hC : IsConwayInvariant C) {L : Link} (h : L.numComponents ≠ 0) {D : LinkDiagram}
    (hD : D.Represents L) :
    conwayToAlexander (C (.of L h)) = D.skeinValue conwayTrivialValue_rule := by
  refine IsHomflyInvariant.eq_skeinValue (P := fun l => conwayToAlexander (C l))
    isLeftRegular_conwayToAlexander_X ⟨fun L hL hu => ?_, fun Lp Lm L₀ hp hm h₀ ht => ?_⟩
    conwayTrivialValue_rule (if_pos rfl) h hD
  · rw [hC.unknot L hL hu, map_one]
  · simp [← map_sub, hC.skein Lp Lm L₀ hp hm h₀ ht]

/-- There is only one Conway invariant. -/
theorem existsUnique_isConwayInvariant : ∃! C, IsConwayInvariant C := by
  obtain ⟨C, hC⟩ := exists_isConwayInvariant
  refine ⟨C, hC, fun C' hC' => ?_⟩
  have h : ∀ {C}, IsConwayInvariant C → IsHomflyInvariant (1 : (Polynomial ℤ)ˣ) Polynomial.X C :=
    fun hC => ⟨hC.unknot, fun Lp Lm L₀ hp hm h₀ ht => by simpa using hC.skein Lp Lm L₀ hp hm h₀ ht⟩
  exact (h hC').unique (IsRegular.of_ne_zero Polynomial.X_ne_zero).left (h hC)

/-- The Conway polynomial of a knot is an even power of `T` times a minor of the colouring
matrix at `t = T²`. -/
theorem IsConwayInvariant.exists_eq_det_cutMatrix {C : NonemptyLinkType → Polynomial ℤ}
    (hC : IsConwayInvariant C) (K : Knot) (hK : K.1.numComponents ≠ 0) {D : LinkDiagram}
    (hD : D.Represents K.1) (v₀ : Fin D.numCrossings × Bool) :
    ∃ k : ℤ, conwayToAlexander (C (.of K.1 hK)) =
      T (2 * k) * eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (R := ℤ) 2).unit
        (SkeinState.cutMatrix (isUnit_T 1).unit v₀ D.visitPerm Finset.univ D.upperVisit).det := by
  set u : ℤ[T;T⁻¹]ˣ := (isUnit_T (R := ℤ) 1).unit
  have hu : ∀ j : ℤ, ((u ^ j : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T j := fun j => by
    rw [unit_T_zpow, mul_one]
  have hz : conwayToAlexander Polynomial.X = (u : ℤ[T;T⁻¹]) - ↑u⁻¹ := by
    rw [conwayToAlexander_X, ← hu 1, ← hu (-1), zpow_one, zpow_neg_one]
  obtain ⟨k, hk⟩ := LinkDiagram.exists_det_cutMatrix_eq u hz conwayTrivialValue_rule (if_pos rfl)
    (fun c hc => if_neg (by omega)) hD.isPlanar
    (hD.isKnotDiagram_iff.2 K.2) v₀
  refine ⟨-k, ?_⟩
  set f := eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (R := ℤ) 2).unit
  have hmap : Units.map (f : ℤ[T;T⁻¹] →* ℤ[T;T⁻¹]) u = u ^ 2 := Units.ext <| by
    simp [u, f, T_pow]
  rw [RingHom.map_det, RingHom.mapMatrix_apply, SkeinState.map_cutMatrix, hmap, hk, hu,
    ← mul_assoc, ← T_add, show 2 * -k + 2 * k = 0 by ring, T_zero, one_mul]
  exact hC.conwayToAlexander_eq_skeinValue hK hD

/-- The Conway polynomial of a knot does not change when `T` is replaced by its inverse. -/
theorem IsConwayInvariant.invert_conwayToAlexander {C : NonemptyLinkType → Polynomial ℤ}
    (hC : IsConwayInvariant C) (K : Knot) (hK : K.1.numComponents ≠ 0) :
    invert (conwayToAlexander (C (.of K.1 hK))) = conwayToAlexander (C (.of K.1 hK)) := by
  obtain ⟨D, hD⟩ := Link.exists_represents K.1
  rcases isEmpty_or_nonempty (Fin D.numCrossings × Bool) with he | ⟨⟨v₀⟩⟩
  · have hn : D.numCrossings = 0 := by
      by_contra h
      exact he.false (⟨0, Nat.pos_of_ne_zero h⟩, false)
    have hc : D.numFreeCircles = 1 := by
      have h := hD.isKnotDiagram_iff.2 K.2
      rw [UnorientedDiagram.IsKnotDiagram, LinkDiagram.numComponents_eq_numCycles,
        SkeinState.numCycles, Nat.card_of_isEmpty] at h
      simpa using h
    rw [hC.conwayToAlexander_eq_skeinValue hK hD,
      LinkDiagram.skeinValue_of_numCrossings_eq_zero _ hn]
    simp [conwayTrivialValue, hc]
  obtain ⟨k, hk⟩ := hC.exists_eq_det_cutMatrix K hK hD v₀
  -- the substitution `T ↦ -T`
  set u := (isUnit_T (R := ℤ) 1).unit
  set neg := eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (-u)
  have hneg : ∀ p : Polynomial ℤ, neg (conwayToAlexander p) = invert (conwayToAlexander p) := by
    intro p
    have h : neg.toIntAlgHom.comp conwayToAlexander =
        (invert (R := ℤ)).toAlgHom.comp conwayToAlexander := Polynomial.algHom_ext <| by
      show neg (conwayToAlexander Polynomial.X) = invert (conwayToAlexander Polynomial.X)
      rw [conwayToAlexander_X, map_sub, map_sub, eval₂_T, eval₂_T, invert_T, invert_T, zpow_one,
        zpow_neg_one, inv_neg, Units.val_neg, Units.val_neg, IsUnit.unit_spec, neg_neg,
        show ((u⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) by rw [← zpow_neg_one, unit_T_zpow, mul_one]]
      ring
    exact DFunLike.congr_fun h p
  have hT : ∀ j : ℤ, neg (T (2 * j)) = T (2 * j) := fun j => by
    rw [eval₂_T, zpow_mul, zpow_two, neg_mul_neg, ← zpow_two, ← zpow_mul, unit_T_zpow, mul_one]
  have heven : ∀ p, neg (eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (R := ℤ) 2).unit p) =
      eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (R := ℤ) 2).unit p := fun p => by
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | C_mul_T n a =>
      rw [eval₂_C_mul_T, map_mul, unit_T_zpow, mul_comm n 2, hT, eq_intCast, map_intCast]
  rw [← hneg, hk, map_mul, hT, heven]

end Canon
