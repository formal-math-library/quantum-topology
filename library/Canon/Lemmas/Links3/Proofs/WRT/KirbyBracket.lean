import Canon.Lemmas.Links3.Proofs.KnotPolynomial.ColouredBracket
import Canon.Lemmas.WRT.BracketTools
import Canon.Other.Proofs.Lemmas.Knot.CodeRealisation.Link
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyJonesBracket
import Canon.Published3.WRT.KirbyBracket

/-!
# Kirby-coloured brackets in the two codes of link diagrams

The proofs about the invariants of 3-manifolds colour every component of an oriented code
`Canon.LinkDiagram` by a Kirby colour and expand the Kauffman bracket over all colourings.  On
planar codes this gives the official brackets `Published3.WRT.kirbyBracket`,
`Published3.WRT.evenKirbyBracket` and the official coloured Jones polynomial
`Published3.WRT.kirbyJones` of the code with labelled darts that has the same edges.

## Main results

In the namespace `Published3.Links.KirbyBracket`:

* `unknotColourValue_eq`: the brackets `⟨e_i⟩` of the coloured unknot.
* `kirbyBracket_ofUnoriented`, `evenKirbyBracket_ofUnoriented`: the two Kirby colours.
* `kirbyJones_ofUnoriented`: the colour `Ω_r` of the coloured Jones polynomials.
* `kirbyBracket_eq`, `evenKirbyBracket_eq`, `kirbyJones_eq`: the same for any two codes that have
  the same Kauffman brackets on all cables.
-/

noncomputable section

open LaurentPolynomial

namespace Published3.Links.KirbyBracket

open Canon Canon.LinkDiagram Diagram.PD

/-! ### The variable of the Laurent polynomials -/

/-- The inverse of the variable of the Laurent polynomials. -/
theorem val_inv_unit_T :
    (((isUnit_T (R := ℤ) 1).unit⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) := by
  rw [← Units.mul_eq_one_iff_inv_eq, IsUnit.unit_spec, ← T_add]
  simp

/-- Laurent polynomials with the same values at all complex units are equal. -/
theorem eq_of_forall_bracketEval {x y : ℤ[T;T⁻¹]}
    (h : ∀ a : ℂˣ, bracketEval a x = bracketEval a y) : x = y := by
  obtain ⟨n, p, hp⟩ := exists_T_pow (x - y)
  have hp0 : p.map (Int.castRingHom ℂ) = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _
      ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun a ha => ?_)
    have := congrArg (bracketEval (Units.mk0 a ha)) hp
    rwa [map_mul, map_sub, h, sub_self, zero_mul, bracketEval, eval₂_toLaurent,
      ← Polynomial.eval_map] at this
  rw [Polynomial.map_eq_zero_iff (RingHom.injective_int _)] at hp0
  rw [hp0, map_zero, eq_comm] at hp
  exact sub_eq_zero.1 ((isUnit_T (R := ℤ) n).mul_left_eq_zero.1 hp)

/-- The value at `a` of a Laurent polynomial whose variable is replaced by its negative is the value
at `-a`. -/
theorem bracketEval_eval₂_neg (a : ℂˣ) (x : ℤ[T;T⁻¹]) :
    bracketEval a (eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (-(isUnit_T (R := ℤ) 1).unit) x) =
      bracketEval (-a) x := by
  have hu : Units.map (bracketEval a : ℤ[T;T⁻¹] →* ℂ) (-(isUnit_T (R := ℤ) 1).unit) = -a :=
    Units.ext (by simp [bracketEval_T])
  induction x using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | C_mul_T n c =>
    have hn := congrArg Units.val (map_zpow (Units.map (bracketEval a : ℤ[T;T⁻¹] →* ℂ))
      (-(isUnit_T (R := ℤ) 1).unit) n)
    rw [hu] at hn
    rw [map_mul, map_mul, map_mul, eval₂_T, bracketEval_T, ← Units.val_zpow_eq_zpow_val]
    exact congrArg₂ (· * ·) (by simp [bracketEval]) hn

/-! ### The coloured unknot -/

/-- **The coloured unknot**: the value `⟨e_i⟩` of the `i`-th Chebyshev polynomial at a circle is the
official bracket of the unknot coloured by `e_i`. -/
theorem unknotColourValue_eq (i : ℕ) : unknotColourValue i = WRT.colouredUnknot i := by
  have h0 : LinkPoly.roundCircle.numCrossings = 0 := rfl
  rw [WRT.colouredUnknot, LinkPoly.multiBracket,
    LinkPoly.multiBracketAt_of_numCrossings_eq_zero _ _ h0, Finset.prod_const, Finset.card_univ,
    card_component_of_numCrossings_eq_zero _ h0, show LinkPoly.roundCircle.loops = 1 from rfl,
    pow_one, val_inv_unit_T, IsUnit.unit_spec, T_pow, T_pow]
  rfl

/-- The quantum integer `[i + 1]` as a sum of powers of the variable. -/
theorem bracketQInt_eq_sum (i : ℕ) :
    bracketQInt ((i : ℕ) + 1) = ∑ j ∈ Finset.range (i + 1), T (2 * (i : ℤ) - 4 * j) := by
  have h : unknotColourValue i =
      (-1) ^ i * ∑ j ∈ Finset.range (i + 1), T (2 * (i : ℤ) - 4 * j) := by
    rw [← LinkPoly.aeval_chebyshevS_loop, unknotColourValue, ← Polynomial.Chebyshev.map_S
      (Int.castRingHom ℤ[T;T⁻¹]), Polynomial.eval_map, Polynomial.aeval_def]
    rfl
  rw [Canon.unknotColourValue_eq] at h
  exact ((isUnit_neg_one (α := ℤ[T;T⁻¹])).pow i).mul_left_cancel h

/-! ### Codes with the same brackets on all cables -/

variable {P : Diagram.PD} {D : LinkDiagram} {κ : P.Component ≃ D.Component}

/-- If the variable is replaced by its negative, the coloured bracket of a planar code is multiplied
by `-1` for each odd colour at each self-crossing of its component. -/
theorem eval₂_neg_coloredBracket (hD : D.IsPlanar) (n : D.Component → ℕ) :
    eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (-(isUnit_T (R := ℤ) 1).unit)
      (D.coloredBracket fun i => (n i : ℤ)) =
    (∏ i, C ((((n i : ℤ) * D.selfWrithe i).negOnePow : ℤˣ) : ℤ)) *
      D.coloredBracket fun i => (n i : ℤ) := by
  obtain ⟨-, M, -, hM⟩ := LinkDiagram.IsPlanar.exists_represents hD
  refine eq_of_forall_bracketEval fun a => ?_
  rw [bracketEval_eval₂_neg, hM.bracketEval_neg_coloredBracket, map_mul, map_prod]
  refine congrArg (· * _) (Finset.prod_congr rfl fun i _ => ?_)
  rw [bracketEval, eval₂_C, eq_intCast, Int.cast_negOnePow]

/-- The official multi-bracket with one combination of Chebyshev polynomials on all components is
the sum over the colourings of the components by the terms of the combination. -/
theorem multiBracketAt_sum_chebyshev {R : Type*} [CommRing R] (A : Rˣ)
    (h : LinkPoly.CableBracketsAgree P D κ) (N : ℕ) (a : ℕ → R) (t : ℕ → ℕ) :
    LinkPoly.multiBracketAt A P (fun _ => ∑ i ∈ Finset.range N,
        Polynomial.C (a i) * Polynomial.Chebyshev.S R (t i)) =
      ∑ c : D.Component → Fin N, (∏ i, a (c i)) *
        eval₂ (Int.castRingHom R) A (D.coloredBracket fun i => (t (c i) : ℤ)) := by
  classical
  simp only [Finset.sum_range]
  rw [LinkPoly.multiBracketAt_sum, Fintype.piFinset_univ]
  refine Fintype.sum_equiv (κ.arrowCongr (Equiv.refl _)) _ _ fun c => ?_
  rw [← h.multiBracketAt_chebyshev, ← κ.prod_comp]
  simp

/-- **The Kirby colour**: two codes with the same Kauffman brackets on all cables have the same
bracket `⟨ω_r, …, ω_r⟩`. -/
theorem kirbyBracket_eq (h : LinkPoly.CableBracketsAgree P D κ) (r : ℕ) :
    D.kirbyBracket (r - 1) = WRT.kirbyBracket r P := by
  have key := multiBracketAt_sum_chebyshev (isUnit_T (R := ℤ) 1).unit h (r - 1) unknotColourValue id
  simp only [LinkPoly.eval₂_T_one_eq_self] at key
  refine key.symm.trans (congrArg (LinkPoly.multiBracket P) (funext fun _ => ?_))
  rw [_root_.WRT.kirbyColoring, _root_.WRT.kirbyColor]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [unknotColourValue, circleValue]
  simp [_root_.WRT.laurentVariable, T_pow, ← inv_pow]

/-- **The even Kirby colour**: two codes with the same Kauffman brackets on all cables have the same
bracket `⟨ω'_r, …, ω'_r⟩`. -/
theorem evenKirbyBracket_eq (h : LinkPoly.CableBracketsAgree P D κ) (r : ℕ) :
    D.evenKirbyBracket r = WRT.evenKirbyBracket r P := by
  have key := multiBracketAt_sum_chebyshev (isUnit_T (R := ℤ) 1).unit h ((r - 1) / 2)
    (fun i => unknotColourValue (2 * i)) fun i => 2 * i
  simp only [LinkPoly.eval₂_T_one_eq_self, Nat.cast_mul, Nat.cast_ofNat] at key
  exact key.symm

/-- **The colour `Ω_r`**: two planar codes with the same Kauffman brackets on all cables have the
same coloured Jones polynomial `J_D(Ω_r, …, Ω_r)`. -/
theorem kirbyJones_eq (hD : D.IsPlanar) (h : LinkPoly.CableBracketsAgree P D κ) (r : ℕ) :
    D.kirbyJones r = WRT.kirbyJones r P := by
  have hu : _root_.WRT.laurentVariable = (isUnit_T (R := ℤ) 1).unit := Units.ext rfl
  have hs : ∀ n : ℕ, C (((n : ℤ).negOnePow : ℤˣ) : ℤ) = (-1 : ℤ[T;T⁻¹]) ^ n := fun n => by
    rw [Int.coe_negOnePow_natCast, map_pow, map_neg, map_one]
  have h1 := LinkPoly.multiBracketAt_sum (-(isUnit_T (R := ℤ) 1).unit) P
    (fun _ => Finset.range (r - 1)) (fun _ i => bracketQInt ((i : ℕ) + 1))
    fun _ i => (-1) ^ i * Polynomial.Chebyshev.S ℤ[T;T⁻¹] i
  have h2 := multiBracketAt_sum_chebyshev (-(isUnit_T (R := ℤ) 1).unit) h (r - 1)
    (fun i => bracketQInt ((i : ℕ) + 1) * (-1) ^ i) id
  rw [WRT.kirbyJones, hu]
  simp only [← bracketQInt_eq_sum]
  rw [← h1]
  refine Eq.trans (Finset.sum_congr rfl fun c _ => ?_) (h2.symm.trans
    (congrArg (LinkPoly.multiBracketAt _ P) (funext fun _ => Finset.sum_congr rfl fun i _ => ?_)))
  · simp only [id_eq]
    rw [eval₂_neg_coloredBracket hD fun i => (c i : ℕ), framedColoredJones, Finset.prod_mul_distrib]
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, mul_add, mul_one,
      Int.negOnePow_add, Units.val_mul, map_mul, map_prod, Finset.prod_mul_distrib, hs]
    ring
  · simp [mul_assoc]

/-! ### Planar codes -/

/-- A planar code and the official code that has its edges have the same Kauffman brackets on all
cables. -/
theorem exists_cableBracketsAgree (hD : D.IsPlanar) :
    ∃ κ, LinkPoly.CableBracketsAgree (ofUnoriented D.toUnorientedDiagram hD) D κ := by
  obtain ⟨ι, hι⟩ := exists_componentEquiv_slotMatch
    (slotMatchOfUnoriented D.toUnorientedDiagram hD)
  refine ⟨ι.symm, fun m => ?_⟩
  rw [LinkPoly.kauffmanBracket, (slotMatchOfUnoriented D.toUnorientedDiagram hD).bracketAt_cable
    (D := D) ι hι m]
  exact LinkPoly.eval₂_T_one_eq_self _

/-- **The Kirby colour on planar codes**: the bracket coloured by the first `r - 1` terms of the
Kirby colour is the official bracket `⟨ω_r, …, ω_r⟩` of the code with the same edges. -/
theorem kirbyBracket_ofUnoriented (hD : D.IsPlanar) (r : ℕ) :
    D.kirbyBracket (r - 1) = WRT.kirbyBracket r (ofUnoriented D.toUnorientedDiagram hD) :=
  kirbyBracket_eq (exists_cableBracketsAgree hD).choose_spec r

/-- **The even Kirby colour on planar codes**: the bracket coloured by the even part of the Kirby
colour is the official bracket `⟨ω'_r, …, ω'_r⟩` of the code with the same edges. -/
theorem evenKirbyBracket_ofUnoriented (hD : D.IsPlanar) (r : ℕ) :
    D.evenKirbyBracket r = WRT.evenKirbyBracket r (ofUnoriented D.toUnorientedDiagram hD) :=
  evenKirbyBracket_eq (exists_cableBracketsAgree hD).choose_spec r

/-- **The colour `Ω_r` on planar codes**: the coloured Jones polynomial `J_D(Ω_r, …, Ω_r)` is the
official one of the code with the same edges. -/
theorem kirbyJones_ofUnoriented (hD : D.IsPlanar) (r : ℕ) :
    D.kirbyJones r = WRT.kirbyJones r (ofUnoriented D.toUnorientedDiagram hD) :=
  kirbyJones_eq hD (exists_cableBracketsAgree hD).choose_spec r

end Published3.Links.KirbyBracket

end
