import Canon.Lemmas.SmallIndexSubfactors.Cyclotomic.TranslateCheck

/-!
# A cheaper evaluation of the check of a family of translates

`SmallIndexSubfactors.Translates.Family.check` spends much of the kernel's time on the derivatives
at the roots modulo the primes. Here they are computed by their recurrence on natural numbers.

## Main definitions

* `FarTopology.Subf.quickFamilyCheck`: the check in this form.

## Main results

* `FarTopology.Subf.check_of_quickFamilyCheck`: it implies the check.
-/

open SmallIndexSubfactors SmallIndexSubfactors.Translates

namespace FarTopology.Subf

/-- The value modulo `p` at `t` of the derivative of a polynomial with natural coefficients. -/
noncomputable def natEvalDerivMod (p t : ℕ) : List ℕ → ℕ :=
  List.rec 0 fun _ l ih => Nat.mod (Nat.add (Family.natEvalMod p t l) (Nat.mul t ih)) p

/-- The values modulo `p` at `t` of the equations number `j` and `j + 1` and of their derivatives,
the recurrence run on natural numbers. -/
noncomputable def natDerivValues (F : Family) (p t j : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  let a := Family.natCoeffs p F.a
  let b := Family.natCoeffs p F.b
  Nat.rec ((Family.natEvalMod p t a, natEvalDerivMod p t a),
      (Family.natEvalMod p t b, natEvalDerivMod p t b))
    (fun _ v => (v.2, (Nat.mod (Nat.add (Nat.mul t v.2.1) (Nat.mul (Nat.sub p 1) v.1.1)) p,
      Nat.mod (Nat.add (Nat.add v.2.1 (Nat.mul t v.2.2)) (Nat.mul (Nat.sub p 1) v.1.2)) p))) j

/-- `natEvalDerivMod` agrees with `evalDerivMod` modulo `p`. -/
theorem natCast_natEvalDerivMod {p : ℕ} (hp : 0 < p) (t : ℕ) : ∀ l : List ℤ,
    (natEvalDerivMod p t (Family.natCoeffs p l) : ZMod p) = (evalDerivMod p t l : ℤ)
  | [] => by simp [natEvalDerivMod, Family.natCoeffs, evalDerivMod]
  | c :: l => by
    show (((Family.natEvalMod p t (Family.natCoeffs p l) +
      t * natEvalDerivMod p t (Family.natCoeffs p l)) % p : ℕ) : ZMod p) = _
    simp [evalDerivMod, ZMod.intCast_mod, Family.natCast_natEvalMod hp, intCast_evalMod,
      natCast_natEvalDerivMod hp t l]

/-- The recurrence agrees with that on integers modulo `p`. -/
theorem natCast_natDerivValues (F : Family) {p : ℕ} (hp : 0 < p) (t : ℕ) : ∀ j,
    ((natDerivValues F p t j).1.1 : ZMod p) = ((F.values p t j).1.1 : ℤ) ∧
      ((natDerivValues F p t j).1.2 : ZMod p) = ((F.values p t j).1.2 : ℤ) ∧
      ((natDerivValues F p t j).2.1 : ZMod p) = ((F.values p t j).2.1 : ℤ) ∧
      ((natDerivValues F p t j).2.2 : ZMod p) = ((F.values p t j).2.2 : ℤ)
  | 0 => by
    have h : ∀ l : List ℤ, (Family.natEvalMod p t (Family.natCoeffs p l) : ZMod p) =
        (evalMod p t l : ℤ) := fun l => by
      simp [Family.natCast_natEvalMod hp, intCast_evalMod]
    exact ⟨h _, natCast_natEvalDerivMod hp t _, h _, natCast_natEvalDerivMod hp t _⟩
  | j + 1 => by
    obtain ⟨h1, h2, h3, h4⟩ := natCast_natDerivValues F hp t j
    set v := natDerivValues F p t j with hv
    refine ⟨h3, h4, ?_, ?_⟩
    · show (((t * v.2.1 + (p - 1) * v.1.1) % p : ℕ) : ZMod p) = _
      simp [Family.values, h1, h3, ZMod.intCast_mod, Nat.cast_sub (show 1 ≤ p by omega),
        sub_eq_add_neg]
    · show (((v.2.1 + t * v.2.2 + (p - 1) * v.1.2) % p : ℕ) : ZMod p) = _
      simp [Family.values, h2, h3, h4, ZMod.intCast_mod, Nat.cast_sub (show 1 ≤ p by omega),
        sub_eq_add_neg]

/-- The check of the certificate `p` of the translate number `j + 1`, with the derivatives at the
roots computed on natural numbers. -/
noncomputable def quickSmallCheck (F : Family) (p j : ℕ) : Bool :=
  let L := F.orders (F.m₀ + 2 * (j + 1))
  let R := F.rootsMod p j
  let E := F.integralRoots j
  primeCheck p && R.all (fun t => !Nat.beq (Nat.mod (natDerivValues F p t j).2.2 p) 0) &&
    R.any (fun t => L.all fun N => ((Family.dicksonValues p t N).1 - 2) % p != 0) &&
    decide ((R.filter fun t : ℕ => E.all fun k => ((t : ℤ) - k) % p != 0).length +
      Family.bound L < F.n + j + 1)

/-- The check of a family, with the derivatives computed on natural numbers. -/
noncomputable def quickFamilyCheck (F : Family) : Bool :=
  F.shapeCheck && F.rootsCheck &&
    ordersCheck F.g ((-1) ^ F.m₀) (F.S.map Prod.fst) F.C &&
    F.S.all (fun e => primitiveCheck e.1 e.2.1 e.2.2) &&
    (List.range F.ps.length).all
      (fun j => F.exc.contains j || quickSmallCheck F (F.ps.getD j 0) j) &&
    decide (48 + Family.bound (F.S.map Prod.fst) < F.n + F.ps.length + 1) &&
    decide (4 * (F.squareSum + 2 * F.ps.length) <
      9 * ((F.n : ℤ) + F.ps.length + 1 - Family.bound (F.S.map Prod.fst)))

/-- **The cheaper check implies the check.** -/
theorem check_of_quickFamilyCheck {F : Family} (h : quickFamilyCheck F = true) :
    F.check = true := by
  simp only [quickFamilyCheck, Family.check, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    List.mem_range] at h ⊢
  refine ⟨⟨⟨h.1.1.1, fun j hj => (h.1.1.2 j hj).imp_right fun hs => ?_⟩, h.1.2⟩, h.2⟩
  simp only [quickSmallCheck, Family.smallCheck, Bool.and_eq_true, List.all_eq_true] at hs ⊢
  obtain ⟨⟨⟨hp, hR⟩, hany⟩, hlt⟩ := hs
  refine ⟨⟨⟨hp, fun t ht => ?_⟩, hany⟩, hlt⟩
  have hpos : 0 < F.ps.getD j 0 := (prime_of_primeCheck hp).pos
  have hd := hR t ht
  simp only [bne_iff_ne, ne_eq, Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq] at hd ⊢
  contrapose! hd
  have h1 := (natCast_natDerivValues F hpos t j).2.2.2
  rw [(ZMod.intCast_eq_intCast_iff' _ 0 _).2 (by simpa using hd), Int.cast_zero,
    ZMod.natCast_eq_zero_iff] at h1
  exact Nat.mod_eq_zero_of_dvd h1

end FarTopology.Subf
