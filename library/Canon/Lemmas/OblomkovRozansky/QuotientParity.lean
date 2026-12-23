import Canon.Lemmas.MatrixFactorization.WeightDecomposition
import Canon.Lemmas.OblomkovRozansky.QuotientCounit
import Canon.Lemmas.OblomkovRozansky.SumHomology
import Mathlib.Data.ZMod.IntUnitsPower

/-!
# The terms of a complex on the free flag Hilbert scheme

A two-periodic complex is the sum of its even and its odd part.  Conversely equivariant sheaves
`M i` with maps of degree `t` between them, for `i` in the integers modulo `2`, give such a complex.

## Main definitions

* `OblomkovRozansky.QuotientComplex.ofTerms`: the complex with given terms.
* `OblomkovRozansky.QuotientComplex.term`: the even and the odd part of a complex.
-/

noncomputable section

open CategoryTheory MatrixFactorization

namespace OblomkovRozansky

variable {n : ℕ}

/-- The sum of finitely many equivariant sheaves. -/
def EquivariantQuotientSheaf.pi {ι : Type} [Fintype ι] (M : ι → EquivariantQuotientSheaf n) :
    EquivariantQuotientSheaf n where
  sections J := ∀ i, (M i).sections J
  restrict h := LinearMap.piMap fun i => (M i).restrict h
  restrict_self h m := funext fun i => (M i).restrict_self h (m i)
  restrict_restrict h h' m := funext fun i => (M i).restrict_restrict h h' (m i)
  restrict_smul h a m := funext fun i => (M i).restrict_smul h a (m i)
  exists_restrict_eq {J K} h m := by
    choose k l hl using fun i => (M i).exists_restrict_eq h (m i)
    refine ⟨∑ i, k i, fun i => overlap J.1 K.1 ^ (∑ j, k j - k i) • l i, funext fun i => ?_⟩
    show (M i).restrict h (overlap J.1 K.1 ^ (∑ j, k j - k i) • l i) =
      quotientRestrict h (overlap J.1 K.1) ^ (∑ i, k i) • m i
    rw [(M i).restrict_smul, hl, smul_smul, map_pow, ← pow_add,
      Nat.sub_add_cancel (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i))]
  exists_smul_eq_zero {J K} h m hm := by
    choose k hk using fun i => (M i).exists_smul_eq_zero h (m i) (congrFun hm i)
    refine ⟨∑ i, k i, funext fun i => ?_⟩
    show overlap J.1 K.1 ^ (∑ i, k i) • m i = 0
    rw [← Nat.sub_add_cancel (Finset.single_le_sum (f := k) (fun _ _ => zero_le)
      (Finset.mem_univ i)), pow_add, mul_smul, hk, smul_zero]
  rep J :=
    { toFun := fun t => LinearMap.piMap fun i => (M i).rep J t
      map_one' := LinearMap.ext fun m => funext fun i => by simp
      map_mul' := fun s t => LinearMap.ext fun m => funext fun i => by simp }
  rational J m := pi_mem_regularMaps fun i => (M i).rational J (m i)
  rep_smul J t a m := funext fun i => (M i).rep_smul J t a (m i)
  restrict_rep h t m := funext fun i => (M i).restrict_rep h t (m i)

namespace QuotientComplex

/-- The two-periodic complex with the terms `M i`. -/
def ofTerms (M : ZMod 2 → EquivariantQuotientSheaf n)
    (d : ∀ i j, (M i).toQuotientSheaf ⟶ (M j).toQuotientSheaf)
    (hd : ∀ i j k J m, (d j k).linear J ((d i j).linear J m) = 0)
    (hr : ∀ i j J t m, (d i j).linear J ((M i).rep J t m) =
      (t.2.2.2 : ℂ) • (M j).rep J t ((d i j).linear J m)) : QuotientComplex n where
  toEquivariantQuotientSheaf := .pi M
  sign :=
    { linear := fun J => LinearMap.piMap fun i => ((-1 : ℤˣ) ^ i : ℤˣ) • LinearMap.id
      map_restrict := fun h m => funext fun i => (map_zsmul ((M i).restrict h) _ (m i)).symm }
  sign_sign J m := funext fun i => by
    show ((-1 : ℤˣ) ^ i : ℤˣ) • ((-1 : ℤˣ) ^ i : ℤˣ) • m i = m i
    rw [smul_smul, Int.units_mul_self, one_smul]
  sign_rep J t m := funext fun i => (map_zsmul ((M i).rep J t) _ (m i)).symm
  differential :=
    { linear := fun J => sumDifferential fun i j => (d i j).linear J
      map_restrict := fun h m => funext fun i => (d (i - 1) i).map_restrict h (m (i - 1)) }
  differential_differential J m := funext fun i => hd _ _ _ J (m (i - 1 - 1))
  sign_differential J m := funext fun i => by
    show ((-1 : ℤˣ) ^ i : ℤˣ) • (d (i - 1) i).linear J (m (i - 1)) =
      -(d (i - 1) i).linear J (((-1 : ℤˣ) ^ (i - 1) : ℤˣ) • m (i - 1))
    have e : (-1 : ℤˣ) ^ i = -(-1) ^ (i - 1) := by
      rw [uzpow_sub, uzpow_one, Int.units_div_eq_mul, mul_neg_one, neg_neg]
    rw [e, Units.neg_smul]
    exact congrArg Neg.neg (map_zsmul ((d (i - 1) i).linear J) _ (m (i - 1))).symm
  differential_rep J t m := funext fun i => hr _ _ J t (m (i - 1))

variable (P : QuotientComplex n) {Q : QuotientComplex n} (i j : ZMod 2) {J K : ChartSet n}

/-- The part of the parity `i` of a section. -/
def parityPart : P.sections J →ₗ[quotientFunctions J.1] P.sections J :=
  (2 : ℂ)⁻¹ • (LinearMap.id + ((-1 : ℤˣ) ^ i : ℤˣ) • P.sign.linear J)

theorem parityPart_apply (m : P.sections J) :
    P.parityPart i m = (2 : ℂ)⁻¹ • (m + ((-1 : ℤˣ) ^ i : ℤˣ) • P.sign.linear J m) :=
  rfl

theorem sum_parityPart (m : P.sections J) : ∑ i, P.parityPart i m = m := by
  show P.parityPart 0 m + (P.parityPart 1 m + 0) = m
  rw [add_zero, parityPart_apply, parityPart_apply, uzpow_zero, uzpow_one, one_smul, Units.neg_smul,
    one_smul, ← smul_add, add_add_add_comm, add_neg_cancel, add_zero, ← two_smul ℂ,
    inv_smul_smul₀ two_ne_zero]

theorem sign_parityPart (m : P.sections J) :
    P.sign.linear J (P.parityPart i m) = ((-1 : ℤˣ) ^ i : ℤˣ) • P.parityPart i m := by
  have e : P.sign.linear J (((-1 : ℤˣ) ^ i : ℤˣ) • P.sign.linear J m) = ((-1 : ℤˣ) ^ i : ℤˣ) • m :=
    (map_zsmul _ _ _).trans (congrArg _ (P.sign_sign J m))
  rw [parityPart_apply, LinearMap.map_smul_of_tower, map_add, e, smul_comm _ (2 : ℂ)⁻¹,
    smul_add ((-1 : ℤˣ) ^ i), smul_smul, Int.units_mul_self, one_smul, add_comm]

theorem parityPart_self (m : P.sections J) :
    P.parityPart i (P.parityPart i m) = P.parityPart i m := by
  rw [parityPart_apply, sign_parityPart, smul_smul, Int.units_mul_self, one_smul, ← two_smul ℂ,
    inv_smul_smul₀ two_ne_zero]

theorem parityPart_add_one (m : P.sections J) :
    P.parityPart (i + 1) (P.parityPart i m) = 0 := by
  rw [parityPart_apply, sign_parityPart, smul_smul, uzpow_add, uzpow_one, mul_right_comm,
    Int.units_mul_self, one_mul, Units.neg_smul, one_smul, add_neg_cancel, smul_zero]

variable {P} in
theorem map_parityPart (f : P.sections J →ₗ[ℂ] Q.sections K)
    (hf : ∀ m, Q.sign.linear K (f m) = f (P.sign.linear J m)) (m : P.sections J) :
    f (P.parityPart i m) = Q.parityPart i (f m) := by
  rw [parityPart_apply, parityPart_apply, map_smul, map_add, hf]
  exact congrArg _ (congrArg _ (map_zsmul f _ _))

section Terms

variable {M N : ZMod 2 → EquivariantQuotientSheaf n} {d hd hr e he hs}

theorem parityPart_ofTerms (m : (ofTerms M d hd hr).sections J) :
    (ofTerms M d hd hr).parityPart i m = Pi.single (M := fun i => (M i).sections J) i (m i) := by
  funext j
  show (2 : ℂ)⁻¹ • (m j + ((-1 : ℤˣ) ^ i : ℤˣ) • ((-1 : ℤˣ) ^ j : ℤˣ) • m j) = _
  obtain rfl | rfl := (by decide : ∀ i j : ZMod 2, j = i ∨ j = i + 1) i j
  · rw [smul_smul, Int.units_mul_self, one_smul, ← two_smul ℂ, inv_smul_smul₀ two_ne_zero,
      Pi.single_eq_same]
  · rw [smul_smul, uzpow_add, uzpow_one, ← mul_assoc, Int.units_mul_self, one_mul, Units.neg_smul,
      one_smul, add_neg_cancel, smul_zero, Pi.single_eq_of_ne (by simp)]

/-- A map of complexes is given by its components. -/
theorem exists_linear_apply_eq (φ : ofTerms M d hd hr ⟶ ofTerms N e he hs) :
    ∃ ψ : ∀ i, (M i).toQuotientSheaf ⟶ (N i).toQuotientSheaf,
      ∀ J m i, φ.linear J m i = (ψ i).linear J (m i) := by
  have hφ {J i} {m m' : (ofTerms M d hd hr).sections J} (h : m i = m' i) :
      φ.linear J m i = φ.linear J m' i := by
    have hp (m) : φ.linear J ((ofTerms M d hd hr).parityPart i m) i = φ.linear J m i := by
      refine (congrFun (map_parityPart i ((φ.linear J).restrictScalars ℂ)
        (fun m => (φ.map_sign J m).symm) m) i).trans ?_
      rw [parityPart_ofTerms]
      exact Pi.single_eq_same _ _
    rw [← hp m, ← hp m', parityPart_ofTerms, parityPart_ofTerms, h]
  have single {J i} (x : (M i).sections J) : Pi.single (M := fun i => (M i).sections J) i x i = x :=
    Pi.single_eq_same _ _
  refine ⟨fun i =>
    { linear J := LinearMap.proj (φ := fun i => (N i).sections J) i ∘ₗ φ.linear J ∘ₗ
        LinearMap.single (quotientFunctions J.1) (fun i => (M i).sections J) i
      map_restrict {J K} h x := ?_ }, fun J m i => hφ (single (m i)).symm⟩
  refine (hφ ?_).trans (congrFun (φ.map_restrict h (Pi.single i x)) i)
  exact (single _).trans (congrArg ((M i).restrict h) (single x).symm)

end Terms

/-- The even part of a complex, for `i = 0`, and its odd part, for `i = 1`. -/
def term : EquivariantQuotientSheaf n where
  sections J := (LinearMap.eqLocus (P.parityPart i (J := J)) LinearMap.id).restrictScalars ℂ
  restrict {J K} h := (P.restrict h).restrict fun m hm =>
    (map_parityPart i (P.restrict h) (P.sign.map_restrict h) m).symm.trans (congrArg _ hm)
  restrict_self h m := Subtype.ext (P.restrict_self h m.1)
  restrict_restrict h h' m := Subtype.ext (P.restrict_restrict h h' m.1)
  restrict_smul h a m := Subtype.ext (P.restrict_smul h a m.1)
  exists_restrict_eq {J K} h m := by
    obtain ⟨k, l, hl⟩ := P.exists_restrict_eq h m.1
    refine ⟨k, ⟨_, P.parityPart_self i l⟩, Subtype.ext ?_⟩
    refine (map_parityPart i (P.restrict h) (P.sign.map_restrict h) l).trans ?_
    rw [hl, map_smul]
    exact congrArg _ m.2
  exists_smul_eq_zero h m hm := by
    obtain ⟨k, hk⟩ := P.exists_smul_eq_zero h m.1 (congrArg Subtype.val hm)
    exact ⟨k, Subtype.ext hk⟩
  rep J := restrictAction (P.rep J) _ fun t m hm =>
    (map_parityPart i (P.rep J t) (P.sign_rep J t) m).symm.trans (congrArg _ hm)
  rational J m := codRestrict_mem_regularMaps (P.rational J m.1) _
  rep_smul J t a m := Subtype.ext (P.rep_smul J t a m.1)
  restrict_rep h t m := Subtype.ext (P.restrict_rep h t m.1)

/-- The inclusion of the part of the parity `i`. -/
def termIncl : (P.term i).toQuotientSheaf ⟶ P.toQuotientSheaf where
  linear J := (LinearMap.eqLocus (P.parityPart i (J := J)) LinearMap.id).subtype
  map_restrict _ _ := rfl

/-- The projection to the part of the parity `i`. -/
def toTerm : P.toQuotientSheaf ⟶ (P.term i).toQuotientSheaf where
  linear J := LinearMap.codRestrict (LinearMap.eqLocus (P.parityPart i (J := J)) LinearMap.id)
    (P.parityPart i) (P.parityPart_self i)
  map_restrict h m :=
    Subtype.ext (map_parityPart i (P.restrict h) (P.sign.map_restrict h) m).symm

theorem toTerm_rep (t : EquivGroup Unit n 0) (m : P.sections J) :
    (P.toTerm i).linear J (P.rep J t m) = (P.term i).rep J t ((P.toTerm i).linear J m) :=
  Subtype.ext (map_parityPart i (P.rep J t) (P.sign_rep J t) m).symm

theorem toTerm_sign (m : P.sections J) :
    (P.toTerm i).linear J (P.sign.linear J m) =
      ((-1 : ℤˣ) ^ i : ℤˣ) • (P.toTerm i).linear J m :=
  Subtype.ext <|
    (map_parityPart i ((P.sign.linear J).restrictScalars ℂ) (fun _ => rfl) m).symm.trans
      (P.sign_parityPart i m)

theorem bijective_toTerm (J : ChartSet n) :
    Function.Bijective fun (m : P.sections J) i => (P.toTerm i).linear J m := by
  refine ⟨fun m m' h => ?_, fun x => ⟨∑ i, (x i).1, funext fun i => Subtype.ext ?_⟩⟩
  · rw [← P.sum_parityPart m, ← P.sum_parityPart m']
    exact Finset.sum_congr rfl fun i _ => congrArg Subtype.val (congrFun h i)
  · show P.parityPart i (∑ j, (x j).1) = (x i).1
    rw [map_sum, Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)]
    · exact (x i).2
    · obtain rfl := (by decide : ∀ i j : ZMod 2, j ≠ i → i = j + 1) i j hj
      rw [← show P.parityPart j (x j).1 = (x j).1 from (x j).2, parityPart_add_one]

theorem differential_parityPart (m : P.sections J) :
    P.differential.linear J (P.parityPart i m) =
      P.parityPart (i + 1) (P.differential.linear J m) := by
  rw [parityPart_apply, parityPart_apply, LinearMap.map_smul_of_tower, map_add, P.sign_differential,
    uzpow_add, uzpow_one, mul_neg_one, Units.neg_smul, smul_neg, neg_neg]
  exact congrArg _ (congrArg _ (map_zsmul (P.differential.linear J) _ _))

/-- The differential as a map from the part of the parity `i` to that of the parity `j`: it is zero
unless `j = i + 1`. -/
def termDifferential : (P.term i).toQuotientSheaf ⟶ (P.term j).toQuotientSheaf :=
  P.termIncl i ≫ P.differential ≫ P.toTerm j

theorem termDifferential_toTerm (m : P.sections J) :
    (P.termDifferential (i - 1) i).linear J ((P.toTerm (i - 1)).linear J m) =
      (P.toTerm i).linear J (P.differential.linear J m) := Subtype.ext <| by
  show P.parityPart i (P.differential.linear J (P.parityPart (i - 1) m)) = P.parityPart i _
  rw [differential_parityPart, sub_add_cancel, parityPart_self]

variable {i j}

theorem termDifferential_eq_zero (h : i + 1 ≠ j) (m : (P.term i).sections J) :
    (P.termDifferential i j).linear J m = 0 := Subtype.ext <| by
  show P.parityPart j (P.differential.linear J m.1) = 0
  obtain rfl := (by decide : ∀ i j : ZMod 2, i + 1 ≠ j → j = i + 1 + 1) i j h
  rw [← show P.parityPart i m.1 = m.1 from m.2, differential_parityPart, parityPart_add_one]

theorem termDifferential_termDifferential (k : ZMod 2) (m : (P.term i).sections J) :
    (P.termDifferential j k).linear J ((P.termDifferential i j).linear J m) = 0 :=
  Subtype.ext <| by
    show P.parityPart k (P.differential.linear J (P.parityPart j (P.differential.linear J m.1))) = 0
    rw [differential_parityPart, P.differential_differential, map_zero, map_zero]

theorem termDifferential_rep (t : EquivGroup Unit n 0) (m : (P.term i).sections J) :
    (P.termDifferential i j).linear J ((P.term i).rep J t m) =
      (t.2.2.2 : ℂ) • (P.term j).rep J t ((P.termDifferential i j).linear J m) :=
  Subtype.ext <| by
    show P.parityPart j (P.differential.linear J (P.rep J t m.1)) =
      (t.2.2.2 : ℂ) • P.rep J t (P.parityPart j (P.differential.linear J m.1))
    rw [P.differential_rep, LinearMap.map_smul_of_tower,
      map_parityPart j (P.rep J t) (P.sign_rep J t)]

end QuotientComplex

end OblomkovRozansky
