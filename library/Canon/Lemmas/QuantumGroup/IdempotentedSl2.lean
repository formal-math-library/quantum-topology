/-
The comparison of the idempotented quantum group in rank one with the idempotented form of
quantum `sl₂`.
-/
import Canon.Lemmas.QuantumGroup.Idempotented
import Canon.Lemmas.QuantumGroup.Sl2Dot.Basic

/-!
# From the idempotented quantum group in rank one to `U̇(sl₂)`

For a Cartan datum with one simple root and symmetrizer `1`, weights `ℤ`, simple root `2` and
simple coroot the identity, the weight spaces `1_mu U̇ 1_lam` of the idempotented quantum group
`QuantumGroup.Udot.Hom` map to the idempotented form `QuantumGroup.Sl2Dot.Udot` of quantum `sl₂`:
the class of a word in the letters `E_i`, `F_i` goes to the product of the same letters `E`, `F`
followed by the idempotent `1_lam`.  The map sends idempotents to idempotents, products to
products and divided powers to divided powers.
-/

namespace QuantumGroup

namespace UdotSl2

open Sl2Dot UdotOver

/-- The generator of `Uext` of a letter: `E` for `(1, 0)` and `F` for `(-1, 0)`. -/
noncomputable def letter (s : ℤˣ × Fin 1) : Uext :=
  if s.1 = 1 then E else F

/-- The algebra map from words in the letters `E`, `F` to `Uext`. -/
noncomputable def wordHom : FreeAlgebra (RatFunc ℚ) (ℤˣ × Fin 1) →ₐ[RatFunc ℚ] Uext :=
  FreeAlgebra.lift (RatFunc ℚ) letter

/-- The word map sends a letter to its generator. -/
theorem wordHom_ι (s : ℤˣ × Fin 1) : wordHom (FreeAlgebra.ι (RatFunc ℚ) s) = letter s := by
  simp [wordHom]

/-- A letter moves an idempotent by its weight: `E 1_n = 1_{n+2} E` and `F 1_n = 1_{n-2} F`. -/
theorem letter_mul_idem (s : ℤˣ × Fin 1) (n : ℤ) :
    letter s * idem n = idem (n + ((s.1 : ℤˣ) : ℤ) • (2 : ℤ)) * letter s := by
  rcases Int.units_eq_one_or s.1 with h | h
  · rw [letter, if_pos h, h, rels.e_mul_p]
    simp
  · have h1 : ¬ s.1 = 1 := by rw [h]; decide
    rw [letter, if_neg h1, h, rels.f_mul_p]
    simp [sub_eq_add_neg]

/-- A word moves an idempotent by its weight: `W 1_n = 1_{n + wt W} W`. -/
theorem wordHom_word_mul_idem (v : List (ℤˣ × Fin 1)) (n : ℤ) :
    wordHom (word (RatFunc ℚ) v) * idem n =
      idem (n + wt (fun _ : Fin 1 => (2 : ℤ)) v) * wordHom (word (RatFunc ℚ) v) := by
  induction v generalizing n with
  | nil => simp [word, wt]
  | cons s v ih =>
    have hw : word (RatFunc ℚ) (s :: v) = FreeAlgebra.ι (RatFunc ℚ) s * word (RatFunc ℚ) v := by
      simp [word]
    have hwt : wt (fun _ : Fin 1 => (2 : ℤ)) (s :: v) =
        ((s.1 : ℤˣ) : ℤ) • (2 : ℤ) + wt (fun _ : Fin 1 => (2 : ℤ)) v := by
      simp [wt]
    rw [hw, map_mul, wordHom_ι, mul_assoc, ih, ← mul_assoc, letter_mul_idem, hwt, mul_assoc]
    congr 2
    ring

/-- `K⁻¹ 1_n = q^(-n) 1_n` in `Uext`. -/
theorem kinv_mul_idem (n : ℤ) : Kinv * idem n = (q ^ n)⁻¹ • idem n := by
  have h1 : Kinv * (K * idem n) = idem n := by
    rw [← mul_assoc, rels.k'_mul_k, one_mul]
  rw [rels.k_mul_p, mul_smul_comm] at h1
  have hq : (q ^ n : RatFunc ℚ) ≠ 0 := zpow_ne_zero _ q_ne_zero
  calc Kinv * idem n = (q ^ n)⁻¹ • (q ^ n • (Kinv * idem n)) := by
        rw [smul_smul, inv_mul_cancel₀ hq, one_smul]
    _ = (q ^ n)⁻¹ • idem n := by rw [h1]

/-- `(E F - F E) 1_n = [n] 1_n` in `Uext`, the commutator relation of the general idempotented
quantum group at the rank one datum. -/
theorem comm_mul_idem (n : ℤ) : (E * F - F * E) * idem n = qInt qUnit n • idem n := by
  have h2 : (q ^ n • idem n - (q ^ n)⁻¹ • idem n : Uext) = (q ^ n - (q ^ n)⁻¹) • idem n :=
    (sub_smul (q ^ n) ((q ^ n)⁻¹) (idem n)).symm
  rw [rels.e_mul_f, smul_mul_assoc, sub_mul, rels.k_mul_p, kinv_mul_idem, h2, smul_smul,
    qInt_qUnit]
  congr 1
  unfold qNum
  rw [zpow_neg, div_eq_mul_inv, mul_comm]

/-- The rank one datum: simple root `2`, simple coroot the identity of `ℤ`. -/
abbrev root : Fin 1 → ℤ := fun _ => 2

/-- The simple coroot of the rank one datum: the identity of `ℤ`. -/
abbrev coroot : Fin 1 → ℤ →+ ℤ := fun _ => AddMonoidHom.id ℤ

/-- The map `x ↦ x * 1_n` on words in `E`, `F`. -/
noncomputable def actIdem (n : ℤ) : FreeAlgebra (RatFunc ℚ) (ℤˣ × Fin 1) →ₗ[RatFunc ℚ] Uext :=
  (LinearMap.mulRight (RatFunc ℚ) (idem n)).comp wordHom.toLinearMap

/-- The value of `actIdem`. -/
theorem actIdem_apply (n : ℤ) (x : FreeAlgebra (RatFunc ℚ) (ℤˣ × Fin 1)) :
    actIdem n x = wordHom x * idem n := rfl

/-- The relations of `U̇ 1_n` at the rank one datum with symmetrizer `1` hold in `Uext 1_n`. -/
theorem relIdeal_le_ker (C : CartanDatum (Fin 1)) (hd : C.d 0 = 1) (n : ℤ) :
    ∀ x ∈ relIdeal C root coroot (RatFunc ℚ) Udot.indeterminate n, actIdem n x = 0 := by
  intro x hx
  refine Submodule.span_induction (p := fun x _ => actIdem n x = 0) ?_ ?_ ?_ ?_ hx
  · rintro y (((⟨i, v, rfl⟩ | ⟨i, j, v, hij, rfl⟩) | ⟨e, i, j, v, hij, rfl⟩) | hy)
    rotate_right
    · refine absurd (fun i j => ?_) hy
      rw [Subsingleton.elim j i, C.cartan_diag]
      rfl
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      have hq : (Udot.indeterminate ^ C.d 0 : (RatFunc ℚ)ˣ) = qUnit := by
        rw [hd, pow_one]; rfl
      rw [actIdem_apply, map_mul, mul_assoc, wordHom_word_mul_idem, ← mul_assoc, hq]
      have h0 : wordHom (FreeAlgebra.ι (RatFunc ℚ) (1, 0) * FreeAlgebra.ι (RatFunc ℚ) (-1, 0) -
          FreeAlgebra.ι (RatFunc ℚ) (-1, 0) * FreeAlgebra.ι (RatFunc ℚ) (1, 0) -
          algebraMap (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) (ℤˣ × Fin 1))
            (qInt qUnit (coroot 0 (n + wt root v)))) * idem (n + wt root v) = 0 := by
        have hE : letter ((1 : ℤˣ), (0 : Fin 1)) = E := by simp [letter]
        have hF : letter ((-1 : ℤˣ), (0 : Fin 1)) = F := by
          rw [letter, if_neg (by decide)]
        rw [map_sub, map_sub, map_mul, map_mul, wordHom_ι, wordHom_ι, hE, hF, AlgHom.commutes,
          sub_mul, comm_mul_idem, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        exact sub_self _
      rw [h0, zero_mul]
    · exact absurd (Subsingleton.elim i j) hij
    · exact absurd (Subsingleton.elim i j) hij
  · exact map_zero _
  · intro a b _ _ ha hb
    rw [map_add, ha, hb, add_zero]
  · intro a b _ hb
    rw [actIdem_apply] at hb ⊢
    rw [smul_eq_mul, map_mul, mul_assoc, hb, mul_zero]

/-- The linear map from `U̇ 1_n` of the rank one datum with symmetrizer `1` to the extended
algebra of quantum `sl₂`: the class of a word goes to its product of `E`s and `F`s times `1_n`. -/
noncomputable def fromMap (C : CartanDatum (Fin 1)) (hd : C.d 0 = 1) (n : ℤ) :
    From C root coroot (RatFunc ℚ) Udot.indeterminate n →ₗ[RatFunc ℚ] Uext :=
  (((relIdeal C root coroot (RatFunc ℚ) Udot.indeterminate n).restrictScalars (RatFunc ℚ)).liftQ
      (actIdem n) (fun x hx => relIdeal_le_ker C hd n x hx)).comp
    (Submodule.Quotient.restrictScalarsEquiv (RatFunc ℚ)
      (relIdeal C root coroot (RatFunc ℚ) Udot.indeterminate n)).symm.toLinearMap

/-- The value of `fromMap` on the class of an element of the free algebra. -/
theorem fromMap_mkFrom (C : CartanDatum (Fin 1)) (hd : C.d 0 = 1) (n : ℤ)
    (a : FreeAlgebra (RatFunc ℚ) (ℤˣ × Fin 1)) :
    fromMap C hd n (mkFrom C root coroot (RatFunc ℚ) Udot.indeterminate n a) =
      wordHom a * idem n := by
  rfl

section Bridge

variable (C : CartanDatum (Fin 1)) (hd : C.d 0 = 1)

/-- The values of `fromMap` lie in the ideal of `Uext` generated by the idempotents. -/
theorem fromMap_mem_idemIdeal (n : ℤ)
    (x : From C root coroot (RatFunc ℚ) Udot.indeterminate n) :
    fromMap C hd n x ∈ idemIdeal := by
  obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ x
  change wordHom a * idem n ∈ idemIdeal
  exact NonUnitalAlgebra.subset_adjoin (RatFunc ℚ) ⟨wordHom a, 1, n, (mul_one _).symm⟩

/-- `fromMap` is linear over the free algebra acting through the word map. -/
theorem fromMap_smul (n : ℤ) (a : FreeAlgebra (RatFunc ℚ) (ℤˣ × Fin 1))
    (y : From C root coroot (RatFunc ℚ) Udot.indeterminate n) :
    fromMap C hd n (a • y) = wordHom a * fromMap C hd n y := by
  obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ y
  change fromMap C hd n (a • mkFrom C root coroot (RatFunc ℚ) Udot.indeterminate n b) =
    wordHom a * fromMap C hd n (mkFrom C root coroot (RatFunc ℚ) Udot.indeterminate n b)
  rw [smul_mkFrom, fromMap_mkFrom, fromMap_mkFrom, map_mul, mul_assoc]

/-- The values of `fromMap` on `1_mu U̇ 1_lam` are fixed by the left idempotent `1_mu`. -/
theorem idem_mul_fromMap (lam mu : ℤ)
    {y : From C root coroot (RatFunc ℚ) Udot.indeterminate lam}
    (hy : y ∈ homSubmodule C root coroot (RatFunc ℚ) Udot.indeterminate lam mu) :
    idem mu * fromMap C hd lam y = fromMap C hd lam y := by
  refine Submodule.span_induction (p := fun y _ => idem mu * fromMap C hd lam y =
    fromMap C hd lam y) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨v, hv, rfl⟩
    rw [fromMap_mkFrom, wordHom_word_mul_idem, hv, ← mul_assoc, idem_mul_idem]
  · rw [map_zero, mul_zero]
  · intro a b _ _ ha hb
    rw [map_add, mul_add, ha, hb]
  · intro c a _ ha
    rw [map_smul, mul_smul_comm, ha]

/-- `fromMap` sends the product of `U̇` to the product of `Uext`. -/
theorem fromMap_mulFrom (lam mu : ℤ)
    (x : From C root coroot (RatFunc ℚ) Udot.indeterminate mu)
    (y : From C root coroot (RatFunc ℚ) Udot.indeterminate lam)
    (hy : y ∈ homSubmodule C root coroot (RatFunc ℚ) Udot.indeterminate lam mu) :
    fromMap C hd lam (mulFrom C root coroot (RatFunc ℚ) Udot.indeterminate lam mu y hy x) =
      fromMap C hd mu x * fromMap C hd lam y := by
  obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ x
  change fromMap C hd lam (mulFrom C root coroot (RatFunc ℚ) Udot.indeterminate lam mu y hy
    (mkFrom C root coroot (RatFunc ℚ) Udot.indeterminate mu a)) =
    fromMap C hd mu (mkFrom C root coroot (RatFunc ℚ) Udot.indeterminate mu a) *
      fromMap C hd lam y
  rw [mulFrom_mkFrom, fromMap_smul, fromMap_mkFrom, mul_assoc, idem_mul_fromMap C hd lam mu hy]

/-- The bridge from the general idempotented quantum group at the rank one datum with
symmetrizer `1` (weights `ℤ`, simple root `2`, simple coroot the identity) to the idempotented
form of quantum `sl₂`: the linear map `1_mu U̇ 1_lam → U̇(sl₂)` that sends the class of a word in
the `E_i`, `F_i` to the product of the same letters `E`, `F` followed by the idempotent `1_lam`. -/
noncomputable def toUdot (lam mu : ℤ) :
    Udot.Hom C root coroot lam mu →ₗ[RatFunc ℚ] Sl2Dot.Udot where
  toFun x := ⟨fromMap C hd lam x.1, fromMap_mem_idemIdeal C hd lam x.1⟩
  map_add' x y := Subtype.ext (map_add (fromMap C hd lam) x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul (fromMap C hd lam) c x.1)

/-- The bridge sends the idempotent `1_lam` of the general idempotented quantum group to the
idempotent `1_lam` of `U̇(sl₂)`. -/
theorem incl_toUdot_one (lam : ℤ) :
    Sl2Dot.Udot.incl (toUdot C hd lam lam
      (UdotOver.one C root coroot (RatFunc ℚ) Udot.indeterminate lam)) = idem lam := by
  change fromMap C hd lam (mkFrom C root coroot (RatFunc ℚ) Udot.indeterminate lam 1) = _
  rw [fromMap_mkFrom, map_one, one_mul]

/-- The bridge sends the product of the general idempotented quantum group to the product of
`U̇(sl₂)`. -/
theorem toUdot_comp (lam mu nu : ℤ) (x : Udot.Hom C root coroot mu nu)
    (y : Udot.Hom C root coroot lam mu) :
    toUdot C hd lam nu (UdotOver.comp C root coroot (RatFunc ℚ) Udot.indeterminate lam mu nu x y) =
      toUdot C hd mu nu x * toUdot C hd lam mu y :=
  Subtype.ext (fromMap_mulFrom C hd lam mu x.1 y.1 y.2)

include hd in
/-- The word map sends the divided powers of the letters to the divided powers of `E`, `F`. -/
theorem wordHom_dividedPower (s : ℤˣ × Fin 1) (a : ℕ) :
    wordHom (dividedPowerB (Udot.indeterminate ^ C.d s.2)
      (FreeAlgebra.ι (RatFunc ℚ) s) a) = dividedPowerB qUnit (letter s) a := by
  have hq : (Udot.indeterminate ^ C.d s.2 : (RatFunc ℚ)ˣ) = qUnit := by
    have hs : s.2 = 0 := Subsingleton.elim _ _
    rw [hs, hd, pow_one]; rfl
  rw [hq, dividedPowerB, dividedPowerB, map_smul, map_pow, wordHom_ι]

/-- The bridge sends the divided power `E^(a) 1_lam` of the general idempotented quantum group to
the element `E^(a) 1_lam` of `U̇(sl₂)`. -/
theorem incl_toUdot_divWord_E (a : ℕ) (lam mu : ℤ)
    (hw : lam + Udot.wtDiv root [((1 : ℤˣ), (0 : Fin 1), a)] = mu) :
    Sl2Dot.Udot.incl (toUdot C hd lam mu
      (UdotOver.divWord C root coroot (RatFunc ℚ) Udot.indeterminate [(1, 0, a)] lam mu hw)) =
      dividedPowerB qUnit E a * idem lam := by
  change fromMap C hd lam (mkFrom C root coroot (RatFunc ℚ) Udot.indeterminate lam
    (divWordFree C (RatFunc ℚ) Udot.indeterminate [(1, 0, a)])) = _
  have h1 : divWordFree C (RatFunc ℚ) Udot.indeterminate [((1 : ℤˣ), (0 : Fin 1), a)] =
      dividedPowerB (Udot.indeterminate ^ C.d 0)
        (FreeAlgebra.ι (RatFunc ℚ) ((1 : ℤˣ), (0 : Fin 1))) a := by
    simp [divWordFree]
  rw [fromMap_mkFrom, h1, wordHom_dividedPower C hd ((1 : ℤˣ), (0 : Fin 1)) a]
  simp [letter]

/-- The bridge sends the divided power `F^(a) 1_lam` of the general idempotented quantum group to
the element `F^(a) 1_lam` of `U̇(sl₂)`. -/
theorem incl_toUdot_divWord_F (a : ℕ) (lam mu : ℤ)
    (hw : lam + Udot.wtDiv root [((-1 : ℤˣ), (0 : Fin 1), a)] = mu) :
    Sl2Dot.Udot.incl (toUdot C hd lam mu
      (UdotOver.divWord C root coroot (RatFunc ℚ) Udot.indeterminate [(-1, 0, a)] lam mu hw)) =
      dividedPowerB qUnit F a * idem lam := by
  change fromMap C hd lam (mkFrom C root coroot (RatFunc ℚ) Udot.indeterminate lam
    (divWordFree C (RatFunc ℚ) Udot.indeterminate [(-1, 0, a)])) = _
  have h1 : divWordFree C (RatFunc ℚ) Udot.indeterminate [((-1 : ℤˣ), (0 : Fin 1), a)] =
      dividedPowerB (Udot.indeterminate ^ C.d 0)
        (FreeAlgebra.ι (RatFunc ℚ) ((-1 : ℤˣ), (0 : Fin 1))) a := by
    simp [divWordFree]
  rw [fromMap_mkFrom, h1, wordHom_dividedPower C hd ((-1 : ℤˣ), (0 : Fin 1)) a]
  have hF : letter ((-1 : ℤˣ), (0 : Fin 1)) = F := by
    rw [letter, if_neg (by decide)]
  rw [hF]

include hd in
/-- The word map sends a product of divided powers of the letters to the product of the divided
powers of `E`, `F`. -/
theorem wordHom_divWordFree (w : List (ℤˣ × Fin 1 × ℕ)) :
    wordHom (divWordFree C (RatFunc ℚ) Udot.indeterminate w) =
      (w.map fun s => dividedPowerB qUnit (letter (s.1, s.2.1)) s.2.2).prod := by
  induction w with
  | nil => simp [divWordFree]
  | cons s w ih =>
    have h1 : divWordFree C (RatFunc ℚ) Udot.indeterminate (s :: w) =
        dividedPowerB (Udot.indeterminate ^ C.d s.2.1)
          (FreeAlgebra.ι (RatFunc ℚ) (s.1, s.2.1)) s.2.2 *
          divWordFree C (RatFunc ℚ) Udot.indeterminate w := by
      simp [divWordFree]
    rw [h1, map_mul, ih, wordHom_dividedPower C hd (s.1, s.2.1) s.2.2, List.map_cons,
      List.prod_cons]

/-- The bridge sends a product of divided powers `E_w 1_lam` of the general idempotented quantum
group to the product of the divided powers of `E`, `F` with the same exponents, followed by the
idempotent `1_lam` of `U̇(sl₂)`. -/
theorem incl_toUdot_divWord (w : List (ℤˣ × Fin 1 × ℕ)) (lam mu : ℤ)
    (hw : lam + Udot.wtDiv root w = mu) :
    Sl2Dot.Udot.incl (toUdot C hd lam mu
      (UdotOver.divWord C root coroot (RatFunc ℚ) Udot.indeterminate w lam mu hw)) =
      (w.map fun s => dividedPowerB qUnit (letter (s.1, s.2.1)) s.2.2).prod * idem lam := by
  change fromMap C hd lam (mkFrom C root coroot (RatFunc ℚ) Udot.indeterminate lam
    (divWordFree C (RatFunc ℚ) Udot.indeterminate w)) = _
  rw [fromMap_mkFrom, wordHom_divWordFree C hd w]

/-- The letter `(1, 0)` is `E`. -/
theorem letter_one : letter ((1 : ℤˣ), (0 : Fin 1)) = E := by
  simp [letter]

/-- The letter `(-1, 0)` is `F`. -/
theorem letter_neg_one : letter ((-1 : ℤˣ), (0 : Fin 1)) = F := by
  rw [letter, if_neg (by decide)]

end Bridge

end UdotSl2

end QuantumGroup
