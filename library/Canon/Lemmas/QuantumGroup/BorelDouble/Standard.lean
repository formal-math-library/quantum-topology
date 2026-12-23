/-
The Drinfeld double of a quantum Borel subalgebra by generators and relations, and its quotient, the
standard quantum group of type A.
-/
import Canon.Lemmas.QuantumGroup.BorelDouble.Triangular
import Canon.Lemmas.QuantumGroup.RootLatticeGenerators

/-!
# The quotient of the double is the standard quantum group

* `QuantumGroup.BorelDouble.existsUnique_algHom`: the universal property of the double.
* `QuantumGroup.BorelDouble.exists_uq_algEquiv`: for `q ^ 2 ≠ 1` the quotient of the double by
  `K i * K' i = 1` is the standard `U_q` of type A on the root lattice.
-/

namespace QuantumGroup.BorelDouble

variable {k : Type*} [Field k] {q : kˣ} {n : ℕ}

/-- The presentation: elements `e i`, `f i` and units `κ i`, `κ' i` of an algebra that satisfy
the relations are the images of the generators under exactly one algebra map. -/
theorem existsUnique_algHom {B : Type*} [Ring B] [Algebra k B] (e f : Fin n → B)
    (κ κ' : Fin n → Bˣ) (hκ : ∀ i j, Commute (κ i : B) (κ j))
    (hκ' : ∀ i j, Commute (κ' i : B) (κ' j)) (hκκ' : ∀ i j, Commute (κ i : B) (κ' j))
    (hκe : ∀ i j, (κ i : B) * e j = ((q ^ CartanMatrix.A n i j : kˣ) : k) • (e j * κ i))
    (hκf : ∀ i j, (κ i : B) * f j = ((q ^ (-CartanMatrix.A n i j) : kˣ) : k) • (f j * κ i))
    (hκ'e : ∀ i j, (κ' i : B) * e j = ((q ^ (-CartanMatrix.A n i j) : kˣ) : k) • (e j * κ' i))
    (hκ'f : ∀ i j, (κ' i : B) * f j = ((q ^ CartanMatrix.A n i j : kˣ) : k) • (f j * κ' i))
    (hef : ∀ i, e i * f i - f i * e i = ((q : k) - (q⁻¹ : kˣ)) • ((κ i : B) - κ' i))
    (hef' : ∀ i j, i ≠ j → e i * f j = f j * e i)
    (hse : ∀ i j : Fin n, CartanMatrix.A n i j = -1 →
      e i ^ 2 * e j + e j * e i ^ 2 = ((q : k) + (q⁻¹ : kˣ)) • (e i * e j * e i))
    (hsf : ∀ i j : Fin n, CartanMatrix.A n i j = -1 →
      f i ^ 2 * f j + f j * f i ^ 2 = ((q : k) + (q⁻¹ : kˣ)) • (f i * f j * f i))
    (hce : ∀ i j : Fin n, CartanMatrix.A n i j = 0 → e i * e j = e j * e i)
    (hcf : ∀ i j : Fin n, CartanMatrix.A n i j = 0 → f i * f j = f j * f i) :
    ∃! φ : BorelDouble k q n →ₐ[k] B, ∀ i, φ (E k q n i) = e i ∧ φ (F k q n i) = f i ∧
      φ (K k q n i) = κ i ∧ φ (K' k q n i) = κ' i := by
  let g : Gen n → B
    | .E i => e i
    | .F i => f i
    | .K i => κ i
    | .Kinv i => ((κ i)⁻¹ : Bˣ)
    | .K' i => κ' i
    | .K'inv i => ((κ' i)⁻¹ : Bˣ)
  have hrel : ∀ ⦃a b⦄, Rel k q n a b → FreeAlgebra.lift k g a = FreeAlgebra.lift k g b := by
    intro a b h
    cases h <;> simp only [map_mul, map_add, map_sub, map_smul, map_pow, map_one,
      FreeAlgebra.lift_ι_apply, g]
    case K_Kinv i => exact Units.mul_inv _
    case Kinv_K i => exact Units.inv_mul _
    case K'_K'inv i => exact Units.mul_inv _
    case K'inv_K' i => exact Units.inv_mul _
    case K_K i j => exact hκ i j
    case K'_K' i j => exact hκ' i j
    case K_K' i j => exact hκκ' i j
    case K_E i j => exact hκe i j
    case K_F i j => exact hκf i j
    case K'_E i j => exact hκ'e i j
    case K'_F i j => exact hκ'f i j
    case E_F i => exact hef i
    case E_F_ne i j hij => exact hef' i j hij
    case serre_E i j h => exact hse i j h
    case serre_F i j h => exact hsf i j h
    case comm_E i j h => exact hce i j h
    case comm_F i j h => exact hcf i j h
  let φ : BorelDouble k q n →ₐ[k] B := RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k g, hrel⟩
  have hφ : ∀ x, φ (mk k q n (FreeAlgebra.ι k x)) = g x := fun x =>
    (RingQuot.liftAlgHom_mkAlgHom_apply k (FreeAlgebra.lift k g) hrel (FreeAlgebra.ι k x)).trans
      (FreeAlgebra.lift_ι_apply _ _)
  refine ⟨φ, fun i => ⟨hφ (.E i), hφ (.F i), hφ (.K i), hφ (.K' i)⟩, fun ψ hψ =>
    RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun x => ?_))⟩
  show ψ (mk k q n (FreeAlgebra.ι k x)) = φ (mk k q n (FreeAlgebra.ι k x))
  rw [hφ]
  cases x with
  | E i => exact (hψ i).1
  | F i => exact (hψ i).2.1
  | K i => exact (hψ i).2.2.1
  | K' i => exact (hψ i).2.2.2
  | Kinv i =>
    refine (Units.inv_eq_of_mul_eq_one_right (a := ψ (Kinv k q n i)) ?_).symm
    rw [← (hψ i).2.2.1, ← map_mul, show K k q n i * Kinv k q n i = 1 from
      (unitK q i).val_inv, map_one]
  | K'inv i =>
    refine (Units.inv_eq_of_mul_eq_one_right (a := ψ (K'inv k q n i)) ?_).symm
    rw [← (hψ i).2.2.2, ← map_mul, show K' k q n i * K'inv k q n i = 1 from
      (unitK' q i).val_inv, map_one]

/-- **The quotient of the double is the standard quantum group.**  For `q ^ 2 ≠ 1` the quotient by
`K i * K' i = 1` is the algebra `U_q` of type A on the root lattice: its `E i`, `F i` are `q - q⁻¹`
times the standard ones. -/
theorem exists_uq_algEquiv (hc : (q : k) - (q⁻¹ : kˣ) ≠ 0) :
    ∃ Φ : Uq k q (RootDatum.rootLattice (CartanDatum.typeA n)) ≃ₐ[k] UqSlSucc k q n, ∀ i,
      ((q : k) - (q⁻¹ : kˣ)) • Φ (Uq.E k q _ i) = toUq k q n (E k q n i) ∧
      ((q : k) - (q⁻¹ : kˣ)) • Φ (Uq.F k q _ i) = toUq k q n (F k q n i) ∧
      Φ (Uq.K k q (RootDatum.rootLattice (CartanDatum.typeA n)) (Finsupp.single i 1)) =
        toUq k q n (K k q n i) := by
  let R := RootDatum.rootLattice (CartanDatum.typeA n)
  set c := (q : k) - (q⁻¹ : kˣ)
  have hd : ∀ i, (CartanDatum.typeA n).d i = 1 := fun _ => rfl
  have hp : ∀ i j, R.pairing j (Finsupp.single i 1) = CartanMatrix.A n i j := fun i j =>
    (R.pairing_root i j).trans <| by simp [CartanDatum.typeA, CartanDatum.ofSymm]
  have hexp : ∀ {i j : Fin n} {m : ℕ}, CartanMatrix.A n i j = 1 - (m : ℤ) → i ≠ j →
      (CartanDatum.typeA n).serreExp i j = m := fun {i j m} h _ => by
    simp [CartanDatum.serreExp, CartanDatum.typeA, CartanDatum.ofSymm, h]
  have hne : ∀ {i j : Fin n}, CartanMatrix.A n i j = -1 ∨ CartanMatrix.A n i j = 0 → i ≠ j := by
    rintro i j h rfl
    simp [CartanMatrix.A] at h
  let κ : Fin n → (Uq k q R)ˣ := fun i =>
    ⟨Uq.K k q R (Finsupp.single i 1), Uq.K k q R (-Finsupp.single i 1), Uq.K_mul_K_neg _,
      Uq.K_neg_mul_K _⟩
  obtain ⟨ψ, hψ, -⟩ := existsUnique_algHom (q := q) (fun i => c • Uq.E k q R i)
    (fun i => c • Uq.F k q R i) κ (fun i => (κ i)⁻¹)
    (fun i j => show _ * _ = _ * _ by simp [κ, Uq.K_mul_K, add_comm])
    (fun i j => show _ * _ = _ * _ by simp [κ, Uq.K_mul_K, add_comm])
    (fun i j => show _ * _ = _ * _ by simp [κ, Uq.K_mul_K, add_comm])
    (fun i j => by rw [mul_smul_comm, smul_mul_assoc, Uq.K_mul_E, hp, smul_comm])
    (fun i j => by rw [mul_smul_comm, smul_mul_assoc, Uq.K_mul_F, hp, smul_comm])
    (fun i j => by
      show Uq.K k q R _ * _ = _ • (_ * Uq.K k q R _)
      rw [mul_smul_comm, smul_mul_assoc, Uq.K_mul_E, map_neg, hp, smul_comm])
    (fun i j => by
      show Uq.K k q R _ * _ = _ • (_ * Uq.K k q R _)
      rw [mul_smul_comm, smul_mul_assoc, Uq.K_mul_F, map_neg, neg_neg, hp, smul_comm])
    (fun i => by
      rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub, Uq.E_mul_F_sub, hd, pow_one,
        smul_smul, mul_assoc, mul_inv_cancel₀ hc, mul_one]
      rfl)
    (fun i j hij => by rw [smul_mul_smul_comm, smul_mul_smul_comm, Uq.E_mul_F_comm hij])
    (fun i j h => by
      have h' := Uq.qSerre_E (k := k) (q := q) (R := R) (hne (Or.inl h))
      rw [hexp (m := 2) h (hne (Or.inl h)), hd, pow_one, qSerre_exp_two, sub_add_eq_add_sub,
        sub_eq_zero] at h'
      simpa [smul_pow, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add, pow_succ, pow_zero,
        mul_comm, mul_left_comm, mul_assoc] using congrArg ((c * c * c) • ·) h')
    (fun i j h => by
      have h' := Uq.qSerre_F (k := k) (q := q) (R := R) (hne (Or.inl h))
      rw [hexp (m := 2) h (hne (Or.inl h)), hd, pow_one, qSerre_exp_two, sub_add_eq_add_sub,
        sub_eq_zero] at h'
      simpa [smul_pow, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add, pow_succ, pow_zero,
        mul_comm, mul_left_comm, mul_assoc] using congrArg ((c * c * c) • ·) h')
    (fun i j h => by
      have h' := Uq.qSerre_E (k := k) (q := q) (R := R) (hne (Or.inr h))
      rw [hexp (m := 1) h (hne (Or.inr h)), qSerre_exp_one, sub_eq_zero] at h'
      rw [smul_mul_smul_comm, smul_mul_smul_comm, h'])
    (fun i j h => by
      have h' := Uq.qSerre_F (k := k) (q := q) (R := R) (hne (Or.inr h))
      rw [hexp (m := 1) h (hne (Or.inr h)), qSerre_exp_one, sub_eq_zero] at h'
      rw [smul_mul_smul_comm, smul_mul_smul_comm, h'])
  have w : ∀ ⦃a b : BorelDouble k q n⦄, (∃ i, a = K k q n i * K' k q n i ∧ b = 1) → ψ a = ψ b := by
    rintro _ _ ⟨i, rfl, rfl⟩
    rw [map_mul, (hψ i).2.2.1, (hψ i).2.2.2, map_one]
    exact Units.mul_inv _
  let g : UqSlSucc k q n →ₐ[k] Uq k q R := RingQuot.liftAlgHom k ⟨ψ, w⟩
  have hgu : ∀ x, g (toUq k q n x) = ψ x := RingQuot.liftAlgHom_mkAlgHom_apply k ψ w
  obtain ⟨Φ, hsurj, hΦ⟩ := exists_uq_surjective (n := n) hc
  have hgK : ∀ i, g (Φ (Uq.K k q R (Finsupp.single i 1))) = Uq.K k q R (Finsupp.single i 1) :=
    fun i => by rw [(hΦ i).2.2, hgu, (hψ i).2.2.1]
  have hid : g.comp Φ = AlgHom.id k _ := by
    refine AlgHom.ext_of_adjoin_eq_top (Uq.adjoin_rootLattice_generators (k := k) (q := q)
      (C := CartanDatum.typeA n)) ?_
    rintro x (((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · rw [AlgHom.comp_apply, (hΦ i).1, map_smul, hgu, (hψ i).1, inv_smul_smul₀ hc]; rfl
    · rw [AlgHom.comp_apply, (hΦ i).2.1, map_smul, hgu, (hψ i).2.1, inv_smul_smul₀ hc]; rfl
    · exact hgK i
    · exact left_inv_eq_right_inv (a := Uq.K k q R (Finsupp.single i 1))
        (by rw [← hgK i, AlgHom.comp_apply, ← map_mul, ← map_mul, Uq.K_neg_mul_K, map_one,
          map_one])
        (Uq.K_mul_K_neg _)
  refine ⟨AlgEquiv.ofBijective Φ ⟨?_, hsurj⟩, fun i => ⟨?_, ?_, (hΦ i).2.2⟩⟩
  · exact Function.LeftInverse.injective (g := g) fun x => DFunLike.congr_fun hid x
  · show c • Φ _ = _
    rw [(hΦ i).1, smul_inv_smul₀ hc]
  · show c • Φ _ = _
    rw [(hΦ i).2.1, smul_inv_smul₀ hc]

end QuantumGroup.BorelDouble
