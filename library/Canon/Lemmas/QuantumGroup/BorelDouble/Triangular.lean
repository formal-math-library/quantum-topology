/-
The Drinfeld double of a quantum Borel subalgebra as a triangular algebra; its quotient `U_q`.
-/
import Canon.QuantumGroup.BorelDouble
import Canon.Lemmas.QuantumGroup.RootLatticePresentation
import Canon.Lemmas.QuantumGroup.TypeAStraightening.GroupLike
import Canon.Lemmas.QuantumGroup.TypeAStraightening.UqTriangular
import Canon.Lemmas.QuantumGroup.SerreTwo

/-!
# The double of a quantum Borel subalgebra of type A

* `QuantumGroup.BorelDouble.isTriangular`: the double is triangular on the chain, with the `F`s
  read along the reversed chain and the group-like elements the monomials in the `K i`, `K' i`.
* `QuantumGroup.BorelDouble.exists_uq_surjective`: for `q ^ 2 ≠ 1` the standard `U_q` of type A
  maps onto the quotient of the double by `K i * K' i = 1`.
-/

namespace QuantumGroup.BorelDouble

open TypeAStraightening

variable {k : Type*} [Field k] {q : kˣ} {n : ℕ}

/-- Related elements of the free algebra have the same class. -/
theorem mk_eq_of_rel {a b : FreeAlgebra k (Gen n)} (h : Rel k q n a b) :
    mk k q n a = mk k q n b :=
  RingQuot.mkAlgHom_rel k h

/-- The generator `K i` as a unit. -/
noncomputable def unitK (q : kˣ) (i : Fin n) : (BorelDouble k q n)ˣ where
  val := K k q n i
  inv := Kinv k q n i
  val_inv := by simpa [K, Kinv] using mk_eq_of_rel (.K_Kinv (k := k) (q := q) i)
  inv_val := by simpa [K, Kinv] using mk_eq_of_rel (.Kinv_K (k := k) (q := q) i)

/-- The generator `K' i` as a unit. -/
noncomputable def unitK' (q : kˣ) (i : Fin n) : (BorelDouble k q n)ˣ where
  val := K' k q n i
  inv := K'inv k q n i
  val_inv := by simpa [K', K'inv] using mk_eq_of_rel (.K'_K'inv (k := k) (q := q) i)
  inv_val := by simpa [K', K'inv] using mk_eq_of_rel (.K'inv_K' (k := k) (q := q) i)

/-- The two families of units as one family. -/
noncomputable def unitFamily (q : kˣ) (n : ℕ) : Fin (n + n) → (BorelDouble k q n)ˣ :=
  Fin.append (unitK q) (unitK' q)

/-- The units commute pairwise. -/
theorem commute_unitFamily (i j : Fin (n + n)) :
    Commute (unitFamily (k := k) q n i) (unitFamily q n j) := by
  have h1 : ∀ a b : Fin n, Commute (unitK (k := k) q a) (unitK q b) := fun a b =>
    Units.ext (by simpa [unitK, K] using mk_eq_of_rel (.K_K (k := k) (q := q) a b))
  have h2 : ∀ a b : Fin n, Commute (unitK' (k := k) q a) (unitK' q b) := fun a b =>
    Units.ext (by simpa [unitK', K'] using mk_eq_of_rel (.K'_K' (k := k) (q := q) a b))
  have h3 : ∀ a b : Fin n, Commute (unitK (k := k) q a) (unitK' q b) := fun a b =>
    Units.ext (by simpa [unitK, unitK', K, K'] using mk_eq_of_rel (.K_K' (k := k) (q := q) a b))
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;>
    refine Fin.addCases (fun b => ?_) (fun b => ?_) j <;>
    simp only [unitFamily, Fin.append_left, Fin.append_right]
  exacts [h1 a b, h3 a b, (h3 b a).symm, h2 a b]

/-- The unit number `a` of the first half is `K a`. -/
theorem unitFamily_castAdd (a : Fin n) :
    (unitFamily q n (Fin.castAdd n a) : BorelDouble k q n) = K k q n a := by
  rw [unitFamily, Fin.append_left]
  rfl

/-- The unit number `a` of the second half is `K' a`. -/
theorem unitFamily_natAdd (a : Fin n) :
    (unitFamily q n (Fin.natAdd n a) : BorelDouble k q n) = K' k q n a := by
  rw [unitFamily, Fin.append_right]
  rfl

/-- The inverse of the unit number `a` of the first half is `(K a)⁻¹`. -/
theorem unitFamily_castAdd_inv (a : Fin n) :
    ((unitFamily q n (Fin.castAdd n a))⁻¹ : (BorelDouble k q n)ˣ) = (Kinv k q n a : _) := by
  rw [unitFamily, Fin.append_left]
  rfl

/-- The inverse of the unit number `a` of the second half is `(K' a)⁻¹`. -/
theorem unitFamily_natAdd_inv (a : Fin n) :
    ((unitFamily q n (Fin.natAdd n a))⁻¹ : (BorelDouble k q n)ˣ) = (K'inv k q n a : _) := by
  rw [unitFamily, Fin.append_right]
  rfl

/-- The units q-commute with the generators `E j`. -/
theorem unitFamily_mul_E (i : Fin (n + n)) (j : Fin n) :
    ∃ c : kˣ, (unitFamily q n i : BorelDouble k q n) * E k q n j =
      (c : k) • (E k q n j * unitFamily q n i) := by
  refine Fin.addCases (fun a => ⟨q ^ CartanMatrix.A n a j, ?_⟩)
    (fun a => ⟨q ^ (-CartanMatrix.A n a j), ?_⟩) i
  · rw [unitFamily_castAdd]
    simpa [K, E] using mk_eq_of_rel (.K_E (k := k) (q := q) a j)
  · rw [unitFamily_natAdd]
    simpa [K', E] using mk_eq_of_rel (.K'_E (k := k) (q := q) a j)

/-- The units q-commute with the generators `F j`. -/
theorem unitFamily_mul_F (i : Fin (n + n)) (j : Fin n) :
    ∃ c : kˣ, (unitFamily q n i : BorelDouble k q n) * F k q n j =
      (c : k) • (F k q n j * unitFamily q n i) := by
  refine Fin.addCases (fun a => ⟨q ^ (-CartanMatrix.A n a j), ?_⟩)
    (fun a => ⟨q ^ CartanMatrix.A n a j, ?_⟩) i
  · rw [unitFamily_castAdd]
    simpa [K, F] using mk_eq_of_rel (.K_F (k := k) (q := q) a j)
  · rw [unitFamily_natAdd]
    simpa [K', F] using mk_eq_of_rel (.K'_F (k := k) (q := q) a j)

/-- Entries of the Cartan matrix of neighbours. -/
theorem cartan_adjacent {i j : Fin n} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    CartanMatrix.A n i j = -1 := by
  rw [CartanMatrix.A, Matrix.of_apply, if_neg (by rintro rfl; omega)]
  exact if_pos h

/-- Entries of the Cartan matrix of distant nodes. -/
theorem cartan_far {i j : Fin n} (h : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) :
    CartanMatrix.A n i j = 0 := by
  rw [CartanMatrix.A, Matrix.of_apply, if_neg (by rintro rfl; omega), if_neg (by omega)]

/-- The double is triangular on the chain. -/
theorem isTriangular (hq2 : (q : k) + (q : k)⁻¹ ≠ 0) :
    IsTriangular (q : k) (q : k) (extendZero fun i => E k q n i)
      (extendZero fun i => F k q n i.rev) (fun a => (unitMonomial (unitFamily q n) a : _)) n := by
  have hEq : ∀ {i j : Fin n}, ((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) →
      E k q n i * E k q n i * E k q n j + E k q n j * E k q n i * E k q n i =
        ((q : k) + (q : k)⁻¹) • (E k q n i * E k q n j * E k q n i) := fun h => by
    simpa [E, sq, mul_assoc, Units.val_inv_eq_inv_val] using
      mk_eq_of_rel (.serre_E (k := k) (q := q) _ _ (cartan_adjacent h))
  have hFq : ∀ {i j : Fin n}, ((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) →
      F k q n i * F k q n i * F k q n j + F k q n j * F k q n i * F k q n i =
        ((q : k) + (q : k)⁻¹) • (F k q n i * F k q n j * F k q n i) := fun h => by
    simpa [F, sq, mul_assoc, Units.val_inv_eq_inv_val] using
      mk_eq_of_rel (.serre_F (k := k) (q := q) _ _ (cartan_adjacent h))
  refine isTriangular_of_units q.ne_zero hq2 q.ne_zero hq2
    (isChainSerre_extendZero _
      (fun i j h => show _ = _ by
        simpa [E] using mk_eq_of_rel (.comm_E (k := k) (q := q) i j (cartan_far (Or.inl h))))
      fun i j h => hEq h)
    (isChainSerre_extendZero _
      (fun i j h => show _ = _ by
        simpa [F] using mk_eq_of_rel (.comm_F (k := k) (q := q) i.rev j.rev
          (cartan_far (Or.inr (by simp only [Fin.val_rev]; omega)))))
      fun i j h => hFq (by simp only [Fin.val_rev]; omega))
    (fun l hl => extendZero_of_le _ hl) (fun l hl => extendZero_of_le _ hl)
    commute_unitFamily ?_ ?_ ?_ ?_
  · intro l i
    by_cases hl : l < n
    · rw [extendZero, dif_pos hl]
      exact unitFamily_mul_E i _
    · exact ⟨1, by simp [extendZero_of_le _ (not_lt.1 hl)]⟩
  · intro l i
    by_cases hl : l < n
    · rw [extendZero, dif_pos hl]
      exact unitFamily_mul_F i _
    · exact ⟨1, by simp [extendZero_of_le _ (not_lt.1 hl)]⟩
  · intro i j
    by_cases hi : i < n
    · by_cases hj : j < n
      · rw [extendZero, dif_pos hi, extendZero, dif_pos hj]
        rcases eq_or_ne (⟨j, hj⟩ : Fin n) (Fin.rev ⟨i, hi⟩) with e | e
        · have h := mk_eq_of_rel (.E_F (k := k) (q := q) (⟨j, hj⟩ : Fin n))
          simp only [map_sub, map_mul, map_smul] at h
          rw [← e, ← neg_sub]
          refine Submodule.neg_mem _ ?_
          rw [E, F, h]
          refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_)
          · exact Submodule.subset_span ⟨Fin.castAdd n ⟨j, hj⟩, unitFamily_castAdd _⟩
          · exact Submodule.subset_span ⟨Fin.natAdd n ⟨j, hj⟩, unitFamily_natAdd _⟩
        · have h := mk_eq_of_rel (.E_F_ne (k := k) (q := q) _ _ e)
          simp only [map_mul] at h
          rw [E, F, h, sub_self]
          exact Submodule.zero_mem _
      · simp [extendZero_of_le _ (not_lt.1 hj)]
    · simp [extendZero_of_le _ (not_lt.1 hi)]
  · refine Algebra.eq_top_iff.2 fun x => ?_
    obtain ⟨a, rfl⟩ := (show Function.Surjective (mk k q n) from
      RingQuot.mkAlgHom_surjective k (Rel k q n)) x
    induction a using FreeAlgebra.induction with
    | grade0 r => simpa only [AlgHom.commutes] using Subalgebra.algebraMap_mem _ r
    | grade1 g =>
      refine Algebra.subset_adjoin ?_
      cases g with
      | E i => exact Or.inl (Or.inl ⟨i, extendZero_apply _ i⟩)
      | F i => exact Or.inl (Or.inr ⟨i.rev, by rw [extendZero_apply, Fin.rev_rev]; rfl⟩)
      | K i => exact Or.inr (Or.inl ⟨Fin.castAdd n i, unitFamily_castAdd i⟩)
      | Kinv i =>
        exact Or.inr (Or.inr ⟨Fin.castAdd n i, unitFamily_castAdd_inv i⟩)
      | K' i => exact Or.inr (Or.inl ⟨Fin.natAdd n i, unitFamily_natAdd i⟩)
      | K'inv i =>
        exact Or.inr (Or.inr ⟨Fin.natAdd n i, unitFamily_natAdd_inv i⟩)
    | mul a b ha hb => simpa only [map_mul] using Subalgebra.mul_mem _ ha hb
    | add a b ha hb => simpa only [map_add] using Subalgebra.add_mem _ ha hb

/-- For `q ^ 2 ≠ 1` the algebra `U_q` of type A with its standard generators maps onto the quotient
of the double by `K i * K' i = 1`, the standard `E i`, `F i` to those of the double divided by
`q - q⁻¹`. -/
theorem exists_uq_surjective (hc : (q : k) - (q⁻¹ : kˣ) ≠ 0) :
    ∃ Φ : Uq k q (RootDatum.rootLattice (CartanDatum.typeA n)) →ₐ[k] UqSlSucc k q n,
      Function.Surjective Φ ∧ ∀ i,
        Φ (Uq.E k q _ i) = ((q : k) - (q⁻¹ : kˣ))⁻¹ • toUq k q n (E k q n i) ∧
        Φ (Uq.F k q _ i) = ((q : k) - (q⁻¹ : kˣ))⁻¹ • toUq k q n (F k q n i) ∧
        Φ (Uq.K k q (RootDatum.rootLattice (CartanDatum.typeA n)) (Finsupp.single i 1)) =
          toUq k q n (K k q n i) := by
  set c := (q : k) - (q⁻¹ : kˣ) with hcdef
  set f := toUq k q n
  have hf : ∀ i, f (K k q n i * K' k q n i) = 1 := fun i =>
    (RingQuot.mkAlgHom_rel k ⟨i, rfl, rfl⟩).trans (map_one _)
  set κ : Fin n → (UqSlSucc k q n)ˣ := fun i => Units.map (f : BorelDouble k q n →* UqSlSucc k q n) (unitK q i) with hκdef
  have hκval : ∀ i, (κ i : UqSlSucc k q n) = f (K k q n i) := fun i => rfl
  have hK' : ∀ i, f (K' k q n i) = ((κ i)⁻¹ : (UqSlSucc k q n)ˣ) := fun i => by
    refine (Units.inv_eq_of_mul_eq_one_right ?_).symm
    rw [hκval, ← map_mul, hf i]
  have hK'inv : ∀ i, f (K'inv k q n i) = (κ i : UqSlSucc k q n) := fun i => by
    have h := congrArg f (unitK' (k := k) q i).val_inv
    rw [map_mul, map_one, show f (unitK' q i : BorelDouble k q n) = ((κ i)⁻¹ : (UqSlSucc k q n)ˣ) from hK' i]
      at h
    have h' := congrArg (fun y => (κ i : UqSlSucc k q n) * y) h
    simpa [← mul_assoc, unitK', K'inv] using h'
  have hcomm : ∀ i j, κ i * κ j = κ j * κ i := fun i j => by
    rw [hκdef]
    simp only [← map_mul]
    have h := commute_unitFamily (k := k) (q := q) (Fin.castAdd n i) (Fin.castAdd n j)
    simp only [unitFamily, Fin.append_left] at h
    rw [h.eq]
  have hd : ∀ i, (CartanDatum.typeA n).d i = 1 := fun _ => rfl
  have hc' : ∀ i j, (CartanDatum.typeA n).cartan i j = CartanMatrix.A n i j := fun i j => by
    simp [CartanDatum.typeA, CartanDatum.ofSymm]
  have conj : ∀ (i : Fin n) (x : BorelDouble k q n) (c : k),
      K k q n i * x = c • (x * K k q n i) → (κ i : UqSlSucc k q n) * f x * ((κ i)⁻¹ : (UqSlSucc k q n)ˣ) = c • f x := by
    intro i x c h
    rw [hκval, ← map_mul, h, map_smul, smul_mul_assoc, map_mul, mul_assoc, ← hκval,
      Units.mul_inv, mul_one]
  have hcases : ∀ i j : Fin n, i ≠ j →
      ((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) ∨ ((i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) := fun i j h => by
    have : (i : ℕ) ≠ j := fun e => h (Fin.ext e)
    omega
  have hexp : ∀ i j : Fin n, CartanMatrix.A n i j = -1 →
      (CartanDatum.typeA n).serreExp i j = 2 := fun i j h => by
    simp [CartanDatum.serreExp, CartanDatum.typeA, CartanDatum.ofSymm, h]
  have hexp' : ∀ i j : Fin n, CartanMatrix.A n i j = 0 →
      (CartanDatum.typeA n).serreExp i j = 1 := fun i j h => by
    simp [CartanDatum.serreExp, CartanDatum.typeA, CartanDatum.ofSymm, h]
  have scale : ∀ (Q : k) (x y : UqSlSucc k q n), x ^ 2 * y + y * x ^ 2 = Q • (x * y * x) →
      (c⁻¹ • x) ^ 2 * (c⁻¹ • y) + (c⁻¹ • y) * (c⁻¹ • x) ^ 2 =
        Q • ((c⁻¹ • x) * (c⁻¹ • y) * (c⁻¹ • x)) := fun Q x y h => by
    simp only [smul_pow, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [show c⁻¹ ^ 2 * c⁻¹ = c⁻¹ * c⁻¹ ^ 2 by ring, ← smul_add, h, smul_smul]
    congr 1
    ring
  let Φ := Uq.liftRootLattice (q := q) (fun i => c⁻¹ • f (E k q n i))
    (fun i => c⁻¹ • f (F k q n i)) κ hcomm
    (fun i j => by
      rw [hd, pow_one, hc', mul_smul_comm, smul_mul_assoc,
        conj i _ _ (by simpa [K, E] using mk_eq_of_rel (.K_E (k := k) (q := q) i j)), smul_comm,
        Units.val_zpow_eq_zpow_val])
    (fun i j => by
      rw [hd, pow_one, hc', mul_smul_comm, smul_mul_assoc,
        conj i _ _ (by simpa [K, F] using mk_eq_of_rel (.K_F (k := k) (q := q) i j)), smul_comm,
        Units.val_zpow_eq_zpow_val, zpow_neg])
    (fun i => by
      have h := congrArg f (mk_eq_of_rel (.E_F (k := k) (q := q) i))
      simp only [map_sub, map_mul, map_smul] at h
      change f (E k q n i) * f (F k q n i) - f (F k q n i) * f (E k q n i) =
        c • (f (K k q n i) - f (K' k q n i)) at h
      rw [hd, pow_one, hκval, ← hK', smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub, h,
        smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one])
    (fun i j hij => by
      have h := congrArg f (mk_eq_of_rel (.E_F_ne (k := k) (q := q) i j hij))
      simp only [map_mul] at h
      rw [smul_mul_smul_comm, smul_mul_smul_comm]
      exact congrArg _ h)
    (fun i j hij => by
      rcases hcases i j hij with h | h
      · have h' := congrArg f (mk_eq_of_rel (.serre_E (k := k) (q := q) i j (cartan_adjacent h)))
        simp only [map_add, map_mul, map_smul, map_pow] at h'
        rw [hd, pow_one, hexp i j (cartan_adjacent h), qSerre_exp_two, sub_add_eq_add_sub,
          sub_eq_zero]
        exact scale _ _ _ h'
      · have h' := congrArg f (mk_eq_of_rel (.comm_E (k := k) (q := q) i j (cartan_far h)))
        simp only [map_mul] at h'
        rw [hexp' i j (cartan_far h), qSerre_exp_one, sub_eq_zero, smul_mul_smul_comm,
          smul_mul_smul_comm]
        exact congrArg _ h')
    (fun i j hij => by
      rcases hcases i j hij with h | h
      · have h' := congrArg f (mk_eq_of_rel (.serre_F (k := k) (q := q) i j (cartan_adjacent h)))
        simp only [map_add, map_mul, map_smul, map_pow] at h'
        rw [hd, pow_one, hexp i j (cartan_adjacent h), qSerre_exp_two, sub_add_eq_add_sub,
          sub_eq_zero]
        exact scale _ _ _ h'
      · have h' := congrArg f (mk_eq_of_rel (.comm_F (k := k) (q := q) i j (cartan_far h)))
        simp only [map_mul] at h'
        rw [hexp' i j (cartan_far h), qSerre_exp_one, sub_eq_zero, smul_mul_smul_comm,
          smul_mul_smul_comm]
        exact congrArg _ h')
  refine ⟨Φ, fun y => ?_, fun i => ⟨Uq.lift_E .., Uq.lift_F ..,
    (Uq.liftRootLattice_K_single ..).trans (hκval i)⟩⟩
  obtain ⟨x, rfl⟩ : ∃ x, f x = y := RingQuot.mkAlgHom_surjective k _ y
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective k (Rel k q n) x
  suffices h : f (mk k q n a) ∈ Φ.range from h
  induction a using FreeAlgebra.induction with
  | grade0 r => simpa only [AlgHom.commutes] using Subalgebra.algebraMap_mem _ r
  | grade1 g =>
    cases g with
    | E i =>
      have e : Φ (Uq.E k q _ i) = c⁻¹ • f (E k q n i) := Uq.lift_E ..
      refine ⟨c • Uq.E k q _ i, (map_smul Φ c _).trans ?_⟩
      rw [e, smul_smul, mul_inv_cancel₀ hc, one_smul]
      rfl
    | F i =>
      have e : Φ (Uq.F k q _ i) = c⁻¹ • f (F k q n i) := Uq.lift_F ..
      refine ⟨c • Uq.F k q _ i, (map_smul Φ c _).trans ?_⟩
      rw [e, smul_smul, mul_inv_cancel₀ hc, one_smul]
      rfl
    | K i => exact ⟨_, (Uq.liftRootLattice_K_single ..).trans (hκval i)⟩
    | Kinv i =>
      refine ⟨Uq.K k q (RootDatum.rootLattice (CartanDatum.typeA n)) (-Finsupp.single i 1),
        (Uq.lift_K ..).trans ?_⟩
      rw [ofAdd_neg, map_inv, Uq.torusHom_single]
      rfl
    | K' i =>
      refine ⟨Uq.K k q (RootDatum.rootLattice (CartanDatum.typeA n)) (-Finsupp.single i 1),
        (Uq.lift_K ..).trans ?_⟩
      rw [ofAdd_neg, map_inv, Uq.torusHom_single]
      exact (hK' i).symm
    | K'inv i => exact ⟨_, (Uq.liftRootLattice_K_single ..).trans (hK'inv i).symm⟩
  | mul a b ha hb => simpa only [map_mul] using Subalgebra.mul_mem _ ha hb
  | add a b ha hb => simpa only [map_add] using Subalgebra.add_mem _ ha hb

end QuantumGroup.BorelDouble
