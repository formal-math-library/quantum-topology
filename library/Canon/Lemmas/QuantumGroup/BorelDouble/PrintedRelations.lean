/-
The printed relations of the Drinfeld double of a quantum Borel subalgebra.
-/
import Canon.QuantumGroup.BorelDouble

/-!
# The double of a quantum Borel subalgebra from its printed relations

Schrader and Shapiro present the double by relations among the elements `E i`, `F i`, `K i` and
`K' i`.  They do not ask that the `K' i` commute with one another, which is one of the relations of
`QuantumGroup.BorelDouble`.  It follows from the others: `K' i` is `K i` up to a multiple of the
commutator of `E i` and `F i`, and `K' j` commutes with both.  So the printed relations define the
same algebra.

## Main results

* `QuantumGroup.BorelDouble.PrintedRelations`: the relations of the source.
* `QuantumGroup.BorelDouble.PrintedRelations.commute_K'`: they imply that the `K' i` commute.
* `QuantumGroup.BorelDouble.existsUnique_algHom_iff`: the double is the algebra that they present.
-/

namespace QuantumGroup.BorelDouble

variable {k : Type*} [Field k] {q : kˣ} {n : ℕ} {A : Type*} [Ring A] [Algebra k A]
  {e f : Fin n → A} {x y : Fin n → Aˣ}

variable (q) in
/-- The relations of the source among elements `e i` and `f i` and invertible elements `x i` and
`y i` of an algebra, in the places of `E i`, `F i`, `K i` and `K' i`.

See more: schrader-shapiro-cluster-realization-u p.9 -/
structure PrintedRelations (e f : Fin n → A) (x y : Fin n → Aˣ) : Prop where
  K_E : ∀ i j, (x i : A) * e j = ((q ^ CartanMatrix.A n i j : kˣ) : k) • (e j * x i)
  K'_E : ∀ i j, (y i : A) * e j = ((q ^ (-CartanMatrix.A n i j) : kˣ) : k) • (e j * y i)
  K_F : ∀ i j, (x i : A) * f j = ((q ^ (-CartanMatrix.A n i j) : kˣ) : k) • (f j * x i)
  K'_F : ∀ i j, (y i : A) * f j = ((q ^ CartanMatrix.A n i j : kˣ) : k) • (f j * y i)
  K_K : ∀ i j, (x i : A) * x j = x j * x i
  K_K' : ∀ i j, (x i : A) * y j = y j * x i
  E_F : ∀ i j, e i * f j - f j * e i =
    if i = j then ((q : k) - (q⁻¹ : kˣ)) • ((x i : A) - y i) else 0
  serre_E : ∀ i j : Fin n, (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i →
    e i ^ 2 * e j - ((q : k) + (q⁻¹ : kˣ)) • (e i * e j * e i) + e j * e i ^ 2 = 0
  serre_F : ∀ i j : Fin n, (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i →
    f i ^ 2 * f j - ((q : k) + (q⁻¹ : kˣ)) • (f i * f j * f i) + f j * f i ^ 2 = 0
  comm_E : ∀ i j : Fin n, (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i → e i * e j - e j * e i = 0
  comm_F : ∀ i j : Fin n, (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i → f i * f j - f j * f i = 0

/-- The printed relations imply that the `K' i` commute with one another. -/
theorem PrintedRelations.commute_K' (h : PrintedRelations q e f x y)
    (hq : (q : k) - (q⁻¹ : kˣ) ≠ 0) (i j : Fin n) : (y i : A) * y j = y j * y i := by
  have h1 : Commute (y i : A) (e j * f j) := by
    show (y i : A) * (e j * f j) = e j * f j * y i
    rw [← mul_assoc, h.K'_E, smul_mul_assoc, mul_assoc (e j), h.K'_F, mul_smul_comm, smul_smul,
      ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_smul, mul_assoc]
  have h2 : Commute (y i : A) (f j * e j) := by
    show (y i : A) * (f j * e j) = f j * e j * y i
    rw [← mul_assoc, h.K'_F, smul_mul_assoc, mul_assoc (f j), h.K'_E, mul_smul_comm, smul_smul,
      ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, one_smul, mul_assoc]
  have h3 : (y j : A) = x j - ((q : k) - (q⁻¹ : kˣ))⁻¹ • (e j * f j - f j * e j) := by
    rw [h.E_F, if_pos rfl, smul_smul, inv_mul_cancel₀ hq, one_smul, sub_sub_cancel]
  have h4 : Commute (y i : A) (x j) := (h.K_K' j i).symm
  exact h3 ▸ (h4.sub_right ((h1.sub_right h2).smul_right _)).eq

/-- The Cartan integer of two neighbours is `-1`. -/
theorem cartan_eq_neg_one_iff (i j : Fin n) :
    CartanMatrix.A n i j = -1 ↔ (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i := by
  simp only [CartanMatrix.A, Matrix.of_apply]
  split_ifs with h h'
  · subst h; simp
  · simpa using h'
  · simpa using h'

/-- The Cartan integer of two different nodes that are not neighbours is `0`. -/
theorem cartan_eq_zero_iff (i j : Fin n) :
    CartanMatrix.A n i j = 0 ↔ (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i := by
  simp only [CartanMatrix.A, Matrix.of_apply]
  split_ifs with h h'
  · subst h; simp
  · simp; omega
  · have : (i : ℕ) ≠ j := fun h' => h (Fin.ext h')
    simp; omega

/-- The values of the generators under a map to an algebra with elements `e i`, `f i`, `x i` and
`y i`. -/
def genValue (e f : Fin n → A) (x y : Fin n → Aˣ) : Gen n → A
  | .E i => e i
  | .F i => f i
  | .K i => x i
  | .Kinv i => ((x i)⁻¹ : Aˣ)
  | .K' i => y i
  | .K'inv i => ((y i)⁻¹ : Aˣ)

/-- **The double of a quantum Borel subalgebra is the algebra of the printed relations**: for
`q ≠ q⁻¹`, elements `e i`, `f i` and invertible elements `x i`, `y i` of an algebra satisfy the
relations of the source exactly when a map of algebras from the double takes the generators to
them, and there is then only one such map. -/
theorem existsUnique_algHom_iff (hq : (q : k) - (q⁻¹ : kˣ) ≠ 0) :
    (∃! φ : BorelDouble k q n →ₐ[k] A, ∀ i, φ (E k q n i) = e i ∧ φ (F k q n i) = f i ∧
      φ (K k q n i) = x i ∧ φ (K' k q n i) = y i) ↔ PrintedRelations q e f x y := by
  have hrel : ∀ (φ : BorelDouble k q n →ₐ[k] A) {a b : FreeAlgebra k (Gen n)}, Rel k q n a b →
      φ (mk k q n a) = φ (mk k q n b) := fun φ a b h => congrArg φ (RingQuot.mkAlgHom_rel k h)
  constructor
  · rintro ⟨φ, hφ, -⟩
    have hE i : φ (mk k q n (FreeAlgebra.ι k (.E i))) = e i := (hφ i).1
    have hF i : φ (mk k q n (FreeAlgebra.ι k (.F i))) = f i := (hφ i).2.1
    have hK i : φ (mk k q n (FreeAlgebra.ι k (.K i))) = x i := (hφ i).2.2.1
    have hK' i : φ (mk k q n (FreeAlgebra.ι k (.K' i))) = y i := (hφ i).2.2.2
    refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_, fun i j => ?_, fun i j => ?_,
      fun i j => ?_, fun i j => ?_, fun i j h => ?_, fun i j h => ?_, fun i j h => ?_,
      fun i j h => ?_⟩
    · simpa [hE, hK] using hrel φ (.K_E i j)
    · simpa [hE, hK'] using hrel φ (.K'_E i j)
    · simpa [hF, hK] using hrel φ (.K_F i j)
    · simpa [hF, hK'] using hrel φ (.K'_F i j)
    · simpa [hK] using hrel φ (.K_K i j)
    · simpa [hK, hK'] using hrel φ (.K_K' i j)
    · split_ifs with h
      · subst h
        simpa [hE, hF, hK, hK'] using hrel φ (.E_F i)
      · rw [sub_eq_zero]
        simpa [hE, hF] using hrel φ (.E_F_ne i j h)
    · rw [sub_add_eq_add_sub, sub_eq_zero]
      simpa [hE] using hrel φ (.serre_E i j ((cartan_eq_neg_one_iff i j).2 h))
    · rw [sub_add_eq_add_sub, sub_eq_zero]
      simpa [hF] using hrel φ (.serre_F i j ((cartan_eq_neg_one_iff i j).2 h))
    · rw [sub_eq_zero]
      simpa [hE] using hrel φ (.comm_E i j ((cartan_eq_zero_iff i j).2 h))
    · rw [sub_eq_zero]
      simpa [hF] using hrel φ (.comm_F i j ((cartan_eq_zero_iff i j).2 h))
  · intro h
    have hw : ∀ ⦃a b : FreeAlgebra k (Gen n)⦄, Rel k q n a b →
        FreeAlgebra.lift k (genValue e f x y) a = FreeAlgebra.lift k (genValue e f x y) b := by
      intro a b hab
      cases hab with
      | K_Kinv i => simp [genValue]
      | Kinv_K i => simp [genValue]
      | K'_K'inv i => simp [genValue]
      | K'inv_K' i => simp [genValue]
      | K_K i j => simpa [genValue] using h.K_K i j
      | K'_K' i j => simpa [genValue] using h.commute_K' hq i j
      | K_K' i j => simpa [genValue] using h.K_K' i j
      | K_E i j => simpa [genValue] using h.K_E i j
      | K_F i j => simpa [genValue] using h.K_F i j
      | K'_E i j => simpa [genValue] using h.K'_E i j
      | K'_F i j => simpa [genValue] using h.K'_F i j
      | E_F i => simpa [genValue] using h.E_F i i
      | E_F_ne i j hij => simpa [genValue, hij, sub_eq_zero] using h.E_F i j
      | serre_E i j hij =>
        have := h.serre_E i j ((cartan_eq_neg_one_iff i j).1 hij)
        rw [sub_add_eq_add_sub, sub_eq_zero] at this
        simpa [genValue] using this
      | serre_F i j hij =>
        have := h.serre_F i j ((cartan_eq_neg_one_iff i j).1 hij)
        rw [sub_add_eq_add_sub, sub_eq_zero] at this
        simpa [genValue] using this
      | comm_E i j hij =>
        simpa [genValue] using sub_eq_zero.1 (h.comm_E i j ((cartan_eq_zero_iff i j).1 hij))
      | comm_F i j hij =>
        simpa [genValue] using sub_eq_zero.1 (h.comm_F i j ((cartan_eq_zero_iff i j).1 hij))
    have hmk : ∀ g, RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (genValue e f x y), hw⟩
        (mk k q n (FreeAlgebra.ι k g)) = genValue e f x y g := fun g =>
      (RingQuot.liftAlgHom_mkAlgHom_apply k _ hw _).trans (FreeAlgebra.lift_ι_apply _ _)
    refine ⟨RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (genValue e f x y), hw⟩,
      fun i => ⟨hmk _, hmk _, hmk _, hmk _⟩, fun φ hφ => RingQuot.ringQuot_ext' k _ _
        (FreeAlgebra.hom_ext (funext fun g => ?_))⟩
    refine Eq.trans ?_ (hmk g).symm
    show φ (mk k q n (FreeAlgebra.ι k g)) = genValue e f x y g
    cases g with
    | E i => exact (hφ i).1
    | F i => exact (hφ i).2.1
    | K i => exact (hφ i).2.2.1
    | K' i => exact (hφ i).2.2.2
    | Kinv i =>
      refine Eq.symm (Units.inv_eq_of_mul_eq_one_right ?_)
      rw [← (hφ i).2.2.1]
      simpa [K] using hrel φ (.K_Kinv i)
    | K'inv i =>
      refine Eq.symm (Units.inv_eq_of_mul_eq_one_right ?_)
      rw [← (hφ i).2.2.2]
      simpa [K'] using hrel φ (.K'_K'inv i)

end QuantumGroup.BorelDouble

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
