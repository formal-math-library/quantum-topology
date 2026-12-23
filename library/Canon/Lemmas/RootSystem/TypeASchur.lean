/-
The Weyl characters of type A as Jacobi–Trudi determinants.
-/
import Canon.Lemmas.RootSystem.TypeAFinite
import Canon.Lemmas.RootSystem.WeylMultiplicity
import Canon.Lemmas.SymmetricFunction.JacobiTrudiBialternant

/-!
# Weyl characters of type `A` and Schur functions

The coordinates `f : Fin (n + 1) → ℤ` give the weight `i ↦ f i - f (i + 1)` of type `A_n`
(`CartanDatum.typeAWeight`); the simple reflections exchange neighbouring coordinates.  For a
decreasing sequence `a` of natural numbers the Weyl character of the weight of `a` is the
Jacobi–Trudi determinant of the complete functions of the `n + 1` elements `e^(ε_j)`, that is,
the Schur polynomial of `a` in them.

## Main results

* `CartanDatum.weylAlternant_typeAWeight`: the alternant as a sum over permutations.
* `CartanDatum.weylCharacter_typeAWeight_eq_jtDet`: the character as a determinant.
* `CartanDatum.mapDomain_nsmul_weylCharacter_typeAWeight`: the image under `e^ν ↦ e^(m ν)` is
  the determinant of the complete functions of the `m`-th powers.
-/

namespace QuantumGroup

namespace CartanDatum

open JacobiTrudi Finset

variable {n : ℕ}

/-- The weight of type `A_n` of a vector of `n + 1` coordinates: the differences of
neighbouring coordinates. -/
def typeAWeight (n : ℕ) : (Fin (n + 1) → ℤ) →+ (Fin n → ℤ) :=
  AddMonoidHom.mk' (fun f i => f i.castSucc - f i.succ) fun f g => funext fun i => by
    simp only [Pi.add_apply]
    ring

/-- The value of `typeAWeight`. -/
@[simp]
theorem typeAWeight_apply (f : Fin (n + 1) → ℤ) (i : Fin n) :
    typeAWeight n f i = f i.castSucc - f i.succ :=
  rfl

/-- The element `e^(ε_j)` of the group ring of the weight lattice of type `A_n`. -/
noncomputable def typeAExp (n : ℕ) (j : Fin (n + 1)) : AddMonoidAlgebra ℤ (Fin n → ℤ) :=
  AddMonoidAlgebra.single (typeAWeight n (Pi.single j 1)) 1

/-- The decreasing vector `n, n - 1, …, 0`. -/
def typeADelta (n : ℕ) : Fin (n + 1) → ℕ := fun i => n + 1 - 1 - (i : ℕ)

/-- The weight of `n, n - 1, …, 0` is the Weyl vector. -/
theorem typeAWeight_typeADelta :
    typeAWeight n (fun i => (typeADelta n i : ℤ)) = (typeA n).rho := by
  funext i
  have := i.isLt
  simp only [typeAWeight_apply, typeADelta, rho, Fin.val_castSucc, Fin.val_succ]
  omega

/-- The simple reflection of the weight of `f` is the weight of `f` with two neighbouring
coordinates exchanged. -/
theorem simpleReflection_typeAWeight (i : Fin n) (f : Fin (n + 1) → ℤ) :
    (typeA n).simpleReflection i (typeAWeight n f) =
      typeAWeight n (f ∘ Equiv.swap i.castSucc i.succ) := by
  funext k
  have hc : (typeA n).cartan k i =
      if k = i then 2 else if (k : ℕ) + 1 = i ∨ (i : ℕ) + 1 = k then -1 else 0 := rfl
  simp only [simpleReflection, simpleRoot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    typeAWeight_apply, hc, Function.comp_apply, Equiv.swap_apply_def]
  rcases lt_trichotomy (k : ℕ) i with hlt | heq | hgt
  · rcases Nat.lt_or_ge ((k : ℕ) + 1) i with h2 | h2
    · simp [Fin.ext_iff]
      split_ifs <;> omega
    · have e : k.succ = i.castSucc := Fin.ext (by simp; omega)
      simp [Fin.ext_iff, e]
      split_ifs <;> omega
  · have e : k = i := Fin.ext heq
    subst e
    simp [Fin.ext_iff]
    ring
  · rcases Nat.lt_or_ge ((i : ℕ) + 1) k with h2 | h2
    · simp [Fin.ext_iff]
      split_ifs <;> omega
    · have e : k.castSucc = i.succ := Fin.ext (by simp; omega)
      simp [Fin.ext_iff, e]
      split_ifs <;> omega

/-- The alternating sum of the exponentials of the weights of the permutations of `f`. -/
noncomputable def typeAAlternant (f : Fin (n + 1) → ℤ) : AddMonoidAlgebra ℤ (Fin n → ℤ) :=
  ∑ σ : Equiv.Perm (Fin (n + 1)),
    AddMonoidAlgebra.single (typeAWeight n (f ∘ σ)) ((Equiv.Perm.sign σ : ℤˣ) : ℤ)

/-- The alternating sum over permutations is skew under a simple reflection. -/
theorem mapDomain_simpleReflection_typeAAlternant (i : Fin n) (f : Fin (n + 1) → ℤ) :
    AddMonoidAlgebra.mapDomain ((typeA n).simpleReflection i) (typeAAlternant f) =
      -typeAAlternant f := by
  have h := map_sum (AddMonoidAlgebra.mapDomainAddEquiv ℤ
      ((typeA n).simpleReflectionEquiv i).toEquiv)
    (fun σ : Equiv.Perm (Fin (n + 1)) =>
      AddMonoidAlgebra.single (typeAWeight n (f ∘ σ)) ((Equiv.Perm.sign σ : ℤˣ) : ℤ)) univ
  rw [typeAAlternant]
  refine h.trans ?_
  rw [← Finset.sum_neg_distrib,
    ← Equiv.sum_comp (Equiv.mulRight (Equiv.swap i.castSucc i.succ))]
  refine sum_congr rfl fun σ _ => ?_
  have hne : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  rw [AddMonoidAlgebra.mapDomainAddEquiv_single, Equiv.coe_mulRight, map_mul,
    Equiv.Perm.sign_swap hne, ← AddMonoidAlgebra.single_neg]
  congr 1
  · rw [LinearEquiv.coe_toEquiv, simpleReflectionEquiv_apply, simpleReflection_typeAWeight]
    congr 1
    funext k
    simp [Function.comp_apply, Equiv.swap_apply_self]
  · simp

/-- The alternating sum over permutations is skew under the Weyl group. -/
theorem coeff_typeAAlternant_apply (f : Fin (n + 1) → ℤ) {w : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ)}
    (hw : w ∈ (typeA n).weylGroup) (μ : Fin n → ℤ) :
    (typeAAlternant f).coeff (w μ) =
      ((LinearEquiv.det w : ℤˣ) : ℤ) * (typeAAlternant f).coeff μ := by
  refine (typeA n).weylGroup_induction (p := fun w => ∀ μ, (typeAAlternant f).coeff (w μ) =
    ((LinearEquiv.det w : ℤˣ) : ℤ) * (typeAAlternant f).coeff μ) (fun μ => by simp)
    (fun i w _ ih μ => ?_) hw μ
  rw [LinearEquiv.mul_apply, simpleReflectionEquiv_apply,
    coeff_simpleReflection _ (mapDomain_simpleReflection_typeAAlternant i f), ih, map_mul,
    det_simpleReflectionEquiv, Units.val_mul, Units.val_neg, Units.val_one]
  ring

/-- The alternant of the weight of a strictly decreasing vector is the alternating sum over the
permutations of its coordinates. -/
theorem weylAlternant_typeAWeight {f : Fin (n + 1) → ℤ} (hf : StrictAnti f) :
    (typeA n).weylAlternant (typeAWeight n f) = typeAAlternant f := by
  classical
  have hpos : ∀ i, 0 < typeAWeight n f i := fun i => by
    rw [typeAWeight_apply, sub_pos]
    exact hf Fin.castSucc_lt_succ
  have hcoeff : ∀ ν : Fin n → ℤ, (∀ i, 0 < ν i) →
      (typeAAlternant f).coeff ν = if typeAWeight n f = ν then 1 else 0 := by
    intro ν hν
    rw [typeAAlternant, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      sum_eq_single (1 : Equiv.Perm (Fin (n + 1)))]
    · simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    · intro σ _ hσ
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
      intro heq
      apply hσ
      have hanti : StrictAnti (f ∘ σ) := by
        refine Fin.strictAnti_iff_succ_lt.2 fun i => ?_
        have h1 := hν i
        rw [← heq, typeAWeight_apply, sub_pos] at h1
        exact h1
      have hmono : StrictMono σ := fun a b hab => hf.lt_iff_gt.1 (hanti hab)
      exact Equiv.Perm.ext fun x => by
        have h := Subsingleton.elim (hmono.orderIsoOfSurjective σ σ.surjective)
          (OrderIso.refl _)
        exact congrArg (fun e : Fin (n + 1) ≃o Fin (n + 1) => e x) h
    · intro h
      exact absurd (mem_univ _) h
  have h := (isFiniteType_typeA n).eq_sum_coeff_smul_weylAlternant
    (E := typeAAlternant f) (fun w μ => coeff_typeAAlternant_apply f w.2 μ)
    {typeAWeight n f} (fun ν hν => by rw [mem_singleton.1 hν]; exact hpos)
    (fun ν hν hne => by
      rw [hcoeff ν hν, if_neg fun e => hne (mem_singleton.2 e.symm)])
  rw [sum_singleton, hcoeff _ hpos, if_pos rfl, one_smul] at h
  exact h.symm

/-- The alternant of exponentials of a vector of exponents as an alternating sum over
permutations. -/
theorem det_typeAExp_pow (p : Fin (n + 1) → ℕ) :
    Matrix.det (Matrix.of fun i j : Fin (n + 1) => typeAExp n j ^ p i) =
      typeAAlternant fun i => (p i : ℤ) := by
  rw [Matrix.det_apply, typeAAlternant]
  refine sum_congr rfl fun σ _ => ?_
  have hprod : ∀ q : Fin (n + 1) → ℕ, ∏ j, typeAExp n j ^ q j =
      AddMonoidAlgebra.single (typeAWeight n fun j => (q j : ℤ)) 1 := by
    intro q
    have h : (fun j => (q j : ℤ)) = ∑ j, q j • (Pi.single j (1 : ℤ) : Fin (n + 1) → ℤ) := by
      funext k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [h, map_sum, prod_congr rfl fun j _ => (show typeAExp n j ^ q j =
      AddMonoidAlgebra.single (typeAWeight n (q j • Pi.single j 1)) 1 by
        rw [typeAExp, AddMonoidAlgebra.single_pow, one_pow, map_nsmul]),
      AddMonoidAlgebra.prod_single, prod_const_one]
  simp only [Matrix.of_apply]
  rw [hprod fun j => p (σ j), Units.smul_def, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rfl

/-- The alternant `det (e^(ε_j)) ^ (n - i)` is the denominator of Weyl's formula. -/
theorem det_typeAExp_pow_typeADelta :
    Matrix.det (Matrix.of fun i j : Fin (n + 1) => typeAExp n j ^ typeADelta n i) =
      (typeA n).weylAlternant (typeA n).rho := by
  rw [det_typeAExp_pow, ← weylAlternant_typeAWeight, typeAWeight_typeADelta]
  intro i j hij
  have := i.isLt
  have := j.isLt
  simp only [typeADelta, Fin.lt_def] at hij ⊢
  omega

/-- **Weyl characters of type `A` are Schur polynomials.**  For a decreasing sequence `a` the
Weyl character of the weight of `a` is the Jacobi–Trudi determinant of `a` in the complete
functions of the `e^(ε_j)`. -/
theorem weylCharacter_typeAWeight_eq_jtDet {a : Fin (n + 1) → ℕ} (ha : Antitone a) :
    (typeA n).weylCharacter (typeAWeight n fun i => (a i : ℤ)) =
      jtDet (completeHom (typeAExp n)) a := by
  refine mul_left_cancel₀ (isFiniteType_typeA n).weylAlternant_rho_ne_zero ?_
  have h2 : StrictAnti fun i => ((a i + typeADelta n i : ℕ) : ℤ) := by
    intro i j hij
    have := ha hij.le
    have := i.isLt
    have := j.isLt
    simp only [typeADelta, Fin.lt_def] at hij ⊢
    omega
  rw [(isFiniteType_typeA n).weylAlternant_rho_mul_weylCharacter, mul_comm,
    ← det_typeAExp_pow_typeADelta, ← typeAWeight_typeADelta, ← map_add]
  unfold typeADelta at h2 ⊢
  rw [jtDet_completeHom_mul_alternant, det_typeAExp_pow, ← weylAlternant_typeAWeight h2]
  congr 2

/-- Adams' operation on the character of a weight of type `A` is the determinant of the complete
functions of the powers. -/
theorem mapDomain_nsmul_weylCharacter_typeAWeight (m : ℕ) {a : Fin (n + 1) → ℕ}
    (ha : Antitone a) :
    AddMonoidAlgebra.mapDomainRingHom ℤ (nsmulAddMonoidHom m)
        ((typeA n).weylCharacter (typeAWeight n fun i => (a i : ℤ))) =
      jtDet (completeHom fun j => typeAExp n j ^ m) a := by
  rw [weylCharacter_typeAWeight_eq_jtDet ha, map_jtDet]
  congr 1
  funext k
  rw [map_completeHom]
  congr 1
  funext j
  rw [typeAExp, AddMonoidAlgebra.single_pow, one_pow]
  exact AddMonoidAlgebra.mapDomain_single

end CartanDatum

end QuantumGroup
