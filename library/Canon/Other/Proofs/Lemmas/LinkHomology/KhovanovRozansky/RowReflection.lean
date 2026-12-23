import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.RowSymmetries

/-!
# Reflections of Koszul factorizations

A combination of row generators whose square is a nonzero rational `q` carries the factorization
with parity shifted to the one whose columns are reflected in it. Exchanging the entries of a row
is the case of one generator; a pair of constants on two rows trades two Lagrangian pairings.
-/

noncomputable section

open CategoryTheory MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

open GradedFreeModule MatrixFactorization

variable {R : Type*} [CommRing R] {m : ℕ}

/-- The differential is linear in its two columns together. -/
lemma koszulDifferential_add_mul (a b u v : Fin m → R) (c : R) :
    koszulDifferential (fun i => a i + c * u i) (fun i => b i + c * v i) =
      koszulDifferential a b + c • koszulDifferential u v := by
  refine LinearMap.ext fun f => funext fun S => ?_
  simp only [koszulDifferential, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
    LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum]
  simp only [mul_left_comm, mul_assoc]
  abel

/-- Multiplying both columns by a scalar multiplies the differential by it. -/
lemma koszulDifferential_mul (u v : Fin m → R) (c : R) :
    koszulDifferential (fun i => c * u i) (fun i => c * v i) = c • koszulDifferential u v := by
  refine LinearMap.ext fun f => funext fun S => ?_
  simp only [koszulDifferential, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
    Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
  simp only [mul_left_comm, mul_assoc]

/-- A generator with invertible square is inverse to its multiple. -/
lemma koszulDifferential_generator_inverse (u v : Fin m → R) {q c : R}
    (hq : ∑ i, u i * v i = q) (hc : c * q = 1) (f : Finset (Fin m) → R) :
    koszulDifferential (fun i => c * u i) (fun i => c * v i) (koszulDifferential u v f) = f ∧
      koszulDifferential u v (koszulDifferential (fun i => c * u i) (fun i => c * v i) f) = f := by
  rw [koszulDifferential_mul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul,
    koszulDifferential_sq, hq, smul_smul, hc, one_smul]
  exact ⟨rfl, rfl⟩

/-- The differentials of two pairs of columns anticommute up to their scalar product. -/
lemma koszulDifferential_anticommutator (a b u v : Fin m → R) (f : Finset (Fin m) → R) :
    koszulDifferential a b (koszulDifferential u v f) +
        koszulDifferential u v (koszulDifferential a b f) =
      (∑ i, (a i * v i + u i * b i)) • f := by
  have h := koszulDifferential_sq (fun i => a i + 1 * u i) (fun i => b i + 1 * v i) f
  rw [koszulDifferential_add_mul] at h
  simp only [one_smul, LinearMap.add_apply, map_add, koszulDifferential_sq, one_mul, add_mul,
    mul_add, Finset.sum_add_distrib, add_smul] at h ⊢
  linear_combination (norm := abel) h

/-- A generator of square `q` carries a differential, negated, to its reflection: the differential
moved by `c` times the generator, `c * q` being minus their scalar product. -/
lemma koszulDifferential_reflection (a b u v : Fin m → R) {q c : R}
    (hq : ∑ i, u i * v i = q) (hc : c * q = -∑ i, (a i * v i + u i * b i))
    (f : Finset (Fin m) → R) :
    koszulDifferential (fun i => a i + c * u i) (fun i => b i + c * v i)
        (koszulDifferential u v f) =
      koszulDifferential u v (-koszulDifferential a b f) := by
  have h := koszulDifferential_anticommutator a b u v f
  rw [koszulDifferential_add_mul, LinearMap.add_apply, LinearMap.smul_apply, koszulDifferential_sq,
    hq, map_neg, smul_smul, hc, neg_smul, ← h]
  abel

/-- The multiple of the generator carries the differential back. -/
lemma koszulDifferential_reflection_inverse (a b u v : Fin m → R) {q c p : R}
    (hq : ∑ i, u i * v i = q) (hc : c * q = -∑ i, (a i * v i + u i * b i)) (hp : p * q = 1)
    (f : Finset (Fin m) → R) :
    -koszulDifferential a b (koszulDifferential (fun i => p * u i) (fun i => p * v i) f) =
      koszulDifferential (fun i => p * u i) (fun i => p * v i)
        (koszulDifferential (fun i => a i + c * u i) (fun i => b i + c * v i) f) := by
  have h := koszulDifferential_reflection a b u v hq hc
    (koszulDifferential (fun i => p * u i) (fun i => p * v i) f)
  rw [(koszulDifferential_generator_inverse u v hq hp f).2] at h
  rw [h, (koszulDifferential_generator_inverse u v hq hp _).1]

variable {ι σ : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} {w : MvPolynomial σ ℚ}
  {a b u v : Fin m → MvPolynomial ι (MvPolynomial σ ℚ)} {shift : Fin m → ℤ} {offset : ℤ}
  {hw : ∑ r, a r * b r = C w}
  {ha : ∀ r, HasTotalDegree (a r) (n + 1 - shift r)}
  {hb : ∀ r, HasTotalDegree (b r) (n + 1 + shift r)}

omit [Fintype ι] [DecidableEq ι] in
/-- Columns of constant degree give an odd homogeneous map. -/
lemma isHomogeneousMap_generator {k : ℤ} (offset : ℤ)
    (hu : ∀ i, HasTotalDegree (u i) (k - shift i)) (hv : ∀ i, HasTotalDegree (v i) (k + shift i)) :
    IsHomogeneousMap (M := koszulModule ι σ fun S => offset + ∑ r ∈ S, shift r)
      (N := koszulModule ι σ fun S => offset + ∑ r ∈ S, shift r)
      ((koszulDifferential u v).restrictScalars (MvPolynomial σ ℚ)) k 1 := by
  classical
  have h : ∀ s : Finset (Fin m),
      IsHomogeneousMap (M := koszulModule ι σ fun S => offset + ∑ r ∈ S, shift r)
        (N := koszulModule ι σ fun S => offset + ∑ r ∈ S, shift r)
        ((∑ i ∈ s, rowGenerator (u i) (v i) i).restrictScalars (MvPolynomial σ ℚ)) k 1 :=
      fun s => by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, LinearMap.restrictScalars_zero]
      exact isHomogeneousMap_zero (M := koszulModule ι σ fun S => offset + ∑ r ∈ S, shift r)
        (N := koszulModule ι σ fun S => offset + ∑ r ∈ S, shift r) k 1
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, LinearMap.restrictScalars_add]
      exact IsHomogeneousMap.add (M := koszulModule ι σ fun S => offset + ∑ r ∈ S, shift r)
        (N := koszulModule ι σ fun S => offset + ∑ r ∈ S, shift r)
        (isHomogeneousMap_rowGenerator offset (hu i) (hv i)) ih
  rw [show koszulDifferential u v = ∑ i, rowGenerator (u i) (v i) i by
    simp only [koszulDifferential_eq_sum, koszulTerm_eq_rowGenerator]]
  exact h Finset.univ

variable {a' b' : Fin m → MvPolynomial ι (MvPolynomial σ ℚ)} {hw' : ∑ r, a' r * b' r = C w}
  {ha' : ∀ r, HasTotalDegree (a' r) (n + 1 - shift r)}
  {hb' : ∀ r, HasTotalDegree (b' r) (n + 1 + shift r)}

/-- Odd maps of degree zero, inverse to each other, that carry each differential to the negative
of the other, are an isomorphism with the parity shifted. -/
def koszulOddIso (X Y : (Finset (Fin m) → MvPolynomial ι (MvPolynomial σ ℚ)) →ₗ[
      MvPolynomial ι (MvPolynomial σ ℚ)] (Finset (Fin m) → MvPolynomial ι (MvPolynomial σ ℚ)))
    (hX : IsHomogeneousMap (M := koszulModule ι σ fun S => offset + ∑ r ∈ S, shift r)
      (N := koszulModule ι σ fun S => offset + ∑ r ∈ S, shift r)
      (X.restrictScalars (MvPolynomial σ ℚ)) 0 1)
    (hY : IsHomogeneousMap (M := koszulModule ι σ fun S => offset + ∑ r ∈ S, shift r)
      (N := koszulModule ι σ fun S => offset + ∑ r ∈ S, shift r)
      (Y.restrictScalars (MvPolynomial σ ℚ)) 0 1)
    (hXd : ∀ f, koszulDifferential a' b' (X f) = X (-koszulDifferential a b f))
    (hYd : ∀ f, -koszulDifferential a b (Y f) = Y (koszulDifferential a' b' f))
    (hYX : ∀ f, Y (X f) = f) (hXY : ∀ f, X (Y f) = f) :
    (koszulFactorization a b shift offset hw ha hb).shift 1 0 ≅
      koszulFactorization a' b' shift offset hw' ha' hb' where
  hom := ⟨X.restrictScalars (MvPolynomial σ ℚ), fun i j e he => by
      obtain ⟨h₁, h₂⟩ := hX i j e he
      exact ⟨h₁.trans (add_zero _).symm, h₂.trans (congrArg (· + 0) (add_zero _).symm)⟩,
    LinearMap.ext hXd⟩
  inv := ⟨Y.restrictScalars (MvPolynomial σ ℚ), fun i j e he => by
      obtain ⟨h₁, h₂⟩ := hY i j e he
      exact ⟨(congrArg (· + 1) h₁).trans ((add_assoc _ 1 1).trans rfl),
        (congrArg (2 * (e.degree : ℤ) + ·) (add_zero _)).trans h₂⟩,
    LinearMap.ext hYd⟩
  hom_inv_id := hom_ext (LinearMap.ext hYX)
  inv_hom_id := hom_ext (LinearMap.ext hXY)

/-- The factorization, parity shifted, is that of the columns reflected in a generator with a
nonzero rational square. -/
def koszulReflectIso (hu : ∀ i, HasTotalDegree (u i) (0 - shift i))
    (hv : ∀ i, HasTotalDegree (v i) (0 + shift i)) {q : ℚ} (hq : q ≠ 0)
    (huv : ∑ i, u i * v i = C (C q)) {c : MvPolynomial ι (MvPolynomial σ ℚ)}
    (hc : c * C (C q) = -∑ i, (a i * v i + u i * b i))
    (hfirst : a' = fun i => a i + c * u i) (hsecond : b' = fun i => b i + c * v i) :
    (koszulFactorization a b shift offset hw ha hb).shift 1 0 ≅
      koszulFactorization a' b' shift offset hw' ha' hb' :=
  have hinv : C (C q⁻¹) * C (C q) = (1 : MvPolynomial ι (MvPolynomial σ ℚ)) := by
    rw [← map_mul, ← map_mul, inv_mul_cancel₀ hq, map_one, map_one]
  koszulOddIso (koszulDifferential u v)
    (koszulDifferential (fun i => C (C q⁻¹) * u i) fun i => C (C q⁻¹) * v i)
    (isHomogeneousMap_generator offset hu hv)
    (isHomogeneousMap_generator offset
      (fun i => ((hasTotalDegree_C q⁻¹).mul (hu i)).congr (zero_add _))
      fun i => ((hasTotalDegree_C q⁻¹).mul (hv i)).congr (zero_add _))
    (fun f => by
      subst hfirst hsecond
      exact koszulDifferential_reflection a b u v huv hc f)
    (fun f => by
      subst hfirst hsecond
      exact koszulDifferential_reflection_inverse a b u v huv hc hinv f)
    (fun f => (koszulDifferential_generator_inverse u v huv hinv f).1)
    fun f => (koszulDifferential_generator_inverse u v huv hinv f).2

end Canon.LinkHomology.KhovanovRozansky
