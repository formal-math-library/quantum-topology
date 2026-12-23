import Canon.Other.Proofs.Lemmas.FiniteType.UniversalWeight.Relations
import Canon.Other.Proofs.Lemmas.FiniteType.Weil.Basic

/-!
# The ring of structure constants and its functional

The universal ring for structure constants with respect to an orthonormal basis, with one more
family of variables for the coloured legs, and for each choice of words of labels along the
skeleton the linear functional that reads a monomial as the weighted class of a diagram.
-/

noncomputable section

namespace Canon.FiniteType.UniversalWeight

open MvPolynomial

variable (R : Type*) [CommRing R] (C β : Type*) [Fintype β]

/-- The variables: structure constants and coloured legs. -/
abbrev Var : Type _ := (β × β × β) ⊕ (C × β)

/-- Antisymmetry in neighbouring arguments and the Jacobi identity. -/
def structureRelations : Set (MvPolynomial (Var C β) R) :=
  (Set.range fun t : β × β × β => X (.inl t) + X (.inl (t.2.1, t.1, t.2.2))) ∪
    (Set.range fun t : β × β × β => X (.inl t) + X (.inl (t.1, t.2.2, t.2.1))) ∪
    Set.range fun t : β × β × β × β => ∑ x,
      (X (.inl (t.1, t.2.1, x)) * X (.inl (x, t.2.2.1, t.2.2.2)) +
        X (.inl (t.2.1, t.2.2.1, x)) * X (.inl (x, t.1, t.2.2.2)) +
        X (.inl (t.2.2.1, t.1, x)) * X (.inl (x, t.2.1, t.2.2.2)))

/-- The coefficient ring of the universal weight system. -/
abbrev Coeff : Type _ :=
  MvPolynomial (Var C β) R ⧸ Ideal.span (structureRelations R C β)

/-- The quotient map to the coefficient ring. -/
abbrev toCoeff : MvPolynomial (Var C β) R →ₐ[R] Coeff R C β := Ideal.Quotient.mkₐ R _

/-- The universal structure constants. -/
def constants : Weil.MetrisedConstants (Coeff R C β) β where
  f a b c := toCoeff R C β (X (.inl (a, b, c)))
  swap_left a b c := by
    rw [eq_neg_iff_add_eq_zero, add_comm, ← map_add]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Or.inl (Or.inl ⟨(a, b, c), rfl⟩)))
  swap_right a b c := by
    rw [eq_neg_iff_add_eq_zero, add_comm, ← map_add]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Or.inl (Or.inr ⟨(a, b, c), rfl⟩)))
  jacobi a b c d := by
    simp only [← map_mul, ← map_add, ← map_sum]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Or.inr ⟨(a, b, c, d), rfl⟩))

variable {R C β}

/-- The variable of a leg of colour `c` with label `a`. -/
def legVar (c : C) (a : β) : Coeff R C β := toCoeff R C β (X (.inr (c, a)))

/-- A ring hom out of the coefficient ring, from structure constants and values of the legs. -/
def liftCoeff {A : Type*} [CommRing A] [Algebra R A] (g : Weil.MetrisedConstants A β)
    (y : C → β → A) : Coeff R C β →ₐ[R] A :=
  Ideal.Quotient.liftₐ _ (aeval (Sum.elim (fun t => g.f t.1 t.2.1 t.2.2) fun p => y p.1 p.2))
    fun p hp => by
      induction hp using Submodule.span_induction with
      | mem p hp =>
        rcases hp with (⟨t, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩
        · simp only [map_add, aeval_X, Sum.elim_inl]
          rw [g.swap_left t.1, add_neg_cancel]
        · simp only [map_add, aeval_X, Sum.elim_inl]
          rw [g.swap_right t.1 t.2.1 t.2.2, add_neg_cancel]
        · simpa [map_sum] using g.jacobi t.1 t.2.1 t.2.2.1 t.2.2.2
      | zero => simp
      | add p q _ _ hp hq => rw [map_add, hp, hq, add_zero]
      | smul a p _ hp => rw [smul_eq_mul, map_mul, hp, mul_zero]

/-- The lift sends the structure constants to the given ones. -/
@[simp]
theorem liftCoeff_f {A : Type*} [CommRing A] [Algebra R A] (g : Weil.MetrisedConstants A β)
    (y : C → β → A) (a b c : β) :
    liftCoeff (R := R) g y ((constants R C β).f a b c) = g.f a b c :=
  (Ideal.Quotient.liftₐ_apply _ _ _ _).trans (aeval_X _ _)

/-- The lift sends the variable of a leg to the given value. -/
@[simp]
theorem liftCoeff_legVar {A : Type*} [CommRing A] [Algebra R A]
    (g : Weil.MetrisedConstants A β) (y : C → β → A) (c : C) (a : β) :
    liftCoeff (R := R) g y (legVar c a) = y c a :=
  (Ideal.Quotient.liftₐ_apply _ _ _ _).trans (aeval_X _ _)

variable {Y : Skeleton}

/-- The data named by a monomial and words of labels along the skeleton. -/
def monomialKey (m : Var C β →₀ ℕ) (ws : Y.Component → List β) : LabelKey Y C β where
  triples := Finsupp.toMultiset (m.comapDomain Sum.inl Sum.inl_injective.injOn)
  words := ws
  legs := Finsupp.toMultiset (m.comapDomain Sum.inr Sum.inr_injective.injOn)

omit [Fintype β] in
/-- One more structure constant is one more triple. -/
theorem monomialKey_add_single (m : Var C β →₀ ℕ) (ws : Y.Component → List β) (t : β × β × β) :
    monomialKey (m + Finsupp.single (.inl t) 1) ws =
      ⟨t ::ₘ (monomialKey m ws).triples, ws, (monomialKey m ws).legs⟩ := by
  classical
  have h1 : (Finsupp.single (Sum.inl t : Var C β) 1).comapDomain Sum.inl
      Sum.inl_injective.injOn = Finsupp.single t 1 := Finsupp.comapDomain_single ..
  have h2 : (Finsupp.single (Sum.inl t : Var C β) 1).comapDomain Sum.inr
      Sum.inr_injective.injOn = 0 := Finsupp.ext fun p => by simp
  simp only [monomialKey, Finsupp.comapDomain_add_of_injective Sum.inl_injective,
    Finsupp.comapDomain_add_of_injective Sum.inr_injective, map_add, h1, h2, add_zero,
    Finsupp.toMultiset_single, one_nsmul]
  rw [add_comm, Multiset.singleton_add]

variable (R) [Algebra ℚ R]

/-- The functional on polynomials for given words along the skeleton. -/
def polyFunctional (d : ℕ) (ws : Y.Component → List β) :
    MvPolynomial (Var C β) R →ₗ[R] StarredSpace R Y C :=
  (basisMonomials (Var C β) R).constr R fun m => LabelKey.keyClass R d (monomialKey m ws)

variable {R}

/-- The value on a monomial. -/
theorem polyFunctional_monomial (d : ℕ) (ws : Y.Component → List β) (m : Var C β →₀ ℕ) (r : R) :
    polyFunctional R d ws (monomial m r) = r • LabelKey.keyClass R d (monomialKey m ws) := by
  rw [← mul_one r, ← smul_eq_mul, ← smul_monomial, map_smul, smul_eq_mul, mul_one]
  refine congrArg (r • ·) ?_
  have := (basisMonomials (Var C β) R).constr_basis R
    (fun m => LabelKey.keyClass R d (monomialKey m ws) : (Var C β →₀ ℕ) → StarredSpace R Y C) m
  rwa [coe_basisMonomials] at this

/-- The value on a monomial times one structure constant. -/
theorem polyFunctional_monomial_mul_X (d : ℕ) (ws : Y.Component → List β) (m : Var C β →₀ ℕ)
    (r : R) (t : β × β × β) :
    polyFunctional R d ws (monomial m r * X (.inl t)) = r • LabelKey.keyClass R d
      ⟨t ::ₘ (monomialKey m ws).triples, ws, (monomialKey m ws).legs⟩ := by
  rw [X, monomial_mul, mul_one, polyFunctional_monomial, monomialKey_add_single]

/-- The functional vanishes on the relations. -/
theorem polyFunctional_eq_zero (d : ℕ) (ws : Y.Component → List β)
    {p : MvPolynomial (Var C β) R} (hp : p ∈ Ideal.span (structureRelations R C β)) :
    polyFunctional R d ws p = 0 := by
  suffices h : ∀ q, polyFunctional R d ws (q * p) = 0 by simpa using h 1
  induction hp using Submodule.span_induction with
  | zero => simp
  | add p q _ _ hp hq => intro s; rw [mul_add, map_add, hp, hq, add_zero]
  | smul a p _ hp => intro s; rw [smul_eq_mul, ← mul_assoc, hp]
  | mem p hp =>
    intro q
    induction q using MvPolynomial.induction_on' with
    | add s t hs ht => rw [add_mul, map_add, hs, ht, add_zero]
    | monomial m r =>
      rcases hp with (⟨⟨a, b, c⟩, rfl⟩ | ⟨⟨a, b, c⟩, rfl⟩) | ⟨⟨a, b, c, e⟩, rfl⟩
      · rw [mul_add, map_add, polyFunctional_monomial_mul_X, polyFunctional_monomial_mul_X,
          ← smul_add, LabelKey.keyClass_add_swap_fst, smul_zero]
      · rw [mul_add, map_add, polyFunctional_monomial_mul_X, polyFunctional_monomial_mul_X,
          ← smul_add, LabelKey.keyClass_add_swap_snd, smul_zero]
      · rw [Finset.mul_sum, map_sum]
        refine Finset.sum_eq_zero fun x _ => ?_
        have h2 : ∀ s t : β × β × β, polyFunctional R d ws
            (monomial m r * (X (.inl s) * X (.inl t))) = r • LabelKey.keyClass R d
              ⟨s ::ₘ t ::ₘ (monomialKey m ws).triples, ws, (monomialKey m ws).legs⟩ := by
          intro s t
          rw [mul_comm (X (Sum.inl s)), ← mul_assoc, X, monomial_mul, mul_one,
            polyFunctional_monomial_mul_X, monomialKey_add_single]
        simp only [mul_add, map_add, h2]
        rw [← smul_add, ← smul_add, add_right_comm, LabelKey.keyClass_jacobi, smul_zero]

variable (R)

/-- The functional on the coefficient ring for given words along the skeleton. -/
def coeffFunctional (d : ℕ) (ws : Y.Component → List β) :
    Coeff R C β →ₗ[R] StarredSpace R Y C :=
  Submodule.liftQ ((Ideal.span (structureRelations R C β)).restrictScalars R)
      (polyFunctional R d ws) (fun _ hp => polyFunctional_eq_zero d ws hp) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv R _).symm.toLinearMap

variable {R}

/-- On classes of polynomials it is the functional on polynomials. -/
@[simp]
theorem coeffFunctional_toCoeff (d : ℕ) (ws : Y.Component → List β)
    (p : MvPolynomial (Var C β) R) :
    coeffFunctional R d ws (toCoeff R C β p) = polyFunctional R d ws p :=
  rfl

open scoped Classical in
/-- The commutator relation: summed over the new label, one more structure constant and one point
fewer give the two orders of the neighbouring labels. -/
theorem sum_coeffFunctional_mul_f {d : ℕ} (hN : 3 * d < Fintype.card β) (x : Y.Component)
    (ws : Y.Component → List β) (l₁ l₂ : List β) (a b : β) (p : Coeff R C β) :
    ∑ c, coeffFunctional R d (Function.update ws x (l₁ ++ [c] ++ l₂))
        ((constants R C β).f b a c * p) =
      coeffFunctional R d (Function.update ws x (l₁ ++ [a, b] ++ l₂)) p -
        coeffFunctional R d (Function.update ws x (l₁ ++ [b, a] ++ l₂)) p := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective R _ p
  have hrot : ∀ c, (constants R C β).f b a c = (constants R C β).f c b a := fun c => by
    rw [(constants R C β).swap_right b c a, (constants R C β).swap_left c b a, neg_neg]
  have hf : ∀ c, (constants R C β).f c b a = toCoeff R C β (X (.inl (c, b, a))) := fun _ => rfl
  simp only [hrot, hf, ← map_mul, coeffFunctional_toCoeff]
  induction p using MvPolynomial.induction_on' with
  | add s t hs ht =>
    simp only [mul_add, map_add, Finset.sum_add_distrib, hs, ht]
    abel
  | monomial m r =>
    simp only [mul_comm (X (Sum.inl _)) (monomial m r), polyFunctional_monomial_mul_X,
      polyFunctional_monomial]
    rw [← Finset.smul_sum, ← smul_sub]
    exact congrArg _ (LabelKey.sum_keyClass_stu _ ws _ hN x l₁ l₂ a b)

end Canon.FiniteType.UniversalWeight
