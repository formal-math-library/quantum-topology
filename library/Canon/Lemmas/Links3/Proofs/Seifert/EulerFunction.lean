import Canon.Lemmas.Alexander.FoxCalculus
import Canon.Lemmas.NormalSurfaces.SeifertClass.EulerFunction
import Canon.Published3.Alexander.CellularBoundary
import Canon.Published3.Seifert.EulerNumber
import Canon.Published3.Seifert.Orbifold

/-!
# Euler numbers and chains of an orbifold group

The proof that isomorphic Seifert fibrations have Euler numbers of the same size takes the Euler
number of an extension with the opposite sign.  The chains it uses are those of the Cayley complex
of the presentation of the orbifold group, whose boundary map is given by the Fox derivatives of
the relators; only the 2-cells of the relator `x ^ α` of a cone that lie in one coset of the cone
are collapsed to one face, since they have the same boundary.

## Main results

* `Published3.Links.EulerFunction.eulerNumber_eq`: the Euler number.
* `Published3.Links.EulerFunction.freeDeriv_apply`: the free derivative is a row of the Fox Jacobian
  matrix over the group ring.
* `Published3.Links.EulerFunction.faceBoundary_collapse`: the boundary of faces is the cellular
  boundary map after the collapse.
-/

noncomputable section

open NormalSurfaces.SeifertClass

namespace Published3.Links.EulerFunction

/-- **The Euler number of an extension** of an orbifold group, up to the sign: when `d` times the
exponents of the relators are integers, `d` times this number is the Euler number of the symbol with
these exponents. -/
theorem eulerNumber_eq {orientable : Bool} {g r : ℕ} (α : Fin r → ℕ)
    (χ : FreeGroup (Seifert.Generator g r orientable) → ℚ) {d b : ℤ} {β : Fin r → ℤ}
    (hb : d * χ (Seifert.orbifoldWord g r orientable) = b)
    (hβ : ∀ i, d * χ (FreeGroup.of (.a i) ^ α i) = -β i) :
    d * eulerNumber (fun i => FreeGroup.of (.a i)) α (Seifert.orbifoldWord g r orientable) χ =
      -Seifert.symbolEulerNumber ⟨b, orientable, g, Finset.univ.val.map fun i => (α i, β i)⟩ := by
  rw [eulerNumber, Seifert.symbolEulerNumber, neg_neg, Multiset.map_map, mul_sub, hb,
    sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine congrArg (fun x : ℚ => b + x) (Finset.sum_congr rfl fun i _ => ?_)
  rw [mul_div_assoc', hβ, neg_div, neg_neg]
  rfl

variable {Q : Type*} [Group Q] {n r : ℕ} (k : Type*) [CommRing k] (gen : Fin n → Q)

/-- The class of a word in the group ring. -/
def wordClass : FreeGroup (Fin n) →* MonoidAlgebra k Q :=
  (MonoidAlgebra.of k Q).comp (FreeGroup.lift gen)

/-- The row of a word in the Fox Jacobian matrix. -/
def row (w : FreeGroup (Fin n)) (j : Fin n) : MonoidAlgebra k Q :=
  foxJacobian (wordClass k gen) (fun _ : Unit => w) () j

variable {k gen}

/-- The row of a product. -/
theorem row_mul (u v : FreeGroup (Fin n)) (j : Fin n) :
    row k gen (u * v) j = row k gen u j + wordClass k gen u * row k gen v j := by
  simp only [row, foxJacobian, Matrix.of_apply]
  rw [FreeGroup.foxDerivative_of_mul, map_add, map_mul, MonoidAlgebra.lift_of]

/-- The row of the identity. -/
theorem row_one (j : Fin n) : row k gen 1 j = 0 := by
  simp only [row, foxJacobian, Matrix.of_apply]
  rw [map_one, FreeGroup.foxDerivative_one, map_zero]

/-- The row of a letter. -/
theorem row_letter (l : Fin n × Bool) (j : Fin n) :
    row k gen (letterValue FreeGroup.of l) j = if l.1 = j then
      MonoidAlgebra.single (if l.2 then 1 else (gen l.1)⁻¹) (signOf k l.2) else 0 := by
  obtain ⟨i, b⟩ := l
  have h : row k gen (FreeGroup.of i) j = if i = j then 1 else 0 := by
    simp only [row, foxJacobian, Matrix.of_apply]
    rw [FreeGroup.foxDerivative_of_of, apply_ite (MonoidAlgebra.lift ℤ _ _ _), map_one, map_zero]
  cases b
  · have h' := row_mul (k := k) (gen := gen) (FreeGroup.of i)⁻¹ (FreeGroup.of i) j
    rw [inv_mul_cancel, row_one, h] at h'
    rw [show letterValue FreeGroup.of (i, false) = (FreeGroup.of i)⁻¹ from rfl,
      eq_neg_of_add_eq_zero_left h'.symm]
    by_cases hij : i = j <;> simp [hij, wordClass, signOf]
  · simp [letterValue, signOf, h, MonoidAlgebra.one_def]

/-- The chain of the edges of a word has the row of the word as coefficients. -/
theorem relatorChain_apply (L : List (Fin n × Bool)) (j : Fin n) (q : Q) :
    relatorChain k 1 (sides gen L) ⟨j, q⟩ =
      (row k gen (wordValue FreeGroup.of L) j).coeff q := by
  induction L generalizing q with
  | nil => simp [relatorChain, sides, wordValue, row_one]
  | cons l L ih =>
    have h : relatorChain k 1 (sides gen (l :: L)) =
        Finsupp.single (⟨l.1, if l.2 then 1 else (gen l.1)⁻¹⟩ : Edge Q n) (signOf k l.2) +
          permute k (letterValue gen l) (relatorChain k 1 (sides gen L)) := by
      simp [relatorChain, sides, map_list_sum, Function.comp_def, permute_single]
    have hw : FreeGroup.lift gen (letterValue FreeGroup.of l) = letterValue gen l := by
      obtain ⟨i, b⟩ := l
      cases b <;> simp [letterValue]
    rw [h, show wordValue FreeGroup.of (l :: L) = letterValue FreeGroup.of l *
      wordValue FreeGroup.of L by simp [wordValue], row_mul, row_letter, Finsupp.add_apply,
      permute_apply, show (letterValue gen l)⁻¹ • (⟨j, q⟩ : Edge Q n) =
        ⟨j, (letterValue gen l)⁻¹ * q⟩ from rfl, ih, MonoidAlgebra.coeff_add, Finsupp.add_apply]
    congr 1
    · by_cases hj : l.1 = j
      · subst hj
        classical simp [Finsupp.single_apply]
      · simp [hj]
    · simp [wordClass, hw, MonoidAlgebra.coeff_single_mul_apply]

/-- Every element of the free group is the product of a word. -/
theorem wordValue_toWord (x : FreeGroup (Fin n)) : wordValue FreeGroup.of x.toWord = x := by
  have h := FreeGroup.lift_mk (f := FreeGroup.of (α := Fin n)) (L := x.toWord)
  rw [FreeGroup.mk_toWord, FreeGroup.lift_of_eq_id, MonoidHom.id_apply] at h
  refine Eq.trans ?_ h.symm
  refine congrArg List.prod (List.map_congr_left fun l _ => ?_)
  obtain ⟨i, b⟩ := l
  cases b <;> rfl

/-- **The free derivative** is a row of the Fox Jacobian matrix over the group ring: the coefficient
at an edge is the coefficient of the entry of its generator at its vertex. -/
theorem freeDeriv_apply {ι : Type*} (r : ι → FreeGroup (Fin n)) (i : ι) (j : Fin n) (q : Q) :
    freeDeriv gen (r i) ⟨j, q⟩ = (foxJacobian (wordClass ℚ gen) r i j).coeff q := by
  rw [← wordValue_toWord (r i), freeDeriv_wordValue, relatorChain_apply, wordValue_toWord]
  rfl

variable (gen) (cone : Fin r → Fin n)

/-- The relators of the presentation: that of the surface, and the powers of the cones. -/
def relator (L : List (Fin n × Bool)) : Option (Fin r) → FreeGroup (Fin n)
  | none => wordValue FreeGroup.of L
  | some i => FreeGroup.of (cone i) ^ orderOf (gen (cone i))

/-- The face to which the 2-cell of a relator at an element of the group is collapsed. -/
def face : Option (Fin r) → Q → Face gen cone
  | none, q => .inl q
  | some i, q => .inr ⟨i, q⟩

variable (k) in
/-- The collapse of the 2-cells of the Cayley complex to faces. -/
def collapse : (Option (Fin r) →₀ MonoidAlgebra k Q) →ₗ[k] Face gen cone →₀ k :=
  Finsupp.lsum k fun o => Finsupp.lmapDomain k k (face gen cone o) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

/-- The collapse of a single 2-cell. -/
theorem collapse_single (o : Option (Fin r)) (q : Q) (a : k) :
    collapse k gen cone (Finsupp.single o (MonoidAlgebra.single q a)) =
      Finsupp.single (face gen cone o q) a := by
  simp [collapse]

/-- Every face comes from a 2-cell. -/
theorem surjective_collapse : Function.Surjective (collapse k gen cone) := fun x => by
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩
  | single F a =>
    rcases F with q | ⟨i, F⟩
    · exact ⟨_, collapse_single gen cone none q a⟩
    · obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective F
      exact ⟨_, collapse_single gen cone (some i) q a⟩

variable {gen cone}

/-- The row of a power of a generator. -/
theorem row_of_pow (i : Fin n) (m : ℕ) (j : Fin n) : row k gen (FreeGroup.of i ^ m) j =
    if i = j then ∑ l ∈ Finset.range m, MonoidAlgebra.single (gen i ^ l) 1 else 0 := by
  induction m with
  | zero => simp [row_one]
  | succ m ih =>
    have h := row_letter (k := k) (gen := gen) (i, true) j
    rw [show letterValue FreeGroup.of (i, true) = FreeGroup.of i from rfl] at h
    rw [pow_succ, row_mul, ih, h]
    by_cases hij : i = j <;> simp [hij, wordClass, signOf, Finset.sum_range_succ]

/-- The chain of the edges of a word from another element. -/
theorem relatorChain_apply_mul (L : List (Fin n × Bool)) (j : Fin n) (p q : Q) :
    relatorChain k p (sides gen L) ⟨j, q⟩ =
      (row k gen (wordValue FreeGroup.of L) j).coeff (p⁻¹ * q) := by
  have h : relatorChain k p (sides gen L) = permute k p (relatorChain k 1 (sides gen L)) := by
    simp [relatorChain, map_list_sum, Function.comp_def, permute_single]
  rw [h, permute_apply, ← relatorChain_apply]
  rfl

/-- **The boundary of faces** is the cellular boundary map of the presentation, after the 2-cells of
the cones have been collapsed to faces. -/
theorem faceBoundary_collapse (h : ∀ i, IsOfFinOrder (gen (cone i))) (L : List (Fin n × Bool))
    (c : Option (Fin r) →₀ MonoidAlgebra k Q) (j : Fin n) (q : Q) :
    faceBoundary k gen cone L (collapse k gen cone c) ⟨j, q⟩ =
      (cellularBoundary (wordClass k gen) (relator gen cone L) c j).coeff q := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single o a =>
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp [Finsupp.single_add, ha, hb]
    | single p a =>
      have hr : cellularBoundary (wordClass k gen) (relator gen cone L)
          (Finsupp.single o (MonoidAlgebra.single p a)) =
            MonoidAlgebra.single p a • row k gen (relator gen cone L o) :=
        Finsupp.linearCombination_single _ _ _
      rw [hr, Pi.smul_apply, smul_eq_mul, MonoidAlgebra.coeff_single_mul_apply, collapse_single,
        ← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
      congr 1
      cases o with
      | none => rw [face, faceBoundary_single_inl, relator, relatorChain_apply_mul]
      | some i =>
        rw [face, faceBoundary_single_inr h, relator, row_of_pow, coneChain]
        by_cases hij : cone i = j
        · subst hij
          classical simp [Finsupp.single_apply, eq_inv_mul_iff_mul_eq]
        · simp [hij]

end Published3.Links.EulerFunction
