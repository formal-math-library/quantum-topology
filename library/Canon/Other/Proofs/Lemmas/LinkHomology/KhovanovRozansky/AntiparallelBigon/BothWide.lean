import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.AntiparallelBigon.Remainder
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.AntiparallelBigon.Steps

/-!
# The strands pulled apart inside the resolution with two wide edges

In the model of two wide edges the first entry of the row left at the first crossing is
`(a - c) y₂ - (b - d) y₁`. From `y₁`, `y₂` and an exact quotient by `a - c` the two arcs of the
strands pulled apart map into the model by an explicit table.
-/

noncomputable section

open CategoryTheory MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky.AntiparallelBigon

open MatrixFactorization

variable (ρ : Bool) (l : ℕ)

/-- The modulus of the model of two wide edges, for `n = l + 2`. -/
abbrev bothModulus : Polynomial (MvPolynomial (Fin 4) ℚ) :=
  (elimBoth (ρ := ρ) (l + 1)).modulus

/-- The algebra of the root in that model. -/
abbrev BothRoot : Type := AdjoinRoot (bothModulus ρ l)

lemma natDegree_bothModulus : (bothModulus ρ l).natDegree = l + 1 :=
  (monic_scaled_powerSumDiffProd _ _ _ _ _ (l + 1)).2

/-- The two rows of the model. -/
lemma bothRows : ∀ i : Fin 2,
    ((PairMap.row (K := 0) (0 : Fin 2) 0 :) : Fin (3 + 1)).succAbove ((2 : Fin 3).succAbove i) =
      (if i = 0 then PairMap.row (K := 0) (0 : Fin 2) 1
        else PairMap.row (K := 0) (1 : Fin 2) 0 :) := by
  decide +kernel

/-- A first entry of the model. -/
def topEntry (i : Fin 2) : BothRoot ρ l :=
  (elimBoth (ρ := ρ) (l + 1)).evaluation (first ρ (l + 1 + 1) Finset.univ
    (if i = 0 then PairMap.row (0 : Fin 2) 1 else PairMap.row (1 : Fin 2) 0))

/-- A second entry of the model. -/
def bottomEntry (i : Fin 2) : BothRoot ρ l :=
  (elimBoth (ρ := ρ) (l + 1)).evaluation (second ρ Finset.univ
    (if i = 0 then PairMap.row (0 : Fin 2) 1 else PairMap.row (1 : Fin 2) 0))

/-- The entry `π` of one of the arcs of the strands pulled apart. -/
def apartEntry (r : Fin 2) : BothRoot ρ l :=
  algebraMap _ _ (endValue (arcPolynomial (l + 1 + 1) (endPoint ρ (heads r))
    (endPoint ρ (tails true r))))

/-- The polynomial in the root with coefficients `g`. -/
def rootCombination (g : ℕ → MvPolynomial (Fin 4) ℚ) : BothRoot ρ l :=
  ∑ i ∈ Finset.range (l + 1), algebraMap _ _ (g i) * AdjoinRoot.root (bothModulus ρ l) ^ i

variable {ρ l}

lemma hasRootDegree_rootCombination {g : ℕ → MvPolynomial (Fin 4) ℚ} {D : ℤ}
    (hg : ∀ i ≤ l, HasDegree (g i) (D - 2 * (i : ℕ))) :
    HasRootDegree (elimBoth (ρ := ρ) (l + 1)).monic (rootCombination ρ l g) D :=
  HasRootDegree.sum _ fun i hi =>
    ((HasRootDegree.algebraMap (hg i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))).mul
      (elimBoth (ρ := ρ) (l + 1)).modulus_degree
      (HasRootDegree.root_pow (elimBoth (ρ := ρ) (l + 1)).modulus_degree i)).congr (by ring)

lemma mk_eq_rootCombination {u : Polynomial (MvPolynomial (Fin 4) ℚ)} (hu : u.natDegree < l + 1) :
    AdjoinRoot.mk (bothModulus ρ l) u = rootCombination ρ l fun i => u.coeff i := by
  conv_lhs => rw [u.as_sum_range' (l + 1) hu, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C,
    AdjoinRoot.algebraMap_eq]

lemma eq_rootCombination (x : BothRoot ρ l) :
    x = rootCombination ρ l fun i =>
      (AdjoinRoot.modByMonicHom (elimBoth (ρ := ρ) (l + 1)).monic x).coeff i := by
  obtain ⟨u, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [AdjoinRoot.modByMonicHom_mk]
  refine Eq.trans ?_ (mk_eq_rootCombination ?_)
  · rw [AdjoinRoot.mk_eq_mk, Polynomial.modByMonic_eq_sub_mul_div, sub_sub_cancel]
    exact dvd_mul_right _ _
  · have h := Polynomial.natDegree_modByMonic_lt u (elimBoth (ρ := ρ) (l + 1)).monic fun h1 => by
      have h2 := natDegree_bothModulus ρ l
      rw [show bothModulus ρ l = 1 from h1, Polynomial.natDegree_one] at h2
      omega
    rwa [natDegree_bothModulus] at h

variable (ρ l)

lemma algebraMap_outerFirst_mul_left_cancel {x y : BothRoot ρ l}
    (h : algebraMap _ _ (outerFirst ρ) * x = algebraMap _ _ (outerFirst ρ) * y) : x = y := by
  have hp : outerFirst ρ ≠ 0 := by
    cases ρ <;> simp [outerFirst, endCoeff, ends, sub_eq_zero, MvPolynomial.X_inj]
  rw [← Algebra.smul_def, ← Algebra.smul_def] at h
  have h' := congrArg (AdjoinRoot.modByMonicHom (elimBoth (ρ := ρ) (l + 1)).monic) h
  rw [map_smul, map_smul] at h'
  exact (AdjoinRoot.mk_leftInverse (elimBoth (ρ := ρ) (l + 1)).monic).injective
    (smul_right_injective _ hp h')

/-- The first entry of the first row of the model. -/
lemma topEntry_zero : topEntry ρ l 0 =
    rootCombination ρ l fun i => (remainder ρ (l + 1)).coeff i := by
  have h1 : AdjoinRoot.mk (bothModulus ρ l) (wideEntry ρ (l + 1) 1) = 0 := by
    have h := (elimBoth (ρ := ρ) (l + 1)).first_lastRow.symm.dvd
    rw [rowRest, show (elimBoth (ρ := ρ) (l + 1)).firstRow.succAbove
      (elimBoth (ρ := ρ) (l + 1)).lastRow = (PairMap.row (K := 0) (1 : Fin 2) 1 :) from
        (succAbove_rows ρ).2.2.2] at h
    exact AdjoinRoot.mk_eq_zero.2 h
  rw [← mk_eq_rootCombination, remainder, map_sub, h1, sub_zero]
  · show rootMap PUnit (bothModulus ρ l) _ = _
    rw [← rootMap_symm (ι := PUnit)]
    exact congrArg _ (toUnivariate.symm_apply_apply _).symm
  · exact Nat.lt_succ_iff.2 (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi =>
      coeff_remainder_of_lt ρ l hi)

/-- The second entries of the model. -/
lemma bottomEntry_eq :
    bottomEntry ρ l 0 = algebraMap _ _ (endCoeff ρ 0 - endCoeff ρ 1) *
        (AdjoinRoot.root (bothModulus ρ l) - algebraMap _ _ (endCoeff ρ 0)) ∧
      bottomEntry ρ l 1 = algebraMap _ _ (outerFirst ρ) + algebraMap _ _ (outerSecond ρ) := by
  set E := elimBoth (ρ := ρ) (l + 1)
  have h0 : E.evaluation (side 0) = AdjoinRoot.root _ +
      algebraMap _ _ (endCoeff ρ 1 - endCoeff ρ 0) := E.evaluation_side_zero_of_eq rfl
  constructor <;> simp only [bottomEntry, Fin.one_eq_zero_iff, if_true, if_false,
    OfNat.ofNat_ne_one, second_row, Finset.mem_univ] <;>
    cases ρ <;>
    simp [E, corners, h0, Elimination.evaluation_side_one, Elimination.evaluation_endVariable,
      endCoeff, outerFirst, outerSecond] <;>
    ring

/-- The potential in the model, and for the strands pulled apart. -/
lemma bothEntries_sum :
    topEntry ρ l 0 * bottomEntry ρ l 0 + topEntry ρ l 1 * bottomEntry ρ l 1 =
      algebraMap _ _ (outerFirst ρ) * apartEntry ρ l 0 +
        algebraMap _ _ (outerSecond ρ) * apartEntry ρ l 1 := by
  set E := elimBoth (ρ := ρ) (l + 1)
  have h := sum_rootRest E.first_lastRow
    (sum_rowRest E.second_firstRow (sum_first_mul_second ρ (l + 1 + 1) Finset.univ))
  rw [Fin.sum_univ_two] at h
  have e : ∀ i : Fin 2, E.firstRow.succAbove (E.lastRow.succAbove i) =
      (if i = 0 then PairMap.row (K := 0) (0 : Fin 2) 1
        else PairMap.row (K := 0) (1 : Fin 2) 0 :) := bothRows
  simp only [rootRest, rowRest, e] at h
  refine h.trans ?_
  rw [apartEntry, apartEntry, ← map_mul, ← map_mul, ← map_add]
  refine congrArg _ ?_
  have hv : ∀ i, endValue (endPoint ρ i) = endCoeff ρ i := fun i => endValue.commutes _
  simp only [map_arcPolynomial, hv, outerFirst, outerSecond, heads, tails, if_true,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_mul_arcPolynomial]
  cases ρ <;> simp [boundaryPotential, inward, endCoeff, ends, Fin.sum_univ_four] <;> ring

/-- The three coefficients of the map of the strands pulled apart into the model: `y₁`, `y₂`
and the quotient `e` by `a - c`. -/
structure IsApartTriple (y₁ y₂ e : BothRoot ρ l) : Prop where
  y₁_degree : HasRootDegree (elimBoth (ρ := ρ) (l + 1)).monic y₁ (2 * (l : ℤ))
  y₂_degree : HasRootDegree (elimBoth (ρ := ρ) (l + 1)).monic y₂ (2 * (l : ℤ))
  quot_degree : HasRootDegree (elimBoth (ρ := ρ) (l + 1)).monic e (2 * (l : ℤ) + 2)
  top_zero : topEntry ρ l 0 =
    algebraMap _ _ (outerFirst ρ) * y₂ - algebraMap _ _ (outerSecond ρ) * y₁
  first_quot : algebraMap _ _ (outerFirst ρ) * e =
    topEntry ρ l 1 - bottomEntry ρ l 0 * y₁ - apartEntry ρ l 1
  second_quot : algebraMap _ _ (outerSecond ρ) * e =
    apartEntry ρ l 0 - topEntry ρ l 1 - bottomEntry ρ l 0 * y₂
  leading : ∃ g : ℕ → MvPolynomial (Fin 4) ℚ, ∃ c : ℚ, c ≠ 0 ∧ g l = C c ∧
    y₁ + y₂ = rootCombination ρ l g

/-- The identification of `c` with `a`. -/
def identifyFirst : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] MvPolynomial (Fin 4) ℚ :=
  aeval fun j => if j = ends ρ 3 then endCoeff ρ 0 else X j

/-- A polynomial that `b - d` makes a multiple of `a - c` is one. -/
lemma mem_span_outerFirst {f x : MvPolynomial (Fin 4) ℚ}
    (h : outerFirst ρ * x = outerSecond ρ * f) :
    f ∈ Ideal.span {outerFirst ρ, outerFirst ρ} := by
  have hp : identifyFirst ρ (outerFirst ρ) = 0 := by
    cases ρ <;> simp [identifyFirst, outerFirst, endCoeff, ends]
  have hq : identifyFirst ρ (outerSecond ρ) ≠ 0 := by
    cases ρ <;>
      simp [identifyFirst, outerSecond, endCoeff, ends, sub_eq_zero, MvPolynomial.X_inj]
  have hf : identifyFirst ρ f = 0 := by
    have := congrArg (identifyFirst ρ) h
    rw [map_mul, map_mul, hp, zero_mul] at this
    exact (mul_eq_zero.1 this.symm).resolve_left hq
  have hker : ∀ j, X j - identifyFirst ρ (X j) ∈
      Ideal.span {outerFirst ρ, outerFirst ρ} := by
    intro j
    by_cases hj : j = ends ρ 3
    · subst hj
      rw [show X (ends ρ 3) - identifyFirst ρ (X (ends ρ 3)) = (-1) * outerFirst ρ by
        simp [identifyFirst, outerFirst, endCoeff]]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · simp [identifyFirst, hj]
  have := sub_apply_mem_of_forall _ (identifyFirst ρ) hker f
  rwa [hf, sub_zero] at this

/-- Such coefficients exist. -/
theorem exists_isApartTriple : ∃ y₁ y₂ e, IsApartTriple ρ l y₁ y₂ e := by
  classical
  obtain ⟨g₁, g₂, hg, hF, htop⟩ := exists_remainder_split ρ l
  set E := elimBoth (ρ := ρ) (l + 1)
  set y₁ := rootCombination ρ l g₁
  set y₂ := rootCombination ρ l g₂
  set P : BothRoot ρ l := algebraMap _ _ (outerFirst ρ) with hP
  set Q : BothRoot ρ l := algebraMap _ _ (outerSecond ρ) with hQ
  have hy₁ : HasRootDegree E.monic y₁ (2 * (l : ℤ)) :=
    hasRootDegree_rootCombination fun i hi => (hg i hi).1
  have hy₂ : HasRootDegree E.monic y₂ (2 * (l : ℤ)) :=
    hasRootDegree_rootCombination fun i hi => (hg i hi).2
  have htop0 : topEntry ρ l 0 = P * y₂ - Q * y₁ := by
    rw [topEntry_zero, hP, hQ]
    simp only [rootCombination, y₁, y₂, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hF i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)), map_sub, map_mul, map_mul]
    ring
  set r := topEntry ρ l 1 - bottomEntry ρ l 0 * y₁ - apartEntry ρ l 1 with hr
  have hqr : Q * r = P * (apartEntry ρ l 0 - topEntry ρ l 1 - bottomEntry ρ l 0 * y₂) := by
    have hsum := bothEntries_sum ρ l
    rw [(bottomEntry_eq ρ l).2, htop0, ← hP, ← hQ] at hsum
    rw [hr]
    linear_combination hsum
  have hrdeg : HasRootDegree E.monic r (2 * (l : ℤ) + 4) := by
    rw [hr, sub_eq_add_neg, sub_eq_add_neg]
    refine ((?_ : HasRootDegree E.monic _ _).add (?_ : HasRootDegree E.monic _ _).neg).add
      (?_ : HasRootDegree E.monic _ _).neg
    · refine (hasRootDegree_rootMap E.modulus_degree (hasTotalDegree_substitution E.value_degree
        (hasTotalDegree_rows ρ (l + 1 + 1) Finset.univ _).1)).congr ?_
      simp [rowDegree_row]
      ring
    · refine ((hasRootDegree_rootMap E.modulus_degree (hasTotalDegree_substitution E.value_degree
        (hasTotalDegree_rows ρ (l + 1 + 1) Finset.univ _).2)).mul E.modulus_degree hy₁).congr ?_
      simp [rowDegree_row]
      ring
    · refine HasRootDegree.algebraMap ?_
      rw [arcPolynomial, map_sum]
      refine HasDegree.sum _ fun j hj => ?_
      rw [map_mul, map_pow, map_pow]
      have hv : ∀ i, endValue (endPoint ρ i) = X (ends ρ i) := fun i => endValue.commutes _
      rw [hv, hv]
      have hj' := Finset.mem_range.1 hj
      exact (((HasDegree.var _).pow j).mul ((HasDegree.var _).pow _)).congr
        (by push_cast [Nat.le_of_lt_succ hj']; ring)
  let coord := fun (x : BothRoot ρ l) (i : ℕ) => (AdjoinRoot.modByMonicHom E.monic x).coeff i
  have hcoord : ∀ i, outerFirst ρ * coord (apartEntry ρ l 0 - topEntry ρ l 1 -
      bottomEntry ρ l 0 * y₂) i = outerSecond ρ * coord r i := fun i => by
    have h := congrArg (fun x => coord x i) hqr
    simp only [coord, hP, hQ, ← Algebra.smul_def, map_smul, Polynomial.coeff_smul,
      smul_eq_mul] at h
    exact h.symm
  have hdiv : ∀ i, ∃ g : MvPolynomial (Fin 4) ℚ, i ≤ l →
      HasDegree g (2 * (l : ℤ) + 2 - 2 * i) ∧ coord r i = outerFirst ρ * g := by
    intro i
    by_cases hi : i ≤ l
    · obtain ⟨m, rfl⟩ : ∃ m, l = i + m := ⟨l - i, by omega⟩
      obtain ⟨g, g', hgd, hgd', he⟩ := exists_homogeneous_coefficients (m := m + 1)
        (f := coord r i) ((hrdeg i).congr (by push_cast; ring))
        ((HasDegree.var _).sub (HasDegree.var _)) ((HasDegree.var _).sub (HasDegree.var _))
        (mem_span_outerFirst ρ (hcoord i))
      exact ⟨g + g', fun _ => ⟨(hgd.add hgd').congr (by push_cast; ring),
        by rw [he]; show g * outerFirst ρ + g' * outerFirst ρ = _; ring⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose g₀ hg₀ using hdiv
  have hPe : P * rootCombination ρ l g₀ = r := by
    rw [eq_rootCombination r, hP]
    simp only [rootCombination, Finset.mul_sum, ← mul_assoc, ← map_mul]
    exact Finset.sum_congr rfl fun i hi => by
      rw [← (hg₀ i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).2]
  refine ⟨y₁, y₂, rootCombination ρ l g₀, {
    y₁_degree := hy₁
    y₂_degree := hy₂
    quot_degree := hasRootDegree_rootCombination fun i hi => (hg₀ i hi).1
    top_zero := htop0
    first_quot := hPe
    second_quot := algebraMap_outerFirst_mul_left_cancel ρ l ?_
    leading := ⟨fun i => g₁ i + g₂ i, -((l : ℚ) + 3),
      neg_ne_zero.2 (by positivity), htop, ?_⟩ }⟩
  · rw [← hP, ← hQ, ← hqr, ← hPe]
    ring
  · simp only [y₁, y₂, rootCombination, ← Finset.sum_add_distrib, map_add, add_mul]

end Canon.LinkHomology.KhovanovRozansky.AntiparallelBigon
