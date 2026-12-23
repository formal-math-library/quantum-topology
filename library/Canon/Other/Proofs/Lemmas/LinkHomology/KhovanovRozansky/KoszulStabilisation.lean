import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.KoszulExact
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Stabilisation
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.VariableExclusion

/-!
# Koszul factorizations with regular second column

The number of rows in a basis vector grades a Koszul factorization by levels; the lowering part
is the Koszul complex of the second column. If that column is regular the grading is exact, and in
level `0` the image of the lowering part contains the ideal of the column.
-/

noncomputable section

open CategoryTheory MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

open GradedFreeModule MatrixFactorization

variable {ι σ : Type} {n m : ℕ} {w : MvPolynomial σ ℚ}

/-- A map of Koszul modules that is linear over all variables, as one linear over the external
variables. -/
abbrev externalMap
    (f : (Finset (Fin m) → MvPolynomial ι (MvPolynomial σ ℚ)) →ₗ[MvPolynomial ι (MvPolynomial σ ℚ)]
      (Finset (Fin m) → MvPolynomial ι (MvPolynomial σ ℚ))) :
    (Finset (Fin m) → MvPolynomial ι (MvPolynomial σ ℚ)) →ₗ[MvPolynomial σ ℚ]
      (Finset (Fin m) → MvPolynomial ι (MvPolynomial σ ℚ)) :=
  LinearMap.restrictScalars (M := Finset (Fin m) → MvPolynomial ι (MvPolynomial σ ℚ))
    (M₂ := Finset (Fin m) → MvPolynomial ι (MvPolynomial σ ℚ)) (MvPolynomial σ ℚ) f

variable (ι σ) in
/-- The number of rows of a basis vector of a Koszul module. -/
def rowLevel (deg : Finset (Fin m) → ℤ) (x : (koszulModule ι σ deg).Index) : ℤ :=
  (x.1.card : ℤ)

/-- A coordinate of a Koszul module is a coefficient. -/
lemma repr_koszulModule (deg : Finset (Fin m) → ℤ)
    (v : Finset (Fin m) → MvPolynomial ι (MvPolynomial σ ℚ)) (T : Finset (Fin m)) (c : ι →₀ ℕ) :
    (koszulModule ι σ deg).basis.repr v ⟨T, c⟩ = (v T).coeff c := by
  change (Pi.basis fun _ => basisMonomials ι (MvPolynomial σ ℚ)).repr v ⟨T, c⟩ = _
  rw [Pi.basis_repr]
  rfl

/-- A basis vector of a Koszul module is a monomial at a set of rows. -/
lemma basis_koszulModule (deg : Finset (Fin m) → ℤ) (S : Finset (Fin m)) (a : ι →₀ ℕ) :
    (koszulModule ι σ deg).basis ⟨S, a⟩ = Pi.single S (monomial a 1) := by
  classical
  change (Pi.basis fun _ => basisMonomials ι (MvPolynomial σ ℚ)) ⟨S, a⟩ = _
  rw [Pi.basis_apply, coe_basisMonomials]

/-- A vector has level `l` if its nonzero entries are at sets of `l` rows. -/
lemma mem_rowLevel {deg : Finset (Fin m) → ℤ}
    {v : Finset (Fin m) → MvPolynomial ι (MvPolynomial σ ℚ)} {l : ℤ} :
    v ∈ (koszulModule ι σ deg).levelPart (rowLevel ι σ deg) l ↔
      ∀ S, v S ≠ 0 → (S.card : ℤ) = l := by
  refine mem_levelPart.trans ?_
  constructor
  · intro h S hS
    obtain ⟨c, hc⟩ := MvPolynomial.exists_coeff_ne_zero hS
    exact h ⟨S, c⟩ (by rwa [repr_koszulModule])
  · rintro h ⟨S, c⟩ hc
    rw [repr_koszulModule] at hc
    exact h S fun h0 => hc (by rw [h0, coeff_zero])

section Koszul

variable (a b : Fin m → MvPolynomial ι (MvPolynomial σ ℚ)) (shift : Fin m → ℤ) (offset : ℤ)
  (hw : ∑ i, a i * b i = C w) (ha : ∀ i, HasTotalDegree (a i) (n + 1 - shift i))
  (hb : ∀ i, HasTotalDegree (b i) (n + 1 + shift i))

/-- The grading of a Koszul factorization by the number of rows. -/
def koszulLevelGrading : LevelGrading (koszulFactorization a b shift offset hw ha hb) where
  level := rowLevel ι σ fun S => offset + ∑ i ∈ S, shift i
  top := m
  nonneg x := Int.natCast_nonneg _
  le_top x := Int.ofNat_le.2 ((Finset.card_le_univ x.1).trans_eq (Fintype.card_fin m))
  offset := 0
  parity_eq x := ((add_zero _).trans (Int.cast_natCast _)).symm
  raisesBy_differential := by
    classical
    rintro ⟨S, e⟩ ⟨T, c⟩ h
    change (koszulModule ι σ _).basis.repr (koszulDifferential a b
      ((koszulModule ι σ _).basis ⟨S, e⟩)) ⟨T, c⟩ ≠ 0 at h
    rw [repr_koszulModule, basis_koszulModule, koszulDifferential_eq_sum, LinearMap.sum_apply,
      Finset.sum_apply] at h
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (s := Finset.univ) (f := fun i => koszulTerm a b i (Pi.single S (monomial e 1)) T)
      fun h0 => h (by rw [h0, coeff_zero])
    simp only [koszulTerm, LinearMap.coe_mk, AddHom.coe_mk] at hi
    have hS : symmDiff T {i} = S := by
      by_contra hne
      exact hi (by rw [Pi.single_eq_of_ne hne, mul_zero])
    show (S.card : ℤ) + -1 ≤ T.card
    subst hS
    have := Finset.card_le_card (show symmDiff T {i} ⊆ insert i T from fun x hx => by
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert] at hx ⊢
      tauto)
    have := Finset.card_insert_le i T
    omega

/-- The lowering part of a Koszul factorization is the Koszul complex of the second column. -/
lemma koszulLevelGrading_lower (v : Finset (Fin m) → MvPolynomial ι (MvPolynomial σ ℚ)) :
    (koszulLevelGrading a b shift offset hw ha hb).lower v = koszulDifferential 0 b v := by
  classical
  refine LinearMap.congr_fun (f := (koszulLevelGrading a b shift offset hw ha hb).lower)
    (g := externalMap (koszulDifferential 0 b)) (linearMap_ext_repr fun x y => ?_) v
  obtain ⟨S, e⟩ := x
  obtain ⟨T, c⟩ := y
  refine (repr_levelComponent _ _ _ _).trans ?_
  change (if (T.card : ℤ) = S.card + -1 then
      (koszulModule ι σ _).basis.repr (koszulDifferential a b
        ((koszulModule ι σ _).basis ⟨S, e⟩)) ⟨T, c⟩ else 0) =
    (koszulModule ι σ _).basis.repr (koszulDifferential 0 b
      ((koszulModule ι σ _).basis ⟨S, e⟩)) ⟨T, c⟩
  rw [repr_koszulModule, repr_koszulModule, basis_koszulModule]
  set u : Finset (Fin m) → MvPolynomial ι (MvPolynomial σ ℚ) := Pi.single S (monomial e 1)
  have hsplit : koszulDifferential a b u T =
      (∑ i ∈ T, koszulSign (T.erase i) i * a i * u (T.erase i)) + koszulDifferential 0 b u T := by
    rw [koszulDifferential_zero_apply]
    rfl
  by_cases hT : (T.card : ℤ) = S.card + -1
  · rw [if_pos hT, hsplit, Finset.sum_eq_zero fun i hi => ?_, zero_add]
    rw [show u (T.erase i) = 0 from Pi.single_eq_of_ne (fun h => by
      have := Finset.card_erase_add_one hi
      rw [h] at this
      omega) _, mul_zero]
  · rw [if_neg hT, koszulDifferential_zero_apply, Finset.sum_eq_zero fun i hi => ?_, coeff_zero]
    rw [show u (insert i T) = 0 from Pi.single_eq_of_ne (fun h => by
      have := Finset.card_insert_of_notMem (Finset.mem_compl.1 hi)
      rw [h] at this
      omega) _, mul_zero]

/-- A regular second column makes the grading exact. -/
lemma koszulLevelGrading_isExact (hreg : IsRegularColumn b) :
    (koszulLevelGrading a b shift offset hw ha hb).IsExact := by
  intro l hl x hx h0
  replace h0 := (koszulLevelGrading_lower a b shift offset hw ha hb x).symm.trans h0
  have hx0 : (x : Finset (Fin m) → MvPolynomial ι (MvPolynomial σ ℚ)) ∅ = 0 := by
    by_contra h
    have := mem_rowLevel.1 hx ∅ h
    simp at this
    omega
  obtain ⟨u, hu⟩ := hreg.exact x hx0 h0
  refine ⟨levelProjection (M := (koszulFactorization a b shift offset hw ha hb).toGradedFreeModule)
    (koszulLevelGrading a b shift offset hw ha hb).level (l + 1) u,
    levelProjection_mem _ _, ?_⟩
  refine (LevelGrading.lower_levelProjection _ _ _).trans ?_
  refine Eq.trans (congrArg _ ((koszulLevelGrading_lower a b shift offset hw ha hb u).trans hu)) ?_
  exact levelProjection_of_mem hx

/-- In level `0` the image of the lowering part is the ideal of the second column. -/
lemma single_empty_mem_range {x : MvPolynomial ι (MvPolynomial σ ℚ)}
    (hx : x ∈ Ideal.span (Set.range b)) :
    (Pi.single ∅ x : Finset (Fin m) → MvPolynomial ι (MvPolynomial σ ℚ)) ∈
      LinearMap.range (koszulLevelGrading a b shift offset hw ha hb).lower := by
  classical
  obtain ⟨c, rfl⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hx
  refine ⟨(∑ i, Pi.single {i} (c i) : Finset (Fin m) → MvPolynomial ι (MvPolynomial σ ℚ)), ?_⟩
  refine (koszulLevelGrading_lower a b shift offset hw ha hb _).trans ?_
  rw [map_sum]
  funext S
  rw [Finset.sum_apply]
  by_cases hS : S = ∅
  · subst hS
    rw [Pi.single_eq_same]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [koszulDifferential_zero_apply, Finset.sum_eq_single_of_mem i (by simp) fun j _ hj => by
      rw [Pi.single_eq_of_ne (by simpa using hj), mul_zero]]
    rw [show insert i (∅ : Finset (Fin m)) = {i} from rfl, Pi.single_eq_same]
    simp [koszulSign, mul_comm]
  · rw [Pi.single_eq_of_ne hS]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [koszulDifferential_zero_apply]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Pi.single_eq_of_ne (fun h => hS (Finset.card_eq_zero.1 ?_)), mul_zero]
    have := Finset.card_insert_of_notMem (Finset.mem_compl.1 hj)
    rw [h, Finset.card_singleton] at this
    omega

/-- A basis vector in level `1` is lowered to its entry of the column at the empty set. -/
lemma lower_basis_of_card_one (i : Fin m) (e : ι →₀ ℕ) :
    (koszulLevelGrading a b shift offset hw ha hb).lower
        ((koszulFactorization a b shift offset hw ha hb).basis ⟨{i}, e⟩) =
      (Pi.single ∅ (b i * monomial e 1) : Finset (Fin m) → MvPolynomial ι (MvPolynomial σ ℚ)) := by
  classical
  refine (koszulLevelGrading_lower a b shift offset hw ha hb _).trans ?_
  refine (congrArg _ (basis_koszulModule _ _ _)).trans ?_
  funext S
  rw [koszulDifferential_zero_apply]
  by_cases hS : S = ∅
  · subst hS
    rw [Pi.single_eq_same, Finset.sum_eq_single_of_mem i (by simp) fun j _ hj => by
      rw [Pi.single_eq_of_ne (by simpa using hj), mul_zero]]
    rw [show insert i (∅ : Finset (Fin m)) = {i} from rfl, Pi.single_eq_same]
    simp [koszulSign]
  · rw [Pi.single_eq_of_ne hS]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Pi.single_eq_of_ne (fun h => hS (Finset.card_eq_zero.1 ?_)), mul_zero]
    have := Finset.card_insert_of_notMem (Finset.mem_compl.1 hj)
    rw [h, Finset.card_singleton] at this
    omega

end Koszul

end Canon.LinkHomology.KhovanovRozansky
