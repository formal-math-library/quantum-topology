import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.BimoduleStabilisation
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.KoszulStabilisation

/-!
# Koszul factorizations that present bimodules

A Koszul factorization with regular second column presents every bimodule onto which the
polynomials in all variables map with the ideal of the column as kernel, the external variables
acting through their sides. A map of such factorizations that does not lower the number of rows
lifts a map of bimodules if its entries at the empty set induce it.
-/

noncomputable section

open CategoryTheory MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

open GradedFreeModule MatrixFactorization MatrixFactorization.LevelGrading

variable {ι κ σ : Type} {n m m' r : ℕ} {w : MvPolynomial σ ℚ} {side : σ → Fin r ⊕ Fin r}

/-- A vector of level `0` is its entry at the empty set. -/
lemma eq_single_of_mem_rowLevel {deg : Finset (Fin m) → ℤ}
    {v : Finset (Fin m) → MvPolynomial ι (MvPolynomial σ ℚ)}
    (hv : v ∈ (koszulModule ι σ deg).levelPart (rowLevel ι σ deg) 0) :
    v = Pi.single ∅ (v ∅) := by
  funext S
  by_cases hS : S = ∅
  · rw [hS, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hS]
    by_contra h
    exact hS (Finset.card_eq_zero.1 (by exact_mod_cast mem_rowLevel.1 hv S h))

/-- An entry at the empty set lies in level `0`. -/
lemma single_empty_mem_rowLevel {deg : Finset (Fin m) → ℤ}
    (u : MvPolynomial ι (MvPolynomial σ ℚ)) :
    (Pi.single ∅ u : Finset (Fin m) → MvPolynomial ι (MvPolynomial σ ℚ)) ∈
      (koszulModule ι σ deg).levelPart (rowLevel ι σ deg) 0 :=
  mem_rowLevel.2 fun S hS => by
    by_cases h : S = ∅
    · simp [h]
    · exact absurd (Pi.single_eq_of_ne h _) hS

namespace Presentation

section Koszul

variable (a b : Fin m → MvPolynomial ι (MvPolynomial σ ℚ)) (shift : Fin m → ℤ) (offset : ℤ)
  (hw : ∑ i, a i * b i = C w) (ha : ∀ i, HasTotalDegree (a i) (n + 1 - shift i))
  (hb : ∀ i, HasTotalDegree (b i) (n + 1 + shift i)) (hreg : IsRegularColumn b)
  (hfin : (koszulFactorization a b shift offset hw ha hb).HasFiniteCohomology)
  (B : GradedBimodule ℚ r) (π : MvPolynomial ι (MvPolynomial σ ℚ) →+ B.carrier)
  (hπ : ∀ p u, π (C p * u) = sideAction side p • π u)
  (hdeg : ∀ e, π (monomial e 1) ∈ B.grading (offset + 2 * (e.degree : ℤ)))
  (hsurj : Function.Surjective π) (hker : ∀ u, π u = 0 ↔ u ∈ Ideal.span (Set.range b))

/-- The presentation of a bimodule by a Koszul factorization with regular second column. -/
def koszul : Presentation side n w where
  bimodule := B
  factorization := koszulFactorization a b shift offset hw ha hb
  levels := koszulLevelGrading a b shift offset hw ha hb
  isExact := koszulLevelGrading_isExact a b shift offset hw ha hb hreg
  offset_eq := rfl
  hasFiniteCohomology := hfin
  proj := π.comp
    (Pi.evalAddMonoidHom (fun _ : Finset (Fin m) => MvPolynomial ι (MvPolynomial σ ℚ)) ∅)
  proj_smul p (v : Finset (Fin m) → MvPolynomial ι (MvPolynomial σ ℚ)) :=
    (congrArg π (smul_eq_C_mul (v ∅) p)).trans (hπ p (v ∅))
  proj_basis_mem := by
    rintro ⟨S, e⟩ hS
    obtain rfl := Finset.card_eq_zero.1
      (Int.ofNat_inj.1 (show ((S.card : ℕ) : ℤ) = (0 : ℕ) from hS))
    show π (((koszulModule ι σ _).basis ⟨∅, e⟩ : Finset (Fin m) → _) ∅) ∈ _
    rw [basis_koszulModule, Pi.single_eq_same]
    show _ ∈ B.grading (offset + ∑ i ∈ (∅ : Finset (Fin m)), shift i + 2 * (e.degree : ℤ))
    rw [Finset.sum_empty, add_zero]
    exact hdeg e
  proj_surjective x := by
    obtain ⟨u, rfl⟩ := hsurj x
    refine ⟨(Pi.single ∅ u : Finset (Fin m) → MvPolynomial ι (MvPolynomial σ ℚ)),
      single_empty_mem_rowLevel u, ?_⟩
    show π ((Pi.single ∅ u : Finset (Fin m) → MvPolynomial ι (MvPolynomial σ ℚ)) ∅) = π u
    rw [Pi.single_eq_same]
  proj_lower := by
    rintro ⟨S, e⟩ hS
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 (show S.card = 1 from Int.ofNat_inj.1 hS)
    refine (congrArg _ (lower_basis_of_card_one a b shift offset hw ha hb i e)).trans ?_
    refine (congrArg π (Pi.single_eq_same
      (M := fun _ : Finset (Fin m) => MvPolynomial ι (MvPolynomial σ ℚ)) ∅
      (b i * monomial e 1))).trans ((hker _).2 ?_)
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
  proj_ker v hv h0 := by
    rw [eq_single_of_mem_rowLevel hv]
    exact single_empty_mem_range a b shift offset hw ha hb ((hker _).1 h0)

end Koszul

variable {a b : Fin m → MvPolynomial ι (MvPolynomial σ ℚ)} {shift : Fin m → ℤ} {offset : ℤ}
  {hw : ∑ i, a i * b i = C w} {ha : ∀ i, HasTotalDegree (a i) (n + 1 - shift i)}
  {hb : ∀ i, HasTotalDegree (b i) (n + 1 + shift i)} {hreg : IsRegularColumn b}
  {hfin : (koszulFactorization a b shift offset hw ha hb).HasFiniteCohomology}
  {B : GradedBimodule ℚ r} {π : MvPolynomial ι (MvPolynomial σ ℚ) →+ B.carrier}
  {hπ : ∀ p u, π (C p * u) = sideAction side p • π u}
  {hdeg : ∀ e, π (monomial e 1) ∈ B.grading (offset + 2 * (e.degree : ℤ))}
  {hsurj : Function.Surjective π} {hker : ∀ u, π u = 0 ↔ u ∈ Ideal.span (Set.range b)}
  {a' b' : Fin m' → MvPolynomial κ (MvPolynomial σ ℚ)} {shift' : Fin m' → ℤ} {offset' : ℤ}
  {hw' : ∑ i, a' i * b' i = C w} {ha' : ∀ i, HasTotalDegree (a' i) (n + 1 - shift' i)}
  {hb' : ∀ i, HasTotalDegree (b' i) (n + 1 + shift' i)} {hreg' : IsRegularColumn b'}
  {hfin' : (koszulFactorization a' b' shift' offset' hw' ha' hb').HasFiniteCohomology}
  {B' : GradedBimodule ℚ r} {π' : MvPolynomial κ (MvPolynomial σ ℚ) →+ B'.carrier}
  {hπ' : ∀ p u, π' (C p * u) = sideAction side p • π' u}
  {hdeg' : ∀ e, π' (monomial e 1) ∈ B'.grading (offset' + 2 * (e.degree : ℤ))}
  {hsurj' : Function.Surjective π'} {hker' : ∀ u, π' u = 0 ↔ u ∈ Ideal.span (Set.range b')}

/-- A map of Koszul factorizations represents the stabilisation of a map of bimodules if it sends
no set of rows to a smaller one and its entries at the empty set induce the map. -/
lemma stabilisation_map_koszul
    (f : koszul a b shift offset hw ha hb hreg hfin B π hπ hdeg hsurj hker ⟶
      koszul a' b' shift' offset' hw' ha' hb' hreg' hfin' B' π' hπ' hdeg' hsurj' hker')
    (g : koszulFactorization a b shift offset hw ha hb ⟶
      koszulFactorization a' b' shift' offset' hw' ha' hb')
    (hcard : ∀ S e T, ((g.1 (Pi.single S (monomial e 1) :
        Finset (Fin m) → MvPolynomial ι (MvPolynomial σ ℚ))) :
        Finset (Fin m') → MvPolynomial κ (MvPolynomial σ ℚ)) T ≠ 0 → S.card ≤ T.card)
    (h0 : ∀ e, π' (((g.1 (Pi.single ∅ (monomial e 1) :
        Finset (Fin m) → MvPolynomial ι (MvPolynomial σ ℚ))) :
        Finset (Fin m') → MvPolynomial κ (MvPolynomial σ ℚ)) ∅) =
      GradedBimodule.Hom.toLinearMap f (π (monomial e 1))) :
    (stabilisation side n w).map f =
      ObjectProperty.homMk ((CategoryTheory.Quotient.functor _).map g) := by
  classical
  have hlevel : RaisesBy (rowLevel ι σ fun S => offset + ∑ i ∈ S, shift i)
      (rowLevel κ σ fun S => offset' + ∑ i ∈ S, shift' i) g.1 0 := by
    rintro ⟨S, e⟩ ⟨T, c⟩ h
    show (S.card : ℤ) + 0 ≤ T.card
    rw [add_zero]
    refine Int.ofNat_le.2 (hcard S e T fun h' => h ((repr_koszulModule _ _ _ _).trans ?_))
    rw [basis_koszulModule]
    exact (congrArg (coeff c) h').trans (coeff_zero c)
  refine stabilisation_map hlevel ?_
  rintro ⟨S, e⟩ hS
  obtain rfl := Finset.card_eq_zero.1
    (Int.ofNat_inj.1 (show ((S.card : ℕ) : ℤ) = (0 : ℕ) from hS))
  set z := (koszulModule ι σ fun S => offset + ∑ i ∈ S, shift i).basis ⟨∅, e⟩ with hz
  set μ := rowLevel κ σ fun S => offset' + ∑ i ∈ S, shift' i
  have h := basis_koszulModule (σ := σ) (fun S => offset + ∑ i ∈ S, shift i) ∅ e
  show π' ((levelComponent (rowLevel ι σ _) μ g.1 0 z : Finset (Fin m') → _) ∅) =
    GradedBimodule.Hom.toLinearMap f (π ((z : Finset (Fin m) → _) ∅))
  have hv : (levelComponent (rowLevel ι σ _) μ g.1 0 z : Finset (Fin m') → _) ∅ =
      (g.1 z : Finset (Fin m') → _) ∅ := MvPolynomial.ext _ _ fun c =>
    (repr_koszulModule _ _ _ _).symm.trans (((repr_levelComponent g.1 0 _ _).trans
      (if_pos (by simp [μ, rowLevel]))).trans (repr_koszulModule _ _ _ _))
  rw [hv, hz, h, Pi.single_eq_same]
  exact h0 e

end Presentation

end Canon.LinkHomology.KhovanovRozansky
