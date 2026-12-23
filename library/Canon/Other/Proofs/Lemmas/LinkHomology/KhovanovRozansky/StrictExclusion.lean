import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.CubeMorphism
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.VariableExclusion

/-!
# Exclusion of a variable along an embedding of rows

The exclusion of a variable, with the rows of the smaller factorization placed among those of the
larger one by an increasing map: substitution in the coefficients at the sets without the
excluded row is a homotopy equivalence, and it commutes with the maps at the other pairs of rows.
-/

noncomputable section

open CategoryTheory MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

variable {ι ι' σ : Type} {n : ℕ} {w : MvPolynomial σ ℚ} {e : Option ι' ≃ ι}
  {p : MvPolynomial ι' (MvPolynomial σ ℚ)}

/-- Substitution in the coefficients at the images of the sets of rows is the underlying map of a
homotopy equivalence when it excludes a variable. -/
theorem exists_exclusionEquiv {m m' : ℕ} {a b : Fin m → MvPolynomial ι (MvPolynomial σ ℚ)}
    {a' b' : Fin m' → MvPolynomial ι' (MvPolynomial σ ℚ)} {shift : Fin m → ℤ}
    {shift' : Fin m' → ℤ} {offset : ℤ} {hw : ∑ i, a i * b i = C w}
    {hw' : ∑ i, a' i * b' i = C w} {ha : ∀ i, HasTotalDegree (a i) (n + 1 - shift i)}
    {hb : ∀ i, HasTotalDegree (b i) (n + 1 + shift i)}
    {ha' : ∀ i, HasTotalDegree (a' i) (n + 1 - shift' i)}
    {hb' : ∀ i, HasTotalDegree (b' i) (n + 1 + shift' i)}
    (j : Fin m' → Fin m) (hj : StrictMono j) (r : Fin m) (hr : ∀ x, x ∈ Set.range j ↔ x ≠ r)
    (hp : HasTotalDegree p 2)
    (hrow : b r = exclusionForm e p ∨ b r = -exclusionForm e p) (hs : shift r = 1 - (n : ℤ))
    (hea : ∀ i, a' i = substitution e p (a (j i))) (heb : ∀ i, b' i = substitution e p (b (j i)))
    (hshift : ∀ i, shift' i = shift (j i)) :
    ∃ φ : koszulFactorization a b shift offset hw ha hb ⟶
        koszulFactorization a' b' shift' offset hw' ha' hb',
      MatrixFactorization.IsHomotopyEquiv φ ∧
        ∀ v S, φ.1 v S = substitution e p (v (S.map ⟨j, hj.injective⟩)) := by
  classical
  obtain rfl : m = m' + 1 := eq_add_one_of_range hj hr
  obtain rfl : j = r.succAbove := eq_succAbove_of_range hj hr
  obtain rfl : a' = rowRest (substitution e p) r a := funext hea
  obtain rfl : b' = rowRest (substitution e p) r b := funext heb
  obtain rfl : shift' = fun i => shift (r.succAbove i) := funext hshift
  exact ⟨exclusionHom hrow hp hw ha hb, ⟨exclusionInv hrow hp hs hw ha hb,
    homotopic_exclusionHom_comp_exclusionInv hrow hp hs hw ha hb,
    Eq.mpr (congrArg (MatrixFactorization.homotopic n w · (𝟙 _))
      (exclusionInv_comp_exclusionHom hrow hp hs hw ha hb))
      ((MatrixFactorization.homotopic_equivalence n w _ _).refl _)⟩, fun v S => rfl⟩

namespace PairMap

variable {N K K' : ℕ} {R R' : Type*} [CommRing R] [CommRing R']

/-- Substitution at the images of the sets of rows carries the map at a pair of rows to the one
at the same pair, if the placement keeps the pair. -/
lemma map_map_embedding (f : R →+* R') (j : Fin (N * 2 + K') ↪ Fin (N * 2 + K))
    (hj : ∀ c t, j (row c t) = row c t) (c : Fin N) {U : Fin 2 → Matrix (Fin 2) (Fin 2) R}
    {U' : Fin 2 → Matrix (Fin 2) (Fin 2) R'} (hU : ∀ q, U' q = (U q).map f)
    (v : Finset (Fin (N * 2 + K)) → R) (S : Finset (Fin (N * 2 + K'))) :
    f (map c U v (S.map j)) = map c U' (fun T => f (v (T.map j))) S := by
  have hl : localSet c (S.map j) = localSet c S := by
    ext t
    simp [mem_localSet, ← hj]
  have hr : ∀ T, replaceSet c (S.map j) T = (replaceSet c S T).map j := fun T => by
    ext x
    simp only [mem_replaceSet, Finset.mem_map]
    constructor
    · rintro (⟨⟨y, hy, rfl⟩, hne⟩ | ⟨t, ht, rfl⟩)
      · exact ⟨y, Or.inl ⟨hy, fun t h => hne t (h ▸ (hj c t).symm)⟩, rfl⟩
      · exact ⟨row c t, Or.inr ⟨t, ht, rfl⟩, hj c t⟩
    · rintro ⟨y, (⟨hy, hne⟩ | ⟨t, ht, rfl⟩), rfl⟩
      · exact Or.inl ⟨⟨y, hy, rfl⟩, fun t h => hne t (j.injective ((hj c t).trans h))⟩
      · exact Or.inr ⟨t, ht, (hj c t).symm⟩
  simp only [map_apply, map_sum, map_mul, hl, hr]
  refine Finset.sum_congr rfl fun T _ => ?_
  congr 1
  simp [localEntry, hU, apply_ite f]

end PairMap

end Canon.LinkHomology.KhovanovRozansky
