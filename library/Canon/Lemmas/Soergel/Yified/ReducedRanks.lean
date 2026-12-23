/-
Ranks of the pieces of reduced homology of links.
-/
import Canon.Lemmas.Soergel.EulerFinite
import Canon.Lemmas.Soergel.Yified.Lefschetz.Values

/-!
# Ranks of reduced homology for braid words with any closure

The homology at the base point of all the variables is, degree by degree, the sum of two pieces of
reduced homology, and the base point variable is injective on the triply graded homology.  Both
facts hold whatever the permutation of the word, so the pieces of reduced homology of any word
are finite-dimensional and finitely many in each quantum degree.

## Main results

* `Soergel.TwistedAction.nonempty_basepointPieceEquiv_prod`: the splitting in one degree.
* `Soergel.finrank_basepointPiece_sub_eq`: two ranks of reduced homology as a first difference.
* `Soergel.moduleFinite_reducedPiece`, `Soergel.finite_reducedPiece_support`: finiteness.
-/

noncomputable section

namespace Soergel

open BimoduleComplex

namespace TwistedAction

variable {k : Type} [CommRing k] {n : ℕ} {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)}

/-- In each degree the homology at the base point of all the variables is two pieces of the
homology of the others, for any permutation. -/
theorem nonempty_basepointPieceEquiv_prod (T : TwistedAction M σ) (r : Fin n) (a j b : ℤ) :
    Nonempty (↥(M.basepointPiece Finset.univ r a j b) ≃ₗ[k]
      ↥(M.basepointPiece (Finset.univ.erase r) r a j b) ×
        ↥(M.basepointPiece (Finset.univ.erase r) r (a + 2) (j - 1) b)) := by
  have hθ := M.sum_theta_eq_zero T.lact_eq_ract
  let h := hochschildSplit r hθ
  have hX : ∀ v, h (hochschildX M Finset.univ r v) =
      (hochschildX M (Finset.univ.erase r) r (h v).1,
        hochschildX M (Finset.univ.erase r) r (h v).2) :=
    hochschildSplit_hochschildEnd r hθ _
  let p := quotientProdEquiv h (map_range_eq_prod h hX)
  have hD : ∀ v, p (basepointD M Finset.univ r v) =
      (basepointD M (Finset.univ.erase r) r (p v).1,
        basepointD M (Finset.univ.erase r) r (p v).2) := fun v => by
    induction v using Submodule.Quotient.induction_on with
    | _ v =>
      have hv := hochschildSplit_hochschildEnd r hθ ⟨M.d, d_mem_biCentralizer M⟩ v
      exact Prod.ext (congrArg Submodule.Quotient.mk (congrArg Prod.fst hv))
        (congrArg Submodule.Quotient.mk (congrArg Prod.snd hv))
  let e : M.BasepointHomology Finset.univ r ≃ₗ[k]
      M.BasepointHomology (Finset.univ.erase r) r × M.BasepointHomology (Finset.univ.erase r) r :=
    quotientProdEquiv (restrictProdEquiv p (map_ker_eq_prod p hD))
      (map_restrictProdEquiv_submoduleOf p (map_ker_eq_prod p hD) (map_range_eq_prod p hD))
  have he : (M.basepointPiece Finset.univ r a j b).map e.toLinearMap =
      (M.basepointPiece (Finset.univ.erase r) r a j b).prod
        (M.basepointPiece (Finset.univ.erase r) r (a + 2) (j - 1) b) :=
    map_quotientProdEquiv_map_mkQ _ _ (map_restrictProdEquiv_submoduleOf p
      (map_ker_eq_prod p hD) (map_quotientProdEquiv_map_mkQ h _
        (map_hochschildSplit_hochschildPiece r hθ a j b)))
  exact ⟨((e.submoduleMap _).trans (LinearEquiv.ofEq _ _ he)).trans
    { toFun := fun v => (⟨v.1.1, v.2.1⟩, ⟨v.1.2, v.2.2⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun v => ⟨(v.1.1, v.2.1), v.1.2, v.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }⟩

end TwistedAction

/-- The piece at the base point of all the variables is a quotient of a piece of the triply graded
homology, so it is finite when that is. -/
theorem moduleFinite_basepointPiece_univ {k : Type} [Field k] [CharZero k] {n : ℕ}
    {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)} (T : TwistedAction M σ)
    (t : DiagonalTranslation M) (r : Fin n) (a j b : ℤ) [Module.Finite k (HHH M a j b)] :
    Module.Finite k ↥(M.basepointPiece Finset.univ r a j b) := by
  obtain ⟨e⟩ := nonempty_HHH_equiv_operatorPiece (M := M) a j b
  have := Module.Finite.equiv e
  let χ : OperatorHomology (M.hochschildDifferential Finset.univ) →ₗ[k]
      M.BasepointHomology Finset.univ r :=
    OperatorHomology.map (E := TwistedAction.basepointD M Finset.univ r)
      (LinearMap.range (TwistedAction.hochschildX M Finset.univ r)).mkQ rfl
  have hmap : (OperatorHomology.piece (M.hochschildDifferential Finset.univ)
      (M.hochschildPiece Finset.univ) a j b).map χ = M.basepointPiece Finset.univ r a j b :=
    map_operatorPiece_eq_basepointPiece_univ T t r a j b
  refine Module.Finite.iff_fg.2 ?_
  rw [← hmap]
  exact (Module.Finite.iff_fg.1 this).map χ

section Ranks

variable {k : Type} [Field k] [CharZero k] {n : ℕ} (w : List (Fin (n - 1) × Bool)) (r : Fin n)

omit [CharZero k] in
/-- The triply graded homology of a word is finite in every degree. -/
theorem moduleFinite_HHH_rouquierEH (a j b : ℤ) :
    Module.Finite k (HHH (rouquierEH k n w) a j b) := by
  have := (finite_tripleHomology_rouquierEH (K := k) w).1 ((n : ℤ) - j) (a + 2 * j) b
  exact Module.Finite.equiv (HHH.equivTripleHomology _ a j b).symm

/-- The pieces of reduced homology at a base point are finite-dimensional. -/
theorem moduleFinite_basepointPiece_erase (a j b : ℤ) :
    Module.Finite k ↥((rouquierEH k n w).basepointPiece (Finset.univ.erase r) r a j b) := by
  have := moduleFinite_HHH_rouquierEH (k := k) w a j b
  obtain ⟨t⟩ := nonempty_diagonalTranslation_rouquierEH k n w
  obtain ⟨e⟩ := (rouquierAction k n w).nonempty_basepointPieceEquiv_prod r a j b
  have := moduleFinite_basepointPiece_univ (rouquierAction k n w) t r a j b
  have := Module.Finite.equiv e
  exact Module.Finite.of_surjective
    (LinearMap.fst k ↥((rouquierEH k n w).basepointPiece (Finset.univ.erase r) r a j b)
      ↥((rouquierEH k n w).basepointPiece (Finset.univ.erase r) r (a + 2) (j - 1) b))
    LinearMap.fst_surjective

/-- **Two ranks of reduced homology are a first difference of the ranks of triply graded
homology**, whatever the permutation of the word. -/
theorem finrank_basepointPiece_sub_eq (a j b : ℤ) :
    (Module.finrank k (tripleHomology (rouquierEH k n w) ((n : ℤ) - j) (a + 2 * j) b) : ℤ) -
        Module.finrank k (tripleHomology (rouquierEH k n w) ((n : ℤ) - j) (a + 2 * j - 2) b) =
      (Module.finrank k ↥((rouquierEH k n w).basepointPiece (Finset.univ.erase r) r a j b) : ℤ) +
        Module.finrank k
          ↥((rouquierEH k n w).basepointPiece (Finset.univ.erase r) r (a + 2) (j - 1) b) := by
  have := moduleFinite_HHH_rouquierEH (k := k) w a j b
  have := moduleFinite_basepointPiece_erase (k := k) w r a j b
  have := moduleFinite_basepointPiece_erase (k := k) w r (a + 2) (j - 1) b
  obtain ⟨t⟩ := nonempty_diagonalTranslation_rouquierEH k n w
  obtain ⟨e⟩ := (rouquierAction k n w).nonempty_basepointPieceEquiv_prod r a j b
  have h := finrank_basepointPiece_univ_add (rouquierAction k n w) t r a j b
  rw [e.finrank_eq, Module.finrank_prod, (HHH.equivTripleHomology _ a j b).finrank_eq,
    (HHH.equivTripleHomology _ (a - 2) j b).finrank_eq,
    show a - 2 + 2 * j = a + 2 * j - 2 by ring] at h
  omega

/-- A piece of reduced homology that is not zero lies over a piece of triply graded homology
that is not zero. -/
theorem nontrivial_tripleHomology_of_basepointPiece_ne_bot {a j b : ℤ}
    (h : (rouquierEH k n w).basepointPiece (Finset.univ.erase r) r a j b ≠ ⊥) :
    Nontrivial (tripleHomology (rouquierEH k n w) ((n : ℤ) - j) (a + 2 * j) b) := by
  have := moduleFinite_basepointPiece_erase (k := k) w r a j b
  have hpos := Submodule.one_le_finrank_iff.2 h
  have hsub := finrank_basepointPiece_sub_eq (k := k) w r a j b
  exact Module.nontrivial_of_finrank_pos (R := k) (by omega)

/-- The parts of reduced homology in the normalisation of Dunfield, Gukov and Rasmussen are zero
or are one tridegree at the base point, over a triply graded piece that is not zero. -/
theorem exists_degrees_of_reducedPiece_ne_bot {a q t : ℤ}
    (h : reducedPiece k n w r a q t ≠ ⊥) :
    ∃ j b : ℤ, 2 * j - n + Multiplicative.toAdd
          (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w))) + 1 = a ∧
      j - b + Multiplicative.toAdd
          (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w))) = t ∧
      Nontrivial (tripleHomology (rouquierEH k n w) ((n : ℤ) - j) (q - n + 1) b) := by
  by_contra hc
  refine h (eq_bot_iff.2 (iSup_le fun a' => iSup_le fun j => iSup_le fun b => iSup_le fun h1 =>
    iSup_le fun h2 => iSup_le fun h3 => ?_))
  by_contra hne
  refine hc ⟨j, b, h1, h3, ?_⟩
  rw [show q - (n : ℤ) + 1 = a' + 2 * j by omega]
  exact nontrivial_tripleHomology_of_basepointPiece_ne_bot w r fun h0 => hne h0.le

/-- Every part of reduced homology is finite-dimensional. -/
theorem moduleFinite_reducedPiece (a q t : ℤ) :
    Module.Finite k ↥(reducedPiece k n w r a q t) := by
  by_cases h : reducedPiece k n w r a q t = ⊥
  · rw [h]
    infer_instance
  · obtain ⟨j, b, h1, h3, -⟩ := exists_degrees_of_reducedPiece_ne_bot w r h
    rw [reducedPiece_eq_basepointPiece r rfl (a' := q - 2 * j - n + 1) (j := j) (b := b) h1
      (by ring) h3]
    exact moduleFinite_basepointPiece_erase w r _ _ _

/-- In each quantum degree only finitely many parts of reduced homology are not zero. -/
theorem finite_reducedPiece_support (q : ℤ) :
    {x : ℤ × ℤ | reducedPiece k n w r x.1 q x.2 ≠ ⊥}.Finite := by
  refine (((finite_tripleHomology_rouquierEH (K := k) w).2.1 (q - n + 1)).image fun x =>
    ((2 * ((n : ℤ) - x.1) - n + Multiplicative.toAdd
        (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w))) + 1,
      (n : ℤ) - x.1 - x.2 + Multiplicative.toAdd
        (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w)))))).subset
    fun x hx => ?_
  obtain ⟨j, b, h1, h3, hn⟩ := exists_degrees_of_reducedPiece_ne_bot w r hx
  exact ⟨((n : ℤ) - j, b), hn, Prod.ext (by dsimp only; omega) (by dsimp only; omega)⟩

end Ranks

end Soergel
