import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.ComparedWeights
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.WeilNumbers
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Torus.Hypercohomology
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.RankOneHypercohomology

/-!
# Cohomology of one weight

The hypercohomology of the constant sheaf consists of the maps from the regular sheaf, and the
weights are the same. If the Frobenius automorphism acts on the extensions of the regular sheaf in
some degree by a power of `q`, then there is only one weight in this degree.

## Main results

* `WebsterWilliamson.nonempty_weightCohomology_equiv`: the part of some weight of the
  hypercohomology of the constant sheaf.
* `WebsterWilliamson.nonempty_weightCohomology_equiv_ext`: the only weight.
* `WebsterWilliamson.subsingleton_weightCohomology_of_ext`: the other weights.
-/

open CategoryTheory Abelian TensorProduct

universe w

noncomputable section

namespace StatementNotions.WebsterWilliamson.Edge

variable {K : Type} {V : Type*} [Field K] [AddCommGroup V] [Module K V] {φ : Module.End K V} {c : K}
  (h : ∀ x, φ x = c • x) {P : K → Prop}

include h

/-- The sum of the generalised eigenspaces of a multiplication, if it contains the eigenspace of
the factor. -/
theorem iSup_maxGenEigenspace_smul_eq_top (hc : P c) :
    ⨆ (α : K) (_ : P α), φ.maxGenEigenspace α = ⊤ :=
  eq_top_iff.2 fun x _ ↦ Submodule.mem_iSup_of_mem c (Submodule.mem_iSup_of_mem hc
    ((Module.End.mem_maxGenEigenspace _ _ _).2 ⟨1, by simp [h]⟩))

/-- The sum of the generalised eigenspaces of a multiplication, if it does not contain that
of the factor. -/
theorem iSup_maxGenEigenspace_smul_eq_bot (hc : ¬ P c) :
    ⨆ (α : K) (_ : P α), φ.maxGenEigenspace α = ⊥ :=
  iSup₂_eq_bot.2 fun α hα ↦ maxGenEigenspace_eq_bot (p := .X - .C c) (fun x ↦ by simp [h])
    (by simpa [sub_eq_zero] using fun e : α = c ↦ hc (e ▸ hα))

end StatementNotions.WebsterWilliamson.Edge

namespace WebsterWilliamson

open Charts QuotientStack StatementNotions.WebsterWilliamson Edge

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  {ℓ : ℕ} [Fact ℓ.Prime]

/-- The weights of the powers of `q`. -/
theorem isWeilNumber_zpow_iff (K : Type) [Field K] [CharZero K] {b v : ℤ} :
    IsWeilNumber (Nat.card k) v ((Nat.card k : K) ^ (-b)) ↔ v = -2 * b := by
  rw [← degreeScalar_two_mul, isWeilNumber_degreeScalar_iff Finite.one_lt_card,
    and_iff_right (even_two_mul _), mul_neg, neg_mul]

section Maps

variable [Algebra.IsAlgebraic k F] (K : Type) [Field K] [Algebra ℤ_[ℓ] K] [NeZero (ℓ : k)]
  [HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  {X : WeilSheaf S F ℤ_[ℓ]} {n : ℕ} {b : ℤ}

/-- The Frobenius automorphism on the hypercohomology of a sheaf, if it acts on the extensions by a
power of `q`. -/
theorem cohomologyFrobenius_eq_smul
    (h : ∀ x : Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (regularSheaf S F ℓ) X n,
      (Ext.mk₀ (regularEnd F ℓ S)).comp x (zero_add n) = (twistUnit k ℓ b : ℤ_[ℓ]) • x)
    (x : RegularCohomology K ((DerivedCategory.Plus.singleFunctor _ 0).obj X) n) :
    cohomologyFrobenius K _ n x = (Nat.card k : K) ^ (-b) • x := by
  rw [← algebraMap_twistUnit (k := k) (ℓ := ℓ), frobenius_eq_map]
  exact map_eq_smul_of_ext K h x

end Maps

variable [IsAlgClosure k F] [NeZero (ℓ : k)] [S.IsAlgebraic]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

variable (S F E) in
/-- The part of some weight of the hypercohomology of the constant sheaf consists of maps from the
regular sheaf. -/
theorem nonempty_weightCohomology_equiv (j v : ℤ) : Nonempty
    ((Weil.RationalComplex.weightCohomology S F E j v).obj (Weil.rankOneSheaf S F 1) ≃ₗ[
      AlgebraicClosure ℚ_[ℓ]] regularPart (AlgebraicClosure ℚ_[ℓ])
        ((DerivedCategory.Plus.singleFunctor _ 0).obj (constantSheaf (S := S) F ℓ ∅ 0)) j v) := by
  obtain ⟨e, he⟩ := exists_hypercohomology_rankOneSheaf_equiv (S := S) (F := F) (E := E) 1 j
  exact ⟨e.ofSubmodules _ _ (map_iSup_maxGenEigenspace e
    (LinearMap.ext fun x ↦ (he x).trans (by rw [Units.val_one, map_one, one_smul]; rfl))
      (IsWeilNumber (Nat.card k) v))⟩

section Ext

variable [HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))] {n : ℕ} {b v : ℤ}
  (h : ∀ x : Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (regularSheaf S F ℓ)
    (constantSheaf F ℓ ∅ 0) n,
      (Ext.mk₀ (regularEnd F ℓ S)).comp x (zero_add n) = (twistUnit k ℓ b : ℤ_[ℓ]) • x)

include h

variable (E) in
/-- If the Frobenius automorphism acts by a power of `q`, then the hypercohomology of the constant
sheaf has the weight of this power. -/
theorem nonempty_weightCohomology_equiv_ext (hv : v = -2 * b) : Nonempty
    ((Weil.RationalComplex.weightCohomology S F E n v).obj (Weil.rankOneSheaf S F 1) ≃ₗ[
      AlgebraicClosure ℚ_[ℓ]] AlgebraicClosure ℚ_[ℓ] ⊗[ℤ_[ℓ]]
        Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (regularSheaf S F ℓ)
          (constantSheaf F ℓ ∅ 0) n) := by
  obtain ⟨e⟩ := nonempty_weightCohomology_equiv S F E n v
  rw [regularPart, iSup_maxGenEigenspace_smul_eq_top (cohomologyFrobenius_eq_smul _ h)
    ((isWeilNumber_zpow_iff _).2 hv)] at e
  exact ⟨e.trans (Submodule.topEquiv.trans
    ((Ext.homLinearEquiv (R := ℤ_[ℓ])).symm.baseChange ℤ_[ℓ] _ _ _))⟩

/-- If the Frobenius automorphism acts by a power of `q`, then the hypercohomology of the constant
sheaf has no other weight. -/
theorem subsingleton_weightCohomology_of_ext (hv : v ≠ -2 * b) : Subsingleton
    ((Weil.RationalComplex.weightCohomology S F E n v).obj (Weil.rankOneSheaf S F 1)) := by
  obtain ⟨e⟩ := nonempty_weightCohomology_equiv S F E n v
  rw [regularPart, iSup_maxGenEigenspace_smul_eq_bot (cohomologyFrobenius_eq_smul _ h)
    (mt (isWeilNumber_zpow_iff _).1 hv)] at e
  exact e.subsingleton

end Ext

end WebsterWilliamson
