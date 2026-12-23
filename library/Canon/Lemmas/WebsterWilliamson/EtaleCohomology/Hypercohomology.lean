import Canon.Lemmas.NumberTheory.PadicModules
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.PadicPowers
import Canon.Lemmas.StatementNotions.WebsterWilliamson.HypercohomologyExact
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.RankOneHypercohomology
import Canon.Lemmas.WebsterWilliamson.EtaleCohomology.ConstantSheaves
import Canon.Lemmas.WebsterWilliamson.EtaleCohomology.Systems
import Canon.Lemmas.WebsterWilliamson.Variety.Complexes

/-!
# Hypercohomology and étale cohomology

Let `X` be a separated scheme of finite type over a finite field, and `F` an algebraic closure of
the field. Without the action of the Weil group, the hypercohomology of an `ℓ`-adic Weil sheaf on
`X` is the `ℓ`-adic étale cohomology of the base change of `X` to `F`, with coefficients extended to
the algebraic closure of the `ℓ`-adic numbers.

## Main results

* `WebsterWilliamson.SmallSite.nonempty_hypercohomology_equiv`: for constructible sheaves of modules
  over the `ℓ`-adic integers.
* `WebsterWilliamson.SmallSite.nonempty_hypercohomology_rankOneSheaf_equiv`: for constant sheaves of
  rank one, with any coefficients.
-/

open CategoryTheory Limits Opposite AlgebraicGeometry Scheme DerivedCategory
  StatementNotions.WebsterWilliamson Supplements Supplements.WebsterWilliamson
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

/-- The powers of `ℓ` divide no class in the cohomology of an `ℓ`-adic system other than zero. -/
theorem AlgebraicGeometry.Scheme.EllAdicSystem.eq_zero_of_divisible {X : Scheme.{0}} {ℓ : ℕ}
    [Fact ℓ.Prime] (M : X.EllAdicSystem ℓ) (i : ℕ) (x : M.cohomology i)
    (h : ∀ n : ℕ, ∃ y, ℓ ^ n • y = x) : x = 0 := by
  refine Concrete.limit_ext (M.cohomologyDiagram i) _ _ fun n ↦ ?_
  obtain ⟨y, rfl⟩ := h (n.unop + 1)
  refine (map_nsmul (limit.π (M.cohomologyDiagram i) n).hom _ y).trans ?_
  exact (M.pow_succ_nsmul_etaleCohomology i n.unop _).trans (map_zero _).symm

namespace WebsterWilliamson

section

variable {ℓ : ℕ} [Fact ℓ.Prime]

theorem surjective_algebraMap_integerRing : Function.Surjective (algebraMap ℤ_[ℓ]
    (IntegerRing (⊥ : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])))) :=
  fun x ↦ exists_algebraMap_eq x

/-- The ring of integers of the smallest extension. -/
def integerRingEquiv :
    IntegerRing (⊥ : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) ≃+* ℤ_[ℓ] :=
  (RingEquiv.ofBijective (algebraMap ℤ_[ℓ] _)
    ⟨FaithfulSMul.algebraMap_injective _ _, surjective_algebraMap_integerRing⟩).symm

end

section

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

open WeilModule in
/-- The cohomology of the members of a constructible `ℓ`-adic sheaf is finite. -/
theorem Weil.finite_derivedSections {V : WeilSystem S F (IntegerRing E)}
    (hV : Weil.IsConstructible ℓ V.obj.a) (m : ℕ) (j : ℤ) :
    Finite ((derivedSections S F (IntegerRing E) j).obj
      ((WeilModule.member S F _ m).mapDerivedPlus.obj ((Plus.singleFunctor _ 0).obj V))) := by
  let _ := HasDerivedCategory.standard (Rep.{1} (IntegerRing E) (Multiplicative ℤ))
  have := hasExt_of_hasDerivedCategory (WeilModule S F (IntegerRing E))
  let T := WeilModule.member S F (IntegerRing E) m
  have h := Towers.forall_finite_shift_iff.2 (finite_shiftedHom
    (Adic.finite_ext_regular_of_nsmul (V := T.obj V) (m := m)
      (hom_ext (IsAdic.pow_smul_id (fun m ↦ (hV m).2.2) m)) ((isConstructible_iff.1 hV).1 (op m))))
  obtain ⟨ε, -⟩ := exists_shiftedHom_equiv (G := sections S F (IntegerRing E)) (j := j)
    (forget₂ (Rep.{1} (IntegerRing E) (Multiplicative ℤ)) (ModuleCat.{1} (IntegerRing E)))
    bijective_map_regularElement rfl
  exact @Finite.of_equiv _ _ (Towers.forall_finite_shift_iff.1 ((Towers.finiteTarget _).prop_of_iso
    (Plus.ι.mapIso ((singlePlusIso T).app V).symm) h) j) (ε _).toEquiv

end

namespace SmallSite

open QuotientStack Weil

variable {k : Type} [Field k] [Fintype k] {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom]
  [IsSeparated X.hom] [QuasiCompact X.hom] {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F]
  {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]

/-- Let `V` be a constructible `ℓ`-adic Weil sheaf on a variety, and `M` its restriction to the
étale site of the base change to the algebraic closure. The hypercohomology of `V` is the étale
cohomology of `M`, with extended coefficients. -/
theorem nonempty_hypercohomology_equiv {V : WeilSystem (schemeStack X) F
      (IntegerRing (⊥ : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])))}
    (hV : IsConstructible ℓ V.obj.a)
    (h : latticeComplex (schemeStack X) F ⊥ ((Plus.singleFunctor _ 0).obj V))
    {M : (baseChange X F).EllAdicSystem ℓ}
    (e : Functor.ofOpSequence M.π ≅ V.obj.a ⋙ etaleRestriction X F _) (j : ℕ) :
    Nonempty ((hypercohomology (schemeStack X) F ⊥ j).obj ((ofLattice _ F ⊥).obj ⟨_, h⟩)
      ≃ₗ[AlgebraicClosure ℚ_[ℓ]] AlgebraicClosure ℚ_[ℓ] ⊗[ℚ_[ℓ]] M.rationalCohomology j) := by
  obtain ⟨f⟩ := nonempty_derivedPushforward_equiv e j fun m ↦ finite_derivedSections hV m (j - 1)
  obtain ⟨g⟩ := PadicInt.nonempty_tensor_equiv (K := AlgebraicClosure ℚ_[ℓ])
    (M.eq_zero_of_divisible j) surjective_algebraMap_integerRing f
  let i := (Weil.hypercohomologyLatticeIso (schemeStack X) F ⊥ (j : ℤ)).app ⟨_, h⟩
  exact ⟨(Representation.equivOfIso i).toLinearEquiv ≪≫ₗ g⟩

variable (X F) {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- The hypercohomology of a constant sheaf of rank one on a variety is the `ℓ`-adic étale
cohomology of the base change to the algebraic closure. -/
theorem nonempty_hypercohomology_rankOneSheaf_equiv (u : (IntegerRing E)ˣ) (j : ℕ) :
    Nonempty ((hypercohomology (schemeStack X) F E j).obj (Weil.rankOneSheaf _ F u)
      ≃ₗ[AlgebraicClosure ℚ_[ℓ]] AlgebraicClosure ℚ_[ℓ] ⊗[ℚ_[ℓ]]
        ((baseChange X F).constantEllAdicSystem ℓ).rationalCohomology j) := by
  let O := IntegerRing (⊥ : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))
  obtain ⟨f, -⟩ := exists_hypercohomology_rankOneSheaf_equiv (S := schemeStack X) (F := F) u j
  obtain ⟨f', -⟩ := exists_hypercohomology_rankOneSheaf_equiv (S := schemeStack X) (F := F)
    (1 : Oˣ) j
  obtain ⟨e⟩ := nonempty_constantEllAdicSystem_iso X F (integerRingEquiv (ℓ := ℓ))
  obtain ⟨g⟩ := nonempty_hypercohomology_equiv (isConstructible_comp_constantSheaf _ F
    (finite_quotient_span_pow ℓ O) (fun m ↦ (surjective_quotients ℓ m.le_succ).1) fun m ↦
      (surjective_quotients ℓ m.le_succ).2) (latticeComplex_rankOne (schemeStack X) F (1 : Oˣ)) e j
  exact ⟨f ≪≫ₗ f'.symm ≪≫ₗ g⟩

end SmallSite

end WebsterWilliamson
