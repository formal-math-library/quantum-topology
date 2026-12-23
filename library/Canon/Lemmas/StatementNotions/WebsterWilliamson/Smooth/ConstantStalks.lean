import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.StalkEigenvalues
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.StratumStalks
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.OpenConstant

/-!
# The weights of constant sheaves on closed substacks

The constant sheaf of rank one on a closed part of an open substack has the weights of its Frobenius
automorphism. The weights of a direct sum are those of the summands.

## Main results

* `WebsterWilliamson.HasStalkWeights.biproduct`
* `WebsterWilliamson.hasStalkWeights_extension_constant`
-/

open CategoryTheory Limits StatementNotions.WebsterWilliamson DerivedCategory

attribute [local instance] Abelian.hasFiniteBiproducts

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack

/-- An eigenvalue of a direct sum is an eigenvalue of a summand. -/
theorem exists_withEigenvalue_of_total {O K ι : Type} [CommRing O] [Field K] [Algebra O K]
    [Fintype ι] {α : K} {X : Endofunctor.Algebra (𝟭 (ModuleCat.{0} O))}
    {Y : ι → Endofunctor.Algebra (𝟭 (ModuleCat.{0} O))} (p : ∀ i, X ⟶ Y i)
    (q : ∀ i, (Y i).a ⟶ X.a) (h : ∑ i, (p i).f ≫ q i = 𝟙 X.a) (hα : withEigenvalue α X) :
    ∃ i, withEigenvalue α (Y i) := by
  obtain ⟨x, hx⟩ := hα.exists_hasEigenvector
  by_contra! h'
  have h₀ (i) : LinearMap.baseChange K (p i).f.hom x = 0 := by
    by_contra h₀
    refine h' i (Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.2 ?_, h₀⟩)
    rw [← map_smul, ← hx.apply_eq_smul, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
      ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]
    exact congr(LinearMap.baseChange K ($((p i).h)).hom x)
  have h₁ : LinearMap.baseChangeHom O K _ _ (𝟙 X.a : X.a ⟶ X.a).hom x = x := by simp
  rw [← h, ModuleCat.hom_sum, map_sum, LinearMap.sum_apply] at h₁
  refine hx.2 (h₁.symm.trans (Finset.sum_eq_zero fun i _ ↦ ?_))
  rw [ModuleCat.hom_comp, LinearMap.baseChangeHom_apply, LinearMap.baseChange_comp,
    LinearMap.comp_apply, h₀, map_zero]

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F]

section

variable {O : Type} [CommRing O] [IsDomain O] [CharZero O] {U : Set ℤ}

/-- The weights of a direct sum. -/
theorem HasStalkWeights.biproduct {r : ℕ} {V : Fin r → WeilSystem S F O}
    (h : ∀ i, HasStalkWeights (V i) U) : HasStalkWeights (⨁ V) U := by
  intro P n f hn α hα
  obtain ⟨i, hi⟩ := exists_withEigenvalue_of_total
    (fun i ↦ (frobeniusStalk f).map (biproduct.π V i))
    (fun i ↦ (stalkLimit P.toPoint).map (biproduct.ι V i)) (by
      refine Eq.trans ?_ ((stalkLimit P.toPoint).map_id (⨁ V))
      rw [← biproduct.total, Functor.map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ ((stalkLimit P.toPoint).map_comp _ _).symm) hα
  exact h i P n f hn α hi

variable (V : OpenPart S) {L : Plus (WeilSystem S F O)} {j : ℤ}
  (h : HasStalkWeights ((Plus.homologyFunctor _ j).obj L) U)

include h

/-- The weights of the stalks of an extension by zero. -/
theorem HasStalkWeights.extension : HasStalkWeights ((Plus.homologyFunctor _ j).obj
    (((Weil.restriction F V O).mapDerivedPlus ⋙ Weil.extension F O V false).obj L)) U := by
  intro P n f hn α hα
  by_cases hP : P.point ∈ V.1 F
  · obtain ⟨e⟩ := nonempty_systemStalk_extension_iso L j f hP
    exact h P n f hn α (((withEigenvalue α).prop_iff_of_iso ((mapEndomorphism lim).mapIso e)).1 hα)
  · exact absurd hα (not_withEigenvalue_frobeniusStalk f fun m ↦
      isZero_memberStalk_extension (.inl hP))

/-- The weights of the stalks of the restriction to a closed substack. -/
theorem HasStalkWeights.closedPart : HasStalkWeights ((Plus.homologyFunctor _ j).obj
    ((Weil.closedPart F O V false ⋙ (Weil.closedImage F O V).mapDerivedPlus).obj L)) U := by
  intro P n f hn α hα
  by_cases hP : P.point ∈ V.1 F
  · exact absurd hα (not_withEigenvalue_frobeniusStalk f fun m ↦
      isZero_memberStalk_closedPart (.inl hP))
  · obtain ⟨e⟩ := nonempty_systemStalk_closedPart_iso L j f hP
    exact h P n f hn α (((withEigenvalue α).prop_iff_of_iso ((mapEndomorphism lim).mapIso e)).1 hα)

end

variable {ℓ : ℕ} [Fact ℓ.Prime] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  [FiniteDimensional ℚ_[ℓ] E] {Z : Set (SemiInvariant S)} (hZ : Z.Finite) {u : (IntegerRing E)ˣ}
  {v : ℤ} (hu : IsWeilNumber (Nat.card k) v
    (algebraMap (IntegerRing E) (AlgebraicClosure (FractionRing (IntegerRing E))) u)) (d j : ℤ)

include hZ hu

/-- The weights of a constant sheaf of rank one on a closed part. -/
theorem hasStalkWeights_constant : HasStalkWeights ((Plus.homologyFunctor _ j).obj
    ((toSystem S F _).mapDerivedPlus.obj (((Plus.singleFunctor _ 0).obj
      (locallyConstantSheaf F (adicQuotients ℓ (IntegerRing E)) (scalarAut _ u) Z))⟦d⟧)))
    {v + d + j} := by
  let T := toSystem S F (IntegerRing E)
  induction Z, hZ using Set.Finite.induction_on with
  | empty =>
    have e := (T.mapDerivedPlus.commShiftIso d).app _ ≪≫ (shiftFunctor _ d).mapIso
      ((singlePlusIso T).app (locallyConstantSheaf F (adicQuotients ℓ (IntegerRing E))
        (scalarAut _ u) ∅) ≪≫ (Plus.singleFunctor _ 0).mapIso (toSystemConstantIso _))
    obtain rfl | hj := eq_or_ne j (-d)
    · obtain ⟨e⟩ := nonempty_homology_iso ⟨e⟩ rfl
      exact (Weil.hasStalkWeights_scalarAut hu (by simp)).of_iso e
    · exact hasStalkWeights_of_isZero (isZero_homology ⟨e⟩ hj) _
  | @insert c Z _ _ h =>
    obtain ⟨e⟩ := nonempty_closedPart_false_iso (F := F) (adicQuotients ℓ (IntegerRing E))
      (scalarAut _ u) Z c d
    obtain ⟨e'⟩ := nonempty_closedPart_toSystem_iso F (IntegerRing E) c.openPart false
    exact (h.closedPart c.openPart).of_iso ((Plus.homologyFunctor _ j).mapIso
      (T.mapDerivedPlus.mapIso e.symm ≪≫ e'.app _))

omit hZ hu in
/-- The weights of a sum of constant sheaves of rank one on closed parts. -/
theorem hasStalkWeights_sum {m : ℕ} {Z : Fin m → Set (SemiInvariant S)}
    (hZ : ∀ i, (Z i).Finite) {u : Fin m → (IntegerRing E)ˣ} {d : Fin m → ℤ}
    (hu : ∀ i, IsWeilNumber (Nat.card k) (v - d i)
      (algebraMap (IntegerRing E) (AlgebraicClosure (FractionRing (IntegerRing E))) (u i)))
    {K : Plus (Charts.WeilSheaf S F (IntegerRing E))} (e : Nonempty (K ≅ ⨁ fun i ↦
      ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ (IntegerRing E))
        (scalarAut _ (u i)) (Z i)))⟦d i⟧)) :
    HasStalkWeights
      ((Plus.homologyFunctor _ j).obj ((toSystem S F _).mapDerivedPlus.obj K)) {v + j} := by
  obtain ⟨e⟩ := e
  let H := (toSystem S F (IntegerRing E)).mapDerivedPlus ⋙ Plus.homologyFunctor _ j
  refine (HasStalkWeights.biproduct fun i ↦ ?_).of_iso (H.mapIso e ≪≫ H.mapBiproduct _)
  have h := hasStalkWeights_constant (F := F) (hZ i) (hu i) (d i) j
  rwa [sub_add_cancel] at h

/-- The weights of a constant sheaf of rank one on a closed part of an open part. -/
theorem hasStalkWeights_extension_constant (V : OpenPart S) :
    HasStalkWeights ((Plus.homologyFunctor _ j).obj ((toSystem S F _).mapDerivedPlus.obj
      ((extension F _ V false).obj (((Plus.singleFunctor _ 0).obj
        (locallyConstantSheaf F (adicQuotients ℓ (IntegerRing E)) (scalarAut _ u) Z))⟦d⟧))))
      {v + d + j} := by
  obtain ⟨e⟩ := nonempty_extension_toSystem_iso F (IntegerRing E) V false
  exact ((hasStalkWeights_constant hZ hu d j).extension V).of_iso
    ((Plus.homologyFunctor _ j).mapIso (e.app _))

end WebsterWilliamson
