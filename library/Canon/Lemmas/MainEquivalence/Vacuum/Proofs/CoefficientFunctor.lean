import Canon.Lemmas.LanglandsStatement.Semipurity.CoordinateRegular
import Canon.Lemmas.MainEquivalence.Coefficients.CoordinateSubspace
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.Coefficient
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.EtaleDirectImage
import Canon.Lemmas.MainEquivalence.Coefficients.RestrictedFunctor
import Canon.Lemmas.MainEquivalence.Constants.KoszulValues

/-!
# Coefficients as Koszul complexes, naturally

On a smooth chart with weighted coordinates, the coefficient at the locus where the coordinates of
weight at most zero vanish is the Koszul complex of the operators of the coordinates, taken in a
suitable order. The comparison is natural in the modules on the chart.

## Main definition

* `SatakeTheory.CoarseFunctor.Joint.restrictedCoefficient`: coefficients of modules on the chart.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.exists_restrictedCoefficient_iso`: complexes of modules.
* `SatakeTheory.CoarseFunctor.Joint.exists_singleFunctor_comp_iso`: modules.
-/

noncomputable section

universe u

open CategoryTheory CochainComplex DerivedGeometry DerivedGeometry.SmoothCrystals
open SatakeTheory.MainEquivalence (koszulHomology)

/-- Indices with a property may be put last. -/
theorem Fin.exists_equiv_append {n : ℕ} (P : Fin n → Prop) [DecidablePred P] :
    ∃ (p : ℕ) (σ : Fin (p + (Finset.univ.filter P).card) ≃ Fin n),
      (∀ i, ¬P (σ (Fin.castAdd _ i))) ∧ ∀ i, P (σ (Fin.natAdd p i)) := by
  let e₁ := (Fintype.equivFin {i // ¬P i}).symm
  let e₂ := (Fintype.equivFinOfCardEq (Fintype.card_subtype P)).symm
  refine ⟨_, finSumFinEquiv.symm.trans ((Equiv.sumCongr e₁ e₂).trans
    ((Equiv.sumComm _ _).trans (Equiv.sumCompl P))), fun i => ?_, fun i => ?_⟩
  · simpa using (e₁ i).2
  · simpa using (e₂ i).2

namespace SatakeTheory.CoarseFunctor.Joint

/-- An isomorphism of composites, followed by a functor. -/
def compIsoOfIso {A B C D E : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    [Category* E] {P : A ⥤ B} {Q : B ⥤ C} {K : A ⥤ C} {R : C ⥤ D}
    (e : (P ⋙ Q) ⋙ R ≅ (𝟭 A ⋙ K) ⋙ R) (S : D ⥤ E) : P ⋙ Q ⋙ R ⋙ S ≅ K ⋙ R ⋙ S :=
  Functor.isoWhiskerRight e S

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {R A : Type u} [CommRing R] [Algebra k R] [Algebra.Smooth k R] [CommRing A] [Algebra k A]
  [Algebra.Smooth k A]

/-- The coefficient of complexes of modules on the chart: the restriction to a closed subscheme,
twisted and integrated. -/
abbrev restrictedCoefficient (g : R →ₐ[k] A) (ψ : A) :
    DerivedCategory (ModuleCat.{u} (differentialOperators k R)) ⥤
      DerivedCategory (ModuleCat.{u} (differentialOperators k k)) :=
  derivedPullback g ⋙ exponentialTwist ψ ⋙ directImage (Algebra.ofId k A)

variable {n : ℕ} {c : CoordinateSystem k R (Fin n)}
  (W : c.differentialFrame.WeightedCoordinates k) {g : R →ₐ[k] A} (hg : Function.Surjective g)
  (hker : RingHom.ker g.toRingHom = Ideal.span (W.coord '' {i | W.weight i ≤ 0})) {i j : ℤ}
  (hij : i + (Finset.univ.filter fun j => 0 < W.weight j).card = j)
include hg hker hij

/-- **The coefficient of complexes of modules** is the Koszul complex, naturally. -/
theorem exists_restrictedCoefficient_iso :
    ∃ (l : ℕ) (s : Fin l ≃ Fin n), Nonempty (DerivedCategory.Q ⋙
      restrictedCoefficient g (-∑ j, W.value j • g (W.coord j)) ⋙
        DerivedCategory.homologyFunctor _ j ⋙ forget₂ _ AddCommGrpCat ≅
      ModuleCat.operatorConeFunctor k (fun i j => W.commute_operator (s i) (s j)) ⋙
        HomologicalComplex.homologyFunctor _ _ i ⋙ forget₂ _ AddCommGrpCat) := by
  let _ := g.toRingHom.toAlgebra
  have : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq fun c => (g.commutes c).symm
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  obtain ⟨p, σ, hσ, hσ'⟩ := Fin.exists_equiv_append fun j => 0 < W.weight j
  let m := (Finset.univ.filter fun j => 0 < W.weight j).card
  let s : Fin (m + p) ≃ Fin n := (finCongr (add_comm m p)).trans σ
  have hker' : RingHom.ker g.toRingHom =
      Ideal.span (Set.range fun i => W.coord (σ (Fin.castAdd m i))) := by
    rw [hker]
    refine congrArg Ideal.span (Set.ext fun x => ⟨?_, ?_⟩)
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨i, rfl⟩ := σ.surjective i
      induction i using Fin.addCases with
      | left i => exact ⟨i, rfl⟩
      | right i => exact absurd (hσ' i) (not_lt.2 hi)
    · rintro ⟨i, rfl⟩
      exact ⟨_, not_lt.1 (hσ i), rfl⟩
  have hx := Semipurity.isSMulRegular_quotient_span
    (x := fun i => W.coord (σ (Fin.castAdd m i))) (fun i => c.deriv (σ (Fin.castAdd m i)))
    (fun i => (W.der_coord _ _).trans (if_pos rfl)) fun i j hij => (W.der_coord _ _).trans
      (if_neg fun h => hij (Fin.castAdd_injective _ _ (σ.injective h)))
  obtain ⟨c', hc'⟩ := c.exists_of_surjective (x := W.coord) W.der_coord σ hg hker'
  obtain ⟨e₁⟩ := isInverseImageAlong_derivedPullback g
  let ψ := -∑ j, W.value j • g (W.coord j)
  let F := CochainComplex.SemifreeResolution.functor (differentialOperators k R)
  let α := CochainComplex.SemifreeResolution.augmentation (differentialOperators k R)
  let τ : ModuleCat.{u} (differentialOperators k A) ⥤ ModuleCat.{u} (differentialOperators k A) :=
    ModuleCat.restrictScalars (expTwist (k := k) ψ).toRingEquiv.toRingHom
  let I := (inverseImage k R A).mapHomologicalComplex (ComplexShape.up ℤ)
  let T := τ.mapHomologicalComplex (ComplexShape.up ℤ)
  let e₂ : DerivedCategory.Q ⋙ exponentialTwist (k := k) ψ ≅ T ⋙ DerivedCategory.Q := by
    delta exponentialTwist
    exact Functor.mapDerivedCategoryFactors _
  obtain ⟨e₃⟩ := nonempty_pointImage_iso c' hij
  have hv (i j : Fin m) := (c'.differentialFrame.op_commute i j).map
    (expTwist (k := k) ψ).toRingEquiv.toRingHom
  obtain ⟨i₁⟩ : Nonempty (T ⋙ ModuleCat.operatorConeFunctor k c'.differentialFrame.op_commute ≅
      ModuleCat.operatorConeFunctor k hv) :=
    nonempty_restrictScalars_comp_scalarKoszul_iso (RingHom.ext fun a =>
      ((expTwist (k := k) ψ).commutes a).symm) _ _ _ _ fun i => rfl
  let K := ModuleCat.operatorConeFunctor k fun i j => W.commute_operator (s i) (s j)
  obtain ⟨φ, hφ⟩ := exists_operatorConeFunctor_inverseImage hg hker' hx (F := F)
    flat_semifreeResolution (w := fun i => W.operator (s i)) (fun _ _ => W.commute_operator _ _)
    (fun i => W.operator_of_nonpos (hσ i)) hv fun j r => (c.expTwist_op_apply W hσ' hc' j r).trans
      (congrArg (fun l => g ((W.operator (σ l)).1 r)) (Fin.ext (add_comm p j)))
  have hα (X) : QuasiIso ((Functor.whiskerRight α K).app X) :=
    have : QuasiIso (α.app X) := CochainComplex.SemifreeResolution.quasiIso_augmentation_app _ X
    ModuleCat.quasiIso_operatorConeFunctor_map k
      (fun i j => W.commute_operator (s i) (s j)) (α.app X)
  obtain ⟨i₂⟩ := nonempty_comp_homologyFunctor_iso φ hφ i
  obtain ⟨i₃⟩ := nonempty_comp_homologyFunctor_iso (Functor.whiskerRight α K) hα i
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u} (differentialOperators k k)) j
  exact ⟨_, s, ⟨Functor.isoWhiskerRight e₁ (exponentialTwist ψ ⋙ directImage (Algebra.ofId k A) ⋙
      H ⋙ forget₂ _ AddCommGrpCat.{u}) ≪≫ Functor.isoWhiskerLeft (F ⋙ I) (Functor.isoWhiskerRight e₂
        (directImage (Algebra.ofId k A) ⋙ H ⋙ forget₂ _ AddCommGrpCat) ≪≫
      Functor.isoWhiskerLeft T e₃ ≪≫ Functor.isoWhiskerRight i₁
        (HomologicalComplex.homologyFunctor _ _ i ⋙ forget₂ _ AddCommGrpCat)) ≪≫
    compIsoOfIso (i₂.symm ≪≫ i₃) (forget₂ _ AddCommGrpCat)⟩⟩

/-- **The coefficient of modules** is the Koszul complex, naturally. -/
theorem exists_singleFunctor_comp_iso :
    ∃ (l : ℕ) (s : Fin l ≃ Fin n), Nonempty (DerivedCategory.singleFunctor _ 0 ⋙
      restrictedCoefficient g (-∑ j, W.value j • g (W.coord j)) ⋙
        DerivedCategory.homologyFunctor _ j ⋙ forget₂ _ AddCommGrpCat ≅
      koszulHomology k (fun i j => W.commute_operator (s i) (s j)) i) := by
  obtain ⟨l, s, ⟨e⟩⟩ := exists_restrictedCoefficient_iso W hg hker hij
  obtain ⟨e'⟩ := ModuleCat.nonempty_single_comp_operatorConeFunctor_iso k
    fun i j => W.commute_operator (s i) (s j)
  exact ⟨l, s, ⟨Functor.isoWhiskerRight (DerivedCategory.singleFunctorIsoCompQ _ 0)
      (restrictedCoefficient g _ ⋙ DerivedCategory.homologyFunctor _ j ⋙ forget₂ _ AddCommGrpCat) ≪≫
    Functor.isoWhiskerLeft (HomologicalComplex.single _ _ 0) e ≪≫ Functor.isoWhiskerRight e'
      (HomologicalComplex.homologyFunctor _ _ i ⋙ forget₂ _ AddCommGrpCat)⟩⟩

end SatakeTheory.CoarseFunctor.Joint

end
