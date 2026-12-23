import Canon.Lemmas.LanglandsStatement.Whittaker.InverseImageTransfer
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Fibres.RestrictFactor
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Fibres.Torsion
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.Proofs.DerivedInverseImage
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.BaseChange
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.ConstantModel
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.ExtendFunctor
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.InjectiveForms
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.TransferHom

/-!
# Inverse images of Spencer complexes

Let `S → C` be a smooth map of smooth algebras over a field of characteristic zero.  Let a
Lie–Rinehart algebra `L` over `S` and the derivations of `C` over `S` arise by extension of scalars
from Lie algebras `G` and `H`, and let `G × H` act on `C`.  The derived inverse image along `S → C`
of the Spencer complex of `L` with values in `E` corepresents the forms on `G × H` with values in
`E ⊗ K`.

## Main results

* `SatakeTheory.CoarseFunctor.Spencer.nonempty_inverseImage_formsModel_iso`
* `SatakeTheory.CoarseFunctor.Spencer.exists_inverseImage_iso`
-/

universe u

noncomputable section

open BalancedTensorProduct CategoryTheory ClassicalLanglands ComplexShape DerivedGeometry
open DerivedGeometry.SmoothCrystals
open MulOpposite (op)
open SatakeTheory.CoarseFunctor.Fibres SatakeTheory.CoarseFunctor.Joint
open SatakeTheory.CoarseFunctor.Point (FieldAction operatorAction)

namespace SatakeTheory.CoarseFunctor.Spencer

open PointModels CochainComplex in
/-- Derived inverse image of a K-projective complex is the tensor product with the transfer
module. -/
theorem nonempty_inverseImage_iso {k S C : Type u} [CommRing k] [CommRing S] [CommRing C]
    [Algebra k S] [Algebra k C] [Algebra S C] [IsScalarTower k S C]
    [∀ n, Module.Finite S (PrincipalParts k S n)] [∀ n, Module.Projective S (PrincipalParts k S n)]
    [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k S))]
    [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k C))]
    {F : DerivedCategory (ModuleCat.{u} (differentialOperators k S)) ⥤
      DerivedCategory (ModuleCat.{u} (differentialOperators k C))}
    (hF : IsDerivedInverseImage k S C F)
    (K : CochainComplex (ModuleCat.{u} (differentialOperators k S)) ℤ) [K.IsKProjective] :
    Nonempty (F.obj (DerivedCategory.Q.obj K) ≅ DerivedCategory.Q.obj
      (((leftTensor (differentialOperators k C) (differentialOperators k S)
        (transferOperators k S C)).mapHomologicalComplex (.up ℤ)).obj K)) := by
  obtain ⟨e⟩ := hF
  let R := SemifreeResolution.functor (differentialOperators k S)
  let π : R.obj K ⟶ K := (SemifreeResolution.augmentation (differentialOperators k S)).app K
  have : (R.obj K).IsKProjective := SemifreeResolution.isKProjective_complex K
  have : QuasiIso π := SemifreeResolution.quasiIso_augmentation_app _ K
  have := quasiIso_map_of_isKProjective (inverseImage k S C) π
  exact ⟨e.app K ≪≫ asIso (DerivedCategory.Q.map
    (((inverseImage k S C).mapHomologicalComplex (.up ℤ)).map π)) ≪≫ DerivedCategory.Q.mapIso
      ((NatIso.mapHomologicalComplex (inverseImageTransferIso k S C) (.up ℤ)).symm.app K)⟩

section Factor

variable {k S G H D : Type*} [CommRing k] [CommRing S] [Algebra k S] [LieRing G] [Module k G]
  [LieRing H] [Module k H] [LieRingModule H k] [LieRinehartRing k H] [LieRingModule (G × H) S]
  [Ring D]

/-- The action of the second factor of a product of Lie rings, which kills the functions. -/
def factorAction (ρ : ConstantAction k S (G × H) D) (hk : ∀ (y : H) (a : k), ⁅y, a⁆ = 0)
    (hS : ∀ (y : H) (s : S), ⁅((0, y) : G × H), s⁆ = 0) : FieldAction k H D where
  coeff := ρ.coeff.comp (algebraMap k S)
  field := ρ.field.comp (AddMonoidHom.inr G H)
  field_smul a y := by
    have h := ρ.field_smul a (0, y)
    rwa [Prod.smul_mk, smul_zero] at h
  field_lie x y := (congrArg ρ.field (Prod.ext (lie_zero _).symm rfl :
    ((0, ⁅x, y⁆) : G × H) = ⁅((0, x) : G × H), ((0, y) : G × H)⁆)).trans (ρ.field_lie _ _)
  field_mul_coeff y a := by
    refine (ρ.field_mul_coeff (0, y) (algebraMap k S a)).trans ?_
    rw [hS, hk, map_zero, map_zero]
    rfl

end Factor

section Transfer

variable {k S C G H E : Type u} [Field k] [CharZero k] [CommRing S] [Algebra k S]
  [Algebra.Smooth k S] [CommRing C] [Algebra k C] [Algebra S C] [IsScalarTower k S C]
  [Algebra.Smooth S C] [LieRing G] [Module k G] [LieRingModule G k] [LieRinehartRing k G]
  [LieRingModule G S] [IsFlatConnection k G S] [LieRing H] [Module k H] [FiniteDimensional k H]
  [LieRingModule H k] [LieRinehartRing k H] [LieRingModule (G × H) k] [LieRinehartRing k (G × H)]
  [LieRingModule (G × H) S] [IsFlatConnection k (G × H) S] [AddCommGroup E] [Module S E]
  [Module k E] [IsScalarTower k S E] [Module.Finite S E] [Module.Projective S E] [LieRingModule G E]
  [IsFlatConnection k G E] [IsEquivariantModule S G E] [LieRingModule (G × H) E]
  [IsFlatConnection k (G × H) E] [IsEquivariantModule S (G × H) E]

/-- **The tensor product with the transfer module** of a complex that corepresents forms. -/
theorem exists_quasiIso_transferOperators (hk : ∀ (y : H) (a : k), ⁅y, a⁆ = 0)
    (hk' : ∀ (x : G × H) (a : k), ⁅x, a⁆ = 0)
    (hHS : ∀ (y : H) (s : S), ⁅((0, y) : G × H), s⁆ = 0)
    {ρ : ConstantAction k S G (differentialOperators k S)}
    {ρ' : ConstantAction k S (G × H) (differentialOperators k C)}
    (hρ : ∀ s, ρ.coeff s = mulOperator s) (hρ' : ∀ s, ρ'.coeff s = mulOperator (algebraMap S C s))
    (hfield : ∀ x s, (ρ'.field x).1 (algebraMap S C s) = algebraMap S C ((ρ.field x.1).1 s))
    (hE : ∀ (x : G × H) (e : E), ⁅x.1, e⁆ = ⁅x, e⁆) {κ : H →ₗ[k] Derivation S C C}
    (hκ : IsBaseChange C κ) (hρκ : ∀ y, ρ'.field (0, y) = relativeOperator k S C (κ y))
    (X : FormsModel ρ E) (Z : FormsModel ρ' E) :
    ∃ u : Z.complex ⟶ ((leftTensor (differentialOperators k C) (differentialOperators k S)
      (transferOperators k S C)).mapHomologicalComplex _).obj X.complex, QuasiIso u := by
  have hkC (a : k) : (factorAction ρ' hk hHS).coeff a = algebraMap k _ a := by
    change ρ'.coeff (algebraMap k S a) = _
    rw [hρ', ← IsScalarTower.algebraMap_apply]
    exact (mulOperator (k := k)).commutes a
  have hH (y : H) : (factorAction ρ' hk hHS).field y = relativeOperator k S C (κ y) := hρκ y
  refine exists_quasiIso_leftTensor (ρH := factorAction ρ' hk hHS) (t := transferUnit k S C) hk
    (fun _ _ => hk' _ _) hHS hE (fun _ => rfl) (fun _ => rfl) ?_ ?_
    (fun I _ _ _ h => exists_diff_eq_of_injective hkC hκ hH I h)
    (fun I _ _ h => existsUnique_transferHom hκ hH I h) X Z
  · intro s
    refine Subtype.ext (LinearMap.ext fun r => ?_)
    rw [hρ, hρ']
    exact (map_mul (algebraMap S C) s r).symm
  · exact fun x => Subtype.ext (LinearMap.ext (hfield x))

/-- **Derived inverse image of a complex that corepresents forms** corepresents the forms on a
product. -/
theorem nonempty_inverseImage_formsModel_iso
    [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k S))]
    [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k C))]
    {F : DerivedCategory (ModuleCat.{u} (differentialOperators k S)) ⥤
      DerivedCategory (ModuleCat.{u} (differentialOperators k C))}
    (hF : IsDerivedInverseImage k S C F) (hk : ∀ (y : H) (a : k), ⁅y, a⁆ = 0)
    (hk' : ∀ (x : G × H) (a : k), ⁅x, a⁆ = 0)
    (hHS : ∀ (y : H) (s : S), ⁅((0, y) : G × H), s⁆ = 0)
    {ρ : ConstantAction k S G (differentialOperators k S)}
    {ρ' : ConstantAction k S (G × H) (differentialOperators k C)}
    (hρ : ∀ s, ρ.coeff s = mulOperator s) (hρ' : ∀ s, ρ'.coeff s = mulOperator (algebraMap S C s))
    (hfield : ∀ x s, (ρ'.field x).1 (algebraMap S C s) = algebraMap S C ((ρ.field x.1).1 s))
    (hE : ∀ (x : G × H) (e : E), ⁅x.1, e⁆ = ⁅x, e⁆) {κ : H →ₗ[k] Derivation S C C}
    (hκ : IsBaseChange C κ) (hρκ : ∀ y, ρ'.field (0, y) = relativeOperator k S C (κ y))
    (X : FormsModel ρ E) [∀ p, Projective (X.complex.X p)] (Z : FormsModel ρ' E) :
    Nonempty (F.obj (DerivedCategory.Q.obj (X.complex.extend embeddingDownNat)) ≅
      DerivedCategory.Q.obj (Z.complex.extend embeddingDownNat)) := by
  obtain ⟨e⟩ := nonempty_inverseImage_iso hF (X.complex.extend embeddingDownNat)
  obtain ⟨u, hu⟩ := exists_quasiIso_transferOperators hk hk' hHS hρ hρ' hfield hE hκ hρκ X Z
  have : QuasiIso (HomologicalComplex.extendMap u embeddingDownNat) :=
    (HomologicalComplex.quasiIso_extendMap_iff _ _).2 hu
  exact ⟨e ≪≫ DerivedCategory.Q.mapIso (mapExtendIso _ X.complex embeddingDownNat) ≪≫
    (asIso (DerivedCategory.Q.map (HomologicalComplex.extendMap u embeddingDownNat))).symm⟩

end Transfer

section Main

variable {k S C L E G H : Type u} [Field k] [CharZero k] [CommRing S] [Algebra k S]
  [Algebra.Smooth k S] [CommRing C] [Algebra k C] [Algebra S C] [IsScalarTower k S C]
  [Algebra.Smooth S C] [LieRing L] [LieAlgebra k L] [Module S L] [LieRingModule L S]
  [LieRinehartRing S L] [LieRinehartAlgebra k S L] [Module.Finite S L] [Module.Projective S L]
  [AddCommGroup E] [Module S E] [Module.Finite S E] [Module.Projective S E] [LieRingModule L E]
  [IsFlatConnection S L E] [Module k E] [IsScalarTower k S E] [LieRing G] [LieAlgebra k G]
  [Module.Finite k G] [LieRing H] [LieAlgebra k H] [Module.Finite k H] [LieRingModule (G × H) k]
  [LieRinehartRing k (G × H)] [LieRingModule (G × H) S] [IsFlatConnection k (G × H) S]
  [LieRingModule (G × H) E] [IsFlatConnection k (G × H) E] [IsEquivariantModule S (G × H) E]
  [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k S))]
  [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k C))]
  {F : DerivedCategory (ModuleCat.{u} (differentialOperators k S)) ⥤
    DerivedCategory (ModuleCat.{u} (differentialOperators k C))}

/-- **The derived inverse image of a Spencer complex** along a smooth map corepresents the forms on
the product of the constant Lie algebra with one of derivations over the base. -/
theorem exists_inverseImage_iso (hF : IsDerivedInverseImage k S C F)
    (hk : ∀ (x : G × H) (a : k), ⁅x, a⁆ = 0) {γ : G →ₗ⁅k⁆ L} (hγ : IsBaseChange S γ.toLinearMap)
    (hS : ∀ (x : G × H) (s : S), ⁅x, s⁆ = ⁅γ x.1, s⁆)
    (hE : ∀ (x : G × H) (e : E), ⁅x, e⁆ = ⁅γ x.1, e⁆)
    (ρ : ConstantAction k S (G × H) (differentialOperators k C))
    (hcoeff : ∀ s, ρ.coeff s = mulOperator (algebraMap S C s))
    (hfield : ∀ x s, (ρ.field x).1 (algebraMap S C s) = algebraMap S C ⁅x, s⁆)
    {κ : H →ₗ[k] Derivation S C C} (hκ : IsBaseChange C κ)
    (hρκ : ∀ y, ρ.field (0, y) = relativeOperator k S C (κ y)) :
    ∃ Z : FormsModel ρ E, (∀ p, Module.Finite (differentialOperators k C) (Z.complex.X p)) ∧
      (∀ p, Projective (Z.complex.X p)) ∧ (∃ r : ℕ, ∀ p, r < p → Limits.IsZero (Z.complex.X p)) ∧
      Nonempty (F.obj (DerivedCategory.Q.obj
        ((spencerComplex (operatorAction k S L) E).extend embeddingDownNat)) ≅
          DerivedCategory.Q.obj (Z.complex.extend embeddingDownNat)) := by
  let _ : LieRingModule G k := fstLieRingModule G H k
  let _ : LieRingModule G S := fstLieRingModule G H S
  let _ : LieRingModule G E := fstLieRingModule G H E
  let _ : LieRingModule H k := restrictRightModule G H k
  have : LieRinehartRing k H := lieRinehartRing_restrictRight hk
  have h₀ (x : G) (a : k) : ⁅x, a⁆ = 0 := hk (x, 0) a
  have : LieRinehartRing k G :=
    { lie_smul_eq_mul' := fun a b x => by rw [h₀, h₀, mul_zero]
      leibniz_mul_right' := fun x a b => by rw [h₀, h₀, h₀, smul_zero, zero_mul, add_zero]
      leibniz_smul_right' := fun x y a => by rw [h₀, zero_smul, add_zero, lie_smul] }
  have hflat (N : Type u) [AddCommGroup N] [Module k N] [LieRingModule (G × H) N]
      [IsFlatConnection k (G × H) N] :
      letI := fstLieRingModule G H N
      IsFlatConnection k G N :=
    letI := fstLieRingModule G H N
    { smul_lie := fun a x n => by
        have h := IsFlatConnection.smul_lie a ((x, 0) : G × H) n
        rwa [Prod.smul_mk, smul_zero] at h
      lie_smul := fun x a n => IsFlatConnection.lie_smul ((x, 0) : G × H) a n }
  have := hflat S
  have := hflat E
  have : IsEquivariantModule S G E :=
    ⟨fun x s e => IsEquivariantModule.lie_smul ((x, 0) : G × H) s e⟩
  let ρ₀ : ConstantAction k S G (differentialOperators k S) :=
    constantAction (operatorAction k S L) γ.map_lie fun x s => (hS (x, 0) s).symm
  let X : FormsModel ρ₀ E := constantModel (σ := operatorAction k S L) rfl (γ := γ.toLinearMap)
    (fun _ => rfl) (fun x e => (hE (x, 0) e).symm) hγ γ.map_lie
  have (p : ℕ) : Projective (X.complex.X p) :=
    inferInstanceAs (Projective ((spencerComplex (operatorAction k S L) E).X p))
  obtain ⟨Z, hZ, hZ', hr⟩ := exists_formsModel ρ E
  have hHS (y : H) (s : S) : ⁅((0, y) : G × H), s⁆ = 0 := by rw [hS, map_zero, zero_lie]
  have hE' (x : G × H) (e : E) : ⁅x.1, e⁆ = ⁅x, e⁆ := (hE (x.1, 0) e).trans (hE x e).symm
  have hfield' (x : G × H) (s : S) :
      (ρ.field x).1 (algebraMap S C s) = algebraMap S C ((ρ₀.field x.1).1 s) :=
    (hfield x s).trans (congrArg (algebraMap S C) (hS x s))
  exact ⟨Z, hZ, hZ', hr, nonempty_inverseImage_formsModel_iso (G := G) (H := H) hF
    (fun _ _ => hk _ _) hk hHS (fun _ => rfl) hcoeff hfield' hE' hκ hρκ X Z⟩

end Main

end SatakeTheory.CoarseFunctor.Spencer

end
