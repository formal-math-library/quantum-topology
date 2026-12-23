import Canon.Lemmas.MainEquivalence.HighestParts.Proofs.TupleCrystals
import Canon.Lemmas.SatakeTheory.Existence.Scalars.FibreScalars
import Canon.Lemmas.SatakeTheory.Unique.Scalars.TupleScalars

/-!
# Scalars on representations at several labels

A map from the categories of representations to a family of sheaves that keeps the values of the
operations and is pullback on the crystals on tuples keeps multiplication by scalars on the
representations at a Hecke colour with several labels: a scalar of the structure sheaf of the tuples
multiplies the tensor product with it.

## Main results

* `SatakeTheory.MainEquivalence.exists_baseScalar`: scalars at a base colour multiply tensor products.
* `SatakeTheory.MainEquivalence.map_fromSpreadSheaves_sectionScalar`: scalars are kept.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsStatement SSet MainEquivalence
open LanglandsTheory.RanTuples (Labels)
open LanglandsStatement.FactorisationOperad (toFinPtd)
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- **A scalar at a base colour** beside a Hecke colour multiplies the base colour and the tensor
product. -/
theorem exists_baseScalar {k : Type u} [CommRing k] {V : SSet.{u + 1}}
    {ω : V ⟶ nerve FactorisationOperation.{u + 1}} {β : V ⟶ DGAlgebra k} {n : ℕ}
    {x y₀ y₁ y₂ : ((truncation 2).obj
      (correspondenceFamily (π := toFinPtd) ω β (moduleFamilyProj k))).HomotopyCategory}
    {φ₀ : x ⟶ y₀} {φ₁ : x ⟶ y₁} {φ₂ : x ⟶ y₂}
    (h₀ : (indexFunctor (correspondenceFamily.proj (π := toFinPtd) ω β
      (moduleFamilyProj k))).IsHomLift (positionMap (ModuleFibre.baseBesideHecke n) (0 : Fin 2)) φ₀)
    (h₁ : (indexFunctor (correspondenceFamily.proj (π := toFinPtd) ω β
      (moduleFamilyProj k))).IsHomLift (positionMap (ModuleFibre.baseBesideHecke n) (1 : Fin 2)) φ₁)
    (h₂ : (indexFunctor (correspondenceFamily.proj (π := toFinPtd) ω β
      (moduleFamilyProj k))).IsHomLift (ModuleFibre.tensorBase n) φ₂) (c : k) :
    ∃ e : x ⟶ x, e ≫ φ₀ = φ₀ ≫ scalarMap _ (fun _ => c) ∧ e ≫ φ₁ = φ₁ ∧
      e ≫ φ₂ = φ₂ ≫ scalarMap _ fun _ => c := by
  let s : ℕ → k := fun i => if i = 0 then c else 1
  let Y := ModuleFibre.baseBesideHecke.{u + 1} n
  refine ⟨scalarMap x fun i => s i,
    scalarMap_comp_of_isHomLift (positionMap Y (0 : Fin 2)) φ₀ (s := s) (t := fun _ => c) fun j =>
      (pushScalars_two _ s j).trans ((congrArg₂ (· * ·) (if_pos (positionIndex_self (0 : Fin 2) 0))
        (if_neg fun h => absurd (eq_of_positionIndex (b := (0 : Fin 2)) (a := 1) (c := 0) h)
          (by decide))).trans (mul_one c)),
    (scalarMap_comp_of_isHomLift (positionMap Y (1 : Fin 2)) φ₁ (s := s) (t := fun _ => 1) fun j =>
      (pushScalars_two _ s j).trans ((congrArg₂ (· * ·) (if_neg fun h => absurd
        (eq_of_positionIndex (b := (1 : Fin 2)) (a := 0) (c := 0) h) (by decide))
          (if_pos (positionIndex_self (1 : Fin 2) 0))).trans (mul_one _))).trans
      ((congrArg (φ₁ ≫ ·) (scalarMap_one _)).trans (Category.comp_id _)),
    scalarMap_comp_of_isHomLift (ModuleFibre.tensorBase n) φ₂ (s := s) (t := fun _ => c) fun j =>
      (pushScalars_two _ s j).trans
        ((congrArg₂ (· * ·) (if_pos rfl) (if_pos rfl)).trans (mul_one c))⟩

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {V : SSet.{u + 1}} {ω : V ⟶ nerve FactorisationOperation.{u + 1}}
  {a : V ⟶ animatedAlgebras k} (g : V ⟶ (operationTuples X).left)
  (hω : g ≫ operationTuples.toOperation X = ω) (ha : g ≫ operationTuples.toAlgebras X = a)
  {Φ : representationFamily X W ⟶ sheafFamily ω a} {n : ℕ}

/-- Pullback of crystals on tuples keeps scalars. -/
theorem map_sectionScalar_of_crystalObjects
    {F : (QCoh (tuplesDeRham X (Labels.{u} n)) : SSet.{u + 1}) ⟶ sheafFamily ω a}
    (hF : F = crystalObjects X n false ≫ sheafFamily.pullback g hω ha)
    (M : (QCoh (tuplesDeRham X (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌) (c : k) :
    (mapHomotopyCategory ((truncation 2).map F)).map (sectionScalar (HomotopyCategory.mk M) c) =
      scalarMap _ fun _ => c := by
  subst hF
  exact map_comp_pullback_scalarMap (f := crystalObjects X n false) rfl
    (map_ofSections_sectionScalar _ _ _ _ _ _ _ c)

/-- **Maps that are pullback on the crystals on tuples keep scalars** on representations at several
labels. -/
theorem map_fromSpreadSheaves_sectionScalar
    (hq : HasTuples (indexFunctor (sheafFamily.proj ω a)))
    (hΦ : Φ ≫ sheafFamily.proj ω a = representationFamily.proj X W)
    (hk : ∀ ⦃R S : FactorisationOperad.{u + 1}⦄ (f : R ⟶ S) x, KeepsAt
      (indexFunctor (representationFamily.proj X W)) (indexFunctor (sheafFamily.proj ω a))
      (mapHomotopyCategory ((truncation 2).map Φ)) f x)
    (h : representationPullback X W ≫ Φ = (tupleSheaves X).ι ≫ sheafFamily.pullback g hω ha)
    (N : (QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌) (c : k) :
    (mapHomotopyCategory ((truncation 2).map ((fromSpreadSheaves X W n ≫ (fibre _ _).ι) ≫ Φ))).map
        (sectionScalar (HomotopyCategory.mk N) c) = scalarMap _ fun _ => c := by
  obtain ⟨M, hM⟩ := exists_sheafClass_eq (1 : SheafClasses (tuplesDeRham X (Labels.{u} n)))
  obtain ⟨x, φ₀, φ₁, φ₂, h₀, h₁, h₂⟩ := exists_baseTensor (M := M) (V := N) (N := N) (by
    rw [hM, map_one, one_mul])
  let T := mapHomotopyCategory ((truncation 2).map Φ)
  obtain ⟨e, e₀, e₁, e₂⟩ := exists_baseScalar h₀.toIsHomLift h₁.toIsHomLift h₂.toIsHomLift c
  obtain ⟨e', e₀', e₁', e₂'⟩ := exists_baseScalar (hk _ _ _ h₀).toIsHomLift
    (hk _ _ _ h₁).toIsHomLift (hk _ _ _ h₂).toIsHomLift c
  -- the scalar at the structure sheaf of the tuples is kept
  let F := crystalColour X W n ≫ (fibre (representationFamily.proj X W) _).ι
  have hF : F = crystalTuples X n ≫ representationPullback X W := crystalColour_ι X W n
  have hM₁ : (mapHomotopyCategory ((truncation 2).map F)).map
      (sectionScalar (HomotopyCategory.mk M) c) = scalarMap _ fun _ => c :=
    map_sectionScalar_of_crystalObjects (representationPoints X W).hom rfl rfl
      (hF.trans ((Category.assoc _ _ _).symm.trans (crystalTuples_ι X n =≫ _))) M c
  have hM₂ : (mapHomotopyCategory ((truncation 2).map (F ≫ Φ))).map
      (sectionScalar (HomotopyCategory.mk M) c) = scalarMap _ fun _ => c :=
    map_sectionScalar_of_crystalObjects g hω ha ((hF =≫ Φ).trans ((Category.assoc _ _ _).trans
      ((crystalTuples X n ≫= h).trans ((Category.assoc _ _ _).symm.trans
        (crystalTuples_ι X n =≫ _))))) M c
  have hM' : T.map (scalarMap (representationObject ((crystalColour X W n).app _ M)) fun _ => c) =
      scalarMap _ fun _ => c :=
    (congrArg T.map hM₁).symm.trans ((mapHomotopyCategory_comp_map F Φ _).symm.trans hM₂)
  -- so is the scalar at the first of two colours, and the one of the tensor product
  have key : T.map e = e' := hq.hom_ext_pair (Y := ModuleFibre.baseBesideHecke n)
    (b₀ := (0 : Fin 2)) (b₁ := (1 : Fin 2)) (Fin.forall_fin_two.2 ⟨Or.inl rfl, Or.inr rfl⟩)
      (show (0 : Fin 2) ≠ 1 by decide) (hk _ _ _ h₀) (hk _ _ _ h₁)
        ((T.map_comp _ _).symm.trans ((congrArg T.map e₀).trans ((T.map_comp _ _).trans
          ((congrArg (T.map φ₀ ≫ ·) hM').trans e₀'.symm))))
        ((T.map_comp _ _).symm.trans ((congrArg T.map e₁).trans e₁'.symm))
  have hN : (indexFunctor (representationFamily.proj X W)).obj
      (representationObject ((fromSpreadSheaves X W n).app _ N)) = oneColour n true :=
    (congrArg nerveEquiv ((vertex_mem_fibre_iff _ _ _).1
      ((fromSpreadSheaves X W n).app _ N).2)).trans (Equiv.apply_symm_apply _ _)
  have hT : T ⋙ indexFunctor (sheafFamily.proj ω a) =
      indexFunctor (representationFamily.proj X W) :=
    (mapHomotopyCategory_comp_indexFunctor _ _).trans (congrArg indexFunctor hΦ)
  have hN' : (T ⋙ indexFunctor (sheafFamily.proj ω a)).obj
      (representationObject ((fromSpreadSheaves X W n).app _ N)) = oneColour n true := hT ▸ hN
  refine (mapHomotopyCategory_comp_map (fromSpreadSheaves X W n ≫ (fibre _ _).ι) Φ _).trans
    ((congrArg T.map (map_ofSections_sectionScalar _ _ _ _ _
      (colourPoints.toDgPoints_algebra X W n) _ c)).trans ?_)
  exact eq_of_fac (g := 𝟙 _) (hk _ _ _ h₂)
    (LanglandsTheory.Hecke.isHomLift_map hT (isHomLift_id_scalarMap hN _))
    (isHomLift_id_scalarMap hN' _)
    ((T.map_comp _ _).symm.trans ((congrArg T.map e₂.symm).trans ((T.map_comp _ _).trans
      ((congrArg (· ≫ T.map φ₂) key).trans e₂'))))

end SatakeTheory.MainEquivalence

end
