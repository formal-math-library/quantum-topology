import Canon.Lemmas.LanglandsTheory.Tori.Proofs.LocalSystemsProduct
import Canon.Lemmas.MainEquivalence.LeviWeights.Proofs.TwistClasses
import Canon.Lemmas.SatakeTheory.Tori.Proofs.InducedClasses

/-!
# Local systems translated by a central subgroup

Let `K` be a central subgroup of an affine group `G` and `G ⟶ T` a homomorphism to a commutative
group.  If a local system of `G` is trivial in `T`, its translate by a local system of `K` has the
image of the latter in `T`.

## Main results

* `SatakeTheory.MainEquivalence.isInducedClassifyingMap_lift`: maps to products of classifying stacks.
* `SatakeTheory.MainEquivalence.areNaturallyEquivalentOver_localSystems_prod`: local systems with
  values in a product agree when their two parts do.
* `SatakeTheory.MainEquivalence.areNaturallyEquivalentOver_central`: translates.
-/

noncomputable section

universe u

open CategoryTheory Limits SSet AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement LanglandsSpectral LanglandsTheory SatakeTheory.Tori TensorProduct
open InfinityCat (AreNaturallyEquivalentOver)

namespace SatakeTheory.MainEquivalence

section Induced

variable {k : Type u} [Field k] {H C B T : Type u} [CommRing H] [HopfAlgebra k H] [CommRing C]
  [HopfAlgebra k C] [CommRing B] [HopfAlgebra k B] [CommRing T] [HopfAlgebra k T]
  {Z BC BT : Prestack k} {η : classifyingPoints k H ⟶ Z.obj} {ηC : classifyingPoints k C ⟶ BC.obj}
  {ηT : classifyingPoints k T ⟶ BT.obj}

/-- Maps to two classifying stacks induced by the parts of a homomorphism to the product are
induced by it. -/
theorem isInducedClassifyingMap_lift {ρ : C ⊗[k] T →ₐc[k] H} {f : Z ⟶ BC} {g : Z ⟶ BT}
    (hf : IsInducedClassifyingMap (ρ.comp (FDComod.includeLeftBialgHom k C T)) η ηC f)
    (hg : IsInducedClassifyingMap (ρ.comp (FDComod.includeRightBialgHom k C T)) η ηT g) :
    IsInducedClassifyingMap ρ η (productClassifyingMap ηC ηT) (prod.lift f g) := by
  refine InfinityCat.areNaturallyEquivalentOver_pairs BC.property BT.property ?_ ?_
  · refine (congrArg₂ (AreNaturallyEquivalentOver _) ?_ ?_).mpr hf
    · exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))
    · exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))
  · refine (congrArg₂ (AreNaturallyEquivalentOver _) ?_ ?_).mpr hg
    · exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))
    · exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))

/-- A homomorphism `G ⟶ T` respects products with a central subgroup whose image is central. -/
theorem mulCentral_comp {i : B →ₐc[k] C} {ψ : T →ₐc[k] B}
    (hc : ∀ (R : CommAlgCat.{u} k) (z : HopfAlgebra.Points k C R) (g : HopfAlgebra.Points k B R),
      Commute (pointsPrecomp i R z) g)
    (hT : ∀ (R : CommAlgCat.{u} k) (z : HopfAlgebra.Points k C R) (g : HopfAlgebra.Points k T R),
      Commute (pointsPrecomp (i.comp ψ) R z) g) :
    (mulCentral hc).comp ψ =
      (Bialgebra.TensorProduct.map (BialgHom.id k C) ψ).comp (mulCentral hT) := by
  refine BialgHom.ext fun t ↦ ?_
  change mulCentral hc (ψ t) = Bialgebra.TensorProduct.map (BialgHom.id k C) ψ (mulCentral hT t)
  rw [mulCentral_apply, mulCentral_apply, ← CoalgHomClass.map_comp_comul_apply ψ t]
  induction CoalgebraStruct.comul (R := k) t with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => rfl

/-- The product of a central homomorphism with the trivial one is the homomorphism. -/
theorem includeLeftBialgHom_comp {ζ : T →ₐc[k] C}
    (hT : ∀ (R : CommAlgCat.{u} k) (z : HopfAlgebra.Points k C R) (g : HopfAlgebra.Points k T R),
      Commute (pointsPrecomp ζ R z) g) :
    (FDComod.includeLeftBialgHom k C B).comp ζ =
      (Bialgebra.TensorProduct.map (BialgHom.id k C)
        ((Bialgebra.unitBialgHom k B).comp (Bialgebra.counitBialgHom k T))).comp
          (mulCentral hT) := by
  refine BialgHom.ext fun t ↦ ?_
  have h (x : T ⊗[k] T) : Bialgebra.TensorProduct.map (BialgHom.id k C)
      ((Bialgebra.unitBialgHom k B).comp (Bialgebra.counitBialgHom k T))
        ((ζ : T →ₗ[k] C).rTensor T x) = TensorProduct.map (ζ : T →ₗ[k] C) (Algebra.linearMap k B)
          ((Coalgebra.counit (R := k) (A := T)).lTensor T x) := by
    induction x with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => rfl
  refine Eq.trans ?_ ((h _).symm.trans (congrArg _ (mulCentral_apply hT t)).symm)
  rw [Coalgebra.lTensor_counit_comul, TensorProduct.map_tmul, Algebra.linearMap_apply, map_one]
  rfl

end Induced

variable {k : Type u} [Field k] [CharZero k] {B C T : Type u} [CommRing B] [HopfAlgebra k B]
  [CommRing C] [HopfAlgebra k C] [CommRing T] [HopfAlgebra k T] {ψ : T →ₐc[k] B} {i : B →ₐc[k] C}
  {BB BC BT : Prestack k} {ηB : classifyingPoints k B ⟶ BB.obj}
  {ηC : classifyingPoints k C ⟶ BC.obj} {ηT : classifyingPoints k T ⟶ BT.obj}
  (X : Over (Spec (CommRingCat.of k)))

omit [CharZero k] in
/-- Local systems with values in a product agree when their two parts do. -/
theorem areNaturallyEquivalentOver_localSystems_prod {W : Prestack k}
    {s t : W ⟶ localSystems X (prod BC BT)}
    (h₁ : AreNaturallyEquivalentOver (localSystems X BC).proj
      (s ≫ localSystemsMap X (prod.fst BC BT)).hom.left
      (t ≫ localSystemsMap X (prod.fst BC BT)).hom.left)
    (h₂ : AreNaturallyEquivalentOver (localSystems X BT).proj
      (s ≫ localSystemsMap X (prod.snd BC BT)).hom.left
      (t ≫ localSystemsMap X (prod.snd BC BT)).hom.left) :
    AreNaturallyEquivalentOver (localSystems X (prod BC BT)).proj s.hom.left t.hom.left := by
  have := animatedAlgebras.quasicategory k
  let Φ := localSystemsProdIso X BC BT
  have h : AreNaturallyEquivalentOver (prod (localSystems X BC) (localSystems X BT)).proj
      (s ≫ Φ.hom).hom.left (t ≫ Φ.hom).hom.left := by
    refine InfinityCat.areNaturallyEquivalentOver_pairs (localSystems X BC).property
      (localSystems X BT).property ?_ ?_
    · refine (congrArg₂ (AreNaturallyEquivalentOver _) ?_ ?_).mpr h₁
      · exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))
      · exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))
    · refine (congrArg₂ (AreNaturallyEquivalentOver _) ?_ ?_).mpr h₂
      · exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))
      · exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))
  have h' := InfinityCat.areNaturallyEquivalentOver_comp_overHom
    (localSystems X (prod BC BT)).property Φ.inv.hom h
  have e (r : W ⟶ localSystems X (prod BC BT)) :
      (r ≫ Φ.hom).hom.left ≫ Φ.inv.hom.left = r.hom.left :=
    congrArg (fun m ↦ m.hom.left) (show (r ≫ Φ.hom) ≫ Φ.inv = r by simp)
  rwa [e, e] at h'

/-- **Translates by a central subgroup in a commutative quotient.** -/
theorem areNaturallyEquivalentOver_central
    (hc : ∀ (R : CommAlgCat.{u} k) (z : HopfAlgebra.Points k C R) (g : HopfAlgebra.Points k B R),
      Commute (pointsPrecomp i R z) g)
    (hT : ∀ (R : CommAlgCat.{u} k) (z : HopfAlgebra.Points k C R) (g : HopfAlgebra.Points k T R),
      Commute (pointsPrecomp (i.comp ψ) R z) g)
    (hB : IsClassifyingStack k B ηB) (hC : IsClassifyingStack k C ηC)
    (hBT : IsClassifyingStack k T ηT) {a : prod BC BB ⟶ BB}
    (ha : IsInducedClassifyingMap (mulCentral hc) (productClassifyingMap ηC ηB) ηB a)
    {κ κ₀ : BB ⟶ BT} (hκ : IsInducedClassifyingMap ψ ηB ηT κ)
    (hκ₀ : IsInducedClassifyingMap
      ((Bialgebra.unitBialgHom k B).comp (Bialgebra.counitBialgHom k T)) ηB ηT κ₀)
    {π : BC ⟶ BT} (hπ : IsInducedClassifyingMap (i.comp ψ) ηC ηT π) {W : Prestack k}
    {s : W ⟶ localSystems X (prod BC BB)}
    (hs : AreNaturallyEquivalentOver (localSystems X BT).proj
      (s ≫ localSystemsMap X (prod.snd BC BB) ≫ localSystemsMap X κ).hom.left
      (s ≫ localSystemsMap X (prod.snd BC BB) ≫ localSystemsMap X κ₀).hom.left) :
    AreNaturallyEquivalentOver (localSystems X BT).proj
      (s ≫ localSystemsMap X a ≫ localSystemsMap X κ).hom.left
      (s ≫ localSystemsMap X (prod.fst BC BB) ≫ localSystemsMap X π).hom.left := by
  have := animatedAlgebras.quasicategory k
  have hP := isClassifyingStack_productClassifyingMap hC hB
  obtain ⟨μ, hμ⟩ := exists_inducedMap (isClassifyingStack_productClassifyingMap hC hBT) hBT
    (mulCentral hT)
  have key {ψ' : T →ₐc[k] B} {κ' : BB ⟶ BT} (h : IsInducedClassifyingMap ψ' ηB ηT κ') :
      IsInducedClassifyingMap (Bialgebra.TensorProduct.map (BialgHom.id k C) ψ')
        (productClassifyingMap ηC ηB) (productClassifyingMap ηC ηT)
        (prod.lift (prod.fst BC BB) (prod.snd BC BB ≫ κ')) := by
    have e₁ : (Bialgebra.TensorProduct.map (BialgHom.id k C) ψ').comp
        (FDComod.includeLeftBialgHom k C T) = FDComod.includeLeftBialgHom k C B :=
      BialgHom.ext fun c ↦ congrArg (c ⊗ₜ[k] ·) (map_one ψ')
    have e₂ : (Bialgebra.TensorProduct.map (BialgHom.id k C) ψ').comp
        (FDComod.includeRightBialgHom k C T) = (FDComod.includeRightBialgHom k C B).comp ψ' :=
      BialgHom.ext fun _ ↦ rfl
    refine isInducedClassifyingMap_lift (e₁ ▸ isInducedClassifyingMap_fst hC) ?_
    rw [e₂]
    exact isInducedClassifyingMap_comp (isInducedClassifyingMap_snd hB) h
  -- the two maps of the theorem are induced by the same homomorphisms
  have h₁ := areNaturallyEquivalentOver_localSystemsMap X (areNaturallyEquivalentOver_of_induced hP
    hBT (isInducedClassifyingMap_comp ha hκ)
    (mulCentral_comp hc hT ▸ isInducedClassifyingMap_comp (key hκ) hμ))
  have hf : IsInducedClassifyingMap ((FDComod.includeLeftBialgHom k C B).comp (i.comp ψ))
      (productClassifyingMap ηC ηB) ηT (prod.fst BC BB ≫ π) :=
    isInducedClassifyingMap_comp (isInducedClassifyingMap_fst hC) hπ
  rw [includeLeftBialgHom_comp hT] at hf
  have h₂ := areNaturallyEquivalentOver_localSystemsMap X (areNaturallyEquivalentOver_of_induced hP
    hBT hf (isInducedClassifyingMap_comp (key hκ₀) hμ))
  have hq := leftFibrations.isCoCartesianFibration (localSystems X BT).property
  have := (localSystems X BC).property.innerFibration
  have e₁ (κ' : BB ⟶ BT) :
      (s ≫ localSystemsMap X (prod.lift (prod.fst BC BB) (prod.snd BC BB ≫ κ'))) ≫
        localSystemsMap X (prod.fst BC BT) = s ≫ localSystemsMap X (prod.fst BC BB) := by
    rw [Category.assoc, ← localSystemsMap_comp, Prestack.prod.lift_fst]
  have e₂ (κ' : BB ⟶ BT) :
      (s ≫ localSystemsMap X (prod.lift (prod.fst BC BB) (prod.snd BC BB ≫ κ'))) ≫
        localSystemsMap X (prod.snd BC BT) =
          s ≫ localSystemsMap X (prod.snd BC BB) ≫ localSystemsMap X κ' := by
    rw [Category.assoc, ← localSystemsMap_comp, Prestack.prod.lift_snd, localSystemsMap_comp]
  have h₃ := InfinityCat.areNaturallyEquivalentOver_comp_overHom (localSystems X BT).property
    (localSystemsMap X μ).hom (areNaturallyEquivalentOver_localSystems_prod X
      (s := s ≫ localSystemsMap X (prod.lift (prod.fst BC BB) (prod.snd BC BB ≫ κ)))
      (t := s ≫ localSystemsMap X (prod.lift (prod.fst BC BB) (prod.snd BC BB ≫ κ₀)))
      (by
        rw [e₁, e₁]
        exact InfinityCat.CatTransfer.areNaturallyEquivalentOver_rfl _)
      (by rwa [e₂, e₂]))
  have h₁' := InfinityCat.CatTransfer.areNaturallyEquivalentOver_comp_left s.hom.left h₁
  have h₂' := InfinityCat.CatTransfer.areNaturallyEquivalentOver_comp_left s.hom.left h₂
  rw [localSystemsMap_comp, localSystemsMap_comp] at h₁' h₂'
  exact InfinityCat.CatTransfer.areNaturallyEquivalentOver_trans hq h₁'
    (InfinityCat.CatTransfer.areNaturallyEquivalentOver_trans hq
      ((congrArg₂ (AreNaturallyEquivalentOver _) (Category.assoc _ _ _)
        (Category.assoc _ _ _)).mp h₃)
      (InfinityCat.CatTransfer.areNaturallyEquivalentOver_symm hq h₂'))

end SatakeTheory.MainEquivalence
