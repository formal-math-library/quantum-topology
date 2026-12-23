import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ConstantPullbacks
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.CoordinateCrystals
import Canon.Lemmas.SatakeTheory.Existence.Framed.Proofs.DatumSheaves
import Canon.Lemmas.SatakeTheory.Existence.Framed.Proofs.ForgottenElements
import Canon.Lemmas.SatakeTheory.GivenTransport.PullbackHomotopy

/-!
# Families of sheaves that are constant along an affine space

Let a functor take chains of modifications with a point of affine space to chains of another group,
over the same operations and algebras.  Suppose its values on the affine space of each chain over an
algebraically closed field are isomorphic.  Then inverse images of sheaves along it, as families
over the operators, come from those at the point zero.

## Main definitions

* `MainEquivalence.coordinateMap`: the map of the local Hecke spaces.

## Main results

* `MainEquivalence.areNaturallyEquivalentOver_coordinateMap`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits DerivedGeometry InfinityCat LanglandsStatement
  SatakeTheory CartesianMonoidalCategory SSet SatakeTheory.LocalHecke LanglandsSpectral LanglandsTheory
  LanglandsTheory.Hecke HopfAlgebra
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (sheafPullback sheafPullback_comp)

noncomputable section

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [Algebra.FiniteType k H₁]
  [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] {X : Over (Spec (CommRingCat.of k))}
  {n : ℕ}

section Points

variable [IsProper X.hom]
  {b : (chainCoordinates k H₁ X n).Elements ⥤ RootedChainPoint.{u, u + 1} k H₂ X}
  (hb : b ⋙ RootedChainPoint.toBase k H₂ X = elementBase (chainCoordinates k H₁ X n))

/-- **The map of the local Hecke spaces with coordinates** to those of another group. -/
def coordinateMap : (coordinateSpace k H₁ X n).left ⟶ (automorphicPoints k H₂ X).left :=
  pullback.lift ((coordinateSpace k H₁ X n).hom ≫ (automorphicPoints k H₁ X).hom)
    (pullback.snd _ _ ≫ nerveMap b) (((Category.assoc _ _ _).trans
      (congrArg ((coordinateSpace k H₁ X n).hom ≫ ·) pullback.condition)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap (RootedChainPoint.toBase k H₁ X
          : RootedChainPoint.{u, u + 1} k H₁ X ⥤ _)) pullback.condition).trans
            ((Category.assoc _ _ _).trans
              (congrArg (pullback.snd _ _ ≫ ·) (congrArg nerveMap hb).symm)))))

theorem coordinateMap_hom : coordinateMap hb ≫ (automorphicPoints k H₂ X).hom =
    (coordinateSpace k H₁ X n).hom ≫ (automorphicPoints k H₁ X).hom :=
  pullback.lift_fst _ _ _

theorem coordinateMap_toChains : coordinateMap hb ≫ automorphicPoints.toChains k H₂ X =
    pullback.snd _ _ ≫ nerveMap b :=
  pullback.lift_snd _ _ _

/-- The operation is kept. -/
theorem coordinateMap_toOperation :
    coordinateMap hb ≫ automorphicPoints.toOperation k H₂ X = elementOperation _ :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst _ _) (coordinateMap_hom hb)).trans
    (Category.assoc _ _ _))

/-- The algebra is kept. -/
theorem coordinateMap_toAlgebras :
    coordinateMap hb ≫ automorphicPoints.toAlgebras k H₂ X = elementAlgebras _ :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ snd _ _) (coordinateMap_hom hb)).trans
    (Category.assoc _ _ _))

/-- The map of the local Hecke spaces at the point zero. -/
def zeroMap : (automorphicPoints k H₁ X).left ⟶ (automorphicPoints k H₂ X).left :=
  zeroCoordinates k H₁ X n ≫ coordinateMap hb

theorem zeroMap_toOperation : zeroMap hb ≫ automorphicPoints.toOperation k H₂ X =
    automorphicPoints.toOperation k H₁ X := by
  rw [zeroMap, Category.assoc, coordinateMap_toOperation, ← Category.assoc, zeroCoordinates_hom,
    Category.id_comp]

theorem zeroMap_toAlgebras : zeroMap hb ≫ automorphicPoints.toAlgebras k H₂ X =
    automorphicPoints.toAlgebras k H₁ X := by
  rw [zeroMap, Category.assoc, coordinateMap_toAlgebras, ← Category.assoc, zeroCoordinates_hom,
    Category.id_comp]

theorem zeroMap_toChains : zeroMap hb ≫ automorphicPoints.toChains k H₂ X =
    automorphicPoints.toChains k H₁ X ≫ nerveMap (zeroElement k H₁ X n ⋙ b) := by
  rw [zeroMap, Category.assoc, coordinateMap_toChains]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap b)
    (pullback.lift_snd _ _ _)).trans (Category.assoc _ _ _))

variable (hL₁ : leftFibrations (nerveMap (RootedChainPoint.toBase k H₁ X)))
  (hL₂ : leftFibrations (nerveMap (RootedChainPoint.toBase k H₂ X)))
  (ρ : FactorisationOperation.{u + 1})

/-- Forgetting the coordinates over an operation, on de Rham prestacks. -/
theorem operationPrestackMap_hom :
    operationPrestackMap (g := (coordinateSpace k H₁ X n).hom) rfl rfl
        (leftFibrations_localPoints hL₁) (leftFibrations_elementPoints hL₁ _) ρ =
      (elementIso hL₁ _ ρ).inv ≫ deRhamMap (elementForget hL₁ _ ρ) ≫ (chainsIso hL₁ ρ).hom :=
  (Iso.eq_inv_comp _).2 (operationFibreIso_hom_operationPrestackMap
    (p := RootedChainPoint.toBase k H₁ X) (p' := elementBase (chainCoordinates k H₁ X n))
    (G := CategoryOfElements.π _) rfl (exists_isHomLift_of_leftFibrations hL₁)
    (existsUnique_factor_of_leftFibrations hL₁)
    (exists_isHomLift_of_leftFibrations (leftFibrations_elementBase hL₁ _))
    (existsUnique_factor_of_leftFibrations (leftFibrations_elementBase hL₁ _)) rfl rfl
    (leftFibrations_localPoints hL₁) (leftFibrations_elementPoints hL₁ _)
    (isPullback_localChains k H₁ X) (isPullback_elementChains _) pullback.condition ρ)

/-- The map of chains with coordinates over an operation. -/
abbrev coordinateFibreMap : (elementFibre hL₁ (chainCoordinates k H₁ X n) ρ).toBasedCategory ⥤ᵇ
    (localFibre hL₂ ρ).toBasedCategory :=
  fibreFunctor b (𝟭 _) hb (exists_isHomLift_of_leftFibrations (leftFibrations_elementBase hL₁ _))
    (existsUnique_factor_of_leftFibrations (leftFibrations_elementBase hL₁ _))
    (exists_isHomLift_of_leftFibrations hL₂) (existsUnique_factor_of_leftFibrations hL₂) ρ

/-- The map of chains with coordinates over an operation, on de Rham prestacks. -/
theorem operationPrestackMap_coordinateMap :
    operationPrestackMap (coordinateMap_toOperation hb) (coordinateMap_toAlgebras hb)
        (leftFibrations_localPoints hL₂) (leftFibrations_elementPoints hL₁ _) ρ =
      (elementIso hL₁ _ ρ).inv ≫ deRhamMap (coordinateFibreMap hb hL₁ hL₂ ρ) ≫
        (chainsIso hL₂ ρ).hom :=
  (Iso.eq_inv_comp _).2 (operationFibreIso_hom_operationPrestackMap
    (p := RootedChainPoint.toBase k H₂ X) (p' := elementBase (chainCoordinates k H₁ X n))
    (G := b) hb (exists_isHomLift_of_leftFibrations hL₂) (existsUnique_factor_of_leftFibrations hL₂)
    (exists_isHomLift_of_leftFibrations (leftFibrations_elementBase hL₁ _))
    (existsUnique_factor_of_leftFibrations (leftFibrations_elementBase hL₁ _)) _ _
    (leftFibrations_localPoints hL₂) (leftFibrations_elementPoints hL₁ _)
    (isPullback_localChains k H₂ X) (isPullback_elementChains _) (coordinateMap_toChains hb) ρ)

/-- The map of chains at the point zero over an operation, on de Rham prestacks. -/
theorem operationPrestackMap_zeroMap :
    operationPrestackMap (zeroMap_toOperation hb) (zeroMap_toAlgebras hb)
        (leftFibrations_localPoints hL₂) (leftFibrations_localPoints hL₁) ρ =
      (chainsIso hL₁ ρ).inv ≫
        deRhamMap ((withZero hL₁ n ρ).comp (coordinateFibreMap hb hL₁ hL₂ ρ)) ≫
          (chainsIso hL₂ ρ).hom :=
  (Iso.eq_inv_comp _).2 (operationFibreIso_hom_operationPrestackMap
    (p := RootedChainPoint.toBase k H₂ X) (p' := RootedChainPoint.toBase k H₁ X)
    (G := zeroElement k H₁ X n ⋙ b) (congrArg (zeroElement k H₁ X n ⋙ ·) hb)
    (exists_isHomLift_of_leftFibrations hL₂) (existsUnique_factor_of_leftFibrations hL₂)
    (exists_isHomLift_of_leftFibrations hL₁) (existsUnique_factor_of_leftFibrations hL₁) _ _
    (leftFibrations_localPoints hL₂) (leftFibrations_localPoints hL₁)
    (isPullback_localChains k H₂ X) (isPullback_localChains k H₁ X) (zeroMap_toChains hb) ρ)

variable [CharZero k]

/-- Pullback of sheaves to the chains with coordinates is fully faithful at each colour. -/
theorem full_and_faithful_colourPullbackHo (Y : FactorisationOperad.{u + 1})
    (i : Fin Y.index.card) :
    (colourPullbackHo (g := (coordinateSpace k H₁ X n).hom) (leftFibrations_localPoints hL₁)
      (leftFibrations_elementPoints hL₁ _) rfl rfl Y i).Full ∧
    (colourPullbackHo (g := (coordinateSpace k H₁ X n).hom) (leftFibrations_localPoints hL₁)
      (leftFibrations_elementPoints hL₁ _) rfl rfl Y i).Faithful := by
  let ρ := colourIdentity Y i
  let F := chainCoordinates k H₁ X n
  obtain ⟨_, _⟩ : (sheafPullback (deRhamMap (elementForget hL₁ F ρ))).Full ∧
      (sheafPullback (deRhamMap (elementForget hL₁ F ρ))).Faithful :=
    full_and_faithful_elementForget hL₁ n ρ
  have := Prestack.isEquivalence_sheafPullback_of_isIso (elementIso hL₁ F ρ).inv
  have := Prestack.isEquivalence_sheafPullback_of_isIso (chainsIso hL₁ ρ).hom
  have h := (congrArg sheafPullback (operationPrestackMap_hom (n := n) hL₁ ρ)).trans
    (sheafPullback_comp _ _)
  have key : (sheafPullback (operationPrestackMap (g := (coordinateSpace k H₁ X n).hom) rfl rfl
      (leftFibrations_localPoints hL₁) (leftFibrations_elementPoints hL₁ _) ρ)).Full ∧
    (sheafPullback (operationPrestackMap (g := (coordinateSpace k H₁ X n).hom) rfl rfl
      (leftFibrations_localPoints hL₁) (leftFibrations_elementPoints hL₁ _) ρ)).Faithful := by
    rw [h, sheafPullback_comp]
    exact ⟨inferInstance, inferInstance⟩
  exact key

end Points

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H₁)]
  [IsSmoothProjectiveCurve X.hom] (hH₁ : IsReductive k H₁)
  {b : (chainCoordinates k H₁ X n).Elements ⥤ RootedChainPoint.{u, u + 1} k H₂ X}
  (hb : b ⋙ RootedChainPoint.toBase k H₂ X = elementBase (chainCoordinates k H₁ X n))
  (hc : ∀ {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K]
    {E E' : RootedChainPoint.{u, u + 1} k H₁ X} (m : E ⟶ E')
    (_ : E.chain.algebra ≅ CommAlgCat.of k K) (x : E'.chain.algebra), IsIso m.chain.operation →
      BunUnipotent.IsFreeExtension m.chain.map (fun _ : Fin 1 => x) →
        ∀ z : (chainCoordinates k H₁ X n).obj E',
          ∃ φ : b.obj ⟨E', z⟩ ⟶ b.obj ((zeroElement k H₁ X n).obj E'),
            (RootedChainPoint.toBase k H₂ X).IsHomLift
              (𝟙 ((RootedChainPoint.toBase k H₁ X).obj E')) φ)

include hH₁ hc

section Colours

variable (hL₁ : leftFibrations (nerveMap (RootedChainPoint.toBase k H₁ X)))
  (hL₂ : leftFibrations (nerveMap (RootedChainPoint.toBase k H₂ X)))

/-- Inverse images of crystals on the chains over an operation come from the point zero. -/
theorem nonempty_sheafPullback_coordinateFibreMap (ρ : FactorisationOperation.{u + 1}) :
    Nonempty (sheafPullback (deRhamMap (coordinateFibreMap hb hL₁ hL₂ ρ)) ≅
      sheafPullback (deRhamMap ((elementForget hL₁ (chainCoordinates k H₁ X n) ρ).comp
        ((withZero hL₁ n ρ).comp (coordinateFibreMap hb hL₁ hL₂ ρ))))) := by
  refine nonempty_sheafPullback_iso_withZero hH₁ hL₁ n _ fun {K} _ _ _ {E E'} m i x hx z hz => ?_
  have hm : m.1.chain.operation = (eqToIso (E.2.trans E'.2.symm)).hom :=
    fiber_map_fst (RootedChainPoint.toBase k H₁ X) m
  have hm' : IsIso m.1.chain.operation := hm ▸ (eqToIso (E.2.trans E'.2.symm)).isIso_hom
  subst hz
  obtain ⟨φ, hφ⟩ := hc m.1 i x hm' hx z.1.2
  obtain ⟨_, h₁⟩ := exists_map_eq_eqToHom hφ
  have h₂ := (congrArg Prod.fst h₁).trans (eqToHom_map (CategoryTheory.Prod.fst _ _) _)
  have h₃ := (congrArg Prod.snd h₁).trans (eqToHom_map (CategoryTheory.Prod.snd _ _) _)
  let B := coordinateFibreMap hb hL₁ hL₂ ρ
  exact ⟨⟨φ, IsHomLift.of_fac' _ _ _ (B.obj z).2
    (B.obj ((withZero hL₁ n ρ).obj ((elementForget hL₁ _ ρ).obj z))).2
      (h₂.trans ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)).symm)⟩,
    IsHomLift.of_fac' _ _ _ (B.w_obj z) (B.w_obj _)
      (h₃.trans ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)).symm)⟩

/-- Inverse images of sheaves at a colour come from the point zero. -/
theorem nonempty_colourPullbackHo_coordinateMap (Y : FactorisationOperad.{u + 1})
    (i : Fin Y.index.card) (N : StableHomotopy (Prestack.isStableCategory_qcoh
      (colourPrestack (leftFibrations_localPoints hL₂) Y i))) :
    Nonempty ((colourPullbackHo (leftFibrations_localPoints hL₂)
        (leftFibrations_elementPoints hL₁ _) (coordinateMap_toOperation hb)
          (coordinateMap_toAlgebras hb) Y i).obj N ≅
      (colourPullbackHo (g := (coordinateSpace k H₁ X n).hom) (leftFibrations_localPoints hL₁)
        (leftFibrations_elementPoints hL₁ _) rfl rfl Y i).obj
          ((colourPullbackHo (leftFibrations_localPoints hL₂) (leftFibrations_localPoints hL₁)
            (zeroMap_toOperation hb) (zeroMap_toAlgebras hb) Y i).obj N)) := by
  let ρ := colourIdentity Y i
  obtain ⟨j⟩ := nonempty_sheafPullback_coordinateFibreMap hH₁ hb hc hL₁ hL₂ ρ
  have e : operationPrestackMap (g := (coordinateSpace k H₁ X n).hom) rfl rfl
        (leftFibrations_localPoints hL₁) (leftFibrations_elementPoints hL₁ _) ρ ≫
      operationPrestackMap (zeroMap_toOperation hb) (zeroMap_toAlgebras hb)
        (leftFibrations_localPoints hL₂) (leftFibrations_localPoints hL₁) ρ =
      (elementIso hL₁ _ ρ).inv ≫ deRhamMap ((elementForget hL₁ (chainCoordinates k H₁ X n) ρ).comp
        ((withZero hL₁ n ρ).comp (coordinateFibreMap hb hL₁ hL₂ ρ))) ≫ (chainsIso hL₂ ρ).hom := by
    rw [operationPrestackMap_hom, operationPrestackMap_zeroMap, Category.assoc, Category.assoc,
      Iso.hom_inv_id_assoc, deRhamMap_comp (elementForget hL₁ _ ρ), Category.assoc]
  have h₁ := (congrArg sheafPullback (operationPrestackMap_coordinateMap hb hL₁ hL₂ ρ)).trans
    ((sheafPullback_comp _ _).trans (congrArg (· ⋙ _) (sheafPullback_comp _ _)))
  have h₂ := (sheafPullback_comp _ _).symm.trans ((congrArg sheafPullback e).trans
    ((sheafPullback_comp _ _).trans (congrArg (· ⋙ _) (sheafPullback_comp _ _))))
  have g₁ := eqToIso (Functor.congr_obj h₁ N)
  have g₂ := (sheafPullback (elementIso hL₁ _ ρ).inv).mapIso
    (j.app ((sheafPullback (chainsIso hL₂ ρ).hom).obj N)) ≪≫
      (eqToIso (Functor.congr_obj h₂ N)).symm
  have g := g₁ ≪≫ g₂
  exact ⟨g⟩

end Colours

/-- **Inverse images of families of sheaves along a map that is constant on affine spaces** come
from the point zero. -/
theorem areNaturallyEquivalentOver_coordinateMap [ConnectedSpace (PrimeSpectrum H₂)]
    (hH₂ : IsReductive k H₂) :
    AreNaturallyEquivalentOver (datumSheaves.proj (coordinateSpace k H₁ X n).hom)
      (sheafFamily.pullback (coordinateMap hb) (coordinateMap_toOperation hb)
        (coordinateMap_toAlgebras hb))
      (sheafFamily.pullback (zeroMap hb) (zeroMap_toOperation hb) (zeroMap_toAlgebras hb) ≫
        datumSheaves.fromChains (coordinateSpace k H₁ X n).hom) := by
  have hL₁ := (leftFibrations_chains (X := X) hH₁).1
  have hL₂ := (leftFibrations_chains (X := X) hH₂).1
  have hg := isChainDatum_coordinateSpace k H₁ X n
  have hq := isCoCartesianFibration_localHeckeSheaves (X := X) hH₁
  have hq' := hg.isCoCartesianFibration hH₁
  have := hq.1
  have := hq'.1
  have := (isCoCartesianFibration_localHeckeSheaves (X := X) hH₂).1
  exact areNaturallyEquivalentOver_pullback_of_constant (leftFibrations_localPoints hL₁)
    (leftFibrations_elementPoints hL₁ _) rfl rfl (leftFibrations_localPoints hL₂) _ _ _ _
    (zeroCoordinates_hom k H₁ X n) rfl hq hq' (fun e he => hg.isCoCartesianEdge_fromChains hH₁ he)
    (full_and_faithful_colourPullbackHo hL₁)
    (nonempty_colourPullbackHo_coordinateMap hH₁ hb hc hL₁ hL₂)

end MainEquivalence

end
