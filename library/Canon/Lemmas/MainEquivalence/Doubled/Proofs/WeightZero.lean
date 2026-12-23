import Canon.Lemmas.MainEquivalence.Doubled.ConstantLoops
import Canon.Lemmas.MainEquivalence.Doubled.Proofs.ConstantTwists
import Canon.Lemmas.MainEquivalence.Doubled.Proofs.PairHomotopies

/-!
# The action of a central element on colours of weight zero

A central element of an affine group `M` acts on all sheaves on the local systems of `M`.  If it is
a value of a central one-parameter group, it acts trivially on the colours of weight zero.

## Main results

* `SatakeTheory.MainEquivalence.IsWeightColour.isConstant`: colours of weight zero.
-/

universe u

open CategoryTheory Opposite SSet InfinityCat AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack LanglandsStatement HopfAlgebra
  PositiveGradedBialgebra SatakeTheory.Tori
  _root_.MainEquivalence

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]
  {L : Over (animatedAlgebras k) ⥤ Prestack k} {η : 𝟭 _ ⟶ L ⋙ ObjectProperty.ι _}
  (hη : ∀ A, IsUniversalMapTo IsDerivedStack (η.app A)) (X : Over (Spec (CommRingCat.of k)))

omit [CharZero k] in
theorem prodMap_comp {V V' V'' : Prestack k} (f : V ⟶ V') (g : V' ⟶ V'') (T : Prestack k) :
    prod.map f (𝟙 T) ≫ prod.map g (𝟙 T) = prod.map (f ≫ g) (𝟙 T) :=
  (prod.map_map _ _ _ _).trans (congrArg (prod.map _) (Category.comp_id _))

omit [CharZero k] in
theorem comp_lift {U V V' T : Prestack k} (h : U ⟶ V) (f : V ⟶ V') (g : V ⟶ T) :
    h ≫ prod.lift f g = prod.lift (h ≫ f) (h ≫ g) :=
  prod.hom_ext (by rw [Category.assoc, prod.lift_fst, prod.lift_fst])
    (by rw [Category.assoc, prod.lift_snd, prod.lift_snd])

omit [CharZero k] in
theorem lift_prodMap {V V' V'' T : Prestack k} (f : V ⟶ V') (g : V ⟶ T) (h : V' ⟶ V'') :
    prod.lift f g ≫ prod.map h (𝟙 T) = prod.lift (f ≫ h) g :=
  prod.hom_ext
    (by rw [Category.assoc, prod.map_fst, ← Category.assoc, prod.lift_fst, prod.lift_fst])
    (by rw [Category.assoc, prod.map_snd, Category.comp_id, prod.lift_snd, prod.lift_snd])

/-- The product of a cylinder of local systems with a space. -/
def productCylinder (A : Over (animatedAlgebras k)) (T : Prestack k) : Cylinder (qcohHo (k := k))
    (prod (localSystems X (L.obj A)) T) (prod (localSystems X (L.obj ((cylinder _).obj A))) T) :=
  .ofContraction (prod.map (localSystemsMap X (L.map (cylinder.ι₀.app A))) (𝟙 T))
    (prod.map (localSystemsMap X (L.map (cylinder.ι₁.app A))) (𝟙 T))
    (prod.map (localSystemsMap X (L.map (cylinder.π.app A))) (𝟙 T))
    ((prodMap_comp _ _ T).trans ((congrArg (prod.map · (𝟙 T)) ((localSystemsMap_map_comp X
      (cylinder.ι₀_π A)).trans (localSystemsMap_map_id X A))).trans (prod.map_id_id _ _)))
    ((prodMap_comp _ _ T).trans ((congrArg (prod.map · (𝟙 T)) ((localSystemsMap_map_comp X
      (cylinder.ι₁_π A)).trans (localSystemsMap_map_id X A))).trans (prod.map_id_id _ _)))
    (by
      rw [prodMap_comp, ← localSystemsMap_comp, ← prod.map_id_id, ← localSystemsMap_id]
      exact areNaturallyEquivalentOver_prodMap
        (areNaturallyEquivalentOver_localSystemsMap X (areNaturallyEquivalentOver_stack hη A)) T)

variable [IsSmoothProjectiveCurve X.hom] {B : Type u} [CommRing B] [HopfAlgebra k B]
  {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ}

/-- **Colours of weight zero**: a point of a central one-parameter group acts on them trivially. -/
theorem IsWeightColour.isConstant (x : point k ⟶ schemeDeRham X) (hζ : IsCentralCocharacter ζ)
    (p : AddMonoidAlgebra k ℤ →ₐ[k] k)
    (hz : (BialgHom.id k B).comp (pointConjugationHom (p.comp (ζ : B →ₐ[k] AddMonoidAlgebra k ℤ))) =
      BialgHom.id k B)
    {E : StableHomotopy (isStableCategory_qcoh (localSystems X (stackOf L B)))}
    (hE : IsWeightColour X (η.app (classifyingPoints k B)) ζ 0 E) (j : ℤ) :
    (systemCylinder hη X (classifyingPoints k B)).IsConstant ((inverseImage (localSystemsMap X
      (L.map (classifyingHomotopy (p.comp (ζ : B →ₐ[k] AddMonoidAlgebra k ℤ)) hz)))).obj
        (E⟦j⟧)) := by
  obtain ⟨a, ha, h₁⟩ := exists_twist hη hζ
  obtain ⟨μ, hμ⟩ := exists_pairwiseMap X a
  let P := classifyingPoints k k
  let T := localSystems X (stackOf L B)
  let K := affineGroupFunctor k B
  let c := pairHomotopy (affineGroupFunctor k k) p ≫ animatedPointsMap (withFactorFst _ _)
  obtain ⟨e₁⟩ := nonempty_inverseImage_iso (areNaturallyEquivalentOver_pairwise hμ h₁)
  obtain ⟨e₂⟩ := hE.nonempty_constantTwist_iso hη ha hμ x j
  have hf : (pull qcohHo (prod.map (constantAt x (L.obj P)) (𝟙 T))).Faithful := by
    obtain ⟨i⟩ := nonempty_inverseImage_iso (areNaturallyEquivalentOver_prodMap
      (areNaturallyEquivalentOver_constantAt x hη) T)
    have h : pull (qcohHo (k := k)) (prod.map (𝟙 (localSystems X (L.obj P))) (𝟙 T)) = 𝟭 _ :=
      (congrArg (pull qcohHo) (prod.map_id_id _ _)).trans (pull_id _ _)
    exact Functor.Faithful.of_iso (F := 𝟭 _) (eqToIso h.symm ≪≫ i.symm)
  have key := Cylinder.isConstant_of_factors (Φ := qcohHo)
    (Y := systemCylinder hη X (classifyingPoints k B)) (Y₃ := productCylinder hη X P T)
    (u := localSystemsMap X (L.map (pairHomotopy K p))) ?_
    (t := localSystemsMap X (stackMap L (centralTwistFunctor hζ)))
    (e₁.app (E⟦j⟧))
    (f₁ := prod.lift (localSystemsMap X (stackMap L (toTrivial K))) (𝟙 T))
    (g₁ := prod.lift
      (localSystemsMap X (L.map ((cylinder _).map (animatedPointsMap (toTrivial K)))))
      (localSystemsMap X (L.map (cylinder.π.app _)))) ?_ ?_ ?_
    (v := prod.map (localSystemsMap X (L.map c)) (𝟙 T)) ?_ (μ := μ) ?_
    (f := prod.map (constantAt x _) (𝟙 T)) (g := prod.map (constantAt x _) (𝟙 T)) ?_ ?_ ?_
    (κ := prod.map (constantAt x _) (𝟙 T)) ?_ (s := prod.snd _ _) e₂ (s' := prod.snd _ _) ?_
  · rw [← show _ ≫ _ = localSystemsMap X (L.map (classifyingHomotopy _ hz)) from
      localSystemsMap_map_comp X (pairHomotopy_twist p hζ hz)]
    exact key
  · exact (localSystemsMap_map_comp X (ι₀_pairHomotopy K p)).trans
      (localSystemsMap_map_comp X (ι₁_pairHomotopy K p)).symm
  · exact (comp_lift _ _ _).trans ((congrArg₂ prod.lift
      ((localSystemsMap_map_comp X (cylinder.ι₀.naturality _).symm).trans
        (localSystemsMap_map_comp X rfl).symm) (Cylinder.i₀_p _)).trans (lift_prodMap _ _ _).symm)
  · exact (comp_lift _ _ _).trans ((congrArg₂ prod.lift
      ((localSystemsMap_map_comp X (cylinder.ι₁.naturality _).symm).trans
        (localSystemsMap_map_comp X rfl).symm) (Cylinder.i₁_p _)).trans (lift_prodMap _ _ _).symm)
  · exact (lift_prodMap _ _ _).trans ((congrArg₂ prod.lift
      ((localSystemsMap_map_comp X (cylinder.π.naturality _)).trans
        (localSystemsMap_map_comp X rfl).symm) (Category.comp_id _).symm).trans
      (comp_lift _ _ _).symm)
  · exact (prodMap_comp _ _ T).trans ((congrArg (prod.map · (𝟙 T)) ((localSystemsMap_map_comp X
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (ι₀_pairHomotopy _ p)))).trans
        (localSystemsMap_map_comp X ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ _) (ι₁_pairHomotopy _ p)))).symm)).trans (prodMap_comp _ _ T).symm)
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ μ) ?_).trans (Category.assoc _ _ _))
    exact (comp_lift _ _ _).trans ((congrArg₂ prod.lift
      ((localSystemsMap_map_comp X (pairHomotopy_fst K p)).trans
        (localSystemsMap_map_comp X rfl).symm)
      (localSystemsMap_map_comp X (pairHomotopy_snd K p))).trans (lift_prodMap _ _ _).symm)
  · exact (prodMap_comp _ _ T).trans ((congrArg (prod.map · (𝟙 T))
      (constantAt_localSystemsMap x (L.map (cylinder.ι₀.app P))).symm).trans
      (prodMap_comp _ _ T).symm)
  · exact (prodMap_comp _ _ T).trans ((congrArg (prod.map · (𝟙 T))
      (constantAt_localSystemsMap x (L.map (cylinder.ι₁.app P))).symm).trans
      (prodMap_comp _ _ T).symm)
  · exact (prodMap_comp _ _ T).trans ((congrArg (prod.map · (𝟙 T))
      (constantAt_localSystemsMap x (L.map (cylinder.π.app P)))).trans (prodMap_comp _ _ T).symm)
  · exact (prodMap_comp _ _ T).trans ((congrArg (prod.map · (𝟙 T))
      (constantAt_localSystemsMap x (L.map c))).trans (prodMap_comp _ _ T).symm)
  · exact (prod.map_snd _ _).trans (prod.map_snd _ _).symm

end SatakeTheory.MainEquivalence

end
