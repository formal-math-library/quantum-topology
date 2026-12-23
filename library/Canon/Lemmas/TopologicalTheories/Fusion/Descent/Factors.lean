import Canon.HigherFusion.FusionTwo.SyllepticCentre
import Canon.Lemmas.Bicategory.OverInverse
import Canon.Lemmas.Bicategory.OverTensor

/-!
# Trivialised double braidings along homomorphism data

The composite that trivialises a double braiding with a product through two hexagon cells and
trivialisations of the factors is written for arbitrary 1-morphisms. Along homomorphism data it
lies over the same composite as soon as its constituents do.

## Main definitions

* `FarTopology.Fusion.Descent.factorsCell`, `tensorCell`: the composites.

## Main results

* `FarTopology.Fusion.Descent.overCell_factorsCell`, `overCell_tensorCell`.
* `FarTopology.Fusion.Descent.trivialiseFactors_eq`, `trivialiseTensor_eq`: those of the sylleptic
  centre are instances.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod
open HigherFusion
open CategoryTheory.Bicategory.MonoidalHomomorphismData

noncomputable section

namespace FarTopology.Fusion.Descent

section

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] (S : TensorAssociator M) (x y z : M)

/-- A trivialised endomorphism of `x ⊗ (y ⊗ z)`, between the associators. -/
def tensorCell {bP : S.tensorObj x (S.tensorObj y z) ⟶ S.tensorObj (S.tensorObj y z) x}
    {bP' : S.tensorObj (S.tensorObj y z) x ⟶ S.tensorObj x (S.tensorObj y z)}
    (T : bP ≫ bP' ≅ 𝟙 _) :
    S.assocApp x y z ≫ (bP ≫ bP') ≫ S.assocInvApp x y z ⟶
      𝟙 (S.tensorObj (S.tensorObj x y) z) :=
  𝟙 _ ⊗≫ S.assocApp x y z ◁ (T.hom ▷ S.assocInvApp x y z) ⊗≫
    (S.assocUnitIso x y z).inv ⊗≫ 𝟙 _

variable {S x y z}

/-- A double passage of `x` past `y ⊗ z`, decomposed by two hexagon cells and trivialised factor
by factor. -/
def factorsCell {bxy : S.tensorObj x y ⟶ S.tensorObj y x}
    {byx : S.tensorObj y x ⟶ S.tensorObj x y} {bxz : S.tensorObj x z ⟶ S.tensorObj z x}
    {bzx : S.tensorObj z x ⟶ S.tensorObj x z}
    {bP : S.tensorObj x (S.tensorObj y z) ⟶ S.tensorObj (S.tensorObj y z) x}
    {bP' : S.tensorObj (S.tensorObj y z) x ⟶ S.tensorObj x (S.tensorObj y z)}
    (R : S.assocApp x y z ≫ bP ≫ S.assocApp y z x ≅
      S.tensorHom bxy (𝟙 z) ≫ S.assocApp y x z ≫ S.tensorHom (𝟙 y) bxz)
    (Q : S.assocInvApp y z x ≫ bP' ≫ S.assocInvApp x y z ≅
      S.tensorHom (𝟙 y) bzx ≫ S.assocInvApp y x z ≫ S.tensorHom byx (𝟙 z))
    (ty : bxy ≫ byx ≅ 𝟙 _) (tz : bxz ≫ bzx ≅ 𝟙 _) :
    S.assocApp x y z ≫ (bP ≫ bP') ≫ S.assocInvApp x y z ⟶
      𝟙 (S.tensorObj (S.tensorObj x y) z) :=
  𝟙 _ ⊗≫ (S.assocApp x y z ≫ bP) ◁
      ((S.assocUnitIso y z x).hom ▷ (bP' ≫ S.assocInvApp x y z)) ⊗≫
    R.hom ▷ (S.assocInvApp y z x ≫ bP' ≫ S.assocInvApp x y z) ⊗≫
    (S.tensorHom bxy (𝟙 z) ≫ S.assocApp y x z ≫ S.tensorHom (𝟙 y) bxz) ◁ Q.hom ⊗≫
    (S.tensorHom bxy (𝟙 z) ≫ S.assocApp y x z) ◁
      (((leftComp y bxz bzx).inv ≫ leftMap₂ y tz.hom ≫
          (S.tensorIdIso y (S.tensorObj x z)).hom) ▷
        (S.assocInvApp y x z ≫ S.tensorHom byx (𝟙 z))) ⊗≫
    S.tensorHom bxy (𝟙 z) ◁ ((S.assocUnitIso y x z).inv ▷ S.tensorHom byx (𝟙 z)) ⊗≫
    ((rightComp bxy byx z).inv ≫ rightMap₂ ty.hom z ≫
      (S.tensorIdIso (S.tensorObj x y) z).hom) ⊗≫ 𝟙 _

/-- The comparison of a composite tensored on the left, unfolded. -/
theorem leftComp_eq (W : M) {p q r : M} (f : p ⟶ q) (g : q ⟶ r) :
    leftComp (S := S) W f g = S.tensorHomIso (ρ_ (𝟙 W)).symm (Iso.refl (f ≫ g)) ≪≫
      (tensorator S.tensor (𝟙 W) (𝟙 W) f g).symm :=
  Iso.ext rfl

/-- The comparison of a composite tensored on the right, unfolded. -/
theorem rightComp_eq (W : M) {p q r : M} (f : p ⟶ q) (g : q ⟶ r) :
    rightComp (S := S) f g W = S.tensorHomIso (Iso.refl (f ≫ g)) (λ_ (𝟙 W)).symm ≪≫
      (tensorator S.tensor f g (𝟙 W) (𝟙 W)).symm :=
  Iso.ext rfl

variable {π : Pentagonator S} {hπ : π.Associahedron} {U : TensorUnit S} {ν : TwoUnitors U}
  {Br : BraidedMonoidalBicategory S π hπ U ν}

/-- The trivialisation at once of the sylleptic centre is an instance. -/
theorem trivialiseTensor_eq
    (τ : ∀ y, Br.braiding.bApp x y ≫ Br.braiding.bApp y x ≅ 𝟙 (S.tensorObj x y)) (y z : M) :
    trivialiseTensor τ y z = tensorCell S x y z (τ (S.tensorObj y z)) :=
  rfl

/-- The trivialisation factor by factor of the sylleptic centre is an instance. -/
theorem trivialiseFactors_eq
    (τ : ∀ y, Br.braiding.bApp x y ≫ Br.braiding.bApp y x ≅ 𝟙 (S.tensorObj x y)) (y z : M) :
    trivialiseFactors Br.hexagonators τ y z = factorsCell (Br.hexagonators.hexR x y z)
      (Br.hexagonators.hexS y z x) (τ y) (τ z) :=
  rfl

end

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {M : Type u₂} [Bicategory.{w₂, v₂} M]
  {S : TensorAssociator Z} {S' : TensorAssociator M} {U : TensorUnit S} {U' : TensorUnit S'}
  (H : MonoidalHomomorphismData U U') (x y z : Z)

/-- The square of inverse associators, the mate of the square of associators. -/
abbrev assocInvOver : S'.assocInvApp (H.obj x) (H.obj y) (H.obj z) ≫ H.χLeft x y z ≅
    H.χRight x y z ≫ H.map (S.assocInvApp x y z) :=
  H.toPseudofunctor.mateOver (S.assocUnitIso x y z)
    (S'.assocCounitIso (H.obj x) (H.obj y) (H.obj z)) (H.ωSquare x y z)

/-- The unit of the associator lies over the unit of the associator. -/
theorem overCell_assocUnitOver :
    H.toPseudofunctor.OverCell (H.toPseudofunctor.idOver (H.χLeft x y z))
      (H.toPseudofunctor.compOver (H.ωSquare x y z) (assocInvOver H x y z))
      (S'.assocUnitIso (H.obj x) (H.obj y) (H.obj z)).hom (S.assocUnitIso x y z).hom :=
  Pseudofunctor.overCell_unit (S'.assocAdjunction _ _ _) rfl rfl _

variable {H x y z}
  {f : S'.tensorObj (H.obj x) (H.obj z) ⟶ S'.tensorObj (H.obj z) (H.obj x)}
  {g : S'.tensorObj (H.obj z) (H.obj x) ⟶ S'.tensorObj (H.obj x) (H.obj z)}
  {bf : S.tensorObj x z ⟶ S.tensorObj z x} {bg : S.tensorObj z x ⟶ S.tensorObj x z}
  {nf : f ≫ H.χApp z x ≅ H.χApp x z ≫ H.map bf} {ng : g ≫ H.χApp x z ≅ H.χApp z x ≫ H.map bg}
  {t : f ≫ g ≅ 𝟙 _} {τ : bf ≫ bg ≅ 𝟙 _}

/-- A trivialised composite tensored on the left lies over one. -/
theorem overCell_leftDouble (y : Z)
    (h : H.toPseudofunctor.OverCell (H.toPseudofunctor.compOver nf ng)
      (H.toPseudofunctor.idOver (H.χApp x z)) t.hom τ.hom) :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (H.tensorSquare (H.toPseudofunctor.idOver (𝟙 (H.obj y))) nf)
        (H.tensorSquare (H.toPseudofunctor.idOver (𝟙 (H.obj y))) ng))
      (H.toPseudofunctor.idOver (H.χRight y x z))
      ((leftComp (H.obj y) f g).inv ≫ leftMap₂ (H.obj y) t.hom ≫
        (S'.tensorIdIso (H.obj y) (S'.tensorObj (H.obj x) (H.obj z))).hom)
      ((leftComp y bf bg).inv ≫ leftMap₂ y τ.hom ≫
        (S.tensorIdIso y (S.tensorObj x z)).hom) := by
  rw [leftComp_eq, leftComp_eq]
  simp only [Iso.trans_inv, Iso.symm_inv]
  exact ((overCell_tensorator _ _ _ _).comp
    (overCell_tensorHomIso_inv (t := (ρ_ _).symm) (s := (ρ_ _).symm) (t' := Iso.refl _)
      (s' := Iso.refl _) (Pseudofunctor.OverCell.rightUnitor_hom _)
      (Pseudofunctor.OverCell.refl _))).comp
    ((overCell_tensor (Pseudofunctor.OverCell.refl _) h).comp overCell_tensorIdIso)

/-- A trivialised composite tensored on the right lies over one. -/
theorem overCell_rightDouble (y : Z)
    (h : H.toPseudofunctor.OverCell (H.toPseudofunctor.compOver nf ng)
      (H.toPseudofunctor.idOver (H.χApp x z)) t.hom τ.hom) :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (H.tensorSquare nf (H.toPseudofunctor.idOver (𝟙 (H.obj y))))
        (H.tensorSquare ng (H.toPseudofunctor.idOver (𝟙 (H.obj y)))))
      (H.toPseudofunctor.idOver (H.χLeft x z y))
      ((rightComp f g (H.obj y)).inv ≫ rightMap₂ t.hom (H.obj y) ≫
        (S'.tensorIdIso (S'.tensorObj (H.obj x) (H.obj z)) (H.obj y)).hom)
      ((rightComp bf bg y).inv ≫ rightMap₂ τ.hom y ≫
        (S.tensorIdIso (S.tensorObj x z) y).hom) := by
  rw [rightComp_eq, rightComp_eq]
  simp only [Iso.trans_inv, Iso.symm_inv]
  exact ((overCell_tensorator _ _ _ _).comp
    (overCell_tensorHomIso_inv (t' := (λ_ _).symm) (s' := (λ_ _).symm) (t := Iso.refl _)
      (s := Iso.refl _) (Pseudofunctor.OverCell.refl _)
      (Pseudofunctor.OverCell.leftUnitor_hom _))).comp
    ((overCell_tensor h (Pseudofunctor.OverCell.refl _)).comp overCell_tensorIdIso)

section Product

variable
  {P : S'.tensorObj (H.obj x) (S'.tensorObj (H.obj y) (H.obj z)) ⟶
    S'.tensorObj (S'.tensorObj (H.obj y) (H.obj z)) (H.obj x)}
  {P' : S'.tensorObj (S'.tensorObj (H.obj y) (H.obj z)) (H.obj x) ⟶
    S'.tensorObj (H.obj x) (S'.tensorObj (H.obj y) (H.obj z))}
  {bP : S.tensorObj x (S.tensorObj y z) ⟶ S.tensorObj (S.tensorObj y z) x}
  {bP' : S.tensorObj (S.tensorObj y z) x ⟶ S.tensorObj x (S.tensorObj y z)}
  (nP : P ≫ H.χLeft y z x ≅ H.χRight x y z ≫ H.map bP)
  (nP' : P' ≫ H.χRight x y z ≅ H.χLeft y z x ≫ H.map bP')

/-- The trivialisation at once lies over one. -/
theorem overCell_tensorCell {T : P ≫ P' ≅ 𝟙 _} {τP : bP ≫ bP' ≅ 𝟙 _}
    (h : H.toPseudofunctor.OverCell (H.toPseudofunctor.compOver nP nP')
      (H.toPseudofunctor.idOver (H.χRight x y z)) T.hom τP.hom) :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (H.ωSquare x y z)
        (H.toPseudofunctor.compOver (H.toPseudofunctor.compOver nP nP') (assocInvOver H x y z)))
      (H.toPseudofunctor.idOver (H.χLeft x y z))
      (tensorCell S' _ _ _ T) (tensorCell S x y z τP) := by
  simp only [tensorCell, bicategoricalComp, BicategoricalCoherence.iso,
    Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  repeat' first
    | with_reducible exact Pseudofunctor.OverCell.refl _
    | with_reducible exact h
    | with_reducible exact (overCell_assocUnitOver _ _ _ _).inv
    | with_reducible exact Pseudofunctor.OverCell.associator_hom _ _ _
    | with_reducible exact Pseudofunctor.OverCell.associator_inv _ _ _
    | with_reducible exact Pseudofunctor.OverCell.leftUnitor_hom _
    | with_reducible exact Pseudofunctor.OverCell.leftUnitor_inv _
    | with_reducible exact Pseudofunctor.OverCell.rightUnitor_hom _
    | with_reducible exact Pseudofunctor.OverCell.rightUnitor_inv _
    | with_reducible apply Pseudofunctor.OverCell.comp
    | with_reducible apply Pseudofunctor.OverCell.whiskerLeft
    | with_reducible apply Pseudofunctor.OverCell.whiskerRight

variable {bxy : S.tensorObj x y ⟶ S.tensorObj y x} {byx : S.tensorObj y x ⟶ S.tensorObj x y}
  {hxy : S'.tensorObj (H.obj x) (H.obj y) ⟶ S'.tensorObj (H.obj y) (H.obj x)}
  {hyx : S'.tensorObj (H.obj y) (H.obj x) ⟶ S'.tensorObj (H.obj x) (H.obj y)}
  {nxy : hxy ≫ H.χApp y x ≅ H.χApp x y ≫ H.map bxy}
  {nyx : hyx ≫ H.χApp x y ≅ H.χApp y x ≫ H.map byx}
  {ty : hxy ≫ hyx ≅ 𝟙 _} {τy : bxy ≫ byx ≅ 𝟙 _}

/-- The trivialisation factor by factor lies over one. -/
theorem overCell_factorsCell
    {R : S'.assocApp (H.obj x) (H.obj y) (H.obj z) ≫ P ≫
        S'.assocApp (H.obj y) (H.obj z) (H.obj x) ≅
      S'.tensorHom hxy (𝟙 (H.obj z)) ≫ S'.assocApp (H.obj y) (H.obj x) (H.obj z) ≫
        S'.tensorHom (𝟙 (H.obj y)) f}
    {bR : S.assocApp x y z ≫ bP ≫ S.assocApp y z x ≅
      S.tensorHom bxy (𝟙 z) ≫ S.assocApp y x z ≫ S.tensorHom (𝟙 y) bf}
    {Q : S'.assocInvApp (H.obj y) (H.obj z) (H.obj x) ≫ P' ≫
        S'.assocInvApp (H.obj x) (H.obj y) (H.obj z) ≅
      S'.tensorHom (𝟙 (H.obj y)) g ≫ S'.assocInvApp (H.obj y) (H.obj x) (H.obj z) ≫
        S'.tensorHom hyx (𝟙 (H.obj z))}
    {bQ : S.assocInvApp y z x ≫ bP' ≫ S.assocInvApp x y z ≅
      S.tensorHom (𝟙 y) bg ≫ S.assocInvApp y x z ≫ S.tensorHom byx (𝟙 z)}
    (hR : H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (H.ωSquare x y z)
        (H.toPseudofunctor.compOver nP (H.ωSquare y z x)))
      (H.toPseudofunctor.compOver (H.tensorSquare nxy (H.toPseudofunctor.idOver (𝟙 (H.obj z))))
        (H.toPseudofunctor.compOver (H.ωSquare y x z)
          (H.tensorSquare (H.toPseudofunctor.idOver (𝟙 (H.obj y))) nf))) R.hom bR.hom)
    (hQ : H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (assocInvOver H y z x)
        (H.toPseudofunctor.compOver nP' (assocInvOver H x y z)))
      (H.toPseudofunctor.compOver (H.tensorSquare (H.toPseudofunctor.idOver (𝟙 (H.obj y))) ng)
        (H.toPseudofunctor.compOver (assocInvOver H y x z)
          (H.tensorSquare nyx (H.toPseudofunctor.idOver (𝟙 (H.obj z)))))) Q.hom bQ.hom)
    (hy : H.toPseudofunctor.OverCell (H.toPseudofunctor.compOver nxy nyx)
      (H.toPseudofunctor.idOver (H.χApp x y)) ty.hom τy.hom)
    (hz : H.toPseudofunctor.OverCell (H.toPseudofunctor.compOver nf ng)
      (H.toPseudofunctor.idOver (H.χApp x z)) t.hom τ.hom) :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (H.ωSquare x y z)
        (H.toPseudofunctor.compOver (H.toPseudofunctor.compOver nP nP') (assocInvOver H x y z)))
      (H.toPseudofunctor.idOver (H.χLeft x y z))
      (factorsCell R Q ty t) (factorsCell bR bQ τy τ) := by
  simp only [factorsCell, bicategoricalComp, BicategoricalCoherence.iso,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  repeat' first
    | with_reducible exact Pseudofunctor.OverCell.refl _
    | with_reducible exact overCell_leftDouble _ hz
    | with_reducible exact overCell_rightDouble _ hy
    | with_reducible exact hR
    | with_reducible exact hQ
    | with_reducible exact overCell_assocUnitOver _ _ _ _
    | with_reducible exact (overCell_assocUnitOver _ _ _ _).inv
    | with_reducible exact Pseudofunctor.OverCell.associator_hom _ _ _
    | with_reducible exact Pseudofunctor.OverCell.associator_inv _ _ _
    | with_reducible exact Pseudofunctor.OverCell.leftUnitor_hom _
    | with_reducible exact Pseudofunctor.OverCell.leftUnitor_inv _
    | with_reducible exact Pseudofunctor.OverCell.rightUnitor_hom _
    | with_reducible exact Pseudofunctor.OverCell.rightUnitor_inv _
    | with_reducible apply Pseudofunctor.OverCell.comp
    | with_reducible apply Pseudofunctor.OverCell.whiskerLeft
    | with_reducible apply Pseudofunctor.OverCell.whiskerRight

end Product

end FarTopology.Fusion.Descent
