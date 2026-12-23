import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.BraidBlocks
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.FurtherFactor.Head

/-!
# An exchange of later factors past two further factors

The square carrying an exchange of the last two of three factors past a further factor, tensored
with a fifth object, agrees with the square at the product of the last two factors.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory HomFunctor

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- A square tensored with an identity square on the left, transposed. -/
theorem tensor_id_left_symm {p p' q q' : M} {u : p ⟶ q} {v : p' ⟶ q'} {f : p ⟶ p'}
    {g : q ⟶ q'} (a : M) (s : BicatSquare u v f g) :
    (BicatSquare.tensor (BicatSquare.id (𝟙 a)) s).symm =
      BicatSquare.tensor (u := 𝟙 a) (v := 𝟙 a) (f := 𝟙 a) (g := 𝟙 a) (u' := f) (v' := g)
        (f' := u) (g' := v) (BicatSquare.id (𝟙 a)) s.symm := by
  ext
  simp [unitors_equal]

/-- Inserted inverse associators, tensored with an identity. -/
theorem tensor_id_exchangeSquare (b c d e : M) :
    BicatSquare.tensor (exchangeSquare b c d) (BicatSquare.id (𝟙 e)) =
      BicatSquare.changeSides (Iso.refl _)
        (comp₃TensorRight (associator b c d).inv (tensorHom (braiding b c) (𝟙 d))
          (associator c b d).hom e)
        ((λ_ _).symm ≪≫
          whiskerRightIso ((WeakInverse.ofEquivalence (associator b c d)).tensorRight e).unit _ ≪≫
          α_ _ _ _) := by
  let F := SymmetricMonoidalHomomorphism.rightTensoring (M := M) e
  ext
  simp only [tensor_id_eq_map, BicatSquare.mapPseudofunctor_hom, ← rightTensoring_mapId]
  change (F.mapComp (tensorHom (braiding b c) (𝟙 d)) (associator c b d).hom).inv ≫
      F.map₂ (exchangeSquare b c d).hom ≫
        (F.mapComp (associator b c d).hom (swapHead b c d)).hom =
    (BicatSquare.changeSides (Iso.refl _)
      (whiskerLeftIso _ (F.mapComp (tensorHom (braiding b c) (𝟙 d)) (associator c b d).hom).symm ≪≫
        (F.mapComp (associator b c d).inv _).symm)
      ((λ_ _).symm ≪≫ whiskerRightIso ((F.mapId _).symm ≪≫
        F.map₂Iso (associator b c d).unit ≪≫ F.mapComp _ _) _ ≪≫ α_ _ _ _)).hom
  simp [exchangeSquare, BicatSquare.map₂_leftUnitor_inv, BicatSquare.map₂_associator_inv]
  let m := F.mapComp (tensorHom (braiding b c) (𝟙 d)) (associator c b d).hom
  let x := F.map (tensorHom (braiding b c) (𝟙 d) ≫ (associator c b d).hom)
  let g := F.map (tensorHom (braiding b c) (𝟙 d)) ≫ F.map (associator c b d).hom
  let u := F.mapId (tensorObj (tensorObj b c) d)
  let n := F.mapComp (associator b c d).inv
    (tensorHom (braiding b c) (𝟙 d) ≫ (associator c b d).hom)
  let p := F.mapComp (associator b c d).hom (associator b c d).inv
  calc
    _ = 𝟙 g ⊗≫ m.inv ⊗≫ (u.inv ▷ x ≫ F.map (𝟙 _) ◁ m.hom) ⊗≫
          F.map₂ (associator b c d).unit.hom ▷ g ⊗≫
          (F.map ((associator b c d).hom ≫ (associator b c d).inv) ◁ m.inv ≫ p.hom ▷ x) ⊗≫
          F.map (associator b c d).hom ◁ n.inv ⊗≫
            𝟙 (F.map (associator b c d).hom ≫ F.map (swapHead b c d)) := by
      dsimp only [m, x, g, u, n, p]; bicategory
    _ = 𝟙 g ⊗≫ (m.inv ≫ m.hom) ⊗≫ u.inv ▷ g ⊗≫
          F.map₂ (associator b c d).unit.hom ▷ g ⊗≫ p.hom ▷ g ⊗≫
          F.map (associator b c d).hom ◁ F.map (associator b c d).inv ◁ m.inv ⊗≫
          F.map (associator b c d).hom ◁ n.inv ⊗≫
            𝟙 (F.map (associator b c d).hom ≫ F.map (swapHead b c d)) := by
      rw [← whisker_exchange, whisker_exchange (θ := m.inv)]
      dsimp only [m, x, g, u, n, p]; bicategory
    _ = _ := by
      rw [Iso.inv_hom_id]
      dsimp only [m, x, g, u, n, p]; bicategory

/-- The exchange of the middle two of four factors, past a fifth. -/
abbrev furtherTail (a b c d e : M) :
    BicatSquare (tensorHom (tensorHom (𝟙 a) (swapHead b c d)) (𝟙 e))
      (tensorHom (𝟙 a) (swapHead b c (tensorObj d e))) (furtherChart a b c d e)
      (furtherChart a c b d e) :=
  BicatSquare.comp (v := tensorHom (𝟙 a) (tensorHom (swapHead b c d) (𝟙 e)))
    (associatorNatSecond a (swapHead b c d) e).symm
    (BicatSquare.tensor (u := 𝟙 a) (v := 𝟙 a) (f := 𝟙 a) (g := 𝟙 a)
      (u' := tensorHom (swapHead b c d) (𝟙 e)) (v' := swapHead b c (tensorObj d e))
      (f' := chartTriple b c d e) (g' := chartTriple c b d e)
      (BicatSquare.id (𝟙 a)) (chartTripleHead b c d e).symm)

/-- The exchange of the last two of three factors is carried past two further factors. -/
theorem isCompatible_chartTripleTail_further (a b c d e : M) :
    BicatSquare.IsCompatible
      (BicatSquare.paste
        (u := tensorHom (tensorHom (tensorHom (𝟙 a) (braiding b c)) (𝟙 d)) (𝟙 e))
        (v := tensorHom (tensorHom (𝟙 a) (braiding b c)) (𝟙 (tensorObj d e)))
        (associatorNatFirst (tensorHom (𝟙 a) (braiding b c)) d e).symm (furtherFace a c b d e))
      (BicatSquare.paste (furtherFace a b c d e) (furtherTail a b c d e))
      (BicatSquare.tensor (chartTripleTail a b c d) (BicatSquare.id (𝟙 e)))
      (chartTripleTail a b c (tensorObj d e)) := by
  let β := braiding b c
  have hA := (pentagonator_natural_second a β d e).flip
  rw [BicatSquare.paste_symm, tensor_id_left_symm] at hA
  have hU := (isCompatible_associatorNat_squares (BicatSquare.id (𝟙 a)) (exchangeSquare b c d)
    (BicatSquare.id (𝟙 e))).flip
  have hj : BicatSquare.IsCompatible _ _ _ _ :=
    (BicatSquare.IsNatural.inv_cells
      (p := ((WeakInverse.ofEquivalence (associator b c d)).tensorRight e).unit.symm)
      (q := (associator b c (tensorObj d e)).unit.symm)
      (BicatSquare.isNatural_comp_invert
        (u := (associator (tensorObj b c) d e).hom) (v := chartTriple b c d e)
        (f := tensorHom (associator b c d).hom (𝟙 e))
        (g := (associator b c (tensorObj d e)).hom) (pentagonator b c d e)
        ((WeakInverse.ofEquivalence (associator b c d)).tensorRight e)
        (.ofEquivalence (associator b c (tensorObj d e))) (by
          convert isZigzag_cancelTensorRight (isZigzag_equivalence (associator b c d)) e using 1
          ext; simp))).isCompatible_symm
      (p := ((WeakInverse.ofEquivalence (associator b c d)).tensorRight e).unit)
      (q := (associator b c (tensorObj d e)).unit)
  rw [BicatSquare.comp_symm] at hj
  have hK := (BicatSquare.IsCompatible.insertUnit
      (i := (WeakInverse.ofEquivalence (associator b c d)).tensorRight e)
      (I := WeakInverse.ofEquivalence (associator b c (tensorObj d e)))
      (f := tensorHom (tensorHom β (𝟙 d)) (𝟙 e)) (F := tensorHom β (𝟙 (tensorObj d e)))
      (v := tensorHom (associator c b d).hom (𝟙 e))
      (V := (associator c b (tensorObj d e)).hom)
      (associatorNatFirst β d e).symm (pentagonator c b d e).symm hj).changeFaces
    (BicatSquare.isCompatible_refl _) (isCompatible_chartTripleHead_symm b c d e)
  rw [← tensor_id_exchangeSquare, BicatSquare.changeSides_refl] at hK
  have hB := hU.comp (isCompatible_tensor_faces
    (BicatSquare.isCompatible_id_faces (BicatSquare.id (𝟙 a))) hK)
  rw [← BicatSquare.comp_paste, ← BicatSquare.comp_paste] at hB
  exact (hA.pasteFaces hB).changeEdge
    (isCompatible_compTensorRight (associatorNatSecond a β d)
      (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (exchangeSquare b c d)) (𝟙 e))

end Canon.SymmetricMonoidalBicategoryData
