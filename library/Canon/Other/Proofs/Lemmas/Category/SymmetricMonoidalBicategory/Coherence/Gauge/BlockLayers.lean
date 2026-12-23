import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.PairBlock

/-!
# An inserted pair commutes with moving a factor to the front of another

Two pairs are inserted; in the layer of the first pair's bracketing, moving the second past the
first is the exchange of the product of the first with the second. The 1-morphisms of both pairs
pass this exchange by the naturality of exchanges.

## Main definitions

* `coevPullSquare`: the passage of a pair's 1-morphism past both members of another pair.

## Main results

* `blockPull_coevPull`: the bracketing layer commutes with the pair that passes.
* `coevBracketNat_eq`: the interchange of an inserted pair is an interchange and an associator.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory BicatSquare

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a b : M}
  (c : unit ⟶ tensorObj a b)

/-- The 1-morphism of a pair tensored in front, and the bracketing behind it. -/
abbrev coevBracket (z : M) : tensorObj unit z ⟶ tensorObj a (tensorObj b z) :=
  tensorHom c (𝟙 z) ≫ (associator a b z).hom

/-- The square of `coevBracket` in the factor behind the pair. -/
abbrev coevBracketNat {z z' : M} (h : z ⟶ z') :
    BicatSquare (coevBracket c z) (coevBracket c z') (tensorHom (𝟙 unit) h)
      (tensorHom (𝟙 a) (tensorHom (𝟙 b) h)) :=
  BicatSquare.paste
    (BicatSquare.tensor
      (λ_ c ≪≫ (ρ_ c).symm ≪≫ whiskerLeftIso c (tensorId a b).symm :
        BicatSquare c c (𝟙 unit) (tensorHom (𝟙 a) (𝟙 b)))
      (BicatSquare.id h))
    (associatorNat (𝟙 a) (𝟙 b) h)

/-- A pair's 1-morphism passes both members of another pair. -/
def coevPullSquare {p : M} (c : unit ⟶ p) (a b z : M) :
    BicatSquare (pullPair unit a b z) (pullPair p a b z)
      (tensorHom (𝟙 a) (tensorHom (𝟙 b) (tensorHom c (𝟙 z))))
      (tensorHom c (𝟙 (tensorObj a (tensorObj b z)))) :=
  BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (coevPassSquare c b z))
    (coevPassSquare c a (tensorObj b z))

/-- The passage as a change of sides of the square of exchanges. -/
theorem coevPassSquare_eq {p : M} (c : unit ⟶ p) (x z : M) :
    coevPassSquare c x z =
      BicatSquare.changeSides (Iso.refl _) (tensorIso (Iso.refl c) (tensorId x z))
        (swapHeadNat (𝟙 x) c (𝟙 z)) := by
  ext
  simp [coevPassSquare]

/-- The passage of a pair is the square of exchanges at any 1-morphisms isomorphic to
identities. -/
theorem isNatural_coevPassSquare {q : M} (c : unit ⟶ q) {x z : M} {f : x ⟶ x} {k : z ⟶ z}
    (p : f ≅ 𝟙 x) (r : k ≅ 𝟙 z) :
    BicatSquare.IsNatural (swapHeadNat f c k) (coevPassSquare c x z)
      (tensorIso p (tensorIso (Iso.refl c) r)).hom
      (tensorIso (Iso.refl c) (tensorIso p r ≪≫ tensorId x z)).hom := by
  rw [coevPassSquare_eq]
  have h := (swapHeadNat_natural p.hom (𝟙 c) r.hom).trans
    (BicatSquare.isNatural_changeSides (swapHeadNat (𝟙 x) c (𝟙 z)) (Iso.refl _)
      (tensorIso (Iso.refl c) (tensorId x z)))
  convert h using 1
  · simp
  · simp only [PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.trans_hom, Iso.refl_hom]
    erw [← HomFunctor.tensorHom₂_comp]
    simp

/-- The bracketing layer commutes with a pair which passes it. -/
theorem blockPull_coevPull {p : M} (c : unit ⟶ p) (a b z : M) :
    BicatSquare.IsNatural
      (BicatSquare.comp (coevPassSquare c (tensorObj a b) z) (blockPull p a b z))
      (BicatSquare.comp (blockPull unit a b z) (coevPullSquare c a b z))
      (associatorNatThird a b (tensorHom c (𝟙 z))).hom
      (interchange c (associator a b z).hom).hom := by
  let A := associatorNat (𝟙 a) (𝟙 b) (tensorHom c (𝟙 z))
  let T := BicatSquare.tensor (BicatSquare.id c) (associatorNat (𝟙 a) (𝟙 b) (𝟙 z))
  have k := BicatSquare.IsNatural.inv_cells (p := A.symm) (q := T.symm)
    (BicatSquare.IsCompatible.rotate (blockPull_natural c (𝟙 z)))
  have hs := (BicatSquare.IsNatural.inv_cells
      (isNatural_coevPassSquare c (tensorId a b) (Iso.refl (𝟙 z)))).comp
    (BicatSquare.isNatural_refl (blockPull p a b z))
  have hb := (BicatSquare.isNatural_id (𝟙 (𝟙 a))).tensor
    (isNatural_coevPassSquare c (Iso.refl (𝟙 b)) (Iso.refl (𝟙 z)))
  have ha := isNatural_coevPassSquare c (z := tensorObj b z) (Iso.refl (𝟙 a)) (tensorId b z)
  have hν : BicatSquare.IsNatural (pullPairNat c (𝟙 z) a b) (coevPullSquare c a b z) _ _ :=
    hb.paste (r := (tensorIso (Iso.refl c)
      (tensorIso (Iso.refl (𝟙 a)) (tensorId b z) ≪≫ tensorId a _)).hom) (by
      convert ha using 1
      simp
      congr 3
      erw [tensor.map₂_id]
      exact Category.id_comp _)
  convert hs.trans (k.trans ((BicatSquare.isNatural_refl (blockPull unit a b z)).comp hν)) using 1
  · simp [A]
    repeat' erw [tensor.map₂_id]
    erw [HomFunctor.tensorHom₂_id, Bicategory.whiskerLeft_id, Category.comp_id]
  · simp [T, isTransformation.associatorNat_id']
    have k₁ := HomFunctor.tensorComp_natural (𝟙 c)
      ((tensorId (tensorObj a b) z).inv ≫ tensorHom₂ (tensorId a b).inv (𝟙 (𝟙 z)))
      (𝟙 (𝟙 p)) (𝟙 (associator a b z).hom)
    have k₂ := HomFunctor.tensorComp_natural (𝟙 (𝟙 unit)) (𝟙 (associator a b z).hom) (𝟙 c)
      (tensorHom₂ (𝟙 (𝟙 a)) (tensorId b z).hom ≫ (tensorId a (tensorObj b z)).hom)
    simp only [HomFunctor.tensorHom₂_id, id_whiskerRight, Category.id_comp,
      Bicategory.whiskerLeft_id, Category.comp_id] at k₁ k₂
    rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq] at k₂
    simp only [Iso.symm_hom, Iso.symm_inv] at k₁ k₂
    erw [reassoc_of% k₁, k₂]
    congr 1
    erw [← tensor.map₂_comp_assoc, ← tensor.map₂_comp_assoc]
    congr 1
    congr 1
    refine Prod.hom_ext ?_ ?_
    · simp
    · have h₁ := (tensorIso (tensorId a b) (Iso.refl (𝟙 z))).inv_hom_id
      have h₂ := (tensorIso (Iso.refl (𝟙 a)) (tensorId b z)).inv_hom_id
      simp
      erw [← comp_whiskerRight_assoc (tensor.map₂ _) (tensor.map₂ _), h₁]
      rw [id_whiskerRight, Category.id_comp, ← comp_whiskerRight_assoc, Iso.inv_hom_id]
      erw [← Bicategory.whiskerLeft_comp_assoc _ (tensor.map₂ _) (tensor.map₂ _), h₂]
      simp

/-- The interchange of an inserted pair is an interchange and an associator. -/
theorem coevBracketNat_eq {z z' : M} (h : z ⟶ z') :
    (coevBracketNat c h).hom =
      (α_ _ _ _).inv ≫ (interchange c h).inv ▷ (associator a b z').hom ≫ (α_ _ _ _).hom ≫
        tensorHom c (𝟙 z) ◁ (associatorNatThird a b h).hom ≫ (α_ _ _ _).inv := by
  simp [coevBracketNat]
  have hn : tensor.map₂ (Prod.mkHom ((λ_ c).hom ≫ (ρ_ c).inv) ((ρ_ h).hom ≫ (λ_ h).inv)) ≫
      (tensor.mapComp (Prod.mkHom c (𝟙 z)) (Prod.mkHom (𝟙 (tensorObj a b)) h)).hom ≫
        tensorHom c (𝟙 z) ◁ tensor.map₂ (Prod.mkHom (tensorId a b).inv (𝟙 h)) =
      tensor.map₂ (Prod.mkHom ((λ_ c).hom ≫ (ρ_ c).inv ≫ c ◁ (tensorId a b).inv)
          ((ρ_ h).hom ≫ (λ_ h).inv)) ≫
        (tensor.mapComp (Prod.mkHom c (𝟙 z))
          (Prod.mkHom (tensorHom (𝟙 a) (𝟙 b)) h)).hom := by
    have k := HomFunctor.tensorComp_natural (𝟙 c) (𝟙 (𝟙 z)) (tensorId a b).inv (𝟙 h)
    simp only [HomFunctor.tensorHom₂_id, id_whiskerRight, Category.id_comp,
      Bicategory.whiskerLeft_id] at k
    rw [← Iso.eq_comp_inv] at k
    simp only [Iso.symm_hom, Iso.symm_inv] at k
    rw [k]
    simp
    erw [← tensor.map₂_comp_assoc]
    simp
  congr 1
  simp only [← comp_whiskerRight_assoc, ← hn]
  simp

end Canon.SymmetricMonoidalBicategoryData
