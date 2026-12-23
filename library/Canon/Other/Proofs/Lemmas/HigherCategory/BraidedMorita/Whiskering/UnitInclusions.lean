import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.IdentityComposition
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Whiskering.TripleProjection

/-!
# Inclusions of the factors of triples

The inclusions of the factors into pairs and triples, followed by monoidal functors on some of
the factors, agree monoidally with the inclusions into the images.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.6.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

section

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- Two copies of the unit comparison of a monoidal functor, multiplied. -/
theorem εε_μ_map_leftUnitor (F : C ⥤ D) [F.Monoidal] :
    (ε F ⊗ₘ ε F) ≫ μ F (𝟙_ C) (𝟙_ C) ≫ F.map (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ D)).hom ≫ ε F := by
  rw [tensorHom_def', Category.assoc, ← Functor.LaxMonoidal.left_unitality]
  exact leftUnitor_naturality _

end

section

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {Y : Type u₂} [Category.{v₂} Y] [MonoidalCategory Y]
  {Q : Type u₃} [Category.{v₃} Q] [MonoidalCategory Q]
  (G : Y ⥤ Q) [G.Monoidal]

/-- Including a first factor into pairs is including it and applying a monoidal functor to the
second factor. -/
def inclLeftProdIso : inclLeft C Q ≅ inclLeft C Y ⋙ (𝟭 C).prod G :=
  NatIso.ofComponents (fun c ↦ (Iso.refl c).prod (Functor.Monoidal.εIso G)) fun {c c'} f ↦ by
    refine Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm) ?_
    change 𝟙 _ ≫ ε G = ε G ≫ G.map (𝟙 _)
    simp

/-- The identification of inclusions of a first factor is monoidal. -/
instance inclLeftProdIso_isMonoidal :
    NatTrans.IsMonoidal (inclLeftProdIso (C := C) G).hom where
  unit := by
    simp only [Functor.LaxMonoidal.comp_ε, incl_ε.1]
    refine Prod.ext ?_ ?_
    · change 𝟙 (𝟙_ C) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
      simp
    · change 𝟙 (𝟙_ Q) ≫ ε G = ε G ≫ G.map (𝟙 (𝟙_ Y))
      simp
  tensor X X' := by
    simp only [Functor.LaxMonoidal.comp_μ,
      (incl_μ X X' (𝟙_ Q) (𝟙_ Q)).1, (incl_μ X X' (𝟙_ Y) (𝟙_ Y)).1]
    refine Prod.ext ?_ ?_
    · change 𝟙 (X ⊗ X') ≫ 𝟙 _ = (𝟙 X ⊗ₘ 𝟙 X') ≫ 𝟙 (X ⊗ X') ≫ 𝟙 (X ⊗ X')
      simp
    · change (λ_ (𝟙_ Q)).hom ≫ ε G = (ε G ⊗ₘ ε G) ≫ μ G _ _ ≫ G.map (λ_ (𝟙_ Y)).hom
      exact (εε_μ_map_leftUnitor G).symm

/-- Including a second factor and applying a monoidal functor to it is applying the functor and
including its value. -/
def inclRightProdIso : inclRight C Y ⋙ (𝟭 C).prod G ≅ G ⋙ inclRight C Q :=
  NatIso.ofComponents (fun y ↦ (Iso.refl (𝟙_ C)).prod (Iso.refl (G.obj y))) fun {y y'} f ↦ by
    refine Prod.ext ?_ ((Category.comp_id _).trans (Category.id_comp _).symm)
    exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The identification of inclusions of a second factor is monoidal. -/
instance inclRightProdIso_isMonoidal :
    NatTrans.IsMonoidal (inclRightProdIso (C := C) G).hom where
  unit := by
    simp only [Functor.LaxMonoidal.comp_ε, incl_ε.2]
    refine Prod.ext ?_ ?_
    · change (𝟙 (𝟙_ C) ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 (𝟙_ C)
      simp
    · change (ε G ≫ G.map (𝟙 (𝟙_ Y))) ≫ 𝟙 _ = 𝟙 (𝟙_ Q) ≫ ε G
      simp
  tensor X X' := by
    simp only [Functor.LaxMonoidal.comp_μ,
      (incl_μ (𝟙_ C) (𝟙_ C) X X').2, (incl_μ (𝟙_ C) (𝟙_ C) (G.obj X) (G.obj X')).2]
    refine Prod.ext ?_ ?_
    · change (𝟙 (𝟙_ C ⊗ 𝟙_ C) ≫ (λ_ _).hom) ≫ 𝟙 _ =
        (𝟙 (𝟙_ C) ⊗ₘ 𝟙 (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom ≫ 𝟙 _
      simp
    · change (μ G X X' ≫ G.map (𝟙 (X ⊗ X'))) ≫ 𝟙 _ =
        (𝟙 (G.obj X) ⊗ₘ 𝟙 (G.obj X')) ≫ 𝟙 _ ≫ μ G X X'
      simp

end

section

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {G : Type u₃} [Category.{v₃} G] [MonoidalCategory G]
  {P : Type u₄} [Category.{v₄} P] [MonoidalCategory P]
  (p : C × D ⥤ P) [p.Monoidal]

/-- The projection of triples to pairs by a monoidal functor on the first two factors. -/
abbrev tripleBox : C × (D × G) ⥤ P × G :=
  prodLeftBracket C D G ⋙ p.prod (𝟭 G)

/-- The first factor of triples, projected to pairs. -/
def inclFirstIso :
    inclLeft C (D × G) ⋙ tripleBox p ≅ (inclLeft C D ⋙ p) ⋙ inclLeft P G :=
  NatIso.ofComponents (fun c ↦ (Iso.refl _).prod (Iso.refl _)) fun {c c'} f ↦ by
    refine Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm) ?_
    exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The identification of the first factor of triples is monoidal. -/
instance inclFirstIso_isMonoidal : NatTrans.IsMonoidal (inclFirstIso (G := G) p).hom where
  unit := by
    simp only [Functor.LaxMonoidal.comp_ε, incl_ε.1]
    refine Prod.ext ?_ ?_
    · change ((ε p ≫ p.map (𝟙 (𝟙_ C, 𝟙_ D))) ≫ p.map (𝟙 (𝟙_ C) ×ₘ 𝟙 (𝟙_ D))) ≫ 𝟙 _ =
        𝟙 (𝟙_ P) ≫ ε p ≫ p.map (𝟙 (𝟙_ C) ×ₘ 𝟙 (𝟙_ D))
      simp
    · change ((𝟙 (𝟙_ G) ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 (𝟙_ G) ≫ 𝟙 _
      simp
  tensor X X' := by
    simp only [Functor.LaxMonoidal.comp_μ,
      (incl_μ X X' (𝟙_ (D × G)) (𝟙_ (D × G))).1, (incl_μ X X' (𝟙_ D) (𝟙_ D)).1,
      (incl_μ ((inclLeft C D ⋙ p).obj X) ((inclLeft C D ⋙ p).obj X') (𝟙_ G) (𝟙_ G)).1]
    refine Prod.ext ?_ ?_
    · change ((μ p (X, 𝟙_ D) (X', 𝟙_ D) ≫ p.map (𝟙 (X ⊗ X', 𝟙_ D ⊗ 𝟙_ D))) ≫
          p.map (𝟙 (X ⊗ X') ×ₘ (λ_ (𝟙_ D)).hom)) ≫ 𝟙 _ =
        (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _ ≫
          μ p (X, 𝟙_ D) (X', 𝟙_ D) ≫ p.map (𝟙 (X ⊗ X') ×ₘ (λ_ (𝟙_ D)).hom)
      simp
    · change ((𝟙 (𝟙_ G ⊗ 𝟙_ G) ≫ 𝟙 _) ≫ (λ_ (𝟙_ G)).hom) ≫ 𝟙 _ =
        (𝟙 _ ⊗ₘ 𝟙 _) ≫ (λ_ (𝟙_ G)).hom ≫ 𝟙 _
      simp

/-- The second factor of triples, projected to pairs. -/
def inclSecondIso :
    (inclLeft D G ⋙ inclRight C (D × G)) ⋙ tripleBox p ≅ (inclRight C D ⋙ p) ⋙ inclLeft P G :=
  NatIso.ofComponents (fun d ↦ (Iso.refl _).prod (Iso.refl _)) fun {d d'} f ↦ by
    refine Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm) ?_
    exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The identification of the second factor of triples is monoidal. -/
instance inclSecondIso_isMonoidal : NatTrans.IsMonoidal (inclSecondIso (G := G) p).hom where
  unit := by
    simp only [Functor.LaxMonoidal.comp_ε, incl_ε.1, incl_ε.2]
    refine Prod.ext ?_ ?_
    · change ((ε p ≫ p.map (𝟙 (𝟙_ C, 𝟙_ D))) ≫
          p.map ((𝟙 (𝟙_ C) ≫ 𝟙 _) ×ₘ (𝟙 (𝟙_ D) ≫ 𝟙 _))) ≫ 𝟙 _ =
        𝟙 (𝟙_ P) ≫ ε p ≫ p.map (𝟙 (𝟙_ C) ×ₘ 𝟙 (𝟙_ D))
      simp
    · change ((𝟙 (𝟙_ G) ≫ 𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 (𝟙_ G) ≫ 𝟙 _
      simp
  tensor X X' := by
    simp only [Functor.LaxMonoidal.comp_μ,
      (incl_μ (𝟙_ C) (𝟙_ C) ((inclLeft D G).obj X) ((inclLeft D G).obj X')).2,
      (incl_μ (𝟙_ C) (𝟙_ C) X X').2, (incl_μ X X' (𝟙_ G) (𝟙_ G)).1,
      (incl_μ ((inclRight C D ⋙ p).obj X) ((inclRight C D ⋙ p).obj X') (𝟙_ G) (𝟙_ G)).1]
    refine Prod.ext ?_ ?_
    · change ((μ p (𝟙_ C, X) (𝟙_ C, X') ≫ p.map (𝟙 (𝟙_ C ⊗ 𝟙_ C, X ⊗ X'))) ≫
          p.map (((λ_ (𝟙_ C)).hom ≫ 𝟙 _) ×ₘ (𝟙 (X ⊗ X') ≫ 𝟙 _))) ≫ 𝟙 _ =
        (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _ ≫
          μ p (𝟙_ C, X) (𝟙_ C, X') ≫ p.map ((λ_ (𝟙_ C)).hom ×ₘ 𝟙 (X ⊗ X'))
      simp
    · change ((𝟙 (𝟙_ G ⊗ 𝟙_ G) ≫ 𝟙 _) ≫ 𝟙 _ ≫ (λ_ (𝟙_ G)).hom) ≫ 𝟙 _ =
        (𝟙 _ ⊗ₘ 𝟙 _) ≫ (λ_ (𝟙_ G)).hom ≫ 𝟙 _
      simp

/-- The last factor of triples, projected to pairs. -/
def inclThirdIso :
    inclRight P G ≅ (inclRight D G ⋙ inclRight C (D × G)) ⋙ tripleBox p :=
  NatIso.ofComponents (fun g ↦ (Functor.Monoidal.εIso p).prod (Iso.refl g)) fun {g g'} f ↦ by
    refine Prod.ext ?_ ((Category.comp_id _).trans (Category.id_comp _).symm)
    change 𝟙 _ ≫ ε p = ε p ≫ p.map (𝟙 _)
    simp

/-- The identification of the last factor of triples is monoidal. -/
instance inclThirdIso_isMonoidal : NatTrans.IsMonoidal (inclThirdIso (G := G) p).hom where
  unit := by
    simp only [Functor.LaxMonoidal.comp_ε, incl_ε.2]
    refine Prod.ext ?_ ?_
    · change 𝟙 (𝟙_ P) ≫ ε p =
        (ε p ≫ p.map (𝟙 (𝟙_ C, 𝟙_ D))) ≫ p.map ((𝟙 (𝟙_ C) ≫ 𝟙 _) ×ₘ (𝟙 (𝟙_ D) ≫ 𝟙 _))
      simp
    · change 𝟙 (𝟙_ G) ≫ 𝟙 _ = (𝟙 (𝟙_ G) ≫ 𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _
      simp
  tensor X X' := by
    simp only [Functor.LaxMonoidal.comp_μ,
      (incl_μ (𝟙_ C) (𝟙_ C) ((inclRight D G).obj X) ((inclRight D G).obj X')).2,
      (incl_μ (𝟙_ D) (𝟙_ D) X X').2, (incl_μ (𝟙_ P) (𝟙_ P) X X').2]
    refine Prod.ext ?_ ?_
    · change (λ_ (𝟙_ P)).hom ≫ ε p = (ε p ⊗ₘ ε p) ≫
        (μ p (𝟙_ C, 𝟙_ D) (𝟙_ C, 𝟙_ D) ≫ p.map (𝟙 (𝟙_ C ⊗ 𝟙_ C, 𝟙_ D ⊗ 𝟙_ D))) ≫
          p.map (((λ_ (𝟙_ C)).hom ≫ 𝟙 _) ×ₘ (𝟙 _ ≫ (λ_ (𝟙_ D)).hom))
      simp only [Category.comp_id, Category.id_comp]
      refine Eq.trans (εε_μ_map_leftUnitor p).symm (congrArg (_ ≫ ·) (congrArg (· ≫ _) ?_))
      exact ((congrArg (_ ≫ ·) (p.map_id _)).trans (Category.comp_id _)).symm
    · change 𝟙 (X ⊗ X') ≫ 𝟙 _ = (𝟙 X ⊗ₘ 𝟙 X') ≫ (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _
      simp

end

end Canon
