import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.OfIso
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.AlgebraComposite.Monoidal

/-!
# The middle category in a balanced product of two central algebras

The balancing at the units identifies the two images of the middle category in the balanced
product; the identification is monoidal, respects the half-braidings, and gives back the balancing.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.6.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon

universe w v u

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X Y W : C}

/-- Crossing a central object past the unit, under a morphism out of its tensor product. -/
theorem crossBack_middle (h : HalfBraiding X) (m : X ⊗ Y ⟶ W) :
    ((X ◁ (λ_ Y).inv ≫ (α_ X (𝟙_ C) Y).inv) ≫
        ((λ_ X).inv ▷ 𝟙_ C ≫ crossBack h (𝟙_ C) (𝟙_ C)) ▷ Y ≫
          ((α_ (𝟙_ C ⊗ 𝟙_ C) X Y).hom ≫ (𝟙_ C ⊗ 𝟙_ C) ◁ m)) ≫ (λ_ (𝟙_ C)).hom ▷ W =
      m ≫ (λ_ W).inv := by
  simp only [crossBack, DrinfeldCenter.halfBraiding_unit]
  monoidal

/-- Crossing a central object over the unit, behind the inverse of a morphism out of the tensor
product. -/
theorem crossOver_middle (h : HalfBraiding Y) (e : W ≅ X ⊗ Y) :
    ((e.hom ▷ (𝟙_ C ⊗ 𝟙_ C) ≫ (α_ X Y (𝟙_ C ⊗ 𝟙_ C)).hom) ≫
        X ◁ (crossOver h (𝟙_ C) (𝟙_ C) ≫ 𝟙_ C ◁ (ρ_ Y).hom) ≫
          (α_ X (𝟙_ C) Y).inv ≫ (ρ_ X).hom ▷ Y) ≫ e.inv =
      W ◁ (λ_ (𝟙_ C)).hom ≫ (ρ_ W).hom := by
  have q : ((α_ X Y (𝟙_ C ⊗ 𝟙_ C)).hom ≫
        X ◁ (crossOver h (𝟙_ C) (𝟙_ C) ≫ 𝟙_ C ◁ (ρ_ Y).hom) ≫
          (α_ X (𝟙_ C) Y).inv ≫ (ρ_ X).hom ▷ Y) =
      (X ⊗ Y) ◁ (λ_ (𝟙_ C)).hom ≫ (ρ_ (X ⊗ Y)).hom := by
    simp only [crossOver, DrinfeldCenter.halfBraiding_unit]
    monoidal
  simp only [Category.assoc] at q ⊢
  rw [reassoc_of% q, ← rightUnitor_naturality, whisker_exchange_assoc,
    ← comp_whiskerRight_assoc, e.hom_inv_id, id_whiskerRight, Category.id_comp]

variable {T : Type u} [Category.{v} T] [MonoidalCategory T] (F : C ⥤ T) [F.Monoidal]

/-- A morphism between values of a monoidal functor, moved across a tensor decomposition. -/
theorem map_split_chain {x₀ v' x y y' z w w₀ : C} {t : F.obj y ⟶ F.obj y'}
    {X₁ : F.obj (y ⊗ z) ⟶ F.obj (y' ⊗ z)} {p : y' ⊗ z ⟶ w}
    {X₂ : F.obj (x ⊗ y ⊗ z) ⟶ F.obj (x ⊗ w)} (a : x₀ ⟶ v' ⊗ z) (φ : v' ⟶ x ⊗ y)
    (q : x ⊗ w ⟶ w₀) (ht : t ▷ F.obj z ≫ μ F y' z = μ F y z ≫ X₁)
    (hX : F.obj x ◁ (X₁ ≫ F.map p) ≫ μ F x w = μ F x (y ⊗ z) ≫ X₂) :
    (F.map a ≫ δ F v' z) ≫ ((F.map φ ≫ δ F x y) ▷ F.obj z ≫
        (α_ (F.obj x) (F.obj y) (F.obj z)).hom ≫
          F.obj x ◁ (t ▷ F.obj z ≫ μ F y' z ≫ F.map p)) ≫ μ F x w ≫ F.map q =
      F.map (a ≫ φ ▷ z ≫ (α_ x y z).hom) ≫ X₂ ≫ F.map q := by
  rw [reassoc_of% ht, MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc, reassoc_of% hX, comp_whiskerRight, F.map_comp]
  rw [Functor.OplaxMonoidal.δ_natural_left_assoc, Functor.OplaxMonoidal.associativity_assoc]
  simp

end

variable {k : Type w} [CommRing k] {A B E : BraidedTensorCat.{w, v, u} k}

namespace AlgebraComposite

attribute [local instance] rightAction leftAction tensorLeftLinearC tensorRightLinearC
  tensorLeftLinearD tensorRightLinearD

variable {C : CentralAlgebra A B} {D : CentralAlgebra B E}
  {P : PresentableLinearCategory.{w, v, u} k}
  {U : BalancedFunctor k B.carrier C.carrier D.carrier P.carrier}
  (hU : U.IsBalancedDeligneKellyProduct)

local instance : IsLocallyPresentable.{v} P.carrier := P.isLocallyPresentable

/-- Two balancings in turn are the balancing of the tensor product, with morphisms around it. -/
theorem balancingWith_comp {c₀ Z Z' : C.carrier} {d₀ d₁ d₂ : D.carrier} {b b' : B.carrier}
    (f : c₀ ⟶ Z ⊙ᵣ b') (g : b' ⊙ₗ d₀ ⟶ d₁) (f' : Z ⟶ Z' ⊙ᵣ b) (g' : b ⊙ₗ d₁ ⟶ d₂) :
    balancingWith U b' f g ≫ balancingWith U b f' g' =
      balancingWith U (b ⊗ b') (f ≫ f' ⊵ᵣ b' ≫ (αᵣ Z' b b').inv)
        ((αₗ b b' d₀).hom ≫ b ⊴ₗ g ≫ g') := by
  simp only [balancingWith, Category.assoc, Functor.map_comp, NatTrans.comp_app]
  rw [reassoc_of% (U.pentagon Z' b b' d₀)]
  simp only [← NatTrans.comp_app_assoc, ← Functor.map_comp, Iso.inv_hom_id,
    Category.comp_id]
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc, NatTrans.naturality_assoc]
  rw [reassoc_of% U.balance_naturality_right Z' b g, reassoc_of% U.balance_naturality_left f']

/-- A balancing by a morphism of the middle category, moved to either side. -/
theorem balancingWith_middle {c₀ Z : C.carrier} {d₀ d₁ : D.carrier} {b b' : B.carrier}
    (h : b ⟶ b') (f : c₀ ⟶ Z ⊙ᵣ b) (g : b' ⊙ₗ d₀ ⟶ d₁) :
    balancingWith U b' (f ≫ Z ⊴ᵣ h) g = balancingWith U b f (h ⊵ₗ d₀ ≫ g) := by
  simp only [balancingWith, Functor.map_comp, NatTrans.comp_app, Category.assoc]
  rw [reassoc_of% U.balance_naturality_middle Z h d₀]

/-- The balancing by the unit is the unitors. -/
theorem balancingWith_unit {c₀ Z : C.carrier} {d₀ d₁ : D.carrier}
    (f : c₀ ⟶ Z ⊙ᵣ 𝟙_ B.carrier) (g : 𝟙_ B.carrier ⊙ₗ d₀ ⟶ d₁) :
    balancingWith U (𝟙_ B.carrier) f g =
      (U.toFunctor.map (f ≫ (ρᵣ Z).hom)).app d₀ ≫
        (U.toFunctor.obj Z).map ((λₗ d₀).inv ≫ g) := by
  simp only [balancingWith, Functor.map_comp, NatTrans.comp_app, Category.assoc]
  rw [← U.triangle Z d₀, Category.assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

/-- A morphism of pairs before a balancing is absorbed by it. -/
theorem map_balancingWith {x₀ : C.carrier × D.carrier} {c₀ Z : C.carrier} {d₀ d₁ : D.carrier}
    (b : B.carrier) (f : c₀ ⟶ Z ⊙ᵣ b) (g : b ⊙ₗ d₀ ⟶ d₁) (h : x₀ ⟶ (c₀, d₀)) :
    (pureTensor U).map h ≫ balancingWith U b f g =
      balancingWith U b (h.1 ≫ f) (b ⊴ₗ h.2 ≫ g) := by
  have h' := map_balancingWith_map (U := U) b f g h (𝟙 (Z, d₁))
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at h'
  exact h'.trans (balancingWith_congr (by simp) (by simp))

/-- A morphism of pairs after a balancing is absorbed by it. -/
theorem balancingWith_map {c₀ Z : C.carrier} {d₀ d₁ : D.carrier} {x₁ : C.carrier × D.carrier}
    (b : B.carrier) (f : c₀ ⟶ Z ⊙ᵣ b) (g : b ⊙ₗ d₀ ⟶ d₁) (h' : (Z, d₁) ⟶ x₁) :
    balancingWith U b f g ≫ (pureTensor U).map h' =
      balancingWith U b (f ≫ h'.1 ⊵ᵣ b) (g ≫ h'.2) := by
  have h := map_balancingWith_map (U := U) b f g (𝟙 (c₀, d₀)) h'
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at h
  exact h.trans (balancingWith_congr (by simp) (by simp))

/-- A balancing with morphisms around it, as a morphism of the tensor category. -/
noncomputable abbrev projBalancing {c₀ Z : C.carrier} {d₀ d₁ : D.carrier} (b : B.carrier)
    (f : c₀ ⟶ Z ⊙ᵣ b) (g : b ⊙ₗ d₀ ⟶ d₁) : (proj hU).obj (c₀, d₀) ⟶ (proj hU).obj (Z, d₁) :=
  balancingWith U b f g

/-- A balancing with morphisms around it, tensored with a pure tensor on the right. -/
theorem balancingWith_whiskerRight {c₀ Z : C.carrier} {d₀ d₁ : D.carrier} (b : B.carrier)
    (f : c₀ ⟶ Z ⊙ᵣ b) (g : b ⊙ₗ d₀ ⟶ d₁) (z : C.carrier × D.carrier) :
    projBalancing hU b f g ▷ (proj hU).obj z ≫ μ (proj hU) (Z, d₁) z =
      μ (proj hU) (c₀, d₀) z ≫ balancingWith U b
        (f ▷ z.1 ≫ crossBack (C.central.right.obj b).2 Z z.1)
        ((α_ (D.central.left.obj b).1 d₀ z.2).inv ≫ g ▷ z.2) :=
  tensor_balancingWith_left hU b f g z

/-- A balancing with morphisms around it, tensored with a pure tensor on the left. -/
theorem balancingWith_whiskerLeft {c₀ Z : C.carrier} {d₀ d₁ : D.carrier} (b : B.carrier)
    (f : c₀ ⟶ Z ⊙ᵣ b) (g : b ⊙ₗ d₀ ⟶ d₁) (x : C.carrier × D.carrier) :
    (proj hU).obj x ◁
          projBalancing hU b f g ≫
        μ (proj hU) x (Z, d₁) =
      μ (proj hU) x (c₀, d₀) ≫ balancingWith U b
        (x.1 ◁ f ≫ (α_ x.1 Z (C.central.right.obj b).1).inv)
        (crossOver (D.central.left.obj b).2 x.2 d₀ ≫ x.2 ◁ g) :=
  tensor_balancingWith_right hU b f g x

/-- Two conjugated squares compose. -/
private theorem conj_square {K : Type*} [Category K] {X X₀ Y Y₀ X' X₀' Y' Y₀' : K} {m : X ⟶ X₀}
    {n : X₀ ⟶ Y₀} {q : Y ≅ Y₀} {m' : X' ⟶ X₀'} {n' : X₀' ⟶ Y₀'} {q' : Y' ≅ Y₀'} {W : Y ⟶ Y'}
    {W' : Y₀ ⟶ Y₀'} {Z : X ⟶ X'} {Z' : X₀ ⟶ X₀'} (hW : W ≫ q'.hom = q.hom ≫ W')
    (hZ : Z ≫ m' = m ≫ Z') (h : Z' ≫ n' = n ≫ W') :
    (m ≫ n ≫ q.inv) ≫ W = Z ≫ m' ≫ n' ≫ q'.inv := by
  rw [reassoc_of% hZ, reassoc_of% h, ← cancel_mono q'.hom]
  simp [hW]

/-- Two squares in turn, with morphisms after them. -/
private theorem chain_square {K : Type*} [Category K] {X X₀ Y Y₀ Z Z₀ Z₁ Z₂ V V' : K}
    {a : X ⟶ Y} {c : Y ⟶ Z} {m₁ : X ⟶ X₀} {m₂ : Y ⟶ Y₀} {m₃ : Z ⟶ Z₀} {a₀ : X₀ ⟶ Y₀}
    {c₀ : Y₀ ⟶ Z₀} {p : X₀ ⟶ V} {q : V ⟶ V'} {t : V' ⟶ Z₂} {r : Z₀ ⟶ Z₁} {s : Z₁ ⟶ Z₂}
    (ha : a ≫ m₂ = m₁ ≫ a₀) (hc : c ≫ m₃ = m₂ ≫ c₀) (h : p ≫ q ≫ t = a₀ ≫ c₀ ≫ r ≫ s) :
    m₁ ≫ p ≫ q ≫ t = a ≫ c ≫ (m₃ ≫ r) ≫ s := by
  rw [Category.assoc, reassoc_of% hc, reassoc_of% ha, h]

/-- The image of a composite of three morphisms. -/
private theorem map_comp₃ {K K' : Type*} [Category K] [Category K'] (F : K ⥤ K') {X Y Z W : K}
    {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ W} {l : X ⟶ W} (e : f ≫ g ≫ h = l) :
    F.map f ≫ F.map g ≫ F.map h = F.map l := by
  simp [← e]

/-- The balancing at the units, between the two images of an object of the middle category. -/
noncomputable def middleApp (b : B.carrier) :
    (proj hU).obj ((inclLeft C.carrier D.carrier).obj (C.rightFunctor.obj b)) ≅
      (proj hU).obj ((inclRight C.carrier D.carrier).obj (D.leftFunctor.obj b)) :=
  (proj hU).mapIso (Iso.prod (λ_ _).symm (Iso.refl _)) ≪≫ U.balance (𝟙_ _) b (𝟙_ _) ≪≫
    (proj hU).mapIso (Iso.prod (Iso.refl _) (ρ_ _))

/-- The identification of the two images is a balancing with unitors around it. -/
theorem middleApp_hom (b : B.carrier) :
    (middleApp hU b).hom =
      projBalancing hU b (λ_ (C.rightFunctor.obj b)).inv (ρ_ (D.leftFunctor.obj b)).hom := by
  simp [middleApp, projBalancing, balancingWith, constUnit]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  change (U.toFunctor.map (𝟙 _)).app _ ≫ _ = _
  simp
  rfl

/-- The identification at the unit is given by the unit comparisons. -/
theorem middleApp_unit :
    (middleApp hU (𝟙_ B.carrier)).hom = (proj hU).map
      (Prod.mkHom (η C.rightFunctor) (ε D.leftFunctor) :
        (C.rightFunctor.obj (𝟙_ B.carrier), 𝟙_ D.carrier) ⟶
          (𝟙_ C.carrier, D.leftFunctor.obj (𝟙_ B.carrier))) := by
  rw [middleApp_hom]
  refine (balancingWith_unit _ _).trans (congrArg₂
    (fun (f : C.rightFunctor.obj (𝟙_ B.carrier) ⟶ 𝟙_ C.carrier)
      (g : 𝟙_ D.carrier ⟶ D.leftFunctor.obj (𝟙_ B.carrier)) ↦
      (U.toFunctor.map f).app _ ≫ (U.toFunctor.obj _).map g) ?_ ?_)
  · change _ ≫ 𝟙_ C.carrier ◁ η C.rightFunctor ≫ (ρ_ _).hom = _
    simp [← unitors_equal]
  · change ((λ_ _).inv ≫ ε D.leftFunctor ▷ 𝟙_ D.carrier) ≫ (ρ_ _).hom = _
    simp [unitors_inv_equal]

/-- The two images of the middle category agree. -/
noncomputable def middle :
    C.rightFunctor ⋙ inclLeft C.carrier D.carrier ⋙ proj hU ≅
      D.leftFunctor ⋙ inclRight C.carrier D.carrier ⋙ proj hU :=
  NatIso.ofComponents (middleApp hU) fun {b b'} h ↦ by
    rw [middleApp_hom, middleApp_hom]
    change (pureTensor U).map (Prod.mkHom (C.rightFunctor.map h) (𝟙 (𝟙_ D.carrier)) :
        (C.rightFunctor.obj b, 𝟙_ D.carrier) ⟶ (C.rightFunctor.obj b', 𝟙_ D.carrier)) ≫ _ =
      _ ≫ (pureTensor U).map (Prod.mkHom (𝟙 (𝟙_ C.carrier)) (D.leftFunctor.map h) :
        (𝟙_ C.carrier, D.leftFunctor.obj b) ⟶ (𝟙_ C.carrier, D.leftFunctor.obj b'))
    rw [map_balancingWith, balancingWith_map]
    refine Eq.trans ?_ ((balancingWith_middle h (λ_ (C.rightFunctor.obj b)).inv
      (ρ_ (D.leftFunctor.obj b')).hom).trans ?_)
    · refine balancingWith_congr ?_ ?_
      · exact leftUnitor_inv_naturality _
      · simp
        exact Category.id_comp _
    · refine balancingWith_congr ?_ ?_
      · simp
        exact (Category.comp_id _).symm
      · exact rightUnitor_naturality _

/-- The identification of the two images respects the half-braidings. -/
theorem middle_crossing (b : B.carrier) (p : C.carrier × D.carrier) :
    pairCrossing (proj hU) (C.central.right.obj b) (𝟙_ _) p ≫
        (proj hU).obj p ◁ (middle hU).hom.app b =
      (middle hU).hom.app b ▷ (proj hU).obj p ≫
        pairCrossing (proj hU) (𝟙_ _) (D.central.left.obj b) p := by
  change (μ (proj hU) ((C.central.right.obj b).1, 𝟙_ D.carrier) p ≫ (proj hU).map
        (Prod.mkHom ((C.central.right.obj b).2.β p.1).hom
          ((𝟙_ (DrinfeldCenter D.carrier)).2.β p.2).hom) ≫
            δ (proj hU) p ((C.central.right.obj b).1, 𝟙_ D.carrier)) ≫
      (proj hU).obj p ◁ (middleApp hU b).hom =
    (middleApp hU b).hom ▷ (proj hU).obj p ≫
      μ (proj hU) (𝟙_ C.carrier, (D.central.left.obj b).1) p ≫ (proj hU).map
        (Prod.mkHom ((𝟙_ (DrinfeldCenter C.carrier)).2.β p.1).hom
          ((D.central.left.obj b).2.β p.2).hom) ≫
            δ (proj hU) p (𝟙_ C.carrier, (D.central.left.obj b).1)
  rw [middleApp_hom]
  have h₁ := balancingWith_whiskerRight hU b (λ_ (C.rightFunctor.obj b)).inv
    (ρ_ (D.leftFunctor.obj b)).hom p
  have h₂ := balancingWith_whiskerLeft hU b (λ_ (C.rightFunctor.obj b)).inv
    (ρ_ (D.leftFunctor.obj b)).hom p
  refine conj_square (q := Functor.Monoidal.μIso (proj hU) p
      ((C.central.right.obj b).1, 𝟙_ D.carrier))
    (q' := Functor.Monoidal.μIso (proj hU) p (𝟙_ C.carrier, (D.central.left.obj b).1))
    h₂ h₁ ?_
  refine balancingWith_square (U := U) _ _ _ _ ?_ ?_
  · change _ ≫ _ ▷ (C.central.right.obj b).1 = _
    simp [crossBack]
    monoidal
  · change _ = (D.central.left.obj b).1 ◁ _ ≫ _
    simp [crossOver]
    monoidal

/-- The identification of the two images is monoidal. -/
theorem middle_isMonoidal : NatTrans.IsMonoidal (middle hU).hom where
  unit := by
    change ((ε (proj hU) ≫ (proj hU).map (ε (inclLeft C.carrier D.carrier))) ≫
        (proj hU).map ((inclLeft C.carrier D.carrier).map (ε C.rightFunctor))) ≫
          (middleApp hU (𝟙_ B.carrier)).hom =
      (ε (proj hU) ≫ (proj hU).map (ε (inclRight C.carrier D.carrier))) ≫
        (proj hU).map ((inclRight C.carrier D.carrier).map (ε D.leftFunctor))
    rw [middleApp_unit]
    simp only [Category.assoc]
    refine (Category.assoc _ _ _).trans (congrArg (fun t ↦ ε (proj hU) ≫ t) ?_)
    refine (Category.assoc _ _ _).trans ?_
    refine (map_comp₃ (proj hU) (l := ε (inclRight C.carrier D.carrier) ≫
      (inclRight C.carrier D.carrier).map (ε D.leftFunctor)) (Prod.ext ?_ ?_)).trans
        ((proj hU).map_comp _ _)
    · change (ε (inclLeft C.carrier D.carrier)).1 ≫ ε C.rightFunctor ≫ η C.rightFunctor =
        (ε (inclRight C.carrier D.carrier)).1 ≫ 𝟙 _
      rw [Functor.prod'_ε_fst, Functor.prod'_ε_fst]
      change 𝟙 _ ≫ ε C.rightFunctor ≫ η C.rightFunctor = 𝟙 _ ≫ 𝟙 _
      rw [Functor.Monoidal.ε_η]
    · change (ε (inclLeft C.carrier D.carrier)).2 ≫ 𝟙 _ ≫ ε D.leftFunctor =
        (ε (inclRight C.carrier D.carrier)).2 ≫ ε D.leftFunctor
      rw [Functor.prod'_ε_snd, Functor.prod'_ε_snd]
      change 𝟙 _ ≫ 𝟙 _ ≫ ε D.leftFunctor = 𝟙 _ ≫ ε D.leftFunctor
      simp
  tensor b b' := by
    have h₁ := balancingWith_whiskerLeft hU b' (λ_ (C.rightFunctor.obj b')).inv
      (ρ_ (D.leftFunctor.obj b')).hom (C.rightFunctor.obj b, 𝟙_ D.carrier)
    have h₂ := balancingWith_whiskerRight hU b (λ_ (C.rightFunctor.obj b)).inv
      (ρ_ (D.leftFunctor.obj b)).hom (𝟙_ C.carrier, D.leftFunctor.obj b')
    change ((μ (proj hU) (C.rightFunctor.obj b, 𝟙_ D.carrier)
          (C.rightFunctor.obj b', 𝟙_ D.carrier) ≫
          (proj hU).map (μ (inclLeft C.carrier D.carrier) _ _)) ≫
        (proj hU).map ((inclLeft C.carrier D.carrier).map (μ C.rightFunctor b b'))) ≫
          (middleApp hU (b ⊗ b')).hom =
      ((middleApp hU b).hom ⊗ₘ (middleApp hU b').hom) ≫
        (μ (proj hU) (𝟙_ C.carrier, D.leftFunctor.obj b) (𝟙_ C.carrier, D.leftFunctor.obj b') ≫
          (proj hU).map (μ (inclRight C.carrier D.carrier) _ _)) ≫
        (proj hU).map ((inclRight C.carrier D.carrier).map (μ D.leftFunctor b b'))
    simp only [tensorHom_def', Category.assoc]
    change μ (proj hU) (C.rightFunctor.obj b, 𝟙_ D.carrier) (C.rightFunctor.obj b', 𝟙_ D.carrier) ≫
        (proj hU).map _ ≫ (proj hU).map _ ≫ (middleApp hU (b ⊗ b')).hom =
      (proj hU).obj (C.rightFunctor.obj b, 𝟙_ D.carrier) ◁ (middleApp hU b').hom ≫
        (middleApp hU b).hom ▷ (proj hU).obj (𝟙_ C.carrier, D.leftFunctor.obj b') ≫
          (μ (proj hU) (𝟙_ C.carrier, D.leftFunctor.obj b) (𝟙_ C.carrier, D.leftFunctor.obj b') ≫
            (proj hU).map _) ≫ (proj hU).map _
    simp only [middleApp_hom]
    refine chain_square h₁ h₂ ?_
    erw [← (proj hU).map_comp_assoc, ← (proj hU).map_comp]
    refine Eq.trans ?_ ((congrArg (· ≫ _) (balancingWith_comp _ _ _ _)).symm.trans
      (Category.assoc _ _ _))
    refine (balancingWith_square (U := U) _ _ _ _ ?_ ?_).symm
    · rw [Functor.prod'_μ_fst, Functor.prod'_μ_fst]
      change _ ≫ ((λ_ (𝟙_ C.carrier)).hom ≫ 𝟙 _) ▷ (C.central.right.obj (b ⊗ b')).1 =
        (𝟙 _ ≫ μ C.rightFunctor b b') ≫ _
      erw [Category.comp_id, Category.id_comp]
      exact crossBack_middle (C.central.right.obj b).2 (μ C.rightFunctor b b')
    · rw [Functor.prod'_μ_snd, Functor.prod'_μ_snd]
      change _ ≫ 𝟙 _ ≫ μ D.leftFunctor b b' =
        (D.central.left.obj (b ⊗ b')).1 ◁ ((λ_ (𝟙_ D.carrier)).hom ≫ 𝟙 _) ≫ _
      erw [Category.comp_id, Category.id_comp]
      exact crossOver_middle (D.central.left.obj b').2
        (Functor.Monoidal.μIso D.leftFunctor b b').symm

/-- Moving the middle category across by the identification is the balancing. -/
theorem middleBalance_middle (c : C.carrier) (b : B.carrier) (d : D.carrier) :
    (middleBalance (middle hU) c b d).hom = (U.balance c b d).hom := by
  change ((proj hU).map (Prod.mkHom (ρ_ (c ⊗ C.rightFunctor.obj b)).inv (λ_ d).inv :
        (c ⊗ C.rightFunctor.obj b, d) ⟶
          ((c ⊗ C.rightFunctor.obj b) ⊗ 𝟙_ C.carrier, 𝟙_ D.carrier ⊗ d)) ≫
        δ (proj hU) (c ⊗ C.rightFunctor.obj b, 𝟙_ D.carrier) (𝟙_ C.carrier, d)) ≫
      (((proj hU).map (δ (inclLeft C.carrier D.carrier) c (C.rightFunctor.obj b)) ≫
          δ (proj hU) (c, 𝟙_ D.carrier) (C.rightFunctor.obj b, 𝟙_ D.carrier)) ▷
            (proj hU).obj (𝟙_ C.carrier, d) ≫ (α_ _ _ _).hom ≫
        (proj hU).obj (c, 𝟙_ D.carrier) ◁ ((middleApp hU b).hom ▷ (proj hU).obj (𝟙_ C.carrier, d) ≫
          μ (proj hU) (𝟙_ C.carrier, D.leftFunctor.obj b) (𝟙_ C.carrier, d) ≫
            (proj hU).map (μ (inclRight C.carrier D.carrier) (D.leftFunctor.obj b) d))) ≫
      μ (proj hU) (c, 𝟙_ D.carrier) (𝟙_ C.carrier, D.leftFunctor.obj b ⊗ d) ≫
        (proj hU).map (Prod.mkHom (ρ_ c).hom (λ_ (D.leftFunctor.obj b ⊗ d)).hom :
          (c ⊗ 𝟙_ C.carrier, 𝟙_ D.carrier ⊗ D.leftFunctor.obj b ⊗ d) ⟶
            (c, D.leftFunctor.obj b ⊗ d)) = _
  rw [middleApp_hom]
  refine (map_split_chain (proj hU) (x₀ := (c ⊗ C.rightFunctor.obj b, d))
    (v' := (c ⊗ C.rightFunctor.obj b, 𝟙_ D.carrier)) (x := (c, 𝟙_ D.carrier))
    (z := (𝟙_ C.carrier, d)) (w := (𝟙_ C.carrier, D.leftFunctor.obj b ⊗ d))
    (w₀ := (c, D.leftFunctor.obj b ⊗ d))
    (p := μ (inclRight C.carrier D.carrier) (D.leftFunctor.obj b) d)
    (Prod.mkHom (ρ_ (c ⊗ C.rightFunctor.obj b)).inv (λ_ d).inv)
    (δ (inclLeft C.carrier D.carrier) c (C.rightFunctor.obj b))
    (Prod.mkHom (ρ_ c).hom (λ_ (D.leftFunctor.obj b ⊗ d)).hom)
    (balancingWith_whiskerRight hU b (λ_ (C.rightFunctor.obj b)).inv
      (ρ_ (D.leftFunctor.obj b)).hom (𝟙_ C.carrier, d))
    ((congrArg (fun t ↦ (proj hU).obj (c, 𝟙_ D.carrier) ◁ t ≫ _)
      (balancingWith_map b _ _ _)).trans (balancingWith_whiskerLeft hU b _ _ _))).trans ?_
  refine Eq.trans ?_ (balance_eq_balancingWith U c b d).symm
  refine (map_balancingWith_map (U := U) b _ _ _ _).trans (balancingWith_congr ?_ ?_)
  · rw [CategoryTheory.prod_comp_fst, CategoryTheory.prod_comp_fst, Functor.prod'_μ_fst]
    change ((ρ_ _).inv ≫ (δ (inclLeft C.carrier D.carrier) c (C.rightFunctor.obj b)).1 ▷ _ ≫
      (α_ _ _ _).hom) ≫ (c ◁ ((_ ≫ crossBack _ _ _) ≫ (λ_ _).hom ▷ _) ≫ (α_ _ _ _).inv) ≫
        (ρ_ c).hom ▷ (C.central.right.obj b).1 = _
    rw [Functor.prod'_δ_fst]
    simp [crossBack, constUnit, DrinfeldCenter.halfBraiding_unit]
    monoidal
  · rw [CategoryTheory.prod_comp_snd, CategoryTheory.prod_comp_snd, Functor.prod'_μ_snd]
    change (D.central.left.obj b).1 ◁ ((λ_ d).inv ≫
        (δ (inclLeft C.carrier D.carrier) c (C.rightFunctor.obj b)).2 ▷ _ ≫ (α_ _ _ _).hom) ≫
      (crossOver _ _ _ ≫ 𝟙_ D.carrier ◁ ((_ ≫ _) ≫ 𝟙 _)) ≫ (λ_ _).hom = _
    rw [Functor.prod'_δ_snd]
    change (D.central.left.obj b).1 ◁ ((λ_ d).inv ≫ (λ_ (𝟙_ D.carrier)).inv ▷ d ≫
      (α_ (𝟙_ D.carrier) (𝟙_ D.carrier) d).hom) ≫
        (crossOver (D.central.left.obj b).2 (𝟙_ D.carrier) (𝟙_ D.carrier ⊗ d) ≫
          𝟙_ D.carrier ◁ (((α_ _ _ _).inv ≫ (ρ_ (D.central.left.obj b).1).hom ▷ d) ≫ 𝟙 _)) ≫
          (λ_ _).hom = _
    simp only [crossOver, DrinfeldCenter.halfBraiding_unit]
    change _ = 𝟙 ((D.central.left.obj b).1 ⊗ d)
    monoidal

end AlgebraComposite

end Canon
