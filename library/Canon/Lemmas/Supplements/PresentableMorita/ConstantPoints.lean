/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.InfinityCat.PullbackLifts
import Canon.Lemmas.Supplements.MoritaObjects.ConstantCellLifts
import Canon.Lemmas.Supplements.PresentableMorita.PointChains

/-!
# Points of constant chains of algebras

The diagrams of chains of the constant composite algebras of an algebra are constant, with value
the diagram in `V` that the algebra is.  So the chains of algebras with points over them are the
lifts of this diagram to chains in the fibres, naturally in the algebra and the shape.

## Main definitions and results

* `Supplements.PointedMorita.objectDiagrams`: the diagrams in `V` that algebras are.
* `Supplements.PointedMorita.toChainLifts`: chains of points over constant chains of algebras, as
  lifts to chains in the fibres.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  InfinityCat
open InfinityFoundations (map_comp_evalAt)
open MonoidalClosed (curry uncurry pre)

noncomputable section

namespace Supplements

/-- Restriction along a constant map gives constant diagrams. -/
theorem pre_const_app {A B X : SSet.{u}} (b : B _⦋0⦌) :
    (pre (SSet.const b : A ⟶ B)).app X = SSet.evalAt X b ≫ curry (snd A X) := by
  refine MonoidalClosed.uncurry_injective ?_
  rw [MonoidalClosed.uncurry_pre, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    whiskerLeft_snd, SSet.evalAt, ← Category.assoc (snd _ _)]
  refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp))
  rw [whiskerRight_fst, Category.assoc, lift_fst, SSet.comp_const, SSet.comp_const]

/-- Restriction of the value of a diagram of diagrams. -/
theorem map_comp_evalAt_comp_pre {A T T' Q Q' X : SSet.{u}} (a : A _⦋0⦌) (f : Q ⟶ Q') (g : Q' ⟶ X)
    (t : T' ⟶ T) : (ihom A).map ((ihom T).map f) ≫ SSet.evalAt _ a ≫ (ihom T).map g ≫
      (pre t).app X = SSet.evalAt _ a ≫ (pre t).app Q ≫ (ihom T').map (f ≫ g) := by
  rw [← (pre t).naturality, reassoc_of% map_comp_evalAt ((ihom T).map f) a,
    ← (ihom T).map_comp_assoc, (pre t).naturality]

/-- Families of maps over the base, restricted and composed. -/
theorem whiskerLeft_spacesOver_ev {B : SSet.{u}} {a b : (Over B)ᵒᵖ × Over B} (f : a ⟶ b) :
    b.1.unop.left ◁ spacesOver.map f ≫ mapOver.ev b.1.unop.hom b.2.hom =
      f.1.unop.left ▷ _ ≫ mapOver.ev a.1.unop.hom a.2.hom ≫ f.2.left := by
  ext d ⟨x, y⟩
  rfl

/-- The map of the spaces of objects. -/
def mapOfObjects {n : ℕ} {X Y : NUpleSimplicialSpace.{u} n} (f : X ⟶ Y) : X.core ⟶ Y.core :=
  f.app (op (zeroIndex n))

variable {V W : SSet.{u}}

/-- The lifts of the members of a family of diagrams to chains, restricted. -/
theorem whiskerLeft_chainLifts_map_ev {X : SSet.{u}} (F : X ⊗ NDelta.{u} 2 ⟶ V) (w : W ⟶ V)
    {a b : X.Elements × (Fin 3 → SimplexCategory)ᵒᵖ} (f : a ⟶ b) :
    _ ◁ (Functor.uncurry.obj (chainLifts F w)).map f ≫ mapOver.ev
      ((SSet.yonedaEquiv.symm b.1.2 ⊗ₘ NDelta.overProj ((initFunctor 2).obj b.2.unop)) ≫ F)
      ((fibreChains w (b.2.unop 2)).ι ≫ snd _ _) =
    (SSet.stdSimplex.map f.1.1.unop ⊗ₘ NDelta.overMap ((initFunctor 2).map f.2.unop)) ▷ _ ≫
      mapOver.ev
        ((SSet.yonedaEquiv.symm a.1.2 ⊗ₘ NDelta.overProj ((initFunctor 2).obj a.2.unop)) ≫ F)
        ((fibreChains w (a.2.unop 2)).ι ≫ snd _ _) ≫
      ((fibreChainsOver w).map (f.2.unop 2).op).left := by
  have key (G : X.Elements × (Fin 3 → SimplexCategory)ᵒᵖ ⥤ SSet.{u}) :
      (Functor.uncurry.obj (Functor.curry.obj G)).map f = G.map f :=
    (G.map_comp (X := a) (Y := (b.1, a.2)) (Z := b) (f.1, 𝟙 _) (𝟙 _, f.2)).symm.trans
      (congrArg G.map (Prod.ext (Category.comp_id _) (Category.id_comp _)))
  let G := Functor.prod'
    ((𝟭 _).prod (initFunctor 2).op ⋙ familyShapes X 2 ⋙ (Over.map F).op)
    (CategoryTheory.Prod.snd _ _ ⋙ (Pi.eval (fun _ : Fin 3 => SimplexCategory) 2).op ⋙
      fibreChainsOver w)
  have h₁ : (Functor.uncurry.obj (chainLifts F w)).map f = spacesOver.map (G.map f) :=
    key (G ⋙ spacesOver)
  have h₂ := whiskerLeft_spacesOver_ev (G.map f)
  rw [h₁]
  exact h₂

/-- The members of the diagrams of chains. -/
theorem chainValues_comp_evalAt {X : SSet.{u}} {n : ℕ} (K : Fin (n + 1) → SimplexCategory)
    (i : (SSet.stdSimplex.{u}.obj (K (Fin.last n))) _⦋0⦌) :
    chainValues X n K ≫ (ihom _).map (SSet.evalAt X i) =
      SSet.evalAt _ i ≫ (ihom _).map (fst _ (NDelta n) ≫ SSet.evalAt X unitPoint) := by
  have e {A T Q : SSet.{u}} (a : A _⦋0⦌) (f : Q ⟶ X) :
      ((ihom A).map ((ihom T).map f) ≫ diagramSwap A T X) ≫ (ihom T).map (SSet.evalAt X a) =
        SSet.evalAt _ a ≫ (ihom T).map f := by
    rw [Category.assoc, diagramSwap_comp_map_evalAt, map_comp_evalAt]
  exact e i _

namespace PointedMorita

variable {q : V ⟶ NFin.{u}} {w : W ⟶ V}

section

variable {n : ℕ} (P : PointedMorita q w n)

/-- The diagrams in `V` that algebras are. -/
def objectDiagrams : (P.pointed.obj (1 : ℕ)).core ⟶ (ihom (NDelta.over.{u} (zeroIndex n))).obj V :=
  (P.forget.app (1 : ℕ)).app (op (zeroIndex (n + 1))) ≫
    (P.plainι.app (1 : ℕ)).app (op (zeroIndex (n + 1))) ≫ chainValues V n (zeroIndex (n + 1)) ≫
      (ihom (NDelta.over.{u} (zeroIndex n))).map
        (SSet.evalAt V (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)))

/-- The diagrams that algebras are have the values of the algebras. -/
theorem objectDiagrams_comp_pre : P.objectDiagrams ≫ (pre (NDelta.toOver (zeroIndex n))).app V =
    (P.pointedι.app (1 : ℕ)).app (op (zeroIndex (n + 1))) ≫ algValue w n (zeroIndex (n + 1)) := by
  have h₁ : chainValues V n (zeroIndex (n + 1)) ≫ (ihom (NDelta.over.{u} (zeroIndex n))).map
      (SSet.evalAt V (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))) = _ :=
    chainValues_comp_evalAt _ _
  have h₂ := NatTrans.congr_app (NatTrans.congr_app P.forget_ι (1 : ℕ)) (op (zeroIndex (n + 1)))
  have h₃ : (ihom (gammaUnder.{u}.obj (op (1 : ℕ)))).map w ▷ NDelta n ≫ fst _ _ ≫
      SSet.evalAt V unitPoint = fst _ _ ≫ SSet.evalAt W unitPoint ≫ w := by
    rw [whiskerRight_fst_assoc, map_comp_evalAt]
  have h₄ := map_comp_evalAt_comp_pre
    (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) : (Δ[0] : SSet.{u}) _⦋0⦌)
      ((ihom (gammaUnder.{u}.obj (op (1 : ℕ)))).map w ▷ NDelta n)
      (fst _ _ ≫ SSet.evalAt V unitPoint) (NDelta.toOver.{u} (zeroIndex n))
  have key {C₁ C₂ C₃ C₄ C₅ C₆ C₇ C₈ C₉ C₁₀ : SSet.{u}} {p : C₁ ⟶ C₂} {j : C₂ ⟶ C₃} {i : C₁ ⟶ C₄}
      {f : C₄ ⟶ C₃} {x : C₃ ⟶ C₅} {m : C₅ ⟶ C₆} {y : C₃ ⟶ C₇} {g : C₇ ⟶ C₆} {t : C₆ ⟶ C₈}
      {y' : C₄ ⟶ C₉} {t' : C₉ ⟶ C₁₀} {k k' : C₁₀ ⟶ C₈} (h₁ : x ≫ m = y ≫ g) (h₂ : p ≫ j = i ≫ f)
      (h₄ : f ≫ y ≫ g ≫ t = y' ≫ t' ≫ k) (h₃ : k = k') :
      (p ≫ j ≫ x ≫ m) ≫ t = i ≫ y' ≫ t' ≫ k' := by
    rw [h₁, reassoc_of% h₂, ← h₃, ← h₄]
    simp only [Category.assoc]
  exact key h₁ h₂ h₄ (congrArg (ihom (NDelta.{u} n)).map h₃)

/-- The family of the diagrams that algebras are. -/
theorem values_eq : P.values =
    mapOfObjects ((underlyingSegalCounit (n + 1)).app (P.pointed.obj (1 : ℕ))) ▷ _ ≫
      familyOfMaps P.objectDiagrams := by
  refine Eq.trans ?_ (BraidedCategory.braiding_naturality_left_assoc _ _ _).symm
  refine congrArg (_ ≫ ·) (Eq.trans ?_ (MonoidalClosed.uncurry_natural_left _ _))
  exact congrArg (fun t => uncurry (_ ≫ t)) P.objectDiagrams_comp_pre.symm

/-- The diagrams of chains of constant chains of algebras. -/
theorem map_toZero_comp (K : Fin (n + 1) → SimplexCategory) :
    (P.pointed.obj (1 : ℕ)).map (toZero K).op ≫ (P.forget.app (1 : ℕ)).app (op K) ≫
      (P.plainι.app (1 : ℕ)).app (op K) ≫ chainValues V n K =
        P.objectDiagrams ≫ (pre (NDelta.overMap (toZero ((initFunctor n).obj K)))).app V ≫
          (ihom _).map (curry (snd _ _)) := by
  have h₁ := (P.forget.app (1 : ℕ)).naturality (toZero K).op
  have h₂ := (P.plainι.app (1 : ℕ)).naturality (toZero K).op
  have h₃ := chainValues_naturality (X := V) (toZero K)
  have h₄ : (pre (SSet.stdSimplex.map (toZero K (Fin.last n)))).app V =
      SSet.evalAt V (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)) ≫
        curry (snd _ _) := by
    rw [← pre_const_app]
    exact congrArg (fun t => (pre t).app V) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have h₅ := (pre (NDelta.overMap.{u} (toZero ((initFunctor n).obj K)))).naturality
    (curry (snd (SSet.stdSimplex.obj (K (Fin.last n))) V))
  have key {C₁ C₂ C₃ C₄ C₅ C₆ C₇ C₈ C₉ C₁₀ C₁₁ : SSet.{u}} {m : C₁ ⟶ C₂} {p : C₂ ⟶ C₃}
      {i : C₃ ⟶ C₄} {x : C₄ ⟶ C₅} {p₀ : C₁ ⟶ C₆} {m' : C₆ ⟶ C₃} {i₀ : C₆ ⟶ C₇} {m'' : C₇ ⟶ C₄}
      {x₀ : C₇ ⟶ C₈} {e : C₈ ⟶ C₉} {k : C₉ ⟶ C₁₀} {t : C₁₀ ⟶ C₅} {y : C₈ ⟶ C₁₀} {t' : C₉ ⟶ C₁₁}
      {k' : C₁₁ ⟶ C₅} (h₁ : m ≫ p = p₀ ≫ m') (h₂ : m' ≫ i = i₀ ≫ m'') (h₃ : m'' ≫ x = x₀ ≫ y ≫ t)
      (h₄ : y = e ≫ k) (h₅ : k ≫ t = t' ≫ k') :
      m ≫ p ≫ i ≫ x = (p₀ ≫ i₀ ≫ x₀ ≫ e) ≫ t' ≫ k' := by
    rw [reassoc_of% h₁, reassoc_of% h₂, h₃, h₄, ← h₅]
    simp only [Category.assoc]
  exact key h₁ h₂ h₃ ((congrArg (ihom _).map h₄).trans ((ihom _).map_comp _ _)) h₅

end

variable (P : PointedMorita q w 2) {X : SSet.{u}} (c : X ⟶ (P.pointed.obj (1 : ℕ)).core)

/-- The diagrams of chains of constant chains of algebras, as families. -/
theorem braiding_uncurry_constantCells (a : X.Elements × (Fin 3 → SimplexCategory)ᵒᵖ) :
    (β_ _ _).hom ≫ uncurry (constantCells (P.forget.app (1 : ℕ))
      (((CategoryOfElements.map c).prod (𝟭 _)).obj a) ≫ (P.plainι.app (1 : ℕ)).app a.2 ≫
        chainValues V 2 a.2.unop) =
    ((SSet.yonedaEquiv.symm a.1.2 ⊗ₘ NDelta.overProj ((initFunctor 2).obj a.2.unop)) ≫ c ▷ _ ≫
      familyOfMaps P.objectDiagrams) ≫ curry (snd _ _) := by
  have h₀ : constantCells (P.forget.app (1 : ℕ)) (((CategoryOfElements.map c).prod (𝟭 _)).obj a) =
      (SSet.yonedaEquiv.symm a.1.2 ≫ c) ≫ (P.pointed.obj (1 : ℕ)).map (toZero a.2.unop).op ≫
        (P.forget.app (1 : ℕ)).app a.2 :=
    congrArg (· ≫ _) (SSet.yonedaEquiv_symm_comp _ c).symm
  have h₁ := P.map_toZero_comp a.2.unop
  have h₂ := tensorHom_comp_familyOfMaps P.objectDiagrams (SSet.yonedaEquiv.symm a.1.2 ≫ c)
    ((initFunctor 2).obj a.2.unop)
  have key {A C B' B T : SSet.{u}} {k k' : A ⟶ C} {f : C ⟶ (ihom T).obj B'} {g : A ⟶ (ihom T).obj B}
      {m : B ⟶ B'} {z : A ⊗ T ⟶ B} (h₀ : k = k') (h₁ : k' ≫ f = g ≫ (ihom T).map m)
      (h₂ : z = (β_ _ _).hom ≫ uncurry g) : (β_ _ _).hom ≫ uncurry (k ≫ f) = z ≫ m := by
    rw [h₀, h₁, h₂, MonoidalClosed.uncurry_natural_right, Category.assoc]
  refine (key h₀ (((Category.assoc _ _ _).trans ?_).trans (Category.assoc _ _ _).symm) h₂).trans
    (congrArg (· ≫ _) ?_)
  · exact congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (h₁.trans (Category.assoc _ _ _).symm))
  · rw [← Category.assoc, tensorHom_comp_whiskerRight]

variable [SSet.Quasicategory V] (hw : IsCoCartesianFibration w)

/-- Chains of points over the constant chains of algebras, as lifts of the diagrams that the
algebras are to chains in the fibres. -/
def toChainLifts :
    (CategoryOfElements.map c).prod (𝟭 _) ⋙ strictFibres (P.forget.app (1 : ℕ)) ⟶
      Functor.uncurry.obj (chainLifts (c ▷ _ ≫ familyOfMaps P.objectDiagrams) w) where
  app a := mapOver.toPullbackLifts (P.keepsLifts_pointValues a.2.unop hw).w
    (isPullback_fibreChains w (a.2.unop 2)) (P.braiding_uncurry_constantCells c a)
  naturality _ _ f := mapOver.toPullbackLifts_naturality _ _ _ _ _ _
    (SSet.stdSimplex.map f.1.1.unop) (NDelta.overMap ((initFunctor 2).map f.2.unop))
    ((P.pointed.obj (1 : ℕ)).map f.2) (leftDiagrams.precomp w (SSet.stdSimplex.map (f.2.unop 2)))
    ((fibreChainsOver w).map (f.2.unop 2).op).left ((cancel_mono (leftDiagrams w _).ι).1 rfl)
    (P.pointValues_naturality f.2.unop)
    ((strictFibres (P.forget.app (1 : ℕ))).map (((CategoryOfElements.map c).prod (𝟭 _)).map f))
    (whiskerLeft_strictFibres_map_ev (P.forget.app (1 : ℕ))
      (((CategoryOfElements.map c).prod (𝟭 _)).map f)) _ (whiskerLeft_chainLifts_map_ev _ w f)

/-- **These are all lifts.** -/
theorem isWeakEquivalence_toChainLifts (a : X.Elements × (Fin 3 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((P.toChainLifts c hw).app a) :=
  mapOver.isWeakEquivalence_toPullbackLifts (isPullback_fibreChains w (a.2.unop 2)) _
    (P.keepsLifts_pointValues a.2.unop hw)

end PointedMorita

end Supplements

end
