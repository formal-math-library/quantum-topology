import Canon.Other.Proofs.HigherCategory.BraidedMorita.AlgebraAdjunction
import Canon.Other.Proofs.Lemmas.Category.Action.Orbit
import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.EquivalenceTransfer
import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.PureIso
import Canon.Other.Proofs.Lemmas.Category.MonoidalDescent.Middle
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.AlgebraComposite.Induced
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BimoduleActions
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.CompositeExtension
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Triangle.Right.UnitSide
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Whiskering.Balance

/-!
# A unit whiskered in the first triangle is free of rank one

Let `P` be a composite of `C` and `D` and `Q` one of `D` and `C`, with `T` the triple composite of
`C`, `D` and `C`. If the images of `D` in `P` move an object `e` of a bimodule `U` with target `P`
freely, then `U` whiskered by `C` is generated freely over `Q` by the pairing of `e` with the unit.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon

universe w v u v₁ v₂ u₁ u₂

/-- A morphism tensored on the left with a translating object and carried to the translates. -/
theorem translate_whiskerLeft {T : Type u₁} [Category.{v₁} T] [MonoidalCategory T] {Z : Type u₂}
    [Category.{v₂} Z] [MonoidalRightAction T Z] {l r y yl yr : T} {e zy zyl zyr : Z}
    (ml : y ⊗ l ≅ yl) {mr : y ⊗ r ≅ yr} {θ : l ⟶ r} {core : yl ⟶ yr}
    (hcore : ml.hom ≫ core = y ◁ θ ≫ mr.hom)
    {φy : e ⊙ᵣ y ⟶ zy} {ψl : zy ⊙ᵣ l ⟶ zyl} {ψr : zy ⊙ᵣ r ⟶ zyr}
    {φyl : e ⊙ᵣ yl ⟶ zyl} {φyr : e ⊙ᵣ yr ⟶ zyr}
    (hl : e ⊴ᵣ ml.hom ≫ φyl = (αᵣ e y l).hom ≫ φy ⊵ᵣ l ≫ ψl)
    (hr : e ⊴ᵣ mr.hom ≫ φyr = (αᵣ e y r).hom ≫ φy ⊵ᵣ r ≫ ψr)
    {b : zyl ⟶ zyr} (hθ : zy ⊴ᵣ θ ≫ ψr = ψl ≫ b) :
    e ⊴ᵣ core ≫ φyr = φyl ≫ b := by
  rw [← cancel_epi (e ⊴ᵣ ml.hom), reassoc_of% hl, ← hθ,
    ← MonoidalRightAction.actionHomRight_comp_assoc, hcore,
    MonoidalRightAction.actionHomRight_comp_assoc, hr,
    MonoidalRightAction.whiskerRight_actionHomLeft, Category.assoc, Category.assoc,
    Iso.inv_hom_id_assoc, MonoidalRightAction.action_exchange_assoc]

attribute [local instance] CenteredBimodule.outerRightAction CenteredBimodule.outerLeftAction

namespace CentralAlgebraComposition

variable {k : Type w} [CommRing k] {A B : BraidedTensorCat.{w, v, u} k}
  {C T X : CentralAlgebra A B} {D : CentralAlgebra B A} {C₀ P : CentralAlgebra A A}
  {γP : CentralAlgebraComposition C D P} {γT : CentralAlgebraComposition P C T}
  {l : CentralAlgebraComposition C₀ C X}
  {U : CenteredBimodule C₀ P} (e : U.carrier) {UC : CenteredBimodule X T}
  (nU : HorizontalComposition l γT U C.identityBimodule UC)

variable (γP) in
/-- The images of the second algebra of a composite. -/
abbrev sndImage : D.carrier ⥤ P.carrier := inclRight C.carrier D.carrier ⋙ γP.proj

variable (γP) in
/-- The pairings of translates of `e` with objects of `C`, on pairs. -/
abbrev orbitPure : D.carrier × C.carrier ⥤ UC.carrier :=
  Functor.uncurry.obj (orbit (sndImage γP) e ⋙
    (nU.toFunctor : U.carrier ⥤ C.carrier ⥤ UC.carrier))

variable (γP γT) in
/-- The object of the triple composite by which a pair moves the generator. -/
abbrev sndTranslate (x : D.carrier × C.carrier) : T.carrier :=
  γT.proj.obj ((sndImage γP).obj x.1, x.2)

variable (γP γT) in
/-- The objects moving the generator multiply as pairs do. -/
def sndTranslateMul (x y : D.carrier × C.carrier) :
    sndTranslate γP γT x ⊗ sndTranslate γP γT y ≅ sndTranslate γP γT (x ⊗ y) :=
  Functor.Monoidal.μIso γT.proj _ _ ≪≫ γT.proj.mapIso
    (Iso.prod (Functor.Monoidal.μIso (sndImage γP) x.1 y.1) (Iso.refl _))

variable (γP) in
/-- A translate of an orbit pairing is one. -/
noncomputable def orbitTranslate (x y : D.carrier × C.carrier) :
    (orbitPure γP e nU).obj x ⊙ᵣ sndTranslate γP γT y ≅ (orbitPure γP e nU).obj (x ⊗ y) :=
  nU.rightIso _ x.2 ((sndImage γP).obj y.1, y.2) ≪≫
    (nU.toFunctor.mapIso (orbitMul (sndImage γP) e x.1 y.1)).app _

variable (γP) in
/-- A translate of the generator is the pairing of the pair. -/
noncomputable def orbitGenerator (x : D.carrier × C.carrier) :
    (nU.toFunctor.obj e).obj (𝟙_ C.carrier) ⊙ᵣ sndTranslate γP γT x ≅ (orbitPure γP e nU).obj x :=
  nU.rightIso e (𝟙_ C.carrier) ((sndImage γP).obj x.1, x.2) ≪≫
    (nU.toFunctor.obj _).mapIso (MonoidalCategoryStruct.leftUnitor (C := C.carrier) x.2)

/-- The action on pairings is natural in the pair acting. -/
theorem orbit_rightIso_natural (m : U.carrier) (n : C.identityBimodule.carrier)
    {q q' : P.carrier × C.carrier} (f : q ⟶ q') :
    (nU.toFunctor.obj m).obj n ⊴ᵣ γT.proj.map f ≫ (nU.rightIso m n q').hom =
      (nU.rightIso m n q).hom ≫ (nU.toFunctor.map (m ⊴ᵣ f.1)).app _ ≫
        (nU.toFunctor.obj _).map (n ⊴ᵣ f.2) := by
  simpa using nU.rightIso_naturality (𝟙 m) (𝟙 n) f

/-- The action on pairings is natural in the objects paired. -/
theorem orbit_rightIso_natural_left {m m' : U.carrier} (g : m ⟶ m')
    {n n' : C.identityBimodule.carrier} (g' : n ⟶ n') (q : P.carrier × C.carrier) :
    ((nU.toFunctor.map g).app n ≫ (nU.toFunctor.obj m').map g') ⊵ᵣ γT.proj.obj q ≫
        (nU.rightIso m' n' q).hom =
      (nU.rightIso m n q).hom ≫ (nU.toFunctor.map (g ⊵ᵣ q.1)).app _ ≫
        (nU.toFunctor.obj _).map (g' ⊵ᵣ q.2) := by
  simpa using nU.rightIso_naturality g g' (𝟙 q)

/-- The generator is moved naturally. -/
theorem orbitGenerator_naturality {x x' : D.carrier × C.carrier} (f : x ⟶ x') :
    _ ⊴ᵣ γT.proj.map ((sndImage γP).map f.1 ×ₘ f.2) ≫ (orbitGenerator γP e nU x').hom =
      (orbitGenerator γP e nU x).hom ≫ (orbitPure γP e nU).map f := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (orbit_rightIso_natural nU e (𝟙_ C.carrier)
      ((sndImage γP).map f.1 ×ₘ f.2))).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (_ ≫ ·) (((nU.toFunctor.obj _).map_comp _ _).symm.trans
    ((congrArg (nU.toFunctor.obj _).map (leftUnitor_naturality f.2)).trans
      ((nU.toFunctor.obj _).map_comp _ _)))).trans ?_
  exact (NatTrans.naturality_assoc _ _ _).symm

/-- The generator sends products to translates. -/
theorem orbitGenerator_mul (x y : D.carrier × C.carrier) :
    _ ⊴ᵣ (sndTranslateMul γP γT x y).hom ≫ (orbitGenerator γP e nU (x ⊗ y)).hom =
      (αᵣ _ (sndTranslate γP γT x) (sndTranslate γP γT y)).hom ≫
        (orbitGenerator γP e nU x).hom ⊵ᵣ sndTranslate γP γT y ≫
          (orbitTranslate γP e nU x y).hom := by
  let M := sndImage γP
  let n : C.identityBimodule.carrier := 𝟙_ C.carrier
  let p : P.carrier × C.carrier := (M.obj x.1, x.2)
  let q : P.carrier × C.carrier := (M.obj y.1, y.2)
  have hμ := orbit_rightIso_natural nU e n (q := (M.obj x.1 ⊗ M.obj y.1, x.2 ⊗ y.2))
    (q' := (M.obj (x.1 ⊗ y.1), x.2 ⊗ y.2)) (μ M x.1 y.1 ×ₘ 𝟙 (x.2 ⊗ y.2))
  have ha : (nU.toFunctor.obj e).obj n ⊴ᵣ μ γT.proj p q ≫ (nU.rightIso e n (p ⊗ q)).hom ≫
      (nU.toFunctor.map (αᵣ e p.1 q.1).hom).app _ ≫
        (nU.toFunctor.obj _).map (αᵣ n p.2 q.2).hom =
      (αᵣ _ _ _).hom ≫ (nU.rightIso e n p).hom ⊵ᵣ γT.proj.obj q ≫
        (nU.rightIso _ _ q).hom := by
    rw [nU.rightIso_assoc, ← MonoidalRightAction.actionHomRight_comp_assoc,
      Functor.Monoidal.μ_δ, MonoidalRightAction.actionHomRight_id, Category.id_comp]
  have hlam := orbit_rightIso_natural_left nU (m := e ⊙ᵣ p.1) (m' := e ⊙ᵣ p.1) (𝟙 _)
    (n := n ⊙ᵣ p.2) (n' := x.2) (λ_ x.2).hom q
  erw [nU.toFunctor.map_id, NatTrans.id_app, Category.id_comp, MonoidalRightAction.id_actionHomLeft,
    nU.toFunctor.map_id, NatTrans.id_app, Category.id_comp] at hlam
  erw [MonoidalRightAction.actionHomRight_id, (nU.toFunctor.obj _).map_id, Category.comp_id] at hμ
  change _ ⊴ᵣ (μ γT.proj p q ≫ γT.proj.map (μ M x.1 y.1 ×ₘ 𝟙 (x.2 ⊗ y.2))) ≫
      (nU.rightIso e n _).hom ≫ (nU.toFunctor.obj _).map (λ_ (x.2 ⊗ y.2)).hom =
    (αᵣ _ _ _).hom ≫ ((nU.rightIso e n p).hom ≫
        (nU.toFunctor.obj _).map (λ_ x.2).hom) ⊵ᵣ γT.proj.obj q ≫
      (nU.rightIso _ x.2 q).hom ≫ (nU.toFunctor.map (orbitMul M e x.1 y.1).hom).app _
  rw [MonoidalRightAction.comp_actionHomLeft, Category.assoc, reassoc_of% hlam, ← reassoc_of% ha,
    MonoidalRightAction.actionHomRight_comp, Category.assoc, reassoc_of% hμ]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  have key : ∀ {O : Type u} [Category.{v} O] (F : U.carrier ⥤ C.carrier ⥤ O) {m₁ m₂ m₃ : U.carrier}
      {n₁ n₂ n₃ : C.carrier} {a : m₁ ⟶ m₂} {b : m₂ ⟶ m₃} {g : m₁ ⟶ m₃} {c : n₁ ⟶ n₂}
      {d : n₂ ⟶ n₃} {f : n₁ ⟶ n₃}, a ≫ b = g → c ≫ d = f →
      (F.map g).app n₁ ≫ (F.obj m₃).map f =
        (F.map a).app n₁ ≫ (F.obj m₂).map c ≫ (F.obj m₂).map d ≫ (F.map b).app n₃ := by
    intro _ _ F _ _ _ _ _ _ a b g c d f h₁ h₂
    subst h₁ h₂
    simp
  refine key (nU.toFunctor : U.carrier ⥤ C.carrier ⥤ UC.carrier) ?_ ?_
  · exact Iso.hom_inv_id_assoc _ _
  · change (α_ _ _ _).inv ≫ (λ_ x.2).hom ▷ y.2 = (λ_ (x.2 ⊗ y.2)).hom
    simp

variable (γP) in
/-- The balancing on orbit pairings. -/
noncomputable abbrev orbitBalance (x : D.carrier × C.carrier) (a : A.carrier) :
    (orbitPure γP e nU).obj (x.1 ⊗ (D.central.right.obj a).1, x.2) ≅
      (orbitPure γP e nU).obj (x.1, (C.central.left.obj a).1 ⊗ x.2) :=
  (nU.toFunctor.mapIso ((orbitMul (sndImage γP) e x.1 _).symm ≪≫
    (MonoidalRightAction.actionLeft P.carrier _).mapIso (γP.rightIso.app a).symm)).app _ ≪≫
      nU.balance _ a x.2

variable {Q : CentralAlgebra B B} {γQ : CentralAlgebraComposition D C Q}
  {γT' : CentralAlgebraComposition C Q T}
  {α : ∀ (c : C.carrier) (d : D.carrier) (c' : C.carrier),
    γT.proj.obj (γP.proj.obj (c, d), c') ≅ γT'.proj.obj (c, γQ.proj.obj (d, c'))}

variable (α) in
/-- An associativity, read on the objects moving the generator. -/
abbrev sndTranslateIso (x : D.carrier × C.carrier) :
    sndTranslate γP γT x ≅ γT'.proj.obj (𝟙_ C.carrier, γQ.proj.obj x) :=
  α (𝟙_ C.carrier) x.1 x.2

/-- The middle isomorphism moves pairings by the balancing. -/
theorem orbitTranslate_middle (y : D.carrier × C.carrier) (a : A.carrier) :
    (orbitPure γP e nU).obj y ⊴ᵣ
        (γT.proj.map (γP.rightIso.inv.app a ×ₘ 𝟙 (𝟙_ C.carrier)) ≫ γT.middle.hom.app a ≫
          γT.proj.map (ε γP.proj ×ₘ 𝟙 (C.central.left.obj a).1)) ≫
        (orbitTranslate γP e nU y (𝟙_ D.carrier, (C.central.left.obj a).1)).hom =
      (orbitTranslate γP e nU y ((D.central.right.obj a).1, 𝟙_ C.carrier)).hom ≫
        (orbitPure γP e nU).map (𝟙 (y.1 ⊗ (D.central.right.obj a).1) ×ₘ (ρ_ y.2).hom) ≫
          (orbitBalance γP e nU y a).hom ≫
            (orbitPure γP e nU).map ((ρ_ y.1).inv ×ₘ ((C.central.left.obj a).2.β y.2).hom) := by
  let M := sndImage γP
  let m : U.carrier := e ⊙ᵣ M.obj y.1
  let n : C.identityBimodule.carrier := y.2
  let R := (D.central.right.obj a).1
  let L := (C.central.left.obj a).1
  let σ := γP.rightIso.inv.app a
  have h₁ := orbit_rightIso_natural nU m n (q := (M.obj R, 𝟙_ C.carrier))
    (q' := (P.rightFunctor.obj a, 𝟙_ C.carrier)) (σ ×ₘ 𝟙 (𝟙_ C.carrier))
  have h₂ := orbit_rightIso_natural nU m n (q := (𝟙_ P.carrier, L))
    (q' := (M.obj (𝟙_ D.carrier), L)) (ε γP.proj ×ₘ 𝟙 L)
  erw [MonoidalRightAction.actionHomRight_id, (nU.toFunctor.obj _).map_id, Category.comp_id]
    at h₁ h₂
  have hm := nU.rightIso_middle a m n
  have hu : (ρᵣ m).inv ≫ m ⊴ᵣ ε γP.proj ≫ (orbitMul M e y.1 (𝟙_ D.carrier)).hom =
      e ⊴ᵣ M.map (ρ_ y.1).inv := by
    rw [← cancel_mono (e ⊴ᵣ M.map (ρ_ y.1).hom)]
    simp only [Category.assoc]
    have hε : ε M = ε γP.proj := by
      change ε γP.proj ≫ γP.proj.map (ε (inclRight C.carrier D.carrier)) = _
      have hi : ε (inclRight C.carrier D.carrier) = 𝟙 (𝟙_ (C.carrier × D.carrier)) :=
        Prod.ext (by simp; rfl) (by simp)
      exact (congrArg (ε γP.proj ≫ ·) ((congrArg γP.proj.map hi).trans (γP.proj.map_id _))).trans
        (Category.comp_id _)
    refine ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans (congrArg ((ρᵣ m).inv ≫ ·)
      ((congrArg (fun t ↦ m ⊴ᵣ t ≫ _) hε.symm).trans
      (orbitMul_unit M e y.1)))).trans ((Iso.inv_hom_id _).trans ?_)
    rw [← MonoidalRightAction.actionHomRight_comp, ← M.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id]
    exact (MonoidalRightAction.actionHomRight_id _ _).symm
  have key : ∀ {O : Type u} [Category.{v} O] (F : U.carrier ⥤ C.carrier ⥤ O)
      {o₁ o₂ o₃ o₄ : O} {mR m' mP mU mL jR j₁ : U.carrier} {n₁ n₀ nL nR : C.carrier}
      {a₁ : o₁ ⟶ o₂} {a₂ : o₂ ⟶ o₃} {a₃ : o₃ ⟶ o₄} {r₁ : o₁ ⟶ (F.obj mR).obj n₁}
      {r₂ : o₂ ⟶ (F.obj mP).obj n₁} {r₃ : o₃ ⟶ (F.obj mU).obj nR}
      {r₄ : o₄ ⟶ (F.obj mL).obj nR} {s : mR ⟶ mP} {t : mU ⟶ mL} {ρ : n₁ ⟶ n₀}
      {bal : (F.obj mP).obj n₀ ⟶ (F.obj m').obj nL} {c : nL ⟶ nR} {o' : mR ≅ jR} {o'' : mL ⟶ j₁}
      {u : mU ≅ m'} {w : m' ⟶ j₁} {idR : jR ⟶ jR},
      a₁ ≫ r₂ = r₁ ≫ (F.map s).app n₁ → a₃ ≫ r₄ = r₃ ≫ (F.map t).app nR →
      r₂ ≫ (F.obj mP).map ρ ≫ bal ≫ (F.obj m').map c = a₂ ≫ r₃ ≫ (F.map u.hom).app nR →
      u.inv ≫ t ≫ o'' = w → idR = 𝟙 jR →
      (a₁ ≫ a₂ ≫ a₃) ≫ r₄ ≫ (F.map o'').app nR =
        (r₁ ≫ (F.map o'.hom).app n₁) ≫ ((F.map idR).app n₁ ≫ (F.obj jR).map ρ) ≫
          ((F.map (o'.inv ≫ s)).app n₀ ≫ bal) ≫ (F.map w).app nL ≫ (F.obj j₁).map c := by
    intro O _ F o₁ o₂ o₃ o₄ mR m' mP mU mL jR j₁ n₁ n₀ nL nR a₁ a₂ a₃ r₁ r₂ r₃ r₄ s t ρ bal c o' o''
      u w idR
      e₁ e₂ e₃ e₄ e₅
    subst e₄ e₅
    have e₃' : a₂ ≫ r₃ = r₂ ≫ (F.obj _).map ρ ≫ bal ≫ (F.obj _).map c ≫ (F.map u.inv).app _ := by
      rw [reassoc_of% e₃, ← NatTrans.comp_app, ← Functor.map_comp]
      simp
    simp only [Category.assoc]
    rw [reassoc_of% e₂, reassoc_of% e₃', reassoc_of% e₁]
    simp
  refine Eq.trans (congrArg (· ≫ _) (Eq.trans (MonoidalRightAction.actionHomRight_comp _ _ _)
    (congrArg (_ ≫ ·) (MonoidalRightAction.actionHomRight_comp _ _ _)))) ?_
  exact (key (nU.toFunctor : U.carrier ⥤ C.carrier ⥤ UC.carrier) h₁ h₂ hm hu
        ((congrArg (e ⊴ᵣ ·) (M.map_id _)).trans (MonoidalRightAction.actionHomRight_id _ _)))

variable (hassoc : IsAssociativity γP γT γQ γT' α)

include hassoc in
/-- The images of pairs in the triple composite multiply as pairs do. -/
theorem sndTranslateMul_assoc (x y : D.carrier × C.carrier) :
    ((sndTranslateIso α x).hom ⊗ₘ (sndTranslateIso α y).hom) ≫
        μ γT'.proj (𝟙_ C.carrier, γQ.proj.obj x) (𝟙_ C.carrier, γQ.proj.obj y) ≫
          γT'.proj.map ((λ_ (𝟙_ C.carrier)).hom ×ₘ μ γQ.proj x y) =
      (sndTranslateMul γP γT x y).hom ≫ (sndTranslateIso α (x ⊗ y)).hom := by
  have ht := hassoc.tensor (𝟙_ C.carrier) (𝟙_ C.carrier) x.1 y.1 x.2 y.2
  have hn := hassoc.naturality (λ_ (𝟙_ C.carrier)).hom (𝟙 (x ⊗ y).1) (𝟙 (x ⊗ y).2)
  have e₁ : γT'.proj.map ((λ_ (𝟙_ C.carrier)).hom ×ₘ μ γQ.proj x y) =
      γT'.proj.map (𝟙 _ ×ₘ μ γQ.proj x y) ≫
        γT'.proj.map ((λ_ (𝟙_ C.carrier)).hom ×ₘ γQ.proj.map (𝟙 (x ⊗ y).1 ×ₘ 𝟙 (x ⊗ y).2)) := by
    rw [← γT'.proj.map_comp]
    refine congrArg γT'.proj.map (Prod.ext (Category.id_comp _).symm ?_)
    exact ((congrArg (μ γQ.proj x y ≫ ·) (γQ.proj.map_id (x ⊗ y))).trans
      (Category.comp_id _)).symm
  have e₂ : (sndTranslateMul γP γT x y).hom =
      μ γT.proj (γP.proj.obj (𝟙_ _, x.1), x.2) (γP.proj.obj (𝟙_ _, y.1), y.2) ≫
        γT.proj.map (μ γP.proj (𝟙_ _, x.1) (𝟙_ _, y.1) ×ₘ 𝟙 (x.2 ⊗ y.2)) ≫
          γT.proj.map (γP.proj.map ((λ_ (𝟙_ C.carrier)).hom ×ₘ 𝟙 (x ⊗ y).1) ×ₘ 𝟙 (x ⊗ y).2) := by
    rw [← γT.proj.map_comp]
    refine congrArg (_ ≫ ·) (congrArg γT.proj.map (Prod.ext ?_ (Category.id_comp _).symm))
    exact congrArg (_ ≫ ·) (congrArg γP.proj.map (Prod.ext (by simp; rfl) (by simp)))
  rw [e₁, e₂]
  refine ((reassoc_of% ht) _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) hn.symm).trans (Category.assoc _ _ _).symm)

include hassoc in
/-- Moving a pair past an image of `A` is the balancing on the generator. -/
theorem orbit_balance (y : D.carrier × C.carrier) (a : A.carrier) :
    _ ⊴ᵣ (γT'.proj.map (𝟙 (𝟙_ C.carrier) ×ₘ (middleBalance γQ.middle y.1 a y.2).hom) ≫
          (α (𝟙_ _) y.1 ((C.central.left.obj a).1 ⊗ y.2)).inv) ≫
        (orbitGenerator γP e nU (y.1, (C.central.left.obj a).1 ⊗ y.2)).hom =
      (_ ⊴ᵣ (α (𝟙_ _) (y.1 ⊗ (D.central.right.obj a).1) y.2).inv ≫
        (orbitGenerator γP e nU (y.1 ⊗ (D.central.right.obj a).1, y.2)).hom) ≫
          (orbitBalance γP e nU y a).hom := by
  let R := (D.central.right.obj a).1
  let L := (C.central.left.obj a).1
  let l : D.carrier × C.carrier := (R, 𝟙_ C.carrier)
  let m : D.carrier × C.carrier := (𝟙_ D.carrier, L)
  let j (x : D.carrier × C.carrier) := sndTranslateIso α x
  let Φ {x x' : D.carrier × C.carrier} (f : γQ.proj.obj x ⟶ γQ.proj.obj x') :=
    γT'.proj.map (𝟙 (𝟙_ C.carrier) ×ₘ f)
  let θ : sndTranslate γP γT l ⟶ sndTranslate γP γT m :=
    γT.proj.map (γP.rightIso.inv.app a ×ₘ 𝟙 (𝟙_ C.carrier)) ≫ γT.middle.hom.app a ≫
      γT.proj.map (ε γP.proj ×ₘ 𝟙 L)
  let θQ : γQ.proj.obj l ⟶ γQ.proj.obj m := γQ.middle.hom.app a
  let core := δ γQ.proj y l ≫ γQ.proj.obj y ◁ θQ ≫ μ γQ.proj y m
  let core' := (j (y ⊗ l)).hom ≫ Φ core ≫ (j (y ⊗ m)).inv
  have hθ : (j l).hom ≫ Φ θQ = θ ≫ (j m).hom := by
    have h := congrArg (γT.proj.map (γP.rightIso.inv.app a ×ₘ 𝟙 (𝟙_ C.carrier)) ≫ ·)
      (hassoc.middle_snd a)
    refine Eq.trans ?_ (h.trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
      (Category.assoc _ _ _).symm))
    have hσ : γT.proj.map (γP.rightIso.inv.app a ×ₘ 𝟙 (𝟙_ C.carrier)) ≫
        γT.proj.map (γP.rightIso.hom.app a ×ₘ 𝟙 (𝟙_ C.carrier)) =
          𝟙 (sndTranslate γP γT l) :=
      (γT.proj.map_comp _ _).symm.trans ((congrArg γT.proj.map
        (Prod.ext (Iso.inv_hom_id_app _ _) (Category.comp_id _))).trans (γT.proj.map_id _))
    exact ((congrArg (· ≫ _) hσ).trans (Category.id_comp _)).symm.trans (Category.assoc _ _ _)
  have hcore : (sndTranslateMul γP γT y l).hom ≫ core' =
      sndTranslate γP γT y ◁ θ ≫ (sndTranslateMul γP γT y m).hom := by
    rw [← cancel_mono (j (y ⊗ m)).hom]
    simp only [core', Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← reassoc_of% (sndTranslateMul_assoc hassoc y l), ← sndTranslateMul_assoc hassoc y m]
    have hT : sndTranslate γP γT y ◁ θ ≫ ((j y).hom ⊗ₘ (j m).hom) =
        ((j y).hom ⊗ₘ (j l).hom) ≫ _ ◁ Φ θQ := by
      rw [whiskerLeft_comp_tensorHom, ← hθ, tensorHom_comp_whiskerLeft]
    erw [reassoc_of% hT]
    refine congrArg (_ ≫ ·) ?_
    simp only [Φ]
    erw [μ_natural_right_assoc, ← γT'.proj.map_comp, ← γT'.proj.map_comp]
    refine congrArg (fun t ↦ μ γT'.proj _ _ ≫ γT'.proj.map t) (Prod.ext ?_ ?_)
    · change (λ_ (𝟙_ C.carrier)).hom ≫ 𝟙 _ =
        𝟙_ C.carrier ◁ 𝟙 (𝟙_ C.carrier) ≫ (λ_ (𝟙_ C.carrier)).hom
      simp
    · change μ γQ.proj y l ≫ δ γQ.proj y l ≫ γQ.proj.obj y ◁ θQ ≫ μ γQ.proj y m =
        γQ.proj.obj y ◁ θQ ≫ μ γQ.proj y m
      simp
  have hc := translate_whiskerLeft (sndTranslateMul γP γT y l) hcore
    (orbitGenerator_mul e nU y l) (orbitGenerator_mul e nU y m) (orbitTranslate_middle e nU y a)
  let u : (y.1 ⊗ R, y.2) ⟶ y ⊗ l := 𝟙 (y.1 ⊗ R) ×ₘ (ρ_ y.2).inv
  let v : y ⊗ m ⟶ (y.1, L ⊗ y.2) := (ρ_ y.1).hom ×ₘ ((C.central.left.obj a).2.β y.2).inv
  have hn {x x' : D.carrier × C.carrier} (f : x ⟶ x') :
      Φ (γQ.proj.map f) ≫ (j x').inv =
        (j x).inv ≫ γT.proj.map ((sndImage γP).map f.1 ×ₘ f.2) := by
    exact (Iso.eq_inv_comp _).2 ((Category.assoc _ _ _).symm.trans
      ((Iso.comp_inv_eq _).2 (hassoc.naturality (𝟙 (𝟙_ C.carrier)) f.1 f.2).symm))
  have hmap : Φ (middleBalance γQ.middle y.1 a y.2).hom ≫ (j (y.1, L ⊗ y.2)).inv =
      (j (y.1 ⊗ R, y.2)).inv ≫ γT.proj.map ((sndImage γP).map u.1 ×ₘ u.2) ≫ core' ≫
        γT.proj.map ((sndImage γP).map v.1 ×ₘ v.2) := by
    erw [← reassoc_of% (hn u)]
    simp only [core', Category.assoc, Iso.inv_hom_id_assoc]
    erw [← hn v]
    refine Eq.trans (congrArg (· ≫ _) ?_)
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))
    refine Eq.trans ?_ ((γT'.proj.map_comp _ _).trans (congrArg (_ ≫ ·) (γT'.proj.map_comp _ _)))
    refine congrArg γT'.proj.map
      (Prod.ext ((Category.id_comp _).trans (Category.id_comp _)).symm ?_)
    exact middleBalance_eq_whiskeredMiddle (fun b y ↦ γQ.middle_whiskerRight b y) y.1 a y.2
  refine (congrArg (fun t ↦ (_ ⊴ᵣ t) ≫ _) hmap).trans ?_
  refine Eq.trans (congrArg (· ≫ _) (Eq.trans (MonoidalRightAction.actionHomRight_comp _ _ _)
    (congrArg (_ ≫ ·) (Eq.trans (MonoidalRightAction.actionHomRight_comp _ _ _)
      (congrArg (_ ≫ ·) (MonoidalRightAction.actionHomRight_comp _ _ _)))))) ?_
  simp only [Category.assoc]
  refine Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm
  erw [orbitGenerator_naturality e nU v, reassoc_of% hc,
    reassoc_of% (orbitGenerator_naturality e nU u)]
  refine congrArg (_ ≫ ·) ?_
  have key {O : Type u} [Category.{v} O] {o₁ o₂ o₃ o₄ : O} {p₁ : o₁ ⟶ o₂} {p₂ : o₂ ⟶ o₁}
      {q₁ : o₃ ⟶ o₄} {q₂ : o₄ ⟶ o₃} {bb : o₁ ⟶ o₃} (h₁ : p₁ ≫ p₂ = 𝟙 o₁) (h₂ : q₁ ≫ q₂ = 𝟙 o₃) :
      p₁ ≫ p₂ ≫ bb ≫ q₁ ≫ q₂ = bb := by
    rw [reassoc_of% h₁, h₂, Category.comp_id]
  refine key ?_ ?_
  · exact ((orbitPure γP e nU).map_comp _ _).symm.trans ((congrArg (orbitPure γP e nU).map
      (Prod.ext (Category.id_comp _) (Iso.inv_hom_id _))).trans ((orbitPure γP e nU).map_id _))
  · exact ((orbitPure γP e nU).map_comp _ _).symm.trans ((congrArg (orbitPure γP e nU).map
      (Prod.ext (Iso.inv_hom_id _) (Iso.hom_inv_id _))).trans ((orbitPure γP e nU).map_id _))

omit hassoc in
/-- If the images of `D` move `e` freely, the pairing of `e` with the unit generates the whiskered
bimodule freely over the composite of `D` and `C`. -/
theorem isEquivalence_orbitGenerator [(orbit (sndImage γP) e).IsEquivalence]
    (hassoc : AreAssociated γP γT γQ γT') :
    (inclRight C.carrier Q.carrier ⋙ γT'.proj ⋙ MonoidalRightAction.actionLeft T.carrier
      ((nU.toFunctor.obj e).obj (𝟙_ C.carrier))).IsEquivalence := by
  obtain ⟨α, hα⟩ := hassoc
  let z := (nU.toFunctor.obj e).obj (𝟙_ C.carrier)
  let K := inclRight C.carrier Q.carrier ⋙ γT'.proj ⋙ MonoidalRightAction.actionLeft T.carrier z
  have hK : IsCocontinuousLinear k K :=
    γT'.isCocontinuousLinear_inclRight.comp (UC.toTensorCatBimodule.isCocontinuousLinear_right' z)
  have hj : IsCocontinuousLinear k (orbit (sndImage γP) e) :=
    γP.isCocontinuousLinear_inclRight.comp (U.toTensorCatBimodule.isCocontinuousLinear_right' e)
  have := γP.rightIso_isMonoidal
  let := MonoidalCategory.selRightfAction D.carrier
  let := restrictRightAction D.rightFunctor D.carrier
  let := restrictLeftAction C.leftFunctor C.carrier
  let := orbitRightLinear e D.rightFunctor (F := sndImage γP) (S := P.rightFunctor) γP.rightIso
  let φ (d : D.carrier) (c : C.carrier) :
      K.obj (γQ.proj.obj (d, c)) ≅ (orbitPure γP e nU).obj (d, c) :=
    (MonoidalRightAction.actionLeft T.carrier z).mapIso (α (𝟙_ _) d c).symm ≪≫
      orbitGenerator γP e nU (d, c)
  have hφ {x x' : D.carrier × C.carrier} (f : x ⟶ x') :
      K.map (γQ.proj.map f) ≫ (φ x'.1 x'.2).hom = (φ x.1 x.2).hom ≫ (orbitPure γP e nU).map f := by
    have hn : γT'.proj.map (𝟙 (𝟙_ C.carrier) ×ₘ γQ.proj.map f) ≫
        (α (𝟙_ _) x'.1 x'.2).inv =
          (α (𝟙_ _) x.1 x.2).inv ≫ γT.proj.map ((sndImage γP).map f.1 ×ₘ f.2) :=
      (Iso.eq_inv_comp _).2 ((Category.assoc _ _ _).symm.trans
        ((Iso.comp_inv_eq _).2 (hα.naturality (𝟙 (𝟙_ C.carrier)) f.1 f.2).symm))
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (((MonoidalRightAction.actionHomRight_comp _ _ _).symm.trans (congrArg (z ⊴ᵣ ·) hn)).trans
        (MonoidalRightAction.actionHomRight_comp _ _ _)))).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    exact (congrArg (_ ≫ ·) (orbitGenerator_naturality e nU f)).trans (Category.assoc _ _ _).symm
  refine BalancedFunctor.isEquivalence_of_pureIso rfl γQ.universal
    (nU.universal.precompFst (orbit (sndImage γP) e) hj) K hK
    (F := orbit (sndImage γP) e ⋙ nU.toFunctor) rfl φ (fun {m m'} f n ↦ ?_) (fun m {n n'} g ↦ ?_)
    (fun m a n ↦ (orbitBalance γP e nU (m, n) a).hom) (fun m a n ↦ ?_) fun m a n ↦ ?_
  · exact (hφ ((f, 𝟙 n) : (m, n) ⟶ (m', n))).trans (congrArg (_ ≫ ·)
      ((congrArg (_ ≫ ·) ((nU.toFunctor.obj _).map_id n)).trans (Category.comp_id _)))
  · exact (hφ ((𝟙 m, g) : (m, n) ⟶ (m, n'))).trans (congrArg (_ ≫ ·)
      ((congrArg (· ≫ _) (congr_app ((orbit (sndImage γP) e ⋙ nU.toFunctor).map_id m) n)).trans
        (Category.id_comp _)))
  · refine heq_of_eq ?_
    exact congrArg (_ ≫ ·) (((congrArg (_ ≫ ·) ((nU.toFunctor.obj _).map_id _)).trans
      (Category.comp_id _))).symm
  · exact (((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (MonoidalRightAction.actionHomRight_comp _ _ _).symm)).trans
        (orbit_balance e nU hα (m, n) a))

end CentralAlgebraComposition

namespace CentralAlgebra.MopPairing

attribute [local instance] endofunctorMonoidalCategory

variable {k : Type w} [CommRing k] {A B : BraidedTensorCat.{w, w, w + 1} k}
  {C T : CentralAlgebra A B} {D : CentralAlgebra B A} (h : MopPairing C D)
  {P : CentralAlgebra A A} {Q : CentralAlgebra B B}
  {γP : CentralAlgebraComposition C D P} {γQ : CentralAlgebraComposition D C Q}
  {γT : CentralAlgebraComposition P C T} {γT' : CentralAlgebraComposition C Q T}
  {l : CentralAlgebraComposition (CentralAlgebra.id A) C C}

/-- `UC` is free of rank one over `Q` acting from the right through `T`. -/
theorem isEquivalence_leftUnitGenerator [h.functor.IsEquivalence]
    (G : P.carrier ⥤ CocontinuousLinearFunctor k C.carrier C.carrier) [G.Monoidal]
    (α : γP.proj ⋙ G ≅ h.pairAction) [NatTrans.IsMonoidal α.hom]
    (hG : ∀ m, IsCocontinuousLinear k ((rightEndofunctor G).flip.obj m))
    (hassoc : CentralAlgebraComposition.AreAssociated γP γT γQ γT')
    {UC : CenteredBimodule C T}
    (nU : HorizontalComposition l γT (h.unit G α hG) C.identityBimodule UC) :
    (inclRight C.carrier Q.carrier ⋙ γT'.proj ⋙ MonoidalRightAction.actionLeft T.carrier
      ((nU.toFunctor.obj (𝟙_ C.carrier)).obj (𝟙_ C.carrier))).IsEquivalence := by
  obtain ⟨i⟩ := h.nonempty_unit_inclRight G α
  have : (unmopFunctor C.carrier).IsEquivalence :=
    (MonoidalOpposite.unmopEquiv C.carrier).isEquivalence_functor
  have hu : (h.functor ⋙ unmopFunctor C.carrier).IsEquivalence :=
    Functor.isEquivalence_trans _ _
  have : (orbit (Z := (h.unit G α hG).carrier) (CentralAlgebraComposition.sndImage γP)
      (MonoidalCategoryStruct.tensorUnit (C := C.carrier))).IsEquivalence :=
    @Functor.isEquivalence_of_iso _ _ _ _ _ _ i.symm hu
  exact CentralAlgebraComposition.isEquivalence_orbitGenerator _ nU hassoc

end CentralAlgebra.MopPairing

end Canon
