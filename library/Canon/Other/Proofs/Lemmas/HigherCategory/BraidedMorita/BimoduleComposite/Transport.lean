import Canon.Other.Proofs.HigherCategory.BraidedMorita.Equivalence
import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.Comparison

/-!
# Composites are invariant under equivalence

A balanced functor compatible with the outer actions can be lifted through a bimodule functor
which is an equivalence. Hence a centred bimodule equivalent to a vertical composite of two
centred bimodules is a composite of them.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.15.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.LaxRightLinear Functor.OplaxLeftLinear Functor.OplaxRightLinear

namespace Canon

universe w v u u₁ u₂ u₃ u₄ u₅ u₆

variable {k : Type w} [CommRing k]
  {C : Type u₁} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{v} E] [MonoidalCategory E] [Preadditive E] [Linear k E]
  {M : Type u₄} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory k C D M]
  {N : Type u₅} [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction D N] [MonoidalRightAction E N] [BimoduleCategory k D E N]
  {P P' : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction C P] [MonoidalRightAction E P] [BimoduleCategory k C E P]
  [Category.{v} P'] [Preadditive P'] [Linear k P']
  [MonoidalLeftAction C P'] [MonoidalRightAction E P'] [BimoduleCategory k C E P']

/-- The two comparisons of a bimodule functor, read backwards, commute. -/
theorem BimoduleFunctor.map_middle_δ (G : BimoduleFunctor k C E P' P) (c : C) (x : P') (e : E) :
    letI := G.leftLinear
    letI := G.rightLinear
    G.toFunctor.map (BimoduleCategory.middle k c x e).hom ≫
        δₗ G.toFunctor c (x ⊙ᵣ e) ≫ c ⊴ₗ δᵣ G.toFunctor x e =
      δᵣ G.toFunctor (c ⊙ₗ x) e ≫ δₗ G.toFunctor c x ⊵ᵣ e ≫
        (BimoduleCategory.middle k c (G.toFunctor.obj x) e).hom := by
  let := G.leftLinear
  let := G.rightLinear
  rw [← cancel_mono (c ⊴ₗ μᵣ G.toFunctor x e), ← cancel_mono (μₗ G.toFunctor c (x ⊙ᵣ e))]
  simp only [Category.assoc]
  rw [← G.μ_middle]
  simp [← MonoidalLeftAction.actionHomRight_comp_assoc,
    ← MonoidalRightAction.comp_actionHomLeft_assoc]

namespace BimoduleBalancedFunctor

variable (T : BimoduleBalancedFunctor k C D E M N P) (G : BimoduleFunctor k C E P' P)
  [G.toFunctor.IsEquivalence] (h : IsRightExactLinear k G.toFunctor.inv)

/-- The counit of an equivalence underlying a bimodule functor. -/
noncomputable def counit (x : P) : G.toFunctor.obj (G.toFunctor.inv.obj x) ≅ x :=
  G.toFunctor.asEquivalence.counitIso.app x

/-- The left comparison of a lift. -/
noncomputable def liftLeftIso (c : C) (m : M) (n : N) :
    c ⊙ₗ G.toFunctor.inv.obj ((T.toFunctor.obj m).obj n) ≅
      G.toFunctor.inv.obj ((T.toFunctor.obj (c ⊙ₗ m)).obj n) :=
  letI := G.leftLinear
  G.toFunctor.preimageIso ((Functor.LeftLinear.μₗIso G.toFunctor c _).symm ≪≫
    (MonoidalLeftAction.actionLeft P c).mapIso (counit G _) ≪≫ T.leftIso c m n ≪≫
      (counit G _).symm)

/-- The right comparison of a lift. -/
noncomputable def liftRightIso (m : M) (n : N) (e : E) :
    G.toFunctor.inv.obj ((T.toFunctor.obj m).obj n) ⊙ᵣ e ≅
      G.toFunctor.inv.obj ((T.toFunctor.obj m).obj (n ⊙ᵣ e)) :=
  letI := G.rightLinear
  G.toFunctor.preimageIso ((Functor.RightLinear.μᵣIso G.toFunctor _ e).symm ≪≫
    (MonoidalRightAction.actionRight P e).mapIso (counit G _) ≪≫ T.rightIso m n e ≪≫
      (counit G _).symm)

@[reassoc]
theorem map_liftLeftIso (c : C) (m : M) (n : N) :
    letI := G.leftLinear
    G.toFunctor.map (T.liftLeftIso G c m n).hom ≫ (counit G _).hom =
      δₗ G.toFunctor c _ ≫ c ⊴ₗ (counit G _).hom ≫ (T.leftIso c m n).hom := by
  simp [liftLeftIso]
  refine congrArg (_ ≫ ·) ?_
  change (c ⊴ₗ (counit G _).hom ≫ (T.leftIso c m n).hom ≫ (counit G _).inv) ≫ _ = _
  simp

@[reassoc]
theorem map_liftRightIso (m : M) (n : N) (e : E) :
    letI := G.rightLinear
    G.toFunctor.map (T.liftRightIso G m n e).hom ≫ (counit G _).hom =
      δᵣ G.toFunctor _ e ≫ (counit G _).hom ⊵ᵣ e ≫ (T.rightIso m n e).hom := by
  simp [liftRightIso]
  refine congrArg (_ ≫ ·) ?_
  change ((counit G _).hom ⊵ᵣ e ≫ (T.rightIso m n e).hom ≫ (counit G _).inv) ≫ _ = _
  simp

@[reassoc (attr := simp)]
theorem counit_naturality {x y : P} (f : x ⟶ y) :
    G.toFunctor.map (G.toFunctor.inv.map f) ≫ (counit G y).hom = (counit G x).hom ≫ f :=
  G.toFunctor.asEquivalence.counitIso.hom.naturality f

@[reassoc (attr := simp)]
theorem left_counit_naturality (c : C) {x y : P} (f : x ⟶ y) :
    c ⊴ₗ G.toFunctor.map (G.toFunctor.inv.map f) ≫ c ⊴ₗ (counit G y).hom =
      c ⊴ₗ (counit G x).hom ≫ c ⊴ₗ f := by
  rw [← MonoidalLeftAction.actionHomRight_comp, counit_naturality,
    MonoidalLeftAction.actionHomRight_comp]

@[reassoc (attr := simp)]
theorem right_counit_naturality {x y : P} (f : x ⟶ y) (e : E) :
    G.toFunctor.map (G.toFunctor.inv.map f) ⊵ᵣ e ≫ (counit G y).hom ⊵ᵣ e =
      (counit G x).hom ⊵ᵣ e ≫ f ⊵ᵣ e := by
  rw [← MonoidalRightAction.comp_actionHomLeft, counit_naturality,
    MonoidalRightAction.comp_actionHomLeft]

@[reassoc]
theorem left_map_liftLeftIso (c c' : C) (m : M) (n : N) :
    letI := G.leftLinear
    c ⊴ₗ G.toFunctor.map (T.liftLeftIso G c' m n).hom ≫ c ⊴ₗ (counit G _).hom =
      c ⊴ₗ δₗ G.toFunctor c' _ ≫ c ⊴ₗ c' ⊴ₗ (counit G _).hom ≫ c ⊴ₗ (T.leftIso c' m n).hom := by
  rw [← MonoidalLeftAction.actionHomRight_comp, map_liftLeftIso]
  simp

@[reassoc]
theorem right_map_liftLeftIso (c : C) (m : M) (n : N) (e : E) :
    letI := G.leftLinear
    G.toFunctor.map (T.liftLeftIso G c m n).hom ⊵ᵣ e ≫ (counit G _).hom ⊵ᵣ e =
      δₗ G.toFunctor c _ ⊵ᵣ e ≫ (c ⊴ₗ (counit G _).hom) ⊵ᵣ e ≫ (T.leftIso c m n).hom ⊵ᵣ e := by
  rw [← MonoidalRightAction.comp_actionHomLeft, map_liftLeftIso]
  simp

@[reassoc]
theorem left_map_liftRightIso (c : C) (m : M) (n : N) (e : E) :
    letI := G.rightLinear
    c ⊴ₗ G.toFunctor.map (T.liftRightIso G m n e).hom ≫ c ⊴ₗ (counit G _).hom =
      c ⊴ₗ δᵣ G.toFunctor _ e ≫ c ⊴ₗ ((counit G _).hom ⊵ᵣ e) ≫ c ⊴ₗ (T.rightIso m n e).hom := by
  rw [← MonoidalLeftAction.actionHomRight_comp, map_liftRightIso]
  simp

@[reassoc]
theorem right_map_liftRightIso (m : M) (n : N) (e e' : E) :
    letI := G.rightLinear
    G.toFunctor.map (T.liftRightIso G m n e).hom ⊵ᵣ e' ≫ (counit G _).hom ⊵ᵣ e' =
      δᵣ G.toFunctor _ e ⊵ᵣ e' ≫ ((counit G _).hom ⊵ᵣ e) ⊵ᵣ e' ≫
        (T.rightIso m n e).hom ⊵ᵣ e' := by
  rw [← MonoidalRightAction.comp_actionHomLeft, map_liftRightIso]
  simp

theorem lift_hom_ext {x : P'} {y : P} {f g : x ⟶ G.toFunctor.inv.obj y}
    (hfg : G.toFunctor.map f ≫ (counit G y).hom = G.toFunctor.map g ≫ (counit G y).hom) :
    f = g :=
  G.toFunctor.map_injective ((cancel_mono _).1 hfg)

/-- A balanced functor compatible with the outer actions, lifted through an equivalence of
bimodules. -/
noncomputable def lift : BimoduleBalancedFunctor k C D E M N P' where
  toBalancedFunctor := T.toBalancedFunctor.postcompObj ⟨G.toFunctor.inv, h⟩
  leftIso := T.liftLeftIso G
  rightIso := T.liftRightIso G
  leftIso_naturality_left {c c'} f m n := lift_hom_ext G <| by
    simp [BalancedFunctor.postcompObj, -Functor.fun_inv_map, -Equivalence.fun_inv_map,
      map_liftLeftIso, map_liftLeftIso_assoc]
    rw [← MonoidalLeftAction.action_exchange_assoc, T.leftIso_naturality_left]
  leftIso_naturality_middle c {m m'} g n := lift_hom_ext G <| by
    simp [BalancedFunctor.postcompObj, -Functor.fun_inv_map, -Equivalence.fun_inv_map,
      map_liftLeftIso, map_liftLeftIso_assoc]
    rw [T.leftIso_naturality_middle]
  leftIso_naturality_right c m {n n'} f := lift_hom_ext G <| by
    simp [BalancedFunctor.postcompObj, -Functor.fun_inv_map, -Equivalence.fun_inv_map,
      map_liftLeftIso, map_liftLeftIso_assoc]
    rw [T.leftIso_naturality_right]
  rightIso_naturality_left {m m'} g n e := lift_hom_ext G <| by
    simp [BalancedFunctor.postcompObj, -Functor.fun_inv_map, -Equivalence.fun_inv_map,
      map_liftRightIso, map_liftRightIso_assoc]
    rw [T.rightIso_naturality_left]
  rightIso_naturality_middle m {n n'} f e := lift_hom_ext G <| by
    simp [BalancedFunctor.postcompObj, -Functor.fun_inv_map, -Equivalence.fun_inv_map,
      map_liftRightIso, map_liftRightIso_assoc]
    rw [T.rightIso_naturality_middle]
  rightIso_naturality_right m n {e e'} f := lift_hom_ext G <| by
    simp [BalancedFunctor.postcompObj, -Functor.fun_inv_map, -Equivalence.fun_inv_map,
      map_liftRightIso, map_liftRightIso_assoc]
    rw [MonoidalRightAction.action_exchange_assoc, T.rightIso_naturality_right]
  leftIso_assoc c c' m n := lift_hom_ext G <| by
    simp [BalancedFunctor.postcompObj, -Functor.fun_inv_map, -Equivalence.fun_inv_map,
      left_map_liftLeftIso_assoc, map_liftLeftIso, map_liftLeftIso_assoc]
    rw [T.leftIso_assoc]
    simp
  leftIso_unit m n := lift_hom_ext G <| by
    simp [BalancedFunctor.postcompObj, -Functor.fun_inv_map, -Equivalence.fun_inv_map,
      map_liftLeftIso_assoc]
    rw [T.leftIso_unit]
    simp
  rightIso_assoc m n e e' := lift_hom_ext G <| by
    simp [BalancedFunctor.postcompObj, -Functor.fun_inv_map, -Equivalence.fun_inv_map,
      map_liftRightIso, map_liftRightIso_assoc, right_map_liftRightIso_assoc]
    rw [T.rightIso_assoc]
    simp
  rightIso_unit m n := lift_hom_ext G <| by
    simp [BalancedFunctor.postcompObj, -Functor.fun_inv_map, -Equivalence.fun_inv_map,
      map_liftRightIso_assoc]
    rw [T.rightIso_unit]
    simp
  leftIso_balance c m d n := lift_hom_ext G <| by
    simp [BalancedFunctor.postcompObj, -Functor.fun_inv_map, -Equivalence.fun_inv_map,
      map_liftLeftIso, map_liftLeftIso_assoc]
    rw [T.leftIso_balance]
  rightIso_balance m d n e := lift_hom_ext G <| by
    simp [BalancedFunctor.postcompObj, -Functor.fun_inv_map, -Equivalence.fun_inv_map,
      map_liftRightIso, map_liftRightIso_assoc]
    rw [T.rightIso_balance]
  leftIso_rightIso c m n e := lift_hom_ext G <| by
    simp [BalancedFunctor.postcompObj, -Functor.fun_inv_map, -Equivalence.fun_inv_map,
      right_map_liftLeftIso_assoc, left_map_liftRightIso_assoc, map_liftLeftIso,
      map_liftRightIso]
    rw [reassoc_of% (G.map_middle_δ c _ e)]
    simp [reassoc_of% (BimoduleCategory.middle_naturality (k := k) c (counit G _).hom e),
      T.leftIso_rightIso]

/-- A lift carries the centred structures that the balanced functor does, if the equivalence is
centred. -/
theorem carriesCentering_lift {A : Type*} [Category A] [MonoidalCategory A]
    {F : A ⥤ DrinfeldCenter C} [F.Monoidal] {F' : A ⥤ DrinfeldCenter D} [F'.Monoidal]
    {F'' : A ⥤ DrinfeldCenter E} [F''.Monoidal] {η : CenteredStructure k F F' M}
    {η' : CenteredStructure k F' F'' N} {θ : CenteredStructure k F F'' P}
    {θ' : CenteredStructure k F F'' P'} (hT : T.CarriesCentering η η' θ)
    (hG : G.IsCentered θ' θ) : (T.lift G h).CarriesCentering η η' θ' := fun a m n ↦
  lift_hom_ext G <| by
    let := G.leftLinear
    let := G.rightLinear
    have h₁ : G.toFunctor.map (θ'.iso a (G.toFunctor.inv.obj ((T.toFunctor.obj m).obj n))).hom =
        δₗ G.toFunctor _ _ ≫ (θ.iso a _).hom ≫ μᵣ G.toFunctor _ _ := by
      rw [← hG]
      simp
    simp [lift, BalancedFunctor.postcompObj, -Functor.fun_inv_map, -Equivalence.fun_inv_map,
      map_liftLeftIso_assoc, map_liftRightIso, h₁]
    rw [← hT a m n, reassoc_of% θ.naturality_right]

end BimoduleBalancedFunctor

variable {A B : BraidedTensorCat.{w, v, u} k} {X Y Z : CentralAlgebra A B}

/-- A centred bimodule equivalent to a composite is a composite. -/
theorem CenteredBimodule.IsComposite.of_areEquivalent {M : CenteredBimodule X Y}
    {N : CenteredBimodule Y Z} {P P' : CenteredBimodule X Z} (hP : M.IsComposite N P)
    (e : P'.AreEquivalent P) : M.IsComposite N P' := by
  obtain ⟨T, hT, hl, hr⟩ := hP
  obtain ⟨G, hG⟩ := e
  have hc : IsCocontinuousLinear k G.functor.toFunctor :=
    ⟨G.functor.rightExactLinear.additive, G.functor.rightExactLinear.linear, G.preservesColimits⟩
  have := P'.toPresentableLinearCategory.isLocallyPresentable
  exact ⟨T.lift G.functor hc.inv.isRightExactLinear,
    hT.postcompObj ⟨_, hc.inv⟩,
    T.carriesCentering_lift G.functor _ hl G.centered_left,
    T.carriesCentering_lift G.functor _ hr G.centered_right⟩

end Canon
