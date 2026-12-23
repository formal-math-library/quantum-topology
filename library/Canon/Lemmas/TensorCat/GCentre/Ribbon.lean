import Canon.Lemmas.Pivotal.DualFamily
import Canon.Lemmas.TensorCat.GCrossed.TwistDual
import Canon.Lemmas.TensorCat.GCentre.Fusion
import Canon.Lemmas.TensorCat.GCentre.PivotalAction
import Canon.Lemmas.TensorCat.KinkDual

/-!
# The twist of the `G`-centre is self-dual

* `Grading.Crossing.dual_crossing_evaluation`: crossing the twist past the evaluation of an object
  gives the inverse braiding followed by the other evaluation.
* `Grading.Crossing.dualTwist_hexagon`: the crossed self-braiding of `T_g(Xᘁ)`, carried back to
  `Xᘁ`, is related to the braiding of `X` with `Xᘁ` by the half-braiding of `Xᘁ`.
* `Grading.Crossing.twist_dual_of_kink`: the twist of the centre is self-dual.
-/

universe w w' v u

noncomputable section

namespace CategoryTheory.PivotalCategoryB

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

attribute [local instance] leftDualPairing

/-- Closing `e` along `X` and applying a morphism that lies over the evaluation of `X` gives the
inverse of `e'` followed by the other evaluation. -/
theorem rightPartialTrace_comp_crossed_evaluation {X B B' : C} (e : X ⊗ X ≅ B ⊗ X)
    (e' : X ⊗ (Xᘁ : C) ≅ B' ⊗ X) (εT : B' ⊗ B ⟶ 𝟙_ C)
    (h1 : εT ▷ X = (α_ B' B X).hom ≫ B' ◁ e.inv ≫ (α_ B' X X).inv ≫ e'.inv ▷ X ≫
      (α_ X (Xᘁ : C) X).hom ≫ X ◁ ε_ X (Xᘁ : C) ≫ (ρ_ X).hom ≫ (λ_ X).inv) :
    B' ◁ Pivotal.rightPartialTrace X (Xᘁ : C) e.hom ≫ εT = e'.inv ≫ ε_ (Xᘁ : C) X := by
  dsimp only [Pivotal.rightPartialTrace]
  calc _ = 𝟙 _ ⊗≫ B' ◁ X ◁ η_ X (Xᘁ : C) ⊗≫ B' ◁ e.hom ▷ (Xᘁ : C) ⊗≫
        ((B' ⊗ B) ◁ ε_ (Xᘁ : C) X ≫ εT ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ B' ◁ X ◁ η_ X (Xᘁ : C) ⊗≫ B' ◁ e.hom ▷ (Xᘁ : C) ⊗≫
        (εT ▷ X) ▷ (Xᘁ : C) ⊗≫ ε_ (Xᘁ : C) X ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ B' ◁ X ◁ η_ X (Xᘁ : C) ⊗≫ B' ◁ (e.hom ≫ e.inv) ▷ (Xᘁ : C) ⊗≫
        e'.inv ▷ X ▷ (Xᘁ : C) ⊗≫ X ◁ ε_ X (Xᘁ : C) ▷ (Xᘁ : C) ⊗≫ ε_ (Xᘁ : C) X ⊗≫ 𝟙 _ := by
      rw [h1]; monoidal
    _ = 𝟙 _ ⊗≫ ((B' ⊗ X) ◁ η_ X (Xᘁ : C) ≫ e'.inv ▷ (X ⊗ (Xᘁ : C))) ⊗≫
        X ◁ ε_ X (Xᘁ : C) ▷ (Xᘁ : C) ⊗≫ ε_ (Xᘁ : C) X ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; monoidal
    _ = 𝟙 _ ⊗≫ e'.inv ⊗≫ X ◁ ((Xᘁ : C) ◁ η_ X (Xᘁ : C) ⊗≫ ε_ X (Xᘁ : C) ▷ (Xᘁ : C)) ⊗≫
        ε_ (Xᘁ : C) X ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal

end CategoryTheory.PivotalCategoryB

namespace TensorCat.Grading

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal

variable {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  {γ : Grading G C}

/-- A crossed morphism past `Y ⊗ X` followed by the naturality of a half-braiding. -/
theorem comp_hexagon_aux {X Y P Q : C} (σ : RelativeHalfBraiding (γ.component 1) P)
    (hU : γ.component 1 (Y ⊗ X)) (e : X ⊗ P ≅ Y ⊗ X) (c : Y ⊗ Y ⟶ Q ⊗ Y) (κ : Q ⟶ P)
    (E : Y ⊗ X ⟶ 𝟙_ C)
    (h : ((α_ Y X P).hom ≫ Y ◁ e.hom ≫ (α_ Y Y X).inv ≫ c ▷ X ≫ (α_ Q Y X).hom) ≫
      κ ▷ (Y ⊗ X) = (σ.β (Y ⊗ X) hU).inv) :
    (c ≫ κ ▷ Y) ▷ X ≫ (α_ P Y X).hom ≫ P ◁ E ≫ (ρ_ P).hom =
      (α_ Y Y X).hom ≫ Y ◁ e.inv ≫ (α_ Y X P).inv ≫ E ▷ P ≫ (λ_ P).hom := by
  have hn : (σ.β (Y ⊗ X) hU).inv ≫ P ◁ E = E ▷ P ≫ (λ_ P).hom ≫ (ρ_ P).inv := by
    rw [← σ.inv_unit γ.unit_mem, σ.inv_naturality hU γ.unit_mem E]
  have h' : (c ≫ κ ▷ Y) ▷ X ≫ (α_ P Y X).hom =
      (α_ Y Y X).hom ≫ Y ◁ e.inv ≫ (α_ Y X P).inv ≫ (σ.β (Y ⊗ X) hU).inv := by
    rw [← h]
    simp
  rw [reassoc_of% h', reassoc_of% hn]
  simp

variable [MonoidalPreadditive C] {k : Type w} [Field k] [Linear k C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C]

attribute [local instance] GCentre.rightRigid GCentre.pivotal PivotalCategoryB.leftDualPairing

namespace Crossing

variable [IsIdempotentComplete C]
  (a : ∀ g, Anchor k γ g) (cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A)

/-- Crossing the twist of `X` past the evaluation of `X` gives the inverse braiding followed by
the other evaluation. -/
theorem dual_crossing_evaluation (g : G) (X : γ.GCentre)
    (hX : (structure' a cr).grading.component g X) :
    ((structure' a cr).action.F g).obj (Xᘁ : γ.GCentre) ◁
          (structure' a cr).crossedTwist g X hX ≫
        μ ((structure' a cr).action.F g) (Xᘁ : γ.GCentre) X ≫
          ((structure' a cr).action.F g).map (ε_ X (Xᘁ : γ.GCentre)) ≫
            Functor.OplaxMonoidal.η ((structure' a cr).action.F g) =
      ((structure' a cr).braiding g X hX (Xᘁ : γ.GCentre)).inv ≫
        ε_ (Xᘁ : γ.GCentre) X := by
  refine GCentre.hom_ext ?_
  let εT : (cr g (Xᘁ : γ.GCentre)).pt.1 ⊗ (cr g X).pt.1 ⟶ 𝟙_ C :=
    (μ ((structure' a cr).action.F g) (Xᘁ : γ.GCentre) X ≫
      ((structure' a cr).action.F g).map (ε_ X (Xᘁ : γ.GCentre)) ≫
        Functor.OplaxMonoidal.η ((structure' a cr).action.F g)).f
  refine PivotalCategoryB.rightPartialTrace_comp_crossed_evaluation ((cr g X).e X.1 hX)
    ((cr g (Xᘁ : γ.GCentre)).e X.1 hX) εT ?_
  refine (map_comp_unit_whiskerRight a cr g X.1 hX _ _ _).trans ?_
  simp only [unitE, Iso.trans_hom, Iso.symm_hom, tensorE_inv, Category.assoc]
  rfl

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- The composition isomorphism to degree `1` carries crossed crossings to the half-braiding. -/
theorem pairE_invComp (g : G) (P : γ.GCentre) (W₁ W₂ : C) (h₁ : γ.component g⁻¹ W₁)
    (h₂ : γ.component g W₂) (hU : γ.component 1 (W₁ ⊗ W₂)) :
    (pairE (cr g P) (cr g⁻¹ _) W₁ W₂ h₁ h₂).hom ≫
        ((structure' a cr).invComp g P).f ▷ (W₁ ⊗ W₂) = (P.2.β (W₁ ⊗ W₂) hU).inv := by
  have hU' : γ.component (g⁻¹ * g) (W₁ ⊗ W₂) := γ.tensor_mem h₁ h₂
  have h1 := isOver_compObjIso a cr g⁻¹ g P _ hU'
  have h2 := isOver_congr (inv_mul_cancel g) (fun m => cr m P) _ hU
  have h3 := isOver_unitIso a cr P _ hU
  rw [← comp_e_tensor (cr g P) (cr g⁻¹ _) (a g⁻¹) _ _ h₁ h₂ hU']
  change _ ≫ ((compObjIso a cr g⁻¹ g P).hom.f ≫ (eqToHom (congrArg (fun m => (cr m P).pt)
    (inv_mul_cancel g))).f ≫ ((action a cr).unitIso.hom.app P).f) ▷ (W₁ ⊗ W₂) = _
  refine (congrArg (_ ≫ ·) ((comp_whiskerRight _ _ _).trans
    (congrArg (_ ≫ ·) (comp_whiskerRight _ _ _)))).trans ?_
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h1)).trans ?_
  refine (congrArg (· ≫ _) (whiskerLeft_id_f_comp _ P _)).trans ?_
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h2)).trans ?_
  refine (congrArg (· ≫ _) (whiskerLeft_id_f_comp _ P _)).trans ?_
  exact h3.trans (whiskerLeft_id_f_comp _ P _)

/-- The crossed self-braiding of `T_g(Xᘁ)`, carried back to `Xᘁ`, and the braiding of `X` with
`Xᘁ` are related by the half-braiding of `Xᘁ`. -/
theorem dualTwist_hexagon (g : G) (X : γ.GCentre) (hX : (structure' a cr).grading.component g X)
    (hY : (structure' a cr).grading.component g⁻¹
      (((structure' a cr).action.F g).obj (Xᘁ : γ.GCentre)))
    (E : ((structure' a cr).action.F g).obj (Xᘁ : γ.GCentre) ⊗ X ⟶ 𝟙_ γ.GCentre) :
    (((structure' a cr).braiding g⁻¹ _ hY
            (((structure' a cr).action.F g).obj (Xᘁ : γ.GCentre))).hom ≫
          (structure' a cr).invComp g (Xᘁ : γ.GCentre) ▷ _) ▷ X ≫
        (α_ _ _ X).hom ≫ (Xᘁ : γ.GCentre) ◁ E ≫ (ρ_ _).hom =
      (α_ _ _ X).hom ≫ _ ◁ ((structure' a cr).braiding g X hX (Xᘁ : γ.GCentre)).inv ≫
        (α_ _ X (Xᘁ : γ.GCentre)).inv ≫ E ▷ (Xᘁ : γ.GCentre) ≫ (λ_ _).hom := by
  refine GCentre.hom_ext ?_
  have hY' : γ.component g⁻¹ (cr g (Xᘁ : γ.GCentre)).pt.1 := hY
  have hX' : γ.component g X.1 := hX
  have hU : γ.component 1 ((cr g (Xᘁ : γ.GCentre)).pt.1 ⊗ X.1) := by
    simpa using γ.tensor_mem hY' hX'
  have h := pairE_invComp a cr g (Xᘁ : γ.GCentre) _ X.1 hY' hX' hU
  exact comp_hexagon_aux ((Xᘁ : γ.GCentre).2) hU ((cr g (Xᘁ : γ.GCentre)).e X.1 hX) _
    ((structure' a cr).invComp g (Xᘁ : γ.GCentre)).f E.f
    ((congrArg (· ≫ _) (pairE_hom _ _ _ _ _ _).symm).trans h)

/-- The twist is self-dual when it is so, through the braiding, on simple objects. -/
theorem twist_dual_of_kink (g : G) (X : γ.GCentre)
    (hX : (structure' a cr).grading.component g X)
    (hY : (structure' a cr).grading.component g⁻¹
      (((structure' a cr).action.F g).obj (Xᘁ : γ.GCentre)))
    (h : (structure' a cr).dualTwist g X hY ▷ X ≫ ε_ X (Xᘁ : γ.GCentre) =
      ((structure' a cr).braiding g X hX (Xᘁ : γ.GCentre)).inv ≫ ε_ (Xᘁ : γ.GCentre) X) :
    (structure' a cr).dualTwist g X hY ▷ X ≫ ε_ X (Xᘁ : γ.GCentre) =
      ((structure' a cr).action.F g).obj (Xᘁ : γ.GCentre) ◁
          (structure' a cr).crossedTwist g X hX ≫
        μ ((structure' a cr).action.F g) (Xᘁ : γ.GCentre) X ≫
          ((structure' a cr).action.F g).map (ε_ X (Xᘁ : γ.GCentre)) ≫
            Functor.OplaxMonoidal.η ((structure' a cr).action.F g) :=
  h.trans (dual_crossing_evaluation a cr g X hX).symm

end Crossing

namespace IsGFusion

variable [IsSpherical C] [IsAlgClosed k] [IsIdempotentComplete C] (hγ : γ.IsGFusion k)
  (hdim : ∀ (n : ℕ) (I : Fin n → C), γ.IsRepresentativeSimples k 1 I →
    ∑ i, (PivotalCategoryB.dim (I i) ≫ PivotalCategoryB.dim (I i)) ≠ 0)
  (cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A)

include hγ hdim in
/-- On a simple object of the centre the twist carried back to the dual is the inverse braiding
followed by the other evaluation. -/
theorem centre_kink (g : G) (X : γ.GCentre)
    (hX : (Crossing.structure' hγ.anchor cr).grading.component g X)
    (hY : (Crossing.structure' hγ.anchor cr).grading.component g⁻¹
      (((Crossing.structure' hγ.anchor cr).action.F g).obj (Xᘁ : γ.GCentre)))
    (hend : ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) (h0 : 𝟙 X ≠ 0) :
    (Crossing.structure' hγ.anchor cr).dualTwist g X hY ▷ X ≫ ε_ X (Xᘁ : γ.GCentre) =
      ((Crossing.structure' hγ.anchor cr).braiding g X hX (Xᘁ : γ.GCentre)).inv ≫
        ε_ (Xᘁ : γ.GCentre) X := by
  set S := Crossing.structure' hγ.anchor cr with hS
  have := GCentre.isSpherical γ
  have := hγ.centre_isGFusion hdim
  have hreg : ∀ {A B : γ.GCentre} (f : A ⟶ B), ∃ f', f ≫ f' ≫ f = f :=
    fun f => hγ.centre_exists_regular hdim f
  have hP : ∀ f : (Xᘁ : γ.GCentre) ⟶ (Xᘁ : γ.GCentre), ∃ c : k, f = c • 𝟙 _ :=
    Pivotal.scalarEnd_dual X (Xᘁ : γ.GCentre) hend
  have hP0 : 𝟙 (Xᘁ : γ.GCentre) ≠ 0 := fun he => h0 (by
    have z := ExactPairing.evaluation_coevaluation X (Xᘁ : γ.GCentre)
    have hε : ε_ X (Xᘁ : γ.GCentre) = 0 := by
      calc ε_ X (Xᘁ : γ.GCentre) = 𝟙 (Xᘁ : γ.GCentre) ▷ X ≫ ε_ X (Xᘁ : γ.GCentre) := by simp
        _ = 0 := by rw [he]; simp
    rw [hε, MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero, Limits.comp_zero] at z
    calc 𝟙 X = (λ_ _).inv ≫ ((λ_ X).hom ≫ (ρ_ X).inv) ≫ (ρ_ _).hom := by simp
      _ = 0 := by rw [← z]; simp)
  have hY' : ∀ f : (S.action.F g).obj (Xᘁ : γ.GCentre) ⟶ (S.action.F g).obj (Xᘁ : γ.GCentre),
      ∃ c : k, f = c • 𝟙 _ := fun f => by
    have := S.action.isEquivalence g
    obtain ⟨f', rfl⟩ := (S.action.F g).map_surjective f
    obtain ⟨c, rfl⟩ := hP f'
    exact ⟨c, by rw [S.map_smul, CategoryTheory.Functor.map_id]⟩
  have hd : PivotalCategoryB.leftTrace (𝟙 (Xᘁ : γ.GCentre)) ≠ 0 := by
    rw [IsSpherical.leftTrace_eq_rightTrace, PivotalCategoryB.rightTrace_eq]
    exact IsGFusion.rightTrace_id_ne_zero ‹_› _ _ hP0 hP
  have key := PivotalCategoryB.kink_whiskerRight_evaluation (k := k)
    (S.braiding g X hX (Xᘁ : γ.GCentre))
    ((S.braiding g⁻¹ _ hY _).hom ≫ S.invComp g (Xᘁ : γ.GCentre) ▷ _)
    (Crossing.dualTwist_hexagon hγ.anchor cr g X hX hY _) hP
    (fun f hf => SemisimpleAbelian.isIso_of_regular_of_scalar k hreg hY' hP f hf) hd
  rw [Pivotal.rightPartialTrace_comp_right] at key
  exact key

include hγ hdim in
/-- The crossed structure of the centre is ribbon. -/
theorem centre_isGRibbon : (Crossing.structure' hγ.anchor cr).IsGRibbon := by
  classical
  set S := Crossing.structure' hγ.anchor cr with hS
  have hdual : ∀ g X, S.grading.component g X → S.grading.component g⁻¹ (Xᘁ : γ.GCentre) :=
    fun g X hX => S.grading.of_exactPairing_right X (Xᘁ : γ.GCentre) hX
  refine ⟨hdual, fun g => Crossing.isPivotalFunctor hγ.anchor cr g (hγ.anchor g).V
    (hγ.anchor g).mem (hγ.anchor g).d (hγ.anchor g).d_ne_zero (hγ.anchor g).loop, ?_⟩
  intro g X hX hY
  obtain ⟨n, I, hI⟩ := (hγ.centre_isGFusion hdim).exists_simples g
  obtain ⟨m, t, b, ⟨hb⟩, ⟨e⟩⟩ := hI.exists_decomposition X hX
  have hmem : ∀ l, S.grading.component g (I (t l)) := fun l => hI.mem (t l)
  have hZY : ∀ l, S.grading.component g⁻¹ ((S.action.F g).obj ((I (t l))ᘁ : γ.GCentre)) :=
    fun l => by simpa using S.map_component g g⁻¹ _ (hdual g _ (hmem l))
  refine Crossing.twist_dual_of_kink hγ.anchor cr g X hX hY ?_
  refine S.dualTwist_whiskerRight_evaluation_of_cover g X hX hY (fun l => I (t l))
    (fun l => b.ι l ≫ e.inv) (fun l => e.hom ≫ b.π l) ?_ hmem hZY fun l => ?_
  · calc ∑ l, (e.hom ≫ b.π l) ≫ b.ι l ≫ e.inv = e.hom ≫ (∑ l, b.π l ≫ b.ι l) ≫ e.inv := by
          simp [Preadditive.sum_comp, Preadditive.comp_sum]
      _ = 𝟙 X := by rw [Limits.IsBilimit.total hb]; simp
  · refine hγ.centre_kink hdim cr g _ (hmem l) (hZY l) (fun f => ?_) fun h => ?_
    · obtain ⟨c, hc⟩ := (hI.end_scalar (t l)).2 f
      exact ⟨c, hc.symm.trans (Algebra.algebraMap_eq_smul_one c)⟩
    · exact one_ne_zero (α := k) ((hI.end_scalar (t l)).1 (by
        rw [map_one, map_zero]; exact h))

end IsGFusion

end TensorCat.Grading
