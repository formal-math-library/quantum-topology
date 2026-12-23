import Canon.Other.Proofs.Lemmas.Category.CocontinuousLinear.Coequalizer
import Canon.Other.Proofs.Lemmas.Category.LoopedAction.MarkedPointStructure

/-!
# Extending loop balanced bifunctors to the category at a marked point

A loop balanced bifunctor `Q` gives a functor on modules over `G O`: the coequalizer of the action
with the evaluation seen through `Q`. It is cocontinuous and inverts the projection to the modules
on which the pairs act by the loop, so on these it extends `Q`.

See more: Ben-Zvi, Brochier, Jordan, *Quantum character varieties and braided module categories*,
Section 5.

## Main definitions

* `Canon.LoopBalanced.descModules`: the functor on modules.
* `Canon.LoopBalanced.desc`: the functor on the category at a marked point.
-/

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction MonObj

noncomputable section

namespace Canon.LoopBalanced

universe w v u u' vE uE uT

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]
  {M : Type u'} [Category.{v} M] [MonoidalLeftAction A M] [BraidedModuleCategory A M]
  {E : Type uE} [Category.{vE} E]

attribute [local instance] endofunctorMonoidalCategory

open RightActionEnd
open BraidedModuleCategory (loop)

variable {act : A ⥤ E ⥤ E} [act.Monoidal] {O : E} {G : E ⥤ A} (adj : act.flip.obj O ⊣ G)
  {L : LoopedAction act} {T : Type uT} [Category.{v} T] (Q : LoopBalanced M O L T)

/-- The evaluation of `G P`, seen through the bifunctor. -/
def comparison (P : E) (m : M) :
    (Q.functor.obj O).obj (G.obj P ⊙ₗ m) ⟶ (Q.functor.obj P).obj m :=
  (Q.shift O (G.obj P) m).hom ≫ (Q.functor.map (ev adj P)).app m

@[reassoc]
theorem comparison_natural_left {P P' : E} (g : P ⟶ P') (m : M) :
    (Q.functor.obj O).map (G.map g ⊵ₗ m) ≫ Q.comparison adj P' m =
      Q.comparison adj P m ≫ (Q.functor.map g).app m := by
  rw [comparison, Q.shift_natural_middle_assoc, comparison, Category.assoc, ← NatTrans.comp_app,
    ← Functor.map_comp, map_ev, Functor.map_comp, NatTrans.comp_app]

@[reassoc]
theorem comparison_natural_right (P : E) {m m' : M} (f : m ⟶ m') :
    (Q.functor.obj O).map (G.obj P ⊴ₗ f) ≫ Q.comparison adj P m' =
      Q.comparison adj P m ≫ (Q.functor.obj P).map f := by
  rw [comparison, Q.shift_natural_right_assoc, comparison, Category.assoc, NatTrans.naturality]

/-- Acting on `G P` and evaluating is evaluating twice. -/
@[reassoc]
theorem comparison_actOn (P : E) (m : M) :
    (Q.functor.obj O).map ((αₗ (G.obj O) (G.obj P) m).inv ≫ actOn adj P ⊵ₗ m) ≫
        Q.comparison adj P m =
      Q.comparison adj O (G.obj P ⊙ₗ m) ≫ Q.comparison adj P m := by
  simp only [comparison, Functor.map_comp, Category.assoc]
  rw [Q.shift_natural_middle_assoc, ← Q.shift_tensor_assoc,
    Q.shift_natural_left_assoc]
  simp only [← NatTrans.comp_app, ← Functor.map_comp]
  rw [actOn_ev, μ_δ_app_assoc]

/-- Acting on `G P` by `a` is acting on `m` by `a`, on evaluations. -/
theorem comparison_tau (P : E) (a : A) (m : M) :
    (Q.functor.obj O).map ((αₗ (G.obj P) a m).inv ≫ tau adj P a ⊵ₗ m) ≫
        Q.comparison adj ((act.obj a).obj P) m =
      Q.comparison adj P (a ⊙ₗ m) ≫ (Q.shift P a m).hom := by
  simp only [comparison, Functor.map_comp, Category.assoc]
  rw [Q.shift_natural_middle_assoc, ← Q.shift_tensor_assoc, Q.shift_natural_left]
  simp only [← NatTrans.comp_app, ← Functor.map_comp]
  rw [tau_ev, μ_δ_app_assoc]

/-- The unit of `G O` is evaluated as the identity. -/
@[reassoc]
theorem generator_comparison (x : M) :
    (Q.functor.obj O).map (pureGenerator adj x) ≫ Q.comparison adj O x = 𝟙 _ := by
  simp only [comparison, pureGenerator, Functor.map_comp, Category.assoc]
  rw [Q.shift_natural_middle_assoc, ← NatTrans.comp_app, ← Functor.map_comp,
    RightActionEnd.one, transpose_ev, Q.shift_unit, ← Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id]

variable [HasCoequalizers T]

/-- Acting by `G O`, seen through the bifunctor. -/
def descTop : ((actionMonad (algebra adj) M).forget ⋙ actionLeft M (G.obj O)) ⋙ Q.functor.obj O ⟶
    (actionMonad (algebra adj) M).forget ⋙ Q.functor.obj O where
  app X := (Q.functor.obj O).map (endAct adj X)
  naturality X Y g := by
    exact ((Q.functor.obj O).map_comp _ _).symm.trans
      ((congrArg (fun t ↦ (Q.functor.obj O).map t) (endAct_comm adj g)).trans
        ((Q.functor.obj O).map_comp _ _))

/-- Evaluating `G O`, seen through the bifunctor. -/
def descBottom : ((actionMonad (algebra adj) M).forget ⋙ actionLeft M (G.obj O)) ⋙ Q.functor.obj O ⟶
    (actionMonad (algebra adj) M).forget ⋙ Q.functor.obj O where
  app X := Q.comparison adj O X.A
  naturality _ _ g := Q.comparison_natural_right adj O g.f

/-- The functor on modules over `G O` given by a loop balanced bifunctor. -/
def descModules : (actionMonad (algebra adj) M).Algebra ⥤ T :=
  coequalizer (Q.descTop adj) (Q.descBottom adj)

/-- The projection to its values. -/
def descModulesπ (X : (actionMonad (algebra adj) M).Algebra) :
    (Q.functor.obj O).obj X.A ⟶ (Q.descModules adj).obj X :=
  (coequalizer.π (Q.descTop adj) (Q.descBottom adj)).app X

instance (X : (actionMonad (algebra adj) M).Algebra) : Epi (Q.descModulesπ adj X) :=
  epi_coequalizer_π_app _ _ X

@[reassoc]
theorem descModulesπ_map {X Y : (actionMonad (algebra adj) M).Algebra} (g : X ⟶ Y) :
    Q.descModulesπ adj X ≫ (Q.descModules adj).map g =
      (Q.functor.obj O).map g.f ≫ Q.descModulesπ adj Y :=
  ((coequalizer.π (Q.descTop adj) (Q.descBottom adj)).naturality g).symm

@[reassoc]
theorem descModules_condition (X : (actionMonad (algebra adj) M).Algebra) :
    (Q.functor.obj O).map (endAct adj X) ≫ Q.descModulesπ adj X =
      Q.comparison adj O X.A ≫ Q.descModulesπ adj X :=
  NatTrans.congr_app (coequalizer.condition (Q.descTop adj) (Q.descBottom adj)) X

/-- A map out of the values is one out of the bifunctor which equalizes acting and evaluating. -/
def descModulesDesc {X : (actionMonad (algebra adj) M).Algebra} {Z : T}
    (f : (Q.functor.obj O).obj X.A ⟶ Z)
    (h : (Q.functor.obj O).map (endAct adj X) ≫ f = Q.comparison adj O X.A ≫ f) :
    (Q.descModules adj).obj X ⟶ Z :=
  Cofork.IsColimit.desc (coequalizerAppIsColimit (Q.descTop adj) (Q.descBottom adj) X) f h

@[reassoc]
theorem descModulesπ_desc {X : (actionMonad (algebra adj) M).Algebra} {Z : T}
    (f : (Q.functor.obj O).obj X.A ⟶ Z)
    (h : (Q.functor.obj O).map (endAct adj X) ≫ f = Q.comparison adj O X.A ≫ f) :
    Q.descModulesπ adj X ≫ Q.descModulesDesc adj f h = f :=
  Cofork.IsColimit.π_desc' (coequalizerAppIsColimit (Q.descTop adj) (Q.descBottom adj) X) f h

section Cocontinuous

variable [HasColimitsOfSize.{v, v} M] [∀ X : A, PreservesColimitsOfSize.{v, v} (actionLeft M X)]
  [PreservesColimitsOfSize.{v, v} (Q.functor.obj O)]

instance descModules_preservesColimits :
    PreservesColimitsOfSize.{v, v} (Q.descModules adj) where
  preservesColimitsOfShape := preservesColimitsOfShape_coequalizer _ _

variable (c : CoendCowedge A) (μB : c.pt ⟶ (algebra adj).X) (hA : RightDualFamily.{v} A)
  (hμ : ∀ (V : A) [HasRightDual V], c.ι V ≫ μB = transpose adj (L.contraction O V))

include hμ in
omit [HasCoequalizers T] [HasColimitsOfSize.{v, v} M]
  [∀ X : A, PreservesColimitsOfSize.{v, v} (actionLeft M X)]
  [PreservesColimitsOfSize.{v, v} (Q.functor.obj O)] in
/-- A pair acting through the moment map is evaluated as its contracted loop. -/
theorem comparison_loop (V : A) [HasRightDual V] (m : M) :
    (Q.functor.obj O).map ((c.ι V ≫ μB : (Vᘁ : A) ⊗ V ⟶ G.obj O) ⊵ₗ m) ≫ Q.comparison adj O m =
      (Q.functor.obj O).map (loopContraction m V) := by
  rw [comparison, Q.shift_natural_middle_assoc, ← NatTrans.comp_app, ← Functor.map_comp]
  rw [show (c.ι V ≫ μB : (Vᘁ : A) ⊗ V ⟶ G.obj O) = transpose adj (L.contraction O V) from hμ V,
    transpose_ev, Q.shift_contraction]

include hμ in
/-- The functor on modules inverts the projection to those on which the pairs act by the loop. -/
theorem isIso_descModules_loopModuleπ {ι : Type v} (V : ι → A) [∀ i, HasRightDual (V i)]
    (X : (actionMonad (algebra adj) M).Algebra) :
    IsIso ((Q.descModules adj).map (loopModuleπ c μB V X)) := by
  have : PreservesColimitsOfSize.{0, 0} (Q.descModules adj) :=
    preservesSmallestColimits_of_preservesColimits _
  have h : (Q.descModules adj).map (pairsTop c μB V X) =
      (Q.descModules adj).map (pairsBottom V X) := by
    let Z := pairsAct V X
    let F := (actionMonad (algebra adj) M).free.obj Z
    let π : (Q.functor.obj O).obj (G.obj O ⊙ₗ Z) ⟶ (Q.descModules adj).obj F :=
      Q.descModulesπ adj F
    -- the free module is covered by its generator
    have : Epi ((Q.functor.obj O).map (pureGenerator adj Z) ≫ π) := by
      have e : Q.comparison adj O Z ≫ (Q.functor.obj O).map (pureGenerator adj Z) ≫ π = π := by
        have hf : G.obj O ⊴ₗ pureGenerator adj Z ≫ endAct adj F = 𝟙 (G.obj O ⊙ₗ Z) :=
          (actionMonad (algebra adj) M).right_unit Z
        refine (Q.comparison_natural_right_assoc adj O (pureGenerator adj Z) π).symm.trans ?_
        refine (congrArg ((Q.functor.obj O).map (G.obj O ⊴ₗ pureGenerator adj Z) ≫ ·)
          (Q.descModules_condition adj F).symm).trans ?_
        exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
          (((Q.functor.obj O).map_comp _ _).symm.trans ((congrArg (fun t ↦ (Q.functor.obj O).map t)
            hf).trans ((Q.functor.obj O).map_id _))))).trans (Category.id_comp _)
      have : Epi π := inferInstanceAs (Epi (Q.descModulesπ adj F))
      refine ⟨fun {W} p q hpq ↦ (cancel_epi π).1 ?_⟩
      rw [← e, Category.assoc, hpq, ← Category.assoc]
    let f : G.obj O ⊙ₗ Z ⟶ X.A := (pairsTop c μB V X).f
    let f' : G.obj O ⊙ₗ Z ⟶ X.A := (pairsBottom V X).f
    have h₁ : π ≫ (Q.descModules adj).map (pairsTop c μB V X) =
        (Q.functor.obj O).map f ≫ Q.descModulesπ adj X := Q.descModulesπ_map adj _
    have h₂ : π ≫ (Q.descModules adj).map (pairsBottom V X) =
        (Q.functor.obj O).map f' ≫ Q.descModulesπ adj X := Q.descModulesπ_map adj _
    let t : Z ⟶ X.A := Limits.Sigma.desc fun i ↦ (c.ι (V i) ≫ μB) ⊵ₗ X.A ≫ moduleAct X
    let b : Z ⟶ X.A := Limits.Sigma.desc fun i ↦ loopContraction X.A (V i)
    have ht : pureGenerator adj Z ≫ f = t := by
      have := ((actionMonad (algebra adj) M).adj.homEquiv_unit Z X _).symm.trans
        (Equiv.apply_symm_apply ((actionMonad (algebra adj) M).adj.homEquiv Z X) t)
      rw [Monad.adj_unit] at this
      exact this
    have hb : pureGenerator adj Z ≫ f' = b := by
      have := ((actionMonad (algebra adj) M).adj.homEquiv_unit Z X _).symm.trans
        (Equiv.apply_symm_apply ((actionMonad (algebra adj) M).adj.homEquiv Z X) b)
      rw [Monad.adj_unit] at this
      exact this
    rw [← cancel_epi ((Q.functor.obj O).map (pureGenerator adj Z) ≫ π), Category.assoc,
      Category.assoc, h₁, h₂, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ht, hb]
    refine (isColimitCofanMkObjOfIsColimit (Q.functor.obj O) _ _ (coproductIsCoproduct _)).hom_ext
      fun ⟨i⟩ ↦ ?_
    change (Q.functor.obj O).map (Sigma.ι _ i) ≫ (Q.functor.obj O).map t ≫ _ =
      (Q.functor.obj O).map (Sigma.ι _ i) ≫ (Q.functor.obj O).map b ≫ _
    rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
    simp only [t, b, Sigma.ι_desc]
    change (Q.functor.obj O).map (((c.ι (V i) ≫ μB : _ ⟶ G.obj O)) ⊵ₗ X.A ≫ endAct adj X) ≫ _ = _
    rw [Functor.map_comp, Category.assoc, descModules_condition,
      ← Category.assoc, Q.comparison_loop adj c μB hμ]
  have hc := isColimitCoforkMapOfIsColimit (Q.descModules adj)
    (coequalizer.condition (pairsTop c μB V X) (pairsBottom V X)) (coequalizerIsCoequalizer _ _)
  exact isIso_colimit_cocone_parallelPair_of_eq h hc

variable (M) in
/-- The functor on the category at a marked point given by a loop balanced bifunctor. -/
def desc : LoopModule M c μB ⥤ T :=
  (loopModules M c μB).ι ⋙ Q.descModules adj

instance desc_preservesColimits : PreservesColimitsOfSize.{v, v} (Q.desc M adj c μB) :=
  inferInstanceAs (PreservesColimitsOfSize.{v, v} ((loopModules M c μB).ι ⋙ Q.descModules adj))

end Cocontinuous

end Canon.LoopBalanced

end
