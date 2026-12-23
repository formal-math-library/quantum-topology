import Canon.Other.Proofs.Lemmas.Category.LoopedAction.EvaluationPresentation
import Canon.Other.Proofs.Lemmas.Category.LoopedAction.MarkedPointExtension

/-!
# The universal loop balanced bifunctor

A loop balanced bifunctor `Q` which is cocontinuous in each variable is the bifunctor into the
category at a marked point followed by its extension, compatibly with the balancings.

See more: Ben-Zvi, Brochier, Jordan, *Quantum character varieties and braided module categories*,
Section 5.

## Main results

* `Canon.LoopBalanced.descIso`: the extension gives the bifunctor back.
* `Canon.LoopBalanced.descIso_shift`: compatibly with the balancings.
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
  {L : LoopedAction act} {T : Type uT} [Category.{v} T] [HasCoequalizers T]
  (Q : LoopBalanced M O L T)

omit [HasCoequalizers T] in
/-- The modules `G P ⊙ m` and their evaluations. -/
theorem comparison_equalizes (P : E) (m : M) :
    (Q.functor.obj O).map (endAct adj (pureModule adj M P m)) ≫ Q.comparison adj P m =
      Q.comparison adj O (pureModule adj M P m).A ≫ Q.comparison adj P m :=
  Q.comparison_actOn adj P m

/-- Evaluation on the module `G P ⊙ m`. -/
def descComparison (P : E) (m : M) :
    (Q.descModules adj).obj (pureModule adj M P m) ⟶ (Q.functor.obj P).obj m :=
  Q.descModulesDesc adj (Q.comparison adj P m) (Q.comparison_equalizes adj P m)

/-- The projection to the module `G P ⊙ m`. -/
def pureProjection (P : E) (m : M) :
    (Q.functor.obj O).obj (G.obj P ⊙ₗ m) ⟶ (Q.descModules adj).obj (pureModule adj M P m) :=
  Q.descModulesπ adj (pureModule adj M P m)

instance (P : E) (m : M) : Epi (Q.pureProjection adj P m) :=
  inferInstanceAs (Epi (Q.descModulesπ adj (pureModule adj M P m)))

@[reassoc]
theorem pureProjection_descComparison (P : E) (m : M) :
    Q.pureProjection adj P m ≫ Q.descComparison adj P m = Q.comparison adj P m :=
  Q.descModulesπ_desc adj _ _

theorem descComparison_natural_left {P P' : E} (g : P ⟶ P') (m : M) :
    (Q.descModules adj).map (((pureModuleFunctor adj M).map g).app m) ≫
        Q.descComparison adj P' m = Q.descComparison adj P m ≫ (Q.functor.map g).app m := by
  have h : Q.pureProjection adj P m ≫
      (Q.descModules adj).map (((pureModuleFunctor adj M).map g).app m) =
      (Q.functor.obj O).map (G.map g ⊵ₗ m) ≫ Q.pureProjection adj P' m :=
    Q.descModulesπ_map adj _
  refine (cancel_epi (Q.pureProjection adj P m)).1 ?_
  exact ((reassoc_of% h) (Q.descComparison adj P' m)).trans
    (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (Q.pureProjection_descComparison adj P' m))).trans
      ((Q.comparison_natural_left adj g m).trans
        (Q.pureProjection_descComparison_assoc adj P m _).symm))

theorem descComparison_natural_right (P : E) {m m' : M} (f : m ⟶ m') :
    (Q.descModules adj).map (((pureModuleFunctor adj M).obj P).map f) ≫
        Q.descComparison adj P m' = Q.descComparison adj P m ≫ (Q.functor.obj P).map f := by
  have h : Q.pureProjection adj P m ≫
      (Q.descModules adj).map (((pureModuleFunctor adj M).obj P).map f) =
      (Q.functor.obj O).map (G.obj P ⊴ₗ f) ≫ Q.pureProjection adj P m' :=
    Q.descModulesπ_map adj _
  refine (cancel_epi (Q.pureProjection adj P m)).1 ?_
  exact ((reassoc_of% h) (Q.descComparison adj P m')).trans
    (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (Q.pureProjection_descComparison adj P m'))).trans
      ((Q.comparison_natural_right adj P f).trans
        (Q.pureProjection_descComparison_assoc adj P m _).symm))

variable [∀ P a, IsIso (tau adj P a)]

theorem descComparison_shift (P : E) (a : A) (m : M) :
    (Q.descModules adj).map (pureShift adj P a m).hom ≫
        Q.descComparison adj ((act.obj a).obj P) m =
      Q.descComparison adj P (a ⊙ₗ m) ≫ (Q.shift P a m).hom := by
  have h : Q.pureProjection adj P (a ⊙ₗ m) ≫ (Q.descModules adj).map (pureShift adj P a m).hom =
      (Q.functor.obj O).map ((αₗ (G.obj P) a m).inv ≫ tau adj P a ⊵ₗ m) ≫
        Q.pureProjection adj ((act.obj a).obj P) m :=
    Q.descModulesπ_map adj _
  rw [← cancel_epi (Q.pureProjection adj P (a ⊙ₗ m)), reassoc_of% h, pureProjection_descComparison,
    pureProjection_descComparison_assoc, comparison_tau]

omit [∀ P a, IsIso (tau adj P a)] in
/-- Evaluation is invertible on the free modules. -/
theorem isIso_descComparison_base (m : M) : IsIso (Q.descComparison adj O m) := by
  refine ⟨(Q.functor.obj O).map (pureGenerator adj m) ≫ Q.pureProjection adj O m, ?_, ?_⟩
  · rw [← cancel_epi (Q.pureProjection adj O m), pureProjection_descComparison_assoc,
      Category.comp_id, ← comparison_natural_right_assoc]
    have hc : (Q.functor.obj O).map ((αₗ (G.obj O) (G.obj O) m).inv ≫ actOn adj O ⊵ₗ m) ≫
        Q.pureProjection adj O m =
          Q.comparison adj O (G.obj O ⊙ₗ m) ≫ Q.pureProjection adj O m :=
      Q.descModules_condition adj (pureModule adj M O m)
    rw [← hc, ← Functor.map_comp_assoc]
    have : G.obj O ⊴ₗ pureGenerator adj m ≫ (αₗ (G.obj O) (G.obj O) m).inv ≫
        actOn adj O ⊵ₗ m = 𝟙 _ := (actionMonad (algebra adj) M).right_unit m
    rw [this, CategoryTheory.Functor.map_id, Category.id_comp]
  · rw [Category.assoc, pureProjection_descComparison, generator_comparison]

variable [HasColimitsOfSize.{v, v} M] [∀ X : A, PreservesColimitsOfSize.{v, v} (actionLeft M X)]
  [∀ m : M, PreservesColimitsOfSize.{v, v} (actionRight A m)]
  [PreservesColimitsOfSize.{v, v} (Q.functor.obj O)]
  [∀ m : M, PreservesColimitsOfShape WalkingParallelPair (Q.functor.flip.obj m)]
  [HasCoequalizers E] [G.ReflectsIsomorphisms] [PreservesColimitsOfShape WalkingParallelPair G]

/-- Evaluation is invertible. -/
theorem isIso_descComparison (P : E) (m : M) : IsIso (Q.descComparison adj P m) := by
  let F : E ⥤ T := (pureModuleFunctor adj M).flip.obj m ⋙ Q.descModules adj
  let ν : F ⟶ Q.functor.flip.obj m :=
    { app := fun P ↦ Q.descComparison adj P m
      naturality := fun _ _ g ↦ Q.descComparison_natural_left adj g m }
  have hact : ∀ a : A, IsIso (ν.app ((act.obj a).obj O)) := fun a ↦ by
    have := Q.isIso_descComparison_base adj (a ⊙ₗ m)
    have : Q.descComparison adj ((act.obj a).obj O) m =
        inv ((Q.descModules adj).map (pureShift adj O a m).hom) ≫
          Q.descComparison adj O (a ⊙ₗ m) ≫ (Q.shift O a m).hom := by
      rw [← descComparison_shift, IsIso.inv_hom_id_assoc]
    change IsIso (Q.descComparison adj _ m)
    rw [this]
    infer_instance
  have : PreservesColimitsOfShape WalkingParallelPair
      ((pureModuleFunctor adj M).flip.obj m) := by
    have : PreservesColimitsOfSize.{0, 0} (actionRight A m) :=
      preservesSmallestColimits_of_preservesColimits _
    have : PreservesColimitsOfShape WalkingParallelPair
        ((pureModuleFunctor adj M).flip.obj m ⋙ (actionMonad (algebra adj) M).forget) :=
      inferInstanceAs (PreservesColimitsOfShape WalkingParallelPair (G ⋙ actionRight A m))
    have : HasColimitsOfSize.{0, 0} M := hasSmallestColimitsOfHasColimits M
    have : PreservesColimitsOfSize.{0, 0} (actionMonad (algebra adj) M : M ⥤ M) :=
      preservesSmallestColimits_of_preservesColimits _
    exact preservesColimitsOfShape_of_reflects_of_preserves _ (actionMonad (algebra adj) M).forget
  have : PreservesColimitsOfSize.{0, 0} (Q.descModules adj) :=
    preservesSmallestColimits_of_preservesColimits _
  -- a map of coequalizers which is invertible on both terms
  have hcond := evPresentation_condition adj P
  have hF := isColimitCoforkMapOfIsColimit F hcond (evPresentation adj P)
  have hQ := isColimitCoforkMapOfIsColimit (Q.functor.flip.obj m) hcond (evPresentation adj P)
  have i₀ := hact (G.obj P)
  have i₁ := hact (G.obj ((act.obj (G.obj P)).obj O))
  let d : (Q.functor.flip.obj m).obj P ⟶ F.obj P :=
    Cofork.IsColimit.desc hQ (inv (ν.app ((act.obj (G.obj P)).obj O)) ≫ F.map (ev adj P)) (by
      rw [← cancel_epi (ν.app ((act.obj (G.obj ((act.obj (G.obj P)).obj O))).obj O)),
        ← ν.naturality_assoc, ← ν.naturality_assoc, IsIso.hom_inv_id_assoc,
        ← F.map_comp, ← F.map_comp, hcond])
  refine ⟨d, Cofork.IsColimit.hom_ext hF ?_, Cofork.IsColimit.hom_ext hQ ?_⟩
  · change F.map (ev adj P) ≫ ν.app P ≫ d = F.map (ev adj P) ≫ 𝟙 _
    rw [ν.naturality_assoc, Category.comp_id]
    exact (congrArg (ν.app _ ≫ ·) (Cofork.IsColimit.π_desc' hQ _ _)).trans
      (IsIso.hom_inv_id_assoc _ _)
  · change (Q.functor.flip.obj m).map (ev adj P) ≫ d ≫ ν.app P =
      (Q.functor.flip.obj m).map (ev adj P) ≫ 𝟙 _
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ν.app P)
      (Cofork.IsColimit.π_desc' hQ _ _)).trans ?_)
    rw [Category.assoc, ν.naturality, IsIso.inv_hom_id_assoc, Category.comp_id]

variable (c : CoendCowedge A) (μB : c.pt ⟶ (algebra adj).X) (hA : RightDualFamily.{v} A)
  (hμ : ∀ (V : A) [HasRightDual V], c.ι V ≫ μB = transpose adj (L.contraction O V))

/-- The projection to the category at a marked point, as an isomorphism after extension. -/
def descReflectIso (X : (actionMonad (algebra adj) M).Algebra) :
    (Q.descModules adj).obj X ≅ (Q.desc M adj c μB).obj ((loopReflect M c μB hA).obj X) :=
  @asIso _ _ _ _ ((Q.descModules adj).map (loopModuleπ c μB hA.obj X))
    (Q.isIso_descModules_loopModuleπ adj c μB hμ hA.obj X)

omit [∀ P a, IsIso (tau adj P a)] [∀ m : M, PreservesColimitsOfSize.{v, v} (actionRight A m)]
  [∀ m : M, PreservesColimitsOfShape WalkingParallelPair (Q.functor.flip.obj m)]
  [HasCoequalizers E] [G.ReflectsIsomorphisms]
  [PreservesColimitsOfShape WalkingParallelPair G] in
@[reassoc]
theorem descReflectIso_natural {X Y : (actionMonad (algebra adj) M).Algebra} (g : X ⟶ Y) :
    (Q.desc M adj c μB).map ((loopReflect M c μB hA).map g) ≫
        (Q.descReflectIso adj c μB hA hμ Y).inv =
      (Q.descReflectIso adj c μB hA hμ X).inv ≫ (Q.descModules adj).map g := by
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
  change (Q.descModules adj).map (loopModuleπ c μB hA.obj X) ≫
      (Q.descModules adj).map ((loopModules M c μB).ι.map ((loopReflect M c μB hA).map g)) =
    (Q.descModules adj).map g ≫ (Q.descModules adj).map (loopModuleπ c μB hA.obj Y)
  have h := (loopReflectAdjunction M c μB hA).unit_naturality g
  rw [loopReflectAdjunction_unit, loopReflectAdjunction_unit] at h
  exact ((Q.descModules adj).map_comp _ _).symm.trans
    ((congrArg (fun t ↦ (Q.descModules adj).map t) h).trans ((Q.descModules adj).map_comp _ _))

/-- The extension gives the bifunctor back. -/
def descIso (P : E) (m : M) :
    (Q.desc M adj c μB).obj (((loopTensor adj M c μB hA).obj P).obj m) ≅
      (Q.functor.obj P).obj m :=
  (Q.descReflectIso adj c μB hA hμ (pureModule adj M P m)).symm ≪≫
    @asIso _ _ _ _ (Q.descComparison adj P m) (Q.isIso_descComparison adj P m)

theorem descIso_natural_left {P P' : E} (g : P ⟶ P') (m : M) :
    (Q.desc M adj c μB).map (((loopTensor adj M c μB hA).map g).app m) ≫
        (Q.descIso adj c μB hA hμ P' m).hom =
      (Q.descIso adj c μB hA hμ P m).hom ≫ (Q.functor.map g).app m := by
  exact (Q.descReflectIso_natural_assoc adj c μB hA hμ
      (((pureModuleFunctor adj M).map g).app m) _).trans
    ((congrArg (_ ≫ ·) (Q.descComparison_natural_left adj g m)).trans (Category.assoc _ _ _).symm)

theorem descIso_natural_right (P : E) {m m' : M} (f : m ⟶ m') :
    (Q.desc M adj c μB).map (((loopTensor adj M c μB hA).obj P).map f) ≫
        (Q.descIso adj c μB hA hμ P m').hom =
      (Q.descIso adj c μB hA hμ P m).hom ≫ (Q.functor.obj P).map f := by
  exact (Q.descReflectIso_natural_assoc adj c μB hA hμ
      (((pureModuleFunctor adj M).obj P).map f) _).trans
    ((congrArg (_ ≫ ·) (Q.descComparison_natural_right adj P f)).trans (Category.assoc _ _ _).symm)

/-- The extension gives the balancing back. -/
theorem descIso_shift (P : E) (a : A) (m : M) :
    (Q.desc M adj c μB).map (loopShift adj c μB hA P a m).hom ≫
        (Q.descIso adj c μB hA hμ ((act.obj a).obj P) m).hom =
      (Q.descIso adj c μB hA hμ P (a ⊙ₗ m)).hom ≫ (Q.shift P a m).hom := by
  exact (Q.descReflectIso_natural_assoc adj c μB hA hμ
      (pureShift adj P a m).hom _).trans
    ((congrArg (_ ≫ ·) (Q.descComparison_shift adj P a m)).trans (Category.assoc _ _ _).symm)

end Canon.LoopBalanced

end
