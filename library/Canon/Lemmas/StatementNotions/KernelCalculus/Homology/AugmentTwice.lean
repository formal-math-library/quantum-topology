/-
Two totalised augmentations with a functor between them.
-/
import Canon.Lemmas.Algebra.Homology.DerivedCategory.Descend
import Canon.Lemmas.StatementNotions.KernelCalculus.Homology.TwoSidedBar.CompositeTensor

/-!
# Two totalised augmentations with a functor applied term by term between them

Statements about abelian categories in general, apart from the functors of complexes of sheaves to
which they are applied.

## Main definitions and results

* `KernelCalculus.FloerLinks.augmentTwice`
* `KernelCalculus.FloerLinks.quasiIso_augmentTwice_app`
-/

open CategoryTheory Category Limits ComplexShape HomologicalComplex₂
  KernelCalculus.HomologicalComplex₂

noncomputable section

namespace KernelCalculus.FloerLinks

universe v u v' u'

variable {A : Type u'} [Category.{v'} A] [Abelian A] {B : Type*} [Category* B] [Abelian B]
  {C : Type*} [Category* C] [Abelian C]
  [∀ K : HomologicalComplex₂ B (up ℤ) (up ℤ), K.HasTotal (up ℤ)] {R : Type u} [Ring R]
  [∀ L : HomologicalComplex₂ (ModuleCat.{v} R) (up ℤ) (up ℤ), L.HasTotal (up ℤ)] {σ : Type*}
  {G : σ → B ⥤ ModuleCat.{v} R} [∀ i, (G i).Additive] [∀ i, PreservesFiniteLimits (G i)]
  [∀ i, PreservesFiniteColimits (G i)]
  [∀ (i : σ) (J : Type), PreservesColimitsOfShape (Discrete J) (G i)]
  {Φ₁ : A ⥤ CochainComplex B ℤ} [Φ₁.Additive] {T₁ : A ⥤ B} [T₁.Additive]
  (τ₁ : Φ₁ ⟶ T₁ ⋙ HomologicalComplex.single B (up ℤ) 0) (V : B ⥤ C) [V.Additive]
  {Φ₂ : C ⥤ CochainComplex B ℤ} [Φ₂.Additive] {T₂ : C ⥤ B} [T₂.Additive]
  (τ₂ : Φ₂ ⟶ T₂ ⋙ HomologicalComplex.single B (up ℤ) 0)

/-- Two totalised augmentations with a functor applied term by term between them. -/
def augmentTwice :
    totalisation Φ₁ ⋙ V.mapHomologicalComplex (up ℤ) ⋙ totalisation Φ₂ ⟶
      T₁.mapHomologicalComplex (up ℤ) ⋙ V.mapHomologicalComplex (up ℤ) ⋙
        T₂.mapHomologicalComplex (up ℤ) :=
  Functor.whiskerRight (totalAugmentation τ₁) _ ≫
    Functor.whiskerLeft _ (Functor.whiskerLeft _ (totalAugmentation τ₂))

/-- They form a quasi-isomorphism at a complex bounded above at whose terms both augmentations
are. -/
theorem quasiIso_augmentTwice_app [PreservesFiniteLimits V] [PreservesFiniteColimits V]
    [CochainComplex.MapsQuasiIsos (totalisation Φ₂)] (hG : JointlyReflectIsomorphisms G)
    (N : CochainComplex A ℤ) (b : ℤ) (hN : ∀ p, b < p → IsZero (N.X p))
    (h₁ : ∀ p, p ≤ b → QuasiIso (τ₁.app (N.X p)))
    (h₂ : ∀ p, QuasiIso (τ₂.app (V.obj (T₁.obj (N.X p))))) :
    QuasiIso ((augmentTwice τ₁ V τ₂).app N) := by
  let W := V.mapHomologicalComplex (up ℤ)
  let T := T₁.mapHomologicalComplex (up ℤ)
  have ha : QuasiIso ((totalAugmentation τ₁).app N) := by
    have := quasiIso_totalisationMap_app_of_le hG τ₁ N b hN h₁
    rw [totalAugmentation, NatTrans.comp_app]
    infer_instance
  have hb : QuasiIso ((totalAugmentation τ₂).app (W.obj (T.obj N))) := by
    have := quasiIso_totalisationMap_app_of_le hG τ₂ (W.obj (T.obj N)) b
      (fun p hp => Functor.map_isZero V (Functor.map_isZero T₁ (hN p hp))) fun p _ => h₂ p
    rw [totalAugmentation, NatTrans.comp_app]
    infer_instance
  have : QuasiIso (W.map ((totalAugmentation τ₁).app N)) :=
    CochainComplex.MapsQuasiIsos.quasiIso_map (F := W) _
  have : QuasiIso ((totalisation Φ₂).map (W.map ((totalAugmentation τ₁).app N))) :=
    CochainComplex.MapsQuasiIsos.quasiIso_map (F := totalisation Φ₂) _
  show QuasiIso ((totalisation Φ₂).map (W.map ((totalAugmentation τ₁).app N)) ≫
    (totalAugmentation τ₂).app (W.obj (T.obj N)))
  infer_instance

end KernelCalculus.FloerLinks

end
