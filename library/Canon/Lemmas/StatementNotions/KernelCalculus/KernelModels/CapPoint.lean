/-
The transform of the point by a cap, with short kernel checks.
-/
import Canon.Lemmas.Algebra.Homology.TotalisationPrecomp
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.UnitPairing
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Dots.CapLineSheaf
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.ExternalProductSingle
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.PullbackUnit

/-!
# The transform of the point by a cap

Tensoring with the structure sheaf is the identity of the derived category, so a transform from a
factor with one chart sends the structure sheaf to its kernel read over that chart.  At the kernel
of a cap this is, in degree zero, the sheaf of the cap read on `Y_2`.

The isomorphisms are stated as theorems: a definition would abstract the instances in its body into
auxiliary proofs, and the kernel then compares derived functors by unfolding them.  For the same
reason values are handed over as variables with equations where two spellings of one index set
meet, and the restriction to a chart is written as `resAt`, between the categories of modules.

## Main results

* `KernelCalculus.KhovanovStudies.KernelModels.nonempty_derivedTensorUnitIso`
* `KernelCalculus.KhovanovStudies.KernelModels.nonempty_fourierMukai_unit_single`
* `KernelCalculus.KhovanovStudies.KernelModels.nonempty_capKernel_point_iso`
-/

open CategoryTheory CategoryTheory.Linear CategoryTheory.Linear.RightModule Limits ComplexShape

open AlgebraicGeometry AlgebraicGeometry.GradedRingDiagram
  KernelCalculus.AlgebraicGeometry.GradedRingDiagram CautisKamnitzer KernelCalculus.CautisKamnitzer

noncomputable section

namespace KernelCalculus.KhovanovStudies.KernelModels

section Unit

variable {P : Type} [Preorder P] (X : GradedRingDiagram P)

/-- The bar complexes along the diagonal of `O ⊠ M` to `M` in degree zero. -/
def unitBarToId :
    unitExternal X ⋙ bar (Map.diagonal X).bimodule ⟶
      𝟭 X.Modules ⋙ HomologicalComplex.single X.Modules (up ℤ) 0 :=
  Functor.whiskerLeft (unitExternal X) (barToTensor (Map.diagonal X).bimodule) ≫
    Functor.whiskerRight (unitExternalTensorIso X).hom
      (HomologicalComplex.single X.Modules (up ℤ) 0)

theorem quasiIso_unitBarToId (M : X.Modules) : QuasiIso ((unitBarToId X).app M) := by
  have := quasiIso_barToTensor_of_exactAt (Map.diagonal X).bimodule
    (M := (unitExternal X).obj M) fun i hi => exactAt_bar_unitExternal M hi
  exact inferInstanceAs (QuasiIso
    ((barToTensor (Map.diagonal X).bimodule).app ((unitExternal X).obj M) ≫
      (HomologicalComplex.single X.Modules (up ℤ) 0).map ((unitExternalTensorIso X).app M).hom))

instance preservesMonomorphisms_single :
    (𝟭 X.Modules ⋙ HomologicalComplex.single X.Modules (up ℤ) 0).PreservesMonomorphisms :=
  ⟨fun f _ => inferInstanceAs (Mono ((HomologicalComplex.single X.Modules (up ℤ) 0).map f))⟩

instance preservesMonomorphisms_unitExternal_bar :
    (unitExternal X ⋙ bar (Map.diagonal X).bimodule).PreservesMonomorphisms :=
  ⟨fun f _ => inferInstanceAs
    (Mono ((bar (Map.diagonal X).bimodule).map ((unitExternal X).map f)))⟩

/-- **The structure sheaf is a unit of the derived tensor product.** -/
theorem nonempty_derivedTensorUnitIso :
    Nonempty ((derivedTensor X).obj
      ((DerivedCategory.singleFunctor X.Modules 0).obj (unitSheaf X)) ≅
      𝟭 (DerivedCategory X.Modules)) :=
  ⟨(derivedTensor X).mapIso
      ((DerivedCategory.singleFunctorIsoCompQ X.Modules 0).app (unitSheaf X)) ≪≫
    Functor.isoWhiskerRight (derivedExternalProductObjSingleIso (unitSheaf X))
      (derivedPullback (Map.diagonal X)) ≪≫
    HomologicalComplex₂.mapDerivedCategoryCompDerivedTotalisationIso _ (unitBarToId X)
      fun L => HomologicalComplex₂.quasiIso_totalisationMap_app_of_jointlyReflect
        (jointlyReflectIsomorphisms_valueAt (k := ℂ) (D := X.Site)) (unitBarToId X)
        (quasiIso_unitBarToId X) L⟩

end Unit

section OneChart

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Unique ι] {Q : Type} [Preorder Q]
  (X : GradedRingDiagram {s : Finset ι // s.Nonempty}) (Y : GradedRingDiagram Q)

/-- A pushforward that is an exact functor applied termwise keeps sheaves in degree zero. -/
theorem nonempty_pushforward_single (R : (X.prod Y).Modules ⥤ Y.Modules) [R.Additive]
    [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    (α : derivedPushforwardSnd X Y ≅ R.mapDerivedCategory) (M : (X.prod Y).Modules) :
    Nonempty ((derivedPushforwardSnd X Y).obj ((DerivedCategory.singleFunctor _ 0).obj M) ≅
      (DerivedCategory.singleFunctor Y.Modules 0).obj (R.obj M)) :=
  ⟨α.app _ ≪≫ (R.mapDerivedCategorySingleFunctor 0).app M⟩

/-- **At the structure sheaf of a single chart the transform of a sheaf is that sheaf, read on the
second factor.** -/
theorem nonempty_fourierMukai_unit_single [Nonempty ι] (U : {s : Finset ι // s.Nonempty})
    (M : (X.prod Y).Modules) (S₂ : (X.prod Y).Modules ⥤ DerivedCategory (X.prod Y).Modules)
    (hS₂ : S₂ = DerivedCategory.singleFunctor _ 0) (K : DerivedCategory (X.prod Y).Modules)
    (e : K ≅ S₂.obj M) (S : X.Modules ⥤ DerivedCategory X.Modules)
    (hS : S = DerivedCategory.singleFunctor _ 0) (O : X.Modules) (hO : O = unitSheaf X)
    (A : DerivedCategory X.Modules) (hA : A = S.obj O)
    (R : (X.prod Y).Modules ⥤ Y.Modules) (hR : R = resAt X Y U) (T : Y.Modules)
    (hT : T = R.obj M) :
    Nonempty (((fourierMukai X Y).obj K).obj A ≅
      (DerivedCategory.singleFunctor Y.Modules 0).obj T) := by
  subst hA hT hS₂ hS hO hR
  obtain rfl : U = chartPos {default} := Subtype.ext <| by
    rw [chartPos_of_nonempty (Finset.singleton_nonempty _)]
    obtain ⟨i, hi⟩ := U.2
    exact Finset.ext fun j => by
      simp [Subsingleton.elim j default, Subsingleton.elim i default ▸ hi]
  obtain ⟨u⟩ := nonempty_derivedTensorUnitIso (X.prod Y)
  obtain ⟨v⟩ := nonempty_pushforward_single X Y (resAt X Y (chartPos {default}))
    (derivedPushforwardSndUniqueIso X Y) M
  exact ⟨((fourierMukai X Y).mapIso e).app _ ≪≫ (derivedPushforwardSnd X Y).mapIso
      ((((derivedTensor (X.prod Y)).mapIso (derivedPullbackUnitIso (Map.fst X Y)) ≪≫ u).app
        ((DerivedCategory.singleFunctor _ 0).obj M))) ≪≫ v⟩

end OneChart

section Cap

attribute [local instance] wordOrder

variable {N : ℕ} (hn : 2 < N) (w : Fin 2 → ℤ)

/-- **The transform of the point by a cap** is a sheaf on the line in degree zero. -/
theorem nonempty_capKernel_point_iso (U₀ : ChartSet 0) :
    Nonempty (((fourierMukai (chartDiagram (Nat.zero_le N) 2 w) (chartDiagram hn.le 2 w)).obj
        (capKernel w (Nat.zero_le N) (show 0 + 2 ≤ N from hn.le) (0 : Fin 1))).obj
        ((DerivedCategory.singleFunctor (chartDiagram (Nat.zero_le N) 2 w).Modules 0).obj
          (unitSheaf (chartDiagram (Nat.zero_le N) 2 w))) ≅
      (DerivedCategory.singleFunctor _ 0).obj
        (capLineModule hn 2 w U₀)) := by
  have hk : capKernel w (Nat.zero_le N) (show 0 + 2 ≤ N from hn.le) (0 : Fin 1) =
      shiftedSheaf (capSheaf (Nat.zero_le N) 2 w (show 0 + 2 ≤ N from hn.le) (0 : Fin 1)) 0 0 := by
    rw [capKernel, Fin.val_zero, Nat.cast_zero, neg_zero]
  obtain ⟨e⟩ := nonempty_shiftedSheaf_zero_iso
    (capSheaf (Nat.zero_le N) 2 w (show 0 + 2 ≤ N from hn.le) (0 : Fin 1))
  exact nonempty_fourierMukai_unit_single (chartDiagram (Nat.zero_le N) 2 w)
    (chartDiagram hn.le 2 w) U₀
    (capSheaf (Nat.zero_le N) 2 w (show 0 + 2 ≤ N from hn.le) (0 : Fin 1))
    (DerivedCategory.singleFunctor ((chartDiagram (Nat.zero_le N) 2 w).prod
      (chartDiagram (show 0 + 2 ≤ N from hn.le) 2 w)).Modules 0) rfl
    (capKernel w (Nat.zero_le N) (show 0 + 2 ≤ N from hn.le) (0 : Fin 1)) (eqToIso hk ≪≫ e)
    (DerivedCategory.singleFunctor (chartDiagram (Nat.zero_le N) 2 w).Modules 0) rfl
    (unitSheaf (chartDiagram (Nat.zero_le N) 2 w)) rfl
    ((DerivedCategory.singleFunctor (chartDiagram (Nat.zero_le N) 2 w).Modules 0).obj
      (unitSheaf (chartDiagram (Nat.zero_le N) 2 w))) rfl
    (resAt (chartDiagram (Nat.zero_le N) 2 w) (chartDiagram hn.le 2 w) U₀) rfl
    (capLineModule hn 2 w U₀) rfl

end Cap

end KernelCalculus.KhovanovStudies.KernelModels

end
