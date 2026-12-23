/-
Derived tensor products of Tor-independent modules.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.BarExact
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.DerivedTensorOpen
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SectionPairing

/-!
# Derived tensor products of Tor-independent modules

If on every open a flat resolution of the sums of weights of `M` stays exact away from degree zero
after tensoring with those of `N`, and a pairing makes those of `L` their tensor product, then the
derived tensor product of `M` and `N` is `L` in degree zero.

## Main results

* `KernelCalculus.AlgebraicGeometry.GradedRingDiagram.nonempty_derivedTensor_iso_of_sectionPairing`
-/

open CategoryTheory CategoryTheory.Linear Limits MonoidalCategory ComplexShape HomologicalComplex

noncomputable section

namespace KernelCalculus

/-- A functor of two variables on derived categories whose value at two objects in degree zero is
a complex resolving an object. -/
theorem DerivedCategory.nonempty_obj_obj_singleFunctor_iso {C D E W : Type*} [Category* C]
    [Category* D] [Category* E] [Category* W] [Abelian C] [Abelian D] [Abelian E]
    [HasZeroObject C] [HasZeroObject D] [HasZeroObject E]
    [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E]
    (T : DerivedCategory C ⥤ DerivedCategory D ⥤ DerivedCategory E) (M : C) (N : D)
    {B : W ⥤ CochainComplex E ℤ} {S : W ⥤ E} (τ : B ⟶ S ⋙ single E (up ℤ) 0) {w : W}
    (e : Nonempty ((T.obj (DerivedCategory.Q.obj ((single C (up ℤ) 0).obj M))).obj
      (DerivedCategory.Q.obj ((single D (up ℤ) 0).obj N)) ≅ DerivedCategory.Q.obj (B.obj w)))
    (hτ : QuasiIso (τ.app w)) {L : E} (i : S.obj w ≅ L) :
    Nonempty ((T.obj ((DerivedCategory.singleFunctor C 0).obj M)).obj
      ((DerivedCategory.singleFunctor D 0).obj N) ≅
      (DerivedCategory.singleFunctor E 0).obj L) := by
  obtain ⟨e⟩ := e
  have : IsIso (DerivedCategory.Q.map (τ.app w)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso E _).2 hτ
  exact ⟨(T.mapIso ((DerivedCategory.singleFunctorIsoCompQ C 0).app M)).app _ ≪≫
    (T.obj _).mapIso ((DerivedCategory.singleFunctorIsoCompQ D 0).app N) ≪≫ e ≪≫
      asIso (DerivedCategory.Q.map (τ.app w)) ≪≫
    ((DerivedCategory.singleFunctorIsoCompQ E 0).app _).symm ≪≫
      (DerivedCategory.singleFunctor E 0).mapIso i⟩

end KernelCalculus

namespace KernelCalculus.AlgebraicGeometry.GradedRingDiagram

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.GradedRingDiagram

open CategoryTheory.Linear.RightModule

variable {P : Type} [Preorder P] {X : GradedRingDiagram P} {M N L : X.Modules}

/-- The bar complex of the diagonal is exact away from degree zero for Tor-independent modules. -/
theorem exactAt_bar_diagonal_of_torIndependent {n : ℤ}
    (h : ∀ U, ∃ (F : CochainComplex (ModuleCat.{0} (X.ring U)) ℤ) (_ : F.IsStrictlyLE 0)
      (_ : ∀ p, Module.Flat (X.ring U) (F.X p))
      (π : F ⟶ (single _ (up ℤ) 0).obj ((totFunctor U).obj M)), QuasiIso π ∧
        (((tensorRight ((totFunctor U).obj N)).mapHomologicalComplex (up ℤ)).obj F).ExactAt n) :
    ((bar (Map.diagonal X).bimodule).obj
      (((GradedRingDiagram.externalProduct X X).obj M).obj N)).ExactAt n :=
  exactAt_of_totFunctor fun U => by
    obtain ⟨F, _, hF, π, _, hn⟩ := h U
    obtain ⟨e⟩ := DerivedTensorOpen.nonempty_homology_diagonal_bar_iso M N U hF π n
    rw [exactAt_iff_isZero_homology] at hn ⊢
    exact hn.of_iso e

/-- **The derived tensor product of Tor-independent modules is their tensor product.** -/
theorem nonempty_derivedTensor_iso_of_sectionPairing (β : SectionPairing M N L)
    (hbij : ∀ U, Function.Bijective (TensorProduct.lift (β.bilin U)))
    (h : ∀ U, ∃ (F : CochainComplex (ModuleCat.{0} (X.ring U)) ℤ) (_ : F.IsStrictlyLE 0)
      (_ : ∀ p, Module.Flat (X.ring U) (F.X p))
      (π : F ⟶ (single _ (up ℤ) 0).obj ((totFunctor U).obj M)), QuasiIso π ∧ ∀ n : ℤ, n ≠ 0 →
        (((tensorRight ((totFunctor U).obj N)).mapHomologicalComplex (up ℤ)).obj F).ExactAt n) :
    Nonempty (((derivedTensor X).obj ((DerivedCategory.singleFunctor X.Modules 0).obj M)).obj
        ((DerivedCategory.singleFunctor X.Modules 0).obj N) ≅
      (DerivedCategory.singleFunctor X.Modules 0).obj L) := by
  have := β.isIso_descTensor hbij
  exact DerivedCategory.nonempty_obj_obj_singleFunctor_iso (derivedTensor X) M N
    (barToTensor (Map.diagonal X).bimodule)
      (DerivedTensorOpen.nonempty_derivedTensor_single_iso M N)
    (quasiIso_barToTensor_of_exactAt _ fun n hn =>
      exactAt_bar_diagonal_of_torIndependent fun U => by
        obtain ⟨F, h₁, h₂, π, h₃, h₄⟩ := h U
        exact ⟨F, h₁, h₂, π, h₃, h₄ n hn⟩) (asIso β.toPairing.descTensor)

end KernelCalculus.AlgebraicGeometry.GradedRingDiagram

end
