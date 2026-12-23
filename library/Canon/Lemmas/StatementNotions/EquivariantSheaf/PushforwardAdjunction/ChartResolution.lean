/-
Resolutions of modules on a product by restriction to charts of the first factor.
-/
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.FreeValues
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Coherent
import Canon.Lemmas.StatementNotions.EquivariantSheaf.PushforwardAdjunction.CechAdjunction
import Canon.Lemmas.StatementNotions.EquivariantSheaf.PushforwardAdjunction.RestrictionSystem

/-!
# Resolutions by restriction to charts

Let the opens of `X` be the intersections of finitely many charts.  Restricting a module on `X × Y`
to the intersections with further charts of `X` gives functorial resolutions of complexes, and
every additive functor respects the resolution of a resolution.

## Main definitions and results

* `FurtherTheory.PushforwardAdjunction.quasiIso_resolve_chartSystem`
-/

open CategoryTheory CategoryTheory.Linear Limits AlgebraicGeometry

open AlgebraicGeometry.GradedRingDiagram

noncomputable section

namespace FurtherTheory.PushforwardAdjunction

variable {ι : Type} [LinearOrder ι] {Q : Type} [Preorder Q]

section Charts

/-- The intersection of an open of the product with further charts of the first factor. -/
def joinCharts (S : Finset ι) (W : {s : Finset ι // s.Nonempty} × Q) :
    {s : Finset ι // s.Nonempty} × Q :=
  (⟨S ∪ W.1.1, W.1.2.inr⟩, W.2)

theorem monotone_joinCharts (S : Finset ι) : Monotone (joinCharts (Q := Q) S) :=
  fun _ _ h => ⟨Finset.union_subset_union_right h.1, h.2⟩

theorem le_joinCharts (S : Finset ι) (W : {s : Finset ι // s.Nonempty} × Q) :
    W ≤ joinCharts S W :=
  ⟨Finset.subset_union_right, le_rfl⟩

theorem joinCharts_mono {S T : Finset ι} (h : S ⊆ T) (W : {s : Finset ι // s.Nonempty} × Q) :
    joinCharts S W ≤ joinCharts T W :=
  ⟨Finset.union_subset_union_left h, le_rfl⟩

theorem joinCharts_insert_le {S : Finset ι} {j : ι} {W : {s : Finset ι // s.Nonempty} × Q}
    (hj : j ∈ W.1.1) : joinCharts (insert j S) W ≤ joinCharts S W :=
  ⟨Finset.union_subset (Finset.insert_subset (Finset.mem_union_right _ hj) Finset.subset_union_left)
    Finset.subset_union_right, le_rfl⟩

end Charts

variable (X : GradedRingDiagram {s : Finset ι // s.Nonempty}) (Y : GradedRingDiagram Q)

/-- The restrictions of modules on the product to intersections with further charts. -/
abbrev chartSystem : (X.prod Y).Modules ⥤ Finset ι ⥤ (X.prod Y).Modules :=
  shrinkSystem joinCharts monotone_joinCharts le_joinCharts joinCharts_mono

/-- The map from a module to its restriction to the intersection with no further charts. -/
abbrev chartUnit : 𝟭 (X.prod Y).Modules ⟶
    chartSystem X Y ⋙ (evaluation (Finset ι) (X.prod Y).Modules).obj ∅ :=
  shrinkUnit joinCharts monotone_joinCharts le_joinCharts joinCharts_mono

variable {X Y}

/-- A map of modules is invertible if its values are. -/
theorem isIso_of_evalAt {P : Type} [Preorder P] {Z : GradedRingDiagram P} {M N : Z.Modules}
    (φ : M ⟶ N) (h : ∀ A, IsIso ((evalAt A).map φ)) : IsIso φ :=
  have : ∀ A, IsIso ((RightModule.valueAt ℂ A).map φ) := h
  (RightModule.jointlyReflectIsomorphisms_valueAt (k := ℂ) (D := Z.Site)).isIso φ

instance (M : (X.prod Y).Modules) : IsIso ((chartUnit X Y).app M) :=
  isIso_of_evalAt _ fun A =>
    have : IsIso ((toShrink (X := X.prod Y) (monotone_joinCharts ∅) (le_joinCharts ∅)).app A) :=
      isIso_of_val_eq_one _ (map_one _) (le_joinCharts ∅ A.pos)
        ⟨(Finset.empty_union _).le, le_rfl⟩ rfl
    inferInstanceAs (IsIso (M.obj.map
      ((toShrink (X := X.prod Y) (monotone_joinCharts ∅) (le_joinCharts ∅)).app A)))

/-- A chart containing an open does not change the restriction to it. -/
theorem isIso_chartSystem_map_app (M : (X.prod Y).Modules) {A : (X.prod Y).Site} {j : ι}
    (hj : j ∈ A.pos.1.1) (S : Finset ι) :
    IsIso ((evalAt A).map (((chartSystem X Y).obj M).map
      (homOfLE (Finset.subset_insert j S)))) := by
  have := isIso_shrinkTrans_app (X := X.prod Y) (hj := monotone_joinCharts S)
    (hle := le_joinCharts S) (hj' := monotone_joinCharts (insert j S))
    (hle' := le_joinCharts (insert j S)) (joinCharts_mono (Finset.subset_insert j S)) A
    (joinCharts_insert_le hj)
  exact inferInstanceAs (IsIso (M.obj.map ((shrinkTrans (X := X.prod Y)
    (hj := monotone_joinCharts S) (hle := le_joinCharts S)
    (hj' := monotone_joinCharts (insert j S)) (hle' := le_joinCharts (insert j S))
    (joinCharts_mono (Finset.subset_insert j S))).app A)))

/-- A chart containing all opens at which a module is restricted does not change it. -/
theorem isIso_chartSystem_map_of_mem (M : (X.prod Y).Modules) {T : Finset ι} {j : ι} (hj : j ∈ T)
    (S : Finset ι) :
    IsIso (((chartSystem X Y).obj (((chartSystem X Y).obj M).obj T)).map
      (homOfLE (Finset.subset_insert j S))) :=
  isIso_of_evalAt _ fun A => by
    let f := (shrinkTrans (X := X.prod Y) (hj := monotone_joinCharts S) (hle := le_joinCharts S)
      (hj' := monotone_joinCharts (insert j S)) (hle' := le_joinCharts (insert j S))
      (joinCharts_mono (Finset.subset_insert j S))).app A
    have : IsIso ((shrink (X := X.prod Y) (joinCharts T) (monotone_joinCharts T)
        (le_joinCharts T)).map f) :=
      isIso_of_val_eq_one _ ((congrArg _ (map_one _)).trans (map_one _))
        (monotone_joinCharts T (joinCharts_mono (Finset.subset_insert j S) A.pos))
        ⟨Finset.union_subset Finset.subset_union_left (Finset.union_subset
          (Finset.insert_subset (Finset.mem_union_left _ hj)
            (Finset.subset_union_left.trans Finset.subset_union_right))
          (Finset.subset_union_right.trans Finset.subset_union_right)), le_rfl⟩ rfl
    exact inferInstanceAs (IsIso (M.obj.map ((shrink (X := X.prod Y) (joinCharts T)
      (monotone_joinCharts T) (le_joinCharts T)).map f)))

variable [Fintype ι]

/-- **The restrictions to intersections with further charts give resolutions.** -/
theorem quasiIso_resolve_chartSystem (K : CochainComplex (X.prod Y).Modules ℤ) :
    QuasiIso ((resolve (chartSystem X Y) (chartUnit X Y)).app K) :=
  quasiIso_resolve_app (chartSystem X Y) (chartUnit X Y)
    (RightModule.jointlyReflectIsomorphisms_valueAt (k := ℂ) (D := (X.prod Y).Site))
    (fun A => A.pos.1.2.imp fun _ hj M S => isIso_chartSystem_map_app M hj S) K

end FurtherTheory.PushforwardAdjunction

end
