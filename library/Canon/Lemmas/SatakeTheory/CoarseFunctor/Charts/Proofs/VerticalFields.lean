import Canon.Lemmas.DerivedGeometry.Covectors.SmoothLocal
import Canon.Lemmas.DerivedGeometry.Covectors.Vertical
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.StableSubmodules
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.ChartCohomology

/-!
# Vertical fields on the modules of a crystal

The vertical derivations of a smooth chart preserve a finitely generated submodule over the
functions around every element of a cohomology module of a crystal: on the fibre product of the
chart with itself they act through the coefficients.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.exists_fg_forall_smul_mem`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SmoothCrystals (functionsModule exists_generators)

namespace SatakeTheory.CoarseFunctor.Joint

attribute [local instance] functionsModule

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : ClassicalPrestack k} {w : X.obj} [Algebra.Smooth k (X.p.obj w)]

/-- **Vertical fields preserve finite submodules**: every element of a cohomology module of a
crystal lies in a finitely generated submodule over the functions that is stable under all vertical
derivations of the chart. -/
theorem exists_fg_forall_smul_mem (h : HaveSmoothCoproduct w w)
    (F : StableHomotopy (isStableCategory_qcoh X.deRham)) (i : ℤ) (x : (chartCohomology w i).obj F) :
    ∃ N : Submodule (X.p.obj w) ((chartCohomology w i).obj F), N.FG ∧ x ∈ N ∧
      ∀ D : differentialOperators k (X.p.obj w), IsVertical (w := w) D.1 → ∀ y ∈ N, D • y ∈ N := by
  obtain ⟨v, m, n, hv, hm, hn⟩ := h
  have : Algebra.Smooth k (X.p.obj v) := smooth_of_smooth_map hm
  obtain ⟨g, hg, hgP⟩ : ∃ g : (chartCohomology w i).obj F → (chartCohomology v i).obj F,
      Submodule.span (X.p.obj v) (Set.range g) = ⊤ ∧ ∀ P : differentialOperators k (X.p.obj v),
        (∀ s r, P.1 (s * (X.p.map n).hom r) = P.1 s * (X.p.map n).hom r) →
          ∀ (s : X.p.obj v) x, P • s • g x = P.1 s • g x := by
    let _ := (X.p.map n).hom.toRingHom.toAlgebra
    have : IsScalarTower k (X.p.obj w) (X.p.obj v) :=
      IsScalarTower.of_algebraMap_eq fun c => ((X.p.map n).hom.commutes c).symm
    obtain ⟨e⟩ := nonempty_chartCohomology_iso i n hn
    exact exists_generators (e.app F)
  let _ := (X.p.map m).hom.toRingHom.toAlgebra
  have : IsScalarTower k (X.p.obj w) (X.p.obj v) :=
    IsScalarTower.of_algebraMap_eq fun c => ((X.p.map m).hom.commutes c).symm
  have : IsNoetherianRing (X.p.obj v) := Algebra.FiniteType.isNoetherianRing k _
  have := faithfullyFlat_of_coproduct hv hm
  obtain ⟨e⟩ := nonempty_chartCohomology_iso i m hm
  obtain ⟨N, hN, hxN, h⟩ :=
    SmoothCrystals.exists_fg_forall_smul_mem (e.app F) (X.p.map n).hom hg hgP x
  refine ⟨N, hN, hxN, fun D hD => ?_⟩
  obtain ⟨P, hPm, hPn⟩ := hD.exists_extension hv
  refine h D ⟨(P : X.p.obj v →ₗ[k] X.p.obj v), 1, Derivation.isDifferentialOperatorLE_one _⟩ hPm
    fun s r => ?_
  change P (s * (X.p.map n).hom r) = P s * (X.p.map n).hom r
  rw [Derivation.leibniz, hPn, smul_zero, zero_add, smul_eq_mul, mul_comm]

end SatakeTheory.CoarseFunctor.Joint

end
