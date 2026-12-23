import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.ChartCrystals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.SectionMaps

/-!
# Maps of crystals on a chart are determined along maps of points
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack Opposite Limits
open SatakeTheory.CoarseFunctor.Frame

namespace SatakeTheory.CoarseFunctor.Joint

attribute [local instance] SmoothCrystals.functionsModule

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k}
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- Let `m, n : b ⟶ c` be smooth maps of points, and let `D` and `W` be crystals on the chart of
`b`, given by a projective module and by a module `M` supported along `I`. **A map from the pullback
of `D` along `n` to that of `W` along `m` is zero if it is along some maps `e : c ⟶ d`**, if these
are flat over `b` and meet all components of the inverse image of `I`. -/
theorem eq_zero_of_map_chartPull {b c : X.obj} [Algebra.Smooth k (X.p.obj b)]
    [Algebra.Smooth k (X.p.obj c)] {m n : b ⟶ c} (hm : (X.p.map m).hom.toRingHom.Smooth)
    (hn : (X.p.map n).hom.toRingHom.Smooth) {J : Type*} {d : J → X.obj}
    [∀ l, Algebra.Smooth k (X.p.obj (d l))] (e : ∀ l, c ⟶ d l)
    (he : ∀ l, (X.p.map (m ≫ e l)).hom.toRingHom.Flat) {I : Ideal (X.p.obj b)}
    (hI : (I.map (X.p.map m).hom).IsRadical)
    (hE : ∀ q ∈ (I.map (X.p.map m).hom).minimalPrimes, ∃ l, q.map (X.p.map (e l)).hom ≠ ⊤)
    {M : ModuleCat.{u} (differentialOperators k (X.p.obj b))}
    (hM : ∀ x : M, ∃ n : ℕ, ∀ a ∈ I ^ n, a • x = 0) {ι : Type*}
    (ψ : Submodule.torsionBySet (X.p.obj b) M I →ₗ[X.p.obj b] ι →₀ X.p.obj b ⧸ I)
    (hψ : Function.Injective ψ) {D W : ChartCrystal b}
    {P : ModuleCat.{u} (differentialOperators k (X.p.obj b))} [Projective P]
    (i : (chartOperators b).obj D ≅ (DerivedCategory.singleFunctor _ 0).obj P)
    (j : (chartOperators b).obj W ≅ (DerivedCategory.singleFunctor _ 0).obj M)
    (α : (chartPull n).obj D ⟶ (chartPull m).obj W) (hα : ∀ l, (chartPull (e l)).map α = 0) :
    α = 0 := by
  have h₀ (l : J) : (derivedPullback (X.p.map (e l)).hom).map ((chartOperators c).map α) = 0 := by
    obtain ⟨i⟩ := nonempty_chartPull_iso (e l)
    exact Functor.map_eq_zero_of_iso i ((chartOperators (d l)).map_eq_zero_iff.2 (hα l))
  obtain ⟨en⟩ := nonempty_chartPull_iso n
  obtain ⟨em⟩ := nonempty_chartPull_iso m
  let := (X.p.map m).hom.toRingHom.toAlgebra
  have : IsScalarTower k (X.p.obj b) (X.p.obj c) :=
    IsScalarTower.of_algebraMap_eq fun c => ((X.p.map m).hom.commutes c).symm
  have : Algebra.Smooth (X.p.obj b) (X.p.obj c) := hm
  let β := (derivedPullback (X.p.map n).hom).map i.inv ≫ en.hom.app D ≫
    (chartOperators c).map α ≫ em.inv.app W ≫ (derivedPullback (X.p.map m).hom).map j.hom
  have h : β = 0 := eq_zero_of_map_derivedPullback hn (fun l => (X.p.map (e l)).hom)
    (fun l => by
      have h := he l
      rw [X.p.map_comp] at h
      exact h) hI hE hM ψ hψ
    (isInverseImageAlong_derivedPullback (X.p.map m).hom) β fun l => by
      simp only [β, Functor.map_comp, h₀ l, comp_zero, zero_comp]
  have h₁ := zero_of_epi_comp _ (zero_of_epi_comp _ h)
  rw [← Category.assoc] at h₁
  have h₂ := zero_of_comp_mono _ (zero_of_comp_mono _ h₁)
  exact (chartOperators c).map_eq_zero_iff.1 h₂

end SatakeTheory.CoarseFunctor.Joint
