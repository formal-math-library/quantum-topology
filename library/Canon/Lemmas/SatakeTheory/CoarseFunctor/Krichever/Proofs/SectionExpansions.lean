import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.ColumnForms
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ChartColumns
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.RestrictedSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.TaylorChart

/-!
# Taylor expansions of sections

Let a family of local systems on a curve have the columns of a torsor as sections over charts.  On
the infinitesimal neighbourhoods of a point the sections over a chart are combinations of sections
that are constant, with the Taylor polynomials of their expansions as coefficients.

## Main results

* `SatakeTheory.CoarseFunctor.ChartColumns.restrictSection_eq_sum`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open AlgebraicGeometry DerivedGeometry InfinityCat DerivedGeometry.Prestack HopfAlgebra
open LanglandsStatement LanglandsSpectral SatakeTheory.Tori LaurentSeries TensorProduct
open ClassicalLanglands (LocalSystemPoint)

attribute [local instance 2000] HahnSeries.instAlgebra

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] {S BG : Prestack k}
  {A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))} {n : ℕ} {c : Fin n → Fin n → H}
  {P : nerve (ReductionPoint X) ⟶ (dgPoints (prod S (schemeDeRham X)) : SSet.{u + 1})}
  {f : S ⟶ localSystems X BG} {K : StableHomotopy (isStableCategory_qcoh BG)}
  (β : ChartColumns A c P f K) {x₀ q q' : ReductionPoint X} {Y₀ Y Y' : Prestack k}
  {d₀ : Y₀ ⟶ schemeDeRham X} {d : Y ⟶ schemeDeRham X} {d' : Y' ⟶ schemeDeRham X}
  {y₀ : (dgPoints Y₀ : SSet.{u + 1}) _⦋0⦌} {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
  {y' : (dgPoints Y' : SSet.{u + 1}) _⦋0⦌} {v₀ : (dgPoints (prod S Y₀) : SSet.{u + 1}) _⦋0⦌}
  {v : (dgPoints (prod S Y) : SSet.{u + 1}) _⦋0⦌} {v' : (dgPoints (prod S Y') : SSet.{u + 1}) _⦋0⦌}
  (hv₀ : IsChartPoint A.toBunPoint.algebra P x₀ d₀ y₀ v₀)
  (hv : IsChartPoint A.toBunPoint.algebra P q d y v)
  {t₀ : AffineTorsor.Hom (Algebra.ofId k _) (AffineTorsor.unit k H) (pointRestriction A x₀).torsor}
  {e : q.1.obj →ₐ[k] k⸨X⸩} {h : k⸨X⸩}
  {δ : Derivation k (pointRestriction A q).torsor.A (pointRestriction A q).torsor.A}
  {ε : (pointRestriction A q).torsor.A →ₐ[k] A.toBunPoint.algebra⸨X⸩ ⊗[k] H}

/-- **The Taylor expansion of a section** over a chart on an infinitesimal neighbourhood of the
point, where the sections `r` have the columns of the representation in the frame `t₀`. -/
theorem ChartColumns.restrictSection_eq_sum (hA : HasTaylorExpansion A t₀ e ε)
    (hε : IsTorsorExpansion (P := (pointRestriction A q).torsor) e h δ ε)
    {r : Fin n → (unitObject (prod S Y₀) ⟶ (hoPull (prod.map f d₀ ≫ universalMap X BG)).obj K)}
    (hr : ∀ i l, (β.column hv₀ (r i)).1 l = t₀.toAlgHom (antipode k (c l i)))
    (ρ : x₀ ⟶ q') (ν : q ⟶ q') {s : q'.1.obj} {N : ℕ} (hs : s ^ N = 0)
    (hν : ∀ f, ν.1.hom.hom f = ∑ j ∈ Finset.range N, (e f).coeff j • s ^ j) {g₀ : Y' ⟶ Y₀}
    (hg₀ : g₀ ≫ d₀ = d') {E₀ : Edge y₀ ((dgPointsMap g₀).app (op ⦋0⦌) y')}
    (hE₀ : (dgPoints.algebra Y₀).app (op ⦋1⦌) E₀.edge = (resolvedPoints k).app (op ⦋1⦌)
      (nerve.edgeMk ((ReductionPoint.forget X).map ρ)).edge) {g : Y' ⟶ Y} (hg : g ≫ d = d')
    {E : Edge y ((dgPointsMap g).app (op ⦋0⦌) y')}
    (hE : (dgPoints.algebra Y).app (op ⦋1⦌) E.edge = (resolvedPoints k).app (op ⦋1⦌)
      (nerve.edgeMk ((ReductionPoint.forget X).map ν)).edge)
    (hv' : IsChartPoint A.toBunPoint.algebra P q' d' y' v')
    (h' : IsOverResolution v' ((connectionTorsors k H X).obj (A, q')).base)
    (u : unitObject (prod S Y) ⟶ (hoPull (prod.map f d ≫ universalMap X BG)).obj K)
    {κ : Fin n → End (unitObject (prod S Y'))} (hκ : ∀ i, functionAt h' (κ i) =
      (∑ j ∈ Finset.range N, (columnSeries ε (β.column hv u) i).coeff j ⊗ₜ (s ^ j) :
        A.toBunPoint.algebra ⊗[k] q'.1.obj)) :
    restrictSection (prodMap_onChart f hg) u =
      ∑ i, κ i ≫ restrictSection (prodMap_onChart f hg₀) (r i) := by
  have hR i : β.column hv' (restrictSection (prodMap_onChart f hg₀) (r i)) =
      (((torsorColumns c).map ((connectionTorsors k H X).map (𝟙 A, ρ))).map
        (β.column hv₀ (r i)) : _) := β.column_pull hv₀ hv' hg₀ E₀ hE₀ (r i)
  refine (β.bijective_column hv').1 ((β.column_pull hv hv' hg E hE u).trans
    (Eq.trans ?_ (map_sum (β.column hv') _ _).symm))
  refine Eq.trans ?_ (Finset.sum_congr rfl fun i _ => ((β.column_comp hv' h' _ _).trans
    (congrArg₂ (· • ·) (hκ i) (hR i))).symm)
  refine Subtype.ext (funext fun l => ?_)
  have h₁ : ε ((β.column hv u).1 l) = ∑ i, columnSeries ε (β.column hv u) i ⊗ₜ antipode k (c l i) :=
    (hε.apply_eq_colCoord _ l).trans (by
      simp [colCoord, groupMatrixInv, Matrix.mulVec, dotProduct])
  refine (hA q' ρ ν s N hs hν _ n _ _ h₁).trans ?_
  have h₂ (w : Fin n → columnSections c (pointRestriction A q').torsor) :
      (∑ i, w i).1 l = ∑ i, (w i).1 l := by
    rw [Submodule.coe_sum, Finset.sum_apply]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (h₂ _).symm
  refine (congrArg (fun a => _ * (transportedMap (𝟙 A) ρ).toAlgHom a) (hr i l).symm).trans ?_
  exact (Algebra.smul_def _ _).symm

end SatakeTheory.CoarseFunctor

end
