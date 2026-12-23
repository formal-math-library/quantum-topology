/-
Covectors that vanish on the deformations of a reduction.
-/
import Canon.Lemmas.DerivedGeometry.Covectors.Chart
import Canon.Lemmas.SatakeTheory.VacuumChart.GerbeFields
import Canon.Lemmas.SatakeTheory.VacuumChart.ReductionFamily
import Canon.Lemmas.SatakeTheory.VacuumChart.RowDeformation
import Canon.Lemmas.SatakeTheory.VacuumChart.SplitCovector

/-!
# Covectors that vanish on the deformations of a reduction

A covector at the origin of a chart is a functional on the first cohomology of the adjoint bundle.
If it vanishes on the deformations of a reduction this functional vanishes on the rows that come
from the reduction.

## Main results

* `SatakeTheory.CoarseFunctor.exists_torsorMapAlong_of_commutes`: families with reductions come from
  bundles with reductions.
* `SatakeTheory.CoarseFunctor.eq_zero_of_vanishesOnDeformations`
-/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open ClassicalLanglands ClassicalLanglands.BunG
open DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsStatement
open HopfAlgebra (PointDerivation adjointCoact antipode)
open ClassicalLanglands.Picard (TwoChartCover)
open LanglandsSpectral (FamilyAlong TorsorMapAlong)
open SatakeTheory.CoarseFunctor.Presentation (Restriction exists_root_of_thickening)
open SatakeTheory.MainEquivalence (VanishesOnDeformations)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H H' : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [CommRing H'] [HopfAlgebra k H']
  [Algebra.FinitePresentation k H'] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}

/-- A map of families with reductions to the restrictions of a bundle with a reduction comes from a
map of bundles with reductions. -/
theorem exists_torsorMapAlong_of_commutes {π : H →ₐc[k] H'}
    {a : BunPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}
    {Z : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k)))
      (X ⊗ (algSpec (CommRingCat.of k)).obj (.op a.algebra))} {z : TorsorMapAlong π Z a.torsor}
    (A : Restriction (H := H) C a) (B : Restriction (H := H') C (BunPoint.mk a.algebra Z))
    {q : FamilyAlong π A.family B.family}
    (hq : IsRealisationAlong A.map₀ A.map₁ B.map₀ B.map₁ z q) {S : CommAlgCat k}
    {f : S ⟶ a.algebra} {T₁ : TwoChartTorsor H C.toTwoChartCurve S}
    {Z₁ : TwoChartTorsor H' C.toTwoChartCurve S} {q₁ : FamilyAlong π T₁ Z₁}
    {e : TwoChartTorsor.Hom f.hom T₁ A.family} {e' : TwoChartTorsor.Hom f.hom Z₁ B.family}
    (h : q₁.Commutes q e e') :
    ∃ (E₁ : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
        (X ⊗ (algSpec (CommRingCat.of k)).obj (.op S))) (f₀ : T₁.P₀.torsor.tot ⟶ E₁.tot)
      (f₁ : T₁.P₁.torsor.tot ⟶ E₁.tot) (h₁ : IsRealisation E₁ T₁ f₀ f₁)
      (m : (⟨S, E₁⟩ : BunPoint X _) ⟶ a) (W : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k)))
        (X ⊗ (algSpec (CommRingCat.of k)).obj (.op S))) (w : TorsorMapAlong π W E₁)
      (t : SchemeTorsor.MapOver (X ◁ (algSpec (CommRingCat.of k)).map (BunPoint.Hom.map m).op) Z W),
      BunPoint.Hom.map m = f ∧
        ((⟨T₁, f₀, f₁, h₁⟩ : Restriction C (BunPoint.mk S E₁)).hom A m).map = e.map ∧
        z.hom ≫ (BunPoint.Hom.torsor m).hom = t.hom ≫ w.hom := by
  obtain ⟨E₁, f₀, f₁, h₁⟩ := exists_isRealisation_torsor T₁
  obtain ⟨W, w₀, w₁, hW⟩ := exists_isRealisation_torsor Z₁
  let A₁ : Restriction C (BunPoint.mk S E₁) := ⟨T₁, f₀, f₁, h₁⟩
  let B₁ : Restriction C (BunPoint.mk S W) := ⟨Z₁, w₀, w₁, hW⟩
  obtain ⟨t, ht⟩ := A₁.exists_hom_eq A e
  obtain ⟨t', ht'⟩ := B₁.exists_hom_eq B e'
  obtain ⟨w, hw⟩ := h₁.exists_torsorMapAlong hW q₁
  refine ⟨E₁, f₀, f₁, h₁, ⟨f, t⟩, W, w, t', rfl, congrArg TwoChartTorsor.Hom.map ht, ?_⟩
  have h₀ := A₁.hom_spec A ⟨f, t⟩
  have k₀ := B₁.hom_spec B ⟨f, t'⟩
  rw [ht] at h₀
  rw [ht'] at k₀
  exact ((hw.commutes_iff h₁ B.isRealisation hq h₀.1 h₀.2 k₀.1 k₀.2).1 h).symm

variable [Algebra.FiniteType k H]
  {L : StackLine (bunStack X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))}
  {a : (squareRootGerbe L).obj} {n : ℕ} {S : SliceChart (squareRootGerbe L) a n}
  {A : Restriction (H := H) C S.point.point} {r : ℕ}
  {b : Module.Basis (Fin r) k (PointDerivation k H)} {d : Fin r → Fin r → H}
  {hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j}
  {E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (algSpec (CommRingCat.of k)).obj (.op (.of k k)))}
  {M : ModuleCat.{u} ((bunStack X _).p.obj (BunPoint.mk (.of k k) E))}
  [hM : Module.Invertible ((bunStack X _).p.obj (BunPoint.mk (.of k k) E)) M]
  {sq : M →ₗ[(bunStack X _).p.obj (BunPoint.mk (.of k k) E)]
    M →ₗ[(bunStack X _).p.obj (BunPoint.mk (.of k k) E)] L.module (BunPoint.mk (.of k k) E)}
  {hsq : Function.Surjective (TensorProduct.lift sq)}

/-- **A covector that vanishes on the deformations of a reduction** is a functional that vanishes on
the rows that come from it. -/
theorem eq_zero_of_vanishesOnDeformations
    {g : S.point ⟶ (⟨BunPoint.mk (.of k k) E, M, hM, sq, hsq⟩ : SquareRootPoint L)}
    (A₀ : Restriction (H := H) C (BunPoint.mk (.of k k) E))
    {κ : Fin n → A₀.family.P.rows fun i j ↦ antipode k (d j i)}
    (hκ : ∀ i, ∃ e₀ e₁, ExtendChartLifts A.family (S.coordinates.deriv i) e₀ e₁ ∧
      ∀ x, (A.hom A₀ g.point).map (e₀ x - e₁ x) =
        (adjointDerivation A₀.family.P hd (κ i)).1 ((A.hom A₀ g.point).map x))
    {ζ : Covector (X := squareRootGerbe L) ⟨BunPoint.mk (.of k k) E, M, hM, sq, hsq⟩}
    {θ : (A₀.family.P.rows fun i j ↦ antipode k (d j i)) →ₗ[k] k}
    (hθ : ∀ x, θ (A₀.family.cech _ 0 x) = 0)
    (hζ : ∀ l, θ (κ l) = ζ.coordinates S.coordinates g l) {π : H →ₐc[k] H'}
    {Z : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k)))
      (X ⊗ (algSpec (CommRingCat.of k)).obj (.op (.of k k)))} {z : TorsorMapAlong π Z E}
    (hz : VanishesOnDeformations ζ z) (B₀ : Restriction (H := H') C (BunPoint.mk (.of k k) Z))
    {q : FamilyAlong π A₀.family B₀.family}
    (hq : IsRealisationAlong A₀.map₀ A₀.map₁ B₀.map₀ B₀.map₁ z q)
    {v : A₀.family.P.rows fun i j ↦ antipode k (d j i)} {η : Module.End k B₀.family.P}
    (hη : η ∈ verticalDerivations B₀.family.P)
    (hv : ∀ a, q.hom.toAlgHom ((adjointDerivation A₀.family.P hd v).1 a) = η (q.hom.toAlgHom a)) :
    θ v = 0 := by
  obtain ⟨T₁, Z₁, q₁, e, e', hcomm, hclass⟩ := exists_rowDeformation hd q v hη hv
  obtain ⟨E₁, f₀, f₁, h₁, m, W, w, t, hm, he, hw⟩ := exists_torsorMapAlong_of_commutes A₀ B₀ hq
    (S := .of k (DualNumber k)) (f := CommAlgCat.ofHom (TrivSqZeroExt.fstHom k k k)) hcomm
  replace hm : (bunStack X _).p.map m = CommAlgCat.ofHom (TrivSqZeroExt.fstHom k k k) := hm
  have hs : Function.Surjective ((bunStack X _).p.map m).hom := by
    rw [hm]
    exact TrivSqZeroExt.fst_surjective
  have hsq0 (x y : DualNumber k) (hx : ((bunStack X _).p.map m).hom x = 0)
      (hy : ((bunStack X _).p.map m).hom y = 0) : x * y = 0 := by
    rw [hm] at hx hy
    replace hx : x.fst = 0 := hx
    replace hy : y.fst = 0 := hy
    ext <;> simp [hx, hy]
  obtain ⟨N, hN, sqN, hsN, p, rfl⟩ := exists_root_of_thickening
    (⟨BunPoint.mk (.of k k) E, M, hM, sq, hsq⟩ : SquareRootPoint L) m hs hsq0
  obtain ⟨h, rfl⟩ := S.hasInfinitesimalLifting p hs hsq0 g
  let B : Restriction C (⟨.of k (DualNumber k), E₁⟩ : BunPoint X _) := ⟨T₁, f₀, f₁, h₁⟩
  let D : tangentVectors ((squareRootGerbe L).p.map p).hom :=
    ⟨(TrivSqZeroExt.sndHom k k).restrictScalars k, fun x y ↦ by
      rw [show (squareRootGerbe L).p.map p = _ from hm]
      refine (TrivSqZeroExt.snd_mul x y).trans ?_
      exact congrArg (_ + ·) (op_smul_eq_smul y.fst x.snd)⟩
  have h0 := hz p W w t hw D
  rw [ζ.toFun_eq_sum S.coordinates h p D] at h0
  obtain ⟨x, hx⟩ := hclass S.coordinates (A.hom A₀ (h ≫ p).point) hκ
    (φ := ((squareRootGerbe L).p.map h).hom) (fun x ↦ (DFunLike.congr_fun
      (congrArg CommAlgCat.Hom.hom (((squareRootGerbe L).p.map_comp h p).trans
        (congrArg (_ ≫ ·) hm))) x).symm) (A.hom B h.point) (fun x ↦ by
      rw [← he]
      exact DFunLike.congr_fun (congrArg TwoChartTorsor.Hom.map
        (A.hom_comp B A₀ h.point p.point)).symm x)
  rw [eq_add_of_sub_eq hx.symm, map_add, hθ, zero_add, map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun l _ ↦ ?_) h0
  rw [map_smul, hζ]
  rfl

end SatakeTheory.CoarseFunctor

end
