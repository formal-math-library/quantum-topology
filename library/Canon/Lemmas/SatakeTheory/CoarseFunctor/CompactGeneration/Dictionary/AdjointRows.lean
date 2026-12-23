/-
The roots of an infinitesimal automorphism on the first cohomology of the adjoint bundle.
-/
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.AdjointRows
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.EulerTrace
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Dictionary.NormalWeights
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Point.AdaptedLift

/-!
# The roots of an infinitesimal automorphism on the cohomology of the adjoint bundle

An infinitesimal automorphism `s` of a torsor on a curve acts on the sections and on the first
cohomology of the adjoint bundle.

## Main results

* `SatakeTheory.CoarseFunctor.isAdjointCoboundary_applyRoots`
-/

noncomputable section

open RightComodule
open HopfAlgebra (PointDerivation adjointCoact antipode)
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)
open SatakeTheory.CoarseFunctor.Point

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  [Algebra.FiniteType k H] {r : ℕ} {b : Module.Basis (Fin r) k (PointDerivation k H)}
  {d : Fin r → Fin r → H} (hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)

/-- The derivation of an adjoint row is one along every identity map of the torsor. -/
theorem isTorsorDerivation_adjointDerivation {B : Type u} [CommRing B] [Algebra k B]
    {P : HopfAlgebra.AffineTorsor k H B} {χ : B →ₐ[k] B} {i : HopfAlgebra.AffineTorsor.Hom χ P P}
    (hi : ∀ a, i.toAlgHom a = a) (v : P.rows fun i j ↦ antipode k (d j i)) :
    IsTorsorDerivation i 0 (adjointDerivation P hd v).1 where
  leibniz a a' := by
    rw [hi, hi]
    exact (adjointDerivation P hd v).2.leibniz a a'
  isEquivariant := (adjointDerivation P hd v).2.isEquivariant
  apply_algebraMap := (adjointDerivation P hd v).2.apply_algebraMap

/-- The vertical derivations of Čech coboundaries of adjoint rows are coboundaries. -/
theorem isAdjointCoboundary_adjointDerivation_cech {R : Type u} [CommRing R] [Algebra k R]
    (T : TwoChartTorsor H C R)
    (w : T.P₀.rows (fun i j ↦ antipode k (d j i)) × T.P₁.rows (fun i j ↦ antipode k (d j i))) :
    IsAdjointCoboundary T (adjointDerivation T.P hd (T.cech _ 0 w)).1 := by
  refine ⟨(adjointDerivation T.P₀ hd w.1).1, (adjointDerivation T.P₁ hd w.2).1,
    (adjointDerivation T.P hd (T.ι₀.mapRows w.1)).1,
    (adjointDerivation T.P hd (T.ι₁.mapRows w.2)).1,
    isTorsorDerivation_adjointDerivation hd (fun _ ↦ rfl) _,
    isTorsorDerivation_adjointDerivation hd (fun _ ↦ rfl) _,
    isTorsorDerivation_adjointDerivation hd (fun _ ↦ rfl) _,
    fun a ↦ (apply_adjointDerivation hd T.ι₀ w.1 a).symm,
    fun a ↦ (apply_adjointDerivation hd T.ι₁ w.2 a).symm, ?_⟩
  simp only [TwoChartTorsor.cech, zpow_zero, Units.val_one, one_smul, LinearMap.coe_mk,
    AddHom.coe_mk, map_sub, Submodule.coe_sub]

include hd in
/-- Roots on the first cohomology of the adjoint bundle are roots on vertical derivations modulo
coboundaries. -/
theorem isAdjointCoboundary_applyRoots {F : TwoChartTorsor H C k} {s : Atiyah F} {l : List ℤ}
    (hs : ∀ v, applyRoots (s.onH1 (fun i j ↦ antipode k (d j i)) 0).toAddMonoidHom l v = 0)
    {η : Module.End k F.P}
    (hη : IsTorsorDerivation (TwoChartTorsor.Hom.id F).homOverlap 0 η) :
    IsAdjointCoboundary F (applyRoots s.commutator l η) := by
  obtain ⟨v, hv⟩ := (adjointDerivation F.P hd).surjective
    ⟨η, hη.leibniz, hη.isEquivariant, hη.apply_algebraMap⟩
  let f := (verticalDerivations F.P).subtype ∘ₗ (adjointDerivation F.P hd).toLinearMap
  have h₁ := map_applyRoots (f := f.toAddMonoidHom)
    (T := (s.mapRows : F.P.rows (fun i j ↦ antipode k (d j i)) →ₗ[k] _).toAddMonoidHom)
    (T' := s.commutator) (fun v ↦ adjointDerivation_mapRows hd
      (δ := s.map) ⟨s.isDerivation.leibniz, s.isDerivation.isEquivariant,
        s.isDerivation.apply_algebraMap⟩ v) l v
  have h₂ := (map_applyRoots (f := (Submodule.mkQ (LinearMap.range
    (F.cech (fun i j ↦ antipode k (d j i)) 0))).toAddMonoidHom)
    (T := (s.mapRows : F.P.rows (fun i j ↦ antipode k (d j i)) →ₗ[k] _).toAddMonoidHom)
    (fun v ↦ rfl) l v).trans (hs _)
  obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).1 h₂
  have hη' : applyRoots s.commutator l η = (adjointDerivation F.P hd (F.cech _ 0 w)).1 := by
    refine (congrArg (applyRoots s.commutator l) (congrArg Subtype.val hv.symm)).trans ?_
    rw [hw]
    exact h₁.symm
  exact hη' ▸ isAdjointCoboundary_adjointDerivation_cech hd F w

end SatakeTheory.CoarseFunctor
