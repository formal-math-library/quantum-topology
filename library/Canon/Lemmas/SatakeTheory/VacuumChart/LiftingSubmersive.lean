/-
Charts of the stack of torsors are submersive.
-/
import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.FamilyPrestack
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.SmoothChart
import Canon.Lemmas.LanglandsStatement.Whittaker.InfinitesimalLifting
import Canon.Lemmas.SatakeTheory.VacuumChart.SmoothLocus

/-!
# Charts of the stack of torsors are submersive

If maps out of a family of torsors lift along square-zero thickenings of their targets, then the
Kodaira–Spencer map of the family is onto, also at every point of the parameters.

## Main results

* `SatakeTheory.CoarseFunctor.isSubmersive_of_hasInfinitesimalLifting`
* `SatakeTheory.CoarseFunctor.IsSubmersive.isSubmersiveAt`
-/

noncomputable section

open CategoryTheory TensorProduct TrivSqZeroExt
open ClassicalLanglands.BunG DerivedGeometry
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsSpectral (ChartFamily chartFamilies)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H R R' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {C : TwoChartCurve k} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
  {T : TwoChartTorsor H C R}

/-- **A family is submersive** if it maps to its thickenings of square zero: each class is the
Kodaira–Spencer class of a derivation. -/
theorem isSubmersive_of_forall_split
    (hT : ∀ ⦃t : ChartFamily H C⦄ (p : t ⟶ ⟨.of k R, T⟩), Function.Surjective p.base.hom →
      (∀ x y, p.base.hom x = 0 → p.base.hom y = 0 → x * y = 0) → ∃ g, g ≫ p = 𝟙 _) :
    IsSubmersive T := by
  intro η hη
  obtain ⟨r, b, d, hd, -⟩ := exists_adjointMatrix k H
  obtain ⟨κ, hκ⟩ := (adjointDerivation T.P hd).surjective ⟨η, hη⟩
  obtain ⟨E, q, hE⟩ := TwoChartTorsor.exists_deformation hd T κ
  let p : (⟨.of k (TrivSqZeroExt R R), E⟩ : ChartFamily H C) ⟶ ⟨.of k R, T⟩ :=
    ⟨CommAlgCat.ofHom (fstHom k R R), q⟩
  have hz (x y : TrivSqZeroExt R R) (hx : x.fst = 0) (hy : y.fst = 0) : x * y = 0 := by
    ext <;> simp [hx, hy]
  obtain ⟨g, hg⟩ := hT p fst_surjective hz
  have hb (x : R) : (g.base.hom x).fst = x :=
    DFunLike.congr_fun (congrArg (fun f ↦ f.base.hom) hg) x
  obtain ⟨δ₀, δ₁, ε₀, ε₁, h₀, h₁, h₂, h₃, e₀, e₁, e⟩ := hE (.id T) g.map
    (congrArg (fun f ↦ f.map.maps) hg)
  refine ⟨Derivation.mk' ((sndHom R R).restrictScalars k ∘ₗ g.base.hom.toLinearMap) fun x y ↦ ?_,
    ε₀, ε₁, ⟨h₂, h₃, ⟨δ₀, h₀, e₀⟩, ⟨δ₁, h₁, e₁⟩⟩, LinearMap.ext fun a ↦ ?_⟩
  · simp [hb, mul_comm]
  · refine (sub_eq_iff_eq_add'.2 (e a)).trans ?_
    exact LinearMap.congr_fun (congrArg Subtype.val hκ) a

/-- **A chart is submersive.** -/
theorem isSubmersive_of_hasInfinitesimalLifting
    (hT : (chartFamilies H C).HasInfinitesimalLifting ⟨.of k R, T⟩) : IsSubmersive T :=
  isSubmersive_of_forall_split fun _ p hp hz ↦ hT p hp hz (𝟙 _)

attribute [local instance] AffineTorsor.rowsModule

/-- The Kodaira–Spencer map of a submersive family is onto at every point. -/
theorem IsSubmersive.isSubmersiveAt (hT : IsSubmersive T) {ψ : R →ₐ[k] R'}
    (hψ : Function.Surjective ψ) {T' : TwoChartTorsor H C R'} (h : TwoChartTorsor.Hom ψ T T') :
    IsSubmersiveAt h := by
  let : Algebra R R' := ψ.toRingHom.toAlgebra
  have : IsScalarTower k R R' := .of_algebraMap_eq fun c ↦ (ψ.commutes c).symm
  intro η hη
  obtain ⟨r, b, d, hd, hc⟩ := exists_adjointMatrix k H
  obtain ⟨e, he⟩ : ∃ e : R' ⊗[R] T.P.rows _ ≃ₗ[R'] T'.P.rows _,
      ∀ s v, e (s ⊗ₜ v) = (s ⊗ₜ[k] (1 : C.A)) • h.homOverlap.mapRows v :=
    AffineTorsor.Hom.exists_rowsEquiv (f := h.homOverlap) hc
  obtain ⟨w, hw⟩ := (adjointDerivation T'.P hd).surjective ⟨η, hη⟩
  obtain ⟨t, rfl⟩ := e.surjective w
  obtain ⟨v, rfl⟩ := TensorProduct.mk_surjective R _ R' hψ t
  obtain ⟨D, e₀, e₁, h', hv⟩ := hT _ (adjointDerivation T.P hd v).2
  refine ⟨D, e₀, e₁, h', fun a ↦ ?_⟩
  rw [show e₀ a - e₁ a = _ from LinearMap.congr_fun hv a]
  refine (apply_adjointDerivation hd h.homOverlap v a).trans ?_
  rw [← one_smul (R' ⊗[k] C.A) (h.homOverlap.mapRows v), Algebra.TensorProduct.one_def, ← he]
  exact LinearMap.congr_fun (congrArg Subtype.val hw) _

/-- **The Kodaira–Spencer map of a chart is onto at every point.** -/
theorem isSubmersiveAt_of_hasInfinitesimalLifting
    (hT : (chartFamilies H C).HasInfinitesimalLifting ⟨.of k R, T⟩) {ψ : R →ₐ[k] R'}
    (hψ : Function.Surjective ψ) {T' : TwoChartTorsor H C R'} (h : TwoChartTorsor.Hom ψ T T') :
    IsSubmersiveAt h :=
  (isSubmersive_of_hasInfinitesimalLifting hT).isSubmersiveAt hψ h

end SatakeTheory.CoarseFunctor
