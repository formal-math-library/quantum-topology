/-
Isomorphisms with an irreducible local system extend over the disc.
-/
import Canon.Lemmas.LanglandsSpectral.ICN.CoordinateDual
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.Cover
import Canon.Lemmas.MainEquivalence.Reduction.SmoothBundle
import Canon.Lemmas.MainEquivalence.Separated.FamilyExtension
import Canon.Lemmas.MainEquivalence.Separated.FamilyFrames
import Canon.Lemmas.MainEquivalence.Separated.HorizontalReduction
import Canon.Lemmas.MainEquivalence.Separated.ProperAttractor
import Canon.Lemmas.MainEquivalence.Separated.SpecialReduction
import Canon.MainEquivalence.IrreducibleLocalSystem

/-!
# Isomorphisms of local systems over the punctured disc

Two families of local systems over the disc agree over the punctured disc. If they have a common
frame over the generic point of the curve, then the isomorphism extends. For a semisimple group this
is so if the special member of one of them is irreducible: their relative position would give it a
reduction to a proper parabolic subgroup.

## Main results

* `MainEquivalence.exists_comp_eq_of_frames`: families with a common frame.
* `MainEquivalence.injective_of_isConnectionAt`: irreducible local systems over the generic point.
* `MainEquivalence.exists_hom_of_isIrreducible`: isomorphisms extend.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  HopfAlgebra TensorProduct WithConv AlgebraicGeometry.SchemeTorsor
open LanglandsSpectral ClassicalLanglands ClassicalLanglands.BunG LanglandsTheory
open ClassicalLanglands.BunG.TwoChartTorsor (FamilyConnection)
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open LaurentSeries (ofPowerSeriesAlgHom)
open SatakeTheory.CoarseFunctor.Presentation (Restriction restriction)
open SatakeTheory.Parabolic PositiveGradedBialgebra
open scoped PowerSeries LaurentSeries

namespace MainEquivalence

variable {k : Type u} [Field k]

/-- Functions on the second chart at a point of the overlap. -/
theorem specialHom_res₁ {C : TwoChartCurve k} {B L : Type u} [CommRing B] [Algebra k B] [Field L]
    [Algebra k L] {β : C.A →ₐ[k] L} {ε : B →ₐ[k] k} (s : B ⊗[k] C.A₁) :
    specialHom (β.comp C.i₁) ε s = specialHom β ε (C.res₁ B s) := by
  induction s using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b a => exact (specialHom_tmul _ ε b a).trans (specialHom_tmul _ ε b (C.i₁ a)).symm

variable [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {E : C.toTwoChartCurve.CoordinateFields} {L : Type u} [Field L] [Algebra k L]
  {β : C.toTwoChartCurve.A →ₐ[k] L}
  {σ τ ρ : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}

section Frames

variable [Algebra.FinitePresentation k H] (e : σ.toBunPoint.algebra ≃ₐ[k] k⟦X⟧)
  (e' : τ.toBunPoint.algebra ≃ₐ[k] k⟦X⟧) (e'' : ρ.toBunPoint.algebra ≃ₐ[k] k⸨X⸩)
  {m : σ ⟶ ρ} {n : τ ⟶ ρ} (hm : ∀ a, e'' (m.toBunHom.map.hom a) = algebraMap _ k⸨X⸩ (e a))
  (hn : ∀ a, e'' (n.toBunHom.map.hom a) = algebraMap _ k⸨X⸩ (e' a))
  {W : Restriction C σ.toBunPoint} {W' : Restriction C τ.toBunPoint}
  {V : Restriction C ρ.toBunPoint} {x : W.family.P₁.A →ₐ[k] L⟦X⟧} {y : W'.family.P₁.A →ₐ[k] L⟦X⟧}
  {z : V.family.P₁.A →ₐ[k] L⸨X⸩}

include hm hn in
/-- **Two families of local systems over the disc with a common frame** are isomorphic if they are
so over the punctured disc. -/
theorem exists_comp_eq_of_frames (hE : E.IsDual) (hβ : Function.Injective β)
    (hx : ∀ s, x (algebraMap _ W.family.P₁.A s) =
      seriesHom (β.comp C.toTwoChartCurve.i₁) (e : σ.toBunPoint.algebra →ₐ[k] k⟦X⟧) s)
    (hy : ∀ s, y (algebraMap _ W'.family.P₁.A s) =
      seriesHom (β.comp C.toTwoChartCurve.i₁) (e' : τ.toBunPoint.algebra →ₐ[k] k⟦X⟧) s)
    (hz : ∀ s, z (algebraMap _ V.family.P₁.A s) =
      loopHom (β.comp C.toTwoChartCurve.i₁) (e'' : ρ.toBunPoint.algebra →ₐ[k] k⸨X⸩) s)
    (hzx : z.comp (W.hom V m.toBunHom).map₁ = (ofPowerSeriesAlgHom k L).comp x)
    (hzy : z.comp (W'.hom V n.toBunHom).map₁ = (ofPowerSeriesAlgHom k L).comp y) :
    ∃ i : τ ⟶ σ, i ≫ m = n := by
  obtain ⟨K, hK⟩ := exists_isConnectionOf E W σ.connection
  obtain ⟨K', hK'⟩ := exists_isConnectionOf E W' τ.connection
  obtain ⟨KV, hKV⟩ := exists_isConnectionOf E V ρ.connection
  let χ : τ.toBunPoint.algebra →ₐ[k] σ.toBunPoint.algebra :=
    (e.symm : k⟦X⟧ →ₐ[k] σ.toBunPoint.algebra).comp (e' : τ.toBunPoint.algebra →ₐ[k] k⟦X⟧)
  have hχ : ∀ r, n.toBunHom.map.hom r = m.toBunHom.map.hom (χ r) := fun r =>
    e''.injective ((hn r).trans ((congrArg _ (e.apply_symm_apply (e' r)).symm).trans (hm _).symm))
  obtain ⟨f, hf₀, hf₁, hf⟩ := exists_hom_of_frames e e' e'' hm hn hβ hχ hx hy hz hzx hzy
  obtain ⟨i, hi, hif⟩ := exists_hom_of_isHorizontal hK' hK hE (f := CommAlgCat.ofHom χ) (φ := f)
    (isHorizontal_of_comp_eq (fun a b h => e.injective (HahnSeries.ofPowerSeries_injective (Γ := ℤ)
      ((hm a).symm.trans ((congrArg e'' h).trans (hm b))))) (isHorizontal_hom hK hKV m)
        (isHorizontal_hom hK' hKV n) hf₀ hf₁)
  refine ⟨i, LocalSystemPoint.Hom.ext (W'.eq_of_maps_eq V ?_ ?_)⟩
  · exact CommAlgCat.hom_ext (AlgHom.ext fun r => (congrArg (fun g => m.toBunHom.map.hom (g.hom r))
      hi).trans (hχ r).symm)
  · refine (congrArg TwoChartTorsor.Hom.maps (W'.hom_comp W V i.toBunHom m.toBunHom)).trans
      ((TwoChartTorsor.Hom.maps_comp_congr hif rfl).trans ?_)
    exact Prod.ext (AlgHom.ext hf₀) (Prod.ext (AlgHom.ext hf₁) (AlgHom.ext hf))

end Frames

variable [CharZero k]

/-- **The connection of an irreducible local system** does not lie in a proper parabolic subgroup at
a frame over the generic point of the curve. -/
theorem injective_of_isConnectionAt [Algebra.FinitePresentation k H]
    (hσ : Function.Bijective (algebraMap k σ.toBunPoint.algebra)) (h : σ.IsIrreducible)
    (hE : E.IsDual) {W : Restriction C σ.toBunPoint} {K : FamilyConnection E W.family}
    (hK : IsConnectionOf K σ.connection) {H' : Type u} [CommRing H'] [HopfAlgebra k H']
    {π : H →ₐc[k] H'} (hπ : IsParabolic π) (hβ : Function.Injective β)
    (hL : ∀ z, ∃ a b, z = β a / β b) {D : Derivation k L L} (hD : ∀ a, D (β a) = β (E.D a))
    {ε : σ.toBunPoint.algebra →ₐ[k] k} {x : W.family.P₁.A →ₐ[k] L}
    (hx : ∀ s, x (algebraMap _ W.family.P₁.A s) = specialHom (β.comp C.toTwoChartCurve.i₁) ε s)
    {c : Points k H (DualNumber L)}
    (hc : IsConnectionAt W.family.P₁.isAlgebraCoaction K.conn₁ D x c)
    (hcπ : ∀ a, π a = 0 → pointHom c a = 0) : Function.Injective π := by
  have hε : Function.Injective ε := fun a b hab => by
    obtain ⟨a, rfl⟩ := hσ.2 a
    obtain ⟨b, rfl⟩ := hσ.2 b
    rw [ε.commutes, ε.commutes] at hab
    exact congrArg _ hab
  have hR : IsField σ.toBunPoint.algebra := (AlgEquiv.ofBijective
    (Algebra.ofId k σ.toBunPoint.algebra) hσ).toMulEquiv.symm.isField (Field.toIsField k)
  have h1 : ∀ a, specialHom β ε (1 ⊗ₜ a) = β a := fun a => by
    rw [specialHom_tmul, map_one, one_smul]
  obtain ⟨Q, c', w, hw⟩ := exists_isCompatible_of_isConnectionAt hE hR hK hπ.1
    (injective_specialHom hβ hε) (fun z => by
      obtain ⟨a, b, rfl⟩ := hL z
      exact ⟨1 ⊗ₜ a, 1 ⊗ₜ b, by rw [h1, h1]⟩) (specialHom_baseDerivation hD ε) (x := x)
    (fun s => (hx s).trans (specialHom_res₁ s)) hc hcπ
  exact h σ hR (𝟙 σ) H' _ _ π hπ Q c' w hw

/-- **Isomorphisms with an irreducible local system extend over the disc.** -/
theorem exists_hom_of_isIrreducible [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    (hH : IsReductive k H) [LieAlgebra.IsKilling k (PointDerivation k H)]
    {σ₀ : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}
    (e : σ.toBunPoint.algebra ≃ₐ[k] PowerSeries k) (e' : τ.toBunPoint.algebra ≃ₐ[k] PowerSeries k)
    (e'' : ρ.toBunPoint.algebra ≃ₐ[k] LaurentSeries k) (m : σ ⟶ ρ) (n : τ ⟶ ρ)
    (hm : ∀ a, e'' (m.toBunHom.map.hom a) = algebraMap _ (LaurentSeries k) (e a))
    (hn : ∀ a, e'' (n.toBunHom.map.hom a) = algebraMap _ (LaurentSeries k) (e' a))
    (h₀ : Function.Bijective (algebraMap k σ₀.toBunPoint.algebra)) (p : σ ⟶ σ₀)
    (hσ : σ₀.IsIrreducible) : ∃ i : τ ⟶ σ, i ≫ m = n := by
  obtain ⟨C, hC₀, hC₁, -⟩ := LanglandsStatement.exists_coordinateChartCover (X := X)
  obtain ⟨φ₀, hφ₀⟩ := hC₀.2
  obtain ⟨φ₁, hφ₁⟩ := hC₁.2
  obtain ⟨E, hE₀, hE₁⟩ := exists_dualFields C.toTwoChartCurve φ₀ φ₁ hφ₀ hφ₁
  have hE : E.IsDual := ⟨⟨φ₀, hφ₀, hE₀⟩, ⟨φ₁, hφ₁, hE₁⟩⟩
  let L := FractionRing C.toTwoChartCurve.A
  let β : C.toTwoChartCurve.A →ₐ[k] L := IsScalarTower.toAlgHom k _ _
  have hβ : Function.Injective β := IsFractionRing.injective _ _
  obtain ⟨DL, hDL⟩ := SatakeTheory.CoarseFunctor.exists_derivation_fractionRing (K := L) E.D
  have hD₁ : ∀ a, DL ((β.comp C.toTwoChartCurve.i₁) a) = (β.comp C.toTwoChartCurve.i₁) (E.D₁ a) :=
    fun a => (hDL _).trans (congrArg β (E.map₁ a))
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  let W := restriction C σ.toBunPoint
  let W' := restriction C τ.toBunPoint
  let V := restriction C ρ.toBunPoint
  let W₀ := restriction C σ₀.toBunPoint
  obtain ⟨Λ, _, _, _, ⟨P⟩⟩ := hH.exists_pinning
  have := C.toTwoChartCurve.finiteType₁
  obtain ⟨l, x, y, z, hx, hy, hz, hzx, hzy⟩ := exists_position hH
    (hβ.comp C.toTwoChartCurve.injective₁) (β := β.comp C.toTwoChartCurve.i₁) P.toBorelTorus
    (e := e) (e₁ := e') (e' := (e'' : _ →ₐ[k] k⸨X⸩)) hm hn (W.hom V m.toBunHom).hom₁
    (W'.hom V n.toBunHom).hom₁
  have hl : l = 0 := by
    obtain ⟨K, hK⟩ := exists_isConnectionOf E W σ.connection
    obtain ⟨K', hK'⟩ := exists_isConnectionOf E W' τ.connection
    obtain ⟨KV, hKV⟩ := exists_isConnectionOf E V ρ.connection
    obtain ⟨K₀, hK₀⟩ := exists_isConnectionOf E W₀ σ₀.connection
    have hM := isHorizontal_hom hK hKV m
    have hN := isHorizontal_hom hK' hKV n
    have hJ := isHorizontal_hom hK hK₀ p
    let eA := AlgEquiv.ofBijective (Algebra.ofId k σ₀.toBunPoint.algebra) h₀
    obtain ⟨x₀, c, hx₀, hc, hca⟩ := exists_isConnectionAt_special P.toBorelTorus e
      (eA.symm : σ₀.toBunPoint.algebra →ₐ[k] k) (W.hom V m.toBunHom).hom₁ (W'.hom V n.toBunHom).hom₁
      (W.hom W₀ p.toBunHom).hom₁ hD₁ K.isConnection₁ K'.isConnection₁ KV.isConnection₁
      K₀.isConnection₁ (fun a => ((hM.isRestriction₁ a).trans (by rw [map_one, one_mul])).symm)
      (fun a => ((hN.isRestriction₁ a).trans (by rw [map_one, one_mul])).symm)
      (fun a => ((hJ.isRestriction₁ a).trans (by rw [map_one, one_mul])).symm) hx hy hz hzx hzy
    have hinj := injective_of_isConnectionAt h₀ hσ hE hK₀
      (isParabolic_attractor hH P.toBorelTorus l) hβ
      (fun z => (IsFractionRing.div_surjective (A := C.toTwoChartCurve.A) z).elim
        fun a h => h.elim fun b h => ⟨a, b, h.2.symm⟩) hDL hx₀ hc fun a ha =>
          hca a (Ideal.Quotient.eq_zero_iff_mem.1 ha)
    exact eq_zero_of_attractorIdeal_eq_bot hH P.toBorelTorus (eq_bot_iff.2 fun a ha =>
      hinj ((Ideal.Quotient.eq_zero_iff_mem.2 ha).trans (map_zero _).symm))
  subst hl
  rw [cocharacterUnitPoint_zero, Units.val_one, RightComodule.IsAlgebraCoaction.act_one] at hzy
  exact exists_comp_eq_of_frames e e' e'' hm hn hE hβ hx hy hz hzx hzy

end MainEquivalence
