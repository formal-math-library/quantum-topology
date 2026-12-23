import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.Attainment
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LoopChains
import Canon.Lemmas.MainEquivalence.Uniformisation.TangentLoop

/-!
# First-order variations of loops in an orbit

A loop over an algebra that is a product of an arc, a constant loop and an arc varies to first order
by conjugates of arcs.

## Main results

* `SatakeTheory.MainEquivalence.exists_map_eq_tangentLoop`: the variation.
* `SatakeTheory.MainEquivalence.exists_map_eq_tangentLoop_of_smooth`: the same if the arcs exist
  smooth locally.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands HopfAlgebra
  LanglandsStatement LaurentSeries
open scoped LaurentSeries PowerSeries

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {C K : CommAlgCat.{u} k}

/-- Arcs over the dual numbers. -/
theorem exists_eq_mul_tangentArc {κ : C ⟶ K} {δ : C ⟶ dualNumbers K} (hδ : δ ≫ ofDualNumbers K = κ)
    (a : ArcGroup k H C) : ∃ v : tangentSpace k H K⟦X⟧, ArcGroup.map k H δ.hom a =
      ArcGroup.map k H (toDualNumbers K).hom (ArcGroup.map k H κ.hom a) * tangentArc v := by
  obtain ⟨v, hv⟩ := exists_tangentArc_eq (a := (ArcGroup.map k H (toDualNumbers K).hom
    (ArcGroup.map k H κ.hom a))⁻¹ * ArcGroup.map k H δ.hom a) (by
      have h₁ : ArcGroup.map k H (ofDualNumbers K).hom (ArcGroup.map k H (toDualNumbers K).hom
          (ArcGroup.map k H κ.hom a)) = ArcGroup.map k H κ.hom a :=
        (LanglandsTheory.arcGroup_map_map _ _ _).trans (LanglandsTheory.arcGroup_map_map _ _ _)
      have h₂ : ArcGroup.map k H (ofDualNumbers K).hom (ArcGroup.map k H δ.hom a) =
          ArcGroup.map k H κ.hom a := by
        subst hδ
        exact LanglandsTheory.arcGroup_map_map _ _ _
      refine (map_mul (pointsMap k H (PowerSeries.mapAlgHom (ofDualNumbers K).hom)) _ _).trans ?_
      rw [map_inv]
      exact inv_mul_eq_one.2 (h₁.trans h₂.symm))
  exact ⟨v, by rw [hv, mul_inv_cancel_left]⟩

/-- **The tangent of a loop in an orbit**: conjugates of arcs. -/
theorem exists_map_eq_tangentLoop {κ : C ⟶ K} {δ : C ⟶ dualNumbers K}
    (hδ : δ ≫ ofDualNumbers K = κ) (a b : ArcGroup k H C) {h : LoopGroup k H C}
    (hh : LoopGroup.map k H δ.hom h = LoopGroup.map k H (toDualNumbers K).hom
      (LoopGroup.map k H κ.hom h)) {g : LoopGroup k H C}
    (hg : g = ArcGroup.toLoopGroup k H C a * h * ArcGroup.toLoopGroup k H C b) :
    ∃ v w : tangentSpace k H K⟦X⟧, LoopGroup.map k H δ.hom g =
      LoopGroup.map k H (toDualNumbers K).hom (LoopGroup.map k H κ.hom g) * tangentLoop
        (tangentAdjoint (LoopGroup.map k H κ.hom (h * ArcGroup.toLoopGroup k H C b))⁻¹
          (integral v) + integral w) := by
  obtain ⟨v, hv⟩ := exists_eq_mul_tangentArc hδ a
  obtain ⟨w, hw⟩ := exists_eq_mul_tangentArc hδ b
  refine ⟨v, w, ?_⟩
  subst hg
  rw [tangentLoop_add, tangentLoop_tangentAdjoint, tangentLoop_integral, tangentLoop_integral]
  have e (z : LoopGroup k H K) : pointsMap k H (mapCoeffAlgHom (toDualNumbers K).hom) z =
    LoopGroup.map k H (toDualNumbers K).hom z := rfl
  simp only [e, map_mul, map_inv, hh, LanglandsTheory.map_toLoopGroup, hv, hw]
  group

/-- **The tangents of loops that are products of arcs and a constant loop**, smooth locally. -/
theorem exists_map_eq_tangentLoop_of_smooth {B : CommAlgCat.{u} k} {K : Type u} [Field K]
    [IsAlgClosed K] [Algebra k K] {φ : B ⟶ C} (hφ : φ.hom.toRingHom.Smooth) {q : B ⟶ .of k K}
    (hq : PrimeSpectrum.comap q.hom.toRingHom ⊥ ∈ Set.range (PrimeSpectrum.comap φ.hom.toRingHom))
    {a b : ArcGroup k H C} {h : LoopGroup k H C} {g : LoopGroup k H B}
    (hg : LoopGroup.map k H φ.hom g =
      ArcGroup.toLoopGroup k H C a * h * ArcGroup.toLoopGroup k H C b)
    (hh : ∀ (κ : C ⟶ .of k K) (δ : C ⟶ dualNumbers (.of k K)), LoopGroup.map k H δ.hom h =
      LoopGroup.map k H (toDualNumbers (.of k K)).hom (LoopGroup.map k H κ.hom h))
    {δ : B ⟶ dualNumbers (.of k K)} (hδ : δ ≫ ofDualNumbers (.of k K) = q) :
    ∃ (a₁ : ArcGroup k H K) (h₁ : LoopGroup k H K) (v w : tangentSpace k H K⟦X⟧),
      LoopGroup.map k H q.hom g = ArcGroup.toLoopGroup k H K a₁ * h₁ ∧
      LoopGroup.map k H δ.hom g = LoopGroup.map k H (toDualNumbers (.of k K)).hom
        (LoopGroup.map k H q.hom g) *
          tangentLoop (tangentAdjoint h₁⁻¹ (integral v) + integral w) := by
  obtain ⟨κ, rfl⟩ := exists_comp_eq_of_isAlgClosed hφ q hq
  obtain ⟨δ', hδ', hδ''⟩ : ∃ δ' : C ⟶ dualNumbers (.of k K), φ ≫ δ' = δ ∧
      δ' ≫ ofDualNumbers (.of k K) = κ := by
    obtain ⟨D, hD, hD'⟩ := exists_tangentVector_comp_eq hφ.formallySmooth κ.hom
      (comp_mem_tangentVectors δ.hom (dualVector (.of k K)).2 (p := κ.hom.comp φ.hom) fun a =>
        congrArg (fun f : B ⟶ .of k K => f.hom a) hδ)
    refine ⟨CommAlgCat.ofHom (expansionAlong κ.hom ⟨D, hD⟩), CommAlgCat.hom_ext (AlgHom.ext fun a =>
      TrivSqZeroExt.ext ((fst_expansionAlong κ.hom ⟨D, hD⟩ _).trans ?_)
        ((snd_expansionAlong κ.hom ⟨D, hD⟩ _).trans (LinearMap.congr_fun hD' a))),
      CommAlgCat.hom_ext (AlgHom.ext (fst_expansionAlong κ.hom ⟨D, hD⟩))⟩
    exact congrArg (fun f : B ⟶ .of k K => f.hom a) hδ.symm
  obtain ⟨v, w, h'⟩ := exists_map_eq_tangentLoop hδ'' a b (hh κ δ') hg
  have hc {S : CommAlgCat.{u} k} (f : C ⟶ S) : LoopGroup.map k H (φ ≫ f).hom g =
      LoopGroup.map k H f.hom (LoopGroup.map k H φ.hom g) :=
    Points.toAlgHom_injective (AlgHom.ext fun _ => HahnSeries.ext rfl)
  refine ⟨ArcGroup.map k H κ.hom a,
    LoopGroup.map k H κ.hom (h * ArcGroup.toLoopGroup k H C b), v, w, ?_, ?_⟩
  · rw [hc, hg, mul_assoc, map_mul, LanglandsTheory.map_toLoopGroup]
  · rw [← hδ', hc, hc]
    exact h'

end SatakeTheory.MainEquivalence

end
