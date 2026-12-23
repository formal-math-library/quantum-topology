/-
The classes of hyperbolic metrics of finite area up to isotopy.
-/
import Canon.Teichmuller.FiniteArea

/-!
# Isotopic metrics

Being isotopic is an equivalence relation of finite-area metrics, so two projections give one
point of the Teichmüller space exactly when they are isotopic.

* `Teichmuller.isotopicMetrics_equivalence`.
* `Teichmuller.FiniteAreaSpace.mk_eq_mk_iff`.
-/

open UpperHalfPlane Topology unitInterval

namespace Teichmuller

variable {S : Type*} [TopologicalSpace S]

/-- If `h` and `k` deform to the identity through homeomorphisms, then so does `h.trans k`. -/
theorem isotopicB_trans_refl {h k : S ≃ₜ S} (hh : h.IsotopicB (Homeomorph.refl S))
    (hk : k.IsotopicB (Homeomorph.refl S)) : (h.trans k).IsotopicB (Homeomorph.refl S) := by
  obtain ⟨F⟩ := hh
  obtain ⟨G⟩ := hk
  refine ⟨⟨⟨⟨fun x => G (x.1, F x), by fun_prop⟩, fun x => ?_, fun x => ?_⟩, fun t => ?_⟩⟩
  · exact (G.apply_zero _).trans (congrArg k (F.apply_zero x))
  · exact (G.apply_one _).trans (F.apply_one x)
  · exact (G.prop' t).comp (F.prop' t)

/-- The inverse of a homeomorphism isotopic to the identity is isotopic to the identity. -/
theorem isotopicB_symm_refl {h : S ≃ₜ S} (hh : h.IsotopicB (Homeomorph.refl S)) :
    h.symm.IsotopicB (Homeomorph.refl S) := by
  obtain ⟨F⟩ := hh
  refine ⟨⟨⟨⟨fun x => F (σ x.1, h.symm x.2), by fun_prop⟩, fun x => ?_, fun x => ?_⟩,
    fun t => ?_⟩⟩
  · simpa using F.apply_one (h.symm x)
  · simpa using F.apply_zero (h.symm x)
  · exact (F.prop' (σ t)).comp h.symm.isHomeomorph

/-- The identity is isotopic to itself. -/
theorem isotopicB_refl : (Homeomorph.refl S).IsotopicB (Homeomorph.refl S) :=
  ⟨ContinuousMap.HomotopyWith.refl _ (Homeomorph.refl S).isHomeomorph⟩

/-- Being isotopic is an equivalence relation of metrics. -/
theorem isotopicMetrics_equivalence : Equivalence (IsotopicMetrics (S := S)) where
  refl p := ⟨Homeomorph.refl S, IsometryEquiv.refl ℍ, isotopicB_refl, rfl⟩
  symm := by
    rintro p q ⟨h, g, hh, e⟩
    refine ⟨h.symm, g.symm, isotopicB_symm_refl hh, funext fun z => ?_⟩
    have := congrFun e (g.symm z)
    simp only [Function.comp_apply, g.apply_symm_apply] at this ⊢
    rw [← this, h.symm_apply_apply]
  trans := by
    rintro p q r ⟨h, g, hh, e⟩ ⟨k, f, hk, e'⟩
    refine ⟨h.trans k, g.trans f, isotopicB_trans_refl hh hk, funext fun z => ?_⟩
    have h1 := congrFun e z
    simp only [Function.comp_apply] at h1 ⊢
    simpa [h1] using congrFun e' (g z)

/-- Two projections give one point of the Teichmüller space exactly when a homeomorphism isotopic
to the identity carries one metric to the other. -/
theorem FiniteAreaSpace.mk_eq_mk_iff {p q : ℍ → S} {hp : IsFiniteAreaUniformization p}
    {hq : IsFiniteAreaUniformization q} :
    FiniteAreaSpace.mk p hp = FiniteAreaSpace.mk q hq ↔
      IsotopicMetrics ⟨p, hp⟩ ⟨q, hq⟩ := by
  refine ⟨fun h => ?_, Quot.sound⟩
  have := Quot.eqvGen_exact h
  rwa [isotopicMetrics_equivalence.eqvGen_iff] at this

/-- A finite-area metric has a measurable set of finite area that maps onto the surface. -/
theorem IsFiniteAreaUniformization.exists_measurableSet {p : ℍ → S}
    (hp : IsFiniteAreaUniformization p) : ∃ D : Set ℍ, MeasurableSet D ∧ p '' D = Set.univ ∧
      MeasureTheory.volume D < ⊤ := by
  obtain ⟨-, D, hD, hv⟩ := hp
  exact ⟨MeasureTheory.toMeasurable MeasureTheory.volume D,
    MeasureTheory.measurableSet_toMeasurable _ _,
    Set.eq_univ_of_univ_subset (hD ▸ Set.image_mono (MeasureTheory.subset_toMeasurable _ _)),
    by rwa [MeasureTheory.measure_toMeasurable]⟩

end Teichmuller
