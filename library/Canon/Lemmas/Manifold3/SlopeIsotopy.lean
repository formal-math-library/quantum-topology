/-
A slope on a torus is an isotopy class of essential simple closed curves.
-/
import Canon.Lemmas.Checks.TorusSlopeCurve
import Canon.Lemmas.FundamentalGroup.RepresentsLoopHomotopic
import Canon.Lemmas.Knot.AmbientIsotopic
import Canon.Manifold3.SlopeCurve

/-!
# Slopes and isotopy classes

`Manifold3.IsCurveOfSlope` records the slope of a curve by an element of the fundamental group.  On
a torus these slopes are the isotopy classes of the essential simple closed curves.

## Main results

* `Manifold3.exists_isCurveOfSlope_iff`: the curves that have a slope are the essential ones.
* `Manifold3.IsCurveOfSlope.iff_ambientIsotopic`: two of them have the same slope exactly if they
  are ambient isotopic.
-/

open Set Topology Knot FundamentalGroup

namespace Manifold3

variable {T : Type*} [TopologicalSpace T] {b : T}

/-- The curves that have a slope are the simple closed curves that are not null-homotopic. -/
theorem exists_isCurveOfSlope_iff [PathConnectedSpace T] {c : Set T} :
    (∃ α : FundamentalGroup T b, IsCurveOfSlope α c) ↔
      ∃ γ : C(Circle, T), IsEmbedding γ ∧ range γ = c ∧ ¬ γ.Nullhomotopic := by
  constructor
  · rintro ⟨α, h1, γ, hγ, hc, hα⟩
    exact ⟨γ, hγ, hc, fun h => h1 (hα.eq_one_iff_nullhomotopic.2 h)⟩
  · rintro ⟨γ, hγ, hc, h⟩
    obtain ⟨α, hα⟩ := exists_representsLoop b γ
    exact ⟨α, fun h1 => h (hα.eq_one_iff_nullhomotopic.1 h1), γ, hγ, hc, hα⟩

/-- An ambient isotopy does not change the slope of a curve. -/
theorem IsCurveOfSlope.of_ambientIsotopic {α : FundamentalGroup T b} {c c' : Set T}
    (hc : IsCurveOfSlope α c) (h : AmbientIsotopic c c') : IsCurveOfSlope α c' := by
  obtain ⟨h1, γ, hγ, rfl, hα⟩ := hc
  obtain ⟨F, hF, h0, rfl⟩ := h
  refine ⟨h1, ⟨fun z => F 1 (γ z), by fun_prop⟩, (F 1).isEmbedding.comp hγ, range_comp (F 1) γ,
    hα.of_homotopic ⟨⟨⟨fun p => F p.1 (γ p.2), ?_⟩, ?_, ?_⟩⟩⟩
  · exact hF.comp (continuous_fst.prodMk (γ.continuous.comp continuous_snd))
  · intro z
    simp [h0]
  · intro z
    rfl

/-- On the torus, freely homotopic simple closed curves that are not null-homotopic are ambient
isotopic. -/
theorem ambientIsotopic_range_of_homotopic {γ γ' : C(Circle, Circle × Circle)}
    (hγ : Function.Injective γ) (hγ' : Function.Injective γ') (hn : ¬ γ.Nullhomotopic)
    (h : γ.Homotopic γ') : AmbientIsotopic (range γ) (range γ') := by
  have key {δ : C(Circle, Circle × Circle)} {p q : ℤ} {hpq : IsCoprime p q}
      (hδ : OrientedAmbientIsotopic δ (Skein.torusSlopeCurve p q hpq)) :
      AmbientIsotopic (range δ) (range fun z : Circle => (z ^ p, z ^ q)) := by
    obtain ⟨g, θ, ⟨F⟩, -, hg⟩ := hδ
    refine ⟨fun t => (F.prop t).homeomorph _, F.continuous, Homeomorph.ext F.map_zero_left, ?_⟩
    have h1 : ⇑((F.prop 1).homeomorph _) = g := funext F.map_one_left
    rw [h1, ← range_comp]
    exact (congrArg range (funext hg)).trans (θ.surjective.range_comp _)
  have hn' : ¬ γ'.Nullhomotopic := fun ⟨x, hx⟩ => hn ⟨x, h.trans hx⟩
  obtain ⟨⟨⟨p, q⟩, _⟩, hv, -⟩ := Checks.TorusSlopeCurve.existsUnique_orientedAmbientIsotopic hγ hn
  obtain ⟨⟨⟨p', q'⟩, _⟩, hv', -⟩ :=
    Checks.TorusSlopeCurve.existsUnique_orientedAmbientIsotopic hγ' hn'
  obtain rfl : p = p' := (Checks.TorusSlopeCurve.degree_eq hv).1.symm.trans
    ((Circle.degree_eq_of_homotopic ((ContinuousMap.Homotopic.refl _).comp h)).trans
      (Checks.TorusSlopeCurve.degree_eq hv').1)
  obtain rfl : q = q' := (Checks.TorusSlopeCurve.degree_eq hv).2.symm.trans
    ((Circle.degree_eq_of_homotopic ((ContinuousMap.Homotopic.refl _).comp h)).trans
      (Checks.TorusSlopeCurve.degree_eq hv').2)
  exact (key hv).trans (key hv').symm

/-- **A slope on a torus is an isotopy class of essential simple closed curves**: a curve has the
slope of another one exactly if the two curves are ambient isotopic. -/
theorem IsCurveOfSlope.iff_ambientIsotopic (e : T ≃ₜ Circle × Circle) {α : FundamentalGroup T b}
    {c c' : Set T} (hc : IsCurveOfSlope α c) : IsCurveOfSlope α c' ↔ AmbientIsotopic c c' := by
  refine ⟨?_, hc.of_ambientIsotopic⟩
  rintro ⟨-, γ', hγ', rfl, hα'⟩
  obtain ⟨h1, γ, hγ, rfl, hα⟩ := hc
  let E : C(T, Circle × Circle) := e
  have hn : ¬ (E.comp γ).Nullhomotopic := fun h => h1 (hα.eq_one_iff_nullhomotopic.2 (by
    convert h.comp_right (e.symm : C(Circle × Circle, T)) using 1
    ext z
    exact (e.symm_apply_apply (γ z)).symm))
  have h := (ambientIsotopic_range_of_homotopic (γ := E.comp γ) (γ' := E.comp γ')
    (e.injective.comp hγ.injective) (e.injective.comp hγ'.injective) hn
    ((ContinuousMap.Homotopic.refl E).comp (hα.homotopic hα'))).image e.symm
  have hr (δ : C(Circle, T)) : e.symm '' range (E.comp δ) = range δ := by
    rw [← range_comp]
    exact congrArg range (funext fun z => e.symm_apply_apply (δ z))
  rwa [hr, hr] at h

end Manifold3
