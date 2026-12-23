/-
Regular data on a closed manifold with a long neck.
-/
import Canon.Lemmas.SeibergWitten.Compactness.Cover
import Canon.Lemmas.SeibergWitten.Cylinder.GluingCount
import Canon.Lemmas.SeibergWitten.Generic.Orbits
import Canon.Lemmas.SeibergWitten.LinearizationFredholm.Flow
import Canon.Lemmas.SeibergWitten.Reduction.GaugeInvariance
import Canon.Lemmas.SeibergWitten.TorsionSide.StretchedCount

/-!
# Glued monopoles make long necks regular

Off the wall no monopole is reducible.  So if finitely many monopoles meet every gauge orbit once
and the linearised operators at them are injective, the perturbation is suitable and its count is
the sum of their signs.  On long necks the glued pairs are such monopoles, so the invariants of a
structure are the coefficients of the product of the series of the two sides.

## Main results

* `SeibergWitten.IsMonopole.isIrreducible_of_mem_restrictedPerturbations`: no reducible monopole
  off the wall.
* `SeibergWitten.isSuitable_and_isMonopoleCount_of_representatives`: suitability from a list.
* `SeibergWitten.TorsionSide.isInvariant_iff_eq_of_glued`,
  `SeibergWitten.TorsionSide.isChamberInvariant_iff_eq_of_glued`: the invariants from glued
  monopoles.
-/

universe u

open Set Filter MeasureTheory AlgebraicTopology CategoryTheory Manifold Module GroupRing
  AddMonoidAlgebra
open scoped Manifold ContDiff

noncomputable section

namespace SeibergWitten

section Representatives

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}

/-- **Off the wall every monopole is irreducible.** -/
theorem IsMonopole.isIrreducible_of_mem_restrictedPerturbations (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {k : ℕ} (hη : η ∈ restrictedPerturbations he u k) {c : Configuration he}
    (hc : IsMonopole he u η c) : IsIrreducible he u c := by
  obtain ⟨P, hP⟩ := Manifold.SobolevEmbedding.exists_jetComp he
    (ContinuousLinearMap.snd ℝ (Quaternion ℝ) (Fin 3 → ℝ))
  obtain ⟨c', hcc', hdiv⟩ := exists_gaugeEquivalent_coclosed (P := P) hP hE hu c
  exact (hcc'.isIrreducible_iff hE).2 (isIrreducible_of_coclosed hE hu hdiv
    (not_spinor_eq_zero_of_mem_restrictedPerturbations hη ((hcc'.isMonopole_iff hE).1 hc)))

/-- **Suitability and the count from representatives** with injective linearisations. -/
theorem isSuitable_and_isMonopoleCount_of_representatives (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hη : ∀ k, η ∈ restrictedPerturbations he u k) {Z : Type*} [Finite Z]
    (r : Z → Configuration he) (hr : ∀ z, IsMonopole he u η (r z))
    (hinj : ∀ z, Function.Injective
      (linearization he u (fun x => ((r z).1 x).1.1) (fun x => ((r z).1 x).1.2)))
    (hcov : ∀ c, IsMonopole he u η c → ∃! z, GaugeEquivalent he u c (r z)) :
    (∀ k, IsSuitable he u k η) ∧ IsMonopoleCount he u η (∑ᶠ z, monopoleSign he u (r z)) := by
  classical
  cases nonempty_fintype Z
  have hirr := fun c (hc : IsMonopole he u η c) =>
    hc.isIrreducible_of_mem_restrictedPerturbations hE hu (hη 0)
  have hrinj : Function.Injective r := fun z z' e => (hcov _ (hr z)).unique
    (gaugeEquivalent_refl_of_compactSpace hu _) (e ▸ gaugeEquivalent_refl_of_compactSpace hu _)
  have hR : ∀ c, IsMonopole he u η c →
      ∃! d, d ∈ Finset.univ.image r ∧ GaugeEquivalent he u c d := fun c hc => by
    obtain ⟨z, hz, huniq⟩ := hcov c hc
    refine ⟨r z, ⟨Finset.mem_image_of_mem r (Finset.mem_univ z), hz⟩, ?_⟩
    rintro _ ⟨hy, hcy⟩
    obtain ⟨z', -, rfl⟩ := Finset.mem_image.1 hy
    rw [huniq z' hcy]
  refine ⟨fun k => ⟨hη k, fun c hc => ⟨hirr c hc, ?_⟩, ⟨Finset.univ.image r, fun c hc => ?_⟩,
    hu.1, hu.2⟩, ?_⟩
  · obtain ⟨z, hz, -⟩ := hcov c hc
    exact (hz.isNondegenerate_iff hE).2
      ((isNondegenerate_iff_injective hE he hu η _).2 ⟨hr z, hirr _ (hr z), hinj z⟩)
  · obtain ⟨d, hd, -⟩ := hR c hc
    exact ⟨d, hd⟩
  · refine (isMonopoleCount_iff_eq_sum hu (fun _ _ _ _ h => (h.monopoleSign_eq hE).symm)
      (by simp [hr]) hR _).2 ?_
    rw [Finset.sum_image fun z _ z' _ e => hrinj e, finsum_eq_sum_of_fintype]

end Representatives

namespace TorsionSide

variable {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {S : SmoothEulerStructure (𝓡∂ 3) M}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡∂ 3) x}
  {he : IsLocalFrameOn (𝓡∂ 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : M) → TangentSpace (𝓡∂ 3) x}
  {η : (x : M) → TangentSpace (𝓡∂ 3) x [⋀^Fin 2]→L[ℝ] ℝ}
  {G G₁ G₂ Z₁ Z₂ : Type*} [AddCommGroup G] [AddCommGroup G₁] [AddCommGroup G₂]
  {φ : G →+ ℤ} {i₁ : G₁ →+ G} {i₂ : G₂ →+ G} {cls₁ : Z₁ → G₁} {cls₂ : Z₂ → G₂}
  {σ₁ : Z₁ → ℤ} {σ₂ : Z₂ → ℤ} {s h : G} {c : ℤ}
  (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡∂ 3) x))
  (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) u)
  (hu' : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡∂ 3) M)) ∧ ∀ x, u x ≠ 0)
  (hg : ∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
  (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
    (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
  (hS : SmoothEulerStructure.mk u hu = S)
  (h₁ : ∀ k, {z | φ (i₁ (cls₁ z)) ≤ k}.Finite) (h₂ : ∀ k, {z | φ (i₂ (cls₂ z)) ≤ k}.Finite)
  {r : {p : Z₁ × Z₂ // s + (i₁ (cls₁ p.1) + i₂ (cls₂ p.2)) = h} → Configuration he}
  (hr : ∀ p, IsMonopole he u η (r p))
  (hinj : ∀ p, Function.Injective
    (linearization he u (fun x => ((r p).1 x).1.1) (fun x => ((r p).1 x).1.2)))
  (hcov : ∀ d, IsMonopole he u η d → ∃! p, GaugeEquivalent he u d (r p))
  (hsign : ∀ p, monopoleSign he u (r p) = c * (σ₁ p.1.1 * σ₂ p.1.2))

omit [SecondCountableTopology M] g hu hg ho hS in
include hu' h₁ h₂ hr hinj hcov hsign in
/-- **A glued datum is suitable**, with count the coefficient of the product of the series. -/
theorem isSuitable_and_isMonopoleCount_of_glued (hη : ∀ k, η ∈ restrictedPerturbations he u k) :
    (∀ k, IsSuitable he u k η) ∧ IsMonopoleCount he u η (seriesAction (single s c)
      (mapSeries (i₁.coprod i₂) (prodSeries (mapSeries cls₁ σ₁) (mapSeries cls₂ σ₂))) h) := by
  have : Finite {p : Z₁ × Z₂ // s + (i₁ (cls₁ p.1) + i₂ (cls₂ p.2)) = h} :=
    (Gluing.finite_splittings h₁ h₂ s h).to_subtype
  have hmain := isSuitable_and_isMonopoleCount_of_representatives finrank_euclideanSpace_fin hu'
    hη r hr hinj hcov
  rwa [finsum_congr hsign, ← Gluing.seriesAction_product_apply h₁ h₂ σ₁ σ₂ s h c] at hmain

include g hu hu' hg ho hS h₁ h₂ hr hinj hcov hsign

omit [SecondCountableTopology M] in
/-- **The invariant from glued monopoles** when the first Betti number is at least two. -/
theorem isInvariant_iff_eq_of_glued (hb : 2 ≤ bettiNumber 1 M)
    (hη : ∀ k, η ∈ restrictedPerturbations he u k) (m : ℤ) :
    IsInvariant o S m ↔ m = seriesAction (single s c)
      (mapSeries (i₁.coprod i₂) (prodSeries (mapSeries cls₁ σ₁) (mapSeries cls₂ σ₂))) h := by
  obtain ⟨hs, hn⟩ :=
    isSuitable_and_isMonopoleCount_of_glued hu' h₁ h₂ hr hinj hcov hsign hη
  exact isInvariant_iff_eq_of_count hb g hu hg ho hS hs hn m

omit [SecondCountableTopology M] in
/-- **The chamber invariant from glued monopoles**; the positive chamber is off the wall. -/
theorem isChamberInvariant_iff_eq_of_glued (hb : bettiNumber 1 M = 1)
    {t : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)} (ht : ¬ IsOfFinAddOrder t)
    (hp : ∀ k, η ∈ IsChamberInvariant.positiveChamber o he u k t) (m : ℤ) :
    IsChamberInvariant o S t m ↔ m = seriesAction (single s c)
      (mapSeries (i₁.coprod i₂) (prodSeries (mapSeries cls₁ σ₁) (mapSeries cls₂ σ₂))) h := by
  obtain ⟨L⟩ := nonempty_chamberLine he hb ht
  have hη : ∀ k, η ∈ restrictedPerturbations he u k := fun k => by
    obtain ⟨hcl, hneg⟩ := (Chambers.mem_positiveChamber_iff hu'.1 hu'.2 L o ho).1 (hp k)
    exact (Chambers.mem_restrictedPerturbations_iff hu'.1 hu'.2 L hcl).2 hneg.ne
  obtain ⟨hs, hn⟩ :=
    isSuitable_and_isMonopoleCount_of_glued hu' h₁ h₂ hr hinj hcov hsign hη
  exact isChamberInvariant_iff_eq_of_count hb ht g hu hg ho hS hp hs hn m

end TorsionSide

end SeibergWitten
