/-
The gauge group carries monopoles to monopoles; lists of representatives of the moduli space.
-/
import Canon.SeibergWitten.Count
import Canon.SeibergWitten.Monopole
import Canon.Lemmas.SeibergWitten.GaugeGroup.Action
import Canon.Lemmas.SeibergWitten.GaugeGroup.Equivariance

/-!
# Monopoles modulo gauge equivalence

On a closed three-manifold the Seiberg-Witten map is equivariant under gauge transformations of
class `L²_2`.  Hence a finite set of configurations meeting every gauge orbit of monopoles gives
a finite set of representatives, and the signed count does not depend on the choice of such a
set as soon as gauge equivalent monopoles have the same sign.

## Main results

* `SeibergWitten.GaugeEquivalent.isMonopole_iff`: gauge invariance of the equations.
* `SeibergWitten.GaugeEquivalent.isIrreducible_iff`: gauge invariance of irreducibility.
* `SeibergWitten.IsSuitable.exists_representatives`: representatives for a suitable perturbation.
* `SeibergWitten.isMonopoleCount_iff_eq_sum`: the count through one set of representatives.
-/

open Set Quaternion Manifold MeasureTheory Module
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x}

/-- **The Seiberg-Witten map is equivariant under the gauge group.** -/
theorem IsGaugeImage.ae_seibergWittenAt (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) {γ : M → ℂ}
    (hγ : IsGaugeTransformation he γ) {c c' : Configuration he}
    (h : IsGaugeImage he u γ c c') :
    ∀ᵐ x ∂frameVolume e, seibergWittenAt he u η x (c'.1 x) =
      (spinorSMul (direction he u x) (conj (γ x)) (seibergWittenAt he u η x (c.1 x)).1,
        (seibergWittenAt he u η x (c.1 x)).2) := by
  obtain ⟨θ, dθ, hj⟩ := h.exists_ae_jet hE hu hγ
  filter_upwards [hj, hγ.2] with x hx h1
  obtain ⟨hcl, hc⟩ := hx
  have hz : (conj (γ x)).re ^ 2 + (conj (γ x)).im ^ 2 = 1 := by
    have h2 := Complex.sq_norm (γ x)
    rw [h1, Complex.normSq_apply] at h2
    simp only [Complex.conj_re, Complex.conj_im]
    linarith
  rw [hc]
  exact seibergWittenAt_gaugeJet he u hu.2 η x (conj (γ x)) hz (θ x) (dθ x) hcl
    (c.1 x).1.1 (c.1 x).1.2 (fun j => ((c.1 x).2 j).1) (fun j => ((c.1 x).2 j).2)

/-- The image of a monopole under a gauge transformation is a monopole. -/
theorem IsGaugeImage.isMonopole (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {γ : M → ℂ}
    (hγ : IsGaugeTransformation he γ) {c c' : Configuration he}
    (h : IsGaugeImage he u γ c c') (hc : IsMonopole he u η c) : IsMonopole he u η c' := by
  unfold IsMonopole at hc ⊢
  filter_upwards [hc, h.ae_seibergWittenAt hE hu η hγ] with x hx hk
  rw [hk, hx]
  refine Prod.ext ?_ rfl
  simp [spinorSMul]

/-- **Gauge equivalent configurations are monopoles together.** -/
theorem GaugeEquivalent.isMonopole_iff (hE : finrank ℝ E = 3)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {c c' : Configuration he}
    (h : GaugeEquivalent he u c c') : IsMonopole he u η c ↔ IsMonopole he u η c' := by
  obtain ⟨δ, hδ, hu, him'⟩ := h.symm
  obtain ⟨γ, hγ, -, him⟩ := h
  exact ⟨him.isMonopole hE hu hγ, him'.isMonopole hE hu hδ⟩

/-- A configuration gauge equivalent to an irreducible one is irreducible: the gauge group is
commutative. -/
theorem GaugeEquivalent.isIrreducible (hE : finrank ℝ E = 3) {c c' : Configuration he}
    (h : GaugeEquivalent he u c c') (hc : IsIrreducible he u c) : IsIrreducible he u c' := by
  obtain ⟨γ, hγ, hu, him⟩ := h
  refine ⟨inferInstance, hu, fun δ hδc => ?_⟩
  obtain ⟨hδ, -, hδim⟩ := hδc
  have h1 := (him.mul hu.2 hγ hδ hδim).mul hu.2 (hγ.mul hE hδ) hγ.star_mem
    (him.conj_of_ae_norm_eq_one hu.2 hγ.2)
  filter_upwards [hc.2.2 _ ⟨(hγ.mul hE hδ).mul hE hγ.star_mem, hu, h1⟩, hγ.2] with x hx hn
  rw [mul_assoc, mul_comm (δ x), ← mul_assoc, Complex.mul_conj', hn] at hx
  simpa using hx

/-- Gauge equivalent configurations are irreducible together. -/
theorem GaugeEquivalent.isIrreducible_iff (hE : finrank ℝ E = 3) {c c' : Configuration he}
    (h : GaugeEquivalent he u c c') : IsIrreducible he u c ↔ IsIrreducible he u c' :=
  ⟨h.isIrreducible hE, h.symm.isIrreducible hE⟩

/-- **Representatives of the moduli space.**  If finitely many configurations meet every gauge
orbit of monopoles, some finite set of monopoles contains exactly one configuration gauge
equivalent to each monopole. -/
theorem exists_representatives (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (h : ∃ R : Finset (Configuration he), ∀ c : Configuration he, IsMonopole he u η c →
      ∃ r ∈ R, GaugeEquivalent he u c r) :
    ∃ R : Finset (Configuration he), (∀ r ∈ R, IsMonopole he u η r) ∧
      ∀ c : Configuration he, IsMonopole he u η c → ∃! r, r ∈ R ∧ GaugeEquivalent he u c r := by
  classical
  obtain ⟨R, hR⟩ := h
  let s : Setoid (Configuration he) :=
    ⟨GaugeEquivalent he u, ⟨fun c => gaugeEquivalent_refl_of_compactSpace hu c, GaugeEquivalent.symm,
      GaugeEquivalent.trans hE⟩⟩
  set out : Configuration he → Configuration he := fun c => (Quotient.mk s c).out
  have hout : ∀ c, GaugeEquivalent he u c (out c) := fun c =>
    GaugeEquivalent.symm (Quotient.exact (Quotient.out_eq (Quotient.mk s c)))
  refine ⟨(R.image out).filter fun r => IsMonopole he u η r, fun r hr => (Finset.mem_filter.1 hr).2,
    fun c hc => ?_⟩
  obtain ⟨r, hr, hcr⟩ := hR c hc
  have hco : GaugeEquivalent he u c (out r) := hcr.trans hE (hout r)
  refine ⟨out r, ⟨Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hr,
    (hco.isMonopole_iff hE).1 hc⟩, hco⟩, ?_⟩
  rintro r' ⟨hr', hcr'⟩
  obtain ⟨r₀, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hr').1
  refine congrArg Quotient.out (Quotient.sound (s := s) ?_)
  exact ((hout r₀).trans hE hcr'.symm).trans hE (hcr)

/-- A suitable perturbation has a finite set of representatives of its moduli space. -/
theorem IsSuitable.exists_representatives (hE : finrank ℝ E = 3) {k : ℕ}
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (h : IsSuitable he u k η) :
    ∃ R : Finset (Configuration he), (∀ r ∈ R, IsMonopole he u η r) ∧
      ∀ c : Configuration he, IsMonopole he u η c → ∃! r, r ∈ R ∧ GaugeEquivalent he u c r :=
  SeibergWitten.exists_representatives hE ⟨h.2.2.2.1, h.2.2.2.2⟩ h.2.2.1

omit [T2Space M] [CompactSpace M] in
/-- **Two sets of representatives have the same sum** of a function that is constant on the gauge
orbits of monopoles. -/
theorem sum_eq_sum_of_representatives {A : Type*} [AddCommMonoid A]
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (f : Configuration he → A)
    (hf : ∀ c c', IsMonopole he u η c → IsMonopole he u η c' → GaugeEquivalent he u c c' →
      f c = f c') {R S : Finset (Configuration he)} (hR : ∀ r ∈ R, IsMonopole he u η r)
    (hRu : ∀ c : Configuration he, IsMonopole he u η c →
      ∃! r, r ∈ R ∧ GaugeEquivalent he u c r)
    (hS : ∀ r ∈ S, IsMonopole he u η r)
    (hSu : ∀ c : Configuration he, IsMonopole he u η c →
      ∃! r, r ∈ S ∧ GaugeEquivalent he u c r) : ∑ r ∈ R, f r = ∑ r ∈ S, f r := by
  choose p hp hpu using fun r hr => hSu r (hR r hr)
  choose q hq hqu using fun s hs => hRu s (hS s hs)
  refine Finset.sum_bij' p q (fun r hr => (hp r hr).1) (fun s hs => (hq s hs).1) ?_ ?_ ?_
  · intro r hr
    exact (hqu _ (hp r hr).1 r ⟨hr, (hp r hr).2.symm⟩).symm
  · intro s hs
    exact (hpu _ (hq s hs).1 s ⟨hs, (hq s hs).2.symm⟩).symm
  · exact fun r hr => hf r _ (hR r hr) (hS _ (hp r hr).1) (hp r hr).2

omit [T2Space M] [CompactSpace M] in
/-- **The count of a suitable perturbation exists and is unique** when gauge equivalent monopoles
have the same sign: it is the sum of the signs over one set of representatives. -/
theorem isMonopoleCount_iff_eq_sum
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hsign : ∀ c c', IsMonopole he u η c → IsMonopole he u η c' → GaugeEquivalent he u c c' →
      monopoleSign he u c = monopoleSign he u c')
    {R : Finset (Configuration he)} (hR : ∀ r ∈ R, IsMonopole he u η r)
    (hRu : ∀ c : Configuration he, IsMonopole he u η c →
      ∃! r, r ∈ R ∧ GaugeEquivalent he u c r) (n : ℤ) :
    IsMonopoleCount he u η n ↔ n = ∑ r ∈ R, monopoleSign he u r :=
  ⟨fun h => h.2.2 R hR hRu, fun h => ⟨hu, ⟨R, hR, hRu⟩, fun _ hS hSu =>
    h.trans (sum_eq_sum_of_representatives _ hsign hR hRu hS hSu)⟩⟩

end SeibergWitten
