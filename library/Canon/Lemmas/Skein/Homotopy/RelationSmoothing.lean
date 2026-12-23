/-
The skein relation at a crossing of two components of a link, with the core classes of the
three links.
-/
import Canon.Lemmas.Skein.Homotopy.CoreClass
import Canon.Lemmas.Skein.Homotopy.RelationClasses

/-!
# The skein relation at a crossing of two components, with core classes

Let a system of core curves of an oriented three-manifold be standard at a crossing in a chart
`φ`.  The skein relation at the crossing (`Skein.Homotopy.IsCrossing.exists_smoothings`) is
stated for bands; here it is restated for closed curves: there are a framed link `L` whose
core curves are the given curves and two framed links `L₀`, `L₁` with
`[L] = A [L₀] + A⁻¹ [L₁]`, whose core curves are the given curves outside the image of the
standard ball and the arcs of the two smoothings inside.  When the two strands of the crossing
lie on two different curves, this is combined with the computation of the classes of the cores
of the smoothings (`Skein.Homotopy.IsCrossingCores.hasCoreClasses_smoothings`): if the two
curves through the crossing, based at the centre of the chart, represent `g` and `g'`, and the
other curves represent the elements of a multiset `s`, then the three links have the core
classes `g, g', s`, then `g g', s` and `g g'⁻¹, s`.

## Main results

* `Skein.Homotopy.iUnion_range_coreLoop`: the points of the core loops of a family of bands.
* `Skein.Homotopy.IsCrossing.exists_hasCores_smoothings`: the skein relation at a standard
  crossing of cores, for framed links with prescribed core curves.
* `Skein.Homotopy.IsCrossing.exists_hasCoreClasses_smoothings`: the skein relation at a
  crossing of two components, for framed links with prescribed core classes.
* `Skein.Homotopy.IsCrossing.exists_hasCoreClasses_smoothings_neg_one`: the same at `A = -1`,
  in the form `[L] = -[L₀] - [L₁]`.
-/

open scoped Manifold ContDiff

open Set Function

noncomputable section

namespace Skein.Homotopy

open KauffmanSphere (E3 smoothingArcs)
open FundamentalGroup Path.Homotopic.Quotient Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The points of the core loops of a family of bands are the points of the centre lines of the
bands. -/
theorem iUnion_range_coreLoop {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) :
    ⋃ i, range (hb.coreLoop i) = {x | ∃ i s, b i (s, 0) = x} := by
  ext x
  simp only [mem_iUnion, mem_range, mem_ofPred_eq]
  constructor
  · rintro ⟨i, z, rfl⟩
    obtain ⟨s, rfl⟩ := Circle.exists_exp_two_pi_mul z
    exact ⟨i, s, (hb.coreLoop_exp i s).symm⟩
  · rintro ⟨i, s, rfl⟩
    exact ⟨i, Circle.exp (2 * Real.pi * s), hb.coreLoop_exp i s⟩

variable [IsManifold I ∞ M]

/-- **The skein relation at a standard crossing, for closed core curves.**  Let the curves `κ j`
form a core system of an oriented three-manifold which is standard at a crossing in the chart
`φ`, and let `d j` be the closed curves with `d j (exp (2πis)) = κ j s`.  There are a framed
link `L` with the core curves `d` and two framed links `L₀`, `L₁` with
`[L] = A [L₀] + A⁻¹ [L₁]` in the skein module, such that the points of the core curves of `L₀`
are the points of the curves `κ j` outside the image of the standard ball together with the
image of the arcs of the `0`-smoothing in the ball, and the points of the core curves of `L₁`
are the same points outside together with the image of the arcs of the `∞`-smoothing. -/
theorem IsCrossing.exists_hasCores_smoothings [T2Space M] {o : Manifold.Orientation I M}
    (hE : Module.finrank ℝ E = 3) (R : Type*) [CommRing R] (A : Rˣ) {n : ℕ}
    {κ : Fin n → C(ℝ, M)} (hκ : IsCoreSystem I fun j => κ j) {φ : C(E3, M)}
    (hφs : ContMDiff 𝓘(ℝ, E3) I ∞ φ) (hφi : Injective φ)
    (hφo : (Manifold.Orientation.euclidean 3).Preserves o φ) {i₁ i₂ : Fin n} {t₁ c₁ t₂ c₂ : ℝ}
    (hst : IsCrossing (fun j => κ j) φ i₁ i₂ t₁ c₁ t₂ c₂) {d : Fin n → C(Circle, M)}
    (hd : ∀ j s, d j (Circle.exp (2 * Real.pi * s)) = κ j s) :
    ∃ (L L₀ L₁ : FramedLink I M) (m₀ m₁ : ℕ) (a : Fin m₀ → C(Circle, M))
      (b : Fin m₁ → C(Circle, M)), L.HasCores d ∧ L₀.HasCores a ∧
      (⋃ i, range (a i) =
        ((⋃ j, range (κ j)) \ φ '' standardBall) ∪ φ '' (smoothingArcs 1 ∩ standardBall)) ∧
      L₁.HasCores b ∧
      (⋃ i, range (b i) =
        ((⋃ j, range (κ j)) \ φ '' standardBall) ∪ φ '' (smoothingArcs (-1) ∩ standardBall)) ∧
      SkeinModule.mk o R A L = (A : R) • SkeinModule.mk o R A L₀ +
        ((A⁻¹ : Rˣ) : R) • SkeinModule.mk o R A L₁ := by
  obtain ⟨L, bL, hbL, hLset, hbc⟩ := exists_isFraming hE hκ
  obtain ⟨n₀, b₀, n₁, b₁, L₀, L₁, hb₀, hb₁, hL₀, hL₁, hcore₀, hcore₁, hrel⟩ :=
    hst.exists_smoothings hφs hφi hφo R A hbL hbc hLset
  have hκr : ∀ x, x ∈ ⋃ j, range (κ j) ↔ ∃ i s, κ i s = x := fun x => by
    simp only [mem_iUnion, mem_range]
  refine ⟨L, L₀, L₁, n₀, n₁, fun i => hb₀.coreLoop i, fun i => hb₁.coreLoop i,
    ⟨bL, hbL, hLset, fun i s => (hd i s).trans (hbc i s).symm⟩,
    FramedLink.hasCores_coreLoop hb₀ hL₀, ?_, FramedLink.hasCores_coreLoop hb₁ hL₁, ?_, hrel⟩
  · rw [iUnion_range_coreLoop hb₀, ← KauffmanSphere.zeroArcs_eq_smoothingArcs]
    ext x
    rw [mem_ofPred_eq, hcore₀ x, mem_union, mem_sdiff, hκr]
  · rw [iUnion_range_coreLoop hb₁, ← KauffmanSphere.inftyArcs_eq_smoothingArcs]
    ext x
    rw [mem_ofPred_eq, hcore₁ x, mem_union, mem_sdiff, hκr]

/-- **The skein relation at a crossing of two components, with core classes.**  Let the curves
`κ j` form a core system of a connected oriented three-manifold which is standard at a crossing
in the chart `φ`, the two strands lying on two different curves run through with positive
speeds.  Let the closed curves `d j` with `d j (exp (2πis)) = κ j s` be represented by elements
of the fundamental group at `x` which, counted with multiplicity, are `g`, `g'` and the elements
of a multiset `s`, where `g` and `g'` are the classes, carried to `x` along a path `p`, of the
closed paths which run from the centre of the chart to the middle of the upper, respectively of
the lower strand, once around the curve through this strand, and back.  Then there are framed
links `L`, `L₀`, `L₁` with the core classes `g, g', s`, then `g * g', s` and `g * g'⁻¹, s`,
and with `[L] = A [L₀] + A⁻¹ [L₁]` in the skein module. -/
theorem IsCrossing.exists_hasCoreClasses_smoothings [T2Space M] [PathConnectedSpace M]
    {o : Manifold.Orientation I M} (hE : Module.finrank ℝ E = 3) (R : Type*) [CommRing R]
    (A : Rˣ) {n : ℕ} {κ : Fin n → C(ℝ, M)} (hκ : IsCoreSystem I fun j => κ j) {φ : C(E3, M)}
    (hφs : ContMDiff 𝓘(ℝ, E3) I ∞ φ) (hφi : Injective φ)
    (hφo : (Manifold.Orientation.euclidean 3).Preserves o φ) {i₁ i₂ : Fin n} {t₁ c₁ t₂ c₂ : ℝ}
    (hst : IsCrossing (fun j => κ j) φ i₁ i₂ t₁ c₁ t₂ c₂)
    (h : IsCrossingCores κ φ i₁ i₂ t₁ c₁ t₂ c₂) (hne : i₁ ≠ i₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {d : Fin n → C(Circle, M)} (hd : ∀ j s, d j (Circle.exp (2 * Real.pi * s)) = κ j s) {x : M}
    {δ : Fin n → FundamentalGroup M x} (hδ : ∀ j, RepresentsLoop (δ j) (d j))
    (p : Path (φ 0) x) {g g' : FundamentalGroup M x} {s : Multiset (FundamentalGroup M x)}
    (hs : Finset.univ.val.map δ = g ::ₘ g' ::ₘ s)
    (hg : g = fundamentalGroupMulEquivOfPath p (fromPath h.overTurn))
    (hg' : g' = fundamentalGroupMulEquivOfPath p (fromPath h.underTurn)) :
    ∃ L L₀ L₁ : FramedLink I M, L.HasCoreClasses x (g ::ₘ g' ::ₘ s) ∧
      L₀.HasCoreClasses x ((g * g') ::ₘ s) ∧ L₁.HasCoreClasses x ((g * g'⁻¹) ::ₘ s) ∧
      SkeinModule.mk o R A L = (A : R) • SkeinModule.mk o R A L₀ +
        ((A⁻¹ : Rˣ) : R) • SkeinModule.mk o R A L₁ := by
  obtain ⟨L, L₀, L₁, m₀, m₁, a, b, hL, ha, haV, hb, hbV, hrel⟩ :=
    hst.exists_hasCores_smoothings hE R A hκ hφs hφi hφo hd
  obtain ⟨h₀, h₁⟩ := h.hasCoreClasses_smoothings hne hc₁ hc₂ hd hδ p hs hg hg' ha haV hb hbV
  exact ⟨L, L₀, L₁, hs ▸ hL.hasCoreClasses hδ, h₀, h₁, hrel⟩

/-- **The relation `[g] [g'] = -[g g'] - [g g'⁻¹]` at `A = -1`, at a crossing of two
components.**  In the situation of `Skein.Homotopy.IsCrossing.exists_hasCoreClasses_smoothings`,
at `A = -1`: there are framed links `L`, `L₀`, `L₁` with the core classes `g, g', s`, then
`g * g', s` and `g * g'⁻¹, s`, whose classes in the skein module at `A = -1` satisfy
`[L] = -[L₀] - [L₁]`. -/
theorem IsCrossing.exists_hasCoreClasses_smoothings_neg_one [T2Space M] [PathConnectedSpace M]
    {o : Manifold.Orientation I M} (hE : Module.finrank ℝ E = 3) (R : Type*) [CommRing R]
    {n : ℕ} {κ : Fin n → C(ℝ, M)} (hκ : IsCoreSystem I fun j => κ j) {φ : C(E3, M)}
    (hφs : ContMDiff 𝓘(ℝ, E3) I ∞ φ) (hφi : Injective φ)
    (hφo : (Manifold.Orientation.euclidean 3).Preserves o φ) {i₁ i₂ : Fin n} {t₁ c₁ t₂ c₂ : ℝ}
    (hst : IsCrossing (fun j => κ j) φ i₁ i₂ t₁ c₁ t₂ c₂)
    (h : IsCrossingCores κ φ i₁ i₂ t₁ c₁ t₂ c₂) (hne : i₁ ≠ i₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {d : Fin n → C(Circle, M)} (hd : ∀ j s, d j (Circle.exp (2 * Real.pi * s)) = κ j s) {x : M}
    {δ : Fin n → FundamentalGroup M x} (hδ : ∀ j, RepresentsLoop (δ j) (d j))
    (p : Path (φ 0) x) {g g' : FundamentalGroup M x} {s : Multiset (FundamentalGroup M x)}
    (hs : Finset.univ.val.map δ = g ::ₘ g' ::ₘ s)
    (hg : g = fundamentalGroupMulEquivOfPath p (fromPath h.overTurn))
    (hg' : g' = fundamentalGroupMulEquivOfPath p (fromPath h.underTurn)) :
    ∃ L L₀ L₁ : FramedLink I M, L.HasCoreClasses x (g ::ₘ g' ::ₘ s) ∧
      L₀.HasCoreClasses x ((g * g') ::ₘ s) ∧ L₁.HasCoreClasses x ((g * g'⁻¹) ::ₘ s) ∧
      SkeinModule.mk o R (-1) L = -SkeinModule.mk o R (-1) L₀ - SkeinModule.mk o R (-1) L₁ := by
  obtain ⟨L, L₀, L₁, hL, hL₀, hL₁, hrel⟩ := hst.exists_hasCoreClasses_smoothings hE R (-1) hκ
    hφs hφi hφo h hne hc₁ hc₂ hd hδ p hs hg hg'
  refine ⟨L, L₀, L₁, hL, hL₀, hL₁, ?_⟩
  rw [hrel, inv_neg_one, Units.val_neg, Units.val_one, neg_smul, one_smul, neg_smul, one_smul,
    sub_eq_add_neg]

end Skein.Homotopy
