/-
The bands of a band family as embedded annuli, and their core loops.
-/
import Canon.Skein.FramedLink
import Canon.Lemmas.Skein.ComponentCount
import Canon.Lemmas.Topology.AnnulusCore
import Canon.Lemmas.Topology.FinitePieces
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Maps.OpenQuotient
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Bands as embedded annuli

Each band of a band family is the image of the annulus `Circle × [-1, 1]` under an injective
continuous map, obtained by reading the first coordinate of the strip modulo `1`.  The image of
the core circle of the annulus is the core loop of the band.

Two band families sweeping out the same subset of a Hausdorff manifold have the same bands up to
order, and the core loops of equal bands are homotopic as maps of the circle, up to reversal.  So
the core loops of a framed link, defined through a choice of band family, are determined by the
link up to order, free homotopy and orientation.

## Main definitions and results

* `Skein.IsBandFamily.annulus hb i`: the `i`-th band as a map of the annulus.
* `Skein.IsBandFamily.coreLoop hb i`: the core loop `exp (2πis) ↦ b i (s, 0)` of the `i`-th band.
* `Skein.IsBandFamily.exists_equiv_coreLoop_homotopic`: the uniqueness statement above.
* `Skein.IsBandFamily.reindex`, `Skein.bandSet_reindex`: listing the bands in another order gives
  a band family sweeping out the same set.
* `Skein.IsBandFamily.mulSign`, `Skein.bandSet_mulSign`: so does running some bands backwards,
  replacing `b i (s, t)` by `b i (ε i * s, t)` with signs `ε i = ±1`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein

/-- The map of the strip `ℝ × [-1, 1]` onto the annulus `Circle × [-1, 1]` that wraps the first
coordinate around the circle once per unit length: `(s, t) ↦ (exp (2πis), t)`. -/
def stripToAnnulus : C(ℝ × Icc (-1 : ℝ) 1, Circle × Icc (-1 : ℝ) 1) :=
  ⟨fun p => (Circle.exp (2 * Real.pi * p.1), p.2), by fun_prop⟩

@[simp]
theorem stripToAnnulus_apply (p : ℝ × Icc (-1 : ℝ) 1) :
    stripToAnnulus p = (Circle.exp (2 * Real.pi * p.1), p.2) := rfl

/-- The wrapping map of the strip onto the annulus is a quotient map. -/
theorem isQuotientMap_stripToAnnulus : Topology.IsQuotientMap stripToAnnulus := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have h1 : IsOpenQuotientMap (fun s : ℝ => Circle.exp (2 * Real.pi * s)) :=
    Circle.isAddQuotientCoveringMap_exp.isOpenQuotientMap.comp
      (Homeomorph.mulLeft₀ (2 * Real.pi) hpi).isOpenQuotientMap
  exact (h1.prodMap IsOpenQuotientMap.id).isQuotientMap

/-- Two points of the strip have the same image in the annulus exactly when they have the same
second coordinate and first coordinates differing by an integer. -/
theorem stripToAnnulus_eq_iff {p q : ℝ × Icc (-1 : ℝ) 1} :
    stripToAnnulus p = stripToAnnulus q ↔ p.2 = q.2 ∧ ∃ k : ℤ, p.1 = q.1 + k := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  simp only [stripToAnnulus_apply, Prod.mk.injEq, Circle.exp_eq_exp]
  constructor
  · rintro ⟨⟨m, hm⟩, h2⟩
    refine ⟨h2, m, ?_⟩
    have : 2 * Real.pi * p.1 = 2 * Real.pi * (q.1 + m) := by linarith
    exact mul_left_cancel₀ hpi this
  · rintro ⟨h2, k, hk⟩
    exact ⟨⟨k, by rw [hk]; ring⟩, h2⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ} {b : Fin n → ℝ × ℝ → M}

namespace IsBandFamily

/-- The `i`-th map of a band family, restricted to the strip `ℝ × [-1, 1]`. -/
def stripMap (hb : IsBandFamily I b) (i : Fin n) : C(ℝ × Icc (-1 : ℝ) 1, M) :=
  ⟨fun p => b i (p.1, p.2), (hb.continuous i).comp (by fun_prop)⟩

@[simp]
theorem stripMap_apply (hb : IsBandFamily I b) (i : Fin n) (p : ℝ × Icc (-1 : ℝ) 1) :
    hb.stripMap i p = b i (p.1, p.2) := rfl

/-- A map of a band family takes the same value at points of the strip with the same image in
the annulus. -/
theorem factorsThrough_stripMap (hb : IsBandFamily I b) (i : Fin n) :
    Function.FactorsThrough (hb.stripMap i) stripToAnnulus := by
  intro p q hpq
  obtain ⟨h2, k, hk⟩ := stripToAnnulus_eq_iff.1 hpq
  simp only [stripMap_apply]
  rw [hk, h2]
  exact hb.apply_add_int i q.1 q.2 k

/-- The `i`-th band of a band family as a continuous map of the annulus `Circle × [-1, 1]`: the
point `(exp (2πis), t)` is sent to `b i (s, t)`. -/
def annulus (hb : IsBandFamily I b) (i : Fin n) : C(Circle × Icc (-1 : ℝ) 1, M) :=
  isQuotientMap_stripToAnnulus.lift (hb.stripMap i) (hb.factorsThrough_stripMap i)

theorem annulus_stripToAnnulus (hb : IsBandFamily I b) (i : Fin n) (p : ℝ × Icc (-1 : ℝ) 1) :
    hb.annulus i (stripToAnnulus p) = b i (p.1, p.2) :=
  congrArg (fun f : C(ℝ × Icc (-1 : ℝ) 1, M) => f p)
    (isQuotientMap_stripToAnnulus.lift_comp (hb.stripMap i) (hb.factorsThrough_stripMap i))

/-- The annulus map of a band sends `(exp (2πis), t)` to `b i (s, t)`. -/
theorem annulus_exp (hb : IsBandFamily I b) (i : Fin n) (s : ℝ) (t : Icc (-1 : ℝ) 1) :
    hb.annulus i (Circle.exp (2 * Real.pi * s), t) = b i (s, t) :=
  hb.annulus_stripToAnnulus i (s, t)

/-- The annulus map of a band is injective: a band is an embedded annulus. -/
theorem annulus_injective (hb : IsBandFamily I b) (i : Fin n) :
    Function.Injective (hb.annulus i) := by
  intro x y hxy
  obtain ⟨p, rfl⟩ := isQuotientMap_stripToAnnulus.surjective x
  obtain ⟨q, rfl⟩ := isQuotientMap_stripToAnnulus.surjective y
  rw [annulus_stripToAnnulus, annulus_stripToAnnulus] at hxy
  obtain ⟨-, h2, k, hk⟩ := hb.2.2.2.1 i i p.1 p.2 q.1 q.2 (abs_le.2 p.2.2) (abs_le.2 q.2.2) hxy
  exact stripToAnnulus_eq_iff.2 ⟨Subtype.ext h2, -k, by rw [hk]; push_cast; ring⟩

/-- The image of the annulus map of a band is the band. -/
theorem range_annulus (hb : IsBandFamily I b) (i : Fin n) :
    Set.range (hb.annulus i) = band b i := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨p, rfl⟩ := isQuotientMap_stripToAnnulus.surjective y
    rw [annulus_stripToAnnulus]
    exact ⟨(p.1, p.2), ⟨mem_univ _, p.2.2⟩, rfl⟩
  · rintro ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
    exact ⟨stripToAnnulus (s, ⟨t, ht⟩), hb.annulus_stripToAnnulus i (s, ⟨t, ht⟩)⟩

/-- The core loop of the `i`-th band of a band family: the closed curve
`exp (2πis) ↦ b i (s, 0)`, the centre line of the band run once. -/
def coreLoop (hb : IsBandFamily I b) (i : Fin n) : C(Circle, M) :=
  (hb.annulus i).comp AnnulusCore.core

/-- The core loop of a band sends `exp (2πis)` to `b i (s, 0)`. -/
theorem coreLoop_exp (hb : IsBandFamily I b) (i : Fin n) (s : ℝ) :
    hb.coreLoop i (Circle.exp (2 * Real.pi * s)) = b i (s, 0) :=
  hb.annulus_exp i s ⟨0, by norm_num⟩

/-- Every point of the circle is `exp (2πis)` for some real `s`. -/
theorem _root_.Circle.exists_exp_two_pi_mul (z : Circle) :
    ∃ s : ℝ, Circle.exp (2 * Real.pi * s) = z := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  exact ⟨θ / (2 * Real.pi), by rw [mul_div_cancel₀ _ hpi]⟩

/-- A loop that sends `exp (2πis)` to `b i (s, 0)` is the core loop of the `i`-th band. -/
theorem eq_coreLoop (hb : IsBandFamily I b) (i : Fin n) {c : C(Circle, M)}
    (hc : ∀ s, c (Circle.exp (2 * Real.pi * s)) = b i (s, 0)) : c = hb.coreLoop i := by
  ext1 z
  obtain ⟨s, rfl⟩ := Circle.exists_exp_two_pi_mul z
  rw [hc, coreLoop_exp]

/-- The core loop of a band is injective. -/
theorem coreLoop_injective (hb : IsBandFamily I b) (i : Fin n) :
    Function.Injective (hb.coreLoop i) := by
  intro z w h
  have := hb.annulus_injective i h
  exact congrArg Prod.fst this

/-- The core loop of a band lies in the band. -/
theorem range_coreLoop_subset (hb : IsBandFamily I b) (i : Fin n) :
    Set.range (hb.coreLoop i) ⊆ band b i := by
  rw [← hb.range_annulus i]
  rintro x ⟨z, rfl⟩
  exact ⟨AnnulusCore.core z, rfl⟩

/-- **Core loops are determined by the set swept out.**  If two band families sweep out the same
subset of a Hausdorff manifold, then they have the same number of bands, and there is a bijection
between the bands such that each core loop of the first family is homotopic, as a map of the
circle, to the corresponding core loop of the second family or to that loop run backwards. -/
theorem exists_equiv_coreLoop_homotopic [T2Space M] {n' : ℕ} {b' : Fin n' → ℝ × ℝ → M}
    (hb : IsBandFamily I b) (hb' : IsBandFamily I b') (h : bandSet b = bandSet b') :
    ∃ e : Fin n ≃ Fin n', ∀ i, (hb.coreLoop i).Homotopic (hb'.coreLoop (e i)) ∨
      (hb.coreLoop i).Homotopic ((hb'.coreLoop (e i)).comp Circle.invMap) := by
  rw [bandSet_eq_iUnion, bandSet_eq_iUnion] at h
  obtain ⟨e, he⟩ := FinitePieces.exists_equiv hb.isConnected_band
    (fun i => (hb.isCompact_band i).isClosed) hb.pairwise_disjoint_band hb'.isConnected_band
    (fun i => (hb'.isCompact_band i).isClosed) hb'.pairwise_disjoint_band h
  refine ⟨e, fun i => ?_⟩
  exact AnnulusCore.homotopic_or_homotopic_inv (hb.annulus i) (hb'.annulus (e i))
    (hb.annulus_injective i) (hb'.annulus_injective (e i))
    (by rw [hb.range_annulus, hb'.range_annulus, he i])

end IsBandFamily

/-- A subfamily of a band family, listed in any order, is a band family. -/
theorem IsBandFamily.reindex {n' : ℕ} (hb : IsBandFamily I b) {σ : Fin n' → Fin n}
    (hσ : Function.Injective σ) : IsBandFamily I fun j => b (σ j) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hb
  refine ⟨fun j => h1 (σ j), fun j => h2 (σ j), fun j => h3 (σ j), fun j j' s t s' t' ht ht' h => ?_,
    fun j => h5 (σ j)⟩
  obtain ⟨hj, hr⟩ := h4 (σ j) (σ j') s t s' t' ht ht' h
  exact ⟨hσ hj, hr⟩

omit [TopologicalSpace M] in
/-- Listing the bands in another order does not change the set swept out. -/
theorem bandSet_reindex {n' : ℕ} (b : Fin n → ℝ × ℝ → M) (σ : Fin n' ≃ Fin n) :
    bandSet (fun j => b (σ j)) = bandSet b := by
  ext x
  simp only [bandSet, mem_ofPred_eq]
  constructor
  · rintro ⟨j, s, t, ht, rfl⟩
    exact ⟨σ j, s, t, ht, rfl⟩
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨σ.symm i, s, t, ht, by simp⟩

/-- The linear map `(s, t) ↦ (ε * s, t)` of the plane. -/
noncomputable def signMap (ε : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ε • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

@[simp]
theorem signMap_apply (ε : ℝ) (p : ℝ × ℝ) : signMap ε p = (ε * p.1, p.2) := by
  simp [signMap]

theorem signMap_injective {ε : ℝ} (hε : ε ≠ 0) : Function.Injective (signMap ε) := by
  intro p q h
  simp only [signMap_apply, Prod.mk.injEq] at h
  exact Prod.ext (mul_left_cancel₀ hε h.1) h.2

/-- Running some of the bands of a band family backwards gives a band family: the map
`b i (s, t)` is replaced by `b i (ε i * s, t)` with `ε i = ±1`. -/
theorem IsBandFamily.mulSign (hb : IsBandFamily I b) {ε : Fin n → ℝ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) : IsBandFamily I fun i p => b i (ε i * p.1, p.2) := by
  have hε0 : ∀ i, ε i ≠ 0 := fun i => by rcases hε i with h | h <;> rw [h] <;> norm_num
  have hcomp : ∀ i, (fun p : ℝ × ℝ => b i (ε i * p.1, p.2)) = b i ∘ signMap (ε i) := fun i => by
    funext p
    simp
  refine ⟨fun i => ?_, fun i s t => ?_, fun i s t ht => ?_, fun i j s t s' t' ht ht' h => ?_,
    fun i s t ht => hb.2.2.2.2 i _ t ht⟩
  · beta_reduce
    rw [hcomp i]
    exact (hb.1 i).comp (signMap (ε i)).contMDiff
  · rcases hε i with h | h
    · simp only [h, one_mul]
      exact hb.2.1 i s t
    · have := hb.apply_add_int i (-1 * s) t (-1)
      simp only [h]
      rw [← this]
      push_cast
      ring_nf
  · beta_reduce
    rw [hcomp i, mfderiv_comp (s, t) ((hb.1 i).mdifferentiableAt (by simp))
      (signMap (ε i)).mdifferentiableAt, ContinuousLinearMap.mfderiv_eq]
    have h1 := hb.2.2.1 i (ε i * s) t ht
    have h2 : signMap (ε i) (s, t) = (ε i * s, t) := by simp
    rw [h2]
    exact h1.comp (signMap_injective (hε0 i))
  · obtain ⟨hij, htt, k, hk⟩ := hb.2.2.2.1 i j (ε i * s) t (ε j * s') t' ht ht' h
    subst hij
    refine ⟨rfl, htt, ?_⟩
    rcases hε i with h | h
    · exact ⟨k, by rw [h] at hk; linarith⟩
    · exact ⟨-k, by rw [h] at hk; push_cast; linarith⟩

omit [TopologicalSpace M] in
/-- Running some of the bands backwards does not change the set swept out. -/
theorem bandSet_mulSign (b : Fin n → ℝ × ℝ → M) {ε : Fin n → ℝ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    bandSet (fun i p => b i (ε i * p.1, p.2)) = bandSet b := by
  ext x
  simp only [bandSet, mem_ofPred_eq]
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨i, ε i * s, t, ht, rfl⟩
  · rintro ⟨i, s, t, ht, rfl⟩
    refine ⟨i, ε i * s, t, ht, ?_⟩
    have : ε i * (ε i * s) = s := by
      rcases hε i with h | h <;> rw [h] <;> ring
    simp [this]

end Skein
