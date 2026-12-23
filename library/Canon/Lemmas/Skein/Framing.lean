/-
The total framing and the total linking modulo 4 of a framed link in Euclidean 3-space.
-/
import Canon.Lemmas.Skein.EdgeLinking

/-!
# The total framing of a framed link in `ℝ³`

The two edges of a band of a framed link in Euclidean 3-space, run in the same direction, have a
linking number: the *framing* of the band, the number of full twists of the band.  It is computed
by the Gauss linking integral of the two edges.

* `Skein.framingIntegral b`: the sum over the bands of the family `b` of the Gauss linking
  integrals of the two edges of the band.
* `Skein.totalLinkingIntegral b`: the sum over all pairs of bands of the Gauss linking integrals
  of the edge `t = 1` of the first and the edge `t = -1` of the second.
* `Skein.FramedLink.framing L`: the total framing of a framed link, an integer; it does not depend
  on the family of bands sweeping out the link (`Skein.FramedLink.framingIntegral_eq`) and is an
  isotopy invariant (`Skein.FramedLink.IsotopicB.framing_eq`).
* `Skein.FramedLink.selfLinking L`: the total linking number of the link with its parallel copy
  modulo `4`, the sum of the framings and of twice the linking numbers of the pairs of
  components, which does not depend on orientations of the components modulo `4`; an isotopy
  invariant (`Skein.FramedLink.IsotopicB.selfLinking_eq`).
-/

open Set Topology

open scoped Manifold ContDiff

noncomputable section

namespace Skein

open Knot (coords3 coords3_injective coords3_apply)

open GaussLinking

variable {n n' : ℕ} {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
  {b' : Fin n' → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The framing integral of a family of bands in Euclidean 3-space: the sum over the bands of the
Gauss linking integrals of the two edges `s ↦ b i (s, 1)` and `s ↦ b i (s, -1)` of the band. -/
def framingIntegral (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i, gaussLinking 1 (edgeCurve b i 1) (edgeCurve b i (-1))

/-- The total linking integral of a family of bands in Euclidean 3-space: the sum over all pairs
of bands of the Gauss linking integrals of the edge `s ↦ b i (s, 1)` of the first band and the
edge `s ↦ b j (s, -1)` of the second. -/
def totalLinkingIntegral (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i, ∑ j, gaussLinking 1 (edgeCurve b i 1) (edgeCurve b j (-1))

namespace IsBandFamily

/-- The union of the annuli of a family of bands is the set swept out by the family. -/
theorem iUnion_range_annulus (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b) :
    ⋃ k, range (hb.annulus k) = bandSet b := by
  rw [bandSet_eq_iUnion]
  exact iUnion_congr fun k => hb.range_annulus k

/-- Two families of bands in Euclidean 3-space sweeping out the same set have the same number of
bands. -/
theorem card_eq_of_bandSet_eq (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b)
    (hb' : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b') (h : bandSet b' = bandSet b) :
    n' = n := by
  have h1 := hb'.isEdgePresentation.card_eq hb (hb'.iUnion_range_annulus.trans h)
  rwa [Fintype.card_fin] at h1

/-- **The framing integral depends only on the set swept out.**  Two families of bands in
Euclidean 3-space sweeping out the same set have the same framing integral. -/
theorem framingIntegral_eq_of_bandSet_eq (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b)
    (hb' : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b') (h : bandSet b' = bandSet b) :
    framingIntegral b' = framingIntegral b :=
  hb'.isEdgePresentation.sum_gaussLinking_eq hb (hb'.iUnion_range_annulus.trans h)

/-- **The total linking integral modulo `16π` depends only on the set swept out.**  The total
linking integrals of two families of bands in Euclidean 3-space sweeping out the same set differ
by an integer multiple of `16π`. -/
theorem exists_int_totalLinkingIntegral_eq_of_bandSet_eq
    (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b)
    (hb' : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b') (h : bandSet b' = bandSet b) :
    ∃ z : ℤ, totalLinkingIntegral b' = totalLinkingIntegral b + 16 * Real.pi * z :=
  hb'.isEdgePresentation.exists_int_sum_gaussLinking_eq hb (hb'.iUnion_range_annulus.trans h)

/-- The Gauss linking integral of the edge `t = 1` of a band and the edge `t = -1` of a band of
the same family is an integer multiple of `4π`. -/
theorem exists_int_gaussLinking_edgeCurve (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b)
    (i j : Fin n) :
    ∃ z : ℤ, gaussLinking 1 (edgeCurve b i 1) (edgeCurve b j (-1)) = 4 * Real.pi * z :=
  exists_int_gaussLinking (hb.contDiff_edgeCurve_apply i 1 ENat.LEInfty.out)
    (hb.contDiff_edgeCurve_apply j (-1) ENat.LEInfty.out)
    (fun s => hb.edgeCurve_add_one i 1 s) (fun s => hb.edgeCurve_add_one j (-1) s)
    (fun s t => hb.edgeCurve_ne (by norm_num) (by norm_num) (Or.inr (by norm_num)) s t)

/-- The framing integral of a family of bands is an integer multiple of `4π`. -/
theorem exists_int_framingIntegral (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b) :
    ∃ z : ℤ, framingIntegral b = 4 * Real.pi * z := by
  choose z hz using fun i => hb.exists_int_gaussLinking_edgeCurve i i
  refine ⟨∑ i, z i, ?_⟩
  simp only [framingIntegral, hz]
  push_cast
  rw [Finset.mul_sum]

/-- The total linking integral of a family of bands is an integer multiple of `4π`. -/
theorem exists_int_totalLinkingIntegral (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b) :
    ∃ z : ℤ, totalLinkingIntegral b = 4 * Real.pi * z := by
  choose z hz using fun i j => hb.exists_int_gaussLinking_edgeCurve i j
  refine ⟨∑ i, ∑ j, z i j, ?_⟩
  simp only [totalLinkingIntegral, hz]
  push_cast
  simp only [Finset.mul_sum]

end IsBandFamily

/-- **Linking of edges along an isotopy of bands.**  Along a smooth one-parameter family of
families of bands in Euclidean 3-space, the Gauss linking integral of the edge `t = 1` of the
`i`-th band and the edge `t = -1` of the `j`-th band is the same at the two ends. -/
theorem gaussLinking_edgeCurve_eq_of_family {F : ℝ → Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hF : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      fun p : ℝ × ℝ × ℝ => F p.1 i p.2)
    (hb : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (F u)) (i j : Fin n) :
    gaussLinking 1 (edgeCurve (F 0) i 1) (edgeCurve (F 0) j (-1)) =
      gaussLinking 1 (edgeCurve (F 1) i 1) (edgeCurve (F 1) j (-1)) := by
  set φ : ℝ → ℝ := fun v => (1 + Real.sin v) / 2 with hφ
  have hφc : ContDiff ℝ 2 φ := (contDiff_const.add Real.contDiff_sin).div_const 2
  have hφmem : ∀ v, φ v ∈ Icc (0 : ℝ) 1 := by
    intro v
    have h1 := Real.neg_one_le_sin v
    have h2 := Real.sin_le_one v
    constructor <;> simp only [hφ] <;> linarith
  have hFc : ∀ i, ContDiff ℝ 2 fun p : ℝ × ℝ × ℝ => F p.1 i p.2 := fun i =>
    (contMDiff_iff_contDiff.1 (hF i)).of_le ENat.LEInfty.out
  have hcurve : ∀ (i : Fin n) (t : ℝ),
      ContDiff ℝ 2 fun p : ℝ × ℝ => edgeCurve (F (φ p.1)) i t p.2 := by
    intro i t
    have h1 : ContDiff ℝ 2 fun p : ℝ × ℝ => ((φ p.1, p.2, t) : ℝ × ℝ × ℝ) :=
      (hφc.comp contDiff_fst).prodMk (contDiff_snd.prodMk contDiff_const)
    exact coords3.contDiff.comp ((hFc i).comp h1)
  have key := gaussLinking_eq_of_smooth_family (T := 1)
    (g₁ := fun v s => edgeCurve (F (φ v)) i 1 s) (g₂ := fun v s => edgeCurve (F (φ v)) j (-1) s)
    (hcurve i 1) (hcurve j (-1))
    (fun v s => (hb _ (hφmem v)).edgeCurve_add_one i 1 s)
    (fun v s => (hb _ (hφmem v)).edgeCurve_add_one j (-1) s)
    (fun v s t => (hb _ (hφmem v)).edgeCurve_ne (by norm_num) (by norm_num)
      (Or.inr (by norm_num)) s t)
    (-(Real.pi / 2)) (Real.pi / 2)
  have e1 : φ (-(Real.pi / 2)) = 0 := by simp [hφ]
  have e2 : φ (Real.pi / 2) = 1 := by simp [hφ]
  simpa only [e1, e2] using key

/-- The framing integral is constant along a smooth one-parameter family of families of bands. -/
theorem framingIntegral_eq_of_family {F : ℝ → Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hF : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      fun p : ℝ × ℝ × ℝ => F p.1 i p.2)
    (hb : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (F u)) :
    framingIntegral (F 0) = framingIntegral (F 1) :=
  Finset.sum_congr rfl fun i _ => gaussLinking_edgeCurve_eq_of_family hF hb i i

/-- The total linking integral is constant along a smooth one-parameter family of families of
bands. -/
theorem totalLinkingIntegral_eq_of_family {F : ℝ → Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hF : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      fun p : ℝ × ℝ × ℝ => F p.1 i p.2)
    (hb : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (F u)) :
    totalLinkingIntegral (F 0) = totalLinkingIntegral (F 1) :=
  Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    gaussLinking_edgeCurve_eq_of_family hF hb i j

namespace FramedLink

/-- The framing integrals of all families of bands sweeping out a framed link in Euclidean
3-space are one and the same integer multiple of `4π`. -/
theorem exists_framing (L : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) :
    ∃ z : ℤ, ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)),
      IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b → (L : Set (EuclideanSpace ℝ (Fin 3))) =
        bandSet b → framingIntegral b = 4 * Real.pi * z := by
  obtain ⟨n₀, b₀, hb₀, h₀⟩ := L.exists_bands
  obtain ⟨z, hz⟩ := hb₀.exists_int_framingIntegral
  refine ⟨z, fun n b hb h => ?_⟩
  rw [← hz]
  exact hb₀.framingIntegral_eq_of_bandSet_eq hb (h.symm.trans h₀)

/-- The total framing of a framed link in Euclidean 3-space: the sum over the components of the
linking numbers of the two edges of the band, run in the same direction.  It is the integer `z`
for which the framing integral of every family of bands sweeping out the link is `4πz`. -/
def framing (L : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) : ℤ :=
  L.exists_framing.choose

/-- The framing integral of a family of bands sweeping out a framed link is `4π` times the total
framing of the link. -/
theorem framingIntegral_eq
    (L : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
    (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b)
    (h : (L : Set (EuclideanSpace ℝ (Fin 3))) = bandSet b) :
    framingIntegral b = 4 * Real.pi * L.framing :=
  L.exists_framing.choose_spec n b hb h

/-- The total framing of a framed link is determined by the framing integral of a family of bands
sweeping it out. -/
theorem framing_eq_of_framingIntegral_eq
    (L : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
    (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b)
    (h : (L : Set (EuclideanSpace ℝ (Fin 3))) = bandSet b) {z : ℤ}
    (hz : framingIntegral b = 4 * Real.pi * z) : L.framing = z := by
  have h1 := L.framingIntegral_eq hb h
  rw [hz] at h1
  have hpi : (4 * Real.pi) ≠ 0 := by positivity
  exact_mod_cast (mul_left_cancel₀ hpi h1).symm

/-- Framed links joined by an isotopy of bands have the same total framing. -/
theorem BandIsotopic.framing_eq
    {L L' : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (h : L.BandIsotopic L') : L.framing = L'.framing := by
  obtain ⟨n, F, hF, hb, h0, h1⟩ := h
  have e0 := L.framingIntegral_eq (hb 0 (by simp)) h0
  have e1 := L'.framingIntegral_eq (hb 1 (by simp)) h1
  rw [framingIntegral_eq_of_family hF hb, e1] at e0
  have hpi : (4 * Real.pi) ≠ 0 := by positivity
  exact_mod_cast (mul_left_cancel₀ hpi e0).symm

/-- **The total framing is an isotopy invariant** of framed links in Euclidean 3-space. -/
theorem IsotopicB.framing_eq
    {L L' : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (h : L.IsotopicB L') : L.framing = L'.framing := by
  induction h with
  | rel _ _ h => exact h.framing_eq
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The integers `z` for which the total linking integral of a family of bands sweeping out a
framed link in Euclidean 3-space is `4πz` all have the same residue modulo `4`. -/
theorem exists_selfLinking
    (L : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) :
    ∃ q : ZMod 4, ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)),
      IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b → (L : Set (EuclideanSpace ℝ (Fin 3))) =
        bandSet b → ∀ z : ℤ, totalLinkingIntegral b = 4 * Real.pi * z → (z : ZMod 4) = q := by
  obtain ⟨n₀, b₀, hb₀, h₀⟩ := L.exists_bands
  obtain ⟨z₀, hz₀⟩ := hb₀.exists_int_totalLinkingIntegral
  refine ⟨z₀, fun n b hb h z hz => ?_⟩
  obtain ⟨w, hw⟩ := hb₀.exists_int_totalLinkingIntegral_eq_of_bandSet_eq hb (h.symm.trans h₀)
  rw [hz, hz₀] at hw
  have hpi : (4 * Real.pi) ≠ 0 := by positivity
  have h1 : (4 * Real.pi) * (z : ℝ) = (4 * Real.pi) * ((z₀ + 4 * w : ℤ) : ℝ) := by
    push_cast
    linarith
  have h2 : z = z₀ + 4 * w := by exact_mod_cast mul_left_cancel₀ hpi h1
  rw [h2]
  push_cast
  have h4 : (4 : ZMod 4) = 0 := by decide
  rw [h4, zero_mul, add_zero]

/-- The total self-linking number modulo `4` of a framed link in Euclidean 3-space: the linking
number of the link with its parallel copy (the sum of the framings of the components and of twice
the linking numbers of the pairs of components), which modulo `4` does not depend on the
orientations of the components.  It is the residue of the integers `z` for which the total linking
integral of a family of bands sweeping out the link is `4πz`. -/
def selfLinking (L : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) :
    ZMod 4 :=
  L.exists_selfLinking.choose

/-- The total self-linking number modulo `4` of a framed link is computed by the total linking
integral of any family of bands sweeping it out. -/
theorem selfLinking_eq (L : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
    (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b)
    (h : (L : Set (EuclideanSpace ℝ (Fin 3))) = bandSet b) {z : ℤ}
    (hz : totalLinkingIntegral b = 4 * Real.pi * z) : L.selfLinking = z :=
  (L.exists_selfLinking.choose_spec n b hb h z hz).symm

/-- For a framed link with one component, the total self-linking number modulo `4` is the
framing modulo `4`. -/
theorem selfLinking_eq_framing
    (L : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
    {b : Fin 1 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b)
    (h : (L : Set (EuclideanSpace ℝ (Fin 3))) = bandSet b) : L.selfLinking = L.framing := by
  refine L.selfLinking_eq hb h ?_
  rw [← L.framingIntegral_eq hb h]
  simp [totalLinkingIntegral, framingIntegral]

/-- The empty link has total self-linking number `0`. -/
theorem selfLinking_empty :
    (∅ : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))).selfLinking = 0 := by
  obtain ⟨n, b, hb, h⟩ :=
    (∅ : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))).exists_bands
  have hn : n = 0 := by
    by_contra hn
    have hmem : b ⟨0, Nat.pos_of_ne_zero hn⟩ (0, 0) ∈ bandSet b :=
      ⟨_, 0, 0, by simp, rfl⟩
    rw [← h] at hmem
    exact hmem
  subst hn
  have := selfLinking_eq _ hb h (z := 0) (by simp [totalLinkingIntegral])
  simpa using this

/-- Framed links joined by an isotopy of bands have the same total self-linking number modulo
`4`. -/
theorem BandIsotopic.selfLinking_eq
    {L L' : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (h : L.BandIsotopic L') : L.selfLinking = L'.selfLinking := by
  obtain ⟨n, F, hF, hb, h0, h1⟩ := h
  obtain ⟨z, hz⟩ := (hb 0 (by simp)).exists_int_totalLinkingIntegral
  rw [L.selfLinking_eq (hb 0 (by simp)) h0 hz]
  rw [totalLinkingIntegral_eq_of_family hF hb] at hz
  rw [L'.selfLinking_eq (hb 1 (by simp)) h1 hz]

/-- **The total self-linking number modulo `4` is an isotopy invariant** of framed links in
Euclidean 3-space. -/
theorem IsotopicB.selfLinking_eq
    {L L' : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (h : L.IsotopicB L') : L.selfLinking = L'.selfLinking := by
  induction h with
  | rel _ _ h => exact h.selfLinking_eq
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end FramedLink

end Skein
