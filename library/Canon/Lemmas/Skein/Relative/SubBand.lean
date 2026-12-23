/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Relative.Narrow
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Sub-bands of the rectangles of a relative framed link

A rectangle `a j` of a parametrised relative framed link can be run through crosswise by a
function of both variables: the rectangle `(s, t) ↦ a j (s, ν j (s, t))`, where `ν j` is smooth
on `[0, 1] × [-1, 1]` with values in `[-1, 1]` and increasing in the second variable.  The new
rectangles are sub-bands of the old ones; their ends are sub-arcs of the framed points, run
through by the functions `ν j (0, ·)` and `ν j (1, ·)`, so they parametrise a relative framed
link for every system of framed points which these sub-arcs parametrise.  The narrower bands of
`Skein.IsRelLinkParam.narrow` are the case `ν j (s, t) = w j s * t`.

## Main results

* `Skein.KRel.injective_mfderivWithin_comp_of_within`: the differential within a set of a
  composition with a map of normed spaces which is an immersion within the set is injective.
* `Skein.KRel.hasDerivWithinAt_snd_of_rect`, `Skein.KRel.strictMonoOn_subband`: derivatives in
  the second variable on the rectangle `[0, 1] × [-1, 1]`.
* `Skein.IsRelLinkParam.subband`: sub-bands of the rectangles parametrise a relative framed
  link.
* `Skein.arcSet_subband_subset`, `Skein.arcSet_subband`: the sub-bands sweep out a subset of the
  rectangles, and all of them when every `ν j (s, ·)` fixes `-1` and `1`.
* `Skein.relBandIsotopic_subband`: the sub-bands of an isotopy of bands, for functions `ν`
  depending smoothly on the parameter of the isotopy, form an isotopy of bands.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

namespace KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- The differential within a set `D₁` of a composition `f ∘ ρ`, where `ρ` is a map of normed
spaces which is differentiable within `D₁` at the point, with injective derivative within `D₁`,
and sends `D₁` into a set `D` on which `f` is smooth, is injective where the differential of `f`
within `D` is. -/
theorem injective_mfderivWithin_comp_of_within {f : E₂ → W} {D : Set E₂}
    (hf : ContMDiffOn 𝓘(ℝ, E₂) I ∞ f D) {ρ : E₁ → E₂} {D₁ : Set E₁} (hD₁ : UniqueDiffOn ℝ D₁)
    (hmaps : MapsTo ρ D₁ D) {x : E₁} (hx : x ∈ D₁) (hρ : DifferentiableWithinAt ℝ ρ D₁ x)
    (hρinj : Function.Injective (fderivWithin ℝ ρ D₁ x))
    (hinj : Function.Injective (mfderivWithin 𝓘(ℝ, E₂) I f D (ρ x))) :
    Function.Injective (mfderivWithin 𝓘(ℝ, E₁) I (f ∘ ρ) D₁ x) := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, E₁) D₁ x := (hD₁ x hx).uniqueMDiffWithinAt
  have hg : MDifferentiableWithinAt 𝓘(ℝ, E₂) I f D (ρ x) :=
    (hf (ρ x) (hmaps hx)).mdifferentiableWithinAt (by simp)
  have hfd : MDifferentiableWithinAt 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) ρ D₁ x := hρ.mdifferentiableWithinAt
  have hcomp := mfderivWithin_comp x hg hfd hmaps hu
  rw [mfderivWithin_eq_fderivWithin] at hcomp
  rw [hcomp]
  exact hinj.comp hρinj

/-- The change `(s, t) ↦ (s, ν (s, t))` of the second variable is an immersion within a set
where the derivative of `ν` within the set in the second variable does not vanish. -/
theorem injective_fderivWithin_subband {ν : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)} {q : ℝ × ℝ}
    (hS : UniqueDiffWithinAt ℝ S q) (hν : DifferentiableWithinAt ℝ ν S q)
    (h0 : fderivWithin ℝ ν S q (0, 1) ≠ 0) :
    Function.Injective (fderivWithin ℝ (fun q : ℝ × ℝ => ((q.1, ν q) : ℝ × ℝ)) S q) := by
  have h1 : HasFDerivWithinAt (fun q : ℝ × ℝ => ((q.1, ν q) : ℝ × ℝ))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderivWithin ℝ ν S q)) S q :=
    hasFDerivWithinAt_fst.prodMk hν.hasFDerivWithinAt
  rw [h1.fderivWithin hS]
  intro v v' h
  have e1 : v.1 = v'.1 := (Prod.ext_iff.1 h).1
  have e2 : fderivWithin ℝ ν S q v = fderivWithin ℝ ν S q v' := (Prod.ext_iff.1 h).2
  have hv : ∀ w : ℝ × ℝ, fderivWithin ℝ ν S q w =
      fderivWithin ℝ ν S q (w.1, 0) + w.2 * fderivWithin ℝ ν S q (0, 1) := by
    intro w
    have hw : w = (w.1, 0) + w.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [hw]
    rw [map_add, map_smul, smul_eq_mul]
  rw [hv v, hv v', e1] at e2
  exact Prod.ext e1 (mul_right_cancel₀ h0 (add_left_cancel e2))

/-- The derivative of a function on the rectangle `[0, 1] × [-1, 1]`, within the rectangle and in
the second variable, is the derivative within `[-1, 1]` of the function of the second
variable. -/
theorem hasDerivWithinAt_snd_of_rect {ν : ℝ × ℝ → ℝ} {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hν : DifferentiableWithinAt ℝ ν (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (s, t)) :
    HasDerivWithinAt (fun t => ν (s, t))
      (fderivWithin ℝ ν (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (s, t) (0, 1)) (Icc (-1 : ℝ) 1) t := by
  have h1 : HasDerivWithinAt (fun t : ℝ => ((s, t) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ))
      (Icc (-1 : ℝ) 1) t := (hasDerivWithinAt_const t _ s).prodMk (hasDerivWithinAt_id t _)
  exact hν.hasFDerivWithinAt.comp_hasDerivWithinAt t h1 fun t' ht' => ⟨hs, ht'⟩

/-- A function on the rectangle `[0, 1] × [-1, 1]` whose derivative within the rectangle in the
second variable is positive is strictly increasing in the second variable. -/
theorem strictMonoOn_subband {ν : ℝ × ℝ → ℝ}
    (hν : DifferentiableOn ℝ ν (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hν' : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      0 < fderivWithin ℝ ν (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) q (0, 1))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : StrictMonoOn (fun t => ν (s, t)) (Icc (-1 : ℝ) 1) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    (fun _ ht => (hasDerivWithinAt_snd_of_rect hs (hν _ ⟨hs, ht⟩)).continuousWithinAt)
    (fun _ ht => (hasDerivWithinAt_snd_of_rect hs
      (hν _ ⟨hs, interior_subset ht⟩)).mono interior_subset)
    fun _ ht => hν' _ ⟨hs, interior_subset ht⟩

end KRel

open KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

omit [TopologicalSpace W] in
/-- The sub-bands of a family of rectangles sweep out a subset of the rectangles. -/
theorem arcSet_subband_subset {m : ℕ} {a : Fin m → ℝ × ℝ → W} {ν : Fin m → ℝ × ℝ → ℝ}
    (hνm : ∀ j, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ν j q ∈ Icc (-1 : ℝ) 1) :
    arcSet (fun j q => a j (q.1, ν j q)) ⊆ arcSet a := by
  rintro x ⟨j, s, t, hs0, hs1, ht, rfl⟩
  exact ⟨j, s, ν j (s, t), hs0, hs1, abs_le.2 (hνm j (s, t) ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩), rfl⟩

omit [TopologicalSpace W] in
/-- Sub-bands which are as wide as the rectangles sweep out the same set: this is the case when
the functions `ν j` are continuous on the rectangle `[0, 1] × [-1, 1]`, have values in
`[-1, 1]` and satisfy `ν j (s, -1) = -1` and `ν j (s, 1) = 1`. -/
theorem arcSet_subband {m : ℕ} {a : Fin m → ℝ × ℝ → W} {ν : Fin m → ℝ × ℝ → ℝ}
    (hν : ∀ j, ContinuousOn (ν j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hνm : ∀ j, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ν j q ∈ Icc (-1 : ℝ) 1)
    (hνe : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, ν j (s, -1) = -1 ∧ ν j (s, 1) = 1) :
    arcSet (fun j q => a j (q.1, ν j q)) = arcSet a := by
  refine (arcSet_subband_subset hνm).antisymm ?_
  rintro x ⟨j, s, t, hs0, hs1, ht, rfl⟩
  have hc : ContinuousOn (fun t' : ℝ => ν j (s, t')) (Icc (-1 : ℝ) 1) :=
    (hν j).comp (by fun_prop) fun t' ht' => ⟨⟨hs0, hs1⟩, ht'⟩
  have hsub := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hc
  rw [(hνe j s ⟨hs0, hs1⟩).1, (hνe j s ⟨hs0, hs1⟩).2] at hsub
  obtain ⟨t', ht', he⟩ := hsub (abs_le.1 ht)
  exact ⟨j, s, t', hs0, hs1, abs_le.2 ht', by rw [← he]⟩

variable [T2Space W] [IsManifold I ∞ W] {N : Set W} {k n m : ℕ} {ξ ξ' : Fin k → ℝ → W}

/-- **Sub-bands parametrise a relative framed link.**  Let `b`, `a` parametrise a relative
framed link with the framed points `ξ`, and let the functions `ν j` be smooth on the rectangle
`[0, 1] × [-1, 1]`, with values in `[-1, 1]` and with positive derivative in the second
variable.  Then the closed bands `b` and the rectangles `(s, t) ↦ a j (s, ν j (s, t))`
parametrise a relative framed link with the framed points `ξ'`, as soon as `ξ'` parametrises
the ends of the new rectangles: where the rectangle `a j` runs from the framed point `ξ i` to
the framed point `ξ i'`, the arc `ξ' i` is `ξ i` run through by `t ↦ -ν j (0, -t)` and the arc
`ξ' i'` is `ξ i'` run through by `ν j (1, ·)`. -/
theorem IsRelLinkParam.subband {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
    (h : IsRelLinkParam I N ξ b a) (hξ : IsFramedPoints I N ξ) (ν : Fin m → ℝ × ℝ → ℝ)
    (hν : ∀ j, ContDiffOn ℝ ∞ (ν j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hν' : ∀ j, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      0 < fderivWithin ℝ (ν j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) q (0, 1))
    (hνm : ∀ j, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ν j q ∈ Icc (-1 : ℝ) 1)
    (hend : ∀ j i i', (∀ t ∈ Icc (-1 : ℝ) 1, a j (0, t) = ξ i (-t) ∧ a j (1, t) = ξ i' t) →
      ∀ t ∈ Icc (-1 : ℝ) 1, ξ' i (-t) = ξ i (-(ν j (0, t))) ∧ ξ' i' t = ξ i' (ν j (1, t))) :
    IsRelLinkParam I N ξ' b (fun j q => a j (q.1, ν j q)) := by
  obtain ⟨hb, hbN, hsm, himm, hinj, hba, hbd, hends, hall⟩ := h
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))
  have hmaps : ∀ j, MapsTo (fun q : ℝ × ℝ => ((q.1, ν j q) : ℝ × ℝ))
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    fun j q hq => ⟨hq.1, hνm j q hq⟩
  have hρ : ∀ j, ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => ((q.1, ν j q) : ℝ × ℝ))
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := fun j => contDiff_fst.contDiffOn.prodMk (hν j)
  have hνd : ∀ j, DifferentiableOn ℝ (ν j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := fun j =>
    (hν j).differentiableOn (by simp)
  have h00 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨neg_one_lt_zero.le, zero_le_one⟩
  have m0 : ∀ t ∈ Icc (-1 : ℝ) 1, ((0 : ℝ), t) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    fun t ht => ⟨left_mem_Icc.2 zero_le_one, ht⟩
  have m1 : ∀ t ∈ Icc (-1 : ℝ) 1, ((1 : ℝ), t) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    fun t ht => ⟨right_mem_Icc.2 zero_le_one, ht⟩
  -- the two ends of the new rectangles
  have e0 : ∀ j i i', (∀ t ∈ Icc (-1 : ℝ) 1, a j (0, t) = ξ i (-t) ∧ a j (1, t) = ξ i' t) →
      ∀ t ∈ Icc (-1 : ℝ) 1, a j (0, ν j (0, t)) = ξ' i (-t) := fun j i i' hii t ht => by
    rw [(hii _ (hνm j _ (m0 t ht))).1, (hend j i i' hii t ht).1]
  have e1 : ∀ j i i', (∀ t ∈ Icc (-1 : ℝ) 1, a j (0, t) = ξ i (-t) ∧ a j (1, t) = ξ i' t) →
      ∀ t ∈ Icc (-1 : ℝ) 1, a j (1, ν j (1, t)) = ξ' i' t := fun j i i' hii t ht => by
    rw [(hii _ (hνm j _ (m1 t ht))).2, (hend j i i' hii t ht).2]
  refine ⟨hb, hbN, fun j => ?_, fun j p hp => ?_, fun j j' p hp p' hp' heq => ?_,
    fun i j s t ht p hp => hba i j s t ht _ (hmaps j hp), fun j p hp => hbd j _ (hmaps j hp),
    fun j => ?_, fun i => ?_⟩
  · exact (hsm j).comp (contMDiffOn_iff_contDiffOn.2 (hρ j)) (hmaps j)
  · exact injective_mfderivWithin_comp_of_within (hsm j) hD (hmaps j) hp
      ((hρ j).differentiableOn (by simp) p hp)
      (injective_fderivWithin_subband (hD p hp) (hνd j p hp) (hν' j p hp).ne')
      (himm j _ (hmaps j hp))
  · obtain ⟨hjj, hpp⟩ := hinj j j' _ (hmaps j hp) _ (hmaps j' hp') heq
    subst hjj
    refine ⟨rfl, ?_⟩
    have h1 : p.1 = p'.1 := (Prod.ext_iff.1 hpp).1
    have h2 : ν j (p.1, p.2) = ν j (p.1, p'.2) := by
      have h2' : ν j p = ν j p' := (Prod.ext_iff.1 hpp).2
      have e : ((p.1, p'.2) : ℝ × ℝ) = p' := by rw [h1]
      rw [e]
      exact h2'
    exact Prod.ext h1 ((strictMonoOn_subband (hνd j) (hν' j) hp.1).injOn hp.2 hp'.2 h2)
  · obtain ⟨i, i', hii⟩ := hends j
    exact ⟨i, i', fun t ht => ⟨e0 j i i' hii t ht, e1 j i i' hii t ht⟩⟩
  · obtain ⟨j, hj⟩ := hall i
    obtain ⟨i₀, i₁, hii⟩ := hends j
    refine ⟨j, hj.imp (fun he => ?_) fun he => ?_⟩
    · have hi₀ : i₀ = i :=
        (hξ.2.2.1 i₀ i 0 h00 0 h00 (by rw [← he, (hii 0 h00).1, neg_zero])).1
      subst hi₀
      have h' := e0 j i₀ i₁ hii 0 h00
      rwa [neg_zero] at h'
    · have hi₁ : i₁ = i := (hξ.2.2.1 i₁ i 0 h00 0 h00 (by rw [← he, (hii 0 h00).2])).1
      subst hi₁
      exact e1 j i₀ i₁ hii 0 h00

/-- **Sub-bands of an isotopy of bands.**  Let `b u`, `a u` be a smooth family of
parametrisations of relative framed links with the framed points `ξ`, for `u` in `[0, 1]`, and
let the functions `ν u j` depend smoothly on `u` jointly with the point of the rectangle
`[0, 1] × [-1, 1]`, with values in `[-1, 1]` and, for `u` in `[0, 1]`, positive derivative in
the second variable.  If for every `u` in `[0, 1]` the system `ξ'` parametrises the ends of the
rectangles `(s, t) ↦ a u j (s, ν u j (s, t))`, then the links swept out by the closed bands and
these rectangles at `u = 0` and at `u = 1` are joined by an isotopy of bands with the framed
points `ξ'`. -/
theorem relBandIsotopic_subband {b : ℝ → Fin n → ℝ × ℝ → W} {a : ℝ → Fin m → ℝ × ℝ → W}
    (hb : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => b q.1 i q.2)
    (ha : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ => a q.1 j q.2)
      (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1)))
    (hp : ∀ u ∈ Icc (0 : ℝ) 1, IsRelLinkParam I N ξ (b u) (a u)) (hξ : IsFramedPoints I N ξ)
    (ν : ℝ → Fin m → ℝ × ℝ → ℝ)
    (hν : ∀ j, ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => ν q.1 j q.2)
      (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1)))
    (hν' : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      0 < fderivWithin ℝ (ν u j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) q (0, 1))
    (hνm : ∀ u j, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ν u j q ∈ Icc (-1 : ℝ) 1)
    (hend : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j i i',
      (∀ t ∈ Icc (-1 : ℝ) 1, a u j (0, t) = ξ i (-t) ∧ a u j (1, t) = ξ i' t) →
      ∀ t ∈ Icc (-1 : ℝ) 1, ξ' i (-t) = ξ i (-(ν u j (0, t))) ∧ ξ' i' t = ξ i' (ν u j (1, t))) :
    Directed.RelBandIsotopic I N ξ' (bandSet (b 0) ∪ arcSet fun j q => a 0 j (q.1, ν 0 j q))
      (bandSet (b 1) ∪ arcSet fun j q => a 1 j (q.1, ν 1 j q)) := by
  have hslice : ∀ u j, ContDiffOn ℝ ∞ (ν u j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := fun u j =>
    (hν j).comp (f := fun q : ℝ × ℝ => ((u, q) : ℝ × ℝ × ℝ)) (by fun_prop)
      fun q hq => ⟨mem_univ _, hq⟩
  refine ⟨n, m, b, fun u j q => a u j (q.1, ν u j q), hb, fun j => ?_,
    fun u hu => (hp u hu).subband hξ (ν u) (hslice u) (hν' u hu) (hνm u) (hend u hu), rfl, rfl⟩
  have hΨ : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => ((q.1, q.2.1, ν q.1 j q.2) : ℝ × ℝ × ℝ))
      (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1)) :=
    contDiff_fst.contDiffOn.prodMk ((contDiff_fst.comp contDiff_snd).contDiffOn.prodMk (hν j))
  exact (ha j).comp (contMDiffOn_iff_contDiffOn.2 hΨ) fun q hq =>
    ⟨mem_univ _, hq.2.1, hνm q.1 j q.2 hq.2⟩

end Skein
