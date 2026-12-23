/-
Sub-band equivalences of relative skein modules: composition, reparametrised framed points and
reversed framed points.
-/
import Canon.Lemmas.Skein.Relative.SubBandParam
import Canon.Lemmas.Skein.Relative.Reparam
import Canon.Lemmas.Skein.Relative.Rails.SubArc

/-!
# The calculus of sub-band equivalences

A sub-band equivalence (`Skein.SubBandEquivalent`) identifies the relative skein modules of a
system of framed points `ξ` and of a system `ξ'` of sub-arcs of them, taking the class of a
parametrised link to the class of each of its sub-bands which end on `ξ'`.  This file gives the
three ways in which such equivalences are combined.

## Main results

* `Skein.SubBandEquivalent.trans`: sub-band equivalences compose.
* `Skein.subBandEquivalent_of_isEndReparam`: framed points run through by increasing
  reparametrisations of the interval, in particular systems which agree on `[-1, 1]`, are
  sub-band equivalent.
* `Skein.SubBandEquivalent.of_comp_neg`: a sub-band equivalence of the reversed systems gives
  one of the systems.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {k n m : ℕ}

/-- **Sub-band equivalences compose.**  If the framed points `ξ'` are sub-arcs of the framed
points `ξ` and the framed points `ξ''` are sub-arcs of `ξ'`, a sub-band equivalence from `ξ` to
`ξ'` followed by one from `ξ'` to `ξ''` is a sub-band equivalence from `ξ` to `ξ''`: a sub-band
of a link which ends on `ξ''` is isotopic to a sub-band of a sub-band which ends on `ξ'`. -/
theorem SubBandEquivalent.trans {o : Manifold.Orientation I W} {ξ ξ' ξ'' : Fin k → ℝ → W}
    {R : Type*} [CommRing R] {A : Rˣ} (h : SubBandEquivalent I o ξ ξ' R A)
    (h' : SubBandEquivalent I o ξ' ξ'' R A) (hξ : IsFramedPoints I univ ξ)
    {φ φ' : Fin k → ℝ → ℝ} (hφ : ∀ i, IsSubArcParam (φ i)) (hφ' : ∀ i, IsSubArcParam (φ' i))
    (hξ' : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ' i t = ξ i (φ i t))
    (hξ'' : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ'' i t = ξ' i (φ' i t)) :
    SubBandEquivalent I o ξ ξ'' R A := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  have hξ₁ : IsFramedPoints I univ ξ' := (hξ.comp_univ hφ).congr_univ fun i t ht => hξ' i t ht
  refine ⟨e.trans e', fun n m b a ν hp hν => ?_⟩
  obtain ⟨ν₁, hν₁, -, -⟩ := hp.exists_isSubBandParam hξ hφ hξ'
  have hp₁ := hν₁.isRelLinkParam hp hξ
  obtain ⟨ν₂, hν₂, -, -⟩ := hp₁.exists_isSubBandParam hξ₁ hφ' hξ''
  rw [LinearEquiv.trans_apply, he n m b a ν₁ hp hν₁, he' n m b _ ν₂ hp₁ hν₂]
  exact Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic o univ ξ'' R A
    ((hν₁.comp hν₂).relBandIsotopic hν hp hξ)

/-- **Reparametrised framed points are sub-band equivalent.**  If the framed points `ξ'` are
the framed points `ξ` run through by increasing reparametrisations of the interval `[-1, 1]` (in
particular if the two systems agree on the interval), the identification of the relative skein
modules which takes the class of a link to the class of the same set is a sub-band
equivalence. -/
theorem subBandEquivalent_of_isEndReparam (o : Manifold.Orientation I W) {ξ ξ' : Fin k → ℝ → W}
    (hξ : IsFramedPoints I univ ξ) {τ : Fin k → ℝ → ℝ} (hτ : ∀ i, KRel.IsEndReparam (τ i))
    (hξ' : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ' i t = ξ i (τ i t)) (R : Type*) [CommRing R] (A : Rˣ) :
    SubBandEquivalent I o ξ ξ' R A := by
  have hξ₂ : IsFramedPoints I univ ξ' := hξ.reparam hτ hξ'
  choose ψ hψ hτψ using fun i => (hτ i).exists_inverse
  have h2 : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t = ξ' i (ψ i t) := fun i t ht => by
    rw [hξ' i _ ((hψ i).mapsTo ht), hτψ i t ht]
  obtain ⟨e, he⟩ := Directed.RelSkeinModule.exists_linearEquiv_of_forall_imp (o := o)
    (fun _ h => h.reparam hξ hτ hξ') (fun _ _ h => h.reparam hξ hτ hξ')
    (fun _ _ _ h => h.reparam hξ hτ hξ') (fun _ h => h.reparam hξ₂ hψ h2)
    (fun _ _ h => h.reparam hξ₂ hψ h2) (fun _ _ _ h => h.reparam hξ₂ hψ h2) R A
  refine ⟨e, fun n m b a ν hp hν => ?_⟩
  obtain ⟨ν₀, hν₀, -, hset⟩ := hp.exists_isSubBandParam hξ
    (fun i => ⟨(hτ i).contDiffOn, (hτ i).derivWithin_pos, (hτ i).mapsTo⟩) hξ'
  rw [he _ ⟨n, m, b, a, hp, rfl⟩, ← hset fun i => ⟨(hτ i).apply_neg_one, (hτ i).apply_one⟩]
  exact Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic o univ ξ' R A
    (hν₀.relBandIsotopic hν hp hξ)

omit [TopologicalSpace W] [ChartedSpace H W] [T2Space W] [IsManifold I ∞ W] in
/-- A sub-band reparametrisation of rectangles, read on the rectangles run through lengthwise in
the other direction, is a sub-band reparametrisation for the reversed framed points. -/
theorem IsSubBandParam.comp_neg {ξ ξ' : Fin k → ℝ → W} {a : Fin m → ℝ × ℝ → W}
    {ν : Fin m → ℝ × ℝ → ℝ} (hν : IsSubBandParam ξ ξ' a ν) :
    IsSubBandParam (fun i t => ξ i (-t)) (fun i t => ξ' i (-t))
      (fun j q => a j (1 - q.1, q.2)) fun j q => ν j (1 - q.1, q.2) := by
  have hmaps : MapsTo (fun q : ℝ × ℝ => ((1 - q.1, q.2) : ℝ × ℝ))
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    fun q hq => ⟨⟨by linarith [hq.1.2], by linarith [hq.1.1]⟩, hq.2⟩
  have hρ : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((1 - q.1, q.2) : ℝ × ℝ) := by fun_prop
  have hsm : ∀ j, ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => ν j (1 - q.1, q.2))
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := fun j => (hν.contDiffOn j).comp hρ.contDiffOn hmaps
  refine ⟨hsm, fun j q hq => ?_, fun j q hq => hν.mem j _ (hmaps hq), fun j i i' hii t ht => ?_⟩
  · obtain ⟨s, t⟩ := q
    have h1 := KRel.hasDerivWithinAt_snd_of_rect hq.1
      ((hsm j).differentiableOn (by simp) (s, t) hq)
    have h2 := KRel.hasDerivWithinAt_snd_of_rect (hmaps hq).1
      ((hν.contDiffOn j).differentiableOn (by simp) (1 - s, t) (hmaps hq))
    rw [(uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) t hq.2).eq_deriv _ h1 h2]
    exact hν.deriv_pos j _ (hmaps hq)
  · have hii' : ∀ t ∈ Icc (-1 : ℝ) 1, a j (0, t) = ξ i' (-t) ∧ a j (1, t) = ξ i t := by
      intro t ht
      have h := hii t ht
      simp only [sub_zero, sub_self, neg_neg] at h
      exact ⟨h.2, h.1⟩
    have h := hν.ends j i' i hii' t ht
    simp only [sub_zero, sub_self, neg_neg]
    exact ⟨h.2, h.1⟩

/-- **Reversal of all framed points.**  A sub-band equivalence between the systems `ξ` and `ξ'`
with all framed points run through in the opposite direction gives a sub-band equivalence
between `ξ` and `ξ'`: reversing the framed points does not change the links, and it turns the
sub-bands of a link into the sub-bands of the link with its rectangles run through lengthwise
in the other direction. -/
theorem SubBandEquivalent.of_comp_neg {o : Manifold.Orientation I W} {ξ ξ' : Fin k → ℝ → W}
    {R : Type*} [CommRing R] {A : Rˣ}
    (h : SubBandEquivalent I o (fun i t => ξ i (-t)) (fun i t => ξ' i (-t)) R A)
    (hξ : IsFramedPoints I univ ξ) : SubBandEquivalent I o ξ ξ' R A := by
  obtain ⟨e, he⟩ := h
  obtain ⟨r, hr⟩ := exists_linearEquiv_reverse o univ ξ R A
  obtain ⟨r', hr'⟩ := exists_linearEquiv_reverse o univ ξ' R A
  refine ⟨r.trans (e.trans r'.symm), fun n m b a ν hp hν => ?_⟩
  have hp' := hν.isRelLinkParam hp hξ
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hr _ ⟨n, m, b, a, hp, rfl⟩,
    ← arcSet_reverse a, he n m b _ _ hp.comp_neg hν.comp_neg, LinearEquiv.symm_apply_eq,
    hr' _ ⟨n, m, b, _, hp', rfl⟩, ← arcSet_reverse (subRect a ν)]
  rfl

end Skein
