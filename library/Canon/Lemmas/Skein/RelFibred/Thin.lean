/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Fibred.Shadow
import Canon.Lemmas.Skein.Relative.EndCollar
import Canon.Lemmas.Skein.Relative.Push
import Canon.Lemmas.Skein.BandGerm
import Canon.Lemmas.Analysis.Stadium

/-!
# Closed loops inside the rectangles of a relative framed link

A rectangle of a relative framed link is not a closed band, but a closed loop drawn inside it
is the core of a germ of a closed band: the rectangle composed with a periodic map of the strip
into the open rectangle which is immersed and embedded along its centre line.  Together with
the closed bands of the link these germs form a band germ, and a smooth family of parametrised
relative framed links gives a smooth family of band germs.  This feeds relative links to the
theorems on closed band germs.

The loop used is the stadium `Real.stadium δ w`, which runs along the centre line of the
rectangle from depth `δ / 2` at one end to depth `δ / 2` at the other, and back beside it.

## Main definitions

* `Skein.RelFibred.thinGerm δ w b a`: the closed bands `b i` and the rectangles `a j` composed
  with the stadium, as one system of closed germs.

## Main results

* `Skein.IsRelLinkParam.isBandGerm_addCases`: the closed bands and the loops inside the
  rectangles form a band germ.
* `Skein.IsRelFamily.isGermFamily_addCases`: the same for a smooth family.
* `Skein.RelFibred.isBandGerm_thinGerm`, `Skein.RelFibred.isGermFamily_thinGerm`: the thin germ
  of a parametrised relative framed link is a band germ, and the thin germs of a smooth family
  form a smooth family of band germs.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {N : Set W} {k n m : ℕ} {ξ : Fin k → ℝ → W}

/-- **Loops inside the rectangles.**  Let `b`, `a` parametrise a relative framed link and let
`S` be a smooth map of the strip into the open rectangle, of period `1` in the first variable,
immersed along its centre line, whose centre line is an embedded closed curve.  Then the closed
bands `b i` together with the maps `a j ∘ S` form a band germ. -/
theorem IsRelLinkParam.isBandGerm_addCases {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
    (h : IsRelLinkParam I N ξ b a) {S : ℝ × ℝ → ℝ × ℝ} (hS : ContDiff ℝ ∞ S)
    (hper : ∀ s t, S (s + 1, t) = S (s, t))
    (hmem : ∀ q, S q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1)
    (hinj : ∀ s, Function.Injective (fderiv ℝ S (s, 0)))
    (hcore : ∀ s s', S (s, 0) = S (s', 0) → ∃ k : ℤ, s' = s + k) :
    IsBandGerm I (Fin.addCases b fun j q => a j (S q)) := by
  obtain ⟨hb, -, hsm, himm, hinj', hba, hbd, -, -⟩ := h
  obtain ⟨g1, g2, g3, g4, g5⟩ := hb.isBandGerm
  have hrect : ∀ q, S q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun q =>
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self (hmem q)
  have hnhds : ∀ q, Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ∈ 𝓝 (S q) := fun q =>
    Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds (hmem q))
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hat : ∀ j q, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (a j) (S q) := fun j q =>
    (hsm j).contMDiffAt (hnhds q)
  have h0 : ∀ t : ℝ, |(0 : ℝ)| ≤ 1 := fun _ => by simp
  refine ⟨fun x => ?_, fun x s t => ?_, fun x s => ?_, fun x y s s' hxy => ?_, fun x s => ?_⟩
  · induction x using Fin.addCases with
    | left i => simpa only [Fin.addCases_left] using g1 i
    | right j =>
      simp only [Fin.addCases_right]
      exact fun q => (hat j q).comp q hS.contMDiff.contMDiffAt
  · induction x using Fin.addCases with
    | left i => simpa only [Fin.addCases_left] using g2 i s t
    | right j => simp only [Fin.addCases_right, hper]
  · induction x using Fin.addCases with
    | left i =>
      beta_reduce
      rw [Fin.addCases_left]
      exact g3 i s
    | right j =>
      beta_reduce
      rw [Fin.addCases_right]
      have hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (a j) (S (s, 0)) :=
        (hat j (s, 0)).mdifferentiableAt (by simp)
      have hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) S (s, 0) :=
        (hS.differentiable (by simp)).differentiableAt.mdifferentiableAt
      have hcomp : mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q => a j (S q)) (s, 0) =
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (a j) (S (s, 0))).comp
            (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) S (s, 0)) := mfderiv_comp (s, 0) hg hf
      rw [hcomp, mfderiv_eq_fderiv, ← mfderivWithin_of_mem_nhds (hnhds (s, 0))]
      exact (himm j _ (hrect (s, 0))).comp (hinj s)
  · induction x using Fin.addCases with
    | left i =>
      induction y using Fin.addCases with
      | left i' =>
        simp only [Fin.addCases_left] at hxy
        obtain ⟨rfl, hk⟩ := g4 i i' s s' hxy
        exact ⟨rfl, hk⟩
      | right j' =>
        simp only [Fin.addCases_left, Fin.addCases_right] at hxy
        exact absurd hxy (hba i j' s 0 (h0 0) _ (hrect (s', 0)))
    | right j =>
      induction y using Fin.addCases with
      | left i' =>
        simp only [Fin.addCases_left, Fin.addCases_right] at hxy
        exact absurd hxy.symm (hba i' j s' 0 (h0 0) _ (hrect (s, 0)))
      | right j' =>
        simp only [Fin.addCases_right] at hxy
        obtain ⟨rfl, hS'⟩ := hinj' j j' _ (hrect (s, 0)) _ (hrect (s', 0)) hxy
        exact ⟨rfl, hcore s s' hS'⟩
  · induction x using Fin.addCases with
    | left i => simpa only [Fin.addCases_left] using g5 i s
    | right j =>
      simp only [Fin.addCases_right]
      have hp := hbd j _ (hrect (s, 0))
      have h1 := (hmem (s, 0)).1
      have hnb : a j (S (s, 0)) ∉ regionBoundary I N := fun hmemb =>
        (hp.2.1 hmemb).elim (fun e => h1.1.ne' e) fun e => h1.2.ne e
      exact (mem_diff_regionBoundary_iff.1 ⟨hp.1, hnb⟩).2

/-- **Loops inside the rectangles of a family.**  Let `b u`, `a u` be a smooth family of
parametrisations of relative framed links, for `u` in `[0, 1]`, and let `S` be a smooth map of
the strip into the open rectangle, of period `1` in the first variable, immersed along its
centre line, whose centre line is an embedded closed curve.  Then the closed bands `b u i`
together with the maps `a u j ∘ S` form a smooth family of band germs. -/
theorem IsRelFamily.isGermFamily_addCases {b : ℝ → Fin n → ℝ × ℝ → W}
    {a : ℝ → Fin m → ℝ × ℝ → W} (h : IsRelFamily I N ξ b a) {S : ℝ × ℝ → ℝ × ℝ}
    (hS : ContDiff ℝ ∞ S) (hper : ∀ s t, S (s + 1, t) = S (s, t))
    (hmem : ∀ q, S q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1)
    (hinj : ∀ s, Function.Injective (fderiv ℝ S (s, 0)))
    (hcore : ∀ s s', S (s, 0) = S (s', 0) → ∃ k : ℤ, s' = s + k) :
    IsGermFamily I fun u => Fin.addCases (b u) fun j q => a u j (S q) := by
  obtain ⟨hb, ha, hp⟩ := h
  refine ⟨fun x => ?_, fun u hu => (hp u hu).isBandGerm_addCases hS hper hmem hinj hcore⟩
  induction x using Fin.addCases with
  | left i => simpa only [Fin.addCases_left] using hb i
  | right j =>
    simp only [Fin.addCases_right]
    intro q
    have hnhds : (univ : Set ℝ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∈ 𝓝 (q.1, S q.2) :=
      prod_mem_nhds Filter.univ_mem (Filter.mem_of_superset
        ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds (hmem q.2))
        (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
    have hΨ : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => ((q.1, S q.2) : ℝ × ℝ × ℝ) :=
      contDiff_fst.prodMk (hS.comp contDiff_snd)
    exact ((ha j).contMDiffAt hnhds).comp q hΨ.contMDiff.contMDiffAt

namespace RelFibred

/-- The **thin germ** of the closed bands `b i` and the rectangles `a j`: the closed bands,
followed by the rectangles composed with the stadium `Real.stadium δ w`.  The centre line of
the `j`-th of the latter is a closed loop inside the rectangle `a j`: it runs along the centre
line of the rectangle between the depths `δ / 2` from its two ends and comes back beside it. -/
def thinGerm (δ w : ℝ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W) :
    Fin (n + m) → ℝ × ℝ → W :=
  Fin.addCases b fun j q => a j (Real.stadium δ w q)

omit [TopologicalSpace W] [ChartedSpace H W] [T2Space W] [IsManifold I ∞ W] in
/-- The first germs of the thin germ are the closed bands. -/
@[simp]
theorem thinGerm_castAdd (δ w : ℝ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W)
    (i : Fin n) : thinGerm δ w b a (Fin.castAdd m i) = b i :=
  Fin.addCases_left i

omit [TopologicalSpace W] [ChartedSpace H W] [T2Space W] [IsManifold I ∞ W] in
/-- The last germs of the thin germ are the rectangles composed with the stadium. -/
@[simp]
theorem thinGerm_natAdd (δ w : ℝ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W)
    (j : Fin m) : thinGerm δ w b a (Fin.natAdd n j) = fun q => a j (Real.stadium δ w q) :=
  Fin.addCases_right j

/-- The stadium lies in the open rectangle. -/
private theorem stadium_mem_Ioo {δ w : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hw : 0 < w)
    (hw' : w ≤ δ / 4) (q : ℝ × ℝ) : Real.stadium δ w q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := Real.stadium_mem hδ hδ' hw hw' q
  exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩

/-- **The thin germ of a parametrised relative framed link is a band germ.** -/
theorem isBandGerm_thinGerm {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
    (h : IsRelLinkParam I N ξ b a) {δ w : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hw : 0 < w)
    (hw' : w ≤ δ / 4) : IsBandGerm I (thinGerm δ w b a) :=
  h.isBandGerm_addCases (Real.contDiff_stadium hδ hδ' hw) (Real.stadium_add_one δ w)
    (stadium_mem_Ioo hδ hδ' hw hw') (Real.injective_fderiv_stadium hδ hδ' hw)
    fun _ _ => Real.exists_int_eq_add_of_stadium_eq hδ hδ' hw

/-- **The thin germs of a smooth family of parametrised relative framed links form a smooth
family of band germs.** -/
theorem isGermFamily_thinGerm {b : ℝ → Fin n → ℝ × ℝ → W} {a : ℝ → Fin m → ℝ × ℝ → W}
    (h : IsRelFamily I N ξ b a) {δ w : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hw : 0 < w)
    (hw' : w ≤ δ / 4) : IsGermFamily I fun u => thinGerm δ w (b u) (a u) :=
  h.isGermFamily_addCases (Real.contDiff_stadium hδ hδ' hw)
    (Real.stadium_add_one δ w) (stadium_mem_Ioo hδ hδ' hw hw')
    (Real.injective_fderiv_stadium hδ hδ' hw)
    fun _ _ => Real.exists_int_eq_add_of_stadium_eq hδ hδ' hw

end RelFibred

end Skein
