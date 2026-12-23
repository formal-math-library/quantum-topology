/-
Forms regular along a seam, squashed with a varying width.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.SquashRest

/-!
# Squashed forms on the manifold

A form smooth off a seam with a given differential, and near each seam point read by the height of
the collar and further coordinates as a form regular along the strata, pulls back by the squashings
with a width along a line to a smooth form, whose differential is the pull-back of the given one.

## Main definitions

* `QuantisationTheory.BVBFV.SeamRegularisation.IsLeafRegular`: the conditions on the form.
* `QuantisationTheory.BVBFV.SeamRegularisation.leafFamily`: the squashings along a line of widths.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.IsSeamCollar.isSmoothForm_pullback_leafFamily`
* `QuantisationTheory.BVBFV.SeamRegularisation.IsSeamCollar.isSmoothForm_pullback_seamSquash`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

variable {k q : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin k)) S]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (k + 1)) M]
  [IsManifold (𝓡∂ (k + 1)) ∞ M]

/-- The forms `R` and `R'` are **regular along the seam**: the first is smooth off it with
differential the second, and both are read as forms regular along the strata near seam points. -/
structure IsLeafRegular (seam : S → M) (V : Set M) (p : M → S) (t : M → ℝ) (δ : ℝ)
    (R : (x : M) → TangentSpace (𝓡∂ (k + 1)) x [⋀^Fin q]→L[ℝ] ℝ)
    (R' : (x : M) → TangentSpace (𝓡∂ (k + 1)) x [⋀^Fin (q + 1)]→L[ℝ] ℝ) : Prop where
  isSmoothFormOn : Manifold.IsSmoothFormOn (𝓡∂ (k + 1)) (range seam)ᶜ R
  extDeriv_eq : ∀ x ∈ (range seam)ᶜ, Manifold.extDeriv (𝓡∂ (k + 1)) R x = R' x
  reading : ∀ s : S, ∃ O : Set S, IsOpen O ∧ s ∈ O ∧
    IsStrataReading (𝓡∂ (k + 1)) R R' (V ∩ p ⁻¹' O) (fun x (_ : Unit) => t x) δ

/-- The squashings along the line of widths. -/
def leafFamily (V : Set M) (B : S × ℝ → M) (p : M → S) (t : M → ℝ) (ε ε' : ℝ) (z : M × ℝ) : M :=
  seamSquash V B p t (widthBetween ε ε' z.2) z.1

variable {seam : S → M} {V : Set M} {B : S × ℝ → M} {p : M → S} {t : M → ℝ} {δ ε ε' : ℝ}
  [CompactSpace S] [T2Space M] (h : IsSeamCollar (k := k) seam V B p t δ)
  {R : (x : M) → TangentSpace (𝓡∂ (k + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
  {R' : (x : M) → TangentSpace (𝓡∂ (k + 1)) x [⋀^Fin (q + 1)]→L[ℝ] ℝ}

omit [IsManifold (𝓡∂ (k + 1)) ∞ M] in
include h in
/-- The squashings along the line are smooth. -/
theorem IsSeamCollar.contMDiff_leafFamily (hε : ε ∈ Ioo 0 (δ / 8)) (hε' : ε' ∈ Ioo 0 (δ / 8)) :
    ContMDiff ((𝓡∂ (k + 1)).prod 𝓘(ℝ)) (𝓡∂ (k + 1)) ∞ (leafFamily V B p t ε ε') :=
  (contMDiffOn_seamSquash h.param_inverse h.isOpen h.contMDiffOn_param h.param_mem
    h.contMDiffOn_retraction h.contMDiff_height).comp_contMDiff
      (((contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff)).contMDiff.comp
        contMDiff_snd).prodMk contMDiff_fst)
      fun z => ⟨widthBetween_mem hε hε' z.2, trivial⟩

include h in
/-- Near a point of the collar. -/
theorem IsSeamCollar.exists_nhds_pullback_leaf (hR : IsLeafRegular seam V p t δ R R')
    (hε : ε ∈ Ioo 0 (δ / 8)) (hε' : ε' ∈ Ioo 0 (δ / 8)) {z : M × ℝ} (hx : z.1 ∈ V) :
    ∃ O, IsOpen O ∧ z ∈ O ∧
      Manifold.IsSmoothFormOn ((𝓡∂ (k + 1)).prod 𝓘(ℝ)) O
        (Manifold.pullback _ _ (leafFamily V B p t ε ε') R) ∧
      ∀ z' ∈ O, Manifold.extDeriv ((𝓡∂ (k + 1)).prod 𝓘(ℝ))
        (Manifold.pullback _ _ (leafFamily V B p t ε ε') R) z' =
          Manifold.pullback _ _ (leafFamily V B p t ε ε') R' z' := by
  obtain ⟨O, hO, hs, hread⟩ := hR.reading (p z.1)
  have hwd : ∀ z : M × ℝ, widthBetween ε ε' z.2 ∈ Ioo 0 (δ / 8) := fun z =>
    widthBetween_mem hε hε' z.2
  have hw : ContMDiff ((𝓡∂ (k + 1)).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      fun z : M × ℝ => widthBetween ε ε' z.2 :=
    (contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff)).contMDiff.comp
      contMDiff_snd
  have hh : ∀ y, ContMDiffAt (𝓡∂ (k + 1)) 𝓘(ℝ, Unit → ℝ) ∞ (fun x (_ : Unit) => t x) y := fun y =>
    contMDiffAt_pi_space.2 fun _ => h.contMDiff_height y
  have ha : ∀ z, ContMDiffAt ((𝓡∂ (k + 1)).prod 𝓘(ℝ)) 𝓘(ℝ, Unit → ℝ) ∞
      (fun (z : M × ℝ) (_ : Unit) => t z.1) z := fun z =>
    contMDiffAt_pi_space.2 fun _ => (h.contMDiff_height.comp contMDiff_fst) z
  have hopen : IsOpen ((fun z : M × ℝ => z.1) ⁻¹' (V ∩ p ⁻¹' O)) :=
    (h.contMDiffOn_retraction.continuousOn.isOpen_inter_preimage h.isOpen hO).preimage
      continuous_fst
  refine ⟨_, hopen, ⟨hx, hs⟩, hread.pullback (a := fun (z : M × ℝ) (_ : Unit) => t z.1)
    (w := fun z : M × ℝ => widthBetween ε ε' z.2) h.pos
    (fun y hy _ => (h.param_inverse _ hy.1).1) (fun y _ => hh y) hopen
    (fun z _ => h.contMDiff_leafFamily hε hε' z) (fun z hz => ?_) (fun z _ => ha z)
    (fun z _ => hw z) (fun z _ => (hwd z).1)
    fun z hz _ => (h.seamSquash_coordinates (hwd z) hz.1).2.2⟩
  obtain ⟨h1, h2, -⟩ := h.seamSquash_coordinates (hwd z) hz.1
  exact ⟨h1, (congrArg (· ∈ O) h2).mpr hz.2⟩

include h in
/-- **The pull-back along the line of widths is smooth**, with differential the pull-back of the
differential. -/
theorem IsSeamCollar.isSmoothForm_pullback_leafFamily (hR : IsLeafRegular seam V p t δ R R')
    (hε : ε ∈ Ioo 0 (δ / 8)) (hε' : ε' ∈ Ioo 0 (δ / 8)) :
    Manifold.IsSmoothForm ((𝓡∂ (k + 1)).prod 𝓘(ℝ))
        (Manifold.pullback _ _ (leafFamily V B p t ε ε') R) ∧
      Manifold.extDeriv ((𝓡∂ (k + 1)).prod 𝓘(ℝ))
        (Manifold.pullback _ _ (leafFamily V B p t ε ε') R) =
          Manifold.pullback _ _ (leafFamily V B p t ε ε') R' := by
  set J := (𝓡∂ (k + 1)).prod 𝓘(ℝ)
  set f := leafFamily V B p t ε ε'
  set w : M × ℝ → ℝ := fun z => widthBetween ε ε' z.2
  have hwd : ∀ z, w z ∈ Ioo 0 (δ / 8) := fun z => widthBetween_mem hε hε' z.2
  have hf : ContMDiff J (𝓡∂ (k + 1)) ∞ f := h.contMDiff_leafFamily hε hε'
  obtain ⟨hK, hKV, hsK, hfix⟩ := h.middle_properties
  set K := B '' ((univ : Set S) ×ˢ Icc (-(δ / 2)) (δ / 2))
  suffices hloc : ∀ z, ∃ O, IsOpen O ∧ z ∈ O ∧
      Manifold.IsSmoothFormOn J O (Manifold.pullback J _ f R) ∧ ∀ z' ∈ O,
        Manifold.extDeriv J (Manifold.pullback J _ f R) z' = Manifold.pullback J _ f R' z' by
    refine ⟨Manifold.IsSmoothFormOn.isSmoothForm fun z _ => ?_, funext fun z => ?_⟩
    · obtain ⟨O, -, hz, hs, -⟩ := hloc z
      exact hs z hz
    · obtain ⟨O, -, hz, -, hd⟩ := hloc z
      exact hd z hz
  intro z
  by_cases hx : z.1 ∈ V
  · exact h.exists_nhds_pullback_leaf hR hε hε' hx
  · set W := (fun z : M × ℝ => z.1) ⁻¹' Kᶜ
    have hopen : IsOpen W := hK.isOpen_compl.preimage continuous_fst
    have hmap : MapsTo f W (range seam)ᶜ := fun z hz => by
      show seamSquash V B p t (w z) z.1 ∈ (range seam)ᶜ
      rw [hfix _ (hwd z) _ hz]
      exact fun hm => hz (hsK hm)
    refine ⟨W, hopen, fun hK' => hx (hKV hK'),
      hR.isSmoothFormOn.pullback hopen (fun z _ => hf z) hmap, fun z hz => ?_⟩
    rw [hR.isSmoothFormOn.extDeriv_pullback hopen (fun z _ => hf z) hmap hz]
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [Manifold.pullback_apply, hR.extDeriv_eq _ (hmap hz)]
    rfl

include h in
/-- **A squashed form is smooth**, with differential the squashed differential. -/
theorem IsSeamCollar.isSmoothForm_pullback_seamSquash (hR : IsLeafRegular seam V p t δ R R')
    (hε : ε ∈ Ioo 0 (δ / 8)) :
    Manifold.IsSmoothForm (𝓡∂ (k + 1)) (Manifold.pullback _ _ (seamSquash V B p t ε) R) ∧
      Manifold.extDeriv (𝓡∂ (k + 1))
          (Manifold.pullback (𝓡∂ (k + 1)) _ (seamSquash V B p t ε) R) =
        Manifold.pullback _ _ (seamSquash V B p t ε) R' := by
  obtain ⟨hσ, hd⟩ := h.isSmoothForm_pullback_leafFamily hR hε hε
  have hslice : ContMDiff (𝓡∂ (k + 1)) ((𝓡∂ (k + 1)).prod 𝓘(ℝ)) ∞ fun y : M => (y, (0 : ℝ)) :=
    contMDiff_id.prodMk contMDiff_const
  have heq : leafFamily V B p t ε ε ∘ (fun y : M => (y, (0 : ℝ))) = seamSquash V B p t ε := by
    funext y
    simp [leafFamily, widthBetween]
  have hF := (h.contMDiff_leafFamily hε hε).mdifferentiable (by simp)
  have hs := hslice.mdifferentiable (by simp)
  rw [← heq, Manifold.pullback_comp hF hs, Manifold.pullback_comp hF hs]
  exact ⟨hσ.pullback hslice, by rw [Manifold.extDeriv_pullback hσ hslice, hd]⟩

end QuantisationTheory.BVBFV.SeamRegularisation
