/-
The rest of a propagator regularised at a seam and at the corner, with the width a variable.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.CornerBand

/-!
# The regularised rest

A form on pairs, regular along a seam off its diagonal, is squashed with a varying width; where
both points are within fifteen widths of the seam it is replaced by a base form over the feet,
heights and width, equal to it beyond.  Where the base form is smooth with the squashed
differential, so is the result, on all pairs at small widths.

## Main definitions

* `QuantisationTheory.BVBFV.SeamRegularisation.baseCoordinates`: feet, heights and width.
* `QuantisationTheory.BVBFV.SeamRegularisation.regularisedRest`: the form.
* `QuantisationTheory.BVBFV.SeamRegularisation.IsRestBase`: the conditions on the base form.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.IsSeamCollar.pullback_squashWidth_eq`
* `QuantisationTheory.BVBFV.SeamRegularisation.IsSeamCollar.regularisedRest_properties`
* `QuantisationTheory.BVBFV.SeamRegularisation.regularisedRest_of_notMem`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

variable {k q : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin k)) S]
  [IsManifold (𝓡 k) ∞ S]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (k + 1)) M]
  [IsManifold (𝓡∂ (k + 1)) ∞ M]
  {seam : S → M} {V : Set M} {B : S × ℝ → M} {p : M → S} {t : M → ℝ} {δ δ' : ℝ}
  {R : (x : M × M) → TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x [⋀^Fin (q + 1)]→L[ℝ] ℝ}
  {R' : (x : M × M) →
    TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x [⋀^Fin (q + 1 + 1)]→L[ℝ] ℝ}
  {Ψ : (z : (S × S) × (ℝ × ℝ × ℝ)) →
    TangentSpace (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin (q + 1)]→L[ℝ] ℝ}

/-- The feet, heights and width of a pair with a width. -/
def baseCoordinates (p : M → S) (t : M → ℝ) (z : (M × M) × ℝ) : (S × S) × (ℝ × ℝ × ℝ) :=
  ((p z.1.1, p z.1.2), (t z.1.1, t z.1.2, z.2))

/-- The pairs of the collar within fifteen widths of the seam. -/
def cornerWindow (V : Set M) (t : M → ℝ) : Set ((M × M) × ℝ) :=
  {z | z.1.1 ∈ V ∧ z.1.2 ∈ V ∧ |t z.1.1| ≤ 15 * z.2 ∧ |t z.1.2| ≤ 15 * z.2}

open scoped Classical in
/-- **The regularised rest** of `R` with the base form `Ψ`. -/
def regularisedRest (V : Set M) (B : S × ℝ → M) (p : M → S) (t : M → ℝ)
    (R : (x : M × M) → TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x [⋀^Fin (q + 1)]→L[ℝ] ℝ)
    (Ψ : (z : (S × S) × (ℝ × ℝ × ℝ)) →
      TangentSpace (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin (q + 1)]→L[ℝ] ℝ)
    (z : (M × M) × ℝ) :
    TangentSpace (((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))).prod 𝓘(ℝ)) z [⋀^Fin (q + 1)]→L[ℝ] ℝ :=
  if z ∈ cornerWindow V t then Manifold.pullback _ _ (baseCoordinates p t) Ψ z
  else Manifold.pullback _ _ (squashWidth V B p t) R z

/-- A base form of `R` at heights below `δ`: smooth with differential the squashed `R'`, and the
squashed `R` where a height exceeds fifteen widths. -/
structure IsRestBase (B : S × ℝ → M) (δ : ℝ)
    (R : (x : M × M) → TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x [⋀^Fin (q + 1)]→L[ℝ] ℝ)
    (R' : (x : M × M) →
      TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x [⋀^Fin (q + 1 + 1)]→L[ℝ] ℝ)
    (Ψ : (z : (S × S) × (ℝ × ℝ × ℝ)) →
      TangentSpace (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin (q + 1)]→L[ℝ] ℝ) :
    Prop where
  smooth : IsSmoothFormOn (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
    {z : (S × S) × (ℝ × ℝ × ℝ) | z.2 ∈ heightDomain δ} Ψ
  extDeriv_eq : ∀ z : (S × S) × (ℝ × ℝ × ℝ), z.2 ∈ heightDomain δ →
    Manifold.extDeriv (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) Ψ z =
      Manifold.pullback _ _ (collarPoint B) R' z
  eq_of_far : ∀ z : (S × S) × (ℝ × ℝ × ℝ), z.2 ∈ heightDomain δ →
    15 * z.2.2.2 < |z.2.1| ∨ 15 * z.2.2.2 < |z.2.2.1| →
    Ψ z = Manifold.pullback _ _ (collarPoint B) R z

variable (h : IsSeamCollar (k := k) seam V B p t δ)

omit [IsManifold (𝓡 k) ∞ S] [IsManifold (𝓡∂ (k + 1)) ∞ M] in
/-- Off the window it is the squashed form. -/
theorem regularisedRest_of_notMem {z : (M × M) × ℝ} (hz : z ∉ cornerWindow V t) :
    regularisedRest V B p t R Ψ z = Manifold.pullback _ _ (squashWidth V B p t) R z :=
  if_neg hz

omit [IsManifold (𝓡 k) ∞ S] [IsManifold (𝓡∂ (k + 1)) ∞ M] in
include h in
/-- The coordinates are smooth on the collar. -/
theorem IsSeamCollar.contMDiffAt_baseCoordinates {z : (M × M) × ℝ} (hx : z.1.1 ∈ V)
    (hy : z.1.2 ∈ V) :
    ContMDiffAt (((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))).prod 𝓘(ℝ))
      (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) ∞ (baseCoordinates p t) z := by
  have hp : ∀ x ∈ V, ContMDiffAt (𝓡∂ (k + 1)) (𝓡 k) ∞ p x := fun x hx =>
    h.contMDiffOn_retraction.contMDiffAt (h.isOpen.mem_nhds hx)
  exact (((hp _ hx).comp z (contMDiffAt_fst.comp z contMDiffAt_fst)).prodMk
    ((hp _ hy).comp z (contMDiffAt_snd.comp z contMDiffAt_fst))).prodMk
    (((h.contMDiff_height _).comp z (contMDiffAt_fst.comp z contMDiffAt_fst)).prodMk_space
      (((h.contMDiff_height _).comp z (contMDiffAt_snd.comp z contMDiffAt_fst)).prodMk_space
        contMDiffAt_snd))

omit [IsManifold (𝓡 k) ∞ S] [IsManifold (𝓡∂ (k + 1)) ∞ M] in
include h in
/-- The heights of the collar are those of the base. -/
theorem IsSeamCollar.baseCoordinates_mem {z : (M × M) × ℝ} (hx : z.1.1 ∈ V) (hy : z.1.2 ∈ V)
    (hw : z.2 ∈ Ioo 0 (δ / 8)) : (baseCoordinates p t z).2 ∈ heightDomain δ :=
  ⟨(h.param_inverse _ hx).1, (h.param_inverse _ hy).1, hw⟩

omit [IsManifold (𝓡 k) ∞ S] [IsManifold (𝓡∂ (k + 1)) ∞ M] in
include h in
/-- On the collar the squashed form is read by the coordinates. -/
theorem IsSeamCollar.pullback_squashWidth_eq {r : ℕ}
    (R : (x : M × M) → TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x [⋀^Fin r]→L[ℝ] ℝ)
    {z : (M × M) × ℝ} (hx : z.1.1 ∈ V) (hy : z.1.2 ∈ V) (hw : z.2 ∈ Ioo 0 (δ / 8)) :
    Manifold.pullback (((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))).prod 𝓘(ℝ)) _ (squashWidth V B p t) R z =
      Manifold.pullback (((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))).prod 𝓘(ℝ))
        (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) (baseCoordinates p t)
        (Manifold.pullback _ _ (collarPoint B) R) z := by
  have heq : squashWidth V B p t =ᶠ[𝓝 z] fun y => collarPoint B (baseCoordinates p t y) := by
    filter_upwards [((h.isOpen.preimage (continuous_fst.comp continuous_fst)).inter
      (h.isOpen.preimage (continuous_snd.comp continuous_fst))).mem_nhds
        (show z ∈ _ ∩ _ from ⟨hx, hy⟩)] with y hy'
    exact Prod.ext (if_pos hy'.1) (if_pos hy'.2)
  rw [Manifold.pullback_eq_of_eventuallyEq R heq]
  exact (pullback_pullback_at (g := baseCoordinates p t) (h := collarPoint B)
    ((h.contMDiffAt_collarPoint (h.baseCoordinates_mem hx hy hw)).mdifferentiableAt (by simp))
    ((h.contMDiffAt_baseCoordinates hx hy).mdifferentiableAt (by simp)) R).symm

variable [CompactSpace S] [T2Space M]

include h in
/-- **The regularised rest is smooth** on all pairs at small widths, with differential the squashed
one. -/
theorem IsSeamCollar.regularisedRest_properties (hR : IsSeamRegular seam t R R')
    (hδ' : δ' ∈ Ioc 0 δ) (hΨ : IsRestBase B δ' R R' Ψ) :
    IsSmoothFormOn (((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))).prod 𝓘(ℝ))
        {z : (M × M) × ℝ | z.2 ∈ Ioo 0 (δ' / 32)} (regularisedRest V B p t R Ψ) ∧
      ∀ z : (M × M) × ℝ, z.2 ∈ Ioo 0 (δ' / 32) →
        Manifold.extDeriv (((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))).prod 𝓘(ℝ))
          (regularisedRest V B p t R Ψ) z =
          Manifold.pullback _ _ (squashWidth V B p t) R' z := by
  obtain ⟨hK, hKV, -, -⟩ := h.middle_properties
  have hcs := hΨ.smooth
  have hw8 : ∀ {z : (M × M) × ℝ}, z.2 ∈ Ioo 0 (δ' / 32) → z.2 ∈ Ioo 0 (δ / 8) := fun hz =>
    ⟨hz.1, by linarith [hz.1, hz.2, hδ'.2]⟩
  suffices hloc : ∀ z : (M × M) × ℝ, z.2 ∈ Ioo 0 (δ' / 32) → ∃ O, IsOpen O ∧ z ∈ O ∧
      IsSmoothFormOn (((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))).prod 𝓘(ℝ)) O
        (regularisedRest V B p t R Ψ) ∧
      Manifold.extDeriv (((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))).prod 𝓘(ℝ))
        (regularisedRest V B p t R Ψ) z =
          Manifold.pullback _ _ (squashWidth V B p t) R' z from
    ⟨fun z hz => let ⟨_, _, hzO, hs, _⟩ := hloc z hz; hs z hzO,
      fun z hz => let ⟨_, _, _, _, hd⟩ := hloc z hz; hd⟩
  have hc1 : Continuous fun z : (M × M) × ℝ => z.1.1 := continuous_fst.comp continuous_fst
  have hc2 : Continuous fun z : (M × M) × ℝ => z.1.2 := continuous_snd.comp continuous_fst
  have ht := h.contMDiff_height.continuous
  have hW : IsOpen {z : (M × M) × ℝ | z.2 ∈ Ioo 0 (δ' / 32)} :=
    isOpen_Ioo.preimage continuous_snd
  have hVV : IsOpen ((fun z : (M × M) × ℝ => z.1.1) ⁻¹' V ∩
      (fun z : (M × M) × ℝ => z.1.2) ⁻¹' V) :=
    (h.isOpen.preimage hc1).inter (h.isOpen.preimage hc2)
  intro z hz
  by_cases hV : z.1.1 ∈ V ∧ z.1.2 ∈ V ∧ |t z.1.1| < δ' ∧ |t z.1.2| < δ'
  · have hO : IsOpen ((((fun z : (M × M) × ℝ => z.1.1) ⁻¹' V ∩
        (fun z : (M × M) × ℝ => z.1.2) ⁻¹' V) ∩ {z | z.2 ∈ Ioo 0 (δ' / 32)}) ∩
        ({z | |t z.1.1| < δ'} ∩ {z | |t z.1.2| < δ'})) :=
      (hVV.inter hW).inter ((isOpen_lt (ht.comp hc1).abs continuous_const).inter
        (isOpen_lt (ht.comp hc2).abs continuous_const))
    set O := (((fun z : (M × M) × ℝ => z.1.1) ⁻¹' V ∩
        (fun z : (M × M) × ℝ => z.1.2) ⁻¹' V) ∩ {z | z.2 ∈ Ioo 0 (δ' / 32)}) ∩
        ({z | |t z.1.1| < δ'} ∩ {z | |t z.1.2| < δ'})
    have hzO : z ∈ O := ⟨⟨⟨hV.1, hV.2.1⟩, hz⟩, hV.2.2.1, hV.2.2.2⟩
    have hbase : ∀ y ∈ O, ContMDiffAt _ _ ∞ (baseCoordinates p t) y := fun y hy =>
      h.contMDiffAt_baseCoordinates hy.1.1.1 hy.1.1.2
    have hmaps : MapsTo (baseCoordinates p t) O
        {b : (S × S) × (ℝ × ℝ × ℝ) | b.2 ∈ heightDomain δ'} := fun y hy =>
      ⟨hy.2.1, hy.2.2, hy.1.2.1, show y.2 < δ' / 8 by
        linarith [show 0 < y.2 from hy.1.2.1, show y.2 < δ' / 32 from hy.1.2.2]⟩
    have he : ∀ y ∈ O, regularisedRest V B p t R Ψ y =
        Manifold.pullback _ _ (baseCoordinates p t) Ψ y := fun y hy => by
      by_cases hwin : y ∈ cornerWindow V t
      · exact if_pos hwin
      · rw [regularisedRest, if_neg hwin,
          h.pullback_squashWidth_eq R hy.1.1.1 hy.1.1.2 (hw8 hy.1.2)]
        refine pullback_apply_congr (hΨ.eq_of_far (baseCoordinates p t y) (hmaps hy) ?_).symm
        by_contra hc
        simp only [not_or, not_lt] at hc
        exact hwin ⟨hy.1.1.1, hy.1.1.2, hc.1, hc.2⟩
    refine ⟨O, hO, hzO, (hcs.pullback hO hbase hmaps).congr hO he, ?_⟩
    rw [extDeriv_congr_of_eqOn hO he hzO, hcs.extDeriv_pullback hO hbase hmaps hzO,
      h.pullback_squashWidth_eq R' hzO.1.1.1 hzO.1.1.2 (hw8 hz)]
    exact pullback_apply_congr (hΨ.extDeriv_eq _ (hmaps hzO))
  set K₂ : Set ((M × M) × ℝ) :=
    ((fun z : (M × M) × ℝ => z.1.1) ⁻¹' (B '' (univ ×ˢ Icc (-(δ / 2)) (δ / 2))) ∩
      (fun z : (M × M) × ℝ => z.1.2) ⁻¹' (B '' (univ ×ˢ Icc (-(δ / 2)) (δ / 2)))) ∩
      ({z | |t z.1.1| ≤ 15 * z.2} ∩ {z | |t z.1.2| ≤ 15 * z.2})
  have hK₂ : IsClosed K₂ := ((hK.preimage hc1).inter (hK.preimage hc2)).inter
    ((isClosed_le (ht.comp hc1).abs (continuous_const.mul continuous_snd)).inter
      (isClosed_le (ht.comp hc2).abs (continuous_const.mul continuous_snd)))
  have hO : IsOpen (K₂ᶜ ∩ {z : (M × M) × ℝ | z.2 ∈ Ioo 0 (δ' / 32)}) :=
    hK₂.isOpen_compl.inter hW
  have hzK : z ∉ K₂ := fun hK' => hV ⟨hKV hK'.1.1, hKV hK'.1.2,
    by linarith [show |t z.1.1| ≤ 15 * z.2 from hK'.2.1, hz.1, hz.2],
    by linarith [show |t z.1.2| ≤ 15 * z.2 from hK'.2.2, hz.1, hz.2]⟩
  have hin : ∀ {x : M}, x ∈ V → |t x| ≤ δ / 2 →
      x ∈ B '' (univ ×ˢ Icc (-(δ / 2)) (δ / 2)) := fun {x} hx hle =>
    ⟨(p x, t x), ⟨trivial, abs_le.1 hle⟩, (h.param_inverse x hx).2⟩
  have hnot : ∀ y ∈ K₂ᶜ ∩ {z : (M × M) × ℝ | z.2 ∈ Ioo 0 (δ' / 32)},
      y ∉ cornerWindow V t := fun y hy hwin => by
    have hy2 : y.2 < δ' / 32 := hy.2.2
    exact hy.1 ⟨⟨hin hwin.1 (by linarith [hwin.2.2.1, hy.2.1, hδ'.2]),
      hin hwin.2.1 (by linarith [hwin.2.2.2, hy.2.1, hδ'.2])⟩, hwin.2.2⟩
  have hsq : ∃ O', IsOpen O' ∧ z ∈ O' ∧
      IsSmoothFormOn (((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))).prod 𝓘(ℝ)) O'
        (Manifold.pullback _ _ (squashWidth V B p t) R) ∧
      ∀ z' ∈ O', Manifold.extDeriv (((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))).prod 𝓘(ℝ))
        (Manifold.pullback _ _ (squashWidth V B p t) R) z' =
          Manifold.pullback _ _ (squashWidth V B p t) R' z' := by
    by_cases hVz : z.1.1 ∈ V ∧ z.1.2 ∈ V
    · obtain ⟨hs₀, hd₀⟩ := h.isSmoothFormOn_pullback_collarPoint hR
      have hO' : IsOpen (((fun z : (M × M) × ℝ => z.1.1) ⁻¹' V ∩
          (fun z : (M × M) × ℝ => z.1.2) ⁻¹' V) ∩ ({z | z.2 ∈ Ioo 0 (δ' / 32)} ∩
          ({z | z.2 < |t z.1.1|} ∪ {z | z.2 < |t z.1.2|}))) :=
        hVV.inter (hW.inter ((isOpen_lt continuous_snd (ht.comp hc1).abs).union
          (isOpen_lt continuous_snd (ht.comp hc2).abs)))
      set O' := ((fun z : (M × M) × ℝ => z.1.1) ⁻¹' V ∩
          (fun z : (M × M) × ℝ => z.1.2) ⁻¹' V) ∩ ({z | z.2 ∈ Ioo 0 (δ' / 32)} ∩
          ({z | z.2 < |t z.1.1|} ∪ {z | z.2 < |t z.1.2|}))
      have hzO' : z ∈ O' := by
        refine ⟨hVz, hz, ?_⟩
        by_contra hc
        simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hc
        exact hV ⟨hVz.1, hVz.2, by linarith [hc.1, hz.1, hz.2], by linarith [hc.2, hz.1, hz.2]⟩
      have hbase : ∀ y ∈ O', ContMDiffAt _ _ ∞ (baseCoordinates p t) y := fun y hy =>
        h.contMDiffAt_baseCoordinates hy.1.1 hy.1.2
      have hmaps : MapsTo (baseCoordinates p t) O' (offCorner S δ) := fun y hy =>
        ⟨h.baseCoordinates_mem hy.1.1 hy.1.2 (hw8 hy.2.1), Or.inr hy.2.2⟩
      have he : ∀ y ∈ O', Manifold.pullback _ _ (squashWidth V B p t) R y =
          Manifold.pullback _ _ (baseCoordinates p t)
            (Manifold.pullback (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) _ (collarPoint B) R) y :=
        fun y hy => h.pullback_squashWidth_eq R hy.1.1 hy.1.2 (hw8 hy.2.1)
      refine ⟨O', hO', hzO', (hs₀.pullback hO' hbase hmaps).congr hO' he, fun y hy => ?_⟩
      rw [extDeriv_congr_of_eqOn hO' he hy, hs₀.extDeriv_pullback hO' hbase hmaps hy,
        h.pullback_squashWidth_eq R' hy.1.1 hy.1.2 (hw8 hy.2.1)]
      exact pullback_apply_congr (hd₀ _ (hmaps hy))
    · exact h.exists_nhds_pullback_squashWidth hR (hw8 hz) (not_and_or.1 hVz)
  obtain ⟨O', hO', hzO', hs, hd⟩ := hsq
  have he : ∀ y ∈ O' ∩ (K₂ᶜ ∩ {z : (M × M) × ℝ | z.2 ∈ Ioo 0 (δ' / 32)}),
      regularisedRest V B p t R Ψ y = Manifold.pullback _ _ (squashWidth V B p t) R y :=
    fun y hy => if_neg (hnot y hy.2)
  refine ⟨_, hO'.inter hO, ⟨hzO', hzK, hz⟩,
    (hs.mono inter_subset_left).congr (hO'.inter hO) he, ?_⟩
  rw [extDeriv_congr_of_eqOn (hO'.inter hO) he ⟨hzO', hzK, hz⟩, hd z hzO']

end QuantisationTheory.BVBFV.SeamRegularisation
