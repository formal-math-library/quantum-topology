/-
Almost every translation in a chart makes a moving curve transverse to a fixed curve there.
-/
import Canon.Lemmas.Reidemeister.ParametricTransversality
import Canon.Lemmas.Skein.Homotopy.WholeChart
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Generic translations in a chart

In a whole-space chart `ψ` with inverse `g`, a moving curve `G` translated by `v` reads
`g ∘ G + v`.  The map `(v, q, s) ↦ g (G q) + v - g (c s)` is onto in the direction of `v`, so for
almost every `v` its zeros are nondegenerate: the translated curve meets `c` transversely.

## Main results

* `Skein.Transparency.ae_transverse_translation`: almost every translation is transverse.
-/

open Set Filter Topology Function MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Transparency

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The differential of a whole-space chart is injective at every point. -/
theorem injective_mfderiv_wholeChart {o : Manifold.Orientation I M} {ψ : E3 → M} {g : M → E3}
    (h : Homotopy.IsWholeChart o ψ g) (z : E3) :
    Injective (mfderiv 𝓘(ℝ, E3) I ψ z : E3 →L[ℝ] E) := by
  obtain ⟨A, hA, -⟩ := h.preserves z
  have e : ⇑(mfderiv 𝓘(ℝ, E3) I ψ z : E3 →L[ℝ] E) = ⇑A := funext fun v => (hA v).symm
  rw [e]
  exact A.injective

/-- An injective linear map after a difference of two maps of the factors is injective. -/
theorem injective_coprod_of_injective_sub {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {T : F →L[ℝ] G} (hT : Injective T)
    {A : ℝ × ℝ →L[ℝ] F} {B : ℝ →L[ℝ] F}
    (h : Injective (A.comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ) -
      B.comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ))) :
    Injective ((T.comp A).coprod (-(T.comp B))) := fun x y hxy => h <| hT <| by
  simpa [sub_eq_add_neg] using hxy

/-- **Almost every translation is transverse.**  Let `ψ` be a whole-space chart with inverse `g`,
`G` a moving curve and `c` a fixed one.  For almost every vector `v`, wherever the translated
curve `q ↦ ψ (g (G q) + v)` meets `c` inside the chart, every map agreeing with it near the
meeting is transverse to `c` there. -/
theorem ae_transverse_translation {o : Manifold.Orientation I M} {ψ : E3 → M} {g : M → E3}
    (h : Homotopy.IsWholeChart o ψ g) {G : ℝ × ℝ → M} {c : ℝ → M}
    (hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ G) (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) :
    ∀ᵐ v : E3 ∂volume, ∀ (q : ℝ × ℝ) (s : ℝ), G q ∈ range ψ → c s ∈ range ψ →
      g (G q) + v = g (c s) → ∀ Gv : ℝ × ℝ → M, (Gv =ᶠ[𝓝 q] fun p => ψ (g (G p) + v)) →
        Injective ((mfderiv 𝓘(ℝ, ℝ × ℝ) I Gv q : ℝ × ℝ →L[ℝ] E).coprod
          (-(mfderiv 𝓘(ℝ, ℝ) I c s : ℝ →L[ℝ] E))) := by
  set a : ℝ × ℝ → E3 := fun q => g (G q) with ha
  set b : ℝ → E3 := fun s => g (c s) with hb
  set U : Set (ℝ × ℝ) := G ⁻¹' range ψ with hU
  set V : Set ℝ := c ⁻¹' range ψ with hV
  have hUo : IsOpen U := h.isOpen_range.preimage hG.continuous
  have hVo : IsOpen V := h.isOpen_range.preimage hc.continuous
  have has : ContDiffOn ℝ ∞ a U :=
    contMDiffOn_iff_contDiffOn.1 (h.contMDiffOn.comp hG.contMDiffOn fun q hq => hq)
  have hbs : ContDiffOn ℝ ∞ b V := h.contDiffOn_comp hc
  let f : E3 × ((ℝ × ℝ) × ℝ) → E3 := fun z => a z.2.1 + z.1 - b z.2.2
  set Ω : Set (E3 × ((ℝ × ℝ) × ℝ)) := univ ×ˢ (U ×ˢ V) with hΩ
  have hΩo : IsOpen Ω := isOpen_univ.prod (hUo.prod hVo)
  have hf : ContDiffOn ℝ 1 f Ω :=
    (((has.comp (contDiff_fst.comp contDiff_snd).contDiffOn fun z hz => hz.2.1).add
      contDiff_fst.contDiffOn).sub
      (hbs.comp (contDiff_snd.comp contDiff_snd).contDiffOn fun z hz => hz.2.2)).of_le (by simp)
  have hfd : ∀ z ∈ Ω, HasFDerivAt f (fderiv ℝ f z) z := fun z hz =>
    ((hf.differentiableOn (by norm_num)).differentiableAt (hΩo.mem_nhds hz)).hasFDerivAt
  have hsurj : ∀ z ∈ Ω, f z = 0 →
      Surjective (fderiv ℝ f z ∘L ContinuousLinearMap.inl ℝ E3 ((ℝ × ℝ) × ℝ)) := by
    rintro ⟨v, x⟩ hz -
    have h1 : HasFDerivAt (fun w => f (w, x))
        (fderiv ℝ f (v, x) ∘L ContinuousLinearMap.inl ℝ E3 ((ℝ × ℝ) × ℝ)) v :=
      HasFDerivAt.comp (g := f) v (hfd (v, x) hz) (hasFDerivAt_prodMk_left (𝕜 := ℝ) v x)
    have h2 : HasFDerivAt (fun w => f (w, x)) (ContinuousLinearMap.id ℝ E3) v :=
      ((hasFDerivAt_id v).const_add (a x.1)).sub_const (b x.2)
    rw [h1.unique h2]
    exact surjective_id
  have hae := ParamTransversality.ae_injective_fderiv_inr (volume : Measure E3) hΩo hf
    (by simp) hsurj
  filter_upwards [hae] with v hv q s hq hs he Gv hGv
  have hz : (v, (q, s)) ∈ Ω := ⟨mem_univ _, hq, hs⟩
  have hf0 : f (v, (q, s)) = 0 := by
    show a q + v - b s = 0
    rw [show a q + v = b s from he, sub_self]
  have hda : HasFDerivAt a (fderiv ℝ a q) q :=
    ((has.differentiableOn (by simp)).differentiableAt (hUo.mem_nhds hq)).hasFDerivAt
  have hdb : HasFDerivAt b (fderiv ℝ b s) s :=
    ((hbs.differentiableOn (by simp)).differentiableAt (hVo.mem_nhds hs)).hasFDerivAt
  have h1 : HasFDerivAt (fun x => f (v, x))
      (fderiv ℝ f (v, (q, s)) ∘L ContinuousLinearMap.inr ℝ E3 ((ℝ × ℝ) × ℝ)) (q, s) :=
    (hfd _ hz).comp (q, s) (hasFDerivAt_prodMk_right (𝕜 := ℝ) v (q, s))
  have h2 := ((hda.comp (q, s) (hasFDerivAt_fst (𝕜 := ℝ) (p := (q, s)))).add_const v).sub
    (hdb.comp (q, s) (hasFDerivAt_snd (𝕜 := ℝ) (p := (q, s))))
  have hinj := hv (q, s) hz hf0
  rw [h1.unique h2] at hinj
  let T : E3 → (E3 →L[ℝ] E) := fun z => mfderiv 𝓘(ℝ, E3) I ψ z
  have eG : (mfderiv 𝓘(ℝ, ℝ × ℝ) I Gv q : ℝ × ℝ →L[ℝ] E) =
      (T (a q + v)).comp (fderiv ℝ a q) := by
    rw [hGv.mfderiv_eq]
    have hc1 := mfderiv_comp q (g := ψ) (f := fun p => a p + v)
      (h.contMDiff.mdifferentiableAt (by simp)) (hda.add_const v).differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, (hda.add_const v).fderiv] at hc1
    exact hc1
  have ec : (mfderiv 𝓘(ℝ, ℝ) I c s : ℝ →L[ℝ] E) = (T (b s)).comp (fderiv ℝ b s) := by
    have hev : c =ᶠ[𝓝 s] fun t => ψ (b t) := by
      filter_upwards [hVo.mem_nhds hs] with t ht
      exact (h.apply_inv ht).symm
    rw [hev.mfderiv_eq]
    have hc1 := mfderiv_comp s (g := ψ) (f := b)
      (h.contMDiff.mdifferentiableAt (by simp)) hdb.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv] at hc1
    exact hc1
  rw [eG, ec, show a q + v = b s from he]
  exact injective_coprod_of_injective_sub (G := E) (T := T (b s))
    (injective_mfderiv_wholeChart h (b s)) hinj

end Skein.Transparency
