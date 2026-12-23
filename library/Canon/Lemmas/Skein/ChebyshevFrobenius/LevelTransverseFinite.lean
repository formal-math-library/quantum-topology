/-
A level curve of an annulus which is transverse to finitely many simple closed curves.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.LevelTransverse

/-!
# A level curve of an annulus transverse to finitely many simple closed curves

Let `τ` be an embedded annulus of a surface `S` and `c i`, `i : Fin n`, smooth simple closed
curves of `S`.  For each of the curves the levels `v` at which the level curve `τ (·, v)` meets
the curve without being transverse to it are critical values of the height of the curve in the
annulus, hence form a null set; a finite union of null sets is null, so some level `|v| < 1` has a
level curve transverse to every one of the curves wherever it meets them.

## Main results

* `Skein.KCF.exists_level_forall_isTransverseAt`: the statement.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.KCF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- **Sard's theorem for the levels of an annulus and finitely many curves.**  Some level curve
`τ (·, v)`, `|v| < 1`, of an annulus `τ` in a surface is transverse to each of finitely many
simple closed curves `c i` wherever it meets them: the levels that fail for one curve are
critical values of its height in the annulus, a null set. -/
theorem exists_level_forall_isTransverseAt (hE : Module.finrank ℝ E = 2) {τ : ℝ × ℝ → S}
    (hτ : IsBandFamily I (fun _ : Fin 1 => τ)) {n : ℕ} {c : Fin n → ℝ → S}
    (hc : ∀ i, IsLoop I (c i)) :
    ∃ v : ℝ, |v| < 1 ∧
      ∀ i t t', τ (t, v) = c i t' → IsTransverseAt I (fun t => τ (t, v)) (c i) t t' := by
  classical
  obtain ⟨hsm, -, himm, hinj, -⟩ := hτ
  -- the height of `c i` in the band
  let u : Fin n → ℝ → ℝ := fun i t' =>
    if h : ∃ v, |v| < 1 ∧ ∃ t, τ (t, v) = c i t' then h.choose else 0
  have hu : ∀ i t' t v, |v| < 1 → τ (t, v) = c i t' → u i t' = v := by
    intro i t' t v hv h
    have hex : ∃ v, |v| < 1 ∧ ∃ t, τ (t, v) = c i t' := ⟨v, hv, t, h⟩
    obtain ⟨hv', t₁, h₁⟩ := hex.choose_spec
    have hut : u i t' = hex.choose := dif_pos hex
    rw [hut]
    exact (hinj 0 0 t₁ hex.choose t v hv'.le hv.le (h₁.trans h.symm)).2.1
  -- the parameters of `c i` at which some level curve is not transverse to `c i`
  let s : Fin n → Set ℝ := fun i =>
    {t' | ∃ t v, |v| < 1 ∧ τ (t, v) = c i t' ∧ ¬ IsTransverseAt I (fun t => τ (t, v)) (c i) t t'}
  have hs : ∀ i, ∀ x ∈ s i, HasFDerivWithinAt (u i) (0 : ℝ →L[ℝ] ℝ) (s i) x := by
    rintro i x ⟨t₀, v₀, hv₀, h, hnt⟩
    obtain ⟨w, hw, hev⟩ := exists_hasDerivAt_zero_of_not_isTransverseAt hE (hsm 0)
      (hc i).contMDiff hv₀ (himm 0 t₀ v₀ hv₀.le) h hnt
    have huw : u i =ᶠ[𝓝 x] w := by
      filter_upwards [hev] with t' ht'
      obtain ⟨h1, t, h2⟩ := ht'
      exact hu i t' t (w t') h1 h2
    have hux : HasDerivAt (u i) 0 x := hw.congr_of_eventuallyEq huw
    simpa using hux.hasFDerivAt.hasFDerivWithinAt
  have hnull : MeasureTheory.volume (⋃ i, u i '' s i) = 0 :=
    (MeasureTheory.measure_iUnion_null_iff).2 fun i =>
      MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero MeasureTheory.volume (hs i)
        (fun x _ => by simp)
  have hnot : ¬ Ioo (-1 : ℝ) 1 ⊆ ⋃ i, u i '' s i := by
    intro hsub
    have h0 := MeasureTheory.measure_mono_null hsub hnull
    rw [Real.volume_Ioo] at h0
    norm_num at h0
  obtain ⟨v, hv, hvs⟩ := not_subset.1 hnot
  have hv' : |v| < 1 := abs_lt.2 hv
  refine ⟨v, hv', fun i t t' h => ?_⟩
  by_contra hnt
  exact hvs (mem_iUnion.2 ⟨i, t', ⟨t, v, hv', h, hnt⟩, hu i t' t v hv' h⟩)

end Skein.KCF
