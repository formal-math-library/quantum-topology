/-
Reparametrising the bands of a framed link lengthwise.
-/
import Canon.Lemmas.Analysis.PeriodicReparam
import Canon.Lemmas.Skein.CableInvariance

/-!
# Reparametrising bands lengthwise

The bands of a family `b` are run through by the first variable, of period `1`.  A change of this
variable by smooth maps `ρ i` with positive derivative and `ρ i (x + 1) = ρ i x + 1` gives a
family of bands with the same bands.  Such changes of parameter exist with a prescribed piece:
this is how a lengthwise piece of a band, given with some parametrisation, is made a piece which
is run through at constant speed, as local statements about straight strips require.

## Main results

* `Skein.IsBandFamily.comp_lengthwise`: the reparametrised maps form a family of bands.
* `Skein.bandSet_comp_lengthwise`, `Skein.band_comp_lengthwise`: it sweeps out the same set, band
  by band.
* `Skein.IsBandFamily.exists_lengthwise_window`: on a window `[lo i, hi i]` of each band the
  change of parameter can be prescribed, `ρ i = φ i`; it is the identity on the rest of a period,
  so that windows of one band can be treated one after the other.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The differential of `(s, t) ↦ (ρ s, t)` is injective where the derivative of `ρ` does not
vanish. -/
theorem injective_fderiv_prodMap_id {ρ : ℝ → ℝ} {p : ℝ × ℝ} (hρ : DifferentiableAt ℝ ρ p.1)
    (h : deriv ρ p.1 ≠ 0) :
    Function.Injective (fderiv ℝ (fun q : ℝ × ℝ => (ρ q.1, q.2)) p) := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => ρ q.1)
      (deriv ρ p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    have h2 := hρ.hasDerivAt.hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    have h3 : (ContinuousLinearMap.toSpanSingleton ℝ (deriv ρ p.1)).comp
        (ContinuousLinearMap.fst ℝ ℝ ℝ) = deriv ρ p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ := by
      ext <;> simp [mul_comm]
    rw [← h3]
    exact h2
  have hd : HasFDerivAt (fun q : ℝ × ℝ => (ρ q.1, q.2))
      ((deriv ρ p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    h1.prodMk hasFDerivAt_snd
  rw [hd.fderiv]
  intro v w hvw
  simp only [ContinuousLinearMap.prod_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, Prod.mk.injEq] at hvw
  exact Prod.ext (mul_left_cancel₀ h hvw.1) hvw.2

/-- **Reparametrising the bands lengthwise.**  Let `b` be a family of bands and let the maps
`ρ i` of the line be smooth with positive derivative and commute with the translation by `1`.
Then the maps `(s, t) ↦ b i (ρ i s, t)` form a family of bands. -/
theorem IsBandFamily.comp_lengthwise {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    {ρ : Fin n → ℝ → ℝ} (hρ : ∀ i, ContDiff ℝ ∞ (ρ i))
    (hper : ∀ i x, ρ i (x + 1) = ρ i x + 1) (hder : ∀ i x, 0 < deriv (ρ i) x) :
    IsBandFamily I fun i p => b i (ρ i p.1, p.2) := by
  refine ⟨fun i => ?_, fun i s t => ?_, fun i s t ht => ?_, fun i j s t s' t' ht ht' heq => ?_,
    fun i s t ht => hb.2.2.2.2 i _ t ht⟩
  · exact (hb.1 i).comp (contMDiff_iff_contDiff.2 (((hρ i).comp contDiff_fst).prodMk contDiff_snd))
  · simp only [hper i s]
    exact hb.2.1 i _ t
  · exact injective_mfderiv_comp_of_injective (g := fun q : ℝ × ℝ => (ρ i q.1, q.2)) (hb.1 i)
      (s, t) ((((hρ i).differentiable (by simp)).comp differentiable_fst).prodMk
        differentiable_snd).differentiableAt (hb.2.2.1 i (ρ i s) t ht)
      (injective_fderiv_prodMap_id ((hρ i).differentiable (by simp) _) (hder i s).ne')
  · obtain ⟨hij, htt, k, hk⟩ := hb.2.2.2.1 i j (ρ i s) t (ρ j s') t' ht ht' heq
    subst hij
    refine ⟨rfl, htt, k, ?_⟩
    refine (strictMono_of_deriv_pos (hder i)).injective ?_
    rw [hk, SmoothReparam.apply_add_intCast (hper i)]

omit [TopologicalSpace M] in
/-- Reparametrising a band lengthwise does not change the band as a set. -/
theorem band_comp_lengthwise {n : ℕ} (b : Fin n → ℝ × ℝ → M) {ρ : Fin n → ℝ → ℝ}
    (hρ : ∀ i, Continuous (ρ i)) (hper : ∀ i x, ρ i (x + 1) = ρ i x + 1) (i : Fin n) :
    band (fun i p => b i (ρ i p.1, p.2)) i = band b i := by
  ext x
  constructor
  · rintro ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
    exact ⟨(ρ i s, t), ⟨mem_univ _, ht⟩, rfl⟩
  · rintro ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
    obtain ⟨s', rfl⟩ := SmoothReparam.surjective_of_add_one (hρ i) (hper i) s
    exact ⟨(s', t), ⟨mem_univ _, ht⟩, rfl⟩

omit [TopologicalSpace M] in
/-- Reparametrising the bands lengthwise does not change the set swept out. -/
theorem bandSet_comp_lengthwise {n : ℕ} (b : Fin n → ℝ × ℝ → M) {ρ : Fin n → ℝ → ℝ}
    (hρ : ∀ i, Continuous (ρ i)) (hper : ∀ i x, ρ i (x + 1) = ρ i x + 1) :
    bandSet (fun i p => b i (ρ i p.1, p.2)) = bandSet b := by
  ext x
  simp only [bandSet, mem_ofPred_eq]
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨i, ρ i s, t, ht, rfl⟩
  · rintro ⟨i, s, t, ht, rfl⟩
    obtain ⟨s', rfl⟩ := SmoothReparam.surjective_of_add_one (hρ i) (hper i) s
    exact ⟨i, s', t, ht, rfl⟩

/-- **A prescribed lengthwise window on each band.**  Let `b` be a family of bands.  For each
band let `φ i` be smooth with positive derivative on the window `[lo i, hi i]`, and let an
interval `(c i, d i)` of length at most `1` contain the window and its image under `φ i`.  Then
there are changes of parameter `ρ i`, smooth with positive derivative and commuting with the
translation by `1`, which are `φ i` on the window and the identity on the rest `[d i, c i + 1]`
of the period, and the maps `(s, t) ↦ b i (ρ i s, t)` form a family of bands sweeping out the
same set.  In particular the new `i`-th band is `(s, t) ↦ b i (φ i s, t)` on its window and is
the old one on `[d i, c i + 1]`. -/
theorem IsBandFamily.exists_lengthwise_window {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b) {φ : Fin n → ℝ → ℝ} {lo hi c d : Fin n → ℝ}
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hder : ∀ i, ∀ x ∈ Icc (lo i) (hi i), 0 < deriv (φ i) x)
    (hc : ∀ i, c i < lo i) (hlh : ∀ i, lo i ≤ hi i) (hd : ∀ i, hi i < d i)
    (hdc : ∀ i, d i ≤ c i + 1) (hcφ : ∀ i, c i < φ i (lo i)) (hφd : ∀ i, φ i (hi i) < d i) :
    ∃ ρ : Fin n → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (ρ i)) ∧ (∀ i x, 0 < deriv (ρ i) x) ∧
      (∀ i x, ρ i (x + 1) = ρ i x + 1) ∧ (∀ i, ∀ x ∈ Icc (lo i) (hi i), ρ i x = φ i x) ∧
      (∀ i, ∀ x ∈ Icc (d i) (c i + 1), ρ i x = x) ∧
      IsBandFamily I (fun i p => b i (ρ i p.1, p.2)) ∧
      bandSet (fun i p => b i (ρ i p.1, p.2)) = bandSet b := by
  choose ρ hρ hρpos hρper hρφ hρid using fun i =>
    SmoothReparam.exists_periodic_eq_on_Icc (hφ i) (hder i) (hc i) (hlh i) (hd i) (hdc i) (hcφ i)
      (hφd i)
  exact ⟨ρ, hρ, hρpos, hρper, hρφ, hρid, hb.comp_lengthwise hρ hρper hρpos,
    bandSet_comp_lengthwise b (fun i => (hρ i).continuous) hρper⟩

end Skein
