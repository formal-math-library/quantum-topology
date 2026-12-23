/-
Reparametrising the bands of a framed link lengthwise, by an amount depending on the position
across the band.
-/
import Canon.Lemmas.Skein.BandLengthwise

/-!
# Shearing bands lengthwise

The bands of a family `b` are run through by the first variable, of period `1`, and crossed by
the second one.  `Skein.IsBandFamily.comp_lengthwise` changes the first variable by a map of the
line.  Here the change of the first variable may also depend on the second one: for smooth
functions `S i` of both variables with `S i (s + 1, t) = S i (s, t) + 1` and positive derivative
in the first variable, the maps `(s, t) ↦ b i (S i (s, t), t)` again form a family of bands,
with the same bands.  Each arc across a band is kept as a whole, but the arcs are sheared along
the band.

## Main results

* `Skein.IsBandFamily.comp_lengthwise_shear`: the sheared maps form a family of bands.
* `Skein.bandSet_comp_lengthwise_shear`: it sweeps out the same set.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A function of two variables whose derivative in the first variable is positive is strictly
increasing in the first variable. -/
theorem strictMono_prodMk_left_of_fderiv_pos {S : ℝ × ℝ → ℝ} (hS : Differentiable ℝ S)
    (hder : ∀ s t, 0 < fderiv ℝ S (s, t) (1, 0)) (t : ℝ) : StrictMono fun x => S (x, t) :=
  strictMono_of_deriv_pos fun s => by
    have h : HasDerivAt (fun x => S (x, t)) (fderiv ℝ S (s, t) (1, 0)) s :=
      (hS (s, t)).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
    rw [h.deriv]
    exact hder s t

/-- The differential of `(s, t) ↦ (S (s, t), t)` is injective where the derivative of `S` in the
first variable does not vanish. -/
theorem injective_fderiv_lengthwiseShear {S : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hS : DifferentiableAt ℝ S p) (h : fderiv ℝ S p (1, 0) ≠ 0) :
    Function.Injective (fderiv ℝ (fun q : ℝ × ℝ => (S q, q.2)) p) := by
  have hd : HasFDerivAt (fun q : ℝ × ℝ => (S q, q.2))
      ((fderiv ℝ S p).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    hS.hasFDerivAt.prodMk hasFDerivAt_snd
  rw [hd.fderiv]
  intro v w hvw
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_snd', Prod.mk.injEq] at hvw
  obtain ⟨h1, h2⟩ := hvw
  have h3 : v - w = (v.1 - w.1) • ((1 : ℝ), (0 : ℝ)) := by
    ext <;> simp [h2]
  have h4 : (v.1 - w.1) * fderiv ℝ S p (1, 0) = 0 := by
    rw [← smul_eq_mul, ← map_smul, ← h3, map_sub, h1, sub_self]
  exact Prod.ext (sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_right h)) h2

/-- **Shearing the bands lengthwise.**  Let `b` be a family of bands and let the functions `S i`
of two variables be smooth, with positive derivative in the first variable and
`S i (s + 1, t) = S i (s, t) + 1`.  Then the maps `(s, t) ↦ b i (S i (s, t), t)` form a family of
bands. -/
theorem IsBandFamily.comp_lengthwise_shear {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b) {S : Fin n → ℝ × ℝ → ℝ} (hS : ∀ i, ContDiff ℝ ∞ (S i))
    (hper : ∀ i s t, S i (s + 1, t) = S i (s, t) + 1)
    (hder : ∀ i s t, 0 < fderiv ℝ (S i) (s, t) (1, 0)) :
    IsBandFamily I fun i p => b i (S i p, p.2) := by
  have hdiff : ∀ i, Differentiable ℝ (S i) := fun i => (hS i).differentiable (by simp)
  refine ⟨fun i => ?_, fun i s t => ?_, fun i s t ht => ?_, fun i j s t s' t' ht ht' heq => ?_,
    fun i s t ht => hb.2.2.2.2 i _ t ht⟩
  · exact (hb.1 i).comp (contMDiff_iff_contDiff.2 ((hS i).prodMk contDiff_snd))
  · simp only [hper i s t]
    exact hb.2.1 i _ t
  · exact injective_mfderiv_comp_of_injective (g := fun q : ℝ × ℝ => (S i q, q.2)) (hb.1 i)
      (s, t) ((hdiff i).prodMk differentiable_snd).differentiableAt
      (hb.2.2.1 i (S i (s, t)) t ht) (injective_fderiv_lengthwiseShear (hdiff i _) (hder i s t).ne')
  · obtain ⟨hij, htt, k, hk⟩ := hb.2.2.2.1 i j (S i (s, t)) t (S j (s', t')) t' ht ht' heq
    subst hij htt
    refine ⟨rfl, rfl, k, ?_⟩
    refine (strictMono_prodMk_left_of_fderiv_pos (hdiff i) (hder i) t).injective ?_
    rw [hk, SmoothReparam.apply_add_intCast (ρ := fun x => S i (x, t)) (fun x => hper i x t)]

omit [TopologicalSpace M] in
/-- Shearing the bands lengthwise does not change the set swept out. -/
theorem bandSet_comp_lengthwise_shear {n : ℕ} (b : Fin n → ℝ × ℝ → M) {S : Fin n → ℝ × ℝ → ℝ}
    (hS : ∀ i, Continuous (S i)) (hper : ∀ i s t, S i (s + 1, t) = S i (s, t) + 1) :
    bandSet (fun i p => b i (S i p, p.2)) = bandSet b := by
  ext x
  simp only [bandSet, mem_ofPred_eq]
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨i, S i (s, t), t, ht, rfl⟩
  · rintro ⟨i, s, t, ht, rfl⟩
    obtain ⟨s', rfl⟩ := SmoothReparam.surjective_of_add_one (ρ := fun x => S i (x, t))
      ((hS i).comp (continuous_id.prodMk continuous_const)) (fun x => hper i x t) s
    exact ⟨i, s', t, ht, rfl⟩

end Skein
