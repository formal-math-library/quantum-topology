/-
Parallel sub-bands of a framed link do not depend on the parametrisation of its bands.
-/
import Canon.Lemmas.Skein.BandAnnulus
import Canon.Lemmas.Skein.BandTransition
import Canon.Lemmas.Skein.CableBands

/-!
# Parallel sub-bands do not depend on the parametrisation of the bands

The parallel sub-bands `Skein.cableBands b k` of a family of bands, which sweep out the parallel
cable of the framed link, are defined from a parametrisation `b` of the bands.  This file shows
that the isotopy class of the framed link swept out by them depends only on the bands themselves.
Nothing here refers to the definition of the parallel cable: the statements are about framed
links whose underlying set is `Skein.bandSet (Skein.cableBands b k)`.

## Main results

* `Skein.FramedLink.bandIsotopic_of_cableBands_family`: the parallel sub-bands of a smooth
  one-parameter family of band families are joined by an isotopy of bands.
* `Skein.IsBandFamily.comp_fibre`: reparametrising the width variable of each band, by maps which
  are increasing in the width, gives a family of bands again.
* `Skein.FramedLink.bandIsotopic_cableBands_comp_fibre`: such a reparametrisation does not change
  the parallel sub-bands up to isotopy.
* `Skein.FramedLink.bandIsotopic_cableBands_of_levels`: two families of bands with the same
  circles of constant height, at heights related by increasing functions, have parallel sub-bands
  joined by an isotopy of bands.
* `Skein.FramedLink.isotopic_cableBands_of_band_eq`: two families of bands with the same bands
  have isotopic parallel sub-bands.
* `Skein.FramedLink.exists_equiv_isotopic_cableBands`: two families of bands sweeping out the same
  set have isotopic parallel sub-bands, once their bands are matched.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-! ### Parallel sub-bands of a family of band families -/

/-- The framed links swept out by the parallel sub-bands at the two ends of a smooth
one-parameter family of band families are joined by an isotopy of bands. -/
theorem FramedLink.bandIsotopic_of_cableBands_family {n : ℕ} {B : ℝ → Fin n → ℝ × ℝ → M}
    (hB : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => B p.1 i p.2)
    (hband : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily I (B u)) (k : Fin n → ℕ)
    (L₀ L₁ : FramedLink I M) (h₀ : (L₀ : Set M) = bandSet (cableBands (B 0) k))
    (h₁ : (L₁ : Set M) = bandSet (cableBands (B 1) k)) : L₀.BandIsotopic L₁ := by
  refine ⟨_, fun u => cableBands (B u) k, fun l => ?_, fun u hu => (hband u hu).cableBands k,
    h₀, h₁⟩
  · set i := (finSigmaFinEquiv.symm l).1 with hi
    set j := (finSigmaFinEquiv.symm l).2 with hj
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
        (p.1, widthAffine ((stripCentre (k i) j - stripWidth (k i)) -
          ((stripCentre (k i) j + stripWidth (k i)) - (stripCentre (k i) j - stripWidth (k i))) /
            (1 - (-1)) * (-1))
          (((stripCentre (k i) j + stripWidth (k i)) - (stripCentre (k i) j - stripWidth (k i))) /
            (1 - (-1))) p.2) := by
      unfold widthAffine
      fun_prop
    exact (hB i).comp h1.contMDiff

/-! ### Reparametrising the width of the bands -/

/-- The differential of a composite `f ∘ g` is injective where those of `f` and `g` are. -/
theorem injective_mfderiv_comp_of_injective {f : ℝ × ℝ → M}
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ f) {g : ℝ × ℝ → ℝ × ℝ} (p : ℝ × ℝ)
    (hg : DifferentiableAt ℝ g p)
    (h1 : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I f (g p)))
    (h2 : Function.Injective (fderiv ℝ g p)) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q => f (g q)) p) := by
  have hA : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) g p := hg.mdifferentiableAt
  have hf' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I f (g p) := hf.mdifferentiableAt (by simp)
  have hcomp : mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q => f (g q)) p =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I f (g p)).comp (fderiv ℝ g p) := by
    have := mfderiv_comp p hf' hA
    rw [mfderiv_eq_fderiv] at this
    exact this
  rw [hcomp]
  exact h1.comp h2

/-- A function of two variables whose derivative in the second variable is positive on the strip
`|t| ≤ 1` is strictly increasing in the second variable there. -/
theorem strictMonoOn_of_fderiv_pos {ψ : ℝ × ℝ → ℝ} (hψ : Differentiable ℝ ψ) (s : ℝ)
    (hder : ∀ t, |t| ≤ 1 → 0 < fderiv ℝ ψ (s, t) (0, 1)) :
    StrictMonoOn (fun τ => ψ (s, τ)) (Icc (-1) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ fun x hx => ?_
  · exact (hψ.continuous.comp (by fun_prop)).continuousOn
  · rw [(hasDerivAt_comp_prodMk_left (hψ (s, x))).deriv]
    rw [interior_Icc] at hx
    exact hder x (abs_le.2 ⟨hx.1.le, hx.2.le⟩)

/-- **Reparametrising the width of the bands.**  Let `b` be a family of bands and let the
functions `ψ i` be smooth, of period `1` in the first variable, with values in `[-1, 1]` on the
strip `|t| ≤ 1`, injective in the second variable and with nonzero derivative in the second
variable there.  Then the maps `(s, t) ↦ b i (s, ψ i (s, t))` form a family of bands: the `i`-th
one is a band inside the `i`-th band of `b`, with the same cross-sections `s = const`. -/
theorem IsBandFamily.comp_fibre_of_injOn {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    {ψ : Fin n → ℝ × ℝ → ℝ} (hψ : ∀ i, ContDiff ℝ ∞ (ψ i))
    (hper : ∀ i s t, ψ i (s + 1, t) = ψ i (s, t))
    (hmem : ∀ i s t, |t| ≤ 1 → |ψ i (s, t)| ≤ 1)
    (hder : ∀ i s t, |t| ≤ 1 → fderiv ℝ (ψ i) (s, t) (0, 1) ≠ 0)
    (hinj : ∀ i s, InjOn (fun t => ψ i (s, t)) (Icc (-1) 1)) :
    IsBandFamily I fun i p => b i (p.1, ψ i p) := by
  have hdiff : ∀ i, Differentiable ℝ (ψ i) := fun i => (hψ i).differentiable (by simp)
  have hperZ : ∀ i s t (m : ℤ), ψ i (s + m, t) = ψ i (s, t) := by
    intro i s t m
    have hp : Function.Periodic (fun s => ψ i (s, t)) 1 := fun s => hper i s t
    have := (hp.int_mul m) s
    simpa using this
  refine ⟨fun i => ?_, fun i s t => ?_, fun i s t ht => ?_, fun i j s t s' t' ht ht' heq => ?_,
    fun i s t ht => ?_⟩
  · exact (hb.1 i).comp (contMDiff_iff_contDiff.2 (contDiff_fst.prodMk (hψ i)))
  · simp only [hper i s t]
    exact hb.2.1 i s _
  · exact injective_mfderiv_comp_of_injective (g := fun q : ℝ × ℝ => (q.1, ψ i q)) (hb.1 i) (s, t)
      (differentiableAt_fst.prodMk (hdiff i _)) (hb.2.2.1 i s _ (hmem i s t ht))
      (injective_fderiv_prodMk_fst (hdiff i _) (hder i s t ht))
  · obtain ⟨hij, hψeq, m, hm⟩ :=
      hb.2.2.2.1 i j s _ s' _ (hmem i s t ht) (hmem j s' t' ht') heq
    subst hij
    refine ⟨rfl, ?_, m, hm⟩
    rw [hm, hperZ i s t' m] at hψeq
    exact hinj i s (abs_le.1 ht) (abs_le.1 ht') hψeq
  · exact hb.2.2.2.2 i s _ (hmem i s t ht)

/-- **Reparametrising the width of the bands, increasing case.**  In
`Skein.IsBandFamily.comp_fibre_of_injOn` it is enough that the functions `ψ i` have positive
derivative in the second variable on the strip `|t| ≤ 1`. -/
theorem IsBandFamily.comp_fibre {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    {ψ : Fin n → ℝ × ℝ → ℝ} (hψ : ∀ i, ContDiff ℝ ∞ (ψ i))
    (hper : ∀ i s t, ψ i (s + 1, t) = ψ i (s, t))
    (hmem : ∀ i s t, |t| ≤ 1 → |ψ i (s, t)| ≤ 1)
    (hder : ∀ i s t, |t| ≤ 1 → 0 < fderiv ℝ (ψ i) (s, t) (0, 1)) :
    IsBandFamily I fun i p => b i (p.1, ψ i p) :=
  hb.comp_fibre_of_injOn hψ hper hmem (fun i s t ht => (hder i s t ht).ne') fun i s =>
    (strictMonoOn_of_fderiv_pos ((hψ i).differentiable (by simp)) s (hder i s)).injOn

/-- Reflecting some bands of a family in their middle lines gives a family of bands. -/
theorem IsBandFamily.comp_sign {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    {ε : Fin n → ℝ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    IsBandFamily I fun i p => b i (p.1, ε i * p.2) := by
  have hε0 : ∀ i, ε i ≠ 0 := fun i => by
    rcases hε i with h | h <;> rw [h] <;> norm_num
  have habs : ∀ i, |ε i| = 1 := fun i => by
    rcases hε i with h | h <;> rw [h] <;> simp
  refine hb.comp_fibre_of_injOn (ψ := fun i p => ε i * p.2) (fun i => by fun_prop)
    (fun i s t => rfl) (fun i s t ht => ?_) (fun i s t _ => ?_) fun i s t _ t' _ htt => ?_
  · rw [abs_mul, habs, one_mul]
    exact ht
  · have hd : HasFDerivAt (fun p : ℝ × ℝ => ε i * p.2) (ε i • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (s, t) := hasFDerivAt_snd.const_mul (ε i)
    rw [hd.fderiv]
    simpa using hε0 i
  · exact mul_left_cancel₀ (hε0 i) htt

omit [TopologicalSpace M] in
/-- Reflecting a band in its middle line does not change the band as a set. -/
theorem band_comp_sign {n : ℕ} (b : Fin n → ℝ × ℝ → M) {ε : Fin n → ℝ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (i : Fin n) :
    band (fun i p => b i (p.1, ε i * p.2)) i = band b i := by
  have habs : |ε i| = 1 := by
    rcases hε i with h | h <;> rw [h] <;> simp
  have hsq : ε i * ε i = 1 := by
    rcases hε i with h | h <;> rw [h] <;> norm_num
  ext x
  constructor
  · rintro ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
    refine ⟨(s, ε i * t), ⟨mem_univ _, abs_le.1 ?_⟩, rfl⟩
    rw [abs_mul, habs, one_mul]
    exact abs_le.2 ht
  · rintro ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
    refine ⟨(s, ε i * t), ⟨mem_univ _, abs_le.1 ?_⟩, ?_⟩
    · rw [abs_mul, habs, one_mul]
      exact abs_le.2 ht
    · simp only [← mul_assoc, hsq, one_mul]

omit [TopologicalSpace M] in
/-- Reflecting some bands of a family in their middle lines does not change the set swept out by
the parallel sub-bands. -/
theorem bandSet_cableBands_comp_sign {n : ℕ} (b : Fin n → ℝ × ℝ → M) {ε : Fin n → ℝ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (k : Fin n → ℕ) :
    bandSet (cableBands (fun i p => b i (p.1, ε i * p.2)) k) = bandSet (cableBands b k) := by
  have hmem : ∀ i t, (∃ j : ℕ, j < k i ∧ |t - stripCentre (k i) j| ≤ stripWidth (k i)) →
      ∃ j : ℕ, j < k i ∧ |ε i * t - stripCentre (k i) j| ≤ stripWidth (k i) := by
    intro i t ht
    rcases hε i with h1 | h1
    · rw [h1, one_mul]
      exact ht
    · rw [h1, neg_one_mul]
      exact exists_strip_neg_iff.mpr ht
  have hsq : ∀ i, ε i * ε i = 1 := fun i => by
    rcases hε i with h | h <;> rw [h] <;> norm_num
  rw [bandSet_cableBands_eq, bandSet_cableBands_eq]
  ext x
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨i, s, ε i * t, hmem i t ht, rfl⟩
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨i, s, ε i * t, hmem i t ht, by simp only [← mul_assoc, hsq, one_mul]⟩

/-- **Reparametrising the width does not change the parallel sub-bands.**  In the situation of
`Skein.IsBandFamily.comp_fibre`, a framed link swept out by the parallel sub-bands of the
reparametrised family is joined by an isotopy of bands to one swept out by those of the original
family: the width functions `ψ i` are deformed linearly to the second coordinate. -/
theorem FramedLink.bandIsotopic_cableBands_comp_fibre {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b) {ψ : Fin n → ℝ × ℝ → ℝ} (hψ : ∀ i, ContDiff ℝ ∞ (ψ i))
    (hper : ∀ i s t, ψ i (s + 1, t) = ψ i (s, t))
    (hmem : ∀ i s t, |t| ≤ 1 → |ψ i (s, t)| ≤ 1)
    (hder : ∀ i s t, |t| ≤ 1 → 0 < fderiv ℝ (ψ i) (s, t) (0, 1)) (k : Fin n → ℕ)
    (L' L : FramedLink I M)
    (hL' : (L' : Set M) = bandSet (cableBands (fun i p => b i (p.1, ψ i p)) k))
    (hL : (L : Set M) = bandSet (cableBands b k)) : L'.BandIsotopic L := by
  have hdiff : ∀ i, Differentiable ℝ (ψ i) := fun i => (hψ i).differentiable (by simp)
  set B : ℝ → Fin n → ℝ × ℝ → M := fun u i p => b i (p.1, (1 - u) * ψ i p + u * p.2) with hB
  have hB0 : B 0 = fun i p => b i (p.1, ψ i p) := by
    funext i p
    simp [hB]
  have hB1 : B 1 = b := by
    funext i p
    simp [hB]
  have hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => B p.1 i p.2 := by
    intro i
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (p.2.1, (1 - p.1) * ψ i p.2 + p.1 * p.2.2) := by
      have := hψ i
      fun_prop
    exact (hb.1 i).comp h1.contMDiff
  have hband : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily I (B u) := by
    intro u hu
    have h0 : 0 ≤ 1 - u := sub_nonneg.2 hu.2
    refine hb.comp_fibre (ψ := fun i p => (1 - u) * ψ i p + u * p.2) (fun i => ?_)
      (fun i s t => ?_) (fun i s t ht => ?_) fun i s t ht => ?_
    · have := hψ i
      fun_prop
    · simp only [hper i s t]
    · calc |(1 - u) * ψ i (s, t) + u * t| ≤ |(1 - u) * ψ i (s, t)| + |u * t| := abs_add_le _ _
        _ = (1 - u) * |ψ i (s, t)| + u * |t| := by
          rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg hu.1]
        _ ≤ (1 - u) * 1 + u * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (hmem i s t ht) h0)
            (mul_le_mul_of_nonneg_left ht hu.1)
        _ = 1 := by ring
    · have hd : HasFDerivAt (fun p : ℝ × ℝ => (1 - u) * ψ i p + u * p.2)
          ((1 - u) • fderiv ℝ (ψ i) (s, t) + u • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, t) :=
        ((hdiff i (s, t)).hasFDerivAt.const_mul (1 - u)).add (hasFDerivAt_snd.const_mul u)
      rw [hd.fderiv]
      simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_snd',
        smul_eq_mul, mul_one]
      have hpos := hder i s t ht
      rcases hu.1.eq_or_lt with rfl | hu0
      · simpa using hpos
      · have := mul_nonneg h0 hpos.le
        linarith
  refine FramedLink.bandIsotopic_of_cableBands_family hsm hband k L' L ?_ ?_
  · rw [hB0]
    exact hL'
  · rw [hB1]
    exact hL

/-! ### Bands with the same level circles -/

/-- **Parallel sub-bands and level circles.**  Let `b'` be a family of bands and let `b` be maps
such that every circle `t = const` of `b i` is the circle of height `μ i t` of the `i`-th band of
`b'`, for functions `μ i` which are continuous and strictly increasing from `[-1, 1]` into
itself.  Then the parallel sub-bands of `b` are sub-bands of the bands of `b'`, and a framed
link swept out by them is joined by an isotopy of bands to one swept out by the parallel
sub-bands of `b'`. -/
theorem FramedLink.bandIsotopic_cableBands_of_levels {n : ℕ} {b b' : Fin n → ℝ × ℝ → M}
    (hb' : IsBandFamily I b') {μ : Fin n → ℝ → ℝ}
    (hμc : ∀ i, ContinuousOn (μ i) (Icc (-1) 1)) (hμ : ∀ i, StrictMonoOn (μ i) (Icc (-1) 1))
    (hμm : ∀ i, MapsTo (μ i) (Icc (-1) 1) (Icc (-1) 1))
    (h : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
      (range fun s => b i (s, t)) = range fun s => b' i (s, μ i t))
    (k : Fin n → ℕ) (L' L : FramedLink I M) (hL' : (L' : Set M) = bandSet (cableBands b' k))
    (hL : (L : Set M) = bandSet (cableBands b k)) : L'.BandIsotopic L := by
  have hlo : ∀ i, ∀ j < k i, stripCentre (k i) j - stripWidth (k i) ∈ Icc (-1 : ℝ) 1 := by
    intro i j hj
    have h1 := neg_one_le_stripCentre_sub hj
    have h2 := stripCentre_add_le_one hj
    have h3 := stripWidth_pos (lt_of_le_of_lt (Nat.zero_le _) hj)
    exact ⟨h1, by linarith⟩
  have hhi : ∀ i, ∀ j < k i, stripCentre (k i) j + stripWidth (k i) ∈ Icc (-1 : ℝ) 1 := by
    intro i j hj
    have h1 := neg_one_le_stripCentre_sub hj
    have h2 := stripCentre_add_le_one hj
    have h3 := stripWidth_pos (lt_of_le_of_lt (Nat.zero_le _) hj)
    exact ⟨by linarith, h2⟩
  have hsub : ∀ i, ∀ j < k i, Icc (stripCentre (k i) j - stripWidth (k i))
      (stripCentre (k i) j + stripWidth (k i)) ⊆ Icc (-1 : ℝ) 1 := fun i j hj =>
    Icc_subset_Icc (hlo i j hj).1 (hhi i j hj).2
  refine FramedLink.bandIsotopic_cableBands hb' k
    (fun i j => μ i (stripCentre (k i) j - stripWidth (k i)))
    (fun i j => μ i (stripCentre (k i) j + stripWidth (k i))) (fun i j hj => ?_)
    (fun i j hj => (hμm i (hlo i j hj)).1) (fun i j hj => (hμm i (hhi i j hj)).2)
    (fun i j' hj' j hjj => ?_) L' L hL' ?_
  · refine hμ i (hlo i j hj) (hhi i j hj) ?_
    have := stripWidth_pos (lt_of_le_of_lt (Nat.zero_le _) hj)
    linarith
  · exact hμ i (hhi i j (hjj.trans hj')) (hlo i j' hj')
      (stripCentre_add_lt_sub (lt_of_le_of_lt (Nat.zero_le _) hj') hjj)
  · rw [hL, bandSet_cableBands_eq]
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_image, mem_prod, mem_univ, true_and, Prod.exists,
      Finset.mem_range, exists_prop, exists_strip_iff_exists_Icc]
    constructor
    · rintro ⟨i, s, t, ⟨j, hj, ht⟩, rfl⟩
      have ht1 : t ∈ Icc (-1 : ℝ) 1 := hsub i j hj ht
      obtain ⟨s', hs'⟩ : b i (s, t) ∈ range fun s => b' i (s, μ i t) := by
        rw [← h i t ht1]
        exact mem_range_self s
      exact ⟨i, s', μ i t, ⟨j, hj, (hμ i).monotoneOn (hlo i j hj) ht1 ht.1,
        (hμ i).monotoneOn ht1 (hhi i j hj) ht.2⟩, hs'⟩
    · rintro ⟨i, s', τ, ⟨j, hj, hτ⟩, rfl⟩
      have hle : stripCentre (k i) j - stripWidth (k i) ≤
          stripCentre (k i) j + stripWidth (k i) := by
        have := stripWidth_pos (lt_of_le_of_lt (Nat.zero_le _) hj)
        linarith
      obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc hle ((hμc i).mono (hsub i j hj)) hτ
      have ht1 : t ∈ Icc (-1 : ℝ) 1 := hsub i j hj ht
      obtain ⟨s, hs⟩ : b' i (s', μ i t) ∈ range fun s => b i (s, t) := by
        rw [h i t ht1]
        exact mem_range_self s'
      exact ⟨i, s, t, ⟨j, hj, ht⟩, hs⟩

/-! ### Parallel sub-bands do not depend on the parametrisation of the bands -/

variable [IsManifold I ∞ M]

/-- **The parallel sub-bands do not depend on the parametrisation of the bands.**  If two
families of bands in a Hausdorff manifold have the same bands, as subsets of the manifold, then
the framed links swept out by their parallel sub-bands are isotopic, for all numbers of copies.

The proof moves the copies into a thin collar of one edge of each band.  There the circles of
constant height of the second parametrisation are graphs over the first variable of the first
one (`Skein.IsBandFamily.exists_fibre_reparam`), so the parallel sub-bands of the second family
are sub-bands of the first bounded by such graphs, and these are deformed to the parallel strips
of the first family inside its bands. -/
theorem FramedLink.isotopic_cableBands_of_band_eq [T2Space M] {n : ℕ}
    {b b' : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) (hb' : IsBandFamily I b')
    (h : ∀ i, band b i = band b' i) (k : Fin n → ℕ) (L' L : FramedLink I M)
    (hL' : (L' : Set M) = bandSet (cableBands b' k))
    (hL : (L : Set M) = bandSet (cableBands b k)) : L'.IsotopicB L := by
  have hε : ∀ i, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ s, bandHeight b' i (b i (s, -1)) = -ε := by
    intro i
    rcases hb.bandHeight_edges hb' (h i) with h1 | h1
    · exact ⟨1, Or.inl rfl, fun s => (h1 s).1⟩
    · exact ⟨-1, Or.inr rfl, fun s => by rw [(h1 s).1, neg_neg]⟩
  choose ε hε1 hε2 using hε
  have hb'' : IsBandFamily I fun i p => b' i (p.1, ε i * p.2) := hb'.comp_sign hε1
  have hband : ∀ i, band b i = band (fun i p => b' i (p.1, ε i * p.2)) i := fun i =>
    (h i).trans (band_comp_sign b' hε1 i).symm
  have hbot : ∀ i s, bandHeight (fun i p => b' i (p.1, ε i * p.2)) i (b i (s, -1)) = -1 := by
    intro i s
    have hx : b i (s, -1) ∈ band b' i := h i ▸ ⟨(s, -1), ⟨mem_univ _, by simp⟩, rfl⟩
    obtain ⟨-, s', hs'⟩ := exists_apply_bandHeight hx
    rw [hε2 i s] at hs'
    have h1 : (fun i p => b' i (p.1, ε i * p.2)) i (s', -1) = b i (s, -1) := by
      show b' i (s', ε i * -1) = b i (s, -1)
      rw [mul_neg_one]
      exact hs'
    rw [← h1]
    exact hb''.bandHeight_apply i (p := (s', -1)) (by simp)
  have hex := fun i => hb.exists_fibre_reparam hb'' (hband i) (hbot i)
  choose ψ lam hψ hψper hψabs hψder hlamc hlamm hlamabs hlevel using hex
  have hbt : IsBandFamily I fun i p => b i (p.1, ψ i p) :=
    hb.comp_fibre hψ hψper (fun i s t _ => hψabs i s t) fun i s t _ => hψder i s t
  let L₁ : FramedLink I M :=
    ⟨bandSet (cableBands (fun i p => b i (p.1, ψ i p)) k), _, _, hbt.cableBands k, rfl⟩
  have e1 : L₁.BandIsotopic L :=
    FramedLink.bandIsotopic_cableBands_comp_fibre hb hψ hψper (fun i s t _ => hψabs i s t)
      (fun i s t _ => hψder i s t) k L₁ L rfl hL
  have e2 : L'.BandIsotopic L₁ :=
    FramedLink.bandIsotopic_cableBands_of_levels hb'' (μ := lam)
      (fun i => (hlamc i).continuousOn) (fun i => (hlamm i).strictMonoOn _)
      (fun i t _ => abs_le.1 (hlamabs i t)) (fun i t _ => hlevel i t) k L' L₁
      (hL'.trans (bandSet_cableBands_comp_sign b' hε1 k).symm) rfl
  exact Relation.EqvGen.trans _ _ _ e2.isotopic e1.isotopic

omit [TopologicalSpace M] in
/-- Reindexing a family of bands by a bijection does not change the set swept out by the
parallel sub-bands, when the numbers of copies are reindexed in the same way. -/
theorem bandSet_cableBands_comp_equiv {n n' : ℕ} (b' : Fin n' → ℝ × ℝ → M) (e : Fin n ≃ Fin n')
    (k : Fin n' → ℕ) :
    bandSet (cableBands (fun i => b' (e i)) fun i => k (e i)) = bandSet (cableBands b' k) := by
  rw [bandSet_cableBands_eq, bandSet_cableBands_eq]
  ext x
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨e i, s, t, ht, rfl⟩
  · rintro ⟨j, s, t, ht, rfl⟩
    exact ⟨e.symm j, s, t, by simpa using ht, by simp⟩

/-- **The parallel sub-bands depend only on the framed link.**  If two families of bands in a
Hausdorff manifold sweep out the same set, there is a bijection between their bands, matching
the bands which are the same subsets, such that the framed links swept out by the parallel
sub-bands of the two families are isotopic whenever matching bands are taken the same number of
times. -/
theorem FramedLink.exists_equiv_isotopic_cableBands [T2Space M] {n n' : ℕ}
    {b : Fin n → ℝ × ℝ → M} {b' : Fin n' → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (hb' : IsBandFamily I b') (h : bandSet b = bandSet b') :
    ∃ e : Fin n ≃ Fin n', (∀ i, band b i = band b' (e i)) ∧
      ∀ (k : Fin n' → ℕ) (L' L : FramedLink I M), (L' : Set M) = bandSet (cableBands b' k) →
        (L : Set M) = bandSet (cableBands b fun i => k (e i)) → L'.IsotopicB L := by
  rw [bandSet_eq_iUnion, bandSet_eq_iUnion] at h
  obtain ⟨e, he⟩ := FinitePieces.exists_equiv hb.isConnected_band
    (fun i => (hb.isCompact_band i).isClosed) hb.pairwise_disjoint_band hb'.isConnected_band
    (fun i => (hb'.isCompact_band i).isClosed) hb'.pairwise_disjoint_band h
  exact ⟨e, he, fun k L' L hL' hL =>
    FramedLink.isotopic_cableBands_of_band_eq hb (hb'.reindex e.injective) he (fun i => k (e i))
      L' L (hL'.trans (bandSet_cableBands_comp_equiv b' e k).symm) hL⟩

end Skein
