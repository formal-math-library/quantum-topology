/-
Cut-off functions of the parts of the product near a current.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.TubePull
import Canon.Lemmas.SeibergWitten.VortexSurface.TransverseSection

/-!
# Cut-off functions near a current

The product of the line with a three-manifold is covered by tubes about the cores of a current, by
tubes about its ends and by the part where it is simple. There are cut-off functions for these
parts whose squares have the sum one.

## Main result

* `SeibergWitten.VortexEnd.exists_startCutoffs`: **these functions**.
-/

open SeibergWitten.VortexLine SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

/-- Smooth functions of the time. -/
private theorem exists_timeCutoff {s u : Set ℝ} (hs : IsClosed s) (hu : IsOpen u) (h : s ⊆ u) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ t ∈ s, f t = 1) ∧ tsupport f ⊆ u := by
  obtain ⟨v, hv, hsv, hvu⟩ := normal_exists_closure_subset hs hu h
  obtain ⟨f, hf0, hf1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, ℝ) (n := ⊤)
    hv.isClosed_compl hs (disjoint_left.2 fun x hx hxs => hx (hsv hxs))
  have h1 : Function.support f ⊆ v := fun x hx => not_not.1 fun h => hx (hf0 h)
  exact ⟨f, f.contMDiff.contDiff, hf1, (closure_mono h1).trans hvu⟩

/-- **Cut-off functions whose squares have the sum one**, from functions that are one in parts of a
manifold: the other parts have one more function. -/
private theorem exists_squares {E H M κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [Fintype κ] {φ : κ → M → ℝ} (hφ : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (φ i)) :
    ∃ χ : Option κ → M → ℝ, (∀ q, ∑ j, χ j q ^ 2 = 1) ∧ (∀ j, ContMDiff I 𝓘(ℝ, ℝ) ∞ (χ j)) ∧
      (∀ j q q', (∀ i, φ i q = φ i q') → χ j q = χ j q') ∧
      (∀ i, tsupport (χ (some i)) ⊆ tsupport (φ i)) ∧ ∀ i q, φ i q = 1 → χ none q = 0 := by
  let ψ (j : Option κ) (q : M) : ℝ := j.elim (∏ i, (1 - φ i q)) fun i => φ i q
  have hψ : ∀ j, ContMDiff I 𝓘(ℝ, ℝ) ∞ (ψ j)
    | none => contMDiff_finsetProd fun i _ => contMDiff_const.sub (hφ i)
    | some i => hφ i
  have h0 (q : M) : 0 < ∑ j, ψ j q ^ 2 := by
    refine (Finset.sum_nonneg fun j _ => sq_nonneg (ψ j q)).lt_of_ne' fun h => ?_
    have h1 (j : Option κ) : ψ j q = 0 := pow_eq_zero_iff two_ne_zero |>.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (ψ j q)).1 h j (Finset.mem_univ j))
    obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 (h1 none)
    exact one_ne_zero ((sub_eq_zero.1 hi).trans (h1 (some i)))
  refine ⟨fun j q => ψ j q / √(∑ j, ψ j q ^ 2), fun q => ?_, fun j => ?_, fun j q q' h => ?_,
    fun i => closure_mono fun q hq h => hq ?_, fun i q h => ?_⟩
  · simp only [div_pow, Real.sq_sqrt (h0 q).le, ← Finset.sum_div, div_self (h0 q).ne']
  · have h1 : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun q => ∑ j, ψ j q ^ 2 :=
      contMDiff_finsetSum fun j _ => (hψ j).pow 2
    exact (hψ j).div₀ (fun q => (Real.contDiffAt_sqrt (h0 q).ne').contMDiffAt.comp q (h1 q))
      fun q => (Real.sqrt_pos.2 (h0 q)).ne'
  · have h1 : ∀ j, ψ j q = ψ j q'
      | none => by simp only [ψ, Option.elim, h]
      | some i => h i
    simp only [h1]
  · exact div_eq_zero_iff.2 (.inl h)
  · exact div_eq_zero_iff.2 (.inl (Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.2 h.symm)))

include he

/-- Smooth functions in a tube. -/
private theorem exists_tubeCutoff (T : LinearTube e) {r r' : ℝ} (hr0 : 0 < r) (hr : r < r')
    (hrT : r < T.radius) : ∃ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
      (∀ y ∈ T.image r, f y = 1) ∧ tsupport f ⊆ T.image r' := by
  obtain ⟨s, hs, hs'⟩ := exists_between (lt_min hr hrT)
  obtain ⟨hsr, hsT⟩ := lt_min_iff.1 hs'
  have h0 : 0 < s ^ 2 - r ^ 2 := by nlinarith
  let F (p : ℝ × ℂ) : ℝ := Real.smoothTransition ((s ^ 2 - ‖p.2‖ ^ 2) / (s ^ 2 - r ^ 2))
  have hF (p : ℝ × ℂ) (hp : s ≤ ‖p.2‖) : F p = 0 := Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by nlinarith) h0.le)
  refine ⟨T.extend F, T.contMDiff_extend he (Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_snd.norm_sq ℝ)).div_const _)) (fun _ _ => rfl) hsT hF, ?_, ?_⟩
  · rintro _ ⟨p, hp : ‖p.2‖ < r, rfl⟩
    rw [T.extend_apply (fun _ _ => rfl) (hp.trans hrT)]
    exact Real.smoothTransition.one_of_one_le ((one_le_div h0).2 (by
      nlinarith [norm_nonneg p.2]))
  · refine (closure_minimal (fun y hy => ?_) (T.isClosed_image_le hsT)).trans
      (image_mono fun p (hp : ‖p.2‖ ≤ s) => hp.trans_lt hsr)
    by_contra h
    refine hy ?_
    by_cases h1 : y ∈ T.image T.radius
    · obtain ⟨p, hp, rfl⟩ := h1
      rw [T.extend_apply (fun _ _ => rfl) hp]
      exact hF p (le_of_not_ge fun h2 => h ⟨p, h2, rfl⟩)
    · exact T.extend_eq_zero h1

/-- Smooth functions in a tube and an interval of time. -/
private theorem exists_partCutoff (T : LinearTube e) {r r' : ℝ} (hr0 : 0 < r) (hr : r < r')
    (hrT : r < T.radius) {s u : Set ℝ} (hs : IsClosed s) (hu : IsOpen u) (h : s ⊆ u) (n : ℕ) :
    ∃ ψ : ℝ × Y → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ ψ ∧
      (∀ t t' y, t ∈ s ∧ t' ∈ s ∨ t ∉ u ∧ t' ∉ u → ψ (t, y) = ψ (t', y)) ∧
      (1 < n → ∀ t ∈ s, ∀ y ∈ T.image r, ψ (t, y) = 1) ∧
      tsupport ψ ⊆ {q | 1 < n ∧ q.1 ∈ u ∧ q.2 ∈ T.image r'} := by
  by_cases hn : 1 < n
  · obtain ⟨f, hf, hf1, hf0⟩ := exists_timeCutoff hs hu h
    obtain ⟨g, hg, hg1, hg0⟩ := exists_tubeCutoff he T hr0 hr hrT
    have h0 (t : ℝ) (ht : t ∉ u) : f t = 0 := image_eq_zero_of_notMem_tsupport fun h => ht (hf0 h)
    refine ⟨fun q => f q.1 * g q.2, (hf.contMDiff.comp contMDiff_fst).mul (hg.comp contMDiff_snd),
      ?_, fun _ t ht y hy => by simp only [hf1 t ht, hg1 y hy, one_mul], ?_⟩
    · rintro t t' y (⟨ht, ht'⟩ | ⟨ht, ht'⟩)
      · simp only [hf1 t ht, hf1 t' ht']
      · simp only [h0 t ht, h0 t' ht']
    · refine (closure_minimal (fun q hq => ?_) ((isClosed_tsupport f).prod
        (isClosed_tsupport g))).trans fun q hq => ⟨hn, hf0 hq.1, hg0 hq.2⟩
      exact ⟨subset_tsupport f (left_ne_zero_of_mul hq),
        subset_tsupport g (right_ne_zero_of_mul hq)⟩
  · exact ⟨fun _ => 0, contMDiff_const, fun _ _ _ _ => rfl, fun h => absurd h hn,
      by simp [tsupport]⟩

variable {ι : Type*} [Fintype ι] {T : ι → LinearTube e} {k m m' : ι → ℕ}
  (hk : ∀ i, 1 < k i → 1 < m i ∧ 1 < m' i)

omit [T2Space Y] [Fintype ι] in
/-- The part where the zeros are simple is closed. -/
private theorem isClosed_simpleRegion {b r α : ℝ} (hr : ∀ i, r ≤ (T i).radius) (hα : α ≤ 1) :
    IsClosed (simpleRegion T k m m' b r α) := by
  have h1 (i : ι) {d : ℝ} (hd : d ≤ (T i).radius) : IsClosed {q : ℝ × Y | q.2 ∉ (T i).image d} :=
    (((T i).isOpen_image he hd).preimage continuous_snd).isClosed_compl
  have h2 (i : ι) := h1 i (mul_le_of_le_one_left (T i).radius_pos.le hα)
  rw [simpleRegion, ofPred_forall]
  exact isClosed_iInter fun i => (isClosed_imp isOpen_const (h1 i (hr i))).inter
    ((isClosed_imp isOpen_const (isClosed_imp (isOpen_lt continuous_fst continuous_const)
      (h2 i))).inter (isClosed_imp isOpen_const (isClosed_imp
        (isOpen_lt continuous_const continuous_fst) (h2 i))))

include hk

/-- **Cut-off functions of the parts of the product**, with the sum one of the squares: for the
cores, the two ends and the part where the zeros are simple. -/
theorem exists_startCutoffs {a b c r r' α α' : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hr0 : 0 < r) (hr : r < r') (hα : α < α') (hα1 : α' ≤ 1) (hrα : ∀ i, r ≤ α * (T i).radius) :
    ∃ χ : Option (ι × Fin 3) → ℝ → Y → ℝ, (∀ t y, ∑ j, χ j t y ^ 2 = 1) ∧
      (∀ j, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × Y => χ j q.1 q.2) ∧
        ∀ s ∈ ({-1, 1} : Set ℝ), ∀ t, c ≤ t → ∀ y, χ j (s * t) y = χ j (s * c) y) ∧
      tsupport (fun q : ℝ × Y => χ none q.1 q.2) ⊆ simpleRegion T k m m' b r α ∧ ∀ i,
        tsupport (fun q : ℝ × Y => χ (some (i, 0)) q.1 q.2) ⊆
          {q | 1 < k i ∧ |q.1| < c ∧ q.2 ∈ (T i).image r'} ∧
        tsupport (fun q : ℝ × Y => χ (some (i, 1)) q.1 q.2) ⊆
          {q | 1 < m i ∧ q.1 < -a ∧ q.2 ∈ (T i).image (α' * (T i).radius)} ∧
        tsupport (fun q : ℝ × Y => χ (some (i, 2)) q.1 q.2) ⊆
          {q | 1 < m' i ∧ a < q.1 ∧ q.2 ∈ (T i).image (α' * (T i).radius)} := by
  have hR (i : ι) := (T i).radius_pos
  have h1 (i : ι) : α * (T i).radius < α' * (T i).radius := mul_lt_mul_of_pos_right hα (hR i)
  have h2 (i : ι) : α * (T i).radius < (T i).radius :=
    mul_lt_of_lt_one_left (hR i) (hα.trans_le hα1)
  -- the cut-off functions of the cores and the ends
  choose f hf hfc hf1 hf0 using fun i => exists_partCutoff he (T i) hr0 hr ((hrα i).trans_lt (h2 i))
    (isClosed_Icc (a := -b) (b := b)) (isOpen_Ioo (a := -c) (b := c))
    (Icc_subset_Ioo (neg_lt_neg hbc) hbc) (k i)
  choose g hg hgc hg1 hg0 using fun i => exists_partCutoff he (T i) (hr0.trans_le (hrα i)) (h1 i)
    (h2 i) (isClosed_Iic (a := -b)) (isOpen_Iio (a := -a)) (Iic_subset_Iio.2 (neg_lt_neg hab)) (m i)
  choose l hl hlc hl1 hl0 using fun i => exists_partCutoff he (T i) (hr0.trans_le (hrα i)) (h1 i)
    (h2 i) (isClosed_Ici (a := b)) (isOpen_Ioi (a := a)) (Ici_subset_Ioi.2 hab) (m' i)
  obtain ⟨χ, hχ, hχ1, hχ2, hχ3, hχ4⟩ := exists_squares (I := 𝓘(ℝ, ℝ).prod (𝓡 3))
    (φ := fun j : ι × Fin 3 => (![f j.1, g j.1, l j.1] j.2 : ℝ × Y → ℝ)) fun ⟨i, n⟩ => by
      fin_cases n
      exacts [hf i, hg i, hl i]
  refine ⟨fun j t y => χ j (t, y), fun t y => hχ _, fun j => ⟨hχ1 j, fun s hs t ht y =>
    hχ2 j _ _ fun ⟨i, n⟩ => ?_⟩, closure_minimal (fun q hq i => ?_) (isClosed_simpleRegion he
      (fun i => ((hrα i).trans_lt (h2 i)).le) (hα.le.trans hα1)), fun i => ⟨(hχ3 (i, 0)).trans
        fun q hq => ?_, (hχ3 (i, 1)).trans (hg0 i), (hχ3 (i, 2)).trans (hl0 i)⟩⟩
  · rcases hs with rfl | rfl <;> fin_cases n
    · exact hfc i _ _ y (.inr ⟨fun h => by linarith [h.1], fun h => by linarith [h.1]⟩)
    · exact hgc i _ _ y (.inl ⟨by simp; linarith, by simp; linarith⟩)
    · exact hlc i _ _ y (.inr ⟨by simp; linarith, by simp; linarith⟩)
    · exact hfc i _ _ y (.inr ⟨fun h => by linarith [h.2], fun h => by linarith [h.2]⟩)
    · exact hgc i _ _ y (.inr ⟨by simp; linarith, by simp; linarith⟩)
    · exact hlc i _ _ y (.inl ⟨by simp; linarith, by simp; linarith⟩)
  · have h3 (h : 1 < m i) (ht : q.1 ≤ -b) (hy : q.2 ∈ (T i).image (α * (T i).radius)) : False :=
      hq (hχ4 (i, 1) q (hg1 i h _ ht _ hy))
    have h4 (h : 1 < m' i) (ht : b ≤ q.1) (hy : q.2 ∈ (T i).image (α * (T i).radius)) : False :=
      hq (hχ4 (i, 2) q (hl1 i h _ ht _ hy))
    refine ⟨fun h hy => ?_, fun h ht hy => h3 h ht.le hy, fun h ht hy => h4 h ht.le hy⟩
    have h5 : q.2 ∈ (T i).image (α * (T i).radius) :=
      let ⟨p, hp, h⟩ := hy; ⟨p, lt_of_lt_of_le hp (hrα i), h⟩
    by_cases h6 : q.1 ∈ Icc (-b) b
    · exact hq (hχ4 (i, 0) q (hf1 i h _ h6 _ hy))
    · rcases lt_or_ge q.1 (-b) with h7 | h7
      · exact h3 (hk i h).1 h7.le h5
      · exact h4 (hk i h).2 (le_of_not_ge fun h8 => h6 ⟨h7, h8⟩) h5
  · exact (hf0 i hq).imp_right (.imp_left abs_lt.2)

end SeibergWitten.VortexEnd
