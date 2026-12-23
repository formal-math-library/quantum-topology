/-
Relative framed links made of parts and carried by partly defined embeddings.
-/
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.Skein.Relative.BandSystem
import Canon.Lemmas.Skein.Relative.IsoJunctionRect
import Canon.Lemmas.Skein.Relative.Push

/-!
# Relative framed links from parts and partly defined maps

A map which is smooth, injective and immersed on a set carries a relative framed link in this set,
whose closed bands lie in its interior, to one: beyond their widths the closed bands are squashed
into the interior, so that they stay smooth maps of the whole plane.  Disjoint relative framed
links in one region make one relative framed link.

## Main results

* `Skein.IsBandFamily.exists_comp_on`: the squashed closed bands.
* `Skein.IsRelLinkParam.exists_map_on`: the image of a link under a partly defined map.
* `Skein.IsRelLinkParam.of_parts`: disjoint links as one.
-/

open Set Function Filter Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {W' : Type*} [TopologicalSpace W'] [ChartedSpace H' W']

/-- A band family in an open set, composed with a map smooth on the set, agrees near its strips
with smooth periodic maps of the plane. -/
theorem IsBandFamily.exists_comp_on {n : ℕ} {b : Fin n → ℝ × ℝ → W} (hb : IsBandFamily I b)
    {U : Set W} (hU : IsOpen U) (hbU : bandSet b ⊆ U) {f : W → W'}
    (hf : ContMDiffOn I I' ∞ f U) :
    ∃ b' : Fin n → ℝ × ℝ → W', (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I' ∞ (b' i)) ∧
      (∀ i s t, b' i (s + 1, t) = b' i (s, t)) ∧
      ∀ i s t, |t| ≤ 1 → b' i =ᶠ[𝓝 (s, t)] fun q => f (b i q) := by
  obtain ⟨hsm, hper, -, -, -⟩ := hb
  have hδ : ∀ i, ∃ δ : ℝ, 0 < δ ∧ ∀ s t, |t| ≤ 1 + δ → b i (s, t) ∈ U := fun i => by
    obtain ⟨u, v, -, hv, hIu, hIv, huv⟩ := generalized_tube_lemma (isCompact_Icc (a := (0 : ℝ))
      (b := 1)) (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) (hU.preimage (hsm i).continuous)
      fun q hq => hbU ⟨i, q.1, q.2, abs_le.2 hq.2, rfl⟩
    obtain ⟨δ, hδ, hsub⟩ := isCompact_Icc.exists_cthickening_subset_open hv hIv
    refine ⟨δ, hδ, fun s t ht => ?_⟩
    have hfl : (fun x => b i (x, t)) (Int.fract s) = b i (s, t) := by
      have hp : Periodic (fun x => b i (x, t)) 1 := fun x => hper i x t
      conv_rhs => rw [← Int.fract_add_floor s]
      exact ((hp.int_mul ⌊s⌋) (Int.fract s)).symm.trans (by rw [mul_one])
    rw [← hfl]
    refine huv (mk_mem_prod (hIu ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩) (hsub ?_))
    refine Metric.mem_cthickening_of_dist_le t (max (-1) (min t 1)) δ _
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩ ?_
    obtain ⟨h1, h2⟩ := abs_le.1 ht
    rw [Real.dist_eq, abs_le]
    constructor
    · linarith [max_le (show (-1 : ℝ) ≤ t + δ by linarith)
        ((min_le_left t 1).trans (show t ≤ t + δ by linarith))]
    · linarith [(le_min (show t - δ ≤ t by linarith) (show t - δ ≤ 1 by linarith)).trans
        (le_max_right (-1 : ℝ) (min t 1))]
  choose δ hδ0 hδ using hδ
  set σ : Fin n → ℝ → ℝ := fun i t => t *
    (SmoothReparam.step (-(1 + δ i)) (-(1 + δ i / 2)) t *
      (1 - SmoothReparam.step (1 + δ i / 2) (1 + δ i) t)) with hσ
  have hσs : ∀ i, ContDiff ℝ ∞ (σ i) := fun i => contDiff_id.mul
    ((SmoothReparam.contDiff_step _ _).mul (contDiff_const.sub (SmoothReparam.contDiff_step _ _)))
  have hσb : ∀ i t, |σ i t| ≤ 1 + δ i := fun i t => by
    have hpos := hδ0 i
    rcases le_or_gt t (-(1 + δ i)) with h | h
    · simp only [σ, SmoothReparam.step_of_le (show -(1 + δ i) < -(1 + δ i / 2) by linarith) h,
        zero_mul, mul_zero, abs_zero]
      linarith
    rcases le_or_gt (1 + δ i) t with h' | h'
    · simp only [σ, SmoothReparam.step_of_ge (show 1 + δ i / 2 < 1 + δ i by linarith) h',
        sub_self, mul_zero, abs_zero]
      linarith
    · rw [abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg t) ?_).trans (abs_le.2 ⟨h.le, h'.le⟩)
      rw [abs_of_nonneg (mul_nonneg (SmoothReparam.step_nonneg _ _ _)
        (sub_nonneg.2 (SmoothReparam.step_le_one _ _ _)))]
      exact mul_le_one₀ (SmoothReparam.step_le_one _ _ _)
        (sub_nonneg.2 (SmoothReparam.step_le_one _ _ _))
        (sub_le_self _ (SmoothReparam.step_nonneg _ _ _))
  refine ⟨fun i q => f (b i (q.1, σ i q.2)), fun i => hf.comp_contMDiff
    ((hsm i).comp (contDiff_fst.prodMk ((hσs i).comp contDiff_snd)).contMDiff)
    fun q => hδ i _ _ (hσb i q.2), fun i s t => congrArg f (hper i s _), fun i s t ht => ?_⟩
  have hpos := hδ0 i
  have ho : IsOpen {q : ℝ × ℝ | |q.2| < 1 + δ i / 2} :=
    isOpen_lt continuous_snd.abs continuous_const
  filter_upwards [ho.mem_nhds (show |t| < 1 + δ i / 2 by linarith)] with q hq
  obtain ⟨h1, h2⟩ := abs_lt.1 hq
  simp only [σ, SmoothReparam.step_of_ge (by linarith : -(1 + δ i) < -(1 + δ i / 2)) h1.le,
    SmoothReparam.step_of_le (by linarith : 1 + δ i / 2 < 1 + δ i) h2.le, sub_zero, mul_one]

variable [T2Space W] [IsManifold I ∞ W] [T2Space W'] [IsManifold I' ∞ W']
  {N : Set W} {N' : Set W'} {k : ℕ} {ξ : Fin k → ℝ → W} {ξ' : Fin k → ℝ → W'}

/-- **The image of a relative framed link under a map smooth, immersed and injective on a set**
which contains the link, its closed bands in the interior. -/
theorem IsRelLinkParam.exists_map_on {n m : ℕ} {b : Fin n → ℝ × ℝ → W}
    {a : Fin m → ℝ × ℝ → W} (h : IsRelLinkParam I N ξ b a) {f : W → W'} {K : Set W}
    (hsub : bandSet b ∪ arcSet a ⊆ K) (hband : bandSet b ⊆ interior K)
    (hf : ContMDiffOn I I' ∞ f K)
    (hd : ∀ x ∈ bandSet b ∪ arcSet a, Injective (mfderivWithin I I' f K x))
    (hinj : InjOn f (bandSet b ∪ arcSet a))
    (hbd : ∀ x ∈ bandSet b ∪ arcSet a,
      f x ∈ N' ∧ (f x ∈ regionBoundary I' N' ↔ x ∈ regionBoundary I N))
    (hξ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, f (ξ i t) = ξ' i t) :
    ∃ b' : Fin n → ℝ × ℝ → W', IsRelLinkParam I' N' ξ' b' (fun j q => f (a j q)) ∧
      (∀ i s t, |t| ≤ 1 → b' i (s, t) = f (b i (s, t))) ∧
      bandSet b' ∪ arcSet (fun j q => f (a j q)) = f '' (bandSet b ∪ arcSet a) := by
  obtain ⟨hb, hbN, hsm, hder, hemb, hba, haN, hend, hall⟩ := h
  obtain ⟨b', hs', hp', he'⟩ :=
    hb.exists_comp_on isOpen_interior hband (hf.mono interior_subset)
  have hval : ∀ i s t, |t| ≤ 1 → b' i (s, t) = f (b i (s, t)) := fun i s t ht =>
    (he' i s t ht).eq_of_nhds
  have mb : ∀ i s t, |t| ≤ 1 → b i (s, t) ∈ bandSet b ∪ arcSet a := fun i s t ht =>
    Or.inl ⟨i, s, t, ht, rfl⟩
  have ma : ∀ j, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, a j q ∈ bandSet b ∪ arcSet a :=
    fun j q hq => Or.inr ⟨j, q.1, q.2, hq.1.1, hq.1.2, abs_le.2 hq.2, rfl⟩
  have hint : ∀ i s t, |t| ≤ 1 →
      f (b i (s, t)) ∈ interior N' ∧ I'.IsInteriorPoint (f (b i (s, t))) := fun i s t ht => by
    obtain ⟨h1, h2⟩ := hbd _ (mb i s t ht)
    refine mem_diff_regionBoundary_iff.1 ⟨h1, fun hc => ?_⟩
    exact (mem_diff_regionBoundary_iff.2 ⟨hbN i s t ht, hb.2.2.2.2 i s t ht⟩).2 (h2.1 hc)
  refine ⟨b', ⟨⟨hs', hp', fun i s t ht => ?_, fun i j s t s' t' ht ht' e => ?_,
    fun i s t ht => hval i s t ht ▸ (hint i s t ht).2⟩,
    fun i s t ht => hval i s t ht ▸ (hint i s t ht).1,
    fun j => hf.comp (hsm j) fun q hq => hsub (ma j q hq), fun j q hq => ?_,
    fun j j' q hq q' hq' e => hemb j j' q hq q' hq' (hinj (ma j q hq) (ma j' q' hq') e),
    fun i j s t ht q hq e => hba i j s t ht q hq
      (hinj (mb i s t ht) (ma j q hq) ((hval i s t ht).symm.trans e)),
    fun j q hq => ?_, fun j => ?_, fun i => ?_⟩, hval, ?_⟩
  · rw [(he' i s t ht).mfderiv_eq]
    have hxK : b i (s, t) ∈ interior K := hband ⟨i, s, t, ht, rfl⟩
    have hfd : MDifferentiableAt I I' f (b i (s, t)) :=
      (hf.contMDiffAt (mem_interior_iff_mem_nhds.1 hxK)).mdifferentiableAt (by simp)
    rw [show (fun q => f (b i q)) = f ∘ b i from rfl,
      mfderiv_comp (s, t) hfd ((hb.1 i).mdifferentiableAt (by simp)),
      ← mfderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hxK)]
    exact (hd _ (mb i s t ht)).comp (hb.2.2.1 i s t ht)
  · rw [hval i s t ht, hval j s' t' ht'] at e
    exact hb.2.2.2.1 i j s t s' t' ht ht' (hinj (mb i s t ht) (mb j s' t' ht') e)
  · change Injective (mfderivWithin _ _ (f ∘ a j) _ q)
    rw [mfderivWithin_comp q ((hf _ (hsub (ma j q hq))).mdifferentiableWithinAt (by simp))
      ((hsm j q hq).mdifferentiableWithinAt (by simp)) (fun u hu => hsub (ma j u hu))
      (uniqueDiffOn_bandRect q hq).uniqueMDiffWithinAt]
    exact (hd _ (ma j q hq)).comp (hder j q hq)
  · obtain ⟨h1, h2⟩ := hbd _ (ma j q hq)
    exact ⟨h1, h2.trans (haN j q hq).2⟩
  · obtain ⟨i, i', hi⟩ := hend j
    refine ⟨i, i', fun t ht => ⟨?_, ?_⟩⟩
    · exact (congrArg f (hi t ht).1).trans (hξ i _ ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩)
    · exact (congrArg f (hi t ht).2).trans (hξ i' t ht)
  · have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    obtain ⟨j, hj⟩ := hall i
    exact ⟨j, hj.imp (fun e => (congrArg f e).trans (hξ i 0 h0)) fun e =>
      (congrArg f e).trans (hξ i 0 h0)⟩
  · ext x
    constructor
    · rintro (⟨i, s, t, ht, rfl⟩ | ⟨j, s, t, h0, h1, ht, rfl⟩)
      · exact ⟨_, mb i s t ht, (hval i s t ht).symm⟩
      · exact ⟨_, Or.inr ⟨j, s, t, h0, h1, ht, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, s, t, ht, rfl⟩ | ⟨j, s, t, h0, h1, ht, rfl⟩, rfl⟩
      · exact Or.inl ⟨i, s, t, ht, hval i s t ht⟩
      · exact Or.inr ⟨j, s, t, h0, h1, ht, rfl⟩

/-- **Disjoint relative framed links as one**, with the framed points of all of them in any
numbering. -/
theorem IsRelLinkParam.of_parts {ι : Type*} {kf nf mf : ι → ℕ}
    {ξf : ∀ p, Fin (kf p) → ℝ → W} {bf : ∀ p, Fin (nf p) → ℝ × ℝ → W}
    {af : ∀ p, Fin (mf p) → ℝ × ℝ → W} (h : ∀ p, IsRelLinkParam I N (ξf p) (bf p) (af p))
    (hd : Pairwise fun p p' =>
      Disjoint (bandSet (bf p) ∪ arcSet (af p)) (bandSet (bf p') ∪ arcSet (af p')))
    {n m : ℕ} (eb : Fin n ≃ Σ p, Fin (nf p)) (ea : Fin m ≃ Σ p, Fin (mf p))
    (hin : ∀ p r, ∃ x, ∀ t ∈ Icc (-1 : ℝ) 1, ξ x t = ξf p r t)
    (hout : ∀ x, ∃ p r, ∀ t ∈ Icc (-1 : ℝ) 1, ξ x t = ξf p r t) :
    IsRelLinkParam I N ξ (fun j => bf (eb j).1 (eb j).2) (fun j => af (ea j).1 (ea j).2) ∧
      bandSet (fun j => bf (eb j).1 (eb j).2) ∪ arcSet (fun j => af (ea j).1 (ea j).2) =
        ⋃ p, bandSet (bf p) ∪ arcSet (af p) := by
  have mb : ∀ (x : Σ p, Fin (nf p)) s t, |t| ≤ 1 →
      bf x.1 x.2 (s, t) ∈ bandSet (bf x.1) ∪ arcSet (af x.1) :=
    fun x s t ht => Or.inl ⟨x.2, s, t, ht, rfl⟩
  have ma : ∀ (x : Σ p, Fin (mf p)), ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      af x.1 x.2 q ∈ bandSet (bf x.1) ∪ arcSet (af x.1) :=
    fun x q hq => Or.inr ⟨x.2, q.1, q.2, hq.1.1, hq.1.2, abs_le.2 hq.2, rfl⟩
  have same : ∀ {p p' : ι} {x : W}, x ∈ bandSet (bf p) ∪ arcSet (af p) →
      x ∈ bandSet (bf p') ∪ arcSet (af p') → p = p' := fun {p p' x} hx hx' => by
    by_contra hne
    exact disjoint_left.1 (hd hne) hx hx'
  have hbb : ∀ (x y : Σ p, Fin (nf p)) s t s' t', |t| ≤ 1 → |t'| ≤ 1 →
      bf x.1 x.2 (s, t) = bf y.1 y.2 (s', t') → x = y ∧ t = t' ∧ ∃ k : ℤ, s' = s + k := by
    rintro ⟨p, i⟩ ⟨p', i'⟩ s t s' t' ht ht' e
    obtain rfl := same (mb ⟨p, i⟩ s t ht) (e ▸ mb ⟨p', i'⟩ s' t' ht')
    obtain ⟨rfl, h'⟩ := (h p).1.2.2.2.1 i i' s t s' t' ht ht' e
    exact ⟨rfl, h'⟩
  have haa : ∀ (x y : Σ p, Fin (mf p)), ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      ∀ q' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
        af x.1 x.2 q = af y.1 y.2 q' → x = y ∧ q = q' := by
    rintro ⟨p, i⟩ ⟨p', i'⟩ q hq q' hq' e
    obtain rfl := same (ma ⟨p, i⟩ q hq) (e ▸ ma ⟨p', i'⟩ q' hq')
    obtain ⟨rfl, h'⟩ := (h p).2.2.2.2.1 i i' q hq q' hq' e
    exact ⟨rfl, h'⟩
  have hba : ∀ (x : Σ p, Fin (nf p)) (y : Σ p, Fin (mf p)) s t, |t| ≤ 1 →
      ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, bf x.1 x.2 (s, t) ≠ af y.1 y.2 q := by
    rintro ⟨p, i⟩ ⟨p', i'⟩ s t ht q hq e
    obtain rfl := same (mb ⟨p, i⟩ s t ht) (e ▸ ma ⟨p', i'⟩ q hq)
    exact (h p).2.2.2.2.2.1 i i' s t ht q hq e
  refine ⟨⟨⟨fun j => (h _).1.1 _, fun j => (h _).1.2.1 _, fun j => (h _).1.2.2.1 _,
    fun j j' s t s' t' ht ht' e => ?_, fun j => (h _).1.2.2.2.2 _⟩, fun j => (h _).2.1 _,
    fun j => (h _).2.2.1 _, fun j => (h _).2.2.2.1 _, fun j j' q hq q' hq' e => ?_,
    fun i j s t ht q hq => hba _ _ s t ht q hq, fun j => (h _).2.2.2.2.2.2.1 _,
    fun j => ?_, fun x => ?_⟩, ?_⟩
  · obtain ⟨h1, h2⟩ := hbb _ _ s t s' t' ht ht' e
    exact ⟨eb.injective h1, h2⟩
  · obtain ⟨h1, h2⟩ := haa _ _ q hq q' hq' e
    exact ⟨ea.injective h1, h2⟩
  · obtain ⟨r, r', hr⟩ := (h (ea j).1).2.2.2.2.2.2.2.1 (ea j).2
    obtain ⟨x, hx⟩ := hin _ r
    obtain ⟨x', hx'⟩ := hin _ r'
    exact ⟨x, x', fun t ht => ⟨(hr t ht).1.trans (hx _ ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩).symm,
      (hr t ht).2.trans (hx' t ht).symm⟩⟩
  · obtain ⟨p, r, hr⟩ := hout x
    obtain ⟨i, hi⟩ := (h p).2.2.2.2.2.2.2.2 r
    refine ⟨ea.symm ⟨p, i⟩, ?_⟩
    change af (ea (ea.symm ⟨p, i⟩)).1 (ea (ea.symm ⟨p, i⟩)).2 (0, 0) = ξ x 0 ∨
      af (ea (ea.symm ⟨p, i⟩)).1 (ea (ea.symm ⟨p, i⟩)).2 (1, 0) = ξ x 0
    rw [ea.apply_symm_apply, hr 0 ⟨by norm_num, by norm_num⟩]
    exact hi
  · ext x
    constructor
    · rintro (⟨j, s, t, ht, rfl⟩ | ⟨j, s, t, h0, h1, ht, rfl⟩)
      · exact mem_iUnion.2 ⟨_, mb (eb j) s t ht⟩
      · exact mem_iUnion.2 ⟨_, ma (ea j) (s, t) ⟨⟨h0, h1⟩, abs_le.1 ht⟩⟩
    · intro hx
      obtain ⟨p, ⟨i, s, t, ht, rfl⟩ | ⟨i, s, t, h0, h1, ht, rfl⟩⟩ := mem_iUnion.1 hx
      · exact Or.inl ⟨eb.symm ⟨p, i⟩, s, t, ht,
          congrArg (fun x : Σ p, Fin (nf p) => bf x.1 x.2 (s, t)) (eb.apply_symm_apply ⟨p, i⟩)⟩
      · exact Or.inr ⟨ea.symm ⟨p, i⟩, s, t, h0, h1, ht,
          congrArg (fun x : Σ p, Fin (mf p) => af x.1 x.2 (s, t)) (ea.apply_symm_apply ⟨p, i⟩)⟩

end Skein

end
