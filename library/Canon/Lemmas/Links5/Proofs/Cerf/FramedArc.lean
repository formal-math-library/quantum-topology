/-
Moving a framed arc of the core of a tube in a chart of the level.
-/
import Canon.Lemmas.Links5.Proofs.Cerf.FramedCores
import Canon.Lemmas.Links5.Proofs.Cerf.LevelIsotopy
import Canon.Lemmas.Manifold.ImmersionInjOn

/-!
# Moving framed arcs

An arc of the core of one of the tubes in a level moves in a chart of the level, with its ends
fixed, and carries the framing along.

## Main results

* `Links5.Cerf.exists_areIsotopicTubes_of_arc`.
-/

open Set Filter Function Metric Manifold HandleCalculus.Cerf
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Links5.Cerf

section Strip

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ}

/-- A neighbourhood of a rectangle contains a slab about it. -/
theorem exists_slab_subset {U : Set ((ℝ × ℝ) × ℝ)} (hU : IsOpen U)
    (h : ∀ v ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc a b, ((v, t), (0 : ℝ)) ∈ U) :
    ∃ ε > (0 : ℝ), ∀ v ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc a b, ∀ s ∈ Icc (-ε) ε, ((v, t), s) ∈ U := by
  obtain ⟨u, w, -, hw, hu, h0, huw⟩ := generalized_tube_lemma
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc a b))
    (isCompact_singleton (x := (0 : ℝ))) hU (by
      rintro ⟨⟨v, t⟩, s⟩ ⟨⟨hv, ht⟩, rfl⟩
      exact h v hv t ht)
  obtain ⟨ε, hε, hball⟩ := nhds_basis_closedBall.mem_iff.1 (hw.mem_nhds (h0 rfl))
  exact ⟨ε, hε, fun v hv t ht s hs => huw ⟨hu ⟨hv, ht⟩, hball (by
    simpa [Real.norm_eq_abs] using abs_le.2 hs)⟩⟩

/-- **A moving arc with transverse vectors along it spans moving strips.** -/
theorem exists_strip {O : Set E} (hO : IsOpen O) {c f : ℝ → ℝ → E} {t₀ t₁ : ℝ}
    (hc : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => c q.1 q.2) (univ ×ˢ Ioo t₀ t₁))
    (hf : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => f q.1 q.2) (univ ×ˢ Ioo t₀ t₁))
    (hcO : ∀ v ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo t₀ t₁, c v t ∈ O)
    (hci : ∀ v ∈ Icc (0 : ℝ) 1, InjOn (c v) (Ioo t₀ t₁))
    (hcf : ∀ v ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo t₀ t₁, LinearIndependent ℝ ![deriv (c v) t, f v t])
    (hab : Icc a b ⊆ Ioo t₀ t₁) :
    ∃ ε > (0 : ℝ), ∀ v ∈ Icc (0 : ℝ) 1,
      InjOn (fun q : ℝ × ℝ => c v q.1 + q.2 • f v q.1) (Icc a b ×ˢ Icc (-ε) ε) ∧
      ∀ q ∈ Icc a b ×ˢ Icc (-ε) ε, c v q.1 + q.2 • f v q.1 ∈ O ∧
        Injective (fderiv ℝ (fun q : ℝ × ℝ => c v q.1 + q.2 • f v q.1) q) := by
  set R : Set ((ℝ × ℝ) × ℝ) := {q | q.1.2 ∈ Ioo t₀ t₁}
  have hR : IsOpen R := isOpen_Ioo.preimage continuous_fst.snd
  set H : (ℝ × ℝ) × ℝ → E := fun q => c q.1.1 q.1.2 + q.2 • f q.1.1 q.1.2
  have hH : ContDiffOn ℝ ∞ H R :=
    (hc.comp contDiff_fst.contDiffOn fun q hq => ⟨mem_univ _, hq⟩).add
      (contDiff_snd.contDiffOn.smul (hf.comp contDiff_fst.contDiffOn fun q hq => ⟨mem_univ _, hq⟩))
  have hHd : ∀ q ∈ R, HasFDerivAt H (fderiv ℝ H q) q := fun q hq =>
    ((hH.contDiffAt (hR.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  set G : (ℝ × ℝ) × ℝ → ℝ × E := fun q => (q.1.1, H q)
  have hG : ContDiffOn ℝ ∞ G R := contDiff_fst.fst.contDiffOn.prodMk hH
  have hGd : ∀ q ∈ R, fderiv ℝ G q =
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).prod
        (fderiv ℝ H q) := fun q hq =>
    (((hasFDerivAt_fst (p := q.1)).comp q hasFDerivAt_fst).prodMk (hHd q hq)).fderiv
  -- the velocities of the strips
  have hv : ∀ v, ∀ q : ℝ × ℝ, q.1 ∈ Ioo t₀ t₁ → ∀ z : ℝ × ℝ,
      fderiv ℝ (fun q : ℝ × ℝ => H ((v, q.1), q.2)) q z =
        fderiv ℝ H ((v, q.1), q.2) ((0, z.1), z.2) := fun v q hq z => by
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => ((v, q.1), q.2)) (((0 : ℝ × ℝ →L[ℝ] ℝ).prod
        (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
      ((hasFDerivAt_const v q).prodMk hasFDerivAt_fst).prodMk hasFDerivAt_snd
    have h2 : HasFDerivAt (fun q : ℝ × ℝ => H ((v, q.1), q.2)) _ q :=
      HasFDerivAt.comp (g := H) q (hHd ((v, q.1), q.2) hq) h1
    rw [h2.fderiv]
    rfl
  have hG0 : ∀ v ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo t₀ t₁, Injective (fderiv ℝ G ((v, t), 0)) := by
    intro v hv' t ht
    refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    rw [hGd _ ht] at hz
    obtain ⟨⟨z0, z1⟩, z2⟩ := z
    obtain rfl : z0 = 0 := congrArg Prod.fst hz
    have h3 : fderiv ℝ H ((v, t), 0) ((0, z1), z2) = 0 := congrArg Prod.snd hz
    have hd : ∀ g : ℝ → ℝ → E, ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => g q.1 q.2) (univ ×ˢ Ioo t₀ t₁) →
        HasDerivAt (g v) (deriv (g v) t) t := fun g hg =>
      (((hg.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun s hs => ⟨mem_univ v,
        hs⟩).contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
    have h4 : HasFDerivAt (fun q : ℝ × ℝ => c v q.1 + q.2 • f v q.1) _ (t, (0 : ℝ)) :=
      ((hd c hc).hasFDerivAt.comp (t, (0 : ℝ)) hasFDerivAt_fst).add
        ((hasFDerivAt_snd (p := (t, (0 : ℝ)))).smul
          ((hd f hf).hasFDerivAt.comp (t, (0 : ℝ)) hasFDerivAt_fst))
    have h5 := hv v (t, 0) ht (z1, z2)
    rw [h3, h4.fderiv] at h5
    have h6 := LinearIndependent.pair_iff.1 (hcf v hv' t ht) z1 z2 (by simpa using h5)
    rw [h6.1, h6.2]
    rfl
  set C : Set ((ℝ × ℝ) × ℝ) := (Icc 0 1 ×ˢ Icc a b) ×ˢ {0}
  have hC : ∀ q ∈ C, q.1.1 ∈ Icc (0 : ℝ) 1 ∧ q.1.2 ∈ Ioo t₀ t₁ ∧ q = ((q.1.1, q.1.2), 0) :=
    fun q hq => ⟨hq.1.1, hab hq.1.2, Prod.ext rfl hq.2⟩
  have hGi : InjOn G C := by
    intro q hq q' hq' e
    obtain ⟨h1, h2, h3⟩ := hC q hq
    obtain ⟨h1', h2', h3'⟩ := hC q' hq'
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    rw [h3, h3', ← e1] at e2
    rw [h3, h3', ← e1, hci _ h1 h2 h2' (by simpa [H] using e2)]
  obtain ⟨T, hT, hTi⟩ := hGi.exists_mem_nhdsSet ((isCompact_Icc.prod isCompact_Icc).prod
    isCompact_singleton) (fun q hq => (hG.contDiffAt (hR.mem_nhds (hC q hq).2.1)).continuousAt)
    fun q hq => exists_mem_nhds_injOn_of_injective_mfderiv (J := 𝓘(ℝ, (ℝ × ℝ) × ℝ))
      (I := 𝓘(ℝ, ℝ × E))
      ((hG.contDiffAt (hR.mem_nhds (hC q hq).2.1)).of_le (by simp)).contMDiffAt (by
        obtain ⟨h1, h2, h3⟩ := hC q hq
        rw [mfderiv_eq_fderiv, h3]
        exact hG0 _ h1 _ h2)
  obtain ⟨ε, hε, hεU⟩ := exists_slab_subset (a := a) (b := b) (isOpen_interior (s := T) |>.inter
    (((hG.continuousOn_fderiv_of_isOpen hR (by simp)).isOpen_inter_preimage hR
      ContinuousLinearMap.isOpen_injective).inter (hH.continuousOn.isOpen_inter_preimage hR hO)))
    fun v hv t ht => ⟨subset_interior_iff_mem_nhdsSet.2 hT ⟨⟨hv, ht⟩, rfl⟩,
      ⟨hab ht, hG0 v hv t (hab ht)⟩, hab ht, by simpa [H] using hcO v hv t (hab ht)⟩
  refine ⟨ε, hε, fun v hv' => ⟨fun q hq q' hq' e => ?_, fun q hq => ?_⟩⟩
  · have h1 := Prod.mk.inj (hTi (interior_subset (hεU v hv' q.1 hq.1 q.2 hq.2).1)
      (interior_subset (hεU v hv' q'.1 hq'.1 q'.2 hq'.2).1) (Prod.ext rfl e))
    exact Prod.ext (Prod.mk.inj h1.1).2 h1.2
  · obtain ⟨-, ⟨hqR, hqi⟩, -, hqO⟩ := hεU v hv' q.1 hq.1 q.2 hq.2
    refine ⟨hqO, (injective_iff_map_eq_zero _).2 fun z hz => ?_⟩
    have h1 := hv v q hqR z
    rw [show fderiv ℝ (fun q : ℝ × ℝ => H ((v, q.1), q.2)) q z = 0 from hz] at h1
    have h2 := Prod.mk.inj (hqi (a₁ := ((0, z.1), z.2)) (a₂ := ((0, 0), 0)) (by
      rw [hGd _ hqR, show (((0, 0), 0) : (ℝ × ℝ) × ℝ) = 0 from rfl, map_zero]
      exact Prod.ext rfl h1.symm))
    exact Prod.ext (Prod.mk.inj h2.1).2 h2.2

end Strip

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] {h : M → ℝ} {m : ℕ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A framed arc of the core of a tube may be moved in a chart of the level.**  The tubes stay
as they are near the other points of the cores. -/
theorem exists_areIsotopicTubes_of_arc (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h x ≠ 0) {T : Fin m → ℝ × ℂ → M}
    (hT : IsTubeSystem {x | h x = 0} T) (i : Fin m)
    -- the chart
    {β : E → M} {O : Set E} (hO : IsOpen O)
    (hβ : ContMDiffOn 𝓘(ℝ, E) (𝓡 4) ∞ β O) (hβi : InjOn β O)
    (hβd : ∀ q ∈ O, Injective (mfderiv 𝓘(ℝ, E) (𝓡 4) β q)) (hβl : ∀ q ∈ O, h (β q) = 0)
    -- the moving arc `c` with the framing `f`
    {t₀ t₁ : ℝ} (h01 : t₀ < t₁) (h10 : t₁ ≤ t₀ + 2 * π) {c f : ℝ → ℝ → E}
    (hc : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => c q.1 q.2) (univ ×ˢ Ioo t₀ t₁))
    (hf : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => f q.1 q.2) (univ ×ˢ Ioo t₀ t₁))
    (hcO : ∀ v ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo t₀ t₁, c v t ∈ O)
    (hci : ∀ v ∈ Icc (0 : ℝ) 1, InjOn (c v) (Ioo t₀ t₁))
    (hcf : ∀ v ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo t₀ t₁, LinearIndependent ℝ ![deriv (c v) t, f v t])
    {δ : ℝ} (hδ : 0 < δ) (hend : ∀ v ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo t₀ t₁, t < t₀ + δ ∨ t₁ - δ < t →
      c v t = c 0 t ∧ f v t = f 0 t)
    -- it begins at the tube and does not meet the rest
    (h0 : ∀ t ∈ Ioo t₀ t₁, T i (t, 0) = β (c 0 t) ∧
      IsFramed (T i) t (mfderiv 𝓘(ℝ, E) (𝓡 4) β (c 0 t) (f 0 t)))
    (hrest : ∀ v ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo t₀ t₁, ∀ s ∈ Icc t₁ (t₀ + 2 * π),
      β (c v t) ≠ T i (s, 0))
    (hoff : ∀ v ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo t₀ t₁, ∀ k, k ≠ i → ∀ s, β (c v t) ≠ T k (s, 0)) :
    ∃ T' : Fin m → ℝ × ℂ → M, AreIsotopicTubes {x | h x = 0} T T' ∧
      (∀ k, k ≠ i → ∀ t, T' k =ᶠ[𝓝 (t, 0)] T k) ∧
      (∀ t ∈ Icc t₁ (t₀ + 2 * π), T' i =ᶠ[𝓝 (t, 0)] T i) ∧
      ∀ t ∈ Ioo t₀ t₁, T' i (t, 0) = β (c 1 t) ∧
        IsFramed (T' i) t (mfderiv 𝓘(ℝ, E) (𝓡 4) β (c 1 t) (f 1 t)) := by
  set d : ℝ := min δ ((t₁ - t₀) / 4)
  have hd0 : 0 < d := lt_min hδ (by linarith)
  have hdδ : d ≤ δ := min_le_left _ _
  have hd4 : 4 * d ≤ t₁ - t₀ := by linarith [min_le_right δ ((t₁ - t₀) / 4)]
  -- the parts of the cores which stay
  set J : Fin m → Set ℝ := fun k =>
    if k = i then Icc (t₁ - d / 2) (t₀ + 2 * π + d / 2) else Icc 0 (0 + 2 * π) with hJ
  set B : Set M := ⋃ k, (fun t => T k (t, 0)) '' J k
  have hTc : ∀ k, Continuous fun t => T k (t, 0) := fun k =>
    (hT.contMDiff k).continuous.comp (continuous_id.prodMk continuous_const)
  have hB : IsClosed B := (isCompact_iUnion fun k => IsCompact.image (by
    by_cases hk : k = i
    · simpa only [hJ, if_pos hk] using isCompact_Icc
    · simpa only [hJ, if_neg hk] using isCompact_Icc) (hTc k)).isClosed
  have hBi : ∀ t ∈ Icc (t₁ - d / 2) (t₀ + 2 * π + d / 2), T i (t, 0) ∈ B := fun t ht =>
    mem_iUnion.2 ⟨i, t, by simpa [hJ] using ht, rfl⟩
  have hBk : ∀ k, k ≠ i → ∀ t, T k (t, 0) ∈ B := fun k hk t => by
    have hper : Periodic (fun t => T k (t, 0)) (2 * π) := fun t => hT.periodic k t 0
    refine mem_iUnion.2 ⟨k, ?_⟩
    rw [show J k = Icc 0 (0 + 2 * π) from if_neg hk, hper.image_Icc Real.two_pi_pos]
    exact ⟨t, rfl⟩
  have hper : ∀ t, T i (t + 2 * π, 0) = T i (t, 0) := fun t => hT.periodic i t 0
  have hcB : ∀ v ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (t₀ + 5 * d / 8) (t₁ - 5 * d / 8), β (c v t) ∉ B := by
    intro v hv t ht hmem
    obtain ⟨k, s, hs, e⟩ := mem_iUnion.1 hmem
    have ht' : t ∈ Ioo t₀ t₁ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    by_cases hk : k = i
    · subst hk
      rw [show J k = Icc (t₁ - d / 2) (t₀ + 2 * π + d / 2) from if_pos rfl] at hs
      have hin : ∀ s ∈ Ioo t₀ t₁, (s < t₀ + δ ∨ t₁ - δ < s) → T k (s, 0) = β (c v t) → t = s :=
        fun s hs h e => hci v hv ht' hs (hβi (hcO v hv t ht') (hcO v hv s hs) (by
          rw [(hend v hv s hs h).1, ← (h0 s hs).1, e]))
      rcases lt_or_ge s t₁ with h1 | h1
      · have := hin s ⟨by linarith [hs.1], h1⟩ (.inr (by linarith [hs.1])) e
        linarith [ht.2, hs.1]
      · rcases le_or_gt s (t₀ + 2 * π) with h2 | h2
        · exact hrest v hv t ht' s ⟨h1, h2⟩ e.symm
        · have := hin (s - 2 * π) ⟨by linarith, by linarith [hs.2]⟩ (.inl (by linarith [hs.2])) (by
            rw [← hper, sub_add_cancel]
            exact e)
          linarith [ht.1, hs.2]
    · exact hoff v hv t ht' k hk s e.symm
  -- the strips along the moving arc
  have hsub : Ioo (t₀ + 5 * d / 8) (t₁ - 5 * d / 8) ⊆ Ioo t₀ t₁ :=
    Ioo_subset_Ioo (by linarith) (by linarith)
  obtain ⟨ε₁, hε₁, hs₁⟩ := exists_strip hO hc hf hcO hci hcf (a := t₀ + d / 4) (b := t₁ - d / 4)
    (Icc_subset_Ioo (by linarith) (by linarith))
  obtain ⟨ε₂, hε₂, hs₂⟩ := exists_strip
    (hβ.continuousOn.isOpen_inter_preimage hO hB.isOpen_compl)
    (hc.mono (prod_mono Subset.rfl hsub)) (hf.mono (prod_mono Subset.rfl hsub))
    (fun v hv t ht => ⟨hcO v hv t (hsub ht), hcB v hv t ht⟩) (fun v hv => (hci v hv).mono hsub)
    (fun v hv t ht => hcf v hv t (hsub ht)) (a := t₀ + 3 * d / 4) (b := t₁ - 3 * d / 4)
    (Icc_subset_Ioo (by linarith) (by linarith))
  set ε : ℝ := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  set S : ℝ × ℝ × ℝ → E := fun q => c q.1 q.2.1 + q.2.2 • f q.1 q.2.1 with hSdef
  set N : Set (ℝ × ℝ) := Ioo (t₀ + d / 4) (t₁ - d / 4) ×ˢ Ioo (-ε) ε
  set K : Set (ℝ × ℝ) := Icc (t₀ + d / 2) (t₁ - d / 2) ×ˢ Icc (-(ε / 2)) (ε / 2)
  set K₁ : Set (ℝ × ℝ) := Icc (t₀ + 3 * d / 4) (t₁ - 3 * d / 4) ×ˢ Icc (-(ε / 2)) (ε / 2)
  have hN₁ : N ⊆ Icc (t₀ + d / 4) (t₁ - d / 4) ×ˢ Icc (-ε₁) ε₁ := prod_mono Ioo_subset_Icc_self
    (Ioo_subset_Icc_self.trans (Icc_subset_Icc (neg_le_neg (min_le_left _ _)) (min_le_left _ _)))
  have hKN : K ⊆ N := prod_mono (Icc_subset_Ioo (by linarith) (by linarith))
    (Icc_subset_Ioo (by linarith) (by linarith))
  have hK₁K : K₁ ⊆ K := prod_mono (Icc_subset_Icc (by linarith) (by linarith)) Subset.rfl
  have hSs : ContDiffOn ℝ ∞ S (univ ×ˢ N) := by
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (q.1, q.2.1) :=
      contDiff_fst.prodMk contDiff_snd.fst
    have h2 : MapsTo (fun q : ℝ × ℝ × ℝ => (q.1, q.2.1)) (univ ×ˢ N) (univ ×ˢ Ioo t₀ t₁) :=
      fun q hq => ⟨mem_univ _, by linarith [hq.2.1.1], by linarith [hq.2.1.2]⟩
    exact (hc.comp h1.contDiffOn h2).add
      (contDiff_snd.snd.contDiffOn.smul (hf.comp h1.contDiffOn h2))
  have hSO : ∀ v ∈ Icc (0 : ℝ) 1, ∀ q ∈ N, S (v, q) ∈ O := fun v hv q hq =>
    ((hs₁ v hv).2 q (hN₁ hq)).1
  have hF : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) (𝓡 4) ∞ (fun q : ℝ × ℝ × ℝ => β (S q))
      (Icc 0 1 ×ˢ N) :=
    hβ.comp (f := S) (hSs.contMDiffOn.comp (contMDiff_fst.prodMk_space contMDiff_snd).contMDiffOn
      fun q hq => ⟨mem_univ _, hq.2⟩) fun q hq => hSO q.1 hq.1 q.2 hq.2
  have hFB : (fun q : ℝ × ℝ × ℝ => β (S q)) '' (Icc 0 1 ×ˢ K₁) ⊆ Bᶜ := by
    rintro _ ⟨q, hq, rfl⟩
    exact ((hs₂ q.1 hq.1).2 q.2 ⟨hq.2.1, by linarith [hq.2.2.1, min_le_right ε₁ ε₂],
      by linarith [hq.2.2.2, min_le_right ε₁ ε₂]⟩).1.2
  obtain ⟨W, hW, hFW, hWB⟩ := ((isCompact_Icc.prod (isCompact_Icc.prod
    isCompact_Icc)).image_of_continuousOn (hF.continuousOn.mono
      (prod_mono Subset.rfl (hK₁K.trans hKN)))).exists_isOpen_closure_subset
        (hB.isOpen_compl.mem_nhdsSet.2 hFB)
  have hNo : IsOpen N := isOpen_Ioo.prod isOpen_Ioo
  have himm : ∀ v ∈ Icc (0 : ℝ) 1, ∀ q ∈ K,
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 4) (fun q => β (S (v, q))) q) := fun v hv q hq => by
    have h1 := (hs₁ v hv).2 q (hN₁ (hKN hq))
    have h2 : MDifferentiableAt 𝓘(ℝ, E) (𝓡 4) β (S (v, q)) :=
      (hβ.contMDiffAt (hO.mem_nhds h1.1)).mdifferentiableAt (by simp)
    have h3 : DifferentiableAt ℝ (fun q => S (v, q)) q :=
      ((hSs.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun q hq =>
        ⟨mem_univ v, hq⟩).contDiffAt (hNo.mem_nhds (hKN hq))).differentiableAt (by simp)
    rw [show (fun q => β (S (v, q))) = β ∘ fun q => S (v, q) from rfl,
      mfderiv_comp q h2 h3.mdifferentiableAt, mfderiv_eq_fderiv]
    exact (hβd _ h1.1).comp h1.2
  obtain ⟨g, hgF, hgW, hgs, hgT⟩ := exists_level_isotopy_of_stationary hh hreg hNo hF
    (fun v hv q hq => hβl _ (hSO v hv q hq)) (isCompact_Icc.prod isCompact_Icc) hKN
    (fun v hv q hq q' hq' e => (hs₁ v hv).1 (hN₁ (hKN hq)) (hN₁ (hKN hq'))
      (hβi (hSO v hv q (hKN hq)) (hSO v hv q' (hKN hq')) e)) himm
    (isCompact_Icc.prod isCompact_Icc) hK₁K (fun q hq hq' v hv => by
      have h1 : q.1 < t₀ + δ ∨ t₁ - δ < q.1 := by
        by_contra! h1
        exact hq' ⟨⟨by linarith, by linarith⟩, hq.2⟩
      have h2 := hend v hv q.1 ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩ h1
      simp only [hSdef, h2.1, h2.2]) hW fun v hv q hq => hFW ⟨(v, q), ⟨hv, hq⟩, rfl⟩
  have hstay : ∀ k t, T k (t, 0) ∈ B → (fun p => g (T k p)) =ᶠ[𝓝 (t, 0)] T k := fun k t ht => by
    filter_upwards [(hT.contMDiff k).continuous.continuousAt (isClosed_closure.isOpen_compl.mem_nhds
      (fun h => hWB h ht : T k (t, 0) ∈ (closure W)ᶜ))] with p hp using
        hgW _ fun h => hp (subset_closure h)
  refine ⟨fun k p => g (T k p), hgT m T hT, fun k hk t => hstay k t (hBk k hk t), fun t ht =>
    hstay i t (hBi t ⟨by linarith [ht.1], by linarith [ht.2]⟩), fun t ht => ?_⟩
  by_cases hK : t ∈ Icc (t₀ + d / 2) (t₁ - d / 2)
  · have hκ : ∀ v ∈ Icc (0 : ℝ) 1, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 4) (fun s => β (S (v, t, s))) 0
        ((mfderiv 𝓘(ℝ, E) (𝓡 4) β (c v t)).comp
          (ContinuousLinearMap.toSpanSingleton ℝ (f v t))) := by
      intro v hv
      have h1 : HasDerivAt (fun s : ℝ => S (v, t, s)) (f v t) 0 := by
        simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (f v t)).const_add (c v t)
      have h2 : HasMFDerivAt 𝓘(ℝ, E) (𝓡 4) β (S (v, t, 0)) (mfderiv 𝓘(ℝ, E) (𝓡 4) β (c v t)) := by
        rw [show S (v, t, 0) = c v t by simp [S]]
        exact ((hβ.contMDiffAt (hO.mem_nhds (hcO v hv t ht))).mdifferentiableAt
          (by simp)).hasMFDerivAt
      exact h2.comp (0 : ℝ) h1.hasFDerivAt.hasMFDerivAt
    have h1 : ∀ s ∈ Icc (-(ε / 2)) (ε / 2), g (β (S (0, t, s))) = β (S (1, t, s)) := fun s hs =>
      hgF (t, s) ⟨hK, hs⟩
    have e : ∀ v, S (v, t, 0) = c v t := fun v => by simp [S]
    refine ⟨by simpa only [e, ← (h0 t ht).1] using h1 0 ⟨by linarith, by linarith⟩, ?_⟩
    have h2 := IsFramed.comp hgs (hT.contMDiff i) (hT.mem i) (t := t) (by rw [e, (h0 t ht).1])
      (hκ 0 (left_mem_Icc.2 zero_le_one)) (hκ 1 (right_mem_Icc.2 zero_le_one)) (by
        filter_upwards [Ioo_mem_nhds (show -(ε / 2) < 0 by linarith) (half_pos hε)] with s hs
        exact ⟨hβl _ (hSO 0 (left_mem_Icc.2 zero_le_one) (t, s) (hKN ⟨hK, Ioo_subset_Icc_self hs⟩)),
          h1 s (Ioo_subset_Icc_self hs)⟩) (by
        show IsFramed (T i) t (mfderiv 𝓘(ℝ, E) (𝓡 4) β (c 0 t) ((1 : ℝ) • f 0 t))
        rw [one_smul]
        exact (h0 t ht).2)
    rw [← one_smul ℝ (f 1 t)]
    exact h2
  · have h1 : T i (t, 0) ∈ B := by
      rcases lt_or_ge (t₁ - d / 2) t with h1 | h1
      · exact hBi t ⟨h1.le, by linarith [ht.2]⟩
      · rw [← hper]
        exact hBi _ ⟨by linarith [ht.1], by linarith [not_le.1 fun h2 => hK ⟨h2, h1⟩]⟩
    have h2 := hend 1 (right_mem_Icc.2 zero_le_one) t ht (by
      by_contra! h2
      exact hK ⟨by linarith, by linarith⟩)
    rw [h2.1, h2.2, ← (h0 t ht).1]
    exact ⟨(hstay i t h1).self_of_nhds, (isFramed_congr (hstay i t h1)).2 (h0 t ht).2⟩

end Links5.Cerf
