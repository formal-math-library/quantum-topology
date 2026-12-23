import Canon.Other.Proofs.Lemmas.Analysis.IncreasingSqueeze
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.EndLevel
import Canon.Other.Proofs.Lemmas.Manifold.FibreInterpolation
import Canon.Other.Proofs.Lemmas.Manifold.Supported.Diffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Sides

/-!
# Heights of sides with collars

A side with a collar of its compact frontier is where a smooth function is negative, the function
being the time near the frontier. The collar may be turned round, which exchanges the side with the
outside, and a wide band of it may be squeezed near the frontier by a diffeomorphism of the
manifold.

## Main results

* `IsSideCollar.turn`: the outside as a side;
* `IsSideCollar.exists_height`: the function;
* `IsSideCollar.isConnected_closure`: the closed side is connected;
* `IsSideCollar.exists_timeChange`, `IsSideCollar.exists_squeeze`: the diffeomorphisms.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.IsSideCollar

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X]
  {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [CompactSpace F] {C : F × ℝ → X} {U : Set X}

omit [IsManifold (𝓡 3) ∞ X] [IsManifold (𝓡 2) ∞ F] [CompactSpace F] in
/-- A point of the collar is outside the closed side exactly at positive times. -/
theorem mem_compl_closure_iff (h : IsSideCollar C U) (p : F) (t : ℝ) :
    C (p, t) ∈ (closure U)ᶜ ↔ 0 < t := by
  rw [mem_compl_iff, closure_eq_self_union_frontier, mem_union, not_or, h.mem_iff, h.frontier_eq,
    h.injective.mem_set_image]
  simp only [mem_prod, mem_univ, true_and, mem_singleton_iff, not_lt]
  exact ⟨fun ⟨h0, hne⟩ => h0.lt_of_ne' hne, fun ht => ⟨ht.le, ht.ne'⟩⟩

variable [T2Space X]

omit [IsManifold (𝓡 3) ∞ X] [IsManifold (𝓡 2) ∞ F] [CompactSpace F] [T2Space X] in
/-- The collar turned round is a collar of the outside. -/
theorem turn (h : IsSideCollar C U) :
    IsSideCollar (fun z => C (z.1, -z.2)) (closure U)ᶜ := by
  have hneg : IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t : ℝ => -t) :=
    (ContinuousLinearEquiv.neg ℝ (M := ℝ)).toDiffeomorph.isLocalDiffeomorph
  refine ⟨h.isLocalDiffeomorph.comp ((Diffeomorph.refl (𝓡 2) F ∞).isLocalDiffeomorph.prodMap hneg),
    fun a b hab => ?_, fun p t => by rw [h.mem_compl_closure_iff, neg_pos],
    isClosed_closure.isOpen_compl, ?_⟩
  · have := h.injective hab
    simp only [Prod.mk.injEq, neg_inj] at this
    exact Prod.ext this.1 this.2
  · rw [frontier_compl]
    refine Subset.antisymm ((frontier_closure_subset).trans h.frontier_eq.le |>.trans ?_) ?_
    · rintro _ ⟨⟨p, t⟩, ⟨-, rfl : t = 0⟩, rfl⟩
      exact ⟨(p, 0), ⟨trivial, rfl⟩, by simp⟩
    · rintro _ ⟨⟨p, t⟩, ⟨-, rfl : t = 0⟩, rfl⟩
      rw [isClosed_closure.frontier_eq]
      have hc : Continuous fun s : ℝ => C (p, s) :=
        h.isLocalDiffeomorph.contMDiff.continuous.comp (continuous_const.prodMk continuous_id)
      refine ⟨frontier_subset_closure (h.frontier_eq ▸ ⟨(p, 0), ⟨trivial, rfl⟩, by simp⟩),
        fun hi => ?_⟩
      obtain ⟨s, hs, hs0⟩ := (((hc.tendsto 0).eventually (isOpen_interior.mem_nhds
        (by simpa using hi))).filter_mono nhdsWithin_le_nhds |>.and self_mem_nhdsWithin
        : ∀ᶠ s in 𝓝[>] (0 : ℝ), C (p, s) ∈ interior (closure U) ∧ s ∈ Ioi (0 : ℝ)).exists
      exact (h.mem_compl_closure_iff p s).2 hs0 (interior_subset hs)

omit [IsManifold (𝓡 3) ∞ X] [IsManifold (𝓡 2) ∞ F] in
/-- The part of the collar between two times is closed. -/
theorem isClosed_band (h : IsSideCollar C U) (a b : ℝ) :
    IsClosed (C '' (univ ×ˢ Icc a b)) :=
  ((isCompact_univ.prod isCompact_Icc).image h.isLocalDiffeomorph.contMDiff.continuous).isClosed

omit [IsManifold (𝓡 3) ∞ X] [IsManifold (𝓡 2) ∞ F] in
/-- The side and the outside are the signs of a smooth function which is the time near the
frontier. -/
theorem exists_height [Nonempty F] (h : IsSideCollar C U) :
    ∃ k : X → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k ∧ (∀ x, k x < 0 ↔ x ∈ U) ∧
      (∀ x, 0 < k x ↔ x ∈ (closure U)ᶜ) ∧ ∀ p t, |t| ≤ 1 / 2 → k (C (p, t)) = t := by
  classical
  obtain ⟨σ, hσ, hσid, hσ1, hσn, -, hσpos, hσ0⟩ := exists_signProfile
  have hC := h.isLocalDiffeomorph
  have hco : IsOpen (range C) :=
    (IsLocalHomeomorph.isOpenEmbedding_of_injective hC.isLocalHomeomorph h.injective).isOpen_range
  set k : X → ℝ := fun x =>
    if x ∈ range C then σ (invFun C x).2 else if x ∈ U then -1 else 1 with hk
  have hin : ∀ p t, k (C (p, t)) = σ t := fun p t => by
    simp [hk, leftInverse_invFun h.injective (p, t)]
  have hfr : ∀ x ∉ range C, x ∉ frontier U := fun x hx hx' => by
    rw [h.frontier_eq] at hx'
    exact hx (image_subset_range _ _ hx')
  have hkU : ∀ x ∉ range C, x ∈ U → k x = -1 := fun x hx hxU => by
    rw [hk]; exact (if_neg hx).trans (if_pos hxU)
  have hkc : ∀ x ∉ range C, x ∉ U → k x = 1 := fun x hx hxU => by
    rw [hk]; exact (if_neg hx).trans (if_neg hxU)
  have hsm : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k := fun x => by
    by_cases hx : x ∈ range C
    · obtain ⟨z, rfl⟩ := hx
      have hd := hC z
      have hev : k =ᶠ[𝓝 (C z)] fun y => σ (hd.localInverse y).2 := by
        filter_upwards [hd.localInverse_eventuallyEq_right] with y hy
        conv_lhs => rw [← show C (hd.localInverse y) = y from hy]
        rw [hin]
      exact ((hσ.contMDiff.comp contMDiff_snd).contMDiffAt.comp (C z)
        (hd.contmdiffOn_localInverse.contMDiffAt
          (hd.localInverse_open_source.mem_nhds hd.localInverse_mem_source))).congr_of_eventuallyEq
        hev
    · have hB : x ∉ C '' (univ ×ˢ Icc (-1) 1) := fun h' => hx (image_subset_range _ _ h')
      by_cases hxU : x ∈ U
      · refine (contMDiffAt_const (c := (-1 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [(h.isClosed_band (-1) 1).isOpen_compl.mem_nhds hB,
          h.isOpen.mem_nhds hxU] with y hyB hyU
        by_cases hy : y ∈ range C
        · obtain ⟨⟨p, t⟩, rfl⟩ := hy
          have ht := (h.mem_iff p t).1 hyU
          rw [hin, hσn t]
          by_contra! hlt
          exact hyB ⟨(p, t), ⟨trivial, hlt.le, by linarith⟩, rfl⟩
        · exact hkU y hy hyU
      · have hxc : x ∈ (closure U)ᶜ := fun h' => by
          rw [closure_eq_self_union_frontier] at h'
          exact h'.elim hxU (hfr x hx)
        refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [(h.isClosed_band (-1) 1).isOpen_compl.mem_nhds hB,
          isClosed_closure.isOpen_compl.mem_nhds hxc] with y hyB hyc
        by_cases hy : y ∈ range C
        · obtain ⟨⟨p, t⟩, rfl⟩ := hy
          have ht := (h.mem_compl_closure_iff p t).1 hyc
          rw [hin, hσ1 t]
          by_contra! hlt
          exact hyB ⟨(p, t), ⟨trivial, by linarith, hlt.le⟩, rfl⟩
        · exact hkc y hy fun h' => hyc (subset_closure h')
  refine ⟨k, hsm, fun x => ?_, fun x => ?_, fun p t ht => by rw [hin, hσid t ht]⟩
  · by_cases hx : x ∈ range C
    · obtain ⟨⟨p, t⟩, rfl⟩ := hx
      rw [hin, h.mem_iff]
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · have h0 : σ t ≠ 0 := mt (hσ0 t).1 ht.ne
        have h1 : ¬0 < σ t := fun h' => ((hσpos t).1 h').not_gt ht
        exact iff_of_true (lt_of_le_of_ne (not_lt.1 h1) h0) ht
      · simp [(hσ0 0).2 rfl]
      · exact iff_of_false ((hσpos t).2 ht).not_gt ht.not_gt
    · by_cases hxU : x ∈ U
      · simp [hkU x hx hxU, hxU]
      · simp [hkc x hx hxU, hxU]
  · by_cases hx : x ∈ range C
    · obtain ⟨⟨p, t⟩, rfl⟩ := hx
      rw [hin, h.mem_compl_closure_iff, hσpos]
    · by_cases hxU : x ∈ U
      · simp [hkU x hx hxU, subset_closure hxU]
      · have hnc : x ∉ closure U := fun h' => by
          rw [closure_eq_self_union_frontier] at h'
          exact h'.elim hxU (hfr x hx)
        simp [hkc x hx hxU, hnc]

omit [T2Space X] [CompactSpace F] [IsManifold (𝓡 2) ∞ F] [IsManifold (𝓡 3) ∞ X] in
/-- The closed side of a connected surface in a connected manifold is connected. -/
theorem isConnected_closure [ConnectedSpace X] [ConnectedSpace F] (h : IsSideCollar C U) :
    IsConnected (closure U) := by
  have hS : IsConnected (frontier U) := by
    rw [h.frontier_eq]
    exact (isConnected_univ.prod isConnected_singleton).image _
      h.isLocalDiffeomorph.contMDiff.continuous.continuousOn
  refine ⟨hS.nonempty.mono frontier_subset_closure,
    (isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_closure).2
      fun u v hu hv hUuv huv => ?_⟩
  have hkey : ∀ u v : Set X, IsClosed u → IsClosed v → closure U ⊆ u ∪ v → Disjoint u v →
      frontier U ⊆ u → closure U ⊆ u := by
    intro u v hu hv hcov hd hSu
    have hsub : closure U ∩ v = U \ u := by
      ext x
      constructor
      · rintro ⟨hxc, hxv⟩
        refine ⟨(closure_eq_self_union_frontier U ▸ hxc).resolve_right fun h' =>
          disjoint_left.1 hd (hSu h') hxv, fun h' => disjoint_left.1 hd h' hxv⟩
      · exact fun ⟨hxU, hxu⟩ => ⟨subset_closure hxU, (hcov (subset_closure hxU)).resolve_left hxu⟩
    have hclopen : IsClopen (U \ u) := ⟨hsub ▸ isClosed_closure.inter hv, h.isOpen.sdiff hu⟩
    rcases isClopen_iff.1 hclopen with h0 | h1
    · intro x hx
      by_contra hxu
      exact (h0 ▸ hsub ▸ ⟨hx, (hcov hx).resolve_left hxu⟩ : x ∈ (∅ : Set X))
    · obtain ⟨x, hx⟩ := hS.nonempty
      exact absurd (hSu hx) (h1 ▸ mem_univ x : x ∈ U \ u).2
  rcases (isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_frontier).1 hS.isPreconnected
    u v hu hv (frontier_subset_closure.trans hUuv) huv with h' | h'
  · exact Or.inl (hkey u v hu hv hUuv huv h')
  · exact Or.inr (hkey v u hv hu (by rwa [union_comm]) huv.symm h')

variable [Nonempty F]

/-- An increasing change of time which moves no time outside a bounded interval is carried out on
the collar by a diffeomorphism. -/
theorem exists_timeChange (h : IsSideCollar C U) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hθd : ∀ t, 0 < deriv θ t) {a : ℝ} (hfix : ∀ t, t ∉ Ioo (-a) a → θ t = t) :
    ∃ Φ : X ≃ₘ⟮𝓡 3, 𝓡 3⟯ X, ∀ p t, Φ (C (p, t)) = C (p, θ t) := by
  obtain ⟨G, hG⟩ := Manifold.exists_diffeomorph_fibreMap (I := 𝓡 2) (Z := F) (h := fun q => θ q.2)
    (hθ.contMDiff.comp contMDiff_snd) (fun _ r => hθd r) (a := a)
    (fun _ r hr => hfix r fun h' => hr (Ioo_subset_Icc_self h'))
  have : Nonempty (F × ℝ) := inferInstance
  obtain ⟨Φ, -, hΦ, -, -⟩ := exists_diffeomorph_extend (I := 𝓡 3) (J := (𝓡 2).prod 𝓘(ℝ)) (P := ℝ)
    (IsLocalHomeomorph.isOpenEmbedding_of_injective h.isLocalDiffeomorph.isLocalHomeomorph
      h.injective)
    h.isLocalDiffeomorph.contMDiff
    (fun z => ((h.isLocalDiffeomorph z).mfderivToContinuousLinearEquiv (by simp)).bijective)
    (g := fun _ => G) (G.contMDiff.comp contMDiff_snd) (fun _ => G.bijective)
    (fun _ z => ((G.isLocalDiffeomorph z).mfderivToContinuousLinearEquiv (by simp)).bijective)
    (isCompact_univ.prod (isCompact_Icc (a := -a) (b := a)))
    fun _ z hz => by rw [hG, hfix z.2 fun h' => hz ⟨trivial, Ioo_subset_Icc_self h'⟩]
  exact ⟨Φ 0, fun p t => by rw [hΦ, hG]⟩

/-- A wide band of the collar is squeezed near the frontier by a diffeomorphism. -/
theorem exists_squeeze (h : IsSideCollar C U) {δ T : ℝ} (hδ : 0 < δ) (hT : 0 < T) :
    ∃ (Φ : X ≃ₘ⟮𝓡 3, 𝓡 3⟯ X) (θ : ℝ → ℝ), (∀ p t, Φ (C (p, t)) = C (p, θ t)) ∧
      ∀ t, |t| ≤ T → |θ t| < δ := by
  obtain ⟨θ, hθ, hθd, hθfix, hθT⟩ := exists_increasing_squeeze (l := -(T + 1)) (l' := -T) (m := 0)
    (r' := T) (r := T + 1) (by linarith) (by linarith) hT.le (by linarith) hδ
  obtain ⟨Φ, hΦ⟩ := h.exists_timeChange hθ hθd hθfix
  exact ⟨Φ, θ, hΦ, fun t ht => by simpa using hθT t (abs_le.1 ht)⟩

end Canon.IsSideCollar
