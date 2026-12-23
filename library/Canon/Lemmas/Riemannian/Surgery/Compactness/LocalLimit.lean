/-
Compactness of flows on an open set of coordinates.
-/
import Canon.Lemmas.Riemannian.PositiveRicci.GlobalScalars
import Canon.Lemmas.Riemannian.Surgery.Compactness.FlowBound
import Canon.Lemmas.Riemannian.Surgery.Compactness.RicciJet
import Canon.Lemmas.Riemannian.Surgery.Compactness.SliceRegularity
import Canon.Lemmas.Riemannian.Surgery.Compactness.TimeConvergence

/-!
# Local compactness of Ricci flows

`Riemannian.Coord.IsFlowOn.exists_subseq_tendsto`: a sequence of flows on an open set of
coordinates, defined eventually on every closed subinterval of an interval `I`, which at one time
is bounded below and bounded with all derivatives on compact sets and whose `|∇^m Ric|` are
bounded on compact pieces of space-time, has a subsequence converging with all space derivatives,
uniformly on compact pieces of space-time, to a flow on `I`.  The bounds only have to hold
eventually, for each order separately.
-/

open Set Filter Metric Topology
open scoped ContDiff
open SmoothConvergence (TendstoNear)

set_option maxSynthPendingDepth 5

namespace Riemannian

namespace Coord

variable {n : ℕ} {U : Set (Space n)} {I : Set ℝ} {G : ℕ → ℝ → Space n → Form n} {t₀ : ℝ}

/-- An eventual bound of continuous functions on a compact set is a bound from a given index
on. -/
theorem exists_bound_ge {X : Type*} [TopologicalSpace X] {f : ℕ → X → ℝ} {S : Set X}
    (hS : IsCompact S) {N : ℕ} (hc : ∀ k ≥ N, ContinuousOn (f k) S)
    (h : ∃ C, ∀ᶠ k in atTop, ∀ x ∈ S, f k x ≤ C) : ∃ C, ∀ k ≥ N, ∀ x ∈ S, f k x ≤ C := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨M, hM⟩ := eventually_atTop.1 hC
  choose! B hB using fun k (hk : k ≥ N) => hS.exists_bound_of_continuousOn (hc k hk)
  refine ⟨|C| + ∑ i ∈ Finset.range M, |B i|, fun k hk x hx => ?_⟩
  rcases le_or_gt M k with h | h
  · exact ((hM k h x hx).trans (le_abs_self C)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  · exact ((le_abs_self _).trans ((hB k hk x hx).trans (le_abs_self _))).trans
      ((Finset.single_le_sum (f := fun i => |B i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 h)).trans (le_add_of_nonneg_left (abs_nonneg C)))

/-- A flow restricted to a smaller set of times. -/
theorem IsFlowOn.mono {H : ℝ → Space n → Form n} {J : Set ℝ} (hH : IsFlowOn H I U) (hJ : J ⊆ I) :
    IsFlowOn H J U where
  isMetricOn := hH.isMetricOn
  contDiffOn := hH.contDiffOn.mono (prod_mono hJ subset_rfl)
  hasDerivWithinAt t ht y hy i j := (hH.hasDerivWithinAt t (hJ ht) y hy i j).mono hJ

/-- The hypotheses on a sequence of flows give bounds on each compact piece of space-time. -/
theorem exists_bound_flows (hI : I.OrdConnected)
    (hG : ∀ b T, b < T → Icc b T ⊆ I → ∀ᶠ k in atTop, IsFlowOn (G k) (Icc b T) U)
    (ht₀ : t₀ ∈ I)
    (hlo : ∀ K ⊆ U, IsCompact K →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop, ∀ y ∈ K, ∀ v, c * ‖v‖ ^ 2 ≤ G k t₀ y v v)
    (hb : ∀ K ⊆ U, IsCompact K → ∀ l,
      ∃ C, ∀ᶠ k in atTop, ∀ y ∈ K, ‖iteratedFDeriv ℝ l (G k t₀) y‖ ≤ C)
    (hR : ∀ b T, Icc b T ⊆ I → ∀ K ⊆ U, IsCompact K → ∀ m, ∃ C, ∀ᶠ k in atTop,
      ∀ t ∈ Icc b T, ∀ y ∈ K, compSq (G k t) (covIter (G k t) m (ricComp (G k t))) y ≤ C)
    {b T : ℝ} (hbT : b < T) (hsub : Icc b T ⊆ I) {K : Set (Space n)} (hKU : K ⊆ U)
    (hK : IsCompact K) :
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop, ∀ t ∈ Icc b T, ∀ y ∈ K, ∀ v,
        c * ‖v‖ ^ 2 ≤ G k t y v v) ∧
      ∀ l, ∃ C, ∀ᶠ k in atTop, ∀ y ∈ K,
        (∀ t ∈ Icc b T, ‖iteratedFDeriv ℝ l (G k t) y‖ ≤ C) ∧
        ∀ s ∈ Icc b T, ∀ t ∈ Icc b T,
          ‖iteratedFDeriv ℝ l (G k t) y - iteratedFDeriv ℝ l (G k s) y‖ ≤ C * |t - s| := by
  -- enlarge the interval to contain `t₀`
  set b' := min b t₀
  set T' := max T t₀
  have hbT' : b' < T' := (min_le_left _ _).trans_lt (hbT.trans_le (le_max_left _ _))
  have hsub' : Icc b' T' ⊆ I := by
    refine hI.out ?_ ?_
    · rcases min_choice b t₀ with h | h <;> simp only [b', h]
      exacts [hsub (left_mem_Icc.2 hbT.le), ht₀]
    · rcases max_choice T t₀ with h | h <;> simp only [T', h]
      exacts [hsub (right_mem_Icc.2 hbT.le), ht₀]
  have ht₀' : t₀ ∈ Icc b' T' := ⟨min_le_right _ _, le_max_right _ _⟩
  have hin : Icc b T ⊆ Icc b' T' := Icc_subset_Icc (min_le_left _ _) (le_max_left _ _)
  obtain ⟨c, hc, hc'⟩ := hlo K hKU hK
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hG b' T' hbT' hsub').and hc')
  obtain ⟨h₁, h₂⟩ := IsFlowOn.exists_bound_uniform (ι := {k : ℕ // N ≤ k})
    (G := fun k => G k.1) (fun k => (hN k k.2).1) (fun _ => ordConnected_Icc) (fun _ => hbT')
    (fun _ => le_rfl) (fun _ => subset_rfl) hKU (fun _ => ht₀')
    ⟨c, hc, fun k => (hN k k.2).2⟩
    (fun l => by
      obtain ⟨C, hC⟩ := exists_bound_ge (f := fun k y => ‖iteratedFDeriv ℝ l (G k t₀) y‖)
        (N := N) hK (fun k hk => by
          have hm := (hN k hk).1.isMetricOn t₀
          exact (((hm.contDiffOn.continuousOn_iteratedFDerivWithin (WithTop.coe_le_coe.2 le_top)
            hm.isOpen.uniqueDiffOn).congr fun z hz =>
              (iteratedFDerivWithin_of_isOpen l hm.isOpen hz).symm).mono hKU).norm)
        (hb K hKU hK l)
      exact ⟨C, fun k y hy => hC k.1 k.2 y hy⟩)
    (fun m => by
      obtain ⟨C, hC⟩ := exists_bound_ge (f := fun k (p : ℝ × Space n) =>
          compSq (G k p.1) (covIter (G k p.1) m (ricComp (G k p.1))) p.2)
        (N := N) (isCompact_Icc.prod hK) (fun k hk => by
          have hF := (hN k hk).1.isMetricFamilyOn ordConnected_Icc
            (nontrivial_of_mem_mem_ne (left_mem_Icc.2 hbT'.le) (right_mem_Icc.2 hbT'.le) hbT'.ne)
          have hs := hF.contDiffOn_covIter (S := fun s => ricComp (G k s))
            (fun a => hF.contDiffOn_ric (a 0) (a 1)) m
          exact ((hF.contDiffOn_compInner (S := fun s => covIter (G k s) m (ricComp (G k s)))
            (S' := fun s => covIter (G k s) m (ricComp (G k s))) hs hs).continuousOn).mono
              (prod_mono subset_rfl hKU))
        ((hR b' T' hsub' K hKU hK m).imp fun C hC => hC.mono fun k hk p hp =>
          hk p.1 hp.1 p.2 hp.2)
      exact ⟨C, fun k t ht y hy => hC k.1 k.2 (t, y) ⟨ht, hy⟩⟩)
  obtain ⟨c', hc'0, hc''⟩ := h₁
  refine ⟨⟨c', hc'0, eventually_atTop.2 ⟨N, fun k hk t ht => hc'' ⟨k, hk⟩ t (hin ht)⟩⟩,
    fun l => ?_⟩
  obtain ⟨C, hC⟩ := h₂ l
  exact ⟨C, eventually_atTop.2 ⟨N, fun k hk y hy =>
    ⟨fun t ht => (hC ⟨k, hk⟩ y hy).1 t (hin ht),
      fun s hs t ht => (hC ⟨k, hk⟩ y hy).2 s (hin hs) t (hin ht)⟩⟩⟩

/-- The right hand side `-2 Ric` of the flow as an expression of the two-jet. -/
noncomputable def flowRate (g : Space n → Form n) (z : Space n) : Form n :=
  (-2 : ℝ) • ricOfJet ((g z, fderiv ℝ g z), fderiv ℝ (fderiv ℝ g) z)

/-- The right hand side of the flow passes to limits with all derivatives. -/
theorem tendstoNear_flowRate {ι : Type*} {l : Filter ι} {F : ι → Space n → Form n}
    {g : Space n → Form n} {x : Space n} (h : TendstoNear l F g x) (hx : g x ∈ formDomain n) :
    TendstoNear l (fun i => flowRate (F i)) (flowRate g) x :=
  haveI : FiniteDimensional ℝ (Form n) := ContinuousLinearMap.finiteDimensional
  (tendstoNear_ricOfJet h hx).comp isOpen_univ
    ((contDiff_const_smul (-2 : ℝ)).contDiffOn : ContDiffOn ℝ ∞ (fun A : Form n => (-2 : ℝ) • A)
      univ) (mem_univ _)

/-- Evaluation of a bilinear form at two vectors. -/
noncomputable def evalForm (u v : Space n) : Form n →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ v).comp (ContinuousLinearMap.apply ℝ (Space n →L[ℝ] ℝ) u)

variable {H : ℝ → Space n → Form n}

/-- Regularity in space and time for an equation whose right hand side is a multiple of a smooth
function of the two-jet, for abstract spaces. -/
theorem contDiffOn_uncurry_of_eq_smul {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {I : Set ℝ} {U : Set E} (hI : UniqueDiffOn ℝ I)
    (hU : IsOpen U) {f : ℝ → E → F} {W : Set ((F × (E →L[ℝ] F)) × (E →L[ℝ] E →L[ℝ] F))}
    {Φ : (F × (E →L[ℝ] F)) × (E →L[ℝ] E →L[ℝ] F) → F} (hΦ : IsSmoothOnJets Φ W)
    (c : ℝ) (hf : ∀ t ∈ I, ContDiffOn ℝ ∞ (f t) U)
    (hm : ∀ t ∈ I, ∀ y ∈ U,
      ((f t y, fderiv ℝ (f t) y), fderiv ℝ (fderiv ℝ (f t)) y) ∈ W)
    (hc : ∀ l, ContinuousOn (fun p : ℝ × E => iteratedFDeriv ℝ l (f p.1) p.2) (I ×ˢ U))
    (heq : ∀ l, ∀ t ∈ I, ∀ y ∈ U, HasDerivWithinAt (fun s => iteratedFDeriv ℝ l (f s) y)
      (iteratedFDeriv ℝ l
        (fun z => c • Φ ((f t z, fderiv ℝ (f t) z), fderiv ℝ (fderiv ℝ (f t)) z)) y) I t) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => f p.1 p.2) (I ×ˢ U) :=
  SmoothLimit.contDiffOn_uncurry_of_eq (Φ := fun J => c • Φ J) hI hU hΦ.isOpen
    (hΦ.contDiffOn.const_smul c) hf hm hc
    heq

/-- The values of a family have the derivative in time that their derivatives of order zero have. -/
theorem hasDerivWithinAt_of_iteratedFDeriv_zero {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E → F} {r : E → F} {y : E}
    {I : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt (fun s => iteratedFDeriv ℝ 0 (f s) y) (iteratedFDeriv ℝ 0 r y) I t) :
    HasDerivWithinAt (fun s => f s y) (r y) I t := by
  let L := (continuousMultilinearCurryFin0 ℝ E F).toContinuousLinearEquiv
  refine ((L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t h).congr
    (fun s _ => ?_) ?_).congr_deriv ?_ <;> simp [L]

/-- A family of metrics whose space derivatives are continuous and satisfy the differentiated
equation of the flow is a flow. -/
theorem isFlowOn_of_flowRate (hI : I.OrdConnected) (hI' : I.Nontrivial) (hU : IsOpen U)
    (hH : ∀ t, IsMetricOn (H t) U)
    (hc : ∀ l, ContinuousOn (fun p : ℝ × Space n => iteratedFDeriv ℝ l (H p.1) p.2) (I ×ˢ U))
    (heq : ∀ l, ∀ t ∈ I, ∀ y ∈ U, HasDerivWithinAt (fun s => iteratedFDeriv ℝ l (H s) y)
      (iteratedFDeriv ℝ l (flowRate (H t)) y) I t) :
    IsFlowOn H I U := by
  refine ⟨hH, ?_, fun t ht y hy i j => ?_⟩
  · refine contDiffOn_uncurry_of_eq_smul ?_ hU
      isSmoothOnJets_ricOfJet (-2 : ℝ)
      (fun t _ => (hH t).contDiffOn) (fun t _ y hy => jetTwo_mem_domain (hH t) hy) hc heq
    obtain ⟨a, ha, b, hb, hab⟩ := hI'.exists_lt
    exact uniqueDiffOn_convex hI.convex ((nonempty_Ioo.2 hab).mono (interior_maximal
      (Ioo_subset_Icc_self.trans (hI.out ha hb)) isOpen_Ioo))
  · have h0 : HasDerivWithinAt (fun s => H s y) (flowRate (H t) y) I t :=
      hasDerivWithinAt_of_iteratedFDeriv_zero (heq 0 t ht y hy)
    rw [flowRate, ricOfJet_eq (hH t) hy] at h0
    refine ((evalForm (vec i) (vec j)).hasFDerivAt.comp_hasDerivWithinAt t h0).congr_deriv ?_
    simp [evalForm, tensorMap_apply, ricJetVal, ricComp, covIter]

/-- **A limit of flows is a flow**, for convergence with all space derivatives uniformly on compact
pieces of space-time to a family of metrics. -/
theorem isFlowOn_of_tendsto (hI : I.OrdConnected) (hI' : I.Nontrivial) (hU : IsOpen U)
    (hG : ∀ b T, b < T → Icc b T ⊆ I → ∀ᶠ k in atTop, IsFlowOn (G k) (Icc b T) U)
    (hH : ∀ t, IsMetricOn (H t) U)
    (hc : ∀ l, ContinuousOn (fun p : ℝ × Space n => iteratedFDeriv ℝ l (H p.1) p.2) (I ×ˢ U))
    (hu : ∀ b T, b < T → Icc b T ⊆ I → ∀ K ⊆ U, IsCompact K → ∀ l,
      TendstoUniformlyOn (fun k (p : ℝ × Space n) => iteratedFDeriv ℝ l (G k p.1) p.2)
        (fun p => iteratedFDeriv ℝ l (H p.1) p.2) atTop (Icc b T ×ˢ K)) :
    IsFlowOn H I U := by
  have hdom : ∀ t, ∀ y ∈ U, H t y ∈ formDomain n := fun t y hy =>
    (det_gram_pos (hH t) hy).ne'
  have hnear := fun {t : ℝ} (ht : t ∈ I) {y : Space n} (hy : y ∈ U) =>
    SmoothLimit.tendstoNear_slices hI hI' hU
      (fun b T hbT hsub => (hG b T hbT hsub).mono fun k hk => hk.contDiffOn)
      (fun t _ => (hH t).contDiffOn) hc hu ht hy
  have hpt : ∀ {ι : Type} {L : Filter ι} {F : ι → Space n → Form n} {t : ℝ} {y : Space n},
      TendstoNear L F (H t) y → y ∈ U → ∀ l,
        Tendsto (fun i => iteratedFDeriv ℝ l (flowRate (F i)) y) L
          (𝓝 (iteratedFDeriv ℝ l (flowRate (H t)) y)) := by
    intro ι L F t y h hy l
    obtain ⟨V, hV, hV'⟩ :=
      (tendstoNear_flowRate h (hdom t y hy)).tendstoUniformlyOn_iteratedFDeriv
    exact (hV' l).tendsto_at (mem_of_mem_nhds hV)
  refine isFlowOn_of_flowRate hI hI' hU hH hc fun l t ht y hy => ?_
  refine SmoothLimit.hasDerivWithinAt_limit
    (a := fun k s => iteratedFDeriv ℝ l (G k s) y)
    (r := fun k s => iteratedFDeriv ℝ l (flowRate (G k s)) y)
    (R := fun s => iteratedFDeriv ℝ l (flowRate (H s)) y) hI hI'
    ((hc l).comp (f := fun s : ℝ => (s, y)) (continuousOn_id.prodMk continuousOn_const)
      fun s hs => ⟨hs, hy⟩)
    (fun s hs => hpt (hnear hs hy).2 hy l) (fun s hs => ?_) (fun b T hbT hsub => ?_)
    (fun s hs => hpt (hnear hs hy).1 hy l) ht
  · obtain ⟨b, T, hbT, hsI, hsub, -⟩ := SmoothLimit.exists_Icc_mem_nhdsWithin hI hI' hs
    exact (hu b T hbT hsub {y} (singleton_subset_iff.2 hy) isCompact_singleton l).tendsto_at
      (show (s, y) ∈ Icc b T ×ˢ {y} from ⟨hsI, rfl⟩)
  · filter_upwards [hG b T hbT hsub] with k hk s hs
    exact (SmoothLimit.hasDerivAt_iteratedFDeriv isOpen_Ioo hU
      (hk.contDiffOn.mono (prod_mono Ioo_subset_Icc_self subset_rfl))
      (f' := fun r => flowRate (G k r))
      (fun r hr z hz => (hk.hasDerivWithinAt_ricOfJet (Ioo_subset_Icc_self hr) hz).hasDerivAt
        (Icc_mem_nhds hr.1 hr.2)) l).2 s hs y hy

/-- **Compactness of flows in a chart.** -/
theorem IsFlowOn.exists_subseq_tendsto (hI : I.OrdConnected) (hI' : I.Nontrivial)
    (hU : IsOpen U)
    (hG : ∀ b T, b < T → Icc b T ⊆ I → ∀ᶠ k in atTop, IsFlowOn (G k) (Icc b T) U)
    (ht₀ : t₀ ∈ I)
    (hlo : ∀ K ⊆ U, IsCompact K →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop, ∀ y ∈ K, ∀ v, c * ‖v‖ ^ 2 ≤ G k t₀ y v v)
    (hb : ∀ K ⊆ U, IsCompact K → ∀ l,
      ∃ C, ∀ᶠ k in atTop, ∀ y ∈ K, ‖iteratedFDeriv ℝ l (G k t₀) y‖ ≤ C)
    (hR : ∀ b T, Icc b T ⊆ I → ∀ K ⊆ U, IsCompact K → ∀ m, ∃ C, ∀ᶠ k in atTop,
      ∀ t ∈ Icc b T, ∀ y ∈ K, compSq (G k t) (covIter (G k t) m (ricComp (G k t))) y ≤ C) :
    ∃ (φ : ℕ → ℕ) (H : ℝ → Space n → Form n), StrictMono φ ∧ IsFlowOn H I U ∧
      ∀ b T, b < T → Icc b T ⊆ I → ∀ K ⊆ U, IsCompact K → ∀ l,
        TendstoUniformlyOn (fun k (p : ℝ × Space n) => iteratedFDeriv ℝ l (G (φ k) p.1) p.2)
          (fun p => iteratedFDeriv ℝ l (H p.1) p.2) atTop (Icc b T ×ˢ K) := by
  classical
  have bd := fun {b T : ℝ} (hbT : b < T) (hsub : Icc b T ⊆ I) {K : Set (Space n)} (hKU : K ⊆ U)
    (hK : IsCompact K) => exists_bound_flows hI hG ht₀ hlo hb hR hbT hsub hKU hK
  obtain ⟨φ, g, hφ, hgs, hgc, hgu⟩ := SmoothLimit.exists_subseq_tendsto_time hI hI' hU
    (fun b T hbT hsub => (hG b T hbT hsub).mono fun k hk => hk.contDiffOn)
    (fun b T hbT hsub K hKU hK => (bd hbT hsub hKU hK).2)
  have hGφ : ∀ b T, b < T → Icc b T ⊆ I → ∀ᶠ k in atTop, IsFlowOn (G (φ k)) (Icc b T) U :=
    fun b T hbT hsub => hφ.tendsto_atTop.eventually (hG b T hbT hsub)
  -- values
  have hval : ∀ t ∈ I, ∀ y ∈ U, ∀ u v, Tendsto (fun k => G (φ k) t y u v) atTop
      (𝓝 (g t y u v)) := by
    intro t ht y hy u v
    obtain ⟨b, T, hbT, htI, hsub, -⟩ := SmoothLimit.exists_Icc_mem_nhdsWithin hI hI' ht
    let L := (continuousMultilinearCurryFin0 ℝ (Space n) (Form n)).toContinuousLinearEquiv
    have h := (((evalForm u v).comp L.toContinuousLinearMap).continuous.tendsto _).comp
      ((hgu b T hbT hsub {y} (singleton_subset_iff.2 hy) isCompact_singleton 0).tendsto_at
        (show (t, y) ∈ Icc b T ×ˢ {y} from ⟨htI, rfl⟩))
    simpa [L, evalForm, Function.comp_def] using h
  have hev : ∀ t ∈ I, ∀ᶠ k in atTop, IsMetricOn (G (φ k) t) U := fun t ht => by
    obtain ⟨b, T, hbT, -, hsub, -⟩ := SmoothLimit.exists_Icc_mem_nhdsWithin hI hI' ht
    exact (hGφ b T hbT hsub).mono fun k hk => hk.isMetricOn t
  have hsymm : ∀ t ∈ I, ∀ y ∈ U, ∀ u v, g t y u v = g t y v u := fun t ht y hy u v =>
    tendsto_nhds_unique (hval t ht y hy u v)
      ((hval t ht y hy v u).congr' ((hev t ht).mono fun k hk => hk.symm y v u))
  have hpos : ∀ t ∈ I, ∀ y ∈ U, ∀ v, v ≠ 0 → 0 < g t y v v := by
    intro t ht y hy v hv
    obtain ⟨b, T, hbT, htI, hsub, -⟩ := SmoothLimit.exists_Icc_mem_nhdsWithin hI hI' ht
    obtain ⟨c, hc, hc'⟩ := (bd hbT hsub (singleton_subset_iff.2 hy) isCompact_singleton).1
    refine lt_of_lt_of_le (mul_pos hc (by positivity : (0 : ℝ) < ‖v‖ ^ 2))
      (ge_of_tendsto (hval t ht y hy v v)
        ((hφ.tendsto_atTop.eventually hc').mono fun k hk => hk t htI y rfl v))
  -- the limit, extended by the Euclidean metric
  set H : ℝ → Space n → Form n := fun t y =>
    if t ∈ I ∧ y ∈ U then g t y else innerSL ℝ with hH
  have hHg : ∀ t ∈ I, EqOn (H t) (g t) U := fun t ht y hy => if_pos ⟨ht, hy⟩
  have hHm : ∀ t, IsMetricOn (H t) U := fun t =>
    { isOpen := hU
      contDiffOn := by
        by_cases ht : t ∈ I
        · exact (hgs t ht).congr (hHg t ht)
        · exact (contDiffOn_const (c := (innerSL ℝ : Form n))).congr fun y _ =>
            if_neg fun h => ht h.1
      symm := fun z u v => by
        simp only [hH]
        split_ifs with h
        · exact hsymm t h.1 z h.2 u v
        · exact real_inner_comm v u
      pos := fun z _ u hu => by
        simp only [hH]
        split_ifs with h
        · exact hpos t h.1 z h.2 u hu
        · exact real_inner_self_pos.2 hu }
  have hHd : ∀ l, ∀ t ∈ I, EqOn (iteratedFDeriv ℝ l (H t)) (iteratedFDeriv ℝ l (g t)) U :=
    fun l t ht y hy =>
      (((hHg t ht).eventuallyEq_of_mem (hU.mem_nhds hy)).iteratedFDeriv ℝ l).eq_of_nhds
  have hHc : ∀ l, ContinuousOn (fun p : ℝ × Space n => iteratedFDeriv ℝ l (H p.1) p.2)
      (I ×ˢ U) := fun l => (hgc l).congr fun p hp => hHd l p.1 hp.1 hp.2
  have hHu : ∀ b T, b < T → Icc b T ⊆ I → ∀ K ⊆ U, IsCompact K → ∀ l,
      TendstoUniformlyOn (fun k (p : ℝ × Space n) => iteratedFDeriv ℝ l (G (φ k) p.1) p.2)
        (fun p => iteratedFDeriv ℝ l (H p.1) p.2) atTop (Icc b T ×ˢ K) :=
    fun b T hbT hsub K hKU hK l => (hgu b T hbT hsub K hKU hK l).congr_right fun p hp =>
      (hHd l p.1 (hsub hp.1) (hKU hp.2)).symm
  exact ⟨φ, H, hφ, isFlowOn_of_tendsto hI hI' hU hGφ hHm hHc hHu, hHu⟩

end Coord

end Riemannian
