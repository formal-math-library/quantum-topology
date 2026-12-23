/-
Compactness of pointed Ricci flows given in parametrisations.
-/
import Canon.Lemmas.Riemannian.Geometrisation.PointedLimit
import Canon.Lemmas.Riemannian.Surgery.Compactness.CompleteComparison
import Canon.Lemmas.Riemannian.Surgery.Compactness.LimitFlow
import Canon.Lemmas.Riemannian.Surgery.Compactness.LocalLimit

/-!
# Compactness of pointed flows

Spaces `X i` are parametrised by open sets `B a` of coordinates which carry flows `G i a` of
metrics, defined eventually on every closed subinterval of an interval `I` and compatible under the
changes of parametrisation.  At one time `t₀` the geometry is bounded in the sense of
`LimitSpace.exists_pointedLimit`, and on compact pieces of space-time every `|∇^m Ric|` is
eventually bounded.  Then a subsequence converges to a Ricci flow on `I` on a manifold, complete at
the time `t₀`.  For `I = Iic t₀` the limit is an ancient flow.

## Main results

* `Riemannian.Coord.exists_subseq_flows`: a common subsequence for countably many sets of
  coordinates.
* `Riemannian.exists_pointedFlowLimit`: the limit flow.
* `Riemannian.isComplete_limit_flow`: where the Ricci tensor is bounded uniformly in space the
  limit is complete at every time.
-/

open Filter Set Metric Bundle Topology
open scoped ContDiff Manifold
open SmoothConvergence (TendstoNear)
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

namespace Riemannian

namespace Coord

variable {n : ℕ} {κ : Type} [Countable κ] {B : κ → Set (Space n)} {I : Set ℝ} {t₀ : ℝ}
  {G : ℕ → κ → ℝ → Space n → Form n}

/-- A common subsequence of flows in countably many sets of coordinates. -/
theorem exists_subseq_flows (hI : I.OrdConnected) (hI' : I.Nontrivial) (ht₀ : t₀ ∈ I)
    (hB : ∀ a, IsOpen (B a))
    (hG : ∀ a b T, b < T → Icc b T ⊆ I → ∀ᶠ i in atTop, IsFlowOn (G i a) (Icc b T) (B a))
    (hlo : ∀ a, ∀ K ⊆ B a, IsCompact K →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, ∀ y ∈ K, ∀ v, c * ‖v‖ ^ 2 ≤ G i a t₀ y v v)
    (hb : ∀ a, ∀ K ⊆ B a, IsCompact K → ∀ l,
      ∃ C, ∀ᶠ i in atTop, ∀ y ∈ K, ‖iteratedFDeriv ℝ l (G i a t₀) y‖ ≤ C)
    (hR : ∀ a b T, Icc b T ⊆ I → ∀ K ⊆ B a, IsCompact K → ∀ m, ∃ C, ∀ᶠ i in atTop,
      ∀ t ∈ Icc b T, ∀ y ∈ K,
        compSq (G i a t) (covIter (G i a t) m (ricComp (G i a t))) y ≤ C) :
    ∃ (φ : ℕ → ℕ) (H : κ → ℝ → Space n → Form n), StrictMono φ ∧
      (∀ a, IsFlowOn (H a) I (B a)) ∧
      ∀ a b T, b < T → Icc b T ⊆ I → ∀ K ⊆ B a, IsCompact K → ∀ l,
        TendstoUniformlyOn (fun k (p : ℝ × Space n) => iteratedFDeriv ℝ l (G (φ k) a p.1) p.2)
          (fun p => iteratedFDeriv ℝ l (H a p.1) p.2) atTop (Icc b T ×ˢ K) := by
  rcases isEmpty_or_nonempty κ with h | h
  · exact ⟨id, fun a => isEmptyElim a, strictMono_id, fun a => isEmptyElim a,
      fun a => isEmptyElim a⟩
  obtain ⟨u, hu⟩ := exists_surjective_nat κ
  obtain ⟨φ, hφ, hlim⟩ := SmoothConvergence.exists_diagonal_subseq
    (P := fun m φ => ∃ H : ℝ → Space n → Form n, IsFlowOn H I (B (u m)) ∧
      ∀ b T, b < T → Icc b T ⊆ I → ∀ K ⊆ B (u m), IsCompact K → ∀ l,
        TendstoUniformlyOn
          (fun k (p : ℝ × Space n) => iteratedFDeriv ℝ l (G (φ k) (u m) p.1) p.2)
          (fun p => iteratedFDeriv ℝ l (H p.1) p.2) atTop (Icc b T ×ˢ K))
    (fun m φ hφ => by
      obtain ⟨ψ, H, hψ, hH, hlim⟩ := IsFlowOn.exists_subseq_tendsto (G := fun k => G (φ k) (u m))
        hI hI' (hB _) (fun b T hbT hsub => hφ.tendsto_atTop.eventually (hG (u m) b T hbT hsub))
        ht₀ (fun K hKB hK => (hlo (u m) K hKB hK).imp fun c hc =>
          ⟨hc.1, hφ.tendsto_atTop.eventually hc.2⟩)
        (fun K hKB hK l => (hb (u m) K hKB hK l).imp fun C hC => hφ.tendsto_atTop.eventually hC)
        (fun b T hsub K hKB hK k => (hR (u m) b T hsub K hKB hK k).imp fun C hC =>
          hφ.tendsto_atTop.eventually hC)
      exact ⟨ψ, hψ, H, hH, hlim⟩)
    (fun m φ φ' σ ⟨H, hH, hl⟩ hσ he => ⟨H, hH, fun b T hbT hsub K hKB hK l w hw => by
      filter_upwards [hσ.eventually (hl b T hbT hsub K hKB hK l w hw), he] with k hk hk' x hx
      have := hk x hx
      simp only [Function.comp_apply] at hk'
      rwa [hk']⟩)
  choose m hm using hu
  choose H hH hl using fun a => hlim (m a)
  refine ⟨φ, H, hφ, fun a => ?_, fun a b T hbT hsub K hKB hK l => ?_⟩
  · have := hH a
    rwa [hm] at this
  · have := hl a b T hbT hsub K (by rwa [hm]) hK l
    rwa [hm] at this

end Coord

open Coord (Space Form IsFlowOn compSq covIter ricComp)

variable {n : ℕ} {κ : Type} [Countable κ] {B : κ → Set (Space n)} {I : Set ℝ} {t₀ : ℝ}
  {G : ℕ → κ → ℝ → Space n → Form n}
  {X : ℕ → Type*} [∀ i, MetricSpace (X i)] {ψ : ∀ i, κ → OpenPartialHomeomorph (Space n) (X i)}

/-- **Compactness of pointed flows.** -/
theorem exists_pointedFlowLimit (hI : I.OrdConnected) (hI' : I.Nontrivial) (ht₀ : t₀ ∈ I)
    (hB : ∀ a, IsOpen (B a)) (o : Σ a, B a)
    (hsrc : ∀ a, ∀ z ∈ B a, ∀ᶠ q in (atTop : Filter ℕ) ×ˢ 𝓝 z, q.2 ∈ (ψ q.1 a).source)
    (hflow : ∀ a b T, b < T → Icc b T ⊆ I → ∀ᶠ i in atTop, IsFlowOn (G i a) (Icc b T) (B a))
    (hgb : ∀ a m, SmoothLimit.IsBoundedUpTo m (fun i => G i a t₀) (B a))
    (hell : ∀ a, SmoothLimit.IsEllipticOn (fun i => G i a t₀) (B a))
    (hR : ∀ a b T, Icc b T ⊆ I → ∀ K ⊆ B a, IsCompact K → ∀ m, ∃ C, ∀ᶠ i in atTop,
      ∀ t ∈ Icc b T, ∀ y ∈ K,
        compSq (G i a t) (covIter (G i a t) m (ricComp (G i a t))) y ≤ C)
    (hiso : ∀ c d, Icc c d ⊆ I → ∀ a b, ∀ᶠ i in atTop, ∀ y ∈ B a, y ∈ (ψ i a).source →
      ψ i a y ∈ (ψ i b).target → (ψ i b).symm (ψ i a y) ∈ B b →
        ContDiffAt ℝ ∞ ((ψ i b).symm ∘ ψ i a) y ∧
          ∀ t ∈ Icc c d, PullsBackNear (G i a t) (G i b t) ((ψ i b).symm ∘ ψ i a) y)
    (hseg : ∀ a, ∀ z ∈ B a, ∃ r > 0, ∀ᶠ i in atTop, ∀ y ∈ Metric.ball z r, ∀ y' ∈ Metric.ball z r, ∀ b > 0,
      (∀ w ∈ segment ℝ y y', G i a t₀ w (y' - y) (y' - y) ≤ b ^ 2) →
        dist (ψ i a y) (ψ i a y') ≤ b)
    (hbd : ∀ s : Σ a, B a, ∃ R : ℝ, ∀ᶠ i in atTop, dist (ψ i s.1 s.2) (ψ i o.1 o.2) ≤ R)
    (hball : ∀ a, ∀ z ∈ B a, ∀ r > 0, closedBall z r ⊆ B a →
      ∃ δ > 0, ∀ᶠ i in atTop, Metric.ball (ψ i a z) δ ⊆ ψ i a '' closedBall z r)
    (hsep : ∀ a, ∀ y ∈ B a, ∀ y' ∈ B a, y ≠ y' →
      ∃ c > 0, ∀ᶠ i in atTop, c ≤ dist (ψ i a y) (ψ i a y'))
    (hcov : ∀ R : ℝ, ∃ (F : Finset κ) (K : κ → Set (Space n)),
      (∀ a ∈ F, IsCompact (K a) ∧ K a ⊆ B a) ∧
      ∀ᶠ i in atTop, Metric.ball (ψ i o.1 o.2) R ⊆ ⋃ a ∈ F, ψ i a '' K a) :
    ∃ (φ : ℕ → ℕ) (H : Type) (_ : MetricSpace H) (_ : ChartedSpace (Space n) H)
      (_ : IsManifold (𝓡 n) ∞ H)
      (g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n)
        (fun x : H => TangentSpace (𝓡 n) x))
      (P : κ → OpenPartialHomeomorph (Space n) H),
      StrictMono φ ∧ ProperSpace H ∧ IsRicciFlowOn g I ∧ IsComplete (g t₀) ∧
      (∀ a, (P a).source = B a ∧ (P a).symm ∈ atlas (Space n) H) ∧
      (⋃ a, (P a).target) = univ ∧
      (∀ a b T, b < T → Icc b T ⊆ I → ∀ K ⊆ B a, IsCompact K → ∀ l,
        TendstoUniformlyOn (fun k (p : ℝ × Space n) => iteratedFDeriv ℝ l (G (φ k) a p.1) p.2)
          (fun p => iteratedFDeriv ℝ l (chartMetric (g p.1).inner (P a).symm) p.2) atTop
          (Icc b T ×ˢ K)) ∧
      (∀ a, ∀ t ∈ I, ∀ y ∈ B a, TendstoNear atTop (fun i => G (φ i) a t)
        (chartMetric (g t).inner (P a).symm) y) ∧
      (∀ a b, ∀ z ∈ B a, P a z ∈ (P b).target →
        (∀ᶠ q in (atTop : Filter ℕ) ×ˢ 𝓝 z, ψ (φ q.1) a q.2 ∈ (ψ (φ q.1) b).target) ∧
        TendstoNear atTop (fun i y => (ψ (φ i) b).symm (ψ (φ i) a y))
          ((P b).symm ∘ P a) z) ∧
      (∀ a b, ∀ y ∈ B a, ∀ y' ∈ B b, Tendsto (fun i => dist (ψ (φ i) a y) (ψ (φ i) b y')) atTop
        (𝓝 (dist (P a y) (P b y')))) ∧
      ∀ a b, ∀ z ∈ B a, ∀ z' ∈ B b, P a z ≠ P b z' →
        ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (z, z'), ψ (φ p.1) a p.2.1 ≠ ψ (φ p.1) b p.2.2 := by
  obtain ⟨c₀, d₀, hcd, ht₀m, hsub₀, -⟩ := SmoothLimit.exists_Icc_mem_nhdsWithin hI hI' ht₀
  have hIc : Icc t₀ t₀ ⊆ I := by rw [Icc_self]; exact singleton_subset_iff.2 ht₀
  obtain ⟨φ₁, H, inst₁, inst₂, inst₃, gH, P, hφ₁, hproper, hcomplete, hP, hPcov, hgH, htrans,
      hdist, hne⟩ := LimitSpace.exists_pointedLimit (g := fun i a => G i a t₀) (ψ := ψ) hB o hsrc
    (fun a => (hflow a c₀ d₀ hcd hsub₀).mono fun i hi => hi.isMetricOn t₀) hgb hell
    (fun a b => (hiso t₀ t₀ hIc a b).mono fun i hi y hy h1 h2 h3 =>
      ⟨(hi y hy h1 h2 h3).1, (hi y hy h1 h2 h3).2 t₀ ⟨le_rfl, le_rfl⟩⟩)
    hseg hbd hball hsep hcov
  obtain ⟨φ₂, Hl, hφ₂, hHl, hu⟩ := Coord.exists_subseq_flows (G := fun i => G (φ₁ i)) hI hI' ht₀
    hB (fun a b T hbT hsub => hφ₁.tendsto_atTop.eventually (hflow a b T hbT hsub))
    (fun a K hKB hK => (hell a K hKB hK).imp fun c hc =>
      ⟨hc.1, hφ₁.tendsto_atTop.eventually hc.2⟩)
    (fun a K hKB hK l => (hgb a l l le_rfl K hKB hK).imp fun C hC =>
      hφ₁.tendsto_atTop.eventually hC)
    (fun a b T hsub K hKB hK m => (hR a b T hsub K hKB hK m).imp fun C hC =>
      hφ₁.tendsto_atTop.eventually hC)
  set φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ : StrictMono φ := hφ₁.comp hφ₂
  have hσ : Tendsto φ₂ atTop atTop := hφ₂.tendsto_atTop
  -- the slices converge
  have hslice : ∀ a, ∀ t ∈ I, ∀ y ∈ B a,
      TendstoNear atTop (fun i => G (φ i) a t) (Hl a t) y := fun a t ht y hy => by
    have h := (SmoothLimit.tendstoNear_slices (f := fun i => G (φ i) a) hI hI' (hB a)
      (fun b T hbT hsub => (hφ.tendsto_atTop.eventually (hflow a b T hbT hsub)).mono
        fun i hi => hi.contDiffOn)
      (fun s _ => ((hHl a).isMetricOn s).contDiffOn)
      (fun l => (SmoothLimit.contDiffOn_iteratedFDeriv_slice
        (by
          obtain ⟨p, hp, q, hq, hpq⟩ := hI'.exists_lt
          exact uniqueDiffOn_convex hI.convex ((nonempty_Ioo.2 hpq).mono (interior_maximal
            (Ioo_subset_Icc_self.trans (hI.out hp hq)) isOpen_Ioo)))
        (hB a) (hHl a).contDiffOn l).continuousOn) (hu a) ht hy).1
    exact h.comp_tendsto (σ := fun i : ℕ => (i, t))
      (tendsto_id.prodMk (tendsto_const_pure.mono_right (pure_le_nhdsWithin ht)))
      (Eventually.of_forall fun _ => rfl)
  have htrans' : ∀ a b, ∀ z ∈ B a, P a z ∈ (P b).target →
      (∀ᶠ q in (atTop : Filter ℕ) ×ˢ 𝓝 z, ψ (φ q.1) a q.2 ∈ (ψ (φ q.1) b).target) ∧
      TendstoNear atTop (fun i y => (ψ (φ i) b).symm (ψ (φ i) a y)) ((P b).symm ∘ P a) z :=
    fun a b z hz hzb => ⟨(hσ.prodMap tendsto_id).eventually (htrans a b z hz hzb).1,
      (htrans a b z hz hzb).2.comp_tendsto hσ (Eventually.of_forall fun _ => rfl)⟩
  -- the limits are compatible
  have hcompat : ∀ t ∈ I, ∀ a b, ∀ y ∈ (P a).source, P a y ∈ (P b).target →
      PullsBackNear (Hl a t) (Hl b t) ((P b).symm ∘ P a) y := by
    intro t ht a b y hy hyb
    have htI : Icc t t ⊆ I := by rw [Icc_self]; exact singleton_subset_iff.2 ht
    refine SmoothConvergence.pullsBackNear_of_tendstoNear (W := B b)
      (O := (P a).source ∩ P a ⁻¹' (P b).target)
      ((P a).isOpen_inter_preimage (P b).open_target) ⟨hy, hyb⟩
      (fun z hz => (hP b).1 ▸ (P b).map_target hz.2)
      (fun z hz => (htrans' a b z ((hP a).1 ▸ hz.1) hz.2).2)
      (fun z hz => hslice a t ht z ((hP a).1 ▸ hz.1)) (hslice b t ht) fun z hz => ?_
    have hzB : z ∈ B a := (hP a).1 ▸ hz.1
    obtain ⟨htgt, hnear⟩ := htrans' a b z hzB hz.2
    have hin : ∀ᶠ i in atTop, (ψ (φ i) b).symm (ψ (φ i) a z) ∈ B b :=
      hnear.tendsto_apply.eventually ((hB b).mem_nhds
        ((hP b).1 ▸ (P b).map_target hz.2))
    have hsrc' : ∀ᶠ i in atTop, z ∈ (ψ (φ i) a).source :=
      ((hφ.tendsto_atTop.prodMap tendsto_id).eventually (hsrc a z hzB)).curry.mono
        fun i hi => hi.self_of_nhds
    filter_upwards [hin, hsrc', htgt.curry, hφ.tendsto_atTop.eventually (hiso t t htI a b)]
      with i h1 h2 h3 h4
    exact (h4 z hzB h2 h3.self_of_nhds h1).2 t ⟨le_rfl, le_rfl⟩
  obtain ⟨g, hg, hgP⟩ := exists_isRicciFlowOn_of_charts (P := P) (fun a => (hP a).2) hPcov Hl hI
    hI' (fun a => (hP a).1.symm ▸ hHl a) hcompat
  have hread : ∀ a, ∀ t ∈ I, EqOn (chartMetric (g t).inner (P a).symm) (Hl a t) (B a) :=
    fun a t ht y hy => hgP t ht a y ((hP a).1.symm ▸ hy)
  have heq₀ : ∀ x v w, (g t₀).inner x v w = gH.inner x v w := fun x v w => by
    obtain ⟨a, ha⟩ := mem_iUnion.1 (hPcov.ge (mem_univ x))
    have hy : (P a).symm x ∈ B a := (hP a).1 ▸ (P a).map_target ha
    have e : chartMetric gH.inner (P a).symm ((P a).symm x) = Hl a t₀ ((P a).symm x) :=
      tendsto_nhds_unique ((hgH a _ hy).tendsto_apply.comp hσ) (hslice a t₀ ht₀ _ hy).tendsto_apply
    rw [← chartMetric_form_mfderiv gH.inner (hP a).2 ha v w,
      ← chartMetric_form_mfderiv (g t₀).inner (hP a).2 ha v w, e, hread a t₀ ht₀ hy]
  refine ⟨φ, H, inst₁, inst₂, inst₃, g, P, hφ, hproper, hg, ?_, hP, hPcov,
    fun a b T hbT hsub K hKB hK l => (hu a b T hbT hsub K hKB hK l).congr_right fun p hp => ?_,
    fun a t ht y hy => (hslice a t ht y hy).congr ((hB a).mem_nhds hy)
      (Eventually.of_forall fun _ _ _ => rfl) (hread a t ht),
    htrans', fun a b y hy y' hy' => (hdist a b y hy y' hy').comp hσ,
    fun a b z hz z' hz' h => (hσ.prodMap tendsto_id).eventually (hne a b z hz z' hz' h)⟩
  · exact hcomplete.of_inner_le one_pos (fun x v => by rw [heq₀]; simp)
      (fun x v => by rw [heq₀]; simp)
  · exact ((((hread a p.1 (hsub hp.1)).eventuallyEq_of_mem
      ((hB a).mem_nhds (hKB hp.2))).iteratedFDeriv ℝ l).eq_of_nhds).symm

omit [Countable κ] in
/-- **Completeness at all times.** If on a closed interval of times the limit is complete at one
time and the Ricci tensors of the approximations are bounded uniformly in space, the limit is
complete at all times of the interval. -/
theorem isComplete_limit_flow {H : Type*} [TopologicalSpace H] [ChartedSpace (Space n) H]
    [IsManifold (𝓡 n) ∞ H]
    {g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : H => TangentSpace (𝓡 n) x)}
    {P : κ → OpenPartialHomeomorph (Space n) H}
    (hP : ∀ a, (P a).source = B a ∧ (P a).symm ∈ atlas (Space n) H)
    (hcov : (⋃ a, (P a).target) = univ) {b T : ℝ}
    (hflow : ∀ a, ∀ᶠ i in atTop, IsFlowOn (G i a) (Icc b T) (B a)) {C : ℝ}
    (hRic : ∀ a, ∀ y ∈ B a, ∀ᶠ i in atTop, ∀ s ∈ Icc b T,
      compSq (G i a s) (ricComp (G i a s)) y ≤ C)
    (hlim : ∀ a, ∀ t ∈ Icc b T, ∀ y ∈ B a, Tendsto (fun i => G i a t y) atTop
      (𝓝 (chartMetric (g t).inner (P a).symm y)))
    {s t : ℝ} (hs : s ∈ Icc b T) (ht : t ∈ Icc b T) (hc : IsComplete (g s)) :
    IsComplete (g t) := by
  set e := Real.exp (2 * √C * |t - s|) with he
  have key : ∀ p ∈ Icc b T, ∀ q ∈ Icc b T, |q - p| = |t - s| → ∀ (x : H)
      (v : TangentSpace (𝓡 n) x), (g q).inner x v v ≤ e * (g p).inner x v v := by
    intro p hp q hq hpq x v
    obtain ⟨a, ha⟩ := mem_iUnion.1 (hcov.ge (mem_univ x))
    have hy : (P a).symm x ∈ B a := (hP a).1 ▸ (P a).map_target ha
    rw [← chartMetric_form_mfderiv (g q).inner (hP a).2 ha v v,
      ← chartMetric_form_mfderiv (g p).inner (hP a).2 ha v v]
    refine le_of_tendsto_of_tendsto
      (tendsto_clm_apply₂ (hlim a q hq _ hy) tendsto_const_nhds tendsto_const_nhds)
      ((tendsto_clm_apply₂ (hlim a p hp _ hy) tendsto_const_nhds tendsto_const_nhds).const_mul e) ?_
    filter_upwards [hflow a, hRic a _ hy] with i hi hi'
    exact (hi.apply_le_exp_mul subset_rfl hy hi' hp hq _).trans_eq (by rw [he, hpq])
  have he0 : 0 < e := Real.exp_pos _
  refine hc.of_inner_le (Real.sqrt_pos.2 he0) (fun x v => ?_) (fun x v => ?_)
  · rw [Real.sq_sqrt he0.le]; exact key s hs t ht rfl x v
  · rw [Real.sq_sqrt he0.le]; exact key t ht s hs (abs_sub_comm _ _) x v

end Riemannian
