/-
Lemmas only: the last step of the three walls of a count.
-/
import Canon.Lemmas.SkeinCount.Invariance.Term

/-!
# Local terms at a degeneration

Near a standard degeneration the curves of a nearby time are one on one side and two on the other
side, where the smoothed curve is; near a framing change they are one.  So a local term follows
from one congruence for each side
(`SkeinsOnBranes.WeightedScheme.exists_data_of_isStandardDegeneration`,
`hasLocalTerm_of_degeneration`, `hasLocalTerm_of_single`).
-/

open Set Filter Topology Skein
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes.WeightedScheme

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ IM M}
  {S : WeightedScheme B}

/-- The curves in a set that tends to `c` have in the end the Euler characteristic of `c`. -/
theorem eventually_smoothedEuler_eq {γ : ℝ → S.Param} {T : Set ℝ} {t₀ : ℝ} {c : S.Point}
    {Ω : Set S.Point} (hlim : ∀ V ∈ 𝓝 c, ∀ᶠ t in 𝓝[T] t₀, Ω ∩ S.moduli (γ t) ⊆ V) :
    ∀ᶠ t in 𝓝[T] t₀, ∀ x ∈ Ω ∩ S.moduli (γ t),
      (S.curve x).smoothedEuler = (S.curve c).smoothedEuler :=
  (hlim _ (S.hasCurveTopology.1.eventually_eq c)).mono fun _ h _ hx => h hx

/-- **The data of a standard degeneration**, at the times of a path: the nodal curve `cv`, the open
sets `Ωu` and `Ωv` of the curves near `c` and `cv`, the times `T`, the weight `w`, the parameter `g`
of the model, the charts `Φ` on `U`, as one open set `W`, and the nearby curves `a` and `b`.  The
smoothed curves `b` are those with positive `k`, which is `g` or `-g`; their weight is `w` or
`-w`, and their radius `ρ` tends to zero. -/
theorem exists_data_of_isStandardDegeneration {γ : ℝ → S.Param} {t₀ : ℝ} {c : S.Point}
    {node : Sym2 (S.curve c).carrier} {ι κ : Type} {D : Set ℂ} {f : ℝ → ι → ℂ → Fin 3 → ℂ}
    {D' : ℝ → Set ℂ} {h : ℝ → κ → ℂ → Fin 3 → ℂ}
    (hdeg : IsStandardDegeneration B S.time S.curve S.moduli S.weight γ t₀ c node D f D' h)
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) :
    ∃ (cv : S.Point) (T : Set ℝ) (w w' : ℤ) (g k ρ : ℝ → ℝ) (U : ℝ → Set X)
      (Φ : ℝ → X → Fin 3 → ℂ) (W : Set (ℝ × X)) (Ωu Ωv : Set S.Point) (a b : ℝ → S.Point),
      (k = g ∧ w' = w ∨ k = -g ∧ w' = -w) ∧
      (S.curve cv).IsomorphicWithNodes (S.curve c) {node} ∧
      (∀ p ∈ node, (S.curve c).toFun p ∈ U t₀) ∧ T ∈ 𝓝[Icc 0 1] t₀ ∧ t₀ ∈ T ∧ T ⊆ Icc 0 1 ∧
      ContinuousOn g T ∧ (StrictMonoOn g T ∨ StrictAntiOn g T) ∧ g t₀ = 0 ∧ IsOpen W ∧
      (∀ t ∈ T, ∀ x, x ∈ U t ↔ (t, x) ∈ W) ∧
      ContinuousOn (fun q : ℝ × TangentBundle 𝓘(ℝ, E) X => (Φ q.1 q.2.proj,
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (Φ q.1) q.2.proj q.2.2 : Fin 3 → ℂ)))
        {q | q.1 ∈ T ∧ (q.1, q.2.proj) ∈ W} ∧
      (∀ t ∈ T, B.IsAdaptedChart (S.time (γ t)) (U t) (Φ t)) ∧
      IsOpen Ωu ∧ c ∈ Ωu ∧ IsOpen Ωv ∧ cv ∈ Ωv ∧ (∀ t ∈ T, Ωu ∩ S.moduli (γ t) = {a t}) ∧
      (∀ t ∈ T, t ≠ t₀ → S.weight (γ t) (a t) = w) ∧
      (∀ t ∈ T, (S.curve (a t)).IsModelPiece (U t) (Φ t) D (f (g t))) ∧
      (∀ t ∈ T, k t < 0 → Ωv ∩ S.moduli (γ t) = ∅) ∧ Ωv ∩ S.moduli (γ t₀) = {cv} ∧
      (∀ t ∈ T, 0 < k t → Ωv ∩ S.moduli (γ t) = {b t}) ∧
      (∀ t ∈ T, 0 < k t → S.weight (γ t) (b t) = w') ∧
      (∀ t, 0 < ρ t) ∧ Tendsto ρ (𝓝[{t ∈ T | 0 < k t}] t₀) (𝓝 0) ∧
      (∀ t ∈ T, 0 < k t → (S.curve (b t)).IsModelPiece (U t) (Φ t) (D' (ρ t)) (h (ρ t))) ∧
      (∀ V ∈ 𝓝 c, ∀ᶠ t in 𝓝[T] t₀, Ωu ∩ S.moduli (γ t) ⊆ V) ∧
      (∀ V ∈ 𝓝 cv, ∀ᶠ t in 𝓝[T] t₀, Ωv ∩ S.moduli (γ t) ⊆ V) ∧ a t₀ = c := by
  obtain ⟨a, b, Ω, r, T, w, e, g, U, Φ, ha₀, hiso, hac, hbc, hΩ, ⟨hrc, hrm, hr₀⟩,
    ⟨hT, hTt, hg, hgm, hg₀, -⟩, ⟨hΦ, hU, hΦc⟩, hnode, hall⟩ := hdeg
  have hΩu := hΩ false
  have hΩv := hΩ true
  generalize Ω false = Ωu at hΩu hall
  generalize Ω true = Ωv at hΩv hall
  have hv : Ωv ∩ S.moduli (γ t₀) = {b t₀} :=
    (hall t₀ hTt).2.1.trans (Set.ext fun x => and_iff_left (by rw [hg₀, smul_zero]))
  have habs {t : ℝ} (h : 0 < e • g t) : |g t| = e • g t := by
    rw [← abs_of_pos h]
    rcases Int.units_eq_one_or e with rfl | rfl <;> simp [Units.smul_def]
  have hpos {s : ℝ} (h : 0 < s) : 0 < r s := hr₀ ▸ hrm self_mem_Ici h.le h
  refine ⟨b t₀, T ∩ Icc 0 1, w, e • w, g, fun t => e • g t,
    fun t => if 0 < e • g t then r (e • g t) else 1, U, Φ, _, Ωu, Ωv, a, b,
    (Int.units_eq_one_or e).imp (fun h => ⟨funext fun t => by simp [h], by simp [h]⟩)
      fun h => ⟨funext fun t => by simp [h], by simp [h]⟩, hiso, hnode,
    inter_mem (mem_nhdsWithin_of_mem_nhds (hT.mem_nhds hTt)) self_mem_nhdsWithin, ⟨hTt, ht₀⟩,
    inter_subset_right, hg.mono inter_subset_left, hgm.imp (fun h => h.mono inter_subset_left)
      fun h => h.mono inter_subset_left, hg₀, hU, fun t ht x => ⟨fun hx => ⟨ht.1, hx⟩, And.right⟩,
    hΦc.mono fun r hr => hr.2, fun t ht => hΦ t ht.1, hΩu,
    ((hall t₀ hTt).1.symm.subset (ha₀ ▸ rfl)).1, hΩv, (hv.symm.subset rfl).1,
    fun t ht => (hall t ht.1).1, fun t ht => (hall t ht.1).2.2.2.1, fun t ht => (hall t ht.1).2.2.1,
    fun t ht h => (hall t ht.1).2.1.trans (eq_empty_of_forall_notMem fun x hx => hx.2.not_gt h), hv,
    fun t ht h => (hall t ht.1).2.1.trans (Set.ext fun x => and_iff_left h.le),
    fun t ht h => ((hall t ht.1).2.2.2.2 h).1,
    fun t => by dsimp only; split_ifs with h; exacts [hpos h, one_pos], ?_,
    fun t ht h => by simpa only [habs h, if_pos h] using ((hall t ht.1).2.2.2.2 h).2,
    fun V hV => ?_, fun V hV => ?_, ha₀⟩
  · have hk : Tendsto (fun t => e • g t) (𝓝[{t ∈ T ∩ Icc 0 1 | 0 < e • g t}] t₀) (𝓝[≥] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun t ht => ht.2.le⟩
      simpa [hg₀] using ((hg t₀ hTt).tendsto.mono_left (nhdsWithin_mono _ fun t ht => ht.1.1)
        ).const_smul e
    have h0 := (hrc 0 self_mem_Ici).tendsto.comp hk
    rw [hr₀] at h0
    exact h0.congr' (eventually_nhdsWithin_of_forall fun t ht => (if_pos ht.2).symm)
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (hac.preimage_mem_nhds (ha₀ ▸ hV)),
      self_mem_nhdsWithin] with t ht htT x hx
    have := (hall t htT.1).1.subset hx
    rw [mem_singleton_iff.1 this]
    exact ht
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_nhdsWithin_iff.1 (hbc hV)),
      self_mem_nhdsWithin] with t ht htT x hx
    have := (hall t htT.1).2.1.subset hx
    rw [this.1]
    exact ht this.2

/-- At a standard degeneration the curves at the time itself are `c` and the nodal curve, and this
lies over `c`. -/
theorem exists_nodal_of_isStandardDegeneration {γ : ℝ → S.Param} {t₀ : ℝ} {c : S.Point}
    {node : Sym2 (S.curve c).carrier} {ι κ : Type} {D : Set ℂ} {f : ℝ → ι → ℂ → Fin 3 → ℂ}
    {D' : ℝ → Set ℂ} {h : ℝ → κ → ℂ → Fin 3 → ℂ}
    (hdeg : IsStandardDegeneration B S.time S.curve S.moduli S.weight γ t₀ c node D f D' h)
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (hn : (S.curve c).nodes = ∅) :
    ∃ cv, (S.curve cv).IsomorphicWithNodes (S.curve c) {node} ∧ c ≠ cv ∧
      cv ∈ S.nodalOver (γ t₀) c ∧
      ∃ U, IsOpen U ∧ cv ∈ U ∧ U ∩ S.moduli (γ t₀) ⊆ {cv} := by
  obtain ⟨cv, -, -, -, -, -, -, -, -, -, -, Ωv, -, -, -, hiso, -, -, -, -, -, -, -, -, -, -, -, -,
    -, hΩv, hcv, -, -, -, -, hv, -⟩ := exists_data_of_isStandardDegeneration hdeg ht₀
  have hne : (S.curve cv).nodes ≠ ∅ := by
    obtain ⟨e, -, -, hnodes⟩ := hiso
    intro h0
    simp [h0] at hnodes
  refine ⟨cv, hiso, fun hc => hne (hc ▸ hn), ⟨(hv ▸ mem_singleton cv : cv ∈ Ωv ∩ _).2, hne, ?_⟩,
    Ωv, hΩv, hcv, hv.subset⟩
  obtain ⟨e, he, hmap, -⟩ := hiso
  refine ⟨e.symm, ⟨he.2, ?_⟩, fun p => ?_, ?_⟩
  · exact he.1
  · show (S.curve cv).toFun (e.symm p) = (S.curve c).toFun p
    rw [← hmap (e.symm p)]
    exact congrArg (S.curve c).toFun (e.apply_symm_apply p)
  · simp [NodalMap.normalisation, hn]
    exact Finset.coe_empty.symm

variable [ConnectedSpace M]

/-- A local term from an open set around the curves in which the curves of nearby times tend to
them and their contributions sum to one element. -/
theorem hasLocalTerm_of_eventually {γ : ℝ → S.Param} {T : Set ℝ} {t₀ : ℝ} {C : Set S.Point}
    {P : OrientedLinkClass IM M →₀ Scalars M} {Ω₀ : Set S.Point} (hΩ₀ : IsOpen Ω₀) (hC : C ⊆ Ω₀)
    (hlim : ∀ V, IsOpen V → C ⊆ V → ∀ᶠ t in 𝓝[T] t₀, Ω₀ ∩ S.moduli (γ t) ⊆ V)
    (hsum : ∀ᶠ t in 𝓝[T] t₀, ∀ link : S.Point → OrientedLinkClass IM M,
      (∀ c ∈ Ω₀ ∩ S.moduli (γ t), (S.curve c).IsEmbedded ∧
        (S.curve c).IsTransverse B (S.time (γ t)) ∧
        (S.curve c).HasLink B (S.time (γ t)) (link c)) →
      (Ω₀ ∩ S.moduli (γ t)).Finite ∧
        (∑ᶠ c ∈ Ω₀ ∩ S.moduli (γ t), S.term (γ t) c (link c)) - P ∈
          Submodule.span (Scalars M)
            (Homfly.framedRelators B.orientation (framingVar M) (genusVar M) (unknotValue M))) :
    S.HasLocalTerm γ T t₀ C P := by
  intro V hV hCV
  refine ⟨Ω₀ ∩ V, hΩ₀.inter hV, subset_inter hC hCV, inter_subset_right, ?_⟩
  filter_upwards [hlim V hV hCV, hsum] with t hlimt hsumt link hlink
  have he : Ω₀ ∩ V ∩ S.moduli (γ t) = Ω₀ ∩ S.moduli (γ t) :=
    subset_antisymm (fun x hx => ⟨hx.1.1, hx.2⟩) fun x hx => ⟨⟨hx.1, hlimt hx⟩, hx.2⟩
  rw [he] at hlink ⊢
  exact hsumt link hlink

/-- **The local term where one curve passes.**  Near a curve at which one curve of weight `w` of
each nearby time passes, a congruence for the contribution of this curve gives the local term. -/
theorem hasLocalTerm_of_single {γ : ℝ → S.Param} {t₀ : ℝ} {c : S.Point}
    {Ωu : Set S.Point} {T : Set ℝ} {w : ℤ}
    (hΩu : IsOpen Ωu) (hcu : c ∈ Ωu) (hT : T ∈ 𝓝[Icc 0 1] t₀)
    (hlim : ∀ V ∈ 𝓝 c, ∀ᶠ t in 𝓝[T] t₀, Ωu ∩ S.moduli (γ t) ⊆ V)
    (hcurve : ∀ t ∈ T, ∃ a, Ωu ∩ S.moduli (γ t) = {a} ∧ (t ≠ t₀ → S.weight (γ t) a = w))
    {P : OrientedLinkClass IM M →₀ Scalars M}
    (hP : ∀ᶠ t in 𝓝[Icc 0 1 \ {t₀}] t₀, ∀ a, Ωu ∩ S.moduli (γ t) = {a} →
      (S.curve a).IsEmbedded → (S.curve a).IsTransverse B (S.time (γ t)) →
      ∀ L, (S.curve a).HasLink B (S.time (γ t)) L →
        Finsupp.single L (HahnSeries.single (-(S.curve c).smoothedEuler)
            (w • framing M ((S.curve a).chainNumber B (S.time (γ t))))) - P ∈
          Submodule.span (Scalars M)
            (Homfly.framedRelators B.orientation (framingVar M) (genusVar M) (unknotValue M))) :
    S.HasLocalTerm γ (Icc 0 1 \ {t₀}) t₀ {c} P := by
  have hle : 𝓝[Icc 0 1 \ {t₀}] t₀ ≤ 𝓝[T] t₀ :=
    (nhdsWithin_mono _ sdiff_subset).trans (nhdsWithin_le_iff.2 hT)
  refine hasLocalTerm_of_eventually hΩu (singleton_subset_iff.2 hcu)
    (fun V hV hCV => (hlim V (hV.mem_nhds (hCV rfl))).filter_mono hle) ?_
  filter_upwards [hle (self_mem_nhdsWithin (s := T)), self_mem_nhdsWithin, hP,
    (eventually_smoothedEuler_eq hlim).filter_mono hle] with t htT ht hPt hχ link hlink
  obtain ⟨a, ha, hw⟩ := hcurve t htT
  rw [ha]
  refine ⟨finite_singleton a, ?_⟩
  obtain ⟨h1, h2, h3⟩ := hlink a (ha ▸ rfl)
  rw [finsum_mem_singleton, term, hw ht.2, hχ a (ha ▸ rfl)]
  exact hPt a ha h1 h2 _ h3

/-- **The local term at a degeneration.**  Let the curves near `c` be one at each nearby time, of
weight `w`, and those near `cv`, of Euler characteristic one less, be none where `g` is negative
and one of weight `w'` where it is positive.  Congruences of the contributions with one element on
the two sides give the local term. -/
theorem hasLocalTerm_of_degeneration {γ : ℝ → S.Param} {t₀ : ℝ} {c cv : S.Point}
    (hne : c ≠ cv) (hχv : (S.curve cv).smoothedEuler = (S.curve c).smoothedEuler - 1)
    {Ωu Ωv : Set S.Point} {T : Set ℝ} {w w' : ℤ} {g : ℝ → ℝ}
    (hΩu : IsOpen Ωu) (hcu : c ∈ Ωu) (hΩv : IsOpen Ωv) (hcv : cv ∈ Ωv)
    (hT : T ∈ 𝓝[Icc 0 1] t₀) (ht₀ : t₀ ∈ T)
    (hmono : StrictMonoOn g T ∨ StrictAntiOn g T) (hg₀ : g t₀ = 0)
    (hlimu : ∀ V ∈ 𝓝 c, ∀ᶠ t in 𝓝[T] t₀, Ωu ∩ S.moduli (γ t) ⊆ V)
    (hlimv : ∀ V ∈ 𝓝 cv, ∀ᶠ t in 𝓝[T] t₀, Ωv ∩ S.moduli (γ t) ⊆ V)
    (hcurve : ∀ t ∈ T, (∃ a, Ωu ∩ S.moduli (γ t) = {a} ∧ (t ≠ t₀ → S.weight (γ t) a = w)) ∧
      (g t < 0 → Ωv ∩ S.moduli (γ t) = ∅) ∧
      (0 < g t → ∃ b, Ωv ∩ S.moduli (γ t) = {b} ∧ S.weight (γ t) b = w'))
    {P : OrientedLinkClass IM M →₀ Scalars M}
    (hneg : ∀ᶠ t in 𝓝[Icc 0 1 \ {t₀}] t₀, g t < 0 → ∀ a, Ωu ∩ S.moduli (γ t) = {a} →
      (S.curve a).IsEmbedded → (S.curve a).IsTransverse B (S.time (γ t)) →
      ∀ L, (S.curve a).HasLink B (S.time (γ t)) L →
        Finsupp.single L (HahnSeries.single (-(S.curve c).smoothedEuler)
            (w • framing M ((S.curve a).chainNumber B (S.time (γ t))))) - P ∈
          Submodule.span (Scalars M)
            (Homfly.framedRelators B.orientation (framingVar M) (genusVar M) (unknotValue M)))
    (hpos : ∀ᶠ t in 𝓝[Icc 0 1 \ {t₀}] t₀, 0 < g t → ∀ a b, Ωu ∩ S.moduli (γ t) = {a} →
      Ωv ∩ S.moduli (γ t) = {b} →
      (S.curve a).IsEmbedded → (S.curve a).IsTransverse B (S.time (γ t)) →
      (S.curve b).IsEmbedded → (S.curve b).IsTransverse B (S.time (γ t)) →
      ∀ L, (S.curve a).HasLink B (S.time (γ t)) L →
      ∀ L', (S.curve b).HasLink B (S.time (γ t)) L' →
        Finsupp.single L (HahnSeries.single (-(S.curve c).smoothedEuler)
            (w • framing M ((S.curve a).chainNumber B (S.time (γ t))))) +
          Finsupp.single L' (HahnSeries.single (-(S.curve c).smoothedEuler + 1)
            (w' • framing M ((S.curve b).chainNumber B (S.time (γ t))))) - P ∈
          Submodule.span (Scalars M)
            (Homfly.framedRelators B.orientation (framingVar M) (genusVar M) (unknotValue M))) :
    S.HasLocalTerm γ (Icc 0 1 \ {t₀}) t₀ {c, cv} P := by
  obtain ⟨Vu, Vv, hVu, hVv, hcVu, hcVv, hdisj⟩ := t2_separation hne
  have hle : 𝓝[Icc 0 1 \ {t₀}] t₀ ≤ 𝓝[T] t₀ :=
    (nhdsWithin_mono _ sdiff_subset).trans (nhdsWithin_le_iff.2 hT)
  refine hasLocalTerm_of_eventually (hΩu.union hΩv)
    (insert_subset (Or.inl hcu) (singleton_subset_iff.2 (Or.inr hcv))) (fun V hV hCV => ?_) ?_
  · filter_upwards [(hlimu V (hV.mem_nhds (hCV (mem_insert _ _)))).filter_mono hle,
      (hlimv V (hV.mem_nhds (hCV (mem_insert_of_mem _ rfl)))).filter_mono hle] with t h h'
    rintro x ⟨hx | hx, hxm⟩
    · exact h ⟨hx, hxm⟩
    · exact h' ⟨hx, hxm⟩
  filter_upwards [hle (self_mem_nhdsWithin (s := T)), self_mem_nhdsWithin, hneg, hpos,
    (eventually_smoothedEuler_eq hlimu).filter_mono hle,
    (eventually_smoothedEuler_eq hlimv).filter_mono hle,
    (hlimu Vu (hVu.mem_nhds hcVu)).filter_mono hle,
    (hlimv Vv (hVv.mem_nhds hcVv)).filter_mono hle] with
    t htT ht hnegt hpost hχu hχb hau hbv link hlink
  obtain ⟨⟨a, ha, hwa⟩, hnone, hone⟩ := hcurve t htT
  have hsplit : (Ωu ∪ Ωv) ∩ S.moduli (γ t) = {a} ∪ Ωv ∩ S.moduli (γ t) := by
    rw [union_inter_distrib_right, ha]
  have hamem : a ∈ Ωu ∩ S.moduli (γ t) := ha ▸ rfl
  obtain ⟨ha1, ha2, ha3⟩ := hlink a ⟨Or.inl hamem.1, hamem.2⟩
  rw [hsplit]
  rcases lt_trichotomy (g t) 0 with hgt | hgt | hgt
  · rw [hnone hgt, union_empty]
    refine ⟨finite_singleton a, ?_⟩
    rw [finsum_mem_singleton, term, hwa ht.2, hχu a hamem]
    exact hnegt hgt a ha ha1 ha2 _ ha3
  · exact absurd ((hmono.elim StrictMonoOn.injOn StrictAntiOn.injOn) htT ht₀
      (hgt.trans hg₀.symm)) ht.2
  · obtain ⟨b, hb, hwb⟩ := hone hgt
    have hbmem : b ∈ Ωv ∩ S.moduli (γ t) := hb ▸ rfl
    obtain ⟨hb1, hb2, hb3⟩ := hlink b ⟨Or.inr hbmem.1, hbmem.2⟩
    have hab : a ≠ b := by
      rintro rfl
      exact Set.disjoint_left.1 hdisj (hau hamem) (hbv hbmem)
    rw [hb, singleton_union]
    refine ⟨(finite_singleton b).insert a, ?_⟩
    rw [finsum_mem_pair hab, term, term, hwa ht.2, hwb, hχu a hamem, hχb b hbmem, hχv,
      show -((S.curve c).smoothedEuler - 1) = -(S.curve c).smoothedEuler + 1 by ring]
    exact hpost hgt a b ha hb ha1 ha2 hb1 hb2 _ ha3 _ hb3

end SkeinsOnBranes.WeightedScheme

end
