import Canon.Other.Proofs.Lemmas.Manifold.GradientLikeExistence
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.BranchStep
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.ZeroIndex
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.OfMorse

/-!
# Branches of the saddles of index one and of codimension one to the extrema

The branches into saddles of index one are made to come from sources one saddle after the other,
each change avoiding what has been built. Applied to the opposite field off the lower graph this
also makes, in dimension `n + 1 ≥ 3`, the branches out of saddles of index `n` go to sinks; so
every closed three-manifold has a flow with branches to extrema.

## Main results

* `IsMorseFunction.neg`: the negative of a Morse function is one;
* `IsGradientLike.exists_branches_push`: the field with all branches into index one from sources;
* `IsGradientLike.exists_branches_to_ends`: the field with both kinds of branches;
* `IsGradientLike.exists_branches_to_extrema`: the same for the flow of a three-manifold;
* `exists_linearZeroFlow_hasBranchesToExtrema`: every closed three-manifold has such a flow.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff Topology

namespace Canon

open MorseDynamics

/-- The negative of a Morse function is a Morse function. -/
theorem IsMorseFunction.neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] {g : N → ℝ} (hg : IsMorseFunction I g) :
    IsMorseFunction I fun z => -g z :=
  ⟨hg.1.neg, fun x hx => (hg.2 x (isCriticalPoint_neg_iff.1 hx)).neg⟩

/-- A field vanishes at its linear zeros. -/
theorem IsLinearZero.field_eq_zero {n i : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    {Z : N → EuclideanSpace ℝ (Fin n)} {q : N} (h : IsLinearZero Z q i) : Z q = 0 := by
  obtain ⟨e, hc⟩ := h.exists_chart
  exact (hc.eq_zero_iff hc.mem_source).2 rfl

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
  [IsManifold (𝓡 (n + 1)) ∞ M] [T2Space M] {f : M → ℝ}
  {X Y : M → EuclideanSpace ℝ (Fin (n + 1))} {φ ψ : ℝ → M → M} {p x : M}

/-- An orbit of a changed field tending to a point where nothing is changed is eventually one of
the given field. -/
private theorem exists_tendsto_of_eventuallyEq (hφ : IsFlowOf φ X) (hψ : IsFlowOf ψ Y)
    (hX : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞
      fun x => (⟨x, X x⟩ : TangentBundle (𝓡 (n + 1)) M))
    (hXY : ∀ᶠ z in 𝓝 p, Y z = X z) (hlim : Tendsto (fun t => ψ t x) atTop (𝓝 p)) :
    ∃ T, Tendsto (fun t => φ t (ψ T x)) atTop (𝓝 p) := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hlim.eventually hXY)
  refine ⟨T + 1, (hlim.comp (tendsto_atTop_add_const_right _ (T + 1) tendsto_id)).congr' ?_⟩
  filter_upwards [eventually_ge_atTop 0] with t ht
  have h := hψ.eqOn_of_forall_eq hφ hX (x := ψ (T + 1) x) (a := -1) (b := t + 1)
    ⟨by linarith, by linarith⟩ (fun u hu => ?_) ⟨by linarith, by linarith⟩
  · simpa [← hψ.map_add] using h.symm
  · rw [← hψ.map_add]
    exact (hT _ (by linarith [hu.1])).symm

variable [CompactSpace M]

/-- A gradient-like field can be changed, off a closed set missing the saddles of index one and
off the critical points, so that all branches into saddles of index one come from sources. -/
theorem IsGradientLike.exists_branches_push (h : IsGradientLike f X)
    (hf : IsMorseFunction (𝓡 (n + 1)) f) {K : Set M} (hK : IsClosed K)
    (hKQ : ∀ p, IsLinearZero X p 1 → p ∉ K) :
    ∃ Y, IsGradientLike f Y ∧ EqOn Y X K ∧
      (∀ q, IsCriticalPoint (𝓡 (n + 1)) f q → ∀ᶠ z in 𝓝 q, Y z = X z) ∧
      ∀ ψ, IsFlowOf ψ Y → ∀ p, IsLinearZero Y p 1 → ∀ x, x ≠ p →
        Tendsto (fun t => ψ t x) atTop (𝓝 p) →
        ∃ q, IsLinearZero Y q 0 ∧ Tendsto (fun t => ψ t x) atBot (𝓝 q) := by
  have hzero : ∀ {Z : M → EuclideanSpace ℝ (Fin (n + 1))} {i q}, IsGradientLike f Z →
      IsLinearZero Z q i → IsCriticalPoint (𝓡 (n + 1)) f q := fun {Z i q} hZ hq =>
    hZ.isCriticalPoint_of_field_eq_zero hq.field_eq_zero
  have hfin : {p | IsLinearZero X p 1}.Finite :=
    hf.finite_setOf_isCriticalPoint.subset fun p hp => hzero h hp
  suffices H : ∀ Q ⊆ {p | IsLinearZero X p 1}, Q.Finite → ∃ Y, IsGradientLike f Y ∧ EqOn Y X K ∧
      (∀ q, IsCriticalPoint (𝓡 (n + 1)) f q → ∀ᶠ z in 𝓝 q, Y z = X z) ∧
      ∀ ψ, IsFlowOf ψ Y → ∀ p ∈ Q, ∀ x, x ≠ p → Tendsto (fun t => ψ t x) atTop (𝓝 p) →
        ∃ q, IsLinearZero Y q 0 ∧ Tendsto (fun t => ψ t x) atBot (𝓝 q) by
    obtain ⟨Y, hY, hYK, hYc, hb⟩ := H _ subset_rfl hfin
    refine ⟨Y, hY, hYK, hYc, fun ψ hψ p hp => hb ψ hψ p ?_⟩
    exact hp.congr ((hYc p (hzero hY hp)).mono fun z hz => hz.symm)
  intro Q hQ hQfin
  induction Q, hQfin using Set.Finite.induction_on with
  | empty => exact ⟨X, h, fun _ _ => rfl, fun q _ => Eventually.of_forall fun _ => rfl, by simp⟩
  | @insert a D ha hD ih =>
    obtain ⟨Y, hY, hYK, hYc, hb⟩ := ih ((subset_insert _ _).trans hQ)
    obtain ⟨φ, hφ⟩ := exists_isFlowOf hY.1
    have hto : ∀ {q i}, IsLinearZero X q i → IsLinearZero Y q i := fun {q i} hq =>
      hq.congr (hYc q (hzero h hq))
    have ha1 : IsLinearZero Y a 1 := hto (hQ (mem_insert a D))
    have hD1 : ∀ q ∈ D, IsLinearZero Y q 1 := fun q hq => hto (hQ (mem_insert_of_mem a hq))
    set G₀ := {p | IsCriticalPoint (𝓡 (n + 1)) f p ∧ IsLinearZero Y p 0} ∪
      {x | ∃ q ∈ D, Tendsto (fun t => φ t x) atTop (𝓝 q)} with hG₀
    have hG₀c : IsCompact G₀ :=
      hY.isCompact_branches hf hφ hD hD1 fun x q hq hne hlim => hb φ hφ q hq x hne hlim
    have haG : a ∉ K ∪ G₀ := by
      rintro (hK' | ⟨-, h0⟩ | ⟨q, hq, hlim⟩)
      · exact hKQ a (hQ (mem_insert a D)) hK'
      · exact zero_ne_one (h0.unique ha1)
      · have : a = q := tendsto_nhds_unique
          (by simp [hY.flow_eq_self hφ (hzero hY ha1)]) hlim
        exact ha (this ▸ hq)
    obtain ⟨Y', hY', hY'G, hY'c, hb'⟩ :=
      hY.exists_branch_push hf ha1 (hK.union hG₀c.isClosed) haG
    refine ⟨Y', hY', fun z hz => (hY'G (Or.inl hz)).trans (hYK hz), fun q hq => ?_,
      fun ψ hψ p hp x hne hlim => ?_⟩
    · filter_upwards [hYc q hq, hY'c q hq] with z h₁ h₂
      exact h₂.trans h₁
    rcases hp with rfl | hp
    · exact hb' ψ hψ x hne hlim
    · have hpc := hzero hY (hD1 p hp)
      obtain ⟨T, hT⟩ := exists_tendsto_of_eventuallyEq hφ hψ hY.1 (hY'c p hpc) hlim
      have heq : ∀ t, ψ t (ψ T x) = φ t (ψ T x) := hφ.eq_of_forall_eq hψ hY'.1 fun t =>
        hY'G (Or.inr (Or.inr ⟨p, hp, (hT.comp
          (tendsto_atTop_add_const_right _ t tendsto_id)).congr fun u => hφ.map_add u t _⟩))
      have hne' : ψ T x ≠ p := fun he => hne <| by
        have := congrArg (ψ (-T)) he
        rwa [hψ.neg_apply, hY'.flow_eq_self hψ hpc] at this
      obtain ⟨q, hq, hq'⟩ := hb φ hφ p hp _ hne' hT
      refine ⟨q, hq.congr (hY'c q (hzero hY hq)), ?_⟩
      refine ((hq'.congr fun t => (heq t).symm).comp
        (tendsto_atBot_add_const_right _ (-T) tendsto_id)).congr fun t => ?_
      simp [← hψ.map_add]

/-- A gradient-like field on a closed manifold of dimension `n + 1 ≥ 3` can be changed, off a
closed set without saddles of index one or `n` and off a neighbourhood of the critical points, so
that the branches into the saddles of index one come from sources and the branches out of those
of index `n` go to sinks. -/
theorem IsGradientLike.exists_branches_to_ends (h : IsGradientLike f X)
    (hf : IsMorseFunction (𝓡 (n + 1)) f) (hn : 2 ≤ n) {K₀ : Set M} (hK₀ : IsClosed K₀)
    (hK₀c : ∀ p ∈ K₀, ¬IsLinearZero X p 1 ∧ ¬IsLinearZero X p n) :
    ∃ (X' : M → EuclideanSpace ℝ (Fin (n + 1))) (φ : ℝ → M → M),
      IsGradientLike f X' ∧ IsFlowOf φ X' ∧ EqOn X' X K₀ ∧
      (∀ q, IsCriticalPoint (𝓡 (n + 1)) f q → ∀ᶠ z in 𝓝 q, X' z = X z) ∧
      (∀ x q, IsLinearZero X' q 1 → x ≠ q → Tendsto (fun t => φ t x) atTop (𝓝 q) →
        ∃ p, IsLinearZero X' p 0 ∧ Tendsto (fun t => φ t x) atBot (𝓝 p)) ∧
      ∀ x q, IsLinearZero X' q n → x ≠ q → Tendsto (fun t => φ t x) atBot (𝓝 q) →
        ∃ p, IsLinearZero X' p (n + 1) ∧ Tendsto (fun t => φ t x) atTop (𝓝 p) := by
  obtain ⟨Y, hY, hYK, hYc, hlow⟩ := h.exists_branches_push hf hK₀ fun p hp hpK =>
    (hK₀c p hpK).1 hp
  obtain ⟨ψ, hψ⟩ := exists_isFlowOf hY.1
  have hcrit : ∀ {p i}, IsLinearZero Y p i → IsCriticalPoint (𝓡 (n + 1)) f p := fun hp =>
    hY.isCriticalPoint_of_field_eq_zero hp.field_eq_zero
  set Q := {q | IsLinearZero Y q 1}
  set G := {p | IsCriticalPoint (𝓡 (n + 1)) f p ∧ IsLinearZero Y p 0} ∪
    {x | ∃ q ∈ Q, Tendsto (fun t => ψ t x) atTop (𝓝 q)}
  have hG : IsClosed G := (hY.isCompact_branches hf hψ
    (hf.finite_setOf_isCriticalPoint.subset fun q hq => hcrit hq) (fun q hq => hq)
    fun x q hq hne hlim => hlow ψ hψ q hq x hne hlim).isClosed
  obtain ⟨W, hW, hWK, hWc, hhigh⟩ := hY.neg.exists_branches_push hf.neg (hG.union hK₀)
    fun p hp hpK => by
    have hpn : IsLinearZero Y p n := by simpa using hp.neg
    rcases hpK with (⟨-, h0⟩ | ⟨q, hq, hlim⟩) | hpK
    · exact absurd (h0.unique hpn) (by omega)
    · have : p = q := tendsto_nhds_unique
        (by simp [hY.flow_eq_self hψ (hcrit hpn)]) hlim
      exact absurd (hpn.unique (this ▸ hq)) (by omega)
    · exact (hK₀c p hpK).2 (hpn.congr ((hYc p (hcrit hpn)).mono fun z hz => hz.symm))
  have hX' : IsGradientLike f fun z => -W z := by simpa using hW.neg
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hX'.1
  have hcq : ∀ {p}, IsCriticalPoint (𝓡 (n + 1)) f p → ∀ᶠ z in 𝓝 p, -W z = Y z := fun {p} hp =>
    (hWc p (isCriticalPoint_neg_iff.2 hp)).mono fun z hz => by rw [hz, neg_neg]
  refine ⟨_, φ, hX', hφ, fun z hz => by simp [hWK (.inr hz), hYK hz], fun q hq => ?_,
    fun x q hq hne hlim => ?_, fun x q hq hne hlim => ?_⟩
  · filter_upwards [hYc q hq, hcq hq] with z h₁ h₂
    exact h₂.trans h₁
  · -- branches into index one: nothing changed on the lower graph
    have hc : IsCriticalPoint (𝓡 (n + 1)) f q :=
      hX'.isCriticalPoint_of_field_eq_zero hq.field_eq_zero
    have hq1 : IsLinearZero Y q 1 := hq.congr ((hcq hc).mono fun z hz => hz.symm)
    obtain ⟨T, hT⟩ := exists_tendsto_of_eventuallyEq hψ hφ hY.1 (hcq hc) hlim
    have heq : ∀ t, φ t (φ T x) = ψ t (φ T x) := hψ.eq_of_forall_eq hφ hX'.1 fun t => by
      rw [hWK (.inl (Or.inr ⟨q, hq1, (hT.comp
        (tendsto_atTop_add_const_right _ t tendsto_id)).congr fun u => hψ.map_add u t _⟩)),
        neg_neg]
    have hne' : φ T x ≠ q := fun he => hne <| by
      have := congrArg (φ (-T)) he
      rwa [hφ.neg_apply, hX'.flow_eq_self hφ hc] at this
    obtain ⟨p, hp, hp'⟩ := hlow ψ hψ q hq1 _ hne' hT
    refine ⟨p, hp.congr (hcq (hcrit hp)), ?_⟩
    refine ((hp'.congr fun t => (heq t).symm).comp
      (tendsto_atBot_add_const_right _ (-T) tendsto_id)).congr fun t => ?_
    simp [← hφ.map_add]
  · have hq1 : IsLinearZero W q 1 := by simpa using hq.neg
    obtain ⟨p, hp, hp'⟩ := hhigh (fun t => φ (-t)) (by simpa using hφ.reverse) q hq1 x hne
      (hlim.comp tendsto_neg_atTop_atBot)
    refine ⟨p, by simpa using hp.neg, ?_⟩
    simpa [Function.comp_def] using hp'.comp tendsto_neg_atTop_atBot

/-- A gradient-like field of a Morse function on a closed three-manifold can be changed, off a
closed set without saddles and off a neighbourhood of the critical points, so that the flow has
branches to extrema. -/
theorem IsGradientLike.exists_branches_to_extrema {M : ClosedOrientedManifold 3}
    {f : M.carrier → ℝ} {X : M.carrier → EuclideanSpace ℝ (Fin 3)} (h : IsGradientLike f X)
    (hf : IsMorseFunction (𝓡 3) f) {K₀ : Set M.carrier} (hK₀ : IsClosed K₀)
    (hK₀c : ∀ p ∈ K₀, ¬IsLinearZero X p 1 ∧ ¬IsLinearZero X p 2) :
    ∃ (X' : M.carrier → EuclideanSpace ℝ (Fin 3)) (φ : ℝ → M.carrier → M.carrier)
      (h' : IsGradientLike f X') (hφ : IsFlowOf φ X'),
      EqOn X' X K₀ ∧ (∀ q, IsCriticalPoint (𝓡 3) f q → ∀ᶠ z in 𝓝 q, X' z = X z) ∧
      (h'.linearZeroFlow hf hφ).HasBranchesToExtrema := by
  obtain ⟨X', φ, h', hφ, hK, hc, hlow, hhigh⟩ :=
    h.exists_branches_to_ends hf (le_refl 2) hK₀ hK₀c
  refine ⟨X', φ, h', hφ, hK, hc, fun x q hq hne hlim => ?_, fun x q hq hne hlim => ?_⟩ <;>
    simp only [IsGradientLike.mem_linearZeroFlow_zeros] at hq ⊢
  exacts [hlow x q hq hne hlim, hhigh x q hq hne hlim]

/-- Every closed oriented three-manifold has a flow with linear zeros and branches to extrema. -/
theorem exists_linearZeroFlow_hasBranchesToExtrema (M : ClosedOrientedManifold 3) :
    ∃ H : LinearZeroFlow M, H.HasBranchesToExtrema := by
  obtain ⟨f, X, hf, hX⟩ := exists_isMorseFunction_isGradientLike (n := 3) (M := M.carrier)
  obtain ⟨X', φ, h', hφ, -, -, hH⟩ :=
    hX.exists_branches_to_extrema hf isClosed_empty fun _ hx => hx.elim
  exact ⟨_, hH⟩

end Canon
