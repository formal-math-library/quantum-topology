/-
A null part of complexity zero of the double sum of a minimal pair can be swapped away.
-/
import Canon.Lemmas.CircleFibration.StepMap
import Canon.Lemmas.CircleFibration.WindingClass
import Canon.Manifold3.ThurstonNorm.Proofs.JunkSwap.Crossing
import Canon.Manifold3.ThurstonNorm.Proofs.JunkSwap.OffFibre
import Canon.Manifold3.ThurstonNorm.Proofs.JunkSwap.SwapLift
import Canon.Manifold3.ThurstonNorm.Proofs.MinimalPair

/-!
# No junk in the double sum of a minimal pair

Let a connected part of complexity zero of the double sum of a piece reduced transverse pair bound
and not lie on the first sheet.  Exchanging the two sheets along it, the first one moved slightly,
gives a map in the class of the second whose sheet has no larger complexity and crosses the first
in fewer components, or in as many and has fewer components itself.  So a minimal pair has no
such part.

## Main results

* `Manifold3.exists_junk_swap`
* `Manifold3.IsMinimalPair.false_of_jump`
-/

noncomputable section

open Set Filter Topology Real
open scoped Manifold ContDiff
open Circle (phase CrossingFlows crossingBox crossingSet)

namespace Manifold3

open JunkSwap

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [T2Space N] [CompactSpace N] [IsManifold (𝓡∂ 3) ∞ N]

/-- **The junk swap.** -/
theorem exists_junk_swap (o : Manifold.Orientation (𝓡∂ 3) N) {f g : C(N, Circle)}
    (hfg : Circle.IsTransversePair f g) (hr : IsPieceReduced f g) (hr' : IsPieceReduced g f)
    {c : ℕ} (hc : Surface.HasChiMinus ↥(g ⁻¹' {1}) c) :
    ∃ ε > (0 : ℝ), ∀ (w : ℝ) (hw : 0 < w) (hw' : w < 1 / 2), w < ε → ∀ (T : Set N) (s : N → ℤ),
      IsConnected T → IsCompact T →
      (∃ W, IsOpen W ∧
        T = {x | Circle.stepMap hw hw' (g x) * Circle.stepMap hw hw' (f x) = -1} ∩ W) →
      Surface.HasChiMinus ↥T 0 → (∃ x ∈ T, f x ≠ 1) → (∀ x ∉ T, ∀ᶠ y in 𝓝 x, s y = s x) →
      (∀ x ∈ T, ∀ᶠ y in 𝓝 x, s y = s x +
        if ((Circle.stepMap hw hw' (g y) * Circle.stepMap hw hw' (f y) : Circle) : ℂ).im < 0
        then 1 else 0) →
      ∃ (g' : C(N, Circle)) (θ : C(N, ℝ)) (c' : ℕ), (∀ x, g' x = g x * Circle.exp (θ x)) ∧
        Circle.IsTransversePair f g' ∧ c' ≤ c ∧ Surface.HasChiMinus ↥(g' ⁻¹' {1}) c' ∧
        toLex (Nat.card (ConnectedComponents ↥{x | f x = 1 ∧ g' x = 1}),
            Nat.card (ConnectedComponents ↥(g' ⁻¹' {1}))) <
          toLex (Nat.card (ConnectedComponents ↥{x | f x = 1 ∧ g x = 1}),
            Nat.card (ConnectedComponents ↥(g ⁻¹' {1}))) := by
  obtain ⟨r, ⟨D⟩⟩ := hfg.exists_crossingFlows
  refine ⟨r / 8, by linarith [D.pos], fun w hw hw' hwε T s hconn hcomp hW hchi hne hs hs' => ?_⟩
  obtain ⟨W, hWo, rfl⟩ := hW
  set h : N → Circle := fun x => Circle.stepMap hw hw' (g x) * Circle.stepMap hw hw' (f x)
  have hsum : ∀ x, h x = sumMap w f g x := fun x =>
    (mul_comm _ _).trans ((doubleSum_eq_stepMap f g hw hw').1 x).symm
  have hpi : Circle.exp π = -1 := by
    ext
    simp
  have hset : {x | h x = -1} = doubleSum w f g := Set.ext fun x => by
    show h x = -1 ↔ sumMap w f g x = Circle.exp π
    rw [hsum, hpi]
  set T : Set N := {x | h x = -1} ∩ W
  have hTsub : T ⊆ doubleSum w f g := inter_subset_left.trans hset.subset
  have hTcl : IsClopen (Subtype.val ⁻¹' T : Set (doubleSum w f g)) := by
    refine ⟨hcomp.isClosed.preimage continuous_subtype_val, ?_⟩
    rw [show (Subtype.val ⁻¹' T : Set (doubleSum w f g)) = Subtype.val ⁻¹' W from
      Set.ext fun x => and_iff_right (hset.superset x.2)]
    exact hWo.preimage continuous_subtype_val
  classical
  set δ : ℝ := if ∃ x ∈ crossingSet f g, arcLabel D T false x = true then w / 2 else -(w / 2)
  have hP : IsPart D T w δ := ⟨hw, hwε, by
    simp only [δ]
    split_ifs <;> simp [abs_of_pos (half_pos hw)], hTsub, hTcl⟩
  have hjump : (∀ x ∉ T, ∀ᶠ y in 𝓝 x, s y = s x) ∧ ∀ x ∈ T, ∀ᶠ y in 𝓝 x,
      s y = s x + if (sumMap w f g y : ℂ).im < 0 then 1 else 0 :=
    ⟨hs, fun x hx => (hs' x hx).mono fun y hy => by rw [hy, ← hsum]⟩
  obtain ⟨θ, hθ⟩ := hP.exists_swapMap_eq_mul_exp hjump
  have hcont := hP.continuous_swapMap hfg.contMDiff_left hfg.contMDiff_right
  have htr := hP.isTransversePair_swapMap hfg.contMDiff_left hfg.contMDiff_right
  obtain ⟨c', hc'⟩ := Circle.exists_hasChiMinus_fibre o htr.contMDiff_right 1 fun x hx => by
    obtain ⟨Y, hY0, hY, -⟩ := htr.exists_pos_right x hx
    exact ⟨Y, hY0, hY.ne'⟩
  have hS2 : IsCompact {x | swapMap D T w δ x = 1} :=
    (isClosed_eq hcont continuous_const).isCompact
  refine ⟨⟨swapMap D T w δ, hcont⟩, θ, c', hθ, htr, ?_⟩
  rcases (T ∩ crossingBox f g r).eq_empty_or_nonempty with hdisj | hbox
  · obtain ⟨hTS, hS⟩ := hP.swap_eq_of_disjoint hdisj hconn hne
    have hbound : DoubleSum.EulerBound {x | swapMap D T w δ x = 1} c := by
      rintro Z hZ ⟨V, hV, rfl⟩
      refine DoubleSum.EulerBound.of_hasChiMinus hc _ hZ
        ⟨V ∩ Tᶜ, hV.inter hcomp.isClosed.isOpen_compl, ?_⟩
      rw [hS]
      exact Set.ext fun x => ⟨fun hx => ⟨hx.1.1, hx.2, hx.1.2⟩,
        fun hx => ⟨⟨hx.1, hx.2.2⟩, hx.2.1⟩⟩
    refine ⟨hbound.le_of_hasChiMinus hS2 hc', hc', ?_⟩
    have := finite_connectedComponents_of_hasChiMinus hc
    refine Prod.Lex.toLex_lt_toLex.2 (.inr ⟨hP.card_crossing_eq hcont hdisj, ?_⟩)
    refine (card_connectedComponents_lt (hS.subset.trans sdiff_subset) ?_ fun y hy => ?_).2
    · intro e
      obtain ⟨x, hx⟩ := hconn.nonempty
      exact ((hS.subset (e.symm.subset (hTS hx)))).2 hx
    · have hy' : y ∈ g ⁻¹' {1} \ T := hS.subset hy
      have hclT : IsClopen (Subtype.val ⁻¹' T : Set (g ⁻¹' {1} : Set N)) := by
        refine ⟨hcomp.isClosed.preimage continuous_subtype_val, ?_⟩
        have hfar : ∀ z ∈ T, w < |phase f z| := fun z hz => by
          by_contra hle
          have hmem : z ∈ T ∩ crossingBox f g r := ⟨hz, by linarith [D.pos],
            by rw [Circle.phase_eq_zero_iff.2 (hTS hz : g z = 1), abs_zero]; exact D.pos⟩
          rwa [hdisj] at hmem
        rw [show (Subtype.val ⁻¹' T : Set (g ⁻¹' {1} : Set N)) =
          Subtype.val ⁻¹' (W ∩ {z | w < |phase f z|}) from Set.ext fun z =>
          ⟨fun hz => ⟨hz.2, hfar z hz⟩, fun hz => ⟨hset.superset
            ((mem_doubleSum_iff_of_fst_off hw hw' (le_of_lt hz.2)).2 z.2), hz.1⟩⟩]
        exact (hWo.inter (isOpen_lt continuous_const
          (Circle.continuous_abs_phase f.continuous))).preimage continuous_subtype_val
      rw [connectedComponentIn_eq_image hy'.1]
      rintro _ ⟨z, hz, rfl⟩
      refine hS.superset ⟨z.2, fun hzT => hy'.2 ?_⟩
      have hyz : (⟨y, hy'.1⟩ : ↥(g ⁻¹' {1})) ∈ connectedComponent z :=
        connectedComponent_eq hz ▸ mem_connectedComponent
      exact hclT.connectedComponent_subset (show z ∈ Subtype.val ⁻¹' T from hzT) hyz
  · refine ⟨(hP.eulerBound_swap hfg o hr hr' hconn hchi hbox hc).le_of_hasChiMinus hS2 hc',
      hc', ?_⟩
    refine Prod.Lex.toLex_lt_toLex.2 (.inl (hP.card_crossing_lt hcont ?_))
    obtain ⟨k, x, hx, hk⟩ := hP.exists_arcLabel hbox
    by_cases hlow : ∃ x ∈ crossingSet f g, arcLabel D T false x = true
    · obtain ⟨y, hy, hy'⟩ := hlow
      refine ⟨y, hy, ?_⟩
      rw [crossLabel, decide_eq_false]
      · exact hy'
      · simp only [δ, if_pos (show ∃ x ∈ crossingSet f g, arcLabel D T false x = true from
          ⟨y, hy, hy'⟩)]
        linarith
    · refine ⟨x, hx, ?_⟩
      rw [crossLabel, decide_eq_true (show δ < 0 by simp only [δ, if_neg hlow]; linarith)]
      cases k
      · exact absurd ⟨x, hx, hk⟩ hlow
      · exact hk

variable {x₀ : N} {β : FundamentalGroup N x₀ →* Multiplicative ℤ} {f g : C(N, Circle)} {b : Circle}

/-- **A minimal pair has no junk.**  No connected part of complexity zero of the double sum of a
minimal pair, not on the fibre, bounds. -/
theorem IsMinimalPair.false_of_jump (o : Manifold.Orientation (𝓡∂ 3) N)
    (hmin : IsMinimalPair β f b g) (hr' : IsPieceReduced g (f * ContinuousMap.const N b⁻¹)) :
    ∃ ε > (0 : ℝ), ∀ (w : ℝ) (hw : 0 < w) (hw' : w < 1 / 2), w < ε → ∀ (T : Set N) (s : N → ℤ),
      IsConnected T → IsCompact T →
      (∃ W, IsOpen W ∧ T = {x | Circle.stepMap hw hw' (g x) *
        Circle.stepMap hw hw' ((f * ContinuousMap.const N b⁻¹ : C(N, Circle)) x) = -1} ∩ W) →
      Surface.HasChiMinus ↥T 0 →
      (∃ x ∈ T, (f * ContinuousMap.const N b⁻¹ : C(N, Circle)) x ≠ 1) →
      (∀ x ∉ T, ∀ᶠ y in 𝓝 x, s y = s x) →
      (∀ x ∈ T, ∀ᶠ y in 𝓝 x, s y = s x +
        if ((Circle.stepMap hw hw' (g y) * Circle.stepMap hw hw'
            ((f * ContinuousMap.const N b⁻¹ : C(N, Circle)) y) : Circle) : ℂ).im < 0
        then 1 else 0) → False := by
  have hr := hmin.isPieceReduced o
  obtain ⟨⟨hfg, hwind, c, hchi, hnorm⟩, hle⟩ := hmin
  obtain ⟨ε, hε, hswap⟩ := exists_junk_swap o hfg hr hr' hchi
  refine ⟨ε, hε, fun w hw hw' hwε T s h1 h2 h3 h4 h5 h6 h7 => ?_⟩
  obtain ⟨g', θ, c', hθ, hfg', hcc, hchi', hlt⟩ := hswap w hw hw' hwε T s h1 h2 h3 h4 h5 h6 h7
  have hhom : g'.Homotopic g :=
    ⟨{  toFun := fun q => g q.2 * Circle.exp ((1 - (q.1 : ℝ)) * θ q.2)
        continuous_toFun := by fun_prop
        map_zero_left := fun y => by simp [hθ]
        map_one_left := fun y => by simp }⟩
  have hwind' : ∀ γ : FundamentalGroup N x₀,
      Circle.windingNumber (g' x₀) (FundamentalGroup.map g' x₀ γ) = β γ := fun γ =>
    (Circle.windingNumber_eq_of_homotopic_maps hhom γ).trans (hwind γ)
  have hnorm' : thurstonNormOfHom β = c' := by
    obtain ⟨c'', hchi'', hle''⟩ := exists_thurstonNormOfHom_le_of_regular o hfg'.contMDiff_right 1
      (fun y hy => by
        obtain ⟨A, hA0, hA, -⟩ := hfg'.exists_pos_right y hy
        exact ⟨A, hA0, hA.ne'⟩) hwind'
    have hle3 : c'' ≤ c' := (DoubleSum.EulerBound.of_hasChiMinus hchi').le_of_hasChiMinus
      (isClosed_singleton.preimage g'.continuous).isCompact hchi''
    refine le_antisymm (hle''.trans (by exact_mod_cast hle3)) ?_
    rw [hnorm]
    exact_mod_cast hcc
  refine (hle b g' ⟨hfg', hwind', c', hchi', hnorm'⟩).not_gt ?_
  have hset : ∀ k : C(N, Circle),
      {y | (f * ContinuousMap.const N b⁻¹ : C(N, Circle)) y = 1 ∧ k y = 1} =
        {y | f y = b ∧ k y = 1} := fun k => Set.ext fun y => and_congr_left fun _ => mul_inv_eq_one
  rw [hset g', hset g] at hlt
  exact hlt

end Manifold3

end
