import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Bound.EdgeTurns
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Bound.Levels
import Canon.Other.Proofs.Lemmas.Topology.FibreZeroComponents

/-!
# The levels of a double sum on the edge

On the edge the level function of a shifted sheet and a turn of the first is the staircase of the
turn raised by the shift less that of the turn lowered by the angle. So it lies between zero and
one beyond the band on one side, between `k` and `k + 1` on the other, and climbs along the
fibres; its first and last levels there have a number of components bounded independently of `k`.

## Main definitions

* `Canon.Sutured.Piece.IsEdgeRise`

## Main results

* `Canon.Sutured.Piece.IsLiftedPair.isEdgeRise`
* `Canon.Sutured.Piece.IsEdgeRise.exists_rising_vector`
* `Canon.Sutured.Piece.IsSheet.exists_forall_card_edgeLevel`
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped Manifold ContDiff Real

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ₀ φ ψ : N → ℂ} {δ η w : ℝ} {o v : N → ℝ} {V : Set N} {k : ℕ} {U : N → ℝ}

/-- The rise of the staircase over the interval of length `η` below the turn. -/
def turnRise (w η : ℝ) (φ₀ : N → ℂ) (x : N) : ℝ :=
  stair w (turn (φ₀ x)) - stair w (turn (φ₀ x) - η)

/-- On the edge a function beyond the band is the rise of the turn, with `k` added on the upper
side; it lies between zero and `k + 1` and climbs along curves that climb at unit speed in the
band with the first map fixed. -/
structure IsEdgeRise (P : Piece N) (φ₀ : N → ℂ) (δ η w : ℝ) (k : ℕ) (U : N → ℝ) : Prop where
  continuous : Continuous U
  mem_Icc : ∀ x ∈ P.edge, U x ∈ Icc (0 : ℝ) (k + 1)
  below : ∀ x ∈ P.edge, P.sign x ≤ -δ → U x = turnRise w η φ₀ x
  above : ∀ x ∈ P.edge, δ ≤ P.sign x → U x = k + turnRise w η φ₀ x
  monotone : ∀ (γ : ℝ → N) (I : Set ℝ) (c : ℝ), IsPreconnected I → ContinuousOn γ I →
    (∀ t ∈ I, γ t ∈ P.edge ∧ P.sign (γ t) = c + t ∧ |P.sign (γ t)| ≤ δ) →
    (∀ t ∈ I, ∀ t' ∈ I, φ₀ (γ t) = φ₀ (γ t')) → MonotoneOn (U ∘ γ) I

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
theorem turnRise_mem_Icc (hw : 0 < w) (hw4 : w ≤ 1 / 4) (hη : 0 ≤ η) (hη1 : η ≤ 1) (x : N) :
    turnRise w η φ₀ x ∈ Icc (0 : ℝ) 1 := by
  refine ⟨sub_nonneg.2 (monotone_stair hw hw4 (by linarith)), sub_le_iff_le_add'.2 ?_⟩
  calc stair w (turn (φ₀ x)) ≤ stair w (turn (φ₀ x) - η + ((1 : ℤ) : ℝ)) :=
        monotone_stair hw hw4 (by push_cast; linarith)
    _ = stair w (turn (φ₀ x) - η) + 1 := by rw [stair_add_intCast]; simp

/-- The level function of a shifted sheet and a turn of the first climbs on the edge. -/
theorem IsLiftedPair.isEdgeRise (hd : P.IsLiftedPair φ ψ v V) (hδ : 0 < δ) (hw : 0 < w)
    (hw4 : w ≤ 1 / 4) (hη : 0 < η) (hη4 : η ≤ 1 / 4) (hψ : EqOn ψ (turnedMap φ₀ η) P.edge)
    (ho : P.IsSideChoice δ o) {a b : ℝ → ℝ} (ha : IsProfile δ k a) (hb : IsProfile δ k b)
    (hv : ∀ x ∈ P.edge, v x = η + ((1 - o x) * a (P.sign x) + o x * b (P.sign x + δ))) :
    P.IsEdgeRise φ₀ δ η w k (levelFun w v φ ψ) := by
  have heq : ∀ x ∈ P.edge, levelFun w v φ ψ x =
      stair w (turn (φ₀ x) + ((1 - o x) * a (P.sign x) + o x * b (P.sign x + δ))) -
        stair w (turn (φ₀ x) - η) := fun x hx => by
    have hn := hd.isSheet_right.norm_eq_one x (edge_subset_side hx)
    have hne : ‖φ₀ x‖ = 1 := by
      rw [← hn, hψ hx, turnedMap, norm_mul, Circle.norm_coe, mul_one]
    rw [hd.levelFun_eq (hd.side_subset (edge_subset_side hx)) (b := turn (φ₀ x) - η) (by
      rw [hn, hψ hx, turnedMap, Complex.ofReal_one, one_mul, mul_sub, Circle.exp_sub,
        div_eq_mul_inv,
        Circle.coe_mul, exp_turn hne, ← Circle.exp_neg]), hv x hx]
    congr 2
    ring
  have hint : ∀ θ : ℝ, stair w (θ + k) = stair w θ + k := fun θ => by
    rw [show (k : ℝ) = ((k : ℤ) : ℝ) by simp, stair_add_intCast]
  refine ⟨(hd.contMDiff_levelFun hw hw4).continuous, fun x hx => ?_, fun x hx hs => ?_,
    fun x hx hs => ?_, fun γ I c hI hγ hγI hφ t ht t' ht' htt => ?_⟩
  · obtain ⟨ho0, ho1⟩ := ho.mem_Icc x
    obtain ⟨ha0, ha1⟩ := ha.mem_Icc (P.sign x)
    obtain ⟨hb0, hb1⟩ := hb.mem_Icc (P.sign x + δ)
    obtain ⟨hr0, hr1⟩ := turnRise_mem_Icc (φ₀ := φ₀) hw hw4 hη.le (by linarith) x
    simp only [turnRise] at hr0 hr1
    set u := (1 - o x) * a (P.sign x) + o x * b (P.sign x + δ)
    have hu0 : 0 ≤ u := by nlinarith
    have hu1 : u ≤ k := by nlinarith
    have h1 := monotone_stair hw hw4 (show turn (φ₀ x) ≤ turn (φ₀ x) + u by linarith)
    have h2 := monotone_stair hw hw4 (show turn (φ₀ x) + u ≤ turn (φ₀ x) + k by linarith)
    rw [hint] at h2
    rw [heq x hx]
    exact ⟨by linarith, by linarith⟩
  · rw [heq x hx, ha.eq_zero _ (by linarith), hb.eq_zero _ (by linarith), turnRise]
    simp
  · rw [heq x hx, ha.eq_natCast _ hs, hb.eq_natCast _ (by linarith), ← add_mul, sub_add_cancel,
      one_mul, hint, turnRise]
    ring
  · show levelFun w v φ ψ (γ t) ≤ levelFun w v φ ψ (γ t')
    obtain ⟨he, hst, hδt⟩ := hγI t ht
    obtain ⟨he', hst', hδt'⟩ := hγI t' ht'
    have hoc : ContinuousOn (o ∘ γ) I := ho.contMDiff.continuous.comp_continuousOn hγ
    have ho01 : ∀ s ∈ I, o (γ s) = 0 ∨ o (γ s) = 1 := fun s hs =>
      ho.eq_zero_or_one (hγI s hs).1 (hγI s hs).2.2
    have hoeq : o (γ t) = o (γ t') := by
      by_contra hne
      have hmem : (1 / 2 : ℝ) ∈ uIcc (o (γ t)) (o (γ t')) := by
        rcases ho01 t ht with h | h <;> rcases ho01 t' ht' with h' | h' <;>
          simp [h, h'] at hne ⊢ <;> norm_num
      obtain ⟨s, hs, hs'⟩ : (1 / 2 : ℝ) ∈ o ∘ γ '' I :=
        (hI.image _ hoc).ordConnected.uIcc_subset ⟨t, ht, rfl⟩ ⟨t', ht', rfl⟩ hmem
      rcases ho01 s hs with h | h <;> simp [h] at hs'
    rw [heq _ he, heq _ he', hφ t ht t' ht', hoeq]
    obtain ⟨ho0, ho1⟩ := ho.mem_Icc (γ t')
    refine sub_le_sub_right (monotone_stair hw hw4 ?_) _
    have h1 := ha.monotone (show P.sign (γ t) ≤ P.sign (γ t') by rw [hst, hst']; linarith)
    have h2 := hb.monotone (show P.sign (γ t) + δ ≤ P.sign (γ t') + δ by rw [hst, hst']; linarith)
    have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 - o (γ t') by linarith)
    have h4 := mul_le_mul_of_nonneg_left h2 ho0
    linarith

variable [T2Space N] [IsManifold (𝓡 3) ∞ N]

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- Inside the band the function does not fall across the sutures with the height fixed. -/
theorem IsEdgeRise.exists_rising_vector (hU : P.IsEdgeRise φ₀ δ η w k U)
    (hUd : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ U) (hs : P.IsStraight φ₀ δ) {x : N} (hx : x ∈ P.edge)
    (ht : |P.sign x| < δ) :
    ∃ z : EuclideanSpace ℝ (Fin 3),
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x z) = 0 ∧
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.sign x z) = 1 ∧
      0 ≤ (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) U x z) := by
  obtain ⟨γ, hγ0, hγc, hγ⟩ := hs.exists_fibre hx ht.le
  have hγd := (hγc 0).mdifferentiableAt (n := ∞) (by simp)
  obtain ⟨h1, h2⟩ := abs_lt.1 ht
  subst hγ0
  set I : Set ℝ := Ioo (-δ - P.sign (γ 0)) (δ - P.sign (γ 0))
  have hmem : ∀ τ ∈ I, P.sign (γ 0) + τ ∈ Icc (-δ) δ := fun τ hτ =>
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have h0 : (0 : ℝ) ∈ I := ⟨by linarith, by linarith⟩
  have hu : UniqueDiffWithinAt ℝ I 0 := isOpen_Ioo.uniqueDiffWithinAt h0
  have hd : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f (γ 0) := fun hf => (hf _).mdifferentiableAt (by simp)
  refine ⟨mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ 0 (1 : ℝ), ?_, ?_, ?_⟩
  · exact mfderiv_curve_apply hγd (hd P.isCompactSide.contMDiff) hu h0 (g := fun _ => 0)
      (fun τ hτ => (hγ τ (hmem τ hτ)).1) (hasDerivWithinAt_const ..)
  · exact mfderiv_curve_apply hγd (hd P.contMDiff_sign) hu h0
      (fun τ hτ => (hγ τ (hmem τ hτ)).2.1)
      ((hasDerivWithinAt_id (0 : ℝ) I).const_add (P.sign (γ 0)))
  · -- near zero the curve is continuous; there the function is monotone along it
    set g : ℝ → ℝ := U ∘ γ
    have h1 : HasFDerivAt g
        ((show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) U (γ 0)).comp
          (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ 0)) 0 :=
      hasMFDerivAt_iff_hasFDerivAt.1 ((hd hUd).hasMFDerivAt.comp (0 : ℝ) hγd.hasMFDerivAt)
    have hg : HasDerivAt g (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) U (γ 0)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ 0 (1 : ℝ))) 0 := h1.hasDerivAt
    by_contra! hneg
    have hev : ∀ᶠ τ in 𝓝[>] (0 : ℝ), g τ < g 0 := by
      have := hg.tendsto_slope.mono_left (nhdsGT_le_nhdsNE (0 : ℝ)) |>.eventually_lt_const hneg
      filter_upwards [this, self_mem_nhdsWithin] with τ hτ (hτ0 : 0 < τ)
      rw [slope_def_field, sub_zero, div_lt_iff₀ hτ0, zero_mul, sub_neg] at hτ
      exact hτ
    obtain ⟨τ, hτ, hτI, hτ0⟩ :=
      (hev.and ((eventually_nhdsWithin_of_eventually_nhds (isOpen_Ioo.mem_nhds h0)).and
        self_mem_nhdsWithin)).exists
    have hIcc : Icc 0 τ ⊆ I := fun s hs => ⟨h0.1.trans_le hs.1, hs.2.trans_lt hτI.2⟩
    refine hτ.not_ge (hU.monotone γ (Icc 0 τ) (P.sign (γ 0)) isPreconnected_Icc ?_
      (fun s hs => ?_) (fun s hs s' hs' => ?_) (left_mem_Icc.2 hτ0.le) (right_mem_Icc.2 hτ0.le)
      hτ0.le)
    · exact hγc.continuous.continuousOn
    · obtain ⟨e1, e2, -⟩ := hγ s (hmem s (hIcc hs))
      exact ⟨e1, e2, abs_le.2 (e2 ▸ hmem s (hIcc hs))⟩
    · rw [(hγ s (hmem s (hIcc hs))).2.2, (hγ s' (hmem s' (hIcc hs'))).2.2]

/-- The first and the last level on the edge have a bounded number of components, for every number
of copies and every small angle. -/
theorem IsSheet.exists_forall_card_edgeLevel (h₀ : P.IsSheet φ₀) (hs : P.IsStraight φ₀ δ) :
    ∃ η₂ > (0 : ℝ), η₂ ≤ 1 / 4 ∧ ∃ m : ℕ, ∀ η ∈ Ioo 0 η₂, ∀ w, 0 < w → 2 * w < η →
      ∀ (k : ℕ) (U : N → ℝ), 1 ≤ k → P.IsEdgeRise φ₀ δ η w k U → ∀ i : ℤ, i = 0 ∨ i = k →
        ∃ hfin : (range (connectedComponent : {x | x ∈ P.edge ∧ U x = i + 1 / 2} →
          Set {x | x ∈ P.edge ∧ U x = i + 1 / 2})).Finite, hfin.toFinset.card ≤ m := by
  obtain ⟨η₂, hη₂, hη₂4, n, hn⟩ := h₀.exists_forall_card_rim_beyond hs
  obtain ⟨hδ, -, U₀, e, -, hSU, he, hbij, hfib⟩ := hs
  have hS := exists_finite_components_sutures (P := P)
  refine ⟨η₂, hη₂, hη₂4, n + n + hS.toFinset.card,
    fun η ⟨hη0, hη⟩ w hw hwη k U hk hU i hi => ?_⟩
  have : CompactSpace P.sutures := isCompact_iff_compactSpace.1 P.isCompact_sutures
  have hw4 : w ≤ 1 / 4 := by linarith
  have hη4 : η < 1 / 4 := hη.trans_le hη₂4
  -- the side from which the components are reached
  obtain ⟨τ, hcase, hiτ⟩ : ∃ τ : ℝ, ((i = 0 ∧ τ = 1) ∨ (i = k ∧ τ = -1)) ∧
      ∀ x ∈ P.edge, 0 ≤ -τ * P.sign x - δ → U x = i + turnRise w η φ₀ x := by
    rcases hi with rfl | rfl
    · refine ⟨1, Or.inl ⟨rfl, rfl⟩, fun x hx hxs => ?_⟩
      rw [hU.below x hx (by linarith)]; simp
    · refine ⟨-1, Or.inr ⟨rfl, rfl⟩, fun x hx hxs => ?_⟩
      rw [hU.above x hx (by linarith)]; simp
  have hτ : τ = 1 ∨ τ = -1 := hcase.imp And.right And.right
  set A : Set N := {x | x ∈ P.edge ∧ 0 ≤ -τ * P.sign x - δ}
  set Z : Set N := {x | x ∈ P.edge ∧ U x = i + 1 / 2}
  have hhalf : ∀ x ∈ A, (U x = i + 1 / 2 ↔ φ₀ x = 1 ∨ turnedMap φ₀ η x = 1) := fun x hx => by
    rw [hiτ x hx.1 hx.2, add_right_inj, turnRise,
      stair_sub_stair_eq_half_iff hw hwη hη4 (turn_mem_Ioc _), turnedMap_eq_one_iff]
    have hn1 := h₀.norm_eq_one x (edge_subset_side hx.1)
    refine or_congr ⟨eq_one_of_turn_eq_zero hn1, fun h => by simp [h, turn]⟩
      ⟨fun h => by rw [← exp_turn hn1, h],
        fun h => by rw [h, turn_exp (by rw [abs_of_pos hη0]; linarith)]⟩
  have hτ' : (-τ = 1 ∨ -τ = -1) := by rcases hτ with rfl | rfl <;> norm_num
  obtain ⟨hf0, hle0⟩ := hn 0 (by simpa using hη₂) (-τ) hτ'
  obtain ⟨hfη, hleη⟩ := hn η (by rwa [abs_of_pos hη0]) (-τ) hτ'
  have h1mem : ∀ x : {x | x ∈ P.rim (turnedMap φ₀ 0) ∧ 0 ≤ -τ * P.sign x - δ},
      (x : N) ∈ Z ∩ A := fun x => by
    have hxA : (x : N) ∈ A := ⟨x.2.1.1, x.2.2⟩
    exact ⟨⟨x.2.1.1, (hhalf _ hxA).2 (Or.inl (by simpa [turnedMap] using x.2.1.2))⟩, hxA⟩
  have h2mem : ∀ x : {x | x ∈ P.rim (turnedMap φ₀ η) ∧ 0 ≤ -τ * P.sign x - δ},
      (x : N) ∈ Z ∩ A := fun x => by
    have hxA : (x : N) ∈ A := ⟨x.2.1.1, x.2.2⟩
    exact ⟨⟨x.2.1.1, (hhalf _ hxA).2 (Or.inr x.2.1.2)⟩, hxA⟩
  obtain ⟨hA, hAle⟩ := exists_card_components_le_add (C := ↥(Z ∩ A))
    (f := fun x => ⟨x.1, h1mem x⟩) (g := fun x => ⟨x.1, h2mem x⟩) (by fun_prop) (by fun_prop)
    (fun c => ((hhalf _ c.2.2).1 c.2.1.2).imp
      (fun h => ⟨⟨c.1, ⟨c.2.2.1, by simpa [turnedMap] using h⟩, c.2.2.2⟩, rfl⟩)
      fun h => ⟨⟨c.1, ⟨c.2.2.1, h⟩, c.2.2.2⟩, rfl⟩) hf0 hfη
  -- the band
  have hI : ∀ t ∈ Icc (-δ) δ, τ * t ∈ Icc (-δ) δ := fun t ht => by
    rcases hτ with rfl | rfl <;> simp only [mem_Icc, one_mul, neg_one_mul] <;>
      exact ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
  have hec : ContinuousOn (fun p : P.sutures × ℝ => e ((p.1 : N), τ * p.2))
      (univ ×ˢ Icc (-δ) δ) :=
    he.continuousOn.comp (Continuous.continuousOn (by fun_prop))
      fun p hp => ⟨hSU p.1.2, mem_univ _⟩
  have hedge : ∀ (x : P.sutures) (t : ℝ), t ∈ Icc (-δ) δ → e ((x : N), t) ∈ P.edge ∧
      P.sign (e ((x : N), t)) = t := fun x t ht =>
    ⟨(hbij.mapsTo (mk_mem_prod x.2 ht)).1, (hfib _ x.2 t ht).1⟩
  have hend : ∀ (x : P.sutures) (t : ℝ), t = δ ∨ t = -δ →
      e ((x : N), t) ∈ P.edge ∧ P.sign (e ((x : N), t)) = t := fun x t ht =>
    hedge x t (by rcases ht with rfl | rfl <;> constructor <;> linarith)
  refine Exists.elim (card_components_le_of_fibrewise_monotone hδ.le (Z := Z) (A := A)
    (e := fun p : P.sutures × ℝ => e ((p.1 : N), τ * p.2))
    (F := fun p : P.sutures × ℝ => τ * U (e ((p.1 : N), τ * p.2))) (c := τ * (i + 1 / 2)) hec
    (continuousOn_const.mul (hU.continuous.comp_continuousOn hec)) (fun x => ?_) (fun x => ?_)
    (fun x t ht => ?_) (fun x => ?_) (fun z hz => ?_) hA hS)
    fun hfin hle =>
      ⟨hfin, hle.trans (Nat.add_le_add (hAle.trans (Nat.add_le_add hle0 hleη)) le_rfl)⟩
  · have hmono := hU.monotone (fun t => e ((x : N), t)) (Icc (-δ) δ) 0 isPreconnected_Icc
      (he.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun t _ => ⟨hSU x.2, mem_univ _⟩)
      (fun t ht => ⟨(hedge x t ht).1, by rw [(hedge x t ht).2, zero_add],
        (hedge x t ht).2.symm ▸ abs_le.2 ht⟩)
      fun t ht t' ht' => (hfib _ x.2 t ht).2.trans (hfib _ x.2 t' ht').2.symm
    intro t ht t' ht' htt
    rcases hτ with rfl | rfl
    · simpa using hmono ht ht' htt
    · simpa using hmono (hI t' ht') (hI t ht) (by linarith)
  · -- at the upper end
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨hm, hms⟩ := hend x (1 * δ) (by simp)
      obtain ⟨hr, -⟩ := turnRise_mem_Icc (φ₀ := φ₀) hw hw4 hη0.le (by linarith) (e (x.1, 1 * δ))
      rw [hU.above _ hm (by rw [hms, one_mul])]
      push_cast
      linarith
    · obtain ⟨hm, hms⟩ := hend x (-1 * δ) (by simp)
      obtain ⟨-, hr⟩ := turnRise_mem_Icc (φ₀ := φ₀) hw hw4 hη0.le (by linarith) (e (x.1, -1 * δ))
      rw [hU.below _ hm (by rw [hms]; simp)]
      push_cast
      linarith
  · have hm := (hedge x (τ * t) (hI t ht)).1
    refine ⟨fun h => by rw [h.2], fun h => ⟨hm, ?_⟩⟩
    exact mul_left_cancel₀ (by rcases hτ with rfl | rfl <;> norm_num) h
  · obtain ⟨hm, hms⟩ := hend x (τ * -δ) (by rcases hτ with rfl | rfl <;> simp)
    refine ⟨hm, ?_⟩
    rw [hms]
    rcases hτ with rfl | rfl <;> simp
  · rcases le_or_gt 0 (-τ * P.sign z - δ) with h | h
    · exact Or.inl ⟨hz.1, h⟩
    by_cases hzb : |P.sign z| ≤ δ
    · obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, hxt⟩ := hbij.surjOn ⟨hz.1, hzb⟩
      refine Or.inr ⟨(⟨x, hx⟩, τ * t), ⟨mem_univ _, hI t ht⟩, ?_⟩
      show e (x, τ * (τ * t)) = z
      rw [← mul_assoc, show τ * τ = 1 by rcases hτ with rfl | rfl <;> norm_num, one_mul, hxt]
    · rw [not_le, lt_abs] at hzb
      have hr := turnRise_mem_Icc (φ₀ := φ₀) hw hw4 hη0.le (by linarith) z
      have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
      exfalso
      have hzv := hz.2
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> push_cast at hzv <;> rcases hzb with hs | hs
      · rw [hU.above z hz.1 hs.le] at hzv; linarith [hr.1]
      · linarith
      · linarith
      · rw [hU.below z hz.1 (by linarith)] at hzv; linarith [hr.2]

end Canon.Sutured.Piece
