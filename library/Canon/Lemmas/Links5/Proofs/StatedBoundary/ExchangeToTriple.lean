/-
Exchanges of states of bands are boundary triples of framed curves.
-/
import Canon.Lemmas.Links5.Proofs.StatedBoundary.CommonTime
import Canon.Lemmas.Links5.Proofs.StatedBoundary.EndStates
import Canon.Lemmas.Links5.Proofs.StatedBoundary.Heights
import Canon.Lemmas.Links5.Proofs.StatedBoundary.LiftedFrames
import Canon.Lemmas.Links5.Proofs.StatedBoundary.SlotChart
import Canon.Lemmas.Links5.Proofs.StatedBoundary.SlotEnds
import Canon.Lemmas.Links5.Proofs.StatedBoundary.SlotMoves
import Canon.Lemmas.Skein.Wall.StandardStrands

/-!
# Exchanges of states are boundary triples

In the picture of an exchange of states one of the two strands is lifted where they leave the
half-ball, and the bands are pushed off the boundary at their other ends.  In a slot over the chart
of the picture the framed middle lines are then two strands and a turnback.

## Main result

* `Links5.exists_isBoundaryTriple_of_isStateExchange`
-/

open Set Filter Manifold Skein Skein.MarkedBridge
open Canon.Skein (FramedPoint TangleClass IsPositiveHalfPlaneChart arcVelocity endTime scalePoint
  thickeningModel)
open Canon.Skein.Splitting (Slot Outlet)
open Canon.Skein.Bigon (coordSet graphCurve uCurve)
open Skein.KRel (fromEnd heightMap)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Links5

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  {n m n' m' : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}
  {a' : Fin m' → ℝ × ℝ → F × ℝ}

omit [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- Bands with a common end have a common end after a map of the points. -/
theorem IsSameEnd.comp {q : Fin m × Bool} {q' : Fin m' × Bool} (h : IsSameEnd a q a' q')
    (P : F × ℝ → F × ℝ) :
    IsSameEnd (fun j p => P (a j p)) q (fun j p => P (a' j p)) q' :=
  let ⟨v, hv, δ, hδ, h⟩ := h
  ⟨v, hv, δ, hδ, fun τ hτ s hs => congrArg P (h τ hτ s hs)⟩

/-- The framed middle lines of bands after a map `P` of their points which only moves those of the
arcs. -/
theorem coreSupport_comp {P Q : F × ℝ → F × ℝ}
    (h : ∀ i t, ∀ s ∈ Icc (-1 : ℝ) 1, P (Q (c i (t, s))) = Q (c i (t, s))) :
    coreSupport (fun i p => Q (c i p)) (fun j => P ∘ fun p => Q (a j p)) =
      (fun g => transversalFrame fun s => P (Q (g s))) '' transversals c a := by
  have hc : ∀ i, coreFrame (fun p => Q (c i p)) = coreFrame fun p => P (Q (c i p)) :=
    fun i => funext fun t => coreFrame_congr (by
      filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with s hs
      exact (h i t s hs).symm)
  have key : ∀ k t, coreFrame (Sum.elim (fun i p => P (Q (c i p))) (fun j p => P (Q (a j p))) k) t =
      transversalFrame fun s => P (Q (Sum.elim c a k (t, s))) := fun k t => by
    cases k <;> rfl
  ext x
  rw [coreSupport]
  simp only [hc]
  change x ∈ coreSupport (fun i p => P (Q (c i p))) (fun j p => P (Q (a j p))) ↔ _
  rw [mem_coreSupport]
  constructor
  · rintro ⟨k, t, ht, rfl⟩
    exact ⟨_, ⟨k, t, ht, fun _ _ => rfl⟩, (key k t).symm⟩
  · rintro ⟨g, ⟨k, t, ht, hg⟩, rfl⟩
    exact ⟨k, t, ht, (key k t).trans (transversalFrame_eq (g := fun s => P (Q (g s))) (t := 0)
      (b := fun p => P (Q (Sum.elim c a k (t, p.2)))) fun s hs =>
        congrArg (fun y => P (Q y)) (hg hs)).symm⟩

variable [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F}

/-- A curve which leaves the edge of a slot across the coordinate lines is transverse to it. -/
theorem arcVelocity_ne_zero_of_fromEnd (W : Slot o.toOther) {γ : ℝ → F × ℝ} {b : Bool}
    {k δ y : ℝ} {ζ : ℝ → ℝ} (hk : 0 < k) (hδ : 0 < δ) (hζ : Differentiable ℝ ζ)
    (h : ∀ τ ∈ Icc (0 : ℝ) δ, γ (fromEnd b τ) = W.point (k * τ, y, ζ τ)) :
    (arcVelocity γ (endTime b)).1 0 ≠ 0 := by
  obtain ⟨e, he, hd⟩ : ∃ e : ℝ, e ≠ 0 ∧ ∀ t, HasDerivAt (fromEnd b) e t := by
    cases b
    · exact ⟨1, one_ne_zero, fun t => hasDerivAt_id t⟩
    · exact ⟨-1, by norm_num, fun t => (hasDerivAt_id t).const_sub 1⟩
  have h0 : fromEnd b (endTime b) = 0 := by cases b <;> simp [endTime, fromEnd]
  refine arcVelocity_ne_zero_of_slot W (g := fun t => (k * fromEnd b t, y, ζ (fromEnd b t))) ?_
    (((hd _).const_mul k).prodMk ((hasDerivAt_const _ _).prodMk
      ((hζ _).hasDerivAt.comp _ (hd _)))).hasDerivWithinAt
    (fun t ht => mul_nonneg hk.le (KRel.fromEnd_mem_Icc b ht).1) ?_ (mul_ne_zero hk.ne' he)
  · have hn : ∀ᶠ t in 𝓝 (endTime b), fromEnd b t < δ :=
      (hd _).continuousAt.eventually_lt continuousAt_const (by rwa [h0])
    filter_upwards [hn.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t h1 h2
    have := h (fromEnd b t) ⟨(KRel.fromEnd_mem_Icc b h2).1, h1.le⟩
    rwa [KRel.fromEnd_fromEnd] at this
  · simp only [h0, mul_zero]

variable [T2Space F] {ψ : EuclideanHalfSpace 2 → F}
  {T₁ T₂ T₃ : StatedSurfaceTangle (𝓡∂ 2) F}

/-- **Exchanges of states are boundary triples**, at standard heights. -/
theorem exists_isBoundaryTriple_of_isExchangeIn (hψ : IsOrientedHalfDisc o ψ)
    (h : IsExchangeIn ψ slotHeight (-1) 1 T₁ T₂ T₃)
    (hz : ∀ x ∈ T₁.1.1 ∪ T₃.1.1, x.2 ∈ Ioo (1 / 4 : ℝ) (3 / 4)) :
    ∃ α α' β : Canon.Skein.StatedTangle F, Canon.Skein.IsBoundaryTriple o.toOther α α' β ∧
      tangleClassEquiv o (Quot.mk _ T₁) = TangleClass.mk α ∧
      tangleClassEquiv o (Quot.mk _ T₂) = TangleClass.mk α' ∧
      tangleClassEquiv o (Quot.mk _ T₃) = TangleClass.mk β := by
  obtain ⟨κ₀, κ₁, hs₀, -, hd₀, -, h3, h3', hκ₀, hκ₀', hκ₁, hchart⟩ := exists_slotChart hψ
  obtain ⟨n, m, c, a, σ, ju, jl, eu, el, hp, rfl⟩ :=
    KRel.exists_param_standard_strands_speed hψ isHeightChange_slotHeight h.strands
  obtain ⟨n₃, m₃, c₃, a₃, σ₃, hp₃, G, rfl, hG, hG₃, hGK, hend₃, hend⟩ :=
    exists_capTransversals hp h.cap h.outside
  obtain ⟨σ₂, hσ₂⟩ := T₂.exists_labels_of_bands_eq hp.param h.bands
  obtain rfl : T₂ = StatedTangle.ofParam hp.param σ₂ := Subtype.ext (Prod.ext h.bands hσ₂)
  set K := Prod.map ψ slotHeight '' standardHalfBall with hKdef
  have hK : IsCompact K := (TwoPunctures.isCompact_standardHalfDisc.prod isCompact_Icc).image
    (hψ.1.continuous.prodMap isHeightChange_slotHeight.1.continuous)
  have hE₁ := coreEnds_eq_of_addEnds hp hend₃ hend h.states
  have hE₂ := coreEnds_eq_of_addEnds hp hend₃ hend h.states'
  -- the lift
  set W := ribbonSlot hchart with hW
  obtain ⟨φ, hφ, hφW, hφz⟩ := exists_exitLift W
  have hq := hp.param.heightMap hφ
  have hq₃ := hp₃.heightMap hφ
  have hsize : W.size = 3 / 16 := rfl
  have hlift : ∀ y r, ∃ r' ∈ Icc r (r + 1 / 2), φ y (slotHeight r) = slotHeight r' := fun y r => by
    obtain ⟨h1, h2⟩ := hφz y (slotHeight r)
    refine ⟨16 * (φ y (slotHeight r) - 1 / 2), ⟨?_, ?_⟩, ?_⟩
    · simp only [slotHeight] at h1 ⊢
      linarith
    · simp only [slotHeight, hsize] at h2 ⊢
      linarith
    · rw [slotHeight.eq_def (16 * _)]
      ring
  have hφK : ∀ x ∈ Prod.map ψ slotHeight '' (standardHalfDisc ×ˢ Icc (-2) 2),
      heightMap φ x ∈ K := by
    rintro _ ⟨⟨v, r⟩, ⟨hv, hr⟩, rfl⟩
    obtain ⟨r', hr', e⟩ := hlift (ψ v) r
    exact ⟨(v, r'), ⟨hv, by linarith [hr.1, hr'.1], by linarith [hr.2, hr'.2]⟩, Prod.ext rfl e.symm⟩
  have hbd : ∀ {m : ℕ} {n : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ},
      IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a → ∀ j b,
      heightMap φ (a j (endTime b, 0)) = a j (endTime b, 0) := fun hp j b =>
    Prod.ext rfl (hφ.apply_of_mem_boundary _ (hp.2.1 j (endTime b) (by cases b <;> simp [endTime]) 0
      (by norm_num)).1 _)
  have hsub : bandSystemSet (fun i q => heightMap φ (c i q)) (fun j q => heightMap φ (a j q)) ⊆
      K ∪ bandSystemSet (fun i q => heightMap φ (c₃ i q)) (fun j q => heightMap φ (a₃ j q)) := by
    rw [KRel.bandSystemSet_heightMap, KRel.bandSystemSet_heightMap]
    rintro _ ⟨x, hx, rfl⟩
    by_cases hxK : x ∈ K
    · obtain ⟨⟨v, r⟩, ⟨hv, hb⟩, rfl⟩ := h.strands.le ⟨hx, hxK⟩
      refine .inl (hφK _ ⟨(v, r), ⟨hb.1, ?_⟩, rfl⟩)
      have h0 := Real.smoothTransition.nonneg (1 - v.1 0)
      have h1 := Real.smoothTransition.le_one (1 - v.1 0)
      rcases hv with ⟨-, hv⟩ | ⟨-, hv⟩
      · exact ⟨by linarith [(abs_le.1 hv).1], by linarith [(abs_le.1 hv).2]⟩
      · exact ⟨by linarith [(abs_le.1 hv).1], by linarith [(abs_le.1 hv).2]⟩
    · exact .inr ⟨x, (h.outside.le ⟨hx, hxK⟩).1, rfl⟩
  have hendK : ∀ j b, heightMap φ (a₃ j (endTime b, 0)) ∉ K := fun j b => by
    rw [hbd hp₃]
    exact core_end_notMem_halfBall hψ hp₃ h.cap j b
  -- the push
  obtain ⟨T, hT, hT₃, hT0, hTa₃, hTa⟩ := exists_common_isEndTime hq hq₃ hK hsub hendK
  obtain ⟨V, Ψ, -, hCV, hΨ⟩ := exists_isInwardPush_of_isCompact (n := 2)
    ((hq.1.isCompact.union hq₃.1.isCompact).image continuous_fst)
  have hV : ∀ j, ∀ p ∈ bandRect, (heightMap φ (a j p)).1 ∈ V := fun j p hp =>
    hCV ⟨_, .inl (.inr (mem_iUnion.2 ⟨j, p, hp, rfl⟩)), rfl⟩
  have hV₃ : ∀ j, ∀ p ∈ bandRect, (heightMap φ (a₃ j p)).1 ∈ V := fun j p hp =>
    hCV ⟨_, .inr (.inr (mem_iUnion.2 ⟨j, p, hp, rfl⟩)), rfl⟩
  have hz' : ∀ x : F × ℝ, x.2 ∈ Ioo (1 / 4 : ℝ) (3 / 4) → (heightMap φ x).2 ∈ Ioo (0 : ℝ) 1 :=
    fun x hx => by
      obtain ⟨h1, h2⟩ := hφz x.1 x.2
      rw [hsize] at h2
      exact ⟨by linarith [hx.1, KRel.heightMap_snd φ x], by linarith [hx.2, KRel.heightMap_snd φ x]⟩
  have hz₁ : ∀ y ∈ bandSystemSet (fun i q => heightMap φ (c i q)) (fun j q => heightMap φ (a j q)),
      y.2 ∈ Ioo (0 : ℝ) 1 := by
    rw [KRel.bandSystemSet_heightMap]
    rintro _ ⟨x, hx, rfl⟩
    exact hz' x (hz x (.inl hx))
  have hz₃ : ∀ y ∈ bandSystemSet (fun i q => heightMap φ (c₃ i q))
      (fun j q => heightMap φ (a₃ j q)), y.2 ∈ Ioo (0 : ℝ) 1 := by
    rw [KRel.bandSystemSet_heightMap]
    rintro _ ⟨x, hx, rfl⟩
    exact hz' x (hz x (.inr hx))
  have ht : ∀ j b, alongVel (fun p => T (heightMap φ (a j p))) (endTime b, 0) ≠ 0 ∨
      (arcVelocity (fun t => heightMap φ (a j (t, 0))) (endTime b)).1 0 ≠ 0 := by
    have key : ∀ {j b y} {ζ : ℝ → ℝ}, y ∈ Icc (-1 / 2 : ℝ) (1 / 2) → Differentiable ℝ ζ →
        (∀ τ ∈ Icc (0 : ℝ) (1 / 64), a j (fromEnd b τ, 0) =
          (ψ (halfPlanePt (20 * τ) (4 * y)), slotHeight (ζ τ))) →
        (arcVelocity (fun t => heightMap φ (a j (t, 0))) (endTime b)).1 0 ≠ 0 :=
      fun {j b y ζ} hy hζ h => arcVelocity_ne_zero_of_fromEnd W (k := 20 / 384) (δ := 1 / 64)
        (y := y) (ζ := fun τ => 1 / 3 + ζ τ / 3) (by norm_num) (by norm_num) (by fun_prop)
        fun τ hτ => by
          have h0 : 0 ≤ 20 / 384 * τ := mul_nonneg (by norm_num) hτ.1
          have e : (ψ (halfPlanePt (20 * τ) (4 * y)), slotHeight (ζ τ)) =
              W.point (20 / 384 * τ, y, 1 / 3 + ζ τ / 3) := by
            rw [point_ribbonSlot hchart h0, hκ₀ _ ⟨h0, by linarith [hτ.2]⟩, hκ₁ y hy]
            congr 2 <;> ring_nf
          rw [h τ hτ, e, hφW _ h0, exitLift_eq_zero (.inl (by linarith [hτ.2])), add_zero]
    intro j b
    by_cases hu : (j, b) = (ju, eu)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hu
      refine .inr (key (y := -1 / 4) (ζ := fun τ => Real.smoothTransition (1 - 20 * τ))
        (by norm_num) ?_ fun τ hτ => ?_)
      · exact (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) |>.comp
          (by fun_prop)
      · rw [hp.upper τ ⟨hτ.1, by linarith [hτ.2]⟩ 0 (by norm_num), KRel.upperStrand_apply]
        norm_num
    by_cases hl : (j, b) = (jl, el)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hl
      refine .inr (key (y := 1 / 4) (ζ := fun _ => 0) (by norm_num) (by fun_prop) fun τ hτ => ?_)
      rw [hp.lower τ ⟨hτ.1, by linarith [hτ.2]⟩ 0 (by norm_num), KRel.lowerStrand_apply]
      norm_num
    · obtain ⟨q₃, hq₃⟩ := hend (j, b) hu hl
      exact .inl (hTa (j, b) q₃ (hq₃.comp (heightMap φ)))
  obtain ⟨k₁, hk₁, H₁⟩ := hT.exists_pushed_coreTangle o hq hz₁ hΨ hV ht σ
  obtain ⟨k₂, hk₂, H₂⟩ := hT.exists_pushed_coreTangle o hq hz₁ hΨ hV ht σ₂
  obtain ⟨k₃, hk₃, H₃⟩ := hT₃.exists_pushed_coreTangle o hq₃ hz₃ hΨ hV₃
    (fun j b => .inl (hTa₃ j b)) σ₃
  obtain ⟨k₄, hk₄, H₄⟩ := exists_pos_forall_pushPoint_notMem hT.smooth.continuous hΨ
    hq.1.isCompact hK.isClosed hT0
  obtain ⟨ε, hε, e₁, e₂, e₃, e₄⟩ : ∃ ε > 0, ε ≤ k₁ ∧ ε ≤ k₂ ∧ ε ≤ k₃ ∧ ε ≤ k₄ :=
    ⟨min (min k₁ k₂) (min k₃ k₄), by positivity, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨α, hα, hαs, hαe⟩ := H₁ ε hε e₁
  obtain ⟨α', hα', hαs', hαe'⟩ := H₂ ε hε e₂
  obtain ⟨β, hβ, hβs, hβe⟩ := H₃ ε hε e₃
  -- the framed points
  have hmono : StrictMono κ₀ := strictMono_of_deriv_pos hd₀
  have h00 : κ₀ 0 = 0 := (hκ₀ 0 (by norm_num)).trans (mul_zero _)
  have h01 : κ₀ 1 = 19 / 8 := (hκ₀' 1 (by norm_num)).trans (by norm_num)
  have h03 : (0 : ℝ) < 3 := by norm_num
  have hfix : ∀ y ∈ K, pushPoint Ψ T ε y = y := fun y hy =>
    pushPoint_of_eq_zero hΨ ε (by rw [hT0.self_of_nhdsSet _ hy, mul_zero])
  set Fr : (ℝ → F × ℝ) → FramedPoint F := fun g =>
    scalePoint 3 (transversalFrame fun s => pushPoint Ψ T ε (heightMap φ (g s))) with hFr
  have hin : ∀ g ∈ strandTransversals ψ slotHeight ∪ capTransversals ψ slotHeight,
      ∀ s ∈ Icc (-1 : ℝ) 1, heightMap φ (g s) ∈ K := by
    have hm : ∀ {x y r s : ℝ}, x ∈ Icc (0 : ℝ) 3 → |y| ≤ 3 → r ∈ Icc (0 : ℝ) 1 →
        s ∈ Icc (-1 : ℝ) 1 → heightMap φ (ψ (halfPlanePt x y), slotHeight (r + s / 4)) ∈ K :=
      fun {x y r s} hx hy hr hs => hφK _ ⟨(halfPlanePt x y, r + s / 4), ⟨Fin.forall_fin_two.2 ⟨by
        rw [halfPlanePt_val_zero, max_eq_left hx.1, abs_of_nonneg hx.1]
        exact hx.2, by rwa [halfPlanePt_val_one]⟩, by linarith [hr.1, hs.1], by
          linarith [hr.2, hs.2]⟩, rfl⟩
    rintro g (⟨x, hx, hg | hg⟩ | ⟨q, hq, hg⟩) s hs
    · rw [hg hs]
      dsimp only
      rw [KRel.upperStrand_apply]
      exact hm ⟨hx.1, by linarith [hx.2]⟩ (by norm_num) ⟨Real.smoothTransition.nonneg _,
        Real.smoothTransition.le_one _⟩ hs
    · rw [hg hs]
      dsimp only
      rw [KRel.lowerStrand_apply, ← zero_add (s / 4)]
      exact hm ⟨hx.1, by linarith [hx.2]⟩ (by norm_num) (by norm_num) hs
    · rw [hg hs]
      dsimp only
      rw [KRel.capRibbon_apply, ← zero_add (s / 4)]
      refine hm ⟨by positivity, by linarith⟩ ?_ (by norm_num) hs
      have : |capCoord q| ≤ 1 := by
        rw [← sq_le_one_iff_abs_le_one, capCoord_sq]
        exact capProfile_le_one _
      linarith
  have hFrK : ∀ g ∈ strandTransversals ψ slotHeight ∪ capTransversals ψ slotHeight,
      Fr g = scalePoint 3 (transversalFrame fun s => heightMap φ (g s)) := fun g hg =>
    congrArg (scalePoint 3) (coreFrame_congr (by
      filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with s hs
      exact hfix _ (hin g hg s hs)))
  have hs₁ : ∀ {α : Canon.Skein.StatedTangle F}, α.support = coreSupport
      (fun i q => heightMap φ (c i q)) (fun j => pushPoint Ψ T ε ∘ fun q => heightMap φ (a j q)) →
      (α.scale h03).support = Fr '' G ∪ W.frame '' coordSet (fun i : Fin 0 => i.elim0)
        fun i => graphCurve (![fun _ => -(1 / 4), fun _ => 1 / 4] i) (strandHeight κ₀ i) :=
    fun {α} hα => by
      rw [α.support_scale, hα, coreSupport_comp fun i t s hs => pushPoint_of_eq_zero hΨ ε (by
        rw [hT.closed _ ⟨i, t, s, abs_le.2 hs, rfl⟩, mul_zero]), image_image, hG, image_union,
        ← image_strandTransversals_lift hchart hφW hmono hs₀.continuous h00 h01 hκ₁]
      congr 1
      exact image_congr fun g hg => hFrK g (.inl hg)
  have hs₃ : (β.scale h03).support = Fr '' G ∪ W.frame '' coordSet (fun i : Fin 0 => i.elim0)
      fun _ : Fin 1 => uCurve (fun s => (1 + 255 * s ^ 2) / 256)
        (fun s => capCoord (√(7 / 8) * s) / 4) capHeight := by
    rw [β.support_scale, hβs, coreSupport_comp fun i t s hs => pushPoint_of_eq_zero hΨ ε (by
      rw [hT₃.closed _ ⟨i, t, s, abs_le.2 hs, rfl⟩, mul_zero]), image_image, hG₃, image_union,
      ← image_capTransversals_lift hchart hφW hκ₀' hκ₁]
    congr 1
    exact image_congr fun g hg => hFrK g (.inr hg)
  -- the outlet
  have hdisc : ∀ x y, halfPlanePt (κ₀ x) (κ₁ y) ∈ standardHalfDisc := fun x y =>
    Fin.forall_fin_two.2 ⟨by
      rw [halfPlanePt_val_zero, abs_of_nonneg (le_max_right _ _)]
      exact max_le (h3 x).le h03.le, (h3' y).le⟩
  have hinner : W.inner ⊆ K := by
    rintro _ ⟨⟨x, y, z⟩, ⟨hx, hz⟩, rfl⟩
    rw [point_ribbonSlot hchart hx.1]
    exact ⟨(halfPlanePt (κ₀ x) (κ₁ y), 1 / 2 + 3 * (z - 1 / 2)), ⟨hdisc x y,
      by linarith [hz.1], by linarith [hz.2]⟩, rfl⟩
  have hoff : ∀ g ∈ G, (Fr g).proj ∉ W.inner := fun g hg hin' => by
    change pushPoint Ψ T ε (heightMap φ (g 0)) ∈ W.inner at hin'
    have hgm : heightMap φ (g 0) ∈
        bandSystemSet (fun i q => heightMap φ (c i q)) (fun j q => heightMap φ (a j q)) := by
      obtain ⟨k, t, ht', hgt⟩ := hG.ge (.inl hg)
      rw [hgt (show (0 : ℝ) ∈ Icc (-1) 1 by norm_num), KRel.bandSystemSet_heightMap]
      refine ⟨_, ?_, rfl⟩
      rcases k with i | j
      · exact .inl ⟨i, t, 0, by norm_num, rfl⟩
      · exact core_mem_bandSystemSet_arc j ht'
    by_cases hy : heightMap φ (g 0) ∈ K
    · rw [hfix _ hy] at hin'
      obtain ⟨⟨x, y, z⟩, ⟨hx, hz⟩, e⟩ := hin'
      rw [point_ribbonSlot hchart hx.1] at e
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      change slotHeight (1 / 2 + 3 * (z - 1 / 2)) = φ (g 0).1 (g 0).2 at e2
      obtain ⟨h1, h2⟩ := hφz (g 0).1 (g 0).2
      rw [← e2, slotHeight, hsize] at h2
      rw [← e2, slotHeight] at h1
      refine hGK g hg ⟨(halfPlanePt (κ₀ x) (κ₁ y), 16 * ((g 0).2 - 1 / 2)),
        ⟨⟨hdisc x y, by linarith [hz.1], by linarith [hz.2]⟩, ?_⟩, Prod.ext e1 ?_⟩
      · rw [halfPlanePt_val_zero]
        exact max_lt (h01 ▸ hmono hx.2) (by norm_num)
      · simp only [Prod.map, slotHeight]
        ring
    · exact H₄ ε (by rwa [abs_of_pos hε]) _ hgm hy (hinner hin')
  have hβe' : (β.scale h03).statedEnds = coreEnds a₃ fun q => σ₃ q.1 q.2 := by
    rw [β.statedEnds_scale, hβe]
    exact congrArg range (funext fun q => Prod.ext (hbd hp₃ q.1 q.2) rfl)
  let O : Outlet o.toOther :=
    { toSlot := W
      rest := Fr '' G
      restEnds := coreEnds a₃ fun q => σ₃ q.1 q.2
      avoids := fun k ⟨g, hg, hk⟩ => hk ▸ hoff g hg
      avoids_ends := by
        rintro _ ⟨q, rfl⟩ he
        exact core_end_notMem_halfBall hψ hp₃ h.cap q.1 q.2 (hinner he)
      gap := by
        have h0 : W.surf 0 0 = ψ 0 := by
          have e := congrArg Prod.fst (point_ribbonSlot hchart le_rfl 0 0)
          rw [h00, hκ₁ 0 (by norm_num), mul_zero] at e
          refine e.trans (congrArg ψ (PuncturedHalfPlane.ext_val ?_ ?_))
          · rw [halfPlanePt_val_zero, max_self]
            rfl
          · rw [halfPlanePt_val_one]
            rfl
        have e : W.size / 4 = 3 / 64 := by norm_num [hsize]
        rw [h0, e]
        refine fun k hk => isHeightGap_of_noEndBetween h.gap (α := β.scale h03) (fun e he => ?_) k
          (hs₃ ▸ .inl hk)
        rw [hβe'] at he
        obtain ⟨q, rfl⟩ := he
        exact core_mem_bandSystemSet_arc q.1 (Canon.Skein.endTime_mem q.2) }
  have hβf : ∀ ν₀ μ₀, O.IsFilled (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 =>
      uCurve (fun s => (1 + 255 * s ^ 2) / 256) (fun s => capCoord (√(7 / 8) * s) / 4) capHeight)
      ν₀ μ₀ (β.scale h03) := fun ν₀ μ₀ => by
    refine ⟨hs₃, ?_⟩
    rw [hβe', Canon.Skein.Splitting.edgeEnds_eq_empty fun i b => ?_, image_empty, union_empty]
    cases b <;> norm_num [uCurve, endTime]
  have hu0 := strandHeight_zero h00
  have hαf : ∀ {μ ν : ℤˣ} {α : Canon.Skein.StatedTangle F} {τ : Fin m → Bool → ℤˣ}, α.support =
      coreSupport (fun i q => heightMap φ (c i q))
        (fun j => pushPoint Ψ T ε ∘ fun q => heightMap φ (a j q)) →
      α.statedEnds = coreEnds (fun j q => heightMap φ (a j q)) (fun q => τ q.1 q.2) →
      coreEnds a (fun q => τ q.1 q.2) = coreEnds a₃ (fun q => σ₃ q.1 q.2) ∪
        {((ψ (halfPlanePt 0 (-1)), slotHeight 1), μ), ((ψ (halfPlanePt 0 1), slotHeight 0), ν)} →
      O.IsFilled (fun i : Fin 0 => i.elim0)
        (fun i => graphCurve (![fun _ => -(1 / 4), fun _ => 1 / 4] i) (strandHeight κ₀ i))
        ![μ, ν] ![1, 1] (α.scale h03) := fun {μ ν α τ} h1 h2 h3 => by
    refine ⟨hs₁ h1, ?_⟩
    have e : coreEnds (fun j q => heightMap φ (a j q)) (fun q => τ q.1 q.2) =
        coreEnds a fun q => τ q.1 q.2 :=
      congrArg range (funext fun q => Prod.ext (hbd hp.param q.1 q.2) rfl)
    rw [α.statedEnds_scale, h2, e, h3]
    congr 1
    have hpt : ∀ y r z : ℝ, y ∈ Icc (-1 / 2 : ℝ) (1 / 2) → z = 1 / 3 + r / 3 →
        O.point (0, y, z) = (ψ (halfPlanePt 0 (4 * y)), slotHeight r) := fun y r z hy hz => by
      rw [hz, show O.point (0, y, _) = W.point (0, y, _) from rfl, point_ribbonSlot hchart le_rfl,
        h00, hκ₁ y hy]
      congr 2
      ring
    have p0 : O.point (0, -(1 / 4), strandHeight κ₀ 0 0) =
        (ψ (halfPlanePt 0 (-1)), slotHeight 1) := by
      rw [hpt _ 1 _ (by norm_num) (hu0.trans (by norm_num))]
      norm_num
    have p1 : O.point (0, 1 / 4, strandHeight κ₀ 1 0) = (ψ (halfPlanePt 0 1), slotHeight 0) := by
      rw [hpt _ 0 _ (by norm_num) (by rw [zero_div, add_zero]; rfl)]
      norm_num
    ext x
    rw [mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨_, Canon.Skein.Splitting.mem_edgeEnds 0 false rfl, Prod.ext p0 rfl⟩
      · exact ⟨_, Canon.Skein.Splitting.mem_edgeEnds 1 false rfl, Prod.ext p1 rfl⟩
    · rintro ⟨_, hq, rfl⟩
      obtain ⟨i, b, rfl, h0⟩ := Canon.Skein.Splitting.exists_of_mem_edgeEnds hq
      cases b
      · fin_cases i
        · exact .inl (Prod.ext p0 rfl)
        · exact .inr (Prod.ext p1 rfl)
      · exact absurd h0 (by norm_num [graphCurve, endTime])
  have hstart : strandHeight κ₀ 1 0 < strandHeight κ₀ 0 0 := by
    rw [hu0]
    show (1 / 3 : ℝ) < 2 / 3
    norm_num
  have hexit : ∀ i, ∀ t, 7 / 8 ≤ t → strandHeight κ₀ i t = ![1 / 2, 1 / 3] i := fun i t ht =>
    strandHeight_of_le ht (le_trans (by rw [hκ₀' (7 / 8) (by norm_num)]; norm_num)
      (hmono.monotone ht)) i
  obtain ⟨α₁, α₂, β₁, h1, i1, i2, i3⟩ := exists_isBoundaryTriple_of_isFilled (by norm_num)
    (by norm_num) (by norm_num) (isGraphPair_strandHeight hs₀ h00 (by rw [h01]; norm_num))
    hstart hexit isUShape_cap (fun _ _ h => cap_eq_far h)
    (hαf hαs hαe hE₁) (hαf hαs' hαe' hE₂) (hβf ![1] ![1])
  have step : ∀ {T : StatedSurfaceTangle (𝓡∂ 2) F} {α α₁ : Canon.Skein.StatedTangle F},
      tangleClassEquiv o (Quot.mk _ T) = TangleClass.mk α → (α.scale h03).IsIsotopic α₁ →
      tangleClassEquiv o (Quot.mk _ T) = TangleClass.mk α₁ := fun e i =>
    e.trans (Quotient.sound ((Canon.Skein.StatedTangle.isIsotopic_scale _ h03).trans _ _ _ i))
  refine ⟨α₁, α₂, β₁, h1, ?_, ?_, ?_⟩
  · rw [← step hα i1]
    exact congrArg _ (Quot.sound (isotopicB_heightMap hp.param hφ σ))
  · rw [← step hα' i2]
    exact congrArg _ (Quot.sound (isotopicB_heightMap hp.param hφ σ₂))
  · rw [← step hβ i3]
    exact congrArg _ (Quot.sound (isotopicB_heightMap hp₃ hφ σ₃))

/-- **Exchanges of states are boundary triples** of the framed middle lines. -/
theorem exists_isBoundaryTriple_of_isStateExchange (o : Manifold.Orientation (𝓡∂ 2) F)
    (h : StatedTangle.IsStateExchange o (-1) 1 T₁ T₂ T₃) :
    ∃ α α' β : Canon.Skein.StatedTangle F, Canon.Skein.IsBoundaryTriple o.toOther α α' β ∧
      tangleClassEquiv o (Quot.mk _ T₁) = TangleClass.mk α ∧
      tangleClassEquiv o (Quot.mk _ T₂) = TangleClass.mk α' ∧
      tangleClassEquiv o (Quot.mk _ T₃) = TangleClass.mk β := by
  obtain ⟨ψ, U₁, U₂, U₃, hψ, hU, i₁, i₂, i₃, hz⟩ := exists_isExchangeIn_slotHeight h
  obtain ⟨α, α', β, hc, e₁, e₂, e₃⟩ := exists_isBoundaryTriple_of_isExchangeIn hψ hU hz
  exact ⟨α, α', β, hc, (congrArg _ (Quot.sound i₁)).trans e₁,
    (congrArg _ (Quot.sound i₂)).trans e₂, (congrArg _ (Quot.sound i₃)).trans e₃⟩

end Links5
