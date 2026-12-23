/-
The union with a trivial arc is a cap extension.
-/
import Canon.Lemmas.Links5.Proofs.StatedBoundary.Heights
import Canon.Lemmas.Links5.Proofs.StatedBoundary.SlotChart
import Canon.Lemmas.Links5.Proofs.StatedBoundary.SlotEnds
import Canon.Lemmas.Links5.Proofs.StatedBoundary.SlotMoves
import Canon.Lemmas.Skein.StackAbove
import Canon.Lemmas.Skein.TwoPunctures
import Canon.Bridge.Proofs.Skein.Marked.LoopAxis

/-!
# The union with a trivial arc is a cap extension

## Main result

* `Links5.exists_isCapExtension_of_isTrivialArcUnion`: the framed middle lines of bands with a
  trivial arc are those of the bands with a small arc at the boundary.
-/

open Set Filter Manifold Skein Skein.MarkedBridge
open Canon.Skein (FramedPoint TangleClass IsPositiveHalfPlaneChart arcVelocity endTime
  thickeningModel)
open Canon.Skein.Splitting (Slot Outlet)
open Canon.Skein.Bigon (uCurve IsCap IsUShape coordSet)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Links5

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F} {μ ν : ℤˣ}
  {ψ : EuclideanHalfSpace 2 → F} {f : ℝ → ℝ} {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ}
  {a : Fin m → ℝ × ℝ → F × ℝ}

/-- The union with a trivial arc, as a parametrised tangle. -/
theorem exists_isTangleParam_snoc_returnBand
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a) (σ : Fin m → Bool → ℤˣ)
    (hψ : IsOrientedHalfDisc o ψ) (hf : IsHeightChange f)
    {T' : StatedSurfaceTangle (𝓡∂ 2) F} (hT : IsArcUnionIn ψ f μ ν (StatedTangle.ofParam h σ) T') :
    ∃ h' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c (Fin.snoc a (returnBand ψ f)),
      T' = StatedTangle.ofParam h' (Fin.snoc σ fun b => cond b ν μ) := by
  obtain ⟨hdisj, -, hB, he⟩ := hT
  rw [StatedTangle.ofParam_val] at hdisj hB he
  simp only at hdisj hB he
  have hsub : Prod.map ψ f '' returnArc ⊆ Prod.map ψ f '' standardHalfBall :=
    image_mono returnArc_subset_standardHalfBall
  have hc0 : (Fin.append c fun i : Fin 0 => (i.elim0 : ℝ × ℝ → F × ℝ)) = c := by
    rw [Fin.append_right_nil c _ rfl]
    rfl
  have ha1 : (Fin.append a fun _ : Fin 1 => returnBand ψ f) = Fin.snoc a (returnBand ψ f) :=
    Fin.append_right_eq_snoc a _
  have hσ1 : (Fin.append σ fun _ : Fin 1 => fun b : Bool => bif b then ν else μ) =
      Fin.snoc σ fun b => cond b ν μ := Fin.append_right_eq_snoc σ _
  have happ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F)
      (Fin.append c fun i : Fin 0 => (i.elim0 : ℝ × ℝ → F × ℝ))
      (Fin.append a fun _ : Fin 1 => returnBand ψ f) := by
    refine TangleStack.isTangleParam_append_of_ends h (isTangleParam_returnBand hψ hf) ?_ ?_
    · rw [bandSystemSet_returnBand]
      exact (hdisj.mono_left hsub).symm
    · rw [bandSystemSet_returnBand]
      intro p hp q hq hpb hqb hpq hheight
      obtain ⟨n', m', c', a', σ', hp', hTB, -⟩ := T'.2
      have hpT : p ∈ bandSystemSet c' a' := by
        rw [← hTB, hB]
        exact Or.inl hp
      have hqT : q ∈ bandSystemSet c' a' := by
        rw [← hTB, hB]
        exact Or.inr hq
      have hpq' : p = q := hp'.2.2.2 p hpT q hqT hpb hqb hpq hheight
      exact disjoint_left.1 hdisj (hsub hq) (hpq' ▸ hp)
  have hset : bandSystemSet (Fin.append c fun i : Fin 0 => (i.elim0 : ℝ × ℝ → F × ℝ))
      (Fin.append a fun _ : Fin 1 => returnBand ψ f) =
      bandSystemSet c a ∪ Prod.map ψ f '' returnArc := by
    rw [TangleStack.bandSystemSet_append, bandSystemSet_returnBand]
  have hends : ∀ l : ℤˣ, bandEnds (Fin.append a fun _ : Fin 1 => returnBand ψ f)
      (Fin.append σ fun _ : Fin 1 => fun b : Bool => bif b then ν else μ) l =
      addEnds (bandEnds a σ) (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) μ ν l := by
    intro l
    rw [TangleStack.bandEnds_append, bandEnds_returnBand]
    simp only [addEnds, empty_union, union_assoc]
  rw [hc0, ha1] at happ hset
  rw [ha1, hσ1] at hends
  refine ⟨happ, Subtype.ext ?_⟩
  rw [StatedTangle.ofParam_val]
  exact Prod.ext (hB.trans hset.symm) (he.trans (funext fun l => (hends l).symm))

/-- The arc of the standard picture in the coordinates of the slot. -/
theorem isCap_parabola : IsCap (fun s => (1 - s ^ 2) / 1536) (fun s => s / 4)
    fun s => 1 / 2 - s / 6 := by
  have h1 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => (1 - s ^ 2) / 1536) (-(s / 768)) s := fun s =>
    (((hasDerivAt_pow 2 s).const_sub 1).div_const 1536).congr_deriv (by norm_num; ring)
  have h2 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => s / 4) (1 / 4) s := fun s =>
    (hasDerivAt_id s).div_const 4
  refine ⟨⟨⟨by fun_prop, by fun_prop, by fun_prop⟩, by norm_num, fun s hs => ?_, fun s hs => ?_,
    fun s _ => ?_, fun s _ => ?_, fun s _ hs => ?_⟩, fun s hs => ?_, by norm_num⟩
  · have : s ^ 2 < 1 := by nlinarith [hs.1, hs.2]
    exact ⟨by linarith, by nlinarith [sq_nonneg s]⟩
  · exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  · rw [(h2 s).deriv]
    norm_num
  · rw [(h2 s).deriv]
    norm_num
  · rw [(h1 s).deriv]
    have : s ≠ 0 := by rintro rfl; norm_num at hs
    nlinarith [mul_self_pos.2 this]
  · exact ⟨by nlinarith [sq_nonneg s], by linarith [hs.2], by linarith [hs.1]⟩

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The framed cores of a tangle with one more arc. -/
theorem coreSupport_snoc (r : ℝ × ℝ → F × ℝ) : coreSupport c (Fin.snoc a r) =
    coreSupport c a ∪ coreFrame r '' Icc 0 1 := by
  have h : (⋃ j, coreFrame ((Fin.snoc a r : Fin (m + 1) → ℝ × ℝ → F × ℝ) j) '' Icc 0 1) =
      (⋃ j, coreFrame (a j) '' Icc 0 1) ∪ coreFrame r '' Icc 0 1 := by
    ext x
    rw [mem_iUnion, Fin.exists_iff_castSucc, Fin.snoc_last, mem_union, mem_iUnion, or_comm]
    simp only [Fin.snoc_castSucc]
  rw [coreSupport, coreSupport, h, union_assoc]

omit [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- The ends of the cores of a tangle with one more arc. -/
theorem coreEnds_snoc (r : ℝ × ℝ → F × ℝ) (σ : Fin m → Bool → ℤˣ) (τ : Bool → ℤˣ) :
    coreEnds (Fin.snoc a r) (fun q => (Fin.snoc σ τ : Fin (m + 1) → Bool → ℤˣ) q.1 q.2) =
      coreEnds a (fun q => σ q.1 q.2) ∪ {(r (0, 0), τ false), (r (1, 0), τ true)} := by
  ext x
  rw [coreEnds, mem_range, Prod.exists, Fin.exists_iff_castSucc]
  simp only [Fin.snoc_last, Fin.snoc_castSucc, Bool.exists_bool, endTime, cond_false, cond_true]
  rw [mem_union, or_comm]
  refine or_congr ?_ ?_
  · rw [coreEnds, mem_range, Prod.exists]
    simp only [Bool.exists_bool, endTime, cond_false, cond_true]
  · rw [mem_insert_iff, mem_singleton_iff, eq_comm (a := x), eq_comm (a := x)]

variable {κ₀ κ₁ : ℝ → ℝ}

/-- The framed points of the standard arc are those of the parabola in the slot. -/
theorem frame_parabola (hκ₀ : ∀ x ∈ Icc (0 : ℝ) (1 / 1024), κ₀ x = 384 * x)
    (hκ₁ : ∀ y ∈ Icc (-1 / 2 : ℝ) (1 / 2), κ₁ y = 4 * y)
    (h : IsPositiveHalfPlaneChart o.toOther
      fun p => ψ (halfPlanePt (κ₀ (p.1 0)) (κ₁ (p.1 1)))) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (ribbonSlot h).frame ((uCurve (fun s => (1 - s ^ 2) / 1536) (fun s => s / 4)
      fun s => 1 / 2 - s / 6).coord t) =
      Canon.Skein.scalePoint 3 (coreFrame (returnBand ψ slotHeight) t) := by
  have h0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.2 ht.2)
  have h2 : t * (1 - t) / 384 ∈ Icc (0 : ℝ) (1 / 1024) :=
    ⟨by positivity, by nlinarith [sq_nonneg (2 * t - 1)]⟩
  have e : (uCurve (fun s => (1 - s ^ 2) / 1536) (fun s => s / 4) fun s => 1 / 2 - s / 6).coord t =
      (t * (1 - t) / 384, (2 * t - 1) / 4, 1 / 2 - (2 * t - 1) / 6) :=
    Prod.ext (by simp only [Canon.Skein.Bigon.StripCurve.coord, uCurve]; ring) rfl
  rw [e, frame_ribbonSlot h h2.1, coreFrame_returnBand ht, hκ₀ _ h2,
    hκ₁ _ ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  congr 2 <;> ring

variable [T2Space F]

/-- **The union with a trivial arc is a cap extension**, at standard heights. -/
theorem exists_isCapExtension_of_isArcUnionIn (hψ : IsOrientedHalfDisc o ψ)
    {T T' : StatedSurfaceTangle (𝓡∂ 2) F} (h : IsArcUnionIn ψ slotHeight μ ν T T')
    (hz : ∀ x ∈ T'.1.1, x.2 ∈ Ioo (1 / 4 : ℝ) (3 / 4)) :
    ∃ β α : Canon.Skein.StatedTangle F, Canon.Skein.IsCapExtension o.toOther μ ν β α ∧
      tangleClassEquiv o (Quot.mk _ T) = TangleClass.mk β ∧
      tangleClassEquiv o (Quot.mk _ T') = TangleClass.mk α := by
  obtain ⟨κ₀, κ₁, -, -, -, -, h3, h3', hκ₀, -, hκ₁, hchart⟩ := exists_slotChart hψ
  obtain ⟨n, m, c, a, σ, hp, hB, he⟩ := T.2
  obtain rfl : T = StatedTangle.ofParam hp σ := Subtype.ext (Prod.ext hB he)
  obtain ⟨hp', rfl⟩ := exists_isTangleParam_snoc_returnBand hp σ hψ isHeightChange_slotHeight h
  set r := returnBand ψ slotHeight with hr
  set K := Prod.map ψ slotHeight '' standardHalfBall with hKdef
  have hK : IsCompact K := (TwoPunctures.isCompact_standardHalfDisc.prod isCompact_Icc).image
    (hψ.1.continuous.prodMap isHeightChange_slotHeight.1.continuous)
  have hdisj : Disjoint K (bandSystemSet c a) := h.disjoint
  have hlast : (Fin.snoc a r : Fin (m + 1) → ℝ × ℝ → F × ℝ) (Fin.last m) = r := Fin.snoc_last _ _
  have hcast : ∀ j : Fin m, (Fin.snoc a r : Fin (m + 1) → ℝ × ℝ → F × ℝ) j.castSucc = a j :=
    fun j => Fin.snoc_castSucc _ _ _
  have hframe := fun t ht => frame_parabola hκ₀ hκ₁ hchart (t := t) ht
  have hrK : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1, r (t, s) ∈ K := fun t ht s hs =>
    image_mono returnArc_subset_standardHalfBall (by
      rw [← image_returnBand]
      exact ⟨(t, s), ⟨ht, hs⟩, rfl⟩)
  obtain ⟨T₀, hT, hT0, hTne⟩ := exists_isEndTime hp' hK.isClosed
  have hTa : IsEndTime c a T₀ := ⟨hT.smooth, hT.closed,
    fun j p hp => hcast j ▸ hT.nonneg j.castSucc p hp,
    fun j p hp hp1 => hcast j ▸ hT.ends j.castSucc p hp hp1⟩
  have hmem : ∀ j : Fin m, ∀ t ∈ Icc (0 : ℝ) 1, a j (t, 0) ∈ bandSystemSet c a := fun j t ht =>
    core_mem_bandSystemSet_arc j ht
  -- the push
  obtain ⟨V, Ψ, -, hCV, hΨ⟩ := exists_isInwardPush_of_isCompact (n := 2)
    (hp'.1.isCompact.image continuous_fst)
  have hV' : ∀ j, ∀ p ∈ bandRect, ((Fin.snoc a r : Fin (m + 1) → ℝ × ℝ → F × ℝ) j p).1 ∈ V :=
    fun j p hp => hCV ⟨_, .inr (mem_iUnion.2 ⟨j, p, hp, rfl⟩), rfl⟩
  have hV : ∀ j, ∀ p ∈ bandRect, (a j p).1 ∈ V := fun j p hp => hcast j ▸ hV' j.castSucc p hp
  have hz' : ∀ y ∈ bandSystemSet c (Fin.snoc a r), y.2 ∈ Ioo (0 : ℝ) 1 := fun y hy =>
    Ioo_subset_Ioo (by norm_num) (by norm_num) (hz y hy)
  have hz₀ : ∀ y ∈ bandSystemSet c a, y.2 ∈ Ioo (0 : ℝ) 1 := fun y hy => hz' y (by
    rcases hy with hy | hy
    · exact .inl hy
    · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hy
      exact .inr (mem_iUnion.2 ⟨j.castSucc, p, hp, by rw [hcast]⟩))
  have hta : ∀ j b, alongVel (fun p => T₀ (a j p)) (endTime b, 0) ≠ 0 ∨
      (arcVelocity (fun t => a j (t, 0)) (endTime b)).1 0 ≠ 0 := fun j b => .inl (by
    have := hTne j.castSucc b
    rw [hcast] at this
    exact this fun hK' => disjoint_left.1 hdisj hK' (hmem j _ (Canon.Skein.endTime_mem b)))
  have htr : ∀ b, (arcVelocity (fun t => r (t, 0)) (endTime b)).1 0 ≠ 0 := fun b => by
    have hd : HasDerivAt (fun t : ℝ => (uCurve (fun s => (1 - s ^ 2) / 1536) (fun s => s / 4)
        fun s => 1 / 2 - s / 6).coord t)
        (-((2 * endTime b - 1) / 384), 1 / 2, -(1 / 3)) (endTime b) := by
      have h1 : HasDerivAt (fun t : ℝ => 2 * t - 1) 2 (endTime b) := by
        simpa using ((hasDerivAt_id (endTime b)).const_mul 2).sub_const 1
      refine ((((h1.pow 2).const_sub 1).div_const 1536).congr_deriv ?_).prodMk
        (((h1.div_const 4).congr_deriv ?_).prodMk
          (((h1.div_const 6).const_sub (1 / 2)).congr_deriv ?_))
      · norm_num
        ring
      · norm_num
      · norm_num
    refine arcVelocity_ne_zero_of_slot (ribbonSlot hchart) ?_ hd.hasDerivWithinAt (fun t ht => ?_)
      ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (congrArg (fun x : FramedPoint F => x.proj) (hframe t ht)).symm
    · exact div_nonneg (by nlinarith [ht.1, ht.2]) (by norm_num)
    · cases b <;> norm_num [Canon.Skein.Bigon.StripCurve.coord, uCurve, endTime]
    · cases b <;> norm_num [endTime]
  have hta' : ∀ j b, alongVel (fun p => T₀ ((Fin.snoc a r : Fin (m + 1) → ℝ × ℝ → F × ℝ) j p))
      (endTime b, 0) ≠ 0 ∨
      (arcVelocity (fun t => (Fin.snoc a r : Fin (m + 1) → ℝ × ℝ → F × ℝ) j (t, 0))
        (endTime b)).1 0 ≠ 0 := fun j b => by
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [hlast]
      exact .inr (htr b)
    · rw [hcast]
      exact hta j b
  obtain ⟨k₁, hk₁, H₁⟩ := hT.exists_pushed_coreTangle o hp' hz' hΨ hV' hta'
    (Fin.snoc σ fun b => cond b ν μ)
  obtain ⟨k₂, hk₂, H₂⟩ := hTa.exists_pushed_coreTangle o hp hz₀ hΨ hV hta σ
  obtain ⟨k₃, hk₃, H₃⟩ := exists_pos_forall_pushPoint_notMem hT.smooth.continuous hΨ
    hp.1.isCompact hK.isClosed hT0
  set ε := min k₁ (min k₂ k₃) with hε
  have hε0 : 0 < ε := lt_min hk₁ (lt_min hk₂ hk₃)
  obtain ⟨α, hα, hαs, hαe⟩ := H₁ ε hε0 (min_le_left _ _)
  obtain ⟨β, hβ, hβs, hβe⟩ := H₂ ε hε0 ((min_le_right _ _).trans (min_le_left _ _))
  have H₃' := H₃ ε (by rw [abs_of_pos hε0]; exact (min_le_right _ _).trans (min_le_right _ _))
  have hrest : ∀ t ∈ Icc (0 : ℝ) 1, coreFrame (pushPoint Ψ T₀ ε ∘ r) t = coreFrame r t :=
    fun t ht => coreFrame_congr (by
      filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with s hs
      exact pushPoint_of_eq_zero hΨ ε (by
        rw [hT0.self_of_nhdsSet _ (hrK t ht s hs), mul_zero]))
  have hs : α.support = β.support ∪ coreFrame r '' Icc 0 1 := by
    rw [hαs, hβs, ← image_congr hrest, ← coreSupport_snoc]
    congr 1
    funext j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [hlast, Fin.snoc_last]
    · rw [hcast, Fin.snoc_castSucc]
  have he' : α.statedEnds = β.statedEnds ∪ {(r (0, 0), μ), (r (1, 0), ν)} := by
    rw [hαe, hβe, coreEnds_snoc]
    rfl
  have hoff : ∀ x ∈ β.support, x.proj ∉ K := by
    rw [hβs]
    rintro x (hx | hx) hxK
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      exact disjoint_left.1 hdisj hxK (.inl ⟨i, t, 0, by norm_num, rfl⟩)
    · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hx
      exact H₃' _ (hmem j t ht) (fun h => disjoint_left.1 hdisj h (hmem j t ht)) hxK
  -- the outlet
  have h03 : (0 : ℝ) < 3 := by norm_num
  have hinner : (ribbonSlot hchart).inner ⊆ K := by
    rintro _ ⟨⟨x, y, z⟩, ⟨hx, hz⟩, rfl⟩
    rw [point_ribbonSlot hchart hx.1]
    refine ⟨(halfPlanePt (κ₀ x) (κ₁ y), 1 / 2 + 3 * (z - 1 / 2)), ⟨fun k => ?_, ?_⟩, rfl⟩
    · fin_cases k
      · change |(halfPlanePt _ _).val 0| ≤ 3
        rw [halfPlanePt_val_zero, abs_of_nonneg (le_max_right _ _)]
        exact max_le (h3 x).le h03.le
      · exact (h3' y).le
    · exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hends : ∀ e ∈ β.statedEnds, ∃ x ∈ β.support, x.proj = e.1 := by
    rintro _ ⟨p, rfl⟩
    exact ⟨_, .inr (mem_iUnion.2 ⟨p.1, endTime p.2, Canon.Skein.endTime_mem p.2, rfl⟩), rfl⟩
  let O : Outlet o.toOther :=
    { toSlot := ribbonSlot hchart
      rest := (β.scale h03).support
      restEnds := (β.scale h03).statedEnds
      avoids := fun k hk hki => by
        rw [β.support_scale] at hk
        obtain ⟨x, hx, rfl⟩ := hk
        exact hoff x hx (hinner hki)
      avoids_ends := fun e he hei => by
        obtain ⟨x, hx, hxe⟩ := hends e he
        exact hoff x hx (hxe ▸ hinner hei)
      gap := by
        have h0 : (ribbonSlot hchart).surf 0 0 = ψ 0 := by
          have e := congrArg Prod.fst (point_ribbonSlot hchart le_rfl 0 0)
          rw [hκ₀ 0 (by norm_num), hκ₁ 0 (by norm_num), mul_zero, mul_zero] at e
          refine e.trans (congrArg ψ (PuncturedHalfPlane.ext_val ?_ ?_))
          · rw [halfPlanePt_val_zero, max_self]
            rfl
          · rw [halfPlanePt_val_one]
            rfl
        have e : (ribbonSlot hchart).size / 4 = 3 / 64 := by norm_num [ribbonSlot]
        rw [h0, e]
        refine isHeightGap_of_noEndBetween h.gap fun e he => ?_
        rw [β.statedEnds_scale, hβe] at he
        obtain ⟨q, rfl⟩ := he
        exact hmem q.1 _ (Canon.Skein.endTime_mem q.2) }
  have hβf : O.IsFilled (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
      (fun i => i.elim0) (β.scale h03) := by
    have e : coordSet (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0) = ∅ := by
      ext
      simp [coordSet]
    constructor
    · rw [e, image_empty, union_empty]
    · rw [Canon.Skein.Splitting.edgeEnds_eq_empty fun i => i.elim0, image_empty, union_empty]
  have hαf : O.IsFilled (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => uCurve
      (fun s => (1 - s ^ 2) / 1536) (fun s => s / 4) fun s => 1 / 2 - s / 6) (fun _ => μ)
      (fun _ => ν) (α.scale h03) := by
    constructor
    · rw [α.support_scale, hs, image_union, ← β.support_scale h03]
      congr 1
      ext x
      simp only [mem_image, Canon.Skein.Bigon.mem_coordSet_arcs, Fin.exists_fin_one]
      constructor
      · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
        exact ⟨_, ⟨t, ht, rfl⟩, hframe t ht⟩
      · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
        exact ⟨_, ⟨t, ht, rfl⟩, (hframe t ht).symm⟩
    · rw [α.statedEnds_scale, he', ← β.statedEnds_scale h03]
      congr 1
      have hpt : ∀ b, O.point ((uCurve (fun s => (1 - s ^ 2) / 1536) (fun s => s / 4)
          fun s => 1 / 2 - s / 6).coord (endTime b)) = r (endTime b, 0) := fun b =>
        congrArg (fun x : FramedPoint F => x.proj) (hframe _ (Canon.Skein.endTime_mem b))
      have hx : ∀ b, ((uCurve (fun s => (1 - s ^ 2) / 1536) (fun s => s / 4)
          fun s => 1 / 2 - s / 6).coord (endTime b)).1 = 0 := fun b => by
        cases b <;> norm_num [Canon.Skein.Bigon.StripCurve.coord, uCurve, endTime]
      ext x
      rw [mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨_, Canon.Skein.Splitting.mem_edgeEnds 0 false (hx false),
            Prod.ext (hpt false) rfl⟩
        · exact ⟨_, Canon.Skein.Splitting.mem_edgeEnds 0 true (hx true), Prod.ext (hpt true) rfl⟩
      · rintro ⟨_, hq, rfl⟩
        obtain ⟨i, b, rfl, -⟩ := Canon.Skein.Splitting.exists_of_mem_edgeEnds hq
        cases b
        · exact .inl (Prod.ext (hpt false) rfl)
        · exact .inr (Prod.ext (hpt true) rfl)
  obtain ⟨α₁, hc, hi⟩ := exists_isCapExtension_of_isFilled isCap_parabola hβf hαf
  exact ⟨β.scale h03, α₁, hc, hβ.trans (Quotient.sound (β.isIsotopic_scale h03)),
    hα.trans (Quotient.sound ((α.isIsotopic_scale h03).trans _ _ _ hi))⟩

/-- **The union with a trivial arc is a cap extension** of the framed middle lines. -/
theorem exists_isCapExtension_of_isTrivialArcUnion (o : Manifold.Orientation (𝓡∂ 2) F)
    {T T' : StatedSurfaceTangle (𝓡∂ 2) F} (h : StatedTangle.IsTrivialArcUnion o μ ν T T') :
    ∃ β α : Canon.Skein.StatedTangle F, Canon.Skein.IsCapExtension o.toOther μ ν β α ∧
      tangleClassEquiv o (Quot.mk _ T) = TangleClass.mk β ∧
      tangleClassEquiv o (Quot.mk _ T') = TangleClass.mk α := by
  obtain ⟨ψ, U, U', hψ, hU, i, i', hz⟩ := exists_isArcUnionIn_slotHeight h
  obtain ⟨β, α, hc, e, e'⟩ := exists_isCapExtension_of_isArcUnionIn hψ hU hz
  exact ⟨β, α, hc, (congrArg _ (Quot.sound i)).trans e, (congrArg _ (Quot.sound i')).trans e'⟩

end Links5
