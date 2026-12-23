/-
A tangle of bands is pushed off the boundary along its arcs by one map of points.
-/
import Canon.Bridge.Proofs.Skein.Marked.EndTime
import Canon.Bridge.Proofs.Skein.Marked.Parts

/-!
# Pushing a tangle of bands by a map of its points

A tangle of bands of a thickened surface is moved by one map of points: the point `y` is pushed
inwards for the time `ε ^ 2 * T y`, for a smooth function `T` which vanishes at the ends and on the
closed bands and is not negative on the bands with ends.  For small `ε` the bands stay a tangle,
isotopic to the given one.  Where `T` grows along the core of a band at an end, the core meets the
boundary transversally after the push.

## Main definitions

* `Links5.pushPoint Ψ T ε`: the map of points.
* `Links5.IsEndTime c a T`: the conditions on the function `T`.

## Main results

* `Links5.IsEndTime.exists_pos_forall_isTangleParam`: small pushes keep tangles.
* `Links5.IsEndTime.isotopicB`: the pushed tangle is isotopic to the given one.
-/

noncomputable section

open Set Filter Function Manifold Skein Skein.MarkedBridge
open Canon.Skein (arcVelocity endTime thickeningModel)
open scoped Manifold ContDiff Topology

namespace Links5

variable {F : Type*}

/-- The point `y` of the thickened surface pushed by the family `Ψ` of maps of the surface, for the
time `ε ^ 2 * T y`. -/
def pushPoint (Ψ : EuclideanHalfSpace 1 × F → F) (T : F × ℝ → ℝ) (ε : ℝ) (y : F × ℝ) : F × ℝ :=
  (Ψ (halfLineMk (ε ^ 2 * T y), y.1), y.2)

variable [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- The function `T` is a *time at the ends* of the bands `c`, `a`: it is smooth, vanishes at the
ends and on the closed bands, and is not negative on the bands with ends. -/
structure IsEndTime {n m : ℕ} (c : Fin n → ℝ × ℝ → F × ℝ) (a : Fin m → ℝ × ℝ → F × ℝ)
    (T : F × ℝ → ℝ) : Prop where
  /-- The function is smooth. -/
  smooth : ContMDiff thickeningModel 𝓘(ℝ) ∞ T
  /-- It vanishes on the closed bands. -/
  closed : ∀ y ∈ bandSet c, T y = 0
  /-- It is not negative on the bands with ends. -/
  nonneg : ∀ j, ∀ p ∈ bandRect, 0 ≤ T (a j p)
  /-- It vanishes at the ends. -/
  ends : ∀ j, ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → T (a j p) = 0

variable {Ψ : EuclideanHalfSpace 1 × F → F} {T : F × ℝ → ℝ} {V : Set F}

theorem pushPoint_of_eq_zero (hΨ : IsInwardPush 2 V Ψ) (ε : ℝ) {y : F × ℝ} (h : ε ^ 2 * T y = 0) :
    pushPoint Ψ T ε y = y := by
  simp only [pushPoint, h, hΨ.zero]

variable [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ}
  {a : Fin m → ℝ × ℝ → F × ℝ}

/-- **Small pushes keep systems of bands.** -/
theorem IsEndTime.exists_pos_forall_isBandSystem (hT : IsEndTime c a T)
    (h : IsBandSystem thickeningModel c a) (hΨ : IsInwardPush 2 V Ψ)
    (hV : ∀ j, ∀ p ∈ bandRect, (a j p).1 ∈ V) :
    ∃ κ > 0, ∀ ε : ℝ, |ε| ≤ κ →
      IsBandSystem thickeningModel c (fun j => pushPoint Ψ T ε ∘ a j) := by
  obtain ⟨hc, hs, hi, hinj, hb, hd⟩ := h
  set Φ : Fin m → ℝ × ℝ × ℝ → F × ℝ := fun j x => pushPoint Ψ T x.1 (a j x.2) with hΦ
  have hrect : IsCompact bandRect := isCompact_Icc.prod isCompact_Icc
  have hTs : ∀ j, ContDiffOn ℝ ∞ (fun p => T (a j p)) bandRect := fun j =>
    (hT.smooth.comp_contMDiffOn (hs j)).contDiffOn
  have hsm : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel ∞ (Φ j) (univ ×ˢ bandRect) :=
    fun j => contMDiffOn_timedPush hΨ.contMDiff (X := ℝ × ℝ × ℝ) (q := Prod.snd)
      (T := fun x p => x.1 ^ 2 * T (a j p)) (g := fun _ => a j)
      ((contDiff_fst.pow 2).contDiffOn.mul ((hTs j).comp contDiff_snd.contDiffOn fun x hx => hx.2))
      (fun x hx => mul_nonneg (sq_nonneg _) (hT.nonneg j x.2 hx.2))
      ((hs j).comp contDiff_snd.contMDiff.contMDiffOn fun x hx => hx.2)
  have hΦ0 : ∀ j p, Φ j (0, p) = a j p := fun j p => pushPoint_of_eq_zero hΨ 0 (by simp)
  have hinj0 : ∀ j, ∀ x ∈ ({0} : Set ℝ) ×ˢ bandRect, Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (fun q : ℝ × ℝ => Φ j (x.1, q))
        bandRect x.2) := by
    rintro j ⟨e, p⟩ ⟨rfl, hp⟩
    rw [show (fun q : ℝ × ℝ => Φ j (0, q)) = a j from funext (hΦ0 j)]
    exact hi j p hp
  choose δ hδ0 hδ using fun j => KRel.exists_pos_forall_injective_mfderivWithin_slice_prod
    uniqueDiffOn_bandRect (hsm j) (isCompact_singleton.prod hrect)
    (fun x hx => ⟨mem_univ _, hx.2⟩) (hinj0 j)
  obtain ⟨η, hη0, hη⟩ := KRel.exists_pos_forall_eq_slice_prod uniqueDiffOn_bandRect
    convex_bandRect hsm (K := Icc (-1) 1 ×ˢ bandRect) (isCompact_Icc.prod hrect)
    (fun x hx => ⟨mem_univ _, hx.2⟩) (h := fun x => |x.1|) continuous_fst.abs
    (by
      rintro i j ⟨e, p⟩ ⟨-, hp⟩ ⟨e', p'⟩ ⟨-, hp'⟩ he he' - heq
      obtain rfl : e = 0 := abs_nonpos_iff.1 he
      obtain rfl : e' = 0 := abs_nonpos_iff.1 he'
      rw [hΦ0, hΦ0] at heq
      obtain ⟨rfl, rfl⟩ := hinj i j p hp p' hp' heq
      exact ⟨rfl, rfl⟩)
    (by
      rintro j ⟨e, p⟩ ⟨-, hp⟩ he
      exact hinj0 j _ ⟨abs_nonpos_iff.1 he, hp⟩)
  -- the rectangles and the annuli
  have hcl : IsClosed (bandSet c) := by
    have h0 : IsBandSystem thickeningModel c (Fin.elim0 : Fin 0 → ℝ × ℝ → F × ℝ) :=
      ⟨hc, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, by
        simp [arcBandSet]⟩
    simpa [bandSystemSet, arcBandSet] using h0.isCompact.isClosed
  have hfar : ∀ j, ∀ᶠ e in 𝓝 (0 : ℝ), ∀ p ∈ bandRect, p ∈ bandRect → Φ j (e, p) ∉ bandSet c := by
    refine fun j => hrect.eventually_forall_of_forall_eventually fun p hp => ?_
    have hcw : ContinuousWithinAt (Φ j) {x | x.2 ∈ bandRect} (0, p) :=
      ((hsm j).continuousOn (0, p) ⟨mem_univ _, hp⟩).mono fun x hx => ⟨mem_univ _, hx⟩
    refine (eventually_nhdsWithin_iff.1 (hcw.eventually_mem (hcl.isOpen_compl.mem_nhds ?_)))
    rw [hΦ0]
    exact fun hm => disjoint_left.1 hd hm (mem_iUnion.2 ⟨j, p, hp, rfl⟩)
  obtain ⟨ρ, hρ0, hρ⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 hfar)
  obtain ⟨κ, ⟨⟨hκ0, hκ1⟩, hκη, hκρ⟩, hκδ⟩ : ∃ κ : ℝ,
      ((0 < κ ∧ κ ≤ 1) ∧ κ ≤ η ∧ κ < ρ) ∧ ∀ j, κ < δ j := by
    have h1 : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
    have h2 : ∀ᶠ x in 𝓝[>] (0 : ℝ), (x ≤ 1 ∧ x ≤ η ∧ x < ρ) ∧ ∀ j, x < δ j :=
      nhdsWithin_le_nhds (((eventually_le_nhds zero_lt_one).and ((eventually_le_nhds hη0).and
        (eventually_lt_nhds hρ0))).and (eventually_all.2 fun j => eventually_lt_nhds (hδ0 j)))
    obtain ⟨κ, hκ, ⟨a, b, c⟩, d⟩ := (h1.and h2).exists
    exact ⟨κ, ⟨⟨hκ, a⟩, b, c⟩, d⟩
  refine ⟨κ, hκ0, fun ε hε => ?_⟩
  have hεI : ε ∈ Icc (-1 : ℝ) 1 := abs_le.1 (hε.trans hκ1)
  refine ⟨hc, fun j => KRel.contMDiffOn_slice_prod (hsm j) ε, fun j p hp =>
    hδ j (ε, p) ⟨Metric.mem_thickening_iff.2 ⟨(0, p), ⟨rfl, hp⟩, by
      simpa [Prod.dist_eq, hδ0 j] using hε.trans_lt (hκδ j)⟩, mem_univ _, hp⟩,
    fun i j p hp p' hp' e => (hη i j (ε, p) ⟨hεI, hp⟩ (ε, p') ⟨hεI, hp'⟩ (hε.trans hκη)
      (hε.trans hκη) rfl e).imp id fun e => (Prod.ext_iff.1 e).2, fun j p hp => ?_, ?_⟩
  · rcases (mul_nonneg (sq_nonneg ε) (hT.nonneg j p hp)).lt_or_eq with hlt | heq
    · refine iff_of_false (fun hbd => ?_) fun he => hlt.ne' (by rw [hT.ends j p hp he, mul_zero])
      rw [ModelWithCorners.boundary_of_boundaryless_right] at hbd
      exact ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).1 hbd.1
        (hΨ.isInteriorPoint_of_mem _ (by rwa [halfLineCoord_mk_of_nonneg hlt.le]) _ (hV j p hp))
    · show pushPoint Ψ T ε (a j p) ∈ _ ↔ _
      rw [pushPoint_of_eq_zero hΨ ε heq.symm]
      exact hb j p hp
  · refine disjoint_left.2 fun y hy hy' => ?_
    obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hy'
    exact hρ (by simpa using hε.trans_lt hκρ) j p hp hp hy

/-- **Small pushes keep tangles.** -/
theorem IsEndTime.exists_pos_forall_isTangleParam (hT : IsEndTime c a T) {X : Set F}
    (h : IsTangleParam (𝓡∂ 2) X c a) (hΨ : IsInwardPush 2 V Ψ)
    (hV : ∀ j, ∀ p ∈ bandRect, (a j p).1 ∈ V) :
    ∃ κ > 0, ∀ ε : ℝ, |ε| ≤ κ → IsTangleParam (𝓡∂ 2) X c (fun j => pushPoint Ψ T ε ∘ a j) := by
  obtain ⟨κ, hκ, hb⟩ := hT.exists_pos_forall_isBandSystem h.1 hΨ hV
  refine ⟨κ, hκ, fun ε hε => ?_⟩
  have hend : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1,
      pushPoint Ψ T ε (a j (t, s)) = a j (t, s) := fun j t ht s hs =>
    pushPoint_of_eq_zero hΨ ε (by rw [hT.ends j (t, s) (mem_bandRect_end ht hs) ht, mul_zero])
  have hmem : ∀ p ∈ bandSystemSet c (fun j => pushPoint Ψ T ε ∘ a j),
      p ∈ thickeningModel.boundary (F × ℝ) → p ∈ bandSystemSet c a := by
    rintro p (hp | hp) hbd
    · exact .inl hp
    · obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hp
      have he := ((hb ε hε).2.2.2.2.1 j q hq).1 hbd
      refine .inr (mem_iUnion.2 ⟨j, q, hq, ?_⟩)
      exact (hend j q.1 he q.2 hq.2).symm
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  refine ⟨hb ε hε, fun j t ht s hs => ?_, h.2.2.1, fun p hp q hq hpb hqb =>
    h.2.2.2 p (hmem p hp hpb) q (hmem q hq hqb) hpb hqb⟩
  simp only [comp_apply, hend j t ht s hs, hend j t ht 0 h0]
  exact h.2.1 j t ht s hs

omit [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] in
/-- **The pushed tangle is isotopic to the given one.** -/
theorem IsEndTime.isotopicB (hT : IsEndTime c a T) {X : Set F} {L : Type*}
    (h : IsTangleParam (𝓡∂ 2) X c a) (hΨ : IsInwardPush 2 V Ψ) {κ ε : ℝ}
    (hκ : ∀ ε : ℝ, |ε| ≤ κ → IsTangleParam (𝓡∂ 2) X c (fun j => pushPoint Ψ T ε ∘ a j))
    (hε : |ε| ≤ κ) (σ : Fin m → Bool → L) :
    (StatedTangle.ofParam h σ).IsotopicB (StatedTangle.ofParam (hκ ε hε) σ) := by
  refine ⟨n, m, fun _ => c, fun u j => pushPoint Ψ T (ε * u) ∘ a j, σ,
    ⟨fun i => (h.1.1.1 i).comp contDiff_snd.contMDiff, fun j => ?_⟩, fun u hu => hκ _ ?_, ?_, ?_⟩
  · exact contMDiffOn_timedPush hΨ.contMDiff (X := ℝ × ℝ × ℝ) (q := Prod.snd)
      (T := fun x p => (ε * x.1) ^ 2 * T (a j p)) (g := fun _ => a j)
      (((contDiff_const.mul contDiff_fst).pow 2).contDiffOn.mul
        ((hT.smooth.comp_contMDiffOn (h.1.2.1 j)).contDiffOn.comp contDiff_snd.contDiffOn
          fun x hx => hx.2))
      (fun x hx => mul_nonneg (sq_nonneg _) (hT.nonneg j x.2 hx.2))
      ((h.1.2.1 j).comp contDiff_snd.contMDiff.contMDiffOn fun x hx => hx.2)
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg ε) (abs_le.2 ⟨by linarith [hu.1], hu.2⟩)).trans hε
  · have e : (fun j => pushPoint Ψ T (ε * 0) ∘ a j) = a := funext₂ fun j p =>
      pushPoint_of_eq_zero hΨ _ (by simp)
    simp only [e]
    rfl
  · simp only [mul_one]
    rfl

/-- A function that is not negative on a rectangle and vanishes at a point of an end does not fall
along the rectangle there. -/
theorem alongVel_nonneg {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g bandRect)
    (h : ∀ p ∈ bandRect, 0 ≤ g p) {p : ℝ × ℝ} (hp : p ∈ bandRect) (h0 : g p = 0) :
    0 ≤ (1 - 2 * p.1) * alongVel g p := by
  have hmin : IsMinOn g bandRect p := fun q hq => h0.trans_le (h q hq)
  have hd := (hg.differentiableOn (by simp) p hp).hasFDerivWithinAt
  have key : ∀ q ∈ bandRect, 0 ≤ fderivWithin ℝ g bandRect p (q - p) := fun q hq =>
    hmin.localize.hasFDerivWithinAt_nonneg hd (mem_posTangentConeAt_of_segment_subset (by
      rw [add_sub_cancel]; exact convex_bandRect.segment_subset hp hq))
  have e0 := key (0, p.2) ⟨⟨le_rfl, zero_le_one⟩, hp.2⟩
  have e1 := key (1, p.2) ⟨⟨zero_le_one, le_rfl⟩, hp.2⟩
  rw [show (((0 : ℝ), p.2) - p) = (-p.1) • ((1 : ℝ), (0 : ℝ)) by ext <;> simp, map_smul,
    smul_eq_mul] at e0
  rw [show (((1 : ℝ), p.2) - p) = (1 - p.1) • ((1 : ℝ), (0 : ℝ)) by ext <;> simp, map_smul,
    smul_eq_mul] at e1
  simp only [alongVel]
  linarith

omit [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] in
/-- The velocity of the core of a rectangle is the velocity along the rectangle. -/
theorem arcVelocity_core_eq_bandVel {g : ℝ × ℝ → F × ℝ}
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ g bandRect) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : arcVelocity (fun u => g (u, 0)) t = bandVel g (t, 0) := by
  have hd : HasDerivAt (fun u : ℝ => ((u, 0) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ))
  rw [arcVelocity_comp hg (γ := fun u => (u, 0)) (by fun_prop) (fun u hu => ⟨hu, by norm_num⟩) ht,
    hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
  simp

omit [T2Space F] in
/-- **Pushed cores meet the boundary transversally** at the ends where they did so before and at
those where the time grows. -/
theorem IsEndTime.transverse (hT : IsEndTime c a T) (h : IsBandSystem thickeningModel c a)
    (hΨ : IsInwardPush 2 V Ψ) (hV : ∀ j, ∀ p ∈ bandRect, (a j p).1 ∈ V) {ε : ℝ} (hε : ε ≠ 0)
    (j : Fin m) (b : Bool) (hne : alongVel (fun p => T (a j p)) (endTime b, 0) ≠ 0 ∨
      (arcVelocity (fun t => a j (t, 0)) (endTime b)).1 0 ≠ 0) :
    (arcVelocity (fun t => pushPoint Ψ T ε (a j (t, 0))) (endTime b)).1 0 ≠ 0 := by
  have hs := h.2.1 j
  have hb : endTime b = 0 ∨ endTime b = 1 := by cases b <;> simp [endTime]
  have hbI : endTime b ∈ Icc (0 : ℝ) 1 := by rcases hb with e | e <;> rw [e] <;> simp
  have hp : ((endTime b, 0) : ℝ × ℝ) ∈ bandRect := ⟨hbI, by norm_num⟩
  have hTs : ContDiffOn ℝ ∞ (fun p => T (a j p)) bandRect :=
    (hT.smooth.comp_contMDiffOn hs).contDiffOn
  have hTn : ∀ p ∈ bandRect, 0 ≤ ε ^ 2 * T (a j p) := fun p hp =>
    mul_nonneg (sq_nonneg ε) (hT.nonneg j p hp)
  have hTp := hT.ends j _ hp hb
  have hcm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (pushPoint Ψ T ε ∘ a j) bandRect :=
    contMDiffOn_timedPush hΨ.contMDiff (q := id) (T := fun _ p => ε ^ 2 * T (a j p))
      (g := fun _ => a j) (contDiffOn_const.mul hTs) hTn hs
  have e := bandVel_timedPush_normal hΨ.contMDiff hΨ.zero hs (contDiffOn_const.mul hTs) hTn hp
    (by rw [hTp, mul_zero])
  rw [fderivWithin_const_mul (uniqueDiffOn_bandRect _ hp) (hTs.differentiableOn (by simp) _ hp),
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at e
  rw [show (fun t => pushPoint Ψ T ε (a j (t, 0))) = fun t => (pushPoint Ψ T ε ∘ a j) (t, 0)
    from rfl, arcVelocity_core_eq_bandVel hcm hbI]
  rw [arcVelocity_core_eq_bandVel hs hbI] at hne
  change (bandVel (timedPush Ψ (fun p => ε ^ 2 * T (a j p)) (a j)) (endTime b, 0)).1 0 ≠ 0
  rw [e]
  have hbd : (𝓡∂ 2).IsBoundaryPoint (a j (endTime b, 0)).1 :=
    TangleStack.mem_boundary_prod_real_iff.1 ((h.2.2.2.2.1 j _ hp).2 hb)
  have h1 := bandVel_normal_sign hs hp hbd
  have h2 := alongVel_nonneg hTs (hT.nonneg j) hp hTp
  have h3 := hΨ.normalSpeed_pos _ hbd (hV j _ hp)
  have h4 : 0 < ε ^ 2 := by positivity
  set d := fderivWithin ℝ (fun p => T (a j p)) bandRect (endTime b, 0) (1, 0) with hd
  set v := (bandVel (a j) (endTime b, 0)).1 0 with hv
  simp only [alongVel, ← hd] at h2 hne
  set k : ℝ := 1 - 2 * endTime b with hk
  have hk0 : k ≠ 0 := by rcases hb with e | e <;> rw [hk, e] <;> norm_num
  intro hc
  have hz : ε ^ 2 * normalSpeed 2 Ψ (a j (endTime b, 0)).1 * (k * d) + k * v = 0 := by
    linear_combination k * hc
  have h5 : 0 < ε ^ 2 * normalSpeed 2 Ψ (a j (endTime b, 0)).1 := mul_pos h4 h3
  have h6 : k * d = 0 := by nlinarith [mul_nonneg h5.le h2]
  have h7 : k * v = 0 := by rw [h6] at hz; linarith
  rcases hne with hne | hne
  · exact hne ((mul_eq_zero.1 h6).resolve_left hk0)
  · exact hne ((mul_eq_zero.1 h7).resolve_left hk0)

end Links5
