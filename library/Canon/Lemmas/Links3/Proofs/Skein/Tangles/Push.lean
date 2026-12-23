/-
One push of several tangles after which they leave the boundary transversally.
-/
import Canon.Bridge.Proofs.Skein.Marked.GoodPush
import Canon.Bridge.Proofs.Skein.Marked.Parts
import Canon.Lemmas.Links3.Proofs.Skein.Tangles.EndTime
import Canon.Lemmas.Links3.Proofs.Skein.Tangles.Openness
import Canon.Lemmas.Skein.Wall.GermOfTangle

/-!
# Pushing tangles at their ends

A tangle of bands may be tangent to the boundary at its ends.  An inward push of the surface for a
small time which starts with positive speed from the ends moves it to a tangle which leaves the
boundary transversally.  Smooth families of tangles are pushed at once, and so are several tangles
which run along each other outside a closed set, by one map of points.

## Main results

* `Published3.Links.Tangles.exists_pos_forall_isTangleParam_timedPush`: small pushes of smooth
  families of tangles.
* `Published3.Links.Tangles.exists_endPush`: one push of several tangles.
-/

noncomputable section

open Set Filter Manifold Canon.Skein Skein.MarkedBridge
open scoped Manifold ContDiff Topology

namespace Published3.Links.Tangles

open Skein

/-- A system of bands with the ends of a tangle is a tangle. -/
theorem isTangleParam_of_ends {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
    [ChartedSpace H S] {X : Set S} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a a' : Fin m → ℝ × ℝ → S × ℝ} (h : IsTangleParam I X c a)
    (h' : IsBandSystem (I.prod 𝓘(ℝ, ℝ)) c a')
    (he : ∀ j, ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → a' j p = a j p) : IsTangleParam I X c a' := by
  obtain ⟨hs, hX, hmono, hh⟩ := h
  have hrect : ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1, ((t, s) : ℝ × ℝ) ∈ bandRect := by
    rintro t (rfl | rfl) s hs
    exacts [⟨⟨le_rfl, zero_le_one⟩, hs⟩, ⟨⟨zero_le_one, le_rfl⟩, hs⟩]
  have he' : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1, a' j (t, s) = a j (t, s) :=
    fun j t ht s hs => he j _ (hrect t ht s hs) ht
  have hb : ∀ p ∈ bandSystemSet c a', p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) →
      p ∈ bandSystemSet c a := by
    rintro p (hp | hp) hpb
    · exact Or.inl hp
    · obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hp
      exact Or.inr (mem_iUnion.2 ⟨j, q, hq, (he j q hq ((h'.2.2.2.2.1 j q hq).1 hpb)).symm⟩)
  refine ⟨h', fun j t ht s hs => ?_, fun j t ht => (hmono j t ht).congr fun s hs => ?_,
    fun p hp q hq hpb hqb => hh p (hb p hp hpb) q (hb q hq hqb) hpb hqb⟩
  · rw [he' j t ht s hs, he' j t ht 0 ⟨by norm_num, zero_le_one⟩]
    exact hX j t ht s hs
  · exact congrArg Prod.snd (he' j t ht s hs).symm

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {V X : Set F} {Ψ : EuclideanHalfSpace 1 × F → F} {n m : ℕ}

/-- **Small pushes of smooth families of tangles are tangles.** -/
theorem exists_pos_forall_isTangleParam_timedPush [T2Space F] (hΨ : IsInwardPush 2 V Ψ)
    {C : ℝ → Fin n → ℝ × ℝ → F × ℝ} {A : ℝ → Fin m → ℝ × ℝ → F × ℝ}
    (hd : IsSmoothBandDeformation thickeningModel C A)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam (𝓡∂ 2) X (C u) (A u))
    {T : Fin m → ℝ × ℝ → ℝ × ℝ → ℝ}
    (hTs : ∀ j, ContDiffOn ℝ ∞ (fun x : (ℝ × ℝ) × ℝ × ℝ => T j x.1 x.2) (univ ×ˢ bandRect))
    (hT : ∀ j e, ∀ p ∈ bandRect, 0 ≤ T j e p ∧ (p.1 = 0 ∨ p.1 = 1 → T j e p = 0))
    (hT0 : ∀ j u, ∀ p ∈ bandRect, T j (0, u) p = 0) :
    ∃ κ > 0, ∀ ε : ℝ, |ε| ≤ κ → ∀ u ∈ Icc (0 : ℝ) 1,
      IsTangleParam (𝓡∂ 2) X (C u) fun j => timedPush Ψ (T j (ε, u)) (A u j) := by
  have wall : ∀ j e, ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ bandRect,
      timedPush Ψ (T j (e, u)) (A u j) p ∈ thickeningModel.boundary (F × ℝ) ↔
        p.1 = 0 ∨ p.1 = 1 := by
    intro j e u hu p hp
    by_cases he : p.1 = 0 ∨ p.1 = 1
    · rw [timedPush_of_eq_zero hΨ.zero _ ((hT j (e, u) p hp).2 he)]
      exact (h u hu).1.2.2.2.2.1 j p hp
    · refine iff_of_false (fun hb => ?_) he
      rw [ModelWithCorners.boundary_of_boundaryless_right] at hb
      refine ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).1 hb.1
        (hΨ.isInteriorPoint _ _ ?_)
      have := mt ((h u hu).1.2.2.2.2.1 j p hp).1 he
      rw [ModelWithCorners.boundary_of_boundaryless_right] at this
      by_contra hi
      exact this ⟨((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).2 hi, mem_univ _⟩
  obtain ⟨κ, hκ, hsys⟩ := exists_pos_forall_isBandSystem (J := thickeningModel) (C := C)
    (Φ := fun j x => timedPush Ψ (T j x.1) (A x.1.2 j) x.2) (fun i => (hd.1 i).continuous)
    (fun j => contMDiffOn_timedPush hΨ.contMDiff (hTs j) (fun x hx => (hT j x.1 x.2 hx.2).1)
      ((hd.2 j).comp (contDiff_fst.snd.prodMk contDiff_snd).contMDiff.contMDiffOn
        fun x hx => ⟨mem_univ _, hx.2⟩))
    (fun u hu => ((h u hu).congr_arcs fun j p hp =>
      timedPush_of_eq_zero hΨ.zero _ (hT0 j u p hp)).1) wall
  exact ⟨κ, hκ, fun ε hε u hu => isTangleParam_of_ends (h u hu) (hsys ε hε u hu)
    fun j p hp he => timedPush_of_eq_zero hΨ.zero _ ((hT j (ε, u) p hp).2 he)⟩

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The velocity along the middle line of a rectangle. -/
theorem arcVelocity_middle {g : ℝ × ℝ → F × ℝ}
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ g bandRect) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : arcVelocity (fun t => g (t, 0)) t = bandVel g (t, 0) := by
  have h1 : HasDerivAt (fun x : ℝ => ((x, 0) : ℝ × ℝ)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t 0)
  have h := arcVelocity_comp hg (γ := fun x => (x, 0))
    (contDiff_id.prodMk contDiff_const).contDiffOn
    (fun x hx => ⟨hx, by norm_num, zero_le_one⟩) ht
  rw [h1.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)] at h
  simpa using h

/-- **Pushed rectangles leave the boundary transversally**, if the time of the push starts with
positive speed from the end, or if the rectangle does so before the push. -/
theorem arcVelocity_timedPush_ne_zero (hΨ : IsInwardPush 2 V Ψ) {g : ℝ × ℝ → F × ℝ}
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ g bandRect) {T : ℝ × ℝ → ℝ}
    (hTs : ContDiffOn ℝ ∞ T bandRect) (hT : ∀ q ∈ bandRect, 0 ≤ T q) {b : Bool}
    (hb : (𝓡∂ 2).IsBoundaryPoint (g (endTime b, 0)).1) (hV : (g (endTime b, 0)).1 ∈ V)
    (hT0 : T (endTime b, 0) = 0)
    (hor : 0 < (1 - 2 * endTime b) * fderivWithin ℝ T bandRect (endTime b, 0) (1, 0) ∨
      0 = fderivWithin ℝ T bandRect (endTime b, 0) (1, 0) ∧
        (arcVelocity (fun t => g (t, 0)) (endTime b)).1 0 ≠ 0) :
    (arcVelocity (fun t => timedPush Ψ T g (t, 0)) (endTime b)).1 0 ≠ 0 := by
  have hbI : endTime b ∈ Icc (0 : ℝ) 1 := by cases b <;> simp [endTime]
  have hp : ((endTime b, 0) : ℝ × ℝ) ∈ bandRect := ⟨hbI, by norm_num, zero_le_one⟩
  have hs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (timedPush Ψ T g) bandRect :=
    contMDiffOn_timedPush hΨ.contMDiff (q := id) (T := fun _ => T) (g := fun _ => g) hTs hT hg
  rw [arcVelocity_middle hs hbI, bandVel_timedPush_normal hΨ.contMDiff hΨ.zero hg hTs hT hp hT0]
  rcases hor with h | ⟨h, h'⟩
  · have hn := bandVel_normal_sign hg hp hb
    have hsp := mul_pos h (hΨ.normalSpeed_pos _ hb hV)
    intro hc
    have e : endTime b = 0 ∨ endTime b = 1 := by cases b <;> simp [endTime]
    rcases e with e | e <;> simp only [e] at hn hsp hc <;> nlinarith
  · rw [← h, zero_mul, zero_add, ← arcVelocity_middle hg hbI]
    exact h'

open KRel

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A small push of a parametrised tangle is an isotopy. -/
theorem isotopicB_push (hΨ : IsInwardPush 2 V Ψ) {c : Fin n → ℝ × ℝ → F × ℝ}
    {a a' : Fin m → ℝ × ℝ → F × ℝ} (h : IsTangleParam (𝓡∂ 2) X c a) {τ : Fin m → ℝ → ℝ}
    (hτs : ∀ j, ContDiff ℝ ∞ (τ j)) (hτ0 : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ τ j t) {κ ε : ℝ}
    (hpar : ∀ e : ℝ, |e| ≤ κ → IsTangleParam (𝓡∂ 2) X c
      fun j => timedPush Ψ (fun p => e ^ 2 * τ j p.1) (a j)) (hε : |ε| ≤ κ)
    (h' : IsTangleParam (𝓡∂ 2) X c a')
    (ha' : ∀ j, ∀ p ∈ bandRect, a' j p = timedPush Ψ (fun p => ε ^ 2 * τ j p.1) (a j) p)
    {L : Type*} (σ : Fin m → Bool → L) :
    (StatedTangle.ofParam h σ).IsotopicB (StatedTangle.ofParam h' σ) := by
  set e : ℝ → ℝ := fun u => ε * Real.smoothTransition u with he
  have heI : ∀ u, |e u| ≤ κ := fun u => by
    rw [he, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg u)]
    exact (mul_le_of_le_one_right (abs_nonneg ε) (Real.smoothTransition.le_one u)).trans hε
  have hes : ContDiff ℝ ∞ e := contDiff_const.mul Real.smoothTransition.contDiff
  refine ⟨n, m, fun _ => c, fun u j => timedPush Ψ (fun p => e u ^ 2 * τ j p.1) (a j), σ,
    ⟨fun l => (h.1.1.1 l).comp contDiff_snd.contMDiff, fun j => ?_⟩,
    fun u _ => hpar _ (heI u), ?_, ?_⟩
  · have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × ℝ => e z.1 ^ 2 * τ j z.2.1) (univ ×ˢ bandRect) :=
      (((hes.comp contDiff_fst).pow 2).mul ((hτs j).comp contDiff_snd.fst)).contDiffOn
    have h2 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel ∞ (fun z : ℝ × ℝ × ℝ => a j z.2)
        (univ ×ˢ bandRect) :=
      (h.1.2.1 j).comp contDiff_snd.contMDiff.contMDiffOn fun z hz => hz.2
    exact contMDiffOn_timedPush (X := ℝ × ℝ × ℝ) hΨ.contMDiff (q := Prod.snd)
      (T := fun z p => e z.1 ^ 2 * τ j p.1) (g := fun _ => a j) h1
      (fun z hz => mul_nonneg (sq_nonneg _) (hτ0 j _ hz.2.1)) h2
  · have e0 : ∀ j, ∀ p ∈ bandRect,
        timedPush Ψ (fun p => e 0 ^ 2 * τ j p.1) (a j) p = a j p := fun j p _ =>
      timedPush_of_eq_zero hΨ.zero _ (by simp [e])
    show (_, _) = _
    rw [bandSystemSet, bandSystemSet, arcBandSet_congr e0, bandEnds_congr e0]
  · have e1 : ∀ j, ∀ p ∈ bandRect,
        timedPush Ψ (fun p => e 1 ^ 2 * τ j p.1) (a j) p = a' j p := fun j p hp => by
      rw [show e 1 = ε by simp [e]]
      exact (ha' j p hp).symm
    show (_, _) = _
    rw [bandSystemSet, bandSystemSet, arcBandSet_congr e1, bandEnds_congr e1]

/-- Running along depends on the transversals only. -/
theorem runsAlongAt_congr {M : Type*} {n m n' m' : ℕ} {c ĉ : Fin n → ℝ × ℝ → M}
    {a â : Fin m → ℝ × ℝ → M} {c' ĉ' : Fin n' → ℝ × ℝ → M} {a' â' : Fin m' → ℝ × ℝ → M}
    {x : Fin n ⊕ Fin m} {s : ℝ} (h : RunsAlongAt c a c' a' x s)
    (e : ∀ x s, ∀ t ∈ Icc (-1 : ℝ) 1, Sum.elim ĉ â x (s, t) = Sum.elim c a x (s, t))
    (e' : ∀ x s, ∀ t ∈ Icc (-1 : ℝ) 1, Sum.elim ĉ' â' x (s, t) = Sum.elim c' a' x (s, t)) :
    RunsAlongAt ĉ â ĉ' â' x s := by
  obtain ⟨x', s', hs', w, hw, hev⟩ := h
  exact ⟨x', s', hs', w, hw, hev.mono fun s₁ h t ht => by rw [e x s₁ t ht, e' x' _ t ht, h t ht]⟩

variable [T2Space F] {ι : Type*} [Finite ι] {N M : ι → ℕ} {c : ∀ i, Fin (N i) → ℝ × ℝ → F × ℝ}
  {a : ∀ i, Fin (M i) → ℝ × ℝ → F × ℝ}

/-- **One push of several tangles.**  Parametrised tangles have the same points outside a closed set
`K` and run along each other there; they leave the boundary transversally in `K`, where one of them
has no ends.  They are moved to isotopic tangles which leave the boundary transversally and still
run along each other outside `K`; heights, ends and the transversals in `K` stay. -/
theorem exists_endPush (i₀ : ι) (h : ∀ i, IsTangleParam (𝓡∂ 2) X (c i) (a i)) {K : Set (F × ℝ)}
    (hK : IsClosed K)
    (hKb : ∀ p ∈ K, p ∈ bandSystemSet (c i₀) (a i₀) → p.1 ∉ (𝓡∂ 2).boundary F)
    (hsub : ∀ i, bandSystemSet (c i) (a i) \ K ⊆ bandSystemSet (c i₀) (a i₀))
    (hrun : ∀ i i' x, ∀ s ∈ coreDom (n := N i) (m := M i) x, core (c i) (a i) x s ∉ K →
      (core (c i) (a i) x s).1 ∉ (𝓡∂ 2).boundary F → RunsAlongAt (c i) (a i) (c i') (a i') x s)
    (htr : ∀ i j b, a i j (endTime b, 0) ∈ K →
      (arcVelocity (fun t => a i j (t, 0)) (endTime b)).1 0 ≠ 0) :
    ∃ (a' : ∀ i, Fin (M i) → ℝ × ℝ → F × ℝ) (h' : ∀ i, IsTangleParam (𝓡∂ 2) X (c i) (a' i)),
      (∀ i j b, (arcVelocity (fun t => a' i j (t, 0)) (endTime b)).1 0 ≠ 0) ∧
      (∀ i (σ : Fin (M i) → Bool → ℤˣ),
        (StatedTangle.ofParam (h i) σ).IsotopicB (StatedTangle.ofParam (h' i) σ)) ∧
      (∀ i j, ∀ p ∈ bandRect, (a' i j p).2 = (a i j p).2 ∧
        (p.1 = 0 ∨ p.1 = 1 → a' i j p = a i j p)) ∧
      (∀ i x, ∀ s ∈ coreDom (n := N i) (m := M i) x,
        core (c i) (a i) x s ∈ K ∨ core (c i) (a' i) x s ∈ K → ∀ t ∈ Icc (-1 : ℝ) 1,
          Sum.elim (c i) (a' i) x (s, t) = Sum.elim (c i) (a i) x (s, t)) ∧
      ∀ i i' x, ∀ s ∈ coreDom (n := N i) (m := M i) x, core (c i) (a' i) x s ∉ K →
        (core (c i) (a' i) x s).1 ∉ (𝓡∂ 2).boundary F →
          RunsAlongAt (c i) (a' i) (c i') (a' i') x s := by
  obtain ⟨T, τ, hTK, hTc, hTτ, hτs, hτ0, hτe, hW⟩ :=
    exists_pushTime i₀ (fun i => (h i).1) hK hKb hsub fun i => hrun i₀ i
  have hfar : ∀ b, far b 0 = endTime b := fun b => by cases b <;> simp [far, endTime]
  simp only [hfar] at hτe
  have hbI : ∀ b, endTime b ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp [endTime]
  have hb0 : ∀ b, ((endTime b, 0) : ℝ × ℝ) ∈ bandRect := fun b =>
    ⟨hbI b, by norm_num, zero_le_one⟩
  have hends : ∀ i j t, t = 0 ∨ t = 1 → τ i j t = 0 := by
    rintro i j t (rfl | rfl)
    exacts [(hτe i j false).1, (hτe i j true).1]
  -- the push
  set Q : (Σ i, Fin (M i) × Bool) → F := fun q => (a q.1 q.2.1 (endTime q.2.2, 0)).1 with hQ
  obtain ⟨V, Ψ, -, hCV, hΨ⟩ := exists_isInwardPush_of_isCompact (n := 2) (finite_range Q).isCompact
  have hs : ∀ i j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (a i j) bandRect :=
    fun i j => (h i).1.2.1 j
  set P : ℝ → F × ℝ → F × ℝ := fun ε y => (Ψ (halfLineMk (ε ^ 2 * T y), y.1), y.2) with hP
  have hPa : ∀ ε i j, ∀ p ∈ bandRect, P ε (a i j p) =
      timedPush Ψ (fun p => ε ^ 2 * τ i j p.1) (a i j) p := fun ε i j p hp => by
    simp only [hP, timedPush, hTτ i j p hp]
  have hP0 : ∀ ε y, T y = 0 → P ε y = y := fun ε y hy => by simp [hP, hy, hΨ.zero]
  -- small times
  have hpar : ∀ i, ∃ κ > 0, ∀ ε : ℝ, |ε| ≤ κ → IsTangleParam (𝓡∂ 2) X (c i)
      fun j => timedPush Ψ (fun p => ε ^ 2 * τ i j p.1) (a i j) := by
    intro i
    obtain ⟨κ, hκ, hsys⟩ := exists_pos_forall_isTangleParam_timedPush hΨ
      (C := fun _ => c i) (A := fun _ => a i)
      ⟨fun l => ((h i).1.1.1 l).comp contDiff_snd.contMDiff,
        fun j => (hs i j).comp contDiff_snd.contMDiff.contMDiffOn fun x hx => hx.2⟩
      (fun _ _ => h i) (T := fun j e p => e.1 ^ 2 * τ i j p.1)
      (fun j => ((contDiff_fst.fst.pow 2).mul
        ((hτs i j).comp contDiff_snd.fst)).contDiffOn)
      (fun j e p hp => ⟨mul_nonneg (sq_nonneg _) (hτ0 i j p.1 hp.1),
        fun he => by rw [hends i j _ he, mul_zero]⟩)
      (fun j u p _ => by simp)
    exact ⟨κ, hκ, fun ε hε => hsys ε hε 0 (left_mem_Icc.2 zero_le_one)⟩
  choose κ hκ hpar using hpar
  choose W hWc hWr hWK hW0 using hW
  have hout : ∀ i j, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ p ∈ W i j,
      timedPush Ψ (fun p => ε ^ 2 * τ i j p.1) (a i j) p ∉ K := by
    intro i j
    set G : ℝ × ℝ × ℝ → F × ℝ := fun z => timedPush Ψ (fun p => z.1 ^ 2 * τ i j p.1) (a i j) z.2
    have hG : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel ∞ G (univ ×ˢ bandRect) :=
      contMDiffOn_timedPush hΨ.contMDiff (q := Prod.snd) (T := fun z p => z.1 ^ 2 * τ i j p.1)
        (g := fun _ => a i j) ((contDiff_fst.pow 2).mul
          ((hτs i j).comp contDiff_snd.fst)).contDiffOn
        (fun z hz => mul_nonneg (sq_nonneg _) (hτ0 i j _ hz.2.1))
        ((hs i j).comp contDiff_snd.contMDiff.contMDiffOn fun z hz => hz.2)
    have hZ : IsCompact (Icc (-1 : ℝ) 1 ×ˢ W i j ∩ G ⁻¹' K) :=
      (isCompact_Icc.prod (hWc i j)).of_isClosed_subset
        ((hG.continuousOn.mono fun z hz => ⟨mem_univ _, hWr i j hz.2⟩).preimage_isClosed_of_isClosed
          (isCompact_Icc.prod (hWc i j)).isClosed hK) inter_subset_left
    have h0 : (0 : ℝ) ∉ Prod.fst '' (Icc (-1 : ℝ) 1 ×ˢ W i j ∩ G ⁻¹' K) := by
      rintro ⟨⟨e, p⟩, ⟨⟨-, hp⟩, hk⟩, rfl : e = 0⟩
      refine hWK i j p hp ?_
      have e : G (0, p) = a i j p := timedPush_of_eq_zero hΨ.zero _ (by simp)
      exact e ▸ hk
    filter_upwards [(hZ.image continuous_fst).isClosed.isOpen_compl.mem_nhds h0,
      Icc_mem_nhds (a := (-1 : ℝ)) (b := 1) (by norm_num) (by norm_num)] with ε hε hε1 p hp hk
    exact hε ⟨(ε, p), ⟨⟨hε1, hp⟩, hk⟩, rfl⟩
  obtain ⟨ε, ⟨hεκ, hεout⟩, hε⟩ : ∃ ε : ℝ, ((∀ i, |ε| ≤ κ i) ∧ ∀ i j, ∀ p ∈ W i j,
      timedPush Ψ (fun p => ε ^ 2 * τ i j p.1) (a i j) p ∉ K) ∧ 0 < ε := by
    have h1 : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i, |ε| ≤ κ i := eventually_all.2 fun i =>
      ((continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually (eventually_le_nhds (hκ i)))
    exact (((h1.and (eventually_all.2 fun i => eventually_all.2 fun j => hout i j)).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  have hK0 : ∀ i j, ∀ p ∈ bandRect, a i j p ∈ K ∨ P ε (a i j p) ∈ K → τ i j p.1 = 0 := by
    rintro i j p hp (hk | hk)
    · rw [← hTτ i j p hp, hTK _ hk]
    · refine hW0 i j p hp fun hpW => hεout i j p hpW ?_
      rwa [← hPa ε i j p hp]
  have h' : ∀ i, IsTangleParam (𝓡∂ 2) X (c i) fun j => P ε ∘ a i j := fun i =>
    (hpar i ε (hεκ i)).congr_arcs fun j p hp => hPa ε i j p hp
  refine ⟨fun i j => P ε ∘ a i j, h', fun i j b => ?_, fun i σ => ?_, fun i j p hp => ⟨rfl,
    fun he => hP0 ε _ ((hTτ i j p hp).trans (hends i j _ he))⟩, ?_, ?_⟩
  · have hd : fderivWithin ℝ (fun p : ℝ × ℝ => ε ^ 2 * τ i j p.1) bandRect (endTime b, 0) (1, 0) =
        ε ^ 2 * deriv (τ i j) (endTime b) := by
      have h1 : HasFDerivAt (fun p : ℝ × ℝ => ε ^ 2 * τ i j p.1)
          ((ε ^ 2 * deriv (τ i j) (endTime b)) • ContinuousLinearMap.fst ℝ ℝ ℝ) (endTime b, 0) := by
        have h2 : HasDerivAt (τ i j) (deriv (τ i j) (endTime b)) ((endTime b, 0) : ℝ × ℝ).1 :=
          ((hτs i j).differentiable (by simp) _).hasDerivAt
        exact (((h2.comp_hasFDerivAt _ hasFDerivAt_fst).const_mul _).congr_fderiv
          (by rw [smul_smul]))
      rw [h1.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_bandRect _ (hb0 b))]
      simp
    have hbd : a i j (endTime b, 0) ∈ thickeningModel.boundary (F × ℝ) :=
      ((h i).1.2.2.2.2.1 j _ (hb0 b)).2 (by cases b <;> simp [endTime])
    rw [ModelWithCorners.boundary_of_boundaryless_right] at hbd
    have hc : arcVelocity (fun t => (P ε ∘ a i j) (t, 0)) (endTime b) = arcVelocity
        (fun t => timedPush Ψ (fun p => ε ^ 2 * τ i j p.1) (a i j) (t, 0)) (endTime b) :=
      DFunLike.congr_fun (mfderivWithin_congr (I := 𝓘(ℝ)) (I' := thickeningModel)
        (f₁ := fun t => (P ε ∘ a i j) (t, 0))
        (f := fun t => timedPush Ψ (fun p => ε ^ 2 * τ i j p.1) (a i j) (t, 0))
        (fun t ht => hPa ε i j (t, 0) ⟨ht, by norm_num, zero_le_one⟩) (hPa ε i j _ (hb0 b))) (1 : ℝ)
    rw [hc]
    refine arcVelocity_timedPush_ne_zero hΨ (hs i j) (T := fun p => ε ^ 2 * τ i j p.1)
      (contDiff_const.mul ((hτs i j).comp contDiff_fst)).contDiffOn
      (fun q hq => mul_nonneg (sq_nonneg _) (hτ0 i j _ hq.1)) hbd.1
      (hCV ⟨⟨i, j, b⟩, rfl⟩) (by rw [(hτe i j b).1, mul_zero]) ?_
    rw [hd]
    by_cases hk : a i j (endTime b, 0) ∈ K
    · exact Or.inr ⟨by rw [(hτe i j b).2.2 hk, mul_zero], htr i j b hk⟩
    · refine Or.inl ?_
      have := mul_pos (pow_pos hε 2) ((hτe i j b).2.1 hk)
      linarith
  · exact isotopicB_push hΨ (h i) (hτs i) (hτ0 i) (hpar i) (hεκ i) (h' i)
      (fun j p hp => hPa ε i j p hp) σ
  · rintro i (l | j) s hs' hk t ht
    · rfl
    · have hk' := hK0 i j (s, 0) ⟨hs', by norm_num, zero_le_one⟩ hk
      exact hP0 ε _ ((hTτ i j (s, t) ⟨hs', ht⟩).trans hk')
  · intro i i' x s hs' hk hbd
    have hcore : core (c i) (a i) x s ∉ K ∧ (core (c i) (a i) x s).1 ∉ (𝓡∂ 2).boundary F := by
      rcases x with l | j
      · exact ⟨hk, hbd⟩
      · have hp : ((s, 0) : ℝ × ℝ) ∈ bandRect := ⟨hs', by norm_num, zero_le_one⟩
        have fix : τ i j s = 0 → core (c i) (fun j => P ε ∘ a i j) (Sum.inr j) s =
            core (c i) (a i) (Sum.inr j) s := fun h0 => hP0 ε _ ((hTτ i j _ hp).trans h0)
        refine ⟨fun hk' => hk ?_, fun hb' => hbd ?_⟩
        · rw [fix (hK0 i j _ hp (Or.inl hk'))]
          exact hk'
        · rw [fix (hends i j s (((h i).1.2.2.2.2.1 j _ hp).1 (by
            rw [ModelWithCorners.boundary_of_boundaryless_right]
            exact ⟨hb', mem_univ _⟩)))]
          exact hb'
    have fixc : ∀ i x, ∀ s, ∀ t ∈ Icc (-1 : ℝ) 1, Sum.elim (c i) (fun j => P ε ∘ a i j) x (s, t) =
        Sum.elim (fun l => P ε ∘ c i l) (fun j => P ε ∘ a i j) x (s, t) := by
      rintro i (l | j) s t ht
      · exact (hP0 ε _ (hTc i _ ⟨l, s, t, abs_le.2 ht, rfl⟩)).symm
      · rfl
    exact runsAlongAt_congr ((hrun i i' x s hs' hcore.1 hcore.2).comp_left (P ε)) (fixc i) (fixc i')

end Published3.Links.Tangles
