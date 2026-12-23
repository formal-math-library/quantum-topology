/-
The blackboard numbers of a tangle along a family of tangles: they are integers, they are the
framing numbers and self-linking numbers of a tangle in the blackboard framing, and they do not
change as long as the projection of the component stays an immersion.
-/
import Canon.Lemmas.Tangle.BoardNumber
import Canon.Lemmas.Tangle.DefectFinite
import Canon.Lemmas.Tangle.MorseEvents

/-!
# Invariance of the blackboard numbers

The blackboard number `TangleB.boardNumber T κ` of a component of a tangle whose projection to the
plane is an immersion is the framing number, or the self-linking number, of the component in the
blackboard framing. This file shows how these numbers behave along a smooth family of tangles.

* `TangleB.boardNumber_of_isBlackboard`: for a framed tangle in the blackboard framing they are
  its framing numbers and self-linking numbers.
* `TangleB.exists_int_boardNumber`: they are integers.
* `TangleB.boardNumber_eq_of_forall_deriv_projCurve_ne_zero`: the blackboard number of a
  component is the same at two times at which the projections of the tangles are immersions, if
  the projection of the component has no cusp at the times in between.
* `TangleB.boardNumber_eq_of_forall_isProjImmersed`: the blackboard numbers are constant along a
  family whose projections are immersions.
* `TangleB.boardNumber_eq_of_framed_family`: the two ends of a family of framed tangles, both in
  the blackboard framing, have the same blackboard numbers.
* `TangleB.IsProjImmersed.eventually`, `TangleB.HasNondegenerateDefects.isProjImmersed`,
  `TangleB.HasNondegenerateDefects.eventually_isProjImmersed`: the projection is an immersion at
  the times near a time at which it is one, at a time without cusp, and at the times near, and
  different from, a time at which the cusps are nondegenerate.
* `TangleB.IsCuspEvent.eventually_boardNumber_eq`: passing a cusp does not change the blackboard
  numbers of the components without cusp.
-/

open Set Filter Reidemeister.Smooth
open scoped Topology ContDiff

namespace TangleB

variable {a c : ℕ}

/-! ### Immersed projections -/

/-- The projection of a vector to the plane does not vanish exactly when its first or its third
coordinate does not. -/
theorem proj_ne_zero_iff (v : ℝ × ℝ × ℝ) : proj v ≠ 0 ↔ v.1 ≠ 0 ∨ v.2.2 ≠ 0 := by
  rw [Ne, proj, Prod.mk_eq_zero, not_and_or]

/-- The projection of a tangle is an immersion exactly when the velocities of its arcs and of its
closed components are nowhere parallel to the `y`-axis. -/
theorem isProjImmersed_iff (T : TangleB a c) :
    T.IsProjImmersed ↔ (∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      (deriv (T.arc i) t).1 ≠ 0 ∨ (deriv (T.arc i) t).2.2 ≠ 0) ∧
      ∀ j t, (deriv (T.circle j) t).1 ≠ 0 ∨ (deriv (T.circle j) t).2.2 ≠ 0 := by
  constructor
  · intro h
    exact ⟨fun i t ht => (proj_ne_zero_iff _).1 (h _ (Or.inl ⟨i, t, ht, rfl⟩)),
      fun j t => (proj_ne_zero_iff _).1 (h _ (Or.inr ⟨j, t, rfl⟩))⟩
  · rintro ⟨h₁, h₂⟩ j (⟨i, t, ht, rfl⟩ | ⟨k, t, rfl⟩)
    · exact (proj_ne_zero_iff _).2 (h₁ i t ht)
    · exact (proj_ne_zero_iff _).2 (h₂ k t)

/-- The projection of a member of a family of tangles is an immersion exactly when the
projections of its components have no cusp. -/
theorem isProjImmersed_iff_forall_deriv_projCurve (G : ℝ → TangleB a c) (u : ℝ) :
    (G u).IsProjImmersed ↔ ∀ k, ∀ t ∈ familyDomain k, deriv (projCurve G k u) t ≠ 0 := by
  constructor
  · intro h k t ht
    rw [deriv_projCurve]
    exact h _ ((mem_jets_iff_familyCurve G u).2 ⟨k, t, ht, rfl⟩)
  · intro h j hj
    obtain ⟨k, t, ht, rfl⟩ := (mem_jets_iff_familyCurve G u).1 hj
    rw [← deriv_projCurve]
    exact h k t ht

/-- The projection of a component has no cusp if it has none at the parameters of the unit
interval. -/
theorem forall_deriv_projCurve_ne_zero_of_forall_mem_Icc (G : ℝ → TangleB a c)
    (k : Fin a ⊕ Fin c) (u : ℝ) (h : ∀ t ∈ Icc (0 : ℝ) 1, deriv (projCurve G k u) t ≠ 0) :
    ∀ t ∈ familyDomain k, deriv (projCurve G k u) t ≠ 0 := by
  intro t ht
  cases k with
  | inl i => exact h t ht
  | inr j =>
    have h1 := h (Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    rw [deriv_projCurve] at h1 ⊢
    rwa [show familyCurve G (Sum.inr j) u = (G u).circle j from rfl, deriv_circle_fract] at h1

/-- A component whose projection has no cusp at a time has none at the nearby times. -/
theorem eventually_forall_deriv_projCurve_ne_zero {G : ℝ → TangleB a c} (hG : IsSmoothFamily G)
    {e : ℝ} {k : Fin a ⊕ Fin c} (h : ∀ t ∈ familyDomain k, deriv (projCurve G k e) t ≠ 0) :
    ∀ᶠ u in 𝓝 e, ∀ t ∈ familyDomain k, deriv (projCurve G k u) t ≠ 0 := by
  have hc : Continuous (cuspMap (projCurve G k)) :=
    (contDiff_cuspMap (hG.contDiff_projCurve k)).continuous
  have h1 : ∀ᶠ u in 𝓝 e, ∀ t ∈ Icc (0 : ℝ) 1, deriv (projCurve G k u) t ≠ 0 :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun t ht =>
      hc.continuousAt.eventually_ne (h t (mem_familyDomain_of_mem_Icc k ht))
  filter_upwards [h1] with u hu
  exact forall_deriv_projCurve_ne_zero_of_forall_mem_Icc G k u hu

/-- Immersed projections persist: if the projection of a member of a smooth family of tangles is
an immersion, so are the projections of the members at the nearby times. -/
theorem IsProjImmersed.eventually {G : ℝ → TangleB a c} (hG : IsSmoothFamily G) {e : ℝ}
    (h : (G e).IsProjImmersed) : ∀ᶠ u in 𝓝 e, (G u).IsProjImmersed := by
  simp only [isProjImmersed_iff_forall_deriv_projCurve] at h ⊢
  exact eventually_all.2 fun k => eventually_forall_deriv_projCurve_ne_zero hG (h k)

/-- At a time at which the defects of the projection are nondegenerate and no cusp event
happens, the projection is an immersion. -/
theorem HasNondegenerateDefects.isProjImmersed {G : ℝ → TangleB a c} {e : ℝ}
    (hd : HasNondegenerateDefects G e) (h : ¬ ∃ κ t₀, IsCuspEvent G e κ t₀) :
    (G e).IsProjImmersed := by
  rw [isProjImmersed_iff_forall_deriv_projCurve]
  intro k t ht h0
  exact h ⟨k, t, ht, h0, (hd.cusp k t ht h0).1, (hd.cusp k t ht h0).2,
    fun k' t' ht' hp => hd.cusp_alone k t k' t' ht ht' h0 hp⟩

/-- Near a time at which the cusps of the projection are nondegenerate, and different from it,
the projections are immersions. -/
theorem HasNondegenerateDefects.eventually_isProjImmersed {G : ℝ → TangleB a c}
    (hG : IsSmoothFamily G) {e : ℝ} (hd : HasNondegenerateDefects G e) :
    ∀ᶠ u in 𝓝[≠] e, (G u).IsProjImmersed := by
  simp only [isProjImmersed_iff_forall_deriv_projCurve]
  refine eventually_all.2 fun k => ?_
  have hsm : ContDiff ℝ ∞ (cuspMap (projCurve G k)) :=
    contDiff_cuspMap (hG.contDiff_projCurve k)
  have h1 : ∀ᶠ u in 𝓝 e, ∀ t ∈ Icc (0 : ℝ) 1, u ≠ e → deriv (projCurve G k u) t ≠ 0 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have key := eventually_ne_zero_of_injective_fderiv (f := cuspMap (projCurve G k))
      (z := (e, t)) ((hsm.differentiable (by simp)) (e, t))
      fun h0 => (hd.cusp k t (mem_familyDomain_of_mem_Icc k ht) h0).1
    filter_upwards [eventually_nhdsWithin_iff.1 key] with z hz hne
    exact hz fun hze => hne (by rw [hze])
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds h1, self_mem_nhdsWithin] with u hu hne
  exact forall_deriv_projCurve_ne_zero_of_forall_mem_Icc G k u fun t ht => hu t ht hne

/-- At the time of a cusp whose defects are nondegenerate, the projections of the components
other than that of the cusp have no cusp. -/
theorem IsCuspEvent.forall_deriv_projCurve_ne_zero {G : ℝ → TangleB a c} {e : ℝ}
    (hd : HasNondegenerateDefects G e) {κ : Fin a ⊕ Fin c} {t₀ : ℝ} (h : IsCuspEvent G e κ t₀)
    {κ' : Fin a ⊕ Fin c} (hκ : κ' ≠ κ) :
    ∀ t ∈ familyDomain κ', deriv (projCurve G κ' e) t ≠ 0 := by
  intro t ht h0
  have hx : projCurve G κ' e t = projCurve G κ e t₀ :=
    hd.unique _ _ (Or.inl ⟨κ', t, ht, rfl, h0⟩) (Or.inl ⟨κ, t₀, h.mem, rfl, h.deriv_eq_zero⟩)
  exact hκ (sameParam_of_familyCurve_eq G e ht h.mem (h.alone κ' t ht hx)).1

end TangleB

namespace FramedTangleB

variable {a c : ℕ}

/-- **The self-linking number is an integer.** The Gauss linking integral of a closed component
of a framed tangle with its small push-offs along the framing is an integer multiple of `4π`. -/
theorem exists_int_selfLinking (T : FramedTangleB a c) (j : Fin c) :
    ∃ n : ℤ, T.selfLinking j = n := by
  obtain ⟨ε₀, hε₀, hne⟩ := T.exists_forall_circle_ne_pushOff j
  have h₁ : ContDiff ℝ 1 (T.circle j) := (T.circle_contDiff j).of_le (by exact_mod_cast le_top)
  have h₂ : ContDiff ℝ 1 (T.circleFrame j) :=
    (T.circleFrame_contDiff j).of_le (by exact_mod_cast le_top)
  obtain ⟨n, hn⟩ := GaussLinking.exists_int_gaussLinking h₁ (h₁.add (h₂.const_smul ε₀))
    (T.circle_periodic j)
    (fun t => by
      show T.circle j (t + 1) + ε₀ • T.circleFrame j (t + 1) = _
      rw [T.circle_periodic j t, T.circleFrame_periodic j t])
    (hne ε₀ ⟨hε₀, le_rfl⟩)
  refine ⟨n, ?_⟩
  rw [T.selfLinking_eq_pushOffLinking j hε₀ hne, pushOffLinking, hn]
  have hpi := Real.pi_pos
  field_simp

end FramedTangleB

namespace TangleB

variable {a c : ℕ}

/-! ### The blackboard numbers -/

/-- The blackboard numbers of a tangle whose projection is an immersion are the framing numbers
and the self-linking numbers of its blackboard framing. -/
theorem boardNumber_of_isProjImmersed {T : TangleB a c} (h : T.IsProjImmersed)
    (κ : Fin a ⊕ Fin c) :
    boardNumber T κ = Sum.elim
      (FramedTangleB.blackboard T ((isProjImmersed_iff T).1 h).1
        ((isProjImmersed_iff T).1 h).2).framingNumber
      (FramedTangleB.blackboard T ((isProjImmersed_iff T).1 h).1
        ((isProjImmersed_iff T).1 h).2).selfLinking κ := by
  rw [boardNumber, dif_pos ((isProjImmersed_iff T).1 h)]

/-- The blackboard numbers of a tangle whose projection is not an immersion are `0`. -/
theorem boardNumber_of_not_isProjImmersed {T : TangleB a c} (h : ¬ T.IsProjImmersed)
    (κ : Fin a ⊕ Fin c) : boardNumber T κ = 0 := by
  rw [boardNumber, dif_neg fun h' => h ((isProjImmersed_iff T).2 h')]

/-- The projection of a framed tangle in the blackboard framing is an immersion. -/
theorem isProjImmersed_of_isBlackboard {T : FramedTangleB a c} (hT : T.IsBlackboard) :
    T.toTangleB.IsProjImmersed := by
  have key : ∀ v : ℝ × ℝ × ℝ, v ≠ 0 → (∀ r : ℝ, ((0, -1, 0) : ℝ × ℝ × ℝ) ≠ r • v) →
      v.1 ≠ 0 ∨ v.2.2 ≠ 0 := by
    intro v hv h
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    have hy : v.2.1 ≠ 0 := fun hy => hv (Prod.ext hcon.1 (Prod.ext hy hcon.2))
    refine h (-1 / v.2.1) (Prod.ext ?_ (Prod.ext ?_ ?_))
    · simp [hcon.1]
    · simp [hy]
    · simp [hcon.2]
  refine (isProjImmersed_iff _).2 ⟨fun i t ht => key _ (T.arc_deriv_ne_zero i t ht) fun r => ?_,
    fun j t => key _ (T.circle_deriv_ne_zero j t) fun r => ?_⟩
  · rw [← hT.1 i t ht]
    exact T.arcFrame_not_tangent i t ht r
  · rw [← hT.2 j t]
    exact T.circleFrame_not_tangent j t r

/-- For a framed tangle in the blackboard framing the blackboard numbers of the underlying tangle
are the framing numbers of the arcs and the self-linking numbers of the closed components. -/
theorem boardNumber_of_isBlackboard {T : FramedTangleB a c} (hT : T.IsBlackboard) :
    (∀ i, boardNumber T.toTangleB (Sum.inl i) = T.framingNumber i) ∧
      ∀ j, boardNumber T.toTangleB (Sum.inr j) = T.selfLinking j := by
  have him := isProjImmersed_of_isBlackboard hT
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rw [boardNumber_of_isProjImmersed him]
    exact FramedTangleB.framingNumber_eq_of_arc_family (T := T) (i := i)
      (γ := fun _ => T.arc i) (ν := fun _ => T.arcFrame i)
      (((T.arc_contDiff i).of_le (by exact_mod_cast le_top)).comp contDiff_snd)
      (((T.arcFrame_contDiff i).of_le (by exact_mod_cast le_top)).comp contDiff_snd)
      (fun _ _ => T.isFramedArc i) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      fun t ht => hT.1 i t ht
  · rw [boardNumber_of_isProjImmersed him]
    exact FramedTangleB.selfLinking_eq_of_circle_comp (ψ := id) contDiff_id (fun _ => rfl)
      (fun _ => rfl) fun t => (hT.2 j t).symm

/-- The blackboard numbers are integers: framing numbers and self-linking numbers are, and the
value `0` for a tangle whose projection is not an immersion is one. -/
theorem exists_int_boardNumber (T : TangleB a c) (κ : Fin a ⊕ Fin c) :
    ∃ n : ℤ, boardNumber T κ = n := by
  by_cases h : T.IsProjImmersed
  · rw [boardNumber_of_isProjImmersed h]
    cases κ with
    | inl i => exact FramedTangleB.exists_int_framingNumber _ i
    | inr j => exact FramedTangleB.exists_int_selfLinking _ j
  · exact ⟨0, by rw [boardNumber_of_not_isProjImmersed h, Int.cast_zero]⟩

/-- An arc of a tangle whose velocity is nowhere parallel to the `y`-axis is a framed arc with
the constant field `(0, -1, 0)`. -/
theorem isFramedArc_depth (T : TangleB a c) (i : Fin a)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, (deriv (T.arc i) t).1 ≠ 0 ∨ (deriv (T.arc i) t).2.2 ≠ 0) :
    GaussLinking.IsFramedArc (T.arc i) fun _ => (0, -1, 0) := by
  have hy : ∀ {s : ℝ}, s = 0 ∨ s = 1 → (T.arc i s).2.1 = 0 := by
    rintro s (rfl | rfl)
    · exact (T.arc_zero_mem i).2.2.1
    · exact (T.arc_one_mem i).2.2.1
  refine ⟨fun s hs t ht hst => (T.arc_injective i i s hs t ht hst).2, fun t ht => ?_,
    rfl, rfl, hy (Or.inl rfl), hy (Or.inr rfl),
    fun t ht => abs_lt.2 (T.arc_snd_fst_mem_Ioo i ht), fun t ht e he e1 e3 => ?_⟩
  · exact (LinearIndependent.pair_iff' (T.arc_deriv_ne_zero i t ht)).2 fun r hr =>
      depth_ne_smul (h t ht) r hr.symm
  · have hem : e ∈ Icc (0 : ℝ) 1 := by rcases he with rfl | rfl <;> simp
    have ht01 : t = 0 ∨ t = 1 := by
      rcases T.arc_end_snd_snd i he with h | h
      · exact T.eq_zero_or_eq_one_of_arc_snd_snd_eq_zero i ht (e3.trans h)
      · exact T.eq_zero_or_eq_one_of_arc_snd_snd_eq_height i ht (e3.trans h)
    exact (T.arc_injective i i t ht e hem
      (Prod.ext e1 (Prod.ext ((hy ht01).trans (hy he).symm) e3))).2

/-- Along a family of tangles the blackboard number of a component is the same at two times at
which the projections of the tangles are immersions, if the projection of the component has no
cusp at the times in between. The other components may have cusps in between, and the end
points may move. -/
theorem boardNumber_eq_of_forall_deriv_projCurve_ne_zero {G : ℝ → TangleB a c}
    (hG : IsSmoothFamily G) {u u' : ℝ} (hu : (G u).IsProjImmersed)
    (hu' : (G u').IsProjImmersed) {κ : Fin a ⊕ Fin c}
    (h : ∀ v ∈ uIcc u u', ∀ t ∈ familyDomain κ, deriv (projCurve G κ v) t ≠ 0) :
    boardNumber (G u) κ = boardNumber (G u') κ := by
  rw [boardNumber_of_isProjImmersed hu, boardNumber_of_isProjImmersed hu']
  have hv : ∀ v ∈ uIcc u u', ∀ t ∈ familyDomain κ,
      (deriv (familyCurve G κ v) t).1 ≠ 0 ∨ (deriv (familyCurve G κ v) t).2.2 ≠ 0 := by
    intro v hv t ht
    have := h v hv t ht
    rwa [deriv_projCurve, proj_ne_zero_iff] at this
  cases κ with
  | inl i =>
    have hπ : ContDiff ℝ ∞ fun p : ℝ × ℝ => (u + p.1 * (u' - u), p.2) :=
      (contDiff_const.add (contDiff_fst.mul contDiff_const)).prodMk contDiff_snd
    refine (FramedTangleB.framingNumber_eq_of_arc_family
      (γ := fun s => (G (u + s * (u' - u))).arc i) (ν := fun _ _ => (0, -1, 0))
      (((hG.2.2.1 i).comp hπ).of_le (by exact_mod_cast le_top)) contDiff_const
      (fun s hs => isFramedArc_depth _ i
        (hv _ ((convex_uIcc u u').add_smul_sub_mem left_mem_uIcc right_mem_uIcc hs)))
      ?_ ?_ ?_ ?_).symm
    · intro t _
      simp
    · intro t _
      simp
    · intro t _
      simp
    · intro t _
      simp
  | inr j =>
    obtain ⟨ε₀, hε₀, hε⟩ := FramedTangleB.exists_forall_gaussLinking_pushOff_eq
      (γ := fun v t => (G v).circle j t) (ν := fun _ _ => (0, -1, 0))
      (a := min u u') (b := max u u')
      (contDiff_infty.1 (hG.2.2.2 j) 2) contDiff_const
      (fun v => (G v).circle_periodic j) (fun _ _ => rfl)
      (fun v _ => (G v).circle_deriv_ne_zero j)
      (fun v _ t t' e => by
        obtain ⟨n, hn⟩ := ((G v).circle_eq_imp e).2
        exact ⟨-n, by push_cast; linarith⟩)
      (fun v hv' t r => depth_ne_smul (hv v hv' t (mem_univ t)) r)
    refine FramedTangleB.selfLinking_eq_of_eventually_eq ?_
    filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε'
    exact congrArg (· / (4 * Real.pi)) (hε ε hε' u ⟨min_le_left _ _, le_max_left _ _⟩ u'
      ⟨min_le_right _ _, le_max_right _ _⟩)

/-- The blackboard numbers are constant along a family of tangles whose projections are
immersions. -/
theorem boardNumber_eq_of_forall_isProjImmersed {G : ℝ → TangleB a c} (hG : IsSmoothFamily G)
    (_hE : HasFixedEnds G) {u u' : ℝ} (h : ∀ v ∈ uIcc u u', (G v).IsProjImmersed)
    (κ : Fin a ⊕ Fin c) : boardNumber (G u) κ = boardNumber (G u') κ :=
  boardNumber_eq_of_forall_deriv_projCurve_ne_zero hG (h u left_mem_uIcc) (h u' right_mem_uIcc)
    fun v hv => (isProjImmersed_iff_forall_deriv_projCurve G v).1 (h v hv) κ

/-- The two ends of a family of framed tangles with fixed end points, both in the blackboard
framing, have the same blackboard numbers; the framings in between are arbitrary. -/
theorem boardNumber_eq_of_framed_family {F : ℝ → FramedTangleB a c}
    (hF : FramedTangleB.IsSmoothFamily F) (_hE : HasFixedEnds fun u => (F u).toTangleB)
    (h0 : (F 0).IsBlackboard) (h1 : (F 1).IsBlackboard) (κ : Fin a ⊕ Fin c) :
    boardNumber (F 0).toTangleB κ = boardNumber (F 1).toTangleB κ := by
  cases κ with
  | inl i =>
    rw [(boardNumber_of_isBlackboard h0).1, (boardNumber_of_isBlackboard h1).1]
    exact (FramedTangleB.framingNumber_eq_of_family F i (hF.1.2.2.1 i) (hF.2.1 i) 0 1).symm
  | inr j =>
    rw [(boardNumber_of_isBlackboard h0).2, (boardNumber_of_isBlackboard h1).2]
    exact hF.selfLinking_eq j 0 1

/-- Passing a cusp does not change the blackboard numbers of the other components: at the times
near the time of a cusp event, and different from it, the blackboard number of a component
other than that of the cusp is one and the same integer. -/
theorem IsCuspEvent.eventually_boardNumber_eq {G : ℝ → TangleB a c} (hG : IsSmoothFamily G)
    (_hE : HasFixedEnds G) {e : ℝ} (hd : HasNondegenerateDefects G e) {κ : Fin a ⊕ Fin c}
    {t₀ : ℝ} (h : IsCuspEvent G e κ t₀) {κ' : Fin a ⊕ Fin c} (hκ : κ' ≠ κ) :
    ∃ b : ℤ, ∀ᶠ u in 𝓝[≠] e, boardNumber (G u) κ' = b := by
  have h1 := eventually_nhdsWithin_iff.1 (hd.eventually_isProjImmersed hG)
  have h2 := eventually_forall_deriv_projCurve_ne_zero hG
    (h.forall_deriv_projCurve_ne_zero hd hκ)
  obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
  have hu₀ : dist (e + δ / 2) e < δ := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  obtain ⟨b, hb⟩ := exists_int_boardNumber (G (e + δ / 2)) κ'
  refine ⟨b, ?_⟩
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun u hu hne => ?_⟩
  rw [← hb]
  refine boardNumber_eq_of_forall_deriv_projCurve_ne_zero hG ((H hu).1 hne)
    ((H hu₀).1 (by simp [hδ.ne'])) fun v hv => (H ?_).2
  exact (convex_ball e δ).ordConnected.uIcc_subset hu hu₀ hv

end TangleB
