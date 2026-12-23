import Canon.Other.Proofs.Lemmas.Manifold.Morse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Compactness.Compact

/-!
# Pushing down below a level

Finitely many pushes supported in charts lower a function at all points of a compact set without
critical points, never raise it, and leave a given closed set fixed. So a deformation carries the
sublevel slightly above a level below that level, except into a given open set containing its
critical points. No flow is needed.
-/

noncomputable section

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {g : M → ℝ} {F : Set M}

/-- A deformation that never raises `g`, fixes `F`, and strictly lowers `g` at each point that it
finally moves. -/
structure IsPush (g : M → ℝ) (F : Set M) (Φ : C(M × ℝ, M)) : Prop where
  /-- It starts at the identity. -/
  apply_zero : ∀ x, Φ (x, 0) = x
  /-- It never raises the function. -/
  le : ∀ x t, g (Φ (x, t)) ≤ g x
  /-- Points finally moved are lowered. -/
  eq_or_lt : ∀ x, Φ (x, 1) = x ∨ g (Φ (x, 1)) < g x
  /-- The set is fixed. -/
  fixed : ∀ x ∈ F, ∀ t, Φ (x, t) = x

theorem isPush_fst : IsPush g F ⟨Prod.fst, continuous_fst⟩ :=
  ⟨fun _ ↦ rfl, fun _ _ ↦ le_rfl, fun _ ↦ Or.inl rfl, fun _ _ _ ↦ rfl⟩

/-- Two pushes one after the other make a push lowering every point that one of them lowers. -/
theorem IsPush.exists_comp {Φ Ψ : C(M × ℝ, M)} (hΦ : IsPush g F Φ) (hΨ : IsPush g F Ψ) :
    ∃ Θ : C(M × ℝ, M), IsPush g F Θ ∧
      ∀ x, g (Φ (x, 1)) < g x ∨ g (Ψ (x, 1)) < g x → g (Θ (x, 1)) < g x := by
  refine ⟨⟨fun p ↦ Φ (Ψ p, p.2), by fun_prop⟩, ⟨fun x ↦ ?_, fun x t ↦ ?_, fun x ↦ ?_,
    fun x hx t ↦ ?_⟩, fun x h ↦ ?_⟩
  · show Φ (Ψ (x, 0), 0) = x
    rw [hΨ.apply_zero, hΦ.apply_zero]
  · exact (hΦ.le _ t).trans (hΨ.le x t)
  · show Φ (Ψ (x, 1), 1) = x ∨ g (Φ (Ψ (x, 1), 1)) < g x
    rcases hΨ.eq_or_lt x with h | h
    · rw [h]; exact hΦ.eq_or_lt x
    · exact Or.inr ((hΦ.le _ 1).trans_lt h)
  · show Φ (Ψ (x, t), t) = x
    rw [hΨ.fixed x hx, hΦ.fixed x hx]
  · show g (Φ (Ψ (x, 1), 1)) < g x
    rcases hΨ.eq_or_lt x with hx | hx
    · rw [hx]
      rcases h with h | h
      · exact h
      · rw [hx] at h; exact absurd h (lt_irrefl _)
    · exact (hΦ.le _ 1).trans_lt hx

/-- Along a vector of negative derivative the values do not rise, and fall on a segment of positive
length. -/
theorem add_smul_le {G : E → ℝ} {z v : E} {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ r ∈ Icc (0 : ℝ) s, DifferentiableAt ℝ G (z + r • v) ∧ fderiv ℝ G (z + r • v) v < 0) :
    G (z + s • v) ≤ G z ∧ (0 < s → G (z + s • v) < G z) := by
  have hd : ∀ r ∈ Icc (0 : ℝ) s,
      HasDerivAt (fun r : ℝ ↦ G (z + r • v)) (fderiv ℝ G (z + r • v) v) r := fun r hr ↦
    (h r hr).1.hasFDerivAt.comp_hasDerivAt r
      (by simpa using ((hasDerivAt_id r).smul_const v).const_add z)
  have hm := strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 s)
    (fun r hr ↦ (hd r hr).continuousAt.continuousWithinAt)
    (fun r hr ↦ (hd r (interior_subset hr)).hasDerivWithinAt)
    fun r hr ↦ (h r (interior_subset hr)).2
  have key : 0 < s → G (z + s • v) < G z := fun hpos ↦ by
    simpa using hm (left_mem_Icc.2 hs) (right_mem_Icc.2 hs) hpos
  exact ⟨hs.eq_or_lt.elim (fun e ↦ by simp [← e]) fun h ↦ (key h).le, key⟩

variable [T2Space M]

/-- Near a point that is not critical some push lowers all points. -/
theorem exists_push_nhds [FiniteDimensional ℝ E] (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g) (hF : IsClosed F)
    {x : M} (hxF : x ∉ F) (hint : I.IsInteriorPoint x) (hx : ¬ IsCriticalPoint I g x) :
    ∃ Φ, IsPush g F Φ ∧ ∀ᶠ y in 𝓝 x, g (Φ (y, 1)) < g y := by
  classical
  set φ := extChartAt I x
  set p := φ x
  set G := g ∘ φ.symm
  have h2 : ContMDiffAt I 𝓘(ℝ, ℝ) 2 g x := hg.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
  have hG : ContDiffAt ℝ 2 G p := contDiffAt_comp_extChartAt_symm hint h2
  obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ G p v < 0 := by
    by_contra hno
    push Not at hno
    refine hx ((isCriticalPoint_iff_fderiv_eq_zero hint (h2.mdifferentiableAt (by simp))).2 ?_)
    ext v
    have h1 := hno v
    have h3 := hno (-v)
    rw [map_neg] at h3
    show fderiv ℝ G p v = 0
    linarith
  have htarget : φ.target ∈ 𝓝 p := by
    have := extChartAt_target_mem_nhdsWithin (I := I) x
    rwa [nhdsWithin_eq_nhds.2 (range_mem_nhds_isInteriorPoint hint)] at this
  have hev : ∀ᶠ z in 𝓝 p,
      z ∈ φ.target ∧ φ.symm z ∉ F ∧ DifferentiableAt ℝ G z ∧ fderiv ℝ G z v < 0 := by
    have hc : ContinuousAt (fun z ↦ fderiv ℝ G z v) p :=
      ((hG.fderiv_right (m := 1) le_rfl).continuousAt).clm_apply continuousAt_const
    filter_upwards [htarget, (continuousAt_extChartAt_symm (I := I) x).preimage_mem_nhds
      (hF.isOpen_compl.mem_nhds (by simpa [extChartAt_to_inv] using hxF)),
      hG.eventually (by simp), hc.eventually (gt_mem_nhds hv)] with z h1 h2 h3 h4
    exact ⟨h1, h2, h3.differentiableAt (by simp), h4⟩
  obtain ⟨ρ, hρ, hball⟩ := nhds_basis_closedBall.eventually_iff.1 hev
  set κ := (‖v‖ + 1)⁻¹
  have hκ : 0 < κ := by positivity
  have hκv : κ * ‖v‖ ≤ 1 := by
    show (‖v‖ + 1)⁻¹ * ‖v‖ ≤ 1
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  let len : E → ℝ → ℝ := fun z t ↦ (projIcc 0 1 zero_le_one t : ℝ) * (κ * max 0 (ρ - dist z p))
  have hlen0 : ∀ z t, 0 ≤ len z t := fun z t ↦ by
    have := (projIcc (0 : ℝ) 1 zero_le_one t).2.1
    positivity
  have hlen : ∀ z, z ∈ closedBall p ρ → ∀ t, ∀ r ∈ Icc 0 (len z t), z + r • v ∈ closedBall p ρ := by
    intro z hz t r hr
    rw [mem_closedBall] at hz ⊢
    have h1 : len z t ≤ κ * (ρ - dist z p) := by
      show _ * _ ≤ _
      rw [max_eq_right (by linarith)]
      exact mul_le_of_le_one_left (by nlinarith) (projIcc (0 : ℝ) 1 zero_le_one t).2.2
    have h2 : dist (z + r • v) z ≤ ρ - dist z p := by
      rw [dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1]
      have := mul_le_mul_of_nonneg_right (hr.2.trans h1) (norm_nonneg v)
      nlinarith [mul_le_mul_of_nonneg_left hκv (sub_nonneg.2 hz)]
    linarith [dist_triangle (z + r • v) z p]
  have hout : ∀ z, z ∉ closedBall p ρ → ∀ t, len z t = 0 := fun z hz t ↦ by
    rw [mem_closedBall, not_le] at hz
    simp [len, max_eq_left (show ρ - dist z p ≤ 0 by linarith)]
  let C : Set M := φ.symm '' closedBall p ρ
  have hC : IsClosed C := ((isCompact_closedBall p ρ).image_of_continuousOn
    ((continuousOn_extChartAt_symm x).mono fun z hz ↦ (hball hz).1)).isClosed
  let move : M × ℝ → M := fun q ↦
    if q.1 ∈ φ.source then φ.symm (φ q.1 + len (φ q.1) q.2 • v) else q.1
  have hin : ∀ y t, y ∈ φ.source → φ y + len (φ y) t • v ∈ φ.target := fun y t hy ↦ by
    by_cases hz : φ y ∈ closedBall p ρ
    · exact (hball (hlen _ hz t _ (right_mem_Icc.2 (hlen0 _ _)))).1
    · rw [hout _ hz t, zero_smul, add_zero]; exact φ.map_source hy
  have hid : ∀ y t, y ∉ C → move (y, t) = y := fun y t hy ↦ by
    by_cases hys : y ∈ φ.source
    · have hz : φ y ∉ closedBall p ρ := fun h ↦ hy ⟨φ y, h, φ.left_inv hys⟩
      simp [move, hys, hout _ hz t, φ.left_inv hys]
    · simp [move, hys]
  have hsource : ∀ y ∈ C, y ∈ φ.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact φ.map_target (hball hz).1
  have hcont : Continuous move := by
    rw [continuous_iff_continuousAt]
    rintro ⟨y, t⟩
    by_cases hys : y ∈ φ.source
    · have hS : φ.source ×ˢ (univ : Set ℝ) ∈ 𝓝 (y, t) :=
        prod_mem_nhds ((isOpen_extChartAt_source x).mem_nhds hys) univ_mem
      refine ContinuousOn.continuousAt ?_ hS
      have h1 : ContinuousOn (fun q : M × ℝ ↦ φ q.1) (φ.source ×ˢ univ) :=
        (continuousOn_extChartAt x).comp continuous_fst.continuousOn fun q hq ↦ hq.1
      have hl : Continuous fun w : E × ℝ ↦ len w.1 w.2 :=
        (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd)).mul
          (continuous_const.mul (continuous_const.max (continuous_const.sub
            (continuous_fst.dist continuous_const))))
      refine ((continuousOn_extChartAt_symm x).comp (h1.add ((hl.comp_continuousOn
        (h1.prodMk continuous_snd.continuousOn)).smul continuousOn_const))
          fun q hq ↦ hin q.1 q.2 hq.1).congr fun q hq ↦ by
        show (if q.1 ∈ φ.source then _ else _) = _
        rw [if_pos hq.1]
        rfl
    · have hyC : y ∉ C := fun h ↦ hys (hsource y h)
      refine continuous_fst.continuousAt.congr ?_
      filter_upwards [prod_mem_nhds (hC.isOpen_compl.mem_nhds hyC)
        (univ_mem : (univ : Set ℝ) ∈ 𝓝 t)] with q hq
      exact (hid q.1 q.2 hq.1).symm
  have hval : ∀ y, y ∈ φ.source → φ y ∈ closedBall p ρ → ∀ t,
      g (move (y, t)) ≤ g y ∧ (0 < len (φ y) t → g (move (y, t)) < g y) := fun y hys hz t ↦ by
    have := add_smul_le (G := G) (z := φ y) (v := v) (hlen0 (φ y) t) fun r hr ↦
      (hball (hlen _ hz t r hr)).2.2
    simpa [G, move, hys, φ.left_inv hys] using this
  refine ⟨⟨move, hcont⟩, ⟨fun y ↦ ?_, fun y t ↦ ?_, fun y ↦ ?_, fun y hy t ↦ ?_⟩, ?_⟩
  · show move (y, 0) = y
    by_cases hys : y ∈ φ.source
    · simp [move, hys, len, φ.left_inv hys]
    · simp [move, hys]
  · by_cases hy : y ∈ C
    · obtain ⟨z, hz, rfl⟩ := hy
      exact (hval _ (φ.map_target (hball hz).1) (by rwa [φ.right_inv (hball hz).1]) t).1
    · exact (congrArg g (hid y t hy)).le
  · show move (y, 1) = y ∨ g (move (y, 1)) < g y
    by_cases hy : y ∈ C
    · obtain ⟨z, hz, rfl⟩ := hy
      rcases (hlen0 (φ (φ.symm z)) 1).eq_or_lt with h | h
      · have hs := φ.map_target (hball hz).1
        exact Or.inl (by simp [move, hs, ← h, φ.left_inv hs])
      · exact Or.inr
          ((hval _ (φ.map_target (hball hz).1) (by rwa [φ.right_inv (hball hz).1]) 1).2 h)
    · exact Or.inl (hid y 1 hy)
  · refine hid y t fun h ↦ ?_
    obtain ⟨z, hz, rfl⟩ := h
    exact (hball hz).2.1 hy
  · filter_upwards [(isOpen_extChartAt_source (I := I) x).mem_nhds (mem_extChartAt_source x),
      (continuousAt_extChartAt (I := I) x).preimage_mem_nhds (ball_mem_nhds p hρ)] with y hys hyb
    refine (hval y hys (ball_subset_closedBall hyb) 1).2 ?_
    have hb : dist (φ y) p < ρ := hyb
    have h1 : (projIcc (0 : ℝ) 1 zero_le_one 1 : ℝ) = 1 := by simp
    show 0 < _ * _
    rw [h1, one_mul, max_eq_right (by linarith)]
    exact mul_pos hκ (sub_pos.2 hb)

/-- A single push lowers a whole compact set without critical points. -/
theorem exists_push_of_isCompact [FiniteDimensional ℝ E] (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g)
    (hF : IsClosed F) {C : Set M} (hC : IsCompact C)
    (h : ∀ x ∈ C, x ∉ F ∧ I.IsInteriorPoint x ∧ ¬ IsCriticalPoint I g x) :
    ∃ Φ, IsPush g F Φ ∧ ∀ x ∈ C, g (Φ (x, 1)) < g x := by
  refine hC.induction_on (p := fun S ↦ ∃ Φ, IsPush g F Φ ∧ ∀ x ∈ S, g (Φ (x, 1)) < g x)
    ⟨_, isPush_fst, fun _ h ↦ h.elim⟩ (fun S T hST ⟨Φ, hΦ, h⟩ ↦ ⟨Φ, hΦ, fun x hx ↦ h x (hST hx)⟩)
    (fun S T ⟨Φ, hΦ, h⟩ ⟨Ψ, hΨ, h'⟩ ↦ ?_) fun x hx ↦ ?_
  · obtain ⟨Θ, hΘ, hΘ'⟩ := hΦ.exists_comp hΨ
    exact ⟨Θ, hΘ, fun x hx ↦ hΘ' x (hx.imp (h x) (h' x))⟩
  · obtain ⟨hxF, hint, hcrit⟩ := h x hx
    obtain ⟨Φ, hΦ, hev⟩ := exists_push_nhds hg hF hxF hint hcrit
    exact ⟨_, mem_nhdsWithin_of_mem_nhds hev, Φ, hΦ, fun y hy ↦ hy⟩

/-- A push carries the sublevel a little above `t` below `t`, or into an open set that contains
what must not be pushed. -/
theorem exists_push_below [FiniteDimensional ℝ E] [CompactSpace M]
    (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g) (hF : IsClosed F) {t : ℝ} {Q : Set M} (hQ : IsOpen Q)
    (h : ∀ x, g x = t → x ∉ Q → x ∉ F ∧ I.IsInteriorPoint x ∧ ¬ IsCriticalPoint I g x) :
    ∃ ε > 0, ∃ Φ, IsPush g F Φ ∧ ∀ x, g x < t + ε → g (Φ (x, 1)) < t ∨ Φ (x, 1) ∈ Q := by
  have hlevel : IsClosed {x | g x = t ∧ x ∉ Q} :=
    (isClosed_eq hg.continuous continuous_const).inter hQ.isClosed_compl
  obtain ⟨Φ, hΦ, hlow⟩ := exists_push_of_isCompact hg hF hlevel.isCompact fun x hx ↦ h x hx.1 hx.2
  have hc : Continuous fun x ↦ Φ (x, 1) := by fun_prop
  set bad := {x | t ≤ g (Φ (x, 1)) ∧ Φ (x, 1) ∉ Q}
  have hbad : IsClosed bad :=
    (isClosed_le continuous_const (hg.continuous.comp hc)).inter (hQ.isClosed_compl.preimage hc)
  have hgt : ∀ x ∈ bad, t < g x := fun x hx ↦ by
    refine (hx.1.trans (hΦ.le x 1)).lt_of_ne fun e ↦ ?_
    rcases hΦ.eq_or_lt x with h' | h'
    · have hxQ : Φ (x, 1) ∉ Q := hx.2
      rw [h'] at hxQ
      have := hlow x ⟨e.symm, hxQ⟩
      rw [h'] at this
      exact lt_irrefl _ this
    · linarith [hx.1]
  rcases bad.eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, Φ, hΦ, fun x _ ↦ by
      by_contra hx
      simp only [not_or, not_lt] at hx
      exact he.le (show x ∈ bad from hx)⟩
  obtain ⟨x₀, hx₀, hmin⟩ := hbad.isCompact.exists_isMinOn hne hg.continuous.continuousOn
  refine ⟨g x₀ - t, sub_pos.2 (hgt x₀ hx₀), Φ, hΦ, fun x hx ↦ ?_⟩
  by_contra hx'
  simp only [not_or, not_lt] at hx'
  have : g x₀ ≤ g x := hmin (show x ∈ bad from hx')
  linarith

end Canon

end
