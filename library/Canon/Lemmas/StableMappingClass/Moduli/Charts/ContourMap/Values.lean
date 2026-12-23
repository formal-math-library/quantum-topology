/-
The contour parameters of a family of covers near the origin.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Charts.ContourMap.Identify
import Canon.Lemmas.StableMappingClass.Moduli.Charts.ModelBase

/-!
# The contour map near the origin

Near the origin of the parameters of a family of covers the slopes of its readings on the collars
are near those of the cover itself, so the contour integrals are holomorphic there. At a model
cover they return its parameters, and where a node is not smoothed they return its common value
and no smoothing.

## Main results

* `CoverDiscs.IsCoverFamily.eventually_slope`, `CoverDiscs.IsCoverFamily.contourParam_node`.
* `CoverDiscs.IsCoverFamily.exists_contourMap`.
-/

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli.CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n} {F : CoverDiscs C} {V : Type}
  {f : C.carrier → ℂ} {P : Finset C.carrier} {r : ℂ} {pole : P → V → C.carrier}
  {G : ∀ (q : Param F.crit C.nodes n × V) (hq : ‖q.1‖ < 1 / 8), F.Carrier q.1 hq → ℂ}
  {O : Set (Param F.crit C.nodes n × V)}

/-- At the parameter zero the numbers read in a collar are the numbers themselves. -/
theorem fromPiece_zero (s : Cut F.crit C.nodes) (u : ℂ) :
    fromPiece (0 : Param F.crit C.nodes n) s u = u := by
  rcases s with j | ⟨k, b⟩ <;> simp [fromPiece]

/-- The slope of the model functions at the parameter zero. -/
theorem deriv_pieceFun_zero (f : C.carrier → ℂ) (r : ℂ) (u : ℂ) :
    (∀ j : Fin F.crit, deriv (F.pieceFun f r 0 (.inl j)) u = 2 * r ^ 2 * u) ∧
      ∀ kb : Fin C.nodes × Bool, deriv (F.pieceFun f r 0 (.inr kb)) u = r := by
  refine ⟨fun j => ?_, fun ⟨k, b⟩ => ?_⟩
  · rw [show F.pieceFun f r 0 (.inl j) = fun u => f (F.center (.inl (.inl j))) + r ^ 2 * u ^ 2 from
      funext fun u => by simp [pieceFun], deriv_const_add, deriv_const_mul_field,
      deriv_pow_field]
    ring
  · rw [show F.pieceFun f r 0 (.inr (k, b)) =
      fun u => f (F.center (.inl (.inr (k, false)))) + r * u from
      funext fun u => by simp [pieceFun], deriv_const_add, deriv_const_mul_field, deriv_id'',
      mul_one]

variable [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- At the origin the readings on the collars are the model functions. -/
theorem IsCoverFamily.collarValue_zero (hF : F.Normalises f P r)
    (hG : F.IsCoverFamily f P r pole G O) (s : Cut F.crit C.nodes) {u : ℂ} (h₁ : 1 < ‖u‖)
    (h₂ : ‖u‖ < 2) : F.collarValue (F.coreValue G) s 0 u = F.pieceFun f r 0 s u := by
  have h := hF.pieceFun_toPiece F.norm_zero_lt s h₁ h₂.le
  rw [pieceSource_zero, toPiece_zero] at h
  rw [collarValue, Prod.fst_zero, fromPiece_zero,
    hG.coreValue_zero (F.collar_subset_core s (F.symm_mem_collar h₁ h₂)), h]

/-- On the circle of radius `3 / 2` the slopes of a member near the origin are near those of the
cover. -/
theorem IsCoverFamily.eventually_slope [FiniteDimensional ℂ V] (hF : F.Normalises f P r)
    (hG : F.IsCoverFamily f P r pole G O) :
    ∀ᶠ q in 𝓝 (0 : Param F.crit C.nodes n × V), q ∈ O ∧ ‖q.1‖ < 1 / 32 ∧
      ∀ (s : Cut F.crit C.nodes) (u : ℂ), ‖u‖ = 3 / 2 →
        ‖deriv (F.collarValue (F.coreValue G) s q) u - deriv (F.pieceFun f r 0 s) u‖ <
          ‖deriv (F.pieceFun f r 0 s) u‖ := by
  refine eventually_and.2 ⟨hG.isOpen.eventually_mem hG.zero_mem, eventually_and.2
    ⟨(continuous_fst.norm.continuousAt).preimage_mem_nhds (isOpen_Iio.mem_nhds (by simp)),
      eventually_all.2 fun s => ?_⟩⟩
  set H : (Param F.crit C.nodes n × V) × ℂ → ℂ :=
    fun a => F.collarValue (F.coreValue G) s a.1 a.2
  set W := F.collarSet O s
  have hW : IsOpen W := hG.isOpen_collarSet s
  have hH : DifferentiableOn ℂ H W := hG.differentiableOn_collarValue s
  have hD : Continuous fun u : ℂ => deriv (F.pieceFun f r 0 s) u := by
    rcases s with j | kb
    · simp only [(deriv_pieceFun_zero f r _).1 j]
      fun_prop
    · simp only [(deriv_pieceFun_zero f r _).2 kb]
      fun_prop
  have hc : ContinuousOn (fun a : (Param F.crit C.nodes n × V) × ℂ =>
      ‖deriv (F.pieceFun f r 0 s) a.2‖ -
        ‖deriv (F.collarValue (F.coreValue G) s a.1) a.2 - deriv (F.pieceFun f r 0 s) a.2‖) W := by
    refine (hD.comp continuous_snd).norm.continuousOn.sub
      ((((differentiableOn_fderiv_apply hW hH (0, 1)).continuousOn.congr fun a ha => ?_).sub
        (hD.comp continuous_snd).continuousOn).norm)
    exact (hasDerivAt_family (b := a.1) (z := a.2)
      ((hH a ha).differentiableAt (hW.mem_nhds ha))).deriv
  refine (eventually_forall_sphere (hc.isOpen_inter_preimage hW (isOpen_Ioi (a := 0)))
    (b₀ := 0) (c := 0) (R := 3 / 2) fun u hu => ?_).mono fun q hq u hu =>
      sub_pos.1 (hq u (by simpa using hu)).2
  rw [mem_sphere_zero_iff_norm] at hu
  refine ⟨F.mem_collarSet hG.zero_mem (hG.norm_lt 0 hG.zero_mem) s hu, ?_⟩
  have hev : F.collarValue (F.coreValue G) s 0 =ᶠ[𝓝 u] F.pieceFun f r 0 s := by
    filter_upwards [continuous_norm.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds
      (show ‖u‖ ∈ Ioo (1 : ℝ) 2 by rw [hu]; norm_num))] with z hz
    exact hG.collarValue_zero hF s hz.1 hz.2
  have h0 : deriv (F.pieceFun f r 0 s) u ≠ 0 := by
    rcases s with j | kb
    · rw [(deriv_pieceFun_zero f r u).1 j]
      exact mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hF.scale_ne_zero))
        (norm_ne_zero_iff.1 (by rw [hu]; norm_num))
    · rw [(deriv_pieceFun_zero f r u).2 kb]
      exact hF.scale_ne_zero
  simpa [hev.deriv_eq] using h0

/-- Where the slopes on the circles of radius `3 / 2` do not vanish the contour parameters are
holomorphic. -/
theorem IsCoverFamily.differentiableAt_contourParam [FiniteDimensional ℂ V]
    (hG : F.IsCoverFamily f P r pole G O) {q : Param F.crit C.nodes n × V} (hq : q ∈ O)
    (hne : ∀ (s : Cut F.crit C.nodes) (u : ℂ), ‖u‖ = 3 / 2 →
      deriv (F.collarValue (F.coreValue G) s q) u ≠ 0) :
    DifferentiableAt ℂ (F.contourParam f r (F.coreValue G)) q := by
  have hw := hG.norm_lt q hq
  have hR : (0 : ℝ) ≤ 3 / 2 := by norm_num
  have hcirc : ∀ (s : Cut F.crit C.nodes), ∀ u ∈ sphere (0 : ℂ) (3 / 2),
      (q, u) ∈ F.collarSet O s := fun s u hu =>
    F.mem_collarSet hq hw s (mem_sphere_zero_iff_norm.1 hu)
  have hnode : ∀ (kb : Fin C.nodes × Bool) (m : ℕ), DifferentiableAt ℂ (fun q =>
      ∮ u in C(0, 3 / 2), F.collarValue (F.coreValue G) (.inr kb) q u ^ m *
        deriv (fun z => z * deriv (F.collarValue (F.coreValue G) (.inr kb) q) z) u /
          (u * deriv (F.collarValue (F.coreValue G) (.inr kb) q) u)) q := fun kb m => by
    obtain ⟨L, hL, -⟩ := hasFDerivAt_contourValue (hG.isOpen_collarSet (.inr kb))
      (hG.differentiableOn_collarValue (.inr kb)) (c := fun z => z) differentiable_id hR
      (hcirc _) (fun u hu => mul_ne_zero (ne_of_mem_sphere hu (by norm_num))
        (hne _ u (mem_sphere_zero_iff_norm.1 hu))) m
    exact hL.differentiableAt
  refine (differentiableAt_pi.2 fun j => ?_).prodMk
    ((differentiableAt_pi.2 fun k => ?_).prodMk (differentiableAt_pi.2 fun i => ?_))
  · obtain ⟨L, hL, -⟩ := hasFDerivAt_contourValue_one (hG.isOpen_collarSet (.inl j))
      (hG.differentiableOn_collarValue (.inl j)) (c := fun _ => 1) (differentiable_const _) hR
      (hcirc _) fun u hu => by simpa using hne _ u (mem_sphere_zero_iff_norm.1 hu)
    simp only [one_mul] at hL
    exact (((hL.differentiableAt.const_mul (2 * Real.pi * Complex.I)⁻¹).sub_const
      (f (F.center (.inl (.inl j))))).mul_const (r ^ 2)⁻¹)
  · have hS := fun m : ℕ => DifferentiableAt.const_mul
      ((hnode (k, false) m).fun_add (hnode (k, true) m)) ((2 * Real.pi * Complex.I)⁻¹ : ℂ)
    exact ((((hS 1).mul_const (2 : ℂ)⁻¹).sub_const _).mul_const r⁻¹).prodMk
      ((((hS 2).const_mul (2 : ℂ)).fun_sub ((hS 1).fun_pow 2)).mul_const _⁻¹)
  · have hz : ‖q.1.2.2 i‖ ≤ 2 := (Param.norm_mark_lt hw i).le.trans (by norm_num)
    refine (DifferentiableAt.sub_const ?_ _).mul_const r⁻¹
    exact ((hG.differentiableAt_coreValue (F.coord_mem (.inr i))
      (F.closedBall_subset _ (mem_closedBall_zero_iff.2 hz)) hq
      ((F.symm_mem_core_iff hz).2 (by simp)) fun p => hG.pole_ne hq p hz).comp
        (f := fun q : Param F.crit C.nodes n × V => (q, q.1.2.2 i)) q (by fun_prop))

/-- A member takes one value at the two points over a node that is not smoothed. -/
theorem IsCoverFamily.modelValue_node_eq (hG : F.IsCoverFamily f P r pole G O)
    {q : Param F.crit C.nodes n × V} (hq : q ∈ O) {k : Fin C.nodes} (ht : (q.1.2.1 k).2 = 0) :
    F.modelValue G q (.inr (k, false)) 0 = F.modelValue G q (.inr (k, true)) 0 := by
  have hw := hG.norm_lt q hq
  have h := (hG.mem_polar q hq hw fun p => hG.pole_mem_core hq p).2.2.2
    ((F.keptEquiv q.1).symm ⟨k, ht⟩)
  have hv : ∀ b, F.modelValue G q (.inr (k, b)) 0 =
      G q hw (F.specialPoint q.1 hw (.inr (k, b))) := fun b => by
    have hs : pieceSource q.1 (.inr (k, b) : Cut F.crit C.nodes) = .inr (k, b) := by
      simp [pieceSource, ht]
    have h0 : F.specialValue q.1 (.inr (k, b) : Cut F.crit C.nodes) = 0 := by
      simpa [ht] using F.specialValue_inr q.1 k b
    have hu : (0 : ℂ) ∈ pieceDom q.1 (.inr (k, b) : Cut F.crit C.nodes) := by
      rw [← hs, ← h0]
      exact (specialValue_mem hw _).1
    rw [modelValue_eq hw hu]
    exact congrArg (G q hw ∘ F.ofPiece q.1 hw) (Subtype.ext (by simp [specialPiece, hs, h0]))
  simpa [node, hv] using h

/-- **The parameters of a node that is not smoothed**: its value and no smoothing. -/
theorem IsCoverFamily.contourParam_node (hG : F.IsCoverFamily f P r pole G O)
    {q : Param F.crit C.nodes n × V} (hq : q ∈ O) {k : Fin C.nodes} (ht : (q.1.2.1 k).2 = 0)
    (hslope : ∀ (b : Bool) (u : ℂ), ‖u‖ = 3 / 2 →
      ‖deriv (F.collarValue (F.coreValue G) (.inr (k, b)) q) u - r‖ < ‖r‖) :
    (F.contourParam f r (F.coreValue G) q).2.1 k =
      ((F.modelValue G q (.inr (k, false)) 0 - f (F.center (.inl (.inr (k, false))))) / r, 0) := by
  have hw := hG.norm_lt q hq
  obtain ⟨hd, -⟩ := Param.norm_node_lt hw k
  have hball : ∀ b, closedBall (0 : ℂ) (3 / 2) ⊆
      pieceDom q.1 (.inr (k, b) : Cut F.crit C.nodes) := fun b u hu => by
    rw [mem_closedBall_zero_iff] at hu
    refine ⟨Or.inl ht, ?_⟩
    show ‖u + (q.1.2.1 k).2 / u + (q.1.2.1 k).1‖ < 2
    rw [ht, zero_div, add_zero]
    linarith [norm_add_le u (q.1.2.1 k).1]
  set Φ : Bool → ℂ → ℂ := fun b => F.modelValue G q (.inr (k, b))
  have hΦ : ∀ b, DifferentiableOn ℂ (Φ b) (pieceDom q.1 (.inr (k, b) : Cut F.crit C.nodes)) :=
    fun b => hG.differentiableOn_modelValue hq _
  have hev : ∀ b u, ‖u‖ = 3 / 2 →
      F.collarValue (F.coreValue G) (.inr (k, b)) q =ᶠ[𝓝 u] Φ b := fun b u hu =>
    collarValue_eventuallyEq (F := F) (G := G) hw
      (fun k' b' h => Or.inr (by cases h; exact ht)) hu
  -- the slope stays away from zero inside the circles
  have hne : ∀ b, ∀ z ∈ closedBall (0 : ℂ) (3 / 2), deriv (Φ b) z ≠ 0 := by
    intro b z hz h0
    have hd' := (hΦ b).deriv (isOpen_pieceDom _ _)
    have hcont : ContinuousOn (fun u => deriv (Φ b) u - r) (closedBall 0 (3 / 2)) :=
      (hd'.continuousOn.sub continuousOn_const).mono (hball b)
    obtain ⟨u, hu, hmax⟩ := (isCompact_sphere (0 : ℂ) (3 / 2)).exists_isMaxOn
      (NormedSpace.sphere_nonempty.2 (by norm_num))
      (hcont.norm.mono sphere_subset_closedBall)
    have hlt := hslope b u (mem_sphere_zero_iff_norm.1 hu)
    rw [(hev b u (mem_sphere_zero_iff_norm.1 hu)).deriv_eq] at hlt
    have h := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (((hd'.sub (differentiableOn_const r)).mono (hball b)).diffContOnCl_ball subset_rfl)
      (fun x hx => hmax (frontier_ball (0 : ℂ) (by norm_num : (3 / 2 : ℝ) ≠ 0) ▸ hx))
      (z := z) (by rwa [closure_ball (0 : ℂ) (by norm_num : (3 / 2 : ℝ) ≠ 0)])
    simp only [Pi.sub_apply, h0, zero_sub, norm_neg] at h
    exact (h.trans_lt hlt).false
  have hS : ∀ m : ℕ, (2 * Real.pi * Complex.I)⁻¹ *
      ((∮ u in C(0, 3 / 2), F.collarValue (F.coreValue G) (.inr (k, false)) q u ^ m *
          deriv (fun z => z * deriv (F.collarValue (F.coreValue G) (.inr (k, false)) q) z) u /
            (u * deriv (F.collarValue (F.coreValue G) (.inr (k, false)) q) u)) +
        ∮ u in C(0, 3 / 2), F.collarValue (F.coreValue G) (.inr (k, true)) q u ^ m *
          deriv (fun z => z * deriv (F.collarValue (F.coreValue G) (.inr (k, true)) q) z) u /
            (u * deriv (F.collarValue (F.coreValue G) (.inr (k, true)) q) u)) =
      Φ false 0 ^ m + Φ false 0 ^ m := by
    intro m
    have hK : ∀ {Φ Ψ : ℂ → ℂ} (u : ℂ), Φ =ᶠ[𝓝 u] Ψ →
        Φ u ^ m * deriv (fun z => z * deriv Φ z) u / (u * deriv Φ u) =
          Ψ u ^ m * deriv (fun z => z * deriv Ψ z) u / (u * deriv Ψ u) := fun u h => by
      have h' : (fun z => z * deriv _ z) =ᶠ[𝓝 u] fun z => z * deriv _ z :=
        h.deriv.mono fun z hz => congrArg (z * ·) hz
      rw [h.self_of_nhds, h.deriv_eq, h'.deriv_eq]
    rw [integral_congr_eventuallyEq (fun Φ u => Φ u ^ m * deriv (fun z => z * deriv Φ z) u /
        (u * deriv Φ u)) hK (hev false),
      integral_congr_eventuallyEq (fun Φ u => Φ u ^ m * deriv (fun z => z * deriv Φ z) u /
        (u * deriv Φ u)) hK (hev true),
      circleIntegral_discs_eq_add (by norm_num) (isOpen_pieceDom _ _) (hball false) (hΦ false)
        (hne false) (isOpen_pieceDom _ _) (hball true) (hΦ true) (hne true),
      show Φ true 0 = Φ false 0 from (hG.modelValue_node_eq hq ht).symm]
  refine Prod.ext ?_ ?_
  · show (_ / 2 - _) / r = _
    beta_reduce
    rw [hS 1]
    simp only [Φ]
    ring
  · show (2 * _ - _ ^ 2) / (16 * r ^ 2) = 0
    beta_reduce
    rw [hS 1, hS 2]
    ring

/-- A biholomorphism that is the identity is near the identity on the collars. -/
theorem isNearId_refl (w : Param F.crit C.nodes n) (hw : ‖w‖ < 1 / 8) :
    F.IsNearId (Homeomorph.refl (F.Carrier w hw)) where
  outer x hx := ⟨x, fun s hs => hx s (image_mono (ball_subset_ball (by norm_num)) hs), rfl⟩
  rim s := ⟨⟨_, F.collar_subset_core s (F.symm_mem_collar (by norm_num) (by norm_num))⟩,
    F.symm_mem_collar (by norm_num) (by norm_num), rfl⟩

/-- **The contour map of a family of covers**: near the origin it is holomorphic, it is the
identity on model covers, and it sees no smoothing at the model curve of the origin. -/
theorem IsCoverFamily.exists_contourMap [FiniteDimensional ℂ V] (hF : F.Normalises f P r)
    (hG : F.IsCoverFamily f P r pole G O) :
    ∃ N : Set (Param F.crit C.nodes n × V), IsOpen N ∧ 0 ∈ N ∧ N ⊆ O ∧
      DifferentiableOn ℂ (F.contourParam f r (F.coreValue G)) N ∧
      (∀ w, (w, (0 : V)) ∈ N → F.contourParam f r (F.coreValue G) (w, 0) = w) ∧
      ∀ v, ((0 : Param F.crit C.nodes n), v) ∈ N →
        ∀ k, ((F.contourParam f r (F.coreValue G) (0, v)).2.1 k).2 = 0 := by
  obtain ⟨N, hN, hNo, h0⟩ := _root_.eventually_nhds_iff.1 (hG.eventually_slope hF)
  refine ⟨N, hNo, h0, fun q hq => (hN q hq).1, fun q hq => ?_, fun w hw => ?_, fun v hv k => ?_⟩
  · obtain ⟨hqO, -, hs⟩ := hN q hq
    refine (hG.differentiableAt_contourParam hqO fun s u hu h => ?_).differentiableWithinAt
    have := hs s u hu
    rw [h, zero_sub, norm_neg] at this
    exact this.false
  · obtain ⟨hqO, hw32, -⟩ := hN _ hw
    exact contourParam_eq hF hG hqO (hqw := hG.norm_lt _ hqO) hw32 hw32
      (Homeomorph.refl _) mdifferentiable_id mdifferentiable_id (isNearId_refl w _)
      (fun x => congrFun (hG.apply_zero w hqO _) x) (fun _ => rfl)
      fun k hk b => ⟨k, b, hk, rfl⟩
  · obtain ⟨hqO, -, hs⟩ := hN _ hv
    rw [hG.contourParam_node hqO (by simp) fun b u hu => by
      simpa only [(deriv_pieceFun_zero f r u).2] using hs (.inr (k, b)) u hu]

end StableMappingClass.Moduli.CoverDiscs
