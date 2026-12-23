/-
Families of Kirby tangles with vertical ends.
-/
import Canon.Lemmas.StatementNotions.KirbyCarried
import Canon.Lemmas.Tangle.SteepEnds

/-!
# Families of Kirby tangles with vertical ends

The ends of the Kirby tangles of a smooth family are set upright, at all times and without moving
the disks.  Kirby tangles with vertical ends do not change.
-/

open Function Metric Set Filter Topology TangleB
open scoped ContDiff

noncomputable section

namespace StatementNotions.KirbyTangle

variable {a c m : ℕ}

/-- The map which sets the ends upright carries Kirby tangles whose disks are far from the ends. -/
theorem isCarriedBy_upright {K : KirbyTangle a c m} {ι : Type*} [Fintype ι] {E : ι → ℝ × ℝ × ℝ}
    {φ : ∀ e, ContDiffBump (E e)} {k : ι → ℝ} {r u : ℝ} (h : IsSparse φ r) (hk : ∀ e, |k e| ≤ 1)
    (hu : u ∈ Icc (0 : ℝ) 1) (hh : 4 * r ≤ K.height)
    (hE : ∀ e, (∃ p ∈ K.carrier, dist p (E e) < 4 * r) →
      E e ∈ endLines K.width K.height ∧ IsSteep K.toTangleB (E e) (k e) (4 * r))
    (hend : ∀ i, K.endPoint i ∈ range E)
    (hd : ∀ e i, ∀ w ∈ closedBall (0 : ℂ) 1, 4 * r ≤ dist (K.disk i w) (E e)) :
    K.IsCarriedBy (upright φ k u) := by
  refine isCarriedBy_of_proj (h.isCarriedBy hk hu hh hE hend) (fun j hj =>
    h.proj_fderiv_ne_zero (fun e he => (hE e he).2) (K.jets_subset_orientedCarrier hj)
      (isProjImmersed_of_isBlackboard K.isBlackboard j hj)) fun p _ i hp => ?_
  obtain ⟨w, hw, hp⟩ := hp
  refine h.eventuallyEq fun e => ?_
  by_contra! h1
  have h2 := h.dist_upright_lt (hk e) hu (h1.trans_lt (by linarith [h.pos]))
  exact (hd e i w hw).not_gt (hp ▸ h2)

theorem proj_inward_ne_zero (K : KirbyTangle a c m) (e : Fin a × Bool) : proj (K.inward e) ≠ 0 := by
  obtain ⟨i, b⟩ := e
  have h : ∀ t ∈ Icc (0 : ℝ) 1, proj (deriv (K.arc i) t) ≠ 0 := fun t ht =>
    isProjImmersed_of_isBlackboard K.isBlackboard _ (Or.inl ⟨i, t, ht, rfl⟩)
  rw [proj_ne_zero_iff]
  cases b
  · simpa [inward, proj_ne_zero_iff] using h 0 (by simp)
  · simpa [inward, proj_ne_zero_iff] using h 1 (by simp)

/-- The ends of the Kirby tangles of a smooth family can be set upright in all small neighbourhoods
of the end points, when these do not move. -/
theorem IsSmoothFamily.eventually_isCarriedBy_upright {T : ℝ → KirbyTangle a c m}
    (hT : IsSmoothFamily T) (hE : ∀ s, (T s).endPoint = (T 0).endPoint) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ φ : ∀ e, ContDiffBump ((T 0).endPoint e), IsSparse φ r ∧
      (∀ e, (φ e).rIn = r) ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
        (T s).IsCarriedBy (upright φ (T s).slope u) := by
  obtain ⟨δ, hδ, hsep⟩ := exists_pos_forall_le_dist_of_injective (T 0).toTangleB.endPoint_injective
  have h2 : ∀ᶠ R in 𝓝 (0 : ℝ), ∀ e, ∀ s ∈ Icc (0 : ℝ) 1,
      IsSteep (T s).toTangleB ((T s).endPoint e) ((T s).slope e) R := eventually_all.2 fun e =>
    hT.1.1.eventually_isSteep e (hT.1.1.contDiff_slope e).continuous fun s _ =>
      (T s).slope_pos e ((T s).proj_inward_ne_zero e)
  have h3 : ∀ᶠ R in 𝓝 (0 : ℝ), ∀ e i, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1,
      R < dist ((T x.1).disk i x.2) ((T 0).endPoint e) := eventually_all.2 fun e =>
    eventually_all.2 fun i => eventually_forall_lt
      (isCompact_Icc.prod (isCompact_closedBall _ _)) ((hT.2 i).continuous.dist continuous_const)
        fun x hx => dist_pos.2 fun h => notMem_endLines_of_mem_openBox
          ((T x.1).areSpanningDisks.2.2.1 i x.2 hx.2).2 (by
            rw [h, ← hE x.1]
            exact (T x.1).endPoint_mem_endLines e)
  have h4 : Tendsto (fun r : ℝ => 4 * r) (𝓝[>] 0) (𝓝 0) :=
    ((continuous_const_mul 4).tendsto' 0 0 (mul_zero _)).mono_left nhdsWithin_le_nhds
  filter_upwards [h4.eventually h2, h4.eventually h3, h4.eventually (gt_mem_nhds (T 0).height_pos),
    h4.eventually (gt_mem_nhds (half_pos hδ)), self_mem_nhdsWithin] with r h2 h3 h4 h5 hr
  obtain ⟨φ, hφ, hφr⟩ := exists_isSparse (E := (T 0).endPoint) hr fun e e' he => by
    linarith [hsep e e' he, mem_Ioi.1 hr]
  exact ⟨φ, hφ, hφr, fun s hs u hu => isCarriedBy_upright hφ (T s).abs_slope_le hu
    (hT.1.1.height_eq s 0 ▸ h4.le)
    (fun e _ => by
      rw [← hE s]
      exact ⟨(T s).endPoint_mem_endLines e, h2 e s hs⟩)
    (fun i => by rw [hE s]; exact mem_range_self i)
    fun e i w hw => (h3 e i (s, w) ⟨hs, hw⟩).le⟩

/-- **Every Kirby tangle is isotopic to one with vertical ends.** -/
theorem exists_freeEndIsotopic_hasVerticalEnds (K : KirbyTangle a c m) :
    ∃ M : KirbyTangle a c m, K.FreeEndIsotopic M ∧ M.width = K.width ∧ M.height = K.height ∧
      M.toTangleB.HasVerticalEnds := by
  obtain ⟨r, φ, hφ, -, hc⟩ :=
    ((isSmoothFamily_const K).eventually_isCarriedBy_upright fun _ => rfl).exists
  replace hc := hc 0 ⟨le_rfl, zero_le_one⟩
  have h := hc 1 ⟨zero_le_one, le_rfl⟩
  exact ⟨h.image, freeEndIsotopic_image (contDiff_upright (fun _ => contDiff_const) contDiff_fst
    contDiff_snd) (fun p _ => upright_zero p) hc, rfl, rfl,
    hφ.hasVerticalEnds_image mem_range_self h.toFramedTangleB.toTangleB⟩

/-- **The ends of a family of Kirby tangles can be set upright**, when they are upright at the
beginning and at the end and do not move. -/
theorem IsSmoothFamily.exists_isCollared {T : ℝ → KirbyTangle a c m} (hT : IsSmoothFamily T)
    (hE : HasFixedEnds fun s => (T s).toTangleB) (h0 : (T 0).toTangleB.HasVerticalEnds)
    (h1 : (T 1).toTangleB.HasVerticalEnds) :
    ∃ G : ℝ → KirbyTangle a c m, IsSmoothFamily G ∧ (HasFixedEnds fun s => (G s).toTangleB) ∧
      (T 0).IsReparam (G 0) ∧ (G 1).IsReparam (T 1) ∧
      ∃ η ζ, IsCollared (fun s => (G s).toTangleB) η ζ := by
  have hσ : ∀ s : ℝ, s.smoothTransition ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hTE : ∀ s, (T s).endPoint = (T 0).endPoint := fun s => funext fun ⟨i, b⟩ => by
    cases b
    exacts [(hE s i).1, (hE s i).2]
  have h4 : Tendsto (fun r : ℝ => 4 * r) (𝓝[>] 0) (𝓝 0) :=
    ((continuous_const_mul 4).tendsto' 0 0 (mul_zero _)).mono_left nhdsWithin_le_nhds
  obtain ⟨r, ⟨⟨φ, hφ, hφr, h⟩, h0, h1⟩, hr⟩ := (((hT.eventually_isCarriedBy_upright hTE).and
    ((h4.eventually (eventually_all.2 h0.eventually_eq)).and
      (h4.eventually (eventually_all.2 h1.eventually_eq)))).and self_mem_nhdsWithin).exists
  replace h := fun s hs => h s hs 1 ⟨zero_le_one, le_rfl⟩
  have hΦ : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ × ℝ =>
      upright φ (fun e => (T p.1.smoothTransition).slope e) 1 p.2 :=
    contDiff_upright (fun e => (hT.1.1.contDiff_slope e).comp
      (Real.smoothTransition.contDiff.comp contDiff_fst)) contDiff_const contDiff_snd
  have hG : IsSmoothFamily fun s => (h _ (hσ s)).image :=
    (hT.comp Real.smoothTransition.contDiff).image hΦ fun s => h _ (hσ s)
  have hself : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), (∀ e, ∀ p ∈ (T s).carrier,
      dist p ((T s).endPoint e) < 4 * r → p.1 = ((T s).endPoint e).1 ∧ p.2.1 = 0) →
      (T s).IsReparam (h s hs).image := fun s hs hv => (h s hs).isReparam_image fun p hp =>
    hφ.upright_eq_self fun e he => by
      rw [← hTE s] at he ⊢
      rw [((T s).endPoint_mem_endLines e).2.2.1]
      exact hv e p hp he
  refine ⟨fun s => (h _ (hσ s)).image, hG, fun s i => ?_, ?_, ?_,
    hG.1.1.exists_isCollared (fun s => ?_) fun e => ?_⟩
  · have h6 := fun s => (h _ (hσ s)).toFramedTangleB.toTangleB
    exact ⟨((h6 s).arc_zero i).trans ((hE.arc_zero _ _ i).trans ((h6 0).arc_zero i).symm),
      ((h6 s).arc_one i).trans ((hE.arc_one _ _ i).trans ((h6 0).arc_one i).symm)⟩
  · exact .trans (by rw [Real.smoothTransition.zero]; exact .refl _)
      (hself _ (hσ 0) (by rwa [Real.smoothTransition.zero]))
  · exact .trans (hself _ (hσ 1) (by rwa [Real.smoothTransition.one])).symm
      (by rw [Real.smoothTransition.one]; exact .refl _)
  · refine ⟨projIcc 0 1 zero_le_one s, Subtype.coe_prop _, ?_⟩
    have h6 : ∀ x y (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1), x = y →
        (h x hx).image = (h y hy).image := by
      rintro x _ hx hy rfl
      rfl
    exact congrArg (·.toTangleB) (h6 _ _ (hσ _) (hσ _) Real.smoothTransition.projIcc.symm)
  · have h6 : ∀ᶠ t in 𝓝 (if e.2 then 1 else 0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1,
        dist ((T s).arc e.1 t) ((T 0).endPoint e) < r := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
      refine (((hT.1.1.contDiff_arc e.1).continuous.comp continuous_swap).dist
        continuous_const).continuousAt.eventually_lt continuousAt_const ?_
      rw [← hTE s]
      exact (dist_self _).trans_lt hr
    filter_upwards [h6] with t ht s _
    have h7 : (h _ (hσ s)).image.endPoint e = (T 0).endPoint e :=
      (congrArg (upright φ _ 1) (congrFun (hTE _) e)).trans (hφ.apply_self e)
    have h8 := hφ.upright_one (k := fun e => (T s.smoothTransition).slope e)
      ((ht _ (hσ s)).trans_eq (hφr e).symm)
    rw [h7]
    exact ⟨h8.1, h8.2.trans ((T 0).endPoint_mem_endLines e).2.2.1⟩

end StatementNotions.KirbyTangle

end
