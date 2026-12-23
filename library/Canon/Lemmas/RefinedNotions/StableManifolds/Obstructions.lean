/-
Moduli spaces of monopole Floer theory are regular where the stable and unstable manifolds are
transverse.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.GenericTrajectories
import Canon.Lemmas.MonopoleFloer.BlownUp.NormalDirection
import Canon.Lemmas.MonopoleFloer.BlownUp.TrajectoryCharts
import Canon.Lemmas.MonopoleFloer.BlownUp.Translates
import Canon.Lemmas.MonopoleFloer.Push.UniqueLimits
import Canon.Lemmas.RefinedNotions.StableManifolds.FlowUnique
import Canon.Lemmas.RefinedNotions.StableManifolds.Variation

/-!
# Transverse stable and unstable manifolds

An obstruction along a trajectory is at time zero orthogonal to the solutions of the linearised
equation on a half-line that decay modulo gauge at its end.  The tangent vectors of the stable and
of the unstable manifold are the values of such solutions.  So there is no obstruction where these
vectors span the tangent space, and the trajectory is regular.

## Main results

* `RefinedNotions.IsHalfSolution.tangentInner_eq_zero`: obstructions are orthogonal to them.
* `RefinedNotions.isRegular_of_transverse`: **transverse intersections are regular**.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter MonopoleFloer
open SeibergWitten (contMDiff_direction)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace RefinedNotions

section Half

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}

variable [CompactSpace Y] [T2Space Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)

include hu hu0 hq

/-- **Obstructions are orthogonal to the solutions on half-lines** that decay modulo gauge. -/
theorem IsHalfSolution.tangentInner_eq_zero {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y}
    (hγ : IsTrajectory he u q a b γ) {T : Set (ℝ → Tangent Y)}
    (hT : T = univ ∨ T = boundaryVariations) {κ : ℝ → Tangent Y}
    (hκ : IsObstructionWithin he u q T γ κ) {I : Set ℝ} {l : Filter ℝ}
    (hI : I = Iic 0 ∧ l = atBot ∨ I = Ici 0 ∧ l = atTop) {v : ℝ → Tangent Y} (hvT : v ∈ T)
    (hv : IsHalfSolution he u q γ I l v) : tangentInner e (κ 0) (v 0) = 0 := by
  obtain ⟨hv, hv0, c, w, hc, ⟨f, hf, rfl⟩, hvw⟩ := hv
  have hn := contMDiff_direction he u hu hu0
  have hT' (χ : ℝ → ℝ) (_ : ContDiff ℝ ∞ χ) : (fun t => χ t • v t) ∈ T := by
    obtain rfl | rfl := hT
    · trivial
    · intro t
      simp [hvT t]
  have hd := hκ.hasDerivAt_tangentInner hv hT'
    (hv.linearisedFlow hu hu0 hq hγ.1 hγ.2.1 hγ.2.2.1).1
  have hI' : Convex ℝ I ∧ 0 ∈ I ∧ I ∈ l ∧ l.NeBot ∧ l ≤ cocompact ℝ ∧
      ∃ d, IsConfiguration e d ∧ TendsToPoint e l γ d := by
    obtain ⟨d, hd, hd'⟩ := hγ.2.2.2.1
    obtain ⟨d₁, hd₁, hd₁'⟩ := hγ.2.2.2.2
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hI
    · exact ⟨convex_Iic 0, self_mem_Iic, Iic_mem_atBot 0, inferInstance, atBot_le_cocompact, d,
        hd.1.1, hd'⟩
    · exact ⟨convex_Ici 0, self_mem_Ici, Ici_mem_atTop 0, inferInstance, atTop_le_cocompact, d₁,
        hd₁.1.1, hd₁'⟩
  obtain ⟨hIc, h0I, hIl, hl, hlc, d, hdc, hdl⟩ := hI'
  obtain rfl := hc.unique hdl
  have h1 := hκ.tendsto_tangentInner hlc (fun t => (hv.2 t).1)
    (isSmoothField_gaugeDirection he hn hdc.1 hf) hvw
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h1
  filter_upwards [hIl] with t ht
  have h2 := hIc.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
    (fun x _ => (hd x).hasDerivWithinAt) (fun x hx => by
      rw [hv0 x hx]
      simp [tangentInner, fieldInner]) ht h0I
  simpa [sub_eq_zero] using h2

/-- Along a path in the boundary of the blow-up the parts of the solutions in the boundary are
solutions. -/
theorem IsHalfSolution.boundary {γ : ℝ → BlownUp Y} (hγ : ∀ t, IsConfiguration e (γ t))
    (hr : ∀ t, (γ t).radius = 0) {I : Set ℝ} {l : Filter ℝ} {v : ℝ → Tangent Y}
    (hv : IsHalfSolution he u q γ I l v) :
    IsHalfSolution he u q γ I l fun t => ((v t).1, 0, (v t).2.2) := by
  obtain ⟨hv, hv0, c, w, h1, ⟨f, hf, rfl⟩, h2⟩ := hv
  refine ⟨⟨⟨hv.1.1, contDiff_const⟩, hv.2⟩, fun t ht => ?_,
    c, _, h1, ⟨f, hf, rfl⟩, h2.1, tendsto_const_nhds, h2.2.2⟩
  have h3 : γ t = ⟨(γ t).form, 0, (γ t).spinor⟩ := BlownUp.ext rfl (hr t) rfl
  have h4 := hessian_boundary hu hu0 hq (hγ t).1.1 (hv.2 t).1.1 (hγ t).1.2 (hv.2 t).1.2
  rw [← h3] at h4
  have h5 := hv0 t ht
  have h6 : hessian he u q (γ t) (v t) = _ := h4 (v t).2.1
  rw [linearisedFlow, h6] at h5
  rw [linearisedFlow, h4]
  refine Prod.ext (congrArg Prod.fst h5 :) (Prod.ext ?_ (congrArg (fun v => v.2.2) h5 :))
  exact (congrArg₂ (· + ·) (deriv_const t (0 : ℝ)) (mul_zero _)).trans (add_zero _)

/-- **The velocity of a family of half-trajectories** is the value at time zero of a solution along
each flow line through its point. -/
theorem exists_isHalfSolution {γ : ℝ → BlownUp Y} (hγ : IsTrajectoryOn he u (fun _ => q) univ γ)
    {I : Set ℝ} {l : Filter ℝ} (hI : I = Iic 0 ∧ l = atBot ∨ I = Ici 0 ∧ l = atTop)
    {Γ : ℝ → ℝ → BlownUp Y} (hΓ : IsSmoothPointFamily fun x : Fin 2 → ℝ => Γ (x 0) (x 1))
    (h : ∀ᶠ s in 𝓝[≥] 0, IsTrajectoryOn he u (fun _ => q) I (Γ s)) (h0 : Γ 0 0 = γ 0)
    {c : BlownUp Y} {w : Tangent Y} (hc : TendsToPoint e l (Γ 0) c) (hw : IsOrbitTangent he u c w)
    (hvw : TendsToTangent e l (fun t => tangentTimeDeriv (coordinates fun s => Γ s t) 0) w) :
    ∃ v, IsHalfSolution he u q γ I l v ∧ v 0 = tangentTimeDeriv (coordinates fun s => Γ s 0) 0 := by
  have hV := isTangentAlong_variation (he := he) hΓ h
  have hE := eqOn_of_isTrajectoryOn hu hu0 hq (hI.imp And.left And.left) hγ
    (h.self_of_nhdsWithin self_mem_Ici) h0
  have hY := nonempty_of_isConfiguration (hγ.2 0)
  have hV0 (t : ℝ) (ht : t ∈ I) := linearisedFlow_variation hΓ h hu hu0 hq ht
  set V : ℝ → Tangent Y := fun t => tangentTimeDeriv (coordinates fun s => Γ s t) 0
  obtain ⟨hId, h0I, hIl⟩ : UniqueDiffOn ℝ I ∧ 0 ∈ I ∧ I ∈ l := by
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hI
    exacts [⟨uniqueDiffOn_Iic 0, self_mem_Iic, Iic_mem_atBot 0⟩,
      ⟨uniqueDiffOn_Ici 0, self_mem_Ici, Ici_mem_atTop 0⟩]
  have hv := isTangentAlong_proj he hγ.1 hγ.2 hV.1
  set v : ℝ → Tangent Y := fun t => ((V t).1, (V t).2.1, (V t).2.2 -
    (∫ y, ⟪(γ t).spinor y, (V t).2.2 y⟫ ∂frameVolume e) • (γ t).spinor)
  have hvV : EqOn v V I := fun t ht => by
    have h1 := (hV.2 t).2
    rw [hE ht] at h1
    exact Prod.ext rfl (Prod.ext rfl (by simp [v, h1]))
  refine ⟨v, ⟨hv, fun t ht => ?_, c, w, tendsToPoint_congr (mem_of_superset hIl hE) hc, hw,
    tendsToTangent_congr (mem_of_superset hIl hvV.symm) hvw⟩, hvV h0I⟩
  rw [linearisedFlow, tangentTimeDeriv_congr hId hv.1 hV.1 hvV ht, hvV ht, ← hE ht]
  exact hV0 t ht

omit [CompactSpace Y] [T2Space Y] in
omit hu hu0 hq in
/-- **Translates of obstructions** are obstructions along the translates of the path. -/
private theorem isObstructionWithin_comp_add_const {T : Set (ℝ → Tangent Y)}
    (hT : T = univ ∨ T = boundaryVariations) {γ : ℝ → BlownUp Y} {κ : ℝ → Tangent Y}
    (hκ : IsObstructionWithin he u q T γ κ) (s : ℝ) :
    IsObstructionWithin he u q T (fun t => γ (t + s)) fun t => κ (t + s) := by
  have hT' {v : ℝ → Tangent Y} (hv : v ∈ T) (s : ℝ) : (fun t => v (t + s)) ∈ T := by
    obtain rfl | rfl := hT
    · trivial
    · exact fun t => hv (t + s)
  have hs (s : ℝ) : ContDiff ℝ ∞ fun t : ℝ => t + s := contDiff_id.add contDiff_const
  have key {γ : ℝ → BlownUp Y} {v : ℝ → Tangent Y} (hv : IsTangentAlong e γ v) (s : ℝ) :
      IsTangentAlong e (fun t => γ (t + s)) fun t => v (t + s) :=
    ⟨⟨isSmoothFamily_comp hv.1.1 (hs s), hv.1.2.comp (hs s)⟩,
      fun t => hv.2 (t + s)⟩
  obtain ⟨C, δ, hδ, hC⟩ := hκ.exists_tangentInner_le
  refine ⟨hT' hκ.mem s, key hκ.isTangentAlong s, ⟨|C| * Real.exp (δ * |s|), δ, hδ, fun t => ?_⟩,
    fun v hv hvγ ⟨R, hR⟩ => ?_⟩
  · refine (hC (t + s)).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg C)
    have := abs_sub_abs_le_abs_sub t (-s)
    rw [abs_neg, sub_neg_eq_add] at this
    nlinarith
  · have h1 := hκ.integral_eq_zero (fun t => v (t + -s)) (hT' hv (-s)) (by simpa using key hvγ (-s))
      ⟨R + |s|, fun t ht => hR _ (by
        have := abs_sub_abs_le_abs_sub t s
        rw [← sub_eq_add_neg]
        linarith)⟩
    rw [← integral_add_right_eq_self _ s] at h1
    refine (integral_congr_ae (ae_of_all _ fun t => ?_)).trans h1
    have h2 := linearisedFlow_comp_add_const (he := he) (u := u) (q := q) (γ := γ)
      (v := fun t => v (t + -s)) s t
    simp only [add_neg_cancel_right] at h2
    exact congrArg (tangentInner e (κ (t + s))) h2

end Half

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)

variable {a b : CriticalClass he u q} (hab : ∀ c, a.IsRepresentedBy he u q c ∨
  b.IsRepresentedBy he u q c → IsNondegenerate he u q c)

include hu hu0 hq hab

/-- Trajectories without obstructions are regular. -/
private theorem isRegularWithin_of_forall_eq_zero {γ : ℝ → BlownUp Y}
    (hγ : IsTrajectory he u q a b γ) {T : Set (ℝ → Tangent Y)}
    (hT : (∀ t, 0 < (γ t).radius) ∧ T = univ ∨ (∀ t, (γ t).radius = 0) ∧ T = boundaryVariations)
    (h : ∀ κ, IsObstructionWithin he u q T γ κ → κ = 0) : IsRegularWithin he u q T γ := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  obtain ⟨Q, hQ⟩ := exists_tameFamily_zero (e := e) hu hu0 (Fin 0 → ℝ)
  have h0 : ∀ {m : ℕ} (hs : Fin m → MonopoleFloer.Field Y) (x : MonopoleFloer.Field Y),
      fieldDerivative 0 hs x = 0 := by
    intro m
    induction m with
    | zero => exact fun _ _ => rfl
    | succ m ih =>
      exact fun hs x => Prod.ext (funext fun y => by simp [fieldDerivative, ih])
        (funext fun y => by simp [fieldDerivative, ih])
  obtain ⟨G, -, hGd, hG⟩ := exists_isGδ_isRegularWithin hu hu0 hq (Q := Q)
    fun x _ ε m _ hs _ => by rw [hQ, LinearMap.zero_apply, h0]
  obtain ⟨ε, hε⟩ := hGd.nonempty
  have h1 := hG ε hε
  rw [hQ, LinearMap.zero_apply, add_zero] at h1
  obtain ⟨hr, rfl⟩ | ⟨hr, rfl⟩ := hT
  · exact (h1 a b γ hγ hab).1 hr fun κ hκ _ => h κ hκ
  · exact (h1 a b γ hγ hab).2 hr fun κ hκ _ => h κ hκ

/-- A moduli space is regular if the obstructions along its trajectories, off the boundary of the
blow-up or inside it, vanish at time zero. -/
private theorem isRegular_of_forall_apply_zero
    (h : ∀ γ, IsTrajectory he u q a b γ → ∀ T : Set (ℝ → Tangent Y),
      (∀ t, 0 < (γ t).radius) ∧ T = univ ∨ (∀ t, (γ t).radius = 0) ∧ T = boundaryVariations →
      ∀ κ, IsObstructionWithin he u q T γ κ → κ 0 = 0) : IsRegular he u q a b := by
  intro γ hγ
  have key {T : Set (ℝ → Tangent Y)} (hT : (∀ t, 0 < (γ t).radius) ∧ T = univ ∨
      (∀ t, (γ t).radius = 0) ∧ T = boundaryVariations) : IsRegularWithin he u q T γ := by
    refine isRegularWithin_of_forall_eq_zero hu hu0 hq hab hγ hT fun κ hκ => funext fun t => ?_
    have h1 := h _ (hγ.comp_add_const t) T
      (hT.imp (fun h => ⟨fun s => h.1 _, h.2⟩) fun h => ⟨fun s => h.1 _, h.2⟩) _
      (isObstructionWithin_comp_add_const (hT.imp And.right And.right) hκ t)
    simpa using h1
  by_cases hr : ∃ t, 0 < (γ t).radius
  · obtain ⟨t, ht⟩ := hr
    exact ⟨fun h1 => absurd h1.1 (hγ.notMem_stableClasses hu hu0 hq ht),
      fun _ => key (.inl ⟨hγ.radius_pos hu hu0 hq ht, rfl⟩)⟩
  · have hr' (t : ℝ) : (γ t).radius = 0 :=
      le_antisymm (not_lt.1 fun h => hr ⟨t, h⟩) (hγ.2.1 t).2.1
    have h1 := key (.inr ⟨hr', rfl⟩)
    exact ⟨fun _ => h1, fun h2 => h1.univ_of_boundary hu hu0 hq hab hγ hr' h2⟩

/-- **The moduli space is regular** if the unstable manifold of `a` and the stable manifold of `b`
are transverse, in the blow-up or, in the boundary obstructed case, in its boundary. -/
theorem isRegular_of_transverse (h : ∀ c ∈ unstableManifold he u q a ∩ stableManifold he u q b,
      ∀ h, IsTangent e c h → (a ∈ stableClasses he u q ∧ b ∈ unstableClasses he u q → h.2.1 = 0) →
        h ∈ halfTangentSpace he u q (Iic 0) atBot a c ⊔ halfTangentSpace he u q (Ici 0) atTop b c) :
    IsRegular he u q a b := by
  refine isRegular_of_forall_apply_zero hu hu0 hq hab fun γ hγ T hT κ hκ => ?_
  have hγ' (I : Set ℝ) : IsTrajectoryOn he u (fun _ => q) I γ :=
    ⟨hγ.1, hγ.2.1, fun t _ => hγ.2.2.1 t⟩
  have hκ0 := hκ.isTangentAlong.2 0
  have h1 := h (γ 0) ⟨⟨γ, ⟨hγ' _, hγ.2.2.2.1⟩, rfl⟩, γ, ⟨hγ' _, hγ.2.2.2.2⟩, rfl⟩ (κ 0) hκ0
    fun hob => by
      obtain ⟨hr, rfl⟩ | ⟨hr, rfl⟩ := hT
      · exact absurd hob.1 (hγ.notMem_stableClasses hu hu0 hq (hr 0))
      · exact hκ.mem 0
  -- the tangent vectors orthogonal to the obstruction
  let N : Submodule ℝ (Tangent Y) :=
    { carrier := {h | IsSmoothField (h.1, h.2.2) ∧ tangentInner e (κ 0) h = 0}
      add_mem' := fun {v w} hv hw => by
        have h2 := tangentInner_smul_add_smul he hκ0.1 hv.1 hw.1 1 1
        rw [one_smul, one_smul, hv.2, hw.2, mul_zero, add_zero] at h2
        exact ⟨⟨hv.1.1.add hw.1.1, hv.1.2.add hw.1.2⟩, h2⟩
      zero_mem' := ⟨⟨contMDiff_const, contMDiff_const⟩, by simp [tangentInner, fieldInner]⟩
      smul_mem' := fun r v hv => by
        have h2 := tangentInner_smul_add_smul he hκ0.1 hv.1 hv.1 r 0
        rw [zero_smul, add_zero, hv.2, mul_zero, mul_zero, add_zero] at h2
        exact ⟨⟨(r • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp hv.1.1,
          (r • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hv.1.2⟩, h2⟩ }
  have key {I : Set ℝ} {l : Filter ℝ} (hI : I = Iic 0 ∧ l = atBot ∨ I = Ici 0 ∧ l = atTop)
      (a : CriticalClass he u q) : halfTangentSpace he u q I l a (γ 0) ≤ N := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨Γ, hΓ, hs, h0, ⟨c, w, hc, hw, hvw⟩, rfl⟩
    obtain ⟨v, hv, hv0⟩ := exists_isHalfSolution hu hu0 hq (hγ' _) hI hΓ
      (hs.mono fun s hs => hs.1) h0 hc hw hvw
    rw [← hv0]
    refine ⟨(hv.1.2 0).1, ?_⟩
    obtain ⟨hr, rfl⟩ | ⟨hr, rfl⟩ := hT
    · exact hv.tangentInner_eq_zero hu hu0 hq hγ (.inl rfl) hκ hI trivial
    · have h2 := (hv.boundary hu hu0 hq hγ.2.1 hr).tangentInner_eq_zero hu hu0 hq hγ (.inr rfl) hκ
        hI fun _ => rfl
      simpa [tangentInner, hκ.mem 0] using h2
  have h2 : tangentInner e (κ 0) (κ 0) = 0 :=
    (sup_le (key (.inl ⟨rfl, rfl⟩) a) (key (.inr ⟨rfl, rfl⟩) b) h1).2
  rw [tangentInner, add_eq_zero_iff_of_nonneg (fieldInner_self_nonneg _ _) (mul_self_nonneg _),
    mul_self_eq_zero] at h2
  have h3 := Prod.ext_iff.1 (eq_zero_of_fieldInner_self he hκ0.1 h2.1)
  exact Prod.ext h3.1 (Prod.ext h2.2 h3.2)

end RefinedNotions
