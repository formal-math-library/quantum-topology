/-
Turns and radial changes of a punctured neighbourhood in the circle times the plane.
-/
import Canon.Lemmas.Analysis.LineGluing
import Canon.Lemmas.Bordism.CircleIsotopy
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Pants.CoordinateLift
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.CoreCoordinates
import Canon.Lemmas.Surface.TorusOrientation

/-!
# Straightening a punctured neighbourhood

Around `0` in the plane a point is given by its direction and its radius.  A radial diffeomorphism
composed with a turn which depends on the radius carries the circles of radius `R s` parametrised
by any diffeomorphism of the circle to the circles of prescribed radii parametrised by the identity
or by the inversion, and is the identity outside a given disc: diffeomorphisms of the circle are
isotopic to these two through convex combinations of their lifts.

## Main results

* `SeibergWitten.TorsionSide.Pants.exists_push_near`: the straightening inside a disc.
* `SeibergWitten.TorsionSide.Pants.exists_push_far`: the straightening outside a disc.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace SeibergWitten.TorsionSide.Pants

attribute [local instance] finrank_real_complex_fact'

/-! ### Profiles -/

/-- A ray going to infinity above `b`, continued to the line above some `a > b`. -/
private theorem exists_rayExtension {b : ℝ} {u : ℝ → ℝ} {W : Set ℝ} (hW : IsOpen W)
    (hWs : Ici 0 ⊆ W) (hu : ContDiffOn ℝ ∞ u W) (hne : ∀ s, 0 ≤ s → deriv u s ≠ 0)
    (hb : ∀ s, 0 ≤ s → b < u s) (ht : Tendsto u atTop atTop) :
    ∃ (w : ℝ → ℝ) (a : ℝ), b < a ∧ ContDiff ℝ ∞ w ∧ (∀ t, 0 < deriv w t) ∧
      range w = Ioi a ∧ ∀ s, 0 ≤ s → w s = u s := by
  have hdc : ContinuousOn (deriv u) W := hu.continuousOn_deriv_of_isOpen hW (by simp)
  have hpos : ∀ s, 0 ≤ s → 0 < deriv u s := fun s hs => by
    refine (hne s hs).lt_or_gt.resolve_left fun hneg => ?_
    have hall : ∀ x, 0 ≤ x → deriv u x < 0 := fun x hx => by
      refine (hne x hx).lt_or_gt.resolve_right fun hp => ?_
      obtain ⟨y, hy, hy0⟩ := isPreconnected_Ici.intermediate_value (mem_Ici.2 hs) (mem_Ici.2 hx)
        (hdc.mono hWs) (⟨hneg.le, hp.le⟩ : (0 : ℝ) ∈ Icc (deriv u s) (deriv u x))
      exact hne y hy hy0
    have hanti : StrictAntiOn u (Ici 0) :=
      strictAntiOn_of_deriv_neg (convex_Ici 0) (hu.continuousOn.mono hWs) fun x hx =>
        hall x (mem_Ici.1 (interior_subset hx))
    obtain ⟨x, hx, hx0⟩ := ((ht.eventually_ge_atTop (u 0 + 1)).and (eventually_ge_atTop 0)).exists
    linarith [hanti.antitoneOn (self_mem_Ici (a := (0 : ℝ))) (mem_Ici.2 hx0) hx0]
  have hmono : StrictMonoOn u (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) (hu.continuousOn.mono hWs) fun x hx =>
      hpos x (mem_Ici.1 (interior_subset hx))
  set m := (b + u 0) / 2 with hm
  have h0 := hb 0 le_rfl
  set O : Set ℝ := W ∩ deriv u ⁻¹' Ioi 0 ∩ (W ∩ u ⁻¹' Ioi m)
  have hO : IsOpen O := (hdc.isOpen_inter_preimage hW isOpen_Ioi).inter
    (hu.continuousOn.isOpen_inter_preimage hW isOpen_Ioi)
  have hOs : ∀ s, 0 ≤ s → s ∈ O := fun s hs => ⟨⟨hWs hs, hpos s hs⟩, hWs hs, by
    show m < u s
    linarith [hmono.monotoneOn (self_mem_Ici (a := (0 : ℝ))) (mem_Ici.2 hs) hs]⟩
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hO 0 (hOs 0 le_rfl)
  obtain ⟨f, hf, hf', hfid, hflt⟩ := Real.exists_squash hη
  set κ : ℝ → ℝ := fun s => -f (-s)
  have hκ : ContDiff ℝ ∞ κ := (hf.comp contDiff_id.neg).neg
  have hκ' : ∀ s, 0 < deriv κ s := fun s => by
    simp only [κ]
    rw [deriv.fun_neg, deriv_comp_neg, neg_neg]
    exact hf' _
  have hκO : ∀ s, κ s ∈ O := fun s => by
    rcases le_or_gt 0 (κ s) with h | h
    · exact hOs _ h
    · refine hball ?_
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg h]
      show - -f (-s) < η
      linarith [hflt (-s)]
  have hκid : ∀ s, 0 ≤ s → κ s = s := fun s hs => by
    show -f (-s) = s
    rw [hfid _ (neg_nonpos.2 hs), neg_neg]
  have hw : ContDiff ℝ ∞ (u ∘ κ) := hu.comp_contDiff hκ fun s => (hκO s).1.1
  have hw' : ∀ t, 0 < deriv (u ∘ κ) t := fun t => by
    rw [deriv_comp t ((hu.differentiableOn (by simp)).differentiableAt
      (hW.mem_nhds (hκO t).1.1)) (hκ.differentiable (by simp) t)]
    exact mul_pos (hκO t).1.2 (hκ' t)
  have hlow : ∀ t, m < (u ∘ κ) t := fun t => (hκO t).2.2
  have hbdd : BddBelow (range (u ∘ κ)) := ⟨m, forall_mem_range.2 fun t => (hlow t).le⟩
  have hwm := strictMono_of_deriv_pos hw'
  refine ⟨u ∘ κ, sInf (range (u ∘ κ)), ?_, hw, hw', ?_, fun s hs => congrArg u (hκid s hs)⟩
  · linarith [le_csInf (range_nonempty (u ∘ κ)) (forall_mem_range.2 fun t => (hlow t).le)]
  refine Subset.antisymm (range_subset_iff.2 fun t =>
    (csInf_le hbdd (mem_range_self (t - 1))).trans_lt (hwm (sub_one_lt t))) fun y hy => ?_
  obtain ⟨-, ⟨t, rfl⟩, hty⟩ := exists_lt_of_csInf_lt (range_nonempty (u ∘ κ)) (mem_Ioi.1 hy)
  obtain ⟨x, hx, hx0⟩ := ((ht.eventually_ge_atTop y).and (eventually_ge_atTop 0)).exists
  exact mem_range_of_exists_le_of_exists_ge hw.continuous ⟨t, hty.le⟩
    ⟨x, hx.trans_eq (congrArg u (hκid x hx0)).symm⟩

/-- An increasing diffeomorphism of the line, the identity below `b`, which carries one ray above
`b` going to infinity to another. -/
private theorem exists_profile {b : ℝ} {u v : ℝ → ℝ} {W V : Set ℝ} (hW : IsOpen W)
    (hWs : Ici 0 ⊆ W) (hu : ContDiffOn ℝ ∞ u W) (hune : ∀ s, 0 ≤ s → deriv u s ≠ 0)
    (hub : ∀ s, 0 ≤ s → b < u s) (hut : Tendsto u atTop atTop) (hV : IsOpen V) (hVs : Ici 0 ⊆ V)
    (hv : ContDiffOn ℝ ∞ v V) (hvne : ∀ s, 0 ≤ s → deriv v s ≠ 0)
    (hvb : ∀ s, 0 ≤ s → b < v s) (hvt : Tendsto v atTop atTop) :
    ∃ h : ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ, (∀ t ≤ b, h t = t) ∧
      (∀ s, 0 ≤ s → h (u s) = v s) ∧ ∀ s, 0 ≤ s → u 0 ≤ u s := by
  obtain ⟨u', a, ha, hu', hu'', hur, hus⟩ := exists_rayExtension hW hWs hu hune hub hut
  obtain ⟨v', a', ha', hv', hv'', hvr, hvs⟩ := exists_rayExtension hV hVs hv hvne hvb hvt
  obtain ⟨A, hA, hA', hAid, hAlt⟩ := Real.exists_squash ha'
  obtain ⟨i, hi, hi', hiA, hiu⟩ := Real.exists_contDiff_continue hA hA' hu' hu'' hur hv' hv''
    fun s _ => ((hAlt _).trans (hvr.le (mem_range_self s))).le
  have hid : ∀ t ≤ b, i t = t := fun t ht => (hiA t (ht.trans ha.le)).trans (hAid t ht)
  have heq : ∀ s, 0 ≤ s → i (u s) = v s := fun s hs => by rw [← hus s hs, hiu s hs, hvs s hs]
  have hl : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ i := fun t => by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall hi.contMDiff) ?_
    rw [mfderiv_eq_fderiv, ((hi.differentiable (by simp) t).hasDerivAt.hasFDerivAt).fderiv]
    exact show Function.Bijective fun x : ℝ => x * deriv i t from
      ⟨fun x y h => mul_right_cancel₀ (hi' t).ne' h,
        fun y => ⟨y / deriv i t, div_mul_cancel₀ y (hi' t).ne'⟩⟩
  have hbij : Function.Bijective i := by
    refine ⟨(strictMono_of_deriv_pos hi').injective, fun y => ?_⟩
    obtain ⟨s, hs, hs0⟩ := ((hvt.eventually_ge_atTop y).and (eventually_ge_atTop 0)).exists
    exact mem_range_of_exists_le_of_exists_ge hi.continuous
      ⟨min y b, (hid _ (min_le_right _ _)).trans_le (min_le_left _ _)⟩
      ⟨u s, hs.trans_eq (heq s hs0).symm⟩
  refine ⟨hl.diffeomorphOfBijective hbij, hid, heq, fun s hs => ?_⟩
  rw [← hus s hs, ← hus 0 le_rfl]
  exact (strictMono_of_deriv_pos hu'').monotone hs

/-! ### The turn -/

/-- The map of the circles at the levels of a line which is covered by a map of the plane. -/
private def lineTwist (K : ℝ × ℝ → ℝ) (p : ℝ × Circle) : ℝ × Circle :=
  (p.1, Circle.exp (K (p.1, Complex.arg (p.2 : ℂ))))

private theorem lineTwist_exp {K : ℝ × ℝ → ℝ}
    (hK : ∀ (s θ : ℝ) (k : ℤ), K (s, θ + k * (2 * Real.pi)) = K (s, θ) + k * (2 * Real.pi))
    (s θ : ℝ) : lineTwist K (s, Circle.exp θ) = (s, Circle.exp (K (s, θ))) := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp θ))
  refine Prod.ext rfl ?_
  show Circle.exp (K (s, Complex.arg (Circle.exp θ : ℂ))) = _
  rw [hk, hK, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]

private theorem contMDiff_lineTwist {K : ℝ × ℝ → ℝ} (hKs : ContDiff ℝ ∞ K)
    (hK : ∀ (s θ : ℝ) (k : ℤ), K (s, θ + k * (2 * Real.pi)) = K (s, θ) + k * (2 * Real.pi)) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞ (lineTwist K) := by
  have hπ : SmoothCover.HasSmoothSections (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞
      (Prod.map (id : ℝ → ℝ) Circle.exp) :=
    SmoothCover.hasSmoothSections_id.prodMap SmoothCover.hasSmoothSections_circleExp
  exact hπ.contMDiff_of_lift (contMDiff_id.prodMap contMDiff_circleExp)
    (G := fun q : ℝ × ℝ => (q.1, K q))
    (contMDiff_fst.prodMk (hKs.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)))
    fun q => lineTwist_exp hK q.1 q.2

/-- A diffeomorphism of the circle preserving the orientation, reached from the identity along
the levels of a line. -/
private theorem exists_levelTurn (d : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle)
    (hd : Surface.circleOrientation.Preserves Surface.circleOrientation d) :
    ∃ Λ : (ℝ × Circle) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 1), 𝓘(ℝ, ℝ).prod (𝓡 1)⟯ (ℝ × Circle),
      (∀ p, (Λ p).1 = p.1) ∧ (∀ p : ℝ × Circle, p.1 ≤ 1 / 3 → Λ p = p) ∧
      ∀ p : ℝ × Circle, 2 / 3 ≤ p.1 → Λ p = (p.1, d p.2) := by
  obtain ⟨D, hDs, hDe, hDk, hDpos⟩ := Circle.exists_lift_of_preserves d hd
  have hKs := Circle.contDiff_straightLine hDs
  have hKk := Circle.straightLine_add_int_mul hDk
  obtain ⟨G, hGs, hKG, hGK⟩ := Circle.exists_contDiff_fibrewise_inverse hKs
    (Circle.fderiv_straightLine_pos hDs hDpos) fun s => Circle.surjective_of_add_int_mul
      (hKs.continuous.comp (Continuous.prodMk_right s)) fun t k => hKk s t k
  have hGk : ∀ (s θ : ℝ) (k : ℤ),
      G (s, θ + k * (2 * Real.pi)) = G (s, θ) + k * (2 * Real.pi) := fun s θ k => by
    have h := hKk s (G (s, θ)) k
    rw [hKG] at h
    rw [← h, hGK]
  refine ⟨{ toFun := lineTwist (Circle.straightLine D)
            invFun := lineTwist G
            left_inv := fun p => ?_
            right_inv := fun p => ?_
            contMDiff_toFun := contMDiff_lineTwist hKs hKk
            contMDiff_invFun := contMDiff_lineTwist hGs hGk }, fun p => rfl,
    fun p hp => ?_, fun p hp => ?_⟩
  · refine (lineTwist_exp hGk p.1 _).trans ?_
    rw [hGK, Circle.exp_arg]
  · refine (lineTwist_exp hKk p.1 _).trans ?_
    rw [hKG, Circle.exp_arg]
  · refine Prod.ext rfl ?_
    show Circle.exp (Circle.straightLine D (p.1, Complex.arg (p.2 : ℂ))) = p.2
    rw [Circle.straightLine, Circle.isotopyStep_of_le hp, zero_mul, add_zero, Circle.exp_arg]
  · refine Prod.ext rfl ?_
    show Circle.exp (Circle.straightLine D (p.1, Complex.arg (p.2 : ℂ))) = d p.2
    rw [Circle.straightLine, Circle.isotopyStep_of_ge hp, one_mul, add_sub_cancel, hDe,
      Circle.exp_arg]

/-- A diffeomorphism of the circle preserves the orientation after the identity or the
inversion. -/
private theorem exists_preserves_trans_circleFlip (d : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle) :
    ∃ δ, Surface.circleOrientation.Preserves Surface.circleOrientation
      (d.trans (circleFlip δ)) := by
  rcases Manifold.Orientation.forall_preservesAt_or_forall_neg Surface.circleOrientation
    Surface.circleOrientation (n := ∞) (by simp) isPreconnected_univ
    (fun x _ => d.isLocalDiffeomorph x) with h | h
  · exact ⟨false, fun x => h x (mem_univ x)⟩
  · refine ⟨true, fun x => ?_⟩
    have h' := Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.preservesAt_neg_neg_iff.2
        (Surface.reverses_circleOrientation_inv (d x)))
      (h x (mem_univ x)) ((contMDiff_inv (𝓡 1) 1).mdifferentiableAt one_ne_zero)
      (d.contMDiff.mdifferentiableAt (by simp))
    rw [Manifold.Orientation.neg_neg] at h'
    exact h'

/-- **The turn of a half cylinder**: the identity below `b`, it carries the circles at the heights
`u s` parametrised by `γ` to those at the heights `v s` parametrised by the identity or by the
inversion. -/
private theorem exists_turn (γ : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle) {b : ℝ} {u v : ℝ → ℝ}
    {W V : Set ℝ} (hW : IsOpen W) (hWs : Ici 0 ⊆ W) (hu : ContDiffOn ℝ ∞ u W)
    (hune : ∀ s, 0 ≤ s → deriv u s ≠ 0) (hub : ∀ s, 0 ≤ s → b < u s)
    (hut : Tendsto u atTop atTop) (hV : IsOpen V) (hVs : Ici 0 ⊆ V) (hv : ContDiffOn ℝ ∞ v V)
    (hvne : ∀ s, 0 ≤ s → deriv v s ≠ 0) (hvb : ∀ s, 0 ≤ s → b < v s)
    (hvt : Tendsto v atTop atTop) :
    ∃ (δ : Bool) (P : (Circle × ℝ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℝ), (𝓡 1).prod 𝓘(ℝ, ℝ)⟯ (Circle × ℝ)),
      (∀ z, ∀ t ≤ b, P (z, t) = (z, t)) ∧
      ∀ z s, 0 ≤ s → P (γ z, u s) = (circleFlip δ z, v s) := by
  obtain ⟨h, hid, heq, hmin⟩ :=
    exists_profile hW hWs hu hune hub hut hV hVs hv hvne hvb hvt
  obtain ⟨δ, hδ⟩ := exists_preserves_trans_circleFlip γ.symm
  obtain ⟨Λ, hfst, hlow, hhigh⟩ := exists_levelTurn _ hδ
  have hub0 : 0 < u 0 - b := sub_pos.2 (hub 0 le_rfl)
  have hfst' : ∀ p, (Λ.symm p).1 = p.1 := fun p => by
    conv_rhs => rw [← Λ.apply_symm_apply p, hfst]
  let c : ℝ → ℝ := fun t => (t - b) / (u 0 - b)
  have hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ c :=
    ((contDiff_id.sub contDiff_const).div_const _).contMDiff
  refine ⟨δ,
    { toFun := fun p => ((Λ (c p.2, p.1)).2, h p.2)
      invFun := fun p => ((Λ.symm (c (h.symm p.2), p.1)).2, h.symm p.2)
      left_inv := fun p => ?_
      right_inv := fun p => ?_
      contMDiff_toFun := ?_
      contMDiff_invFun := ?_ }, fun z t ht => ?_, fun z s hs => ?_⟩
  · refine Prod.ext ?_ (h.symm_apply_apply p.2)
    show (Λ.symm (c (h.symm (h p.2)), (Λ (c p.2, p.1)).2)).2 = p.1
    rw [h.symm_apply_apply,
      show (c p.2, (Λ (c p.2, p.1)).2) = Λ (c p.2, p.1) from
        Prod.ext (hfst (c p.2, p.1)).symm rfl,
      Λ.symm_apply_apply]
  · refine Prod.ext ?_ (h.apply_symm_apply p.2)
    show (Λ (c (h.symm p.2), (Λ.symm (c (h.symm p.2), p.1)).2)).2 = p.1
    rw [show (c (h.symm p.2), (Λ.symm (c (h.symm p.2), p.1)).2) = Λ.symm (c (h.symm p.2), p.1)
      from Prod.ext (hfst' (c (h.symm p.2), p.1)).symm rfl, Λ.apply_symm_apply]
  · exact (contMDiff_snd.comp (Λ.contMDiff.comp ((hc.comp contMDiff_snd).prodMk contMDiff_fst)))
      |>.prodMk (h.contMDiff.comp contMDiff_snd)
  · have ht := h.symm.contMDiff.comp
      (contMDiff_snd (I := 𝓡 1) (J := 𝓘(ℝ, ℝ)) (M := Circle) (N := ℝ) (n := ∞))
    exact (contMDiff_snd.comp (Λ.symm.contMDiff.comp ((hc.comp ht).prodMk contMDiff_fst)))
      |>.prodMk ht
  · refine Prod.ext ?_ (hid t ht)
    show (Λ (c t, z)).2 = z
    rw [hlow _ (le_trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) hub0.le) (by norm_num))]
  · refine Prod.ext ?_ (heq s hs)
    show (Λ (c (u s), γ z)).2 = circleFlip δ z
    rw [hhigh _ (le_trans (by norm_num)
      ((one_le_div hub0).2 (by linarith [hmin s hs]) : 1 ≤ c (u s)))]
    exact congrArg (circleFlip δ) (γ.symm_apply_apply z)

/-! ### In the circle times the plane -/

/-- A map of directions and logarithmic radii, as a map of the circle times the plane which fixes
the core. -/
private def planeTurn (P : Circle × ℝ → Circle × ℝ) : Circle × ℂ → Circle × ℂ :=
  Function.extend coreCoordinates
    (fun p => coreCoordinates ((p.1.1, (P (p.1.2, p.2)).1), (P (p.1.2, p.2)).2)) id

private theorem planeTurn_core (P : Circle × ℝ → Circle × ℝ) (a z : Circle) (t : ℝ) :
    planeTurn P (coreCoordinates ((a, z), t)) =
      coreCoordinates ((a, (P (z, t)).1), (P (z, t)).2) :=
  injective_coreCoordinates.extend_apply _ _ _

private theorem planeTurn_zero (P : Circle × ℝ → Circle × ℝ) {q : Circle × ℂ} (hq : q.2 = 0) :
    planeTurn P q = q :=
  Function.extend_apply' _ _ _ fun ⟨p, hp⟩ =>
    snd_coreCoordinates_ne_zero p (by rw [hp, hq])

private theorem planeTurn_of_eq_self {P : Circle × ℝ → Circle × ℝ} {q : Circle × ℂ}
    (h : ∀ z, q.2 ≠ 0 → P (z, -Real.log ‖q.2‖) = (z, -Real.log ‖q.2‖)) : planeTurn P q = q := by
  by_cases hq : q.2 = 0
  · exact planeTurn_zero P hq
  obtain ⟨⟨⟨a, z⟩, t⟩, rfl⟩ := range_coreCoordinates.ge hq
  have h' := h z hq
  rw [norm_snd_coreCoordinates, Real.log_exp, neg_neg] at h'
  rw [planeTurn_core, h']

private theorem planeTurn_planeTurn {P Q : Circle × ℝ → Circle × ℝ} (h : ∀ p, P (Q p) = p)
    (q : Circle × ℂ) : planeTurn P (planeTurn Q q) = q := by
  by_cases hq : q.2 = 0
  · rw [planeTurn_zero Q hq, planeTurn_zero P hq]
  obtain ⟨⟨⟨a, z⟩, t⟩, rfl⟩ := range_coreCoordinates.ge hq
  rw [planeTurn_core, planeTurn_core, Prod.mk.eta, h]

private theorem bijective_planeTurn
    (P : (Circle × ℝ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℝ), (𝓡 1).prod 𝓘(ℝ, ℝ)⟯ (Circle × ℝ)) :
    Function.Bijective (planeTurn P) :=
  ⟨Function.LeftInverse.injective (planeTurn_planeTurn P.symm_apply_apply),
    Function.RightInverse.surjective (planeTurn_planeTurn P.apply_symm_apply)⟩

private theorem isLocalDiffeomorphAt_planeTurn
    (P : (Circle × ℝ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℝ), (𝓡 1).prod 𝓘(ℝ, ℝ)⟯ (Circle × ℝ))
    {q : Circle × ℂ} (hq : q.2 ≠ 0) :
    IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (planeTurn P) q := by
  obtain ⟨p, rfl⟩ := range_coreCoordinates.ge hq
  have hsm : ∀ Q : (Circle × ℝ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℝ), (𝓡 1).prod 𝓘(ℝ, ℝ)⟯ (Circle × ℝ),
      ContMDiff endModel endModel ∞
        fun p : Torus × ℝ => ((p.1.1, (Q (p.1.2, p.2)).1), (Q (p.1.2, p.2)).2) := fun Q => by
    have h : ContMDiff endModel ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ fun p : Torus × ℝ => Q (p.1.2, p.2) :=
      Q.contMDiff.comp ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)
    exact ((contMDiff_fst.comp contMDiff_fst).prodMk (contMDiff_fst.comp h)).prodMk
      (contMDiff_snd.comp h)
  let T : (Torus × ℝ) ≃ₘ^∞⟮endModel, endModel⟯ (Torus × ℝ) :=
    { toFun := fun p => ((p.1.1, (P (p.1.2, p.2)).1), (P (p.1.2, p.2)).2)
      invFun := fun p => ((p.1.1, (P.symm (p.1.2, p.2)).1), (P.symm (p.1.2, p.2)).2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      contMDiff_toFun := hsm P
      contMDiff_invFun := hsm P.symm }
  refine Manifold.isLocalDiffeomorphAt_of_comp_right (isLocalDiffeomorph_coreCoordinates p) ?_
  rw [show planeTurn P ∘ coreCoordinates = coreCoordinates ∘ T from
    funext fun p => planeTurn_core P p.1.1 p.1.2 p.2]
  exact IsLocalDiffeomorphAt.comp ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ) (T.isLocalDiffeomorph p)
    (isLocalDiffeomorph_coreCoordinates _)

private theorem eq_coreCoordinates {r : ℝ} (hr : 0 < r) (a z : Circle) :
    ((a, r • (z : ℂ)) : Circle × ℂ) = coreCoordinates ((a, z), -Real.log r) := by
  refine Prod.ext rfl ?_
  show r • (z : ℂ) = Real.exp (- -Real.log r) • (z : ℂ)
  rw [neg_neg, Real.exp_log hr]

/-- The logarithm of a positive smooth function on a neighbourhood of a ray. -/
private theorem exists_log_ray {R : ℝ → ℝ} {W : Set ℝ} (hW : IsOpen W) (hWs : Ici 0 ⊆ W)
    (hR : ContDiffOn ℝ ∞ R W) (hR' : ∀ s, 0 ≤ s → deriv R s ≠ 0) (hpos : ∀ s, 0 ≤ s → 0 < R s) :
    ∃ W' : Set ℝ, IsOpen W' ∧ Ici 0 ⊆ W' ∧ ContDiffOn ℝ ∞ (fun s => Real.log (R s)) W' ∧
      ∀ s, 0 ≤ s → deriv (fun s => Real.log (R s)) s ≠ 0 := by
  refine ⟨W ∩ R ⁻¹' Ioi 0, hR.continuousOn.isOpen_inter_preimage hW isOpen_Ioi,
    fun s hs => ⟨hWs hs, hpos s hs⟩, (hR.mono inter_subset_left).log fun s hs => hs.2.ne',
    fun s hs => ?_⟩
  rw [(((hR.differentiableOn (by simp)).differentiableAt
    (hW.mem_nhds (hWs hs))).hasDerivAt.log (hpos s hs).ne').deriv]
  exact div_ne_zero (hR' s hs) (hpos s hs).ne'

/-- **Straightening inside a disc.**  A bijection of the circle times the plane which is the
identity on the core and outside radius `c` carries the circles of radius `R s` parametrised by
`γ` to those of logarithmic radius `-v s` parametrised by the identity or by the inversion. -/
theorem exists_push_near (γ : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle) {c : ℝ} (hc : 0 < c) {R v : ℝ → ℝ}
    {W : Set ℝ} (hW : IsOpen W) (hWs : Ici 0 ⊆ W) (hR : ContDiffOn ℝ ∞ R W)
    (hR' : ∀ s, 0 ≤ s → deriv R s ≠ 0) (hpos : ∀ s, 0 ≤ s → 0 < R s)
    (hlt : ∀ s, 0 ≤ s → R s < c) (hlim : Tendsto R atTop (𝓝 0)) (hv : ContDiff ℝ ∞ v)
    (hv' : ∀ s, 0 < deriv v s) (hvlt : ∀ s, -Real.log c < v s) (hvlim : Tendsto v atTop atTop) :
    ∃ (δ : Bool) (H : Circle × ℂ → Circle × ℂ), Function.Bijective H ∧
      (∀ q, c ≤ ‖q.2‖ → H q = q) ∧ (∀ q, q.2 = 0 → H q = q) ∧
      (∀ q, q.2 ≠ 0 →
        IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ H q) ∧
      ∀ a z s, 0 ≤ s →
        H (a, R s • (γ z : ℂ)) = coreCoordinates ((a, circleFlip δ z), v s) := by
  obtain ⟨W', hW', hWs', hlog, hlog'⟩ := exists_log_ray hW hWs hR hR' hpos
  have hlogt : Tendsto (fun s => -Real.log (R s)) atTop atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.2 ⟨hlim, (eventually_ge_atTop 0).mono hpos⟩))
  obtain ⟨δ, P, hid, hP⟩ := exists_turn γ (b := -Real.log c) hW' hWs' hlog.neg
    (fun s hs => by rw [deriv.fun_neg]; exact neg_ne_zero.2 (hlog' s hs))
    (fun s hs => neg_lt_neg (Real.log_lt_log (hpos s hs) (hlt s hs))) hlogt
    isOpen_univ (subset_univ _) hv.contDiffOn (fun s _ => (hv' s).ne') (fun s _ => hvlt s) hvlim
  refine ⟨δ, planeTurn P, bijective_planeTurn P, fun q hq => planeTurn_of_eq_self fun z _ =>
    hid z _ (neg_le_neg (Real.log_le_log hc hq)), fun q => planeTurn_zero P,
    fun q => isLocalDiffeomorphAt_planeTurn P, fun a z s hs => ?_⟩
  rw [eq_coreCoordinates (hpos s hs), planeTurn_core, hP z s hs]

/-- **Straightening outside a disc.**  A bijection of the circle times the plane which is the
identity inside radius `c` carries the circles of radius `R s` parametrised by `γ` to those of
logarithmic radius `v s` parametrised by the identity or by the inversion. -/
theorem exists_push_far (γ : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle) {c : ℝ} (hc : 0 < c) {R v : ℝ → ℝ}
    {W : Set ℝ} (hW : IsOpen W) (hWs : Ici 0 ⊆ W) (hR : ContDiffOn ℝ ∞ R W)
    (hR' : ∀ s, 0 ≤ s → deriv R s ≠ 0) (hgt : ∀ s, 0 ≤ s → c < R s)
    (hlim : Tendsto R atTop atTop) (hv : ContDiff ℝ ∞ v) (hv' : ∀ s, 0 < deriv v s)
    (hvgt : ∀ s, Real.log c < v s) (hvlim : Tendsto v atTop atTop) :
    ∃ (δ : Bool) (H : Circle × ℂ → Circle × ℂ), Function.Bijective H ∧
      (∀ q, ‖q.2‖ ≤ c → H q = q) ∧
      (∀ q, q.2 ≠ 0 →
        IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ H q) ∧
      ∀ a z s, 0 ≤ s →
        H (a, R s • (γ z : ℂ)) = coreCoordinates ((a, circleFlip δ z), -v s) := by
  have hpos : ∀ s, 0 ≤ s → 0 < R s := fun s hs => hc.trans (hgt s hs)
  obtain ⟨W', hW', hWs', hlog, hlog'⟩ := exists_log_ray hW hWs hR hR' hpos
  obtain ⟨δ, P, hid, hP⟩ := exists_turn γ (b := Real.log c) hW' hWs' hlog hlog'
    (fun s hs => Real.log_lt_log hc (hgt s hs)) (Real.tendsto_log_atTop.comp hlim)
    isOpen_univ (subset_univ _) hv.contDiffOn (fun s _ => (hv' s).ne') (fun s _ => hvgt s) hvlim
  let σ : (Circle × ℝ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℝ), (𝓡 1).prod 𝓘(ℝ, ℝ)⟯ (Circle × ℝ) :=
    (Diffeomorph.refl (𝓡 1) Circle ∞).prodCongr (ContinuousLinearEquiv.neg ℝ).toDiffeomorph
  refine ⟨δ, planeTurn ((σ.trans P).trans σ), bijective_planeTurn _,
    fun q hq => planeTurn_of_eq_self fun z hq0 => ?_,
    fun q => isLocalDiffeomorphAt_planeTurn _, fun a z s hs => ?_⟩
  · show σ (P (z, - -Real.log ‖q.2‖)) = _
    rw [neg_neg, hid z _ (Real.log_le_log (norm_pos_iff.2 hq0) hq)]
    rfl
  · rw [eq_coreCoordinates (hpos s hs), planeTurn_core]
    show coreCoordinates ((a, (σ (P (γ z, - -Real.log (R s)))).1),
      (σ (P (γ z, - -Real.log (R s)))).2) = _
    rw [neg_neg, hP z s hs]
    rfl

end SeibergWitten.TorsionSide.Pants

end
