import Canon.Other.Proofs.Lemmas.Knot.CapMoves
import Canon.Other.Proofs.Lemmas.Knot.DiffeoIsotopy
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopy
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopyExtension
import Canon.Other.Proofs.Lemmas.Knot.Tie.LongKnotOf
import Canon.Other.Proofs.Lemmas.Knot.Tie.Stabiliser
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.WindowFamily

/-!
# Sums formed by tying depend on the knot types alone

An ambient isotopy carrying a knot onto another, parameter by parameter, carries charts and ties
along. Two charts at one parameter differ by a diffeomorphism fixing a segment of the axis; it is
shrunk to its linear part by the Alexander family, and that part is joined to the identity by
linear maps fixing the axis. So ties and long knots do not depend on the chart.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function Real

namespace Canon.Tie

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Isotopic knots are carried onto each other by an ambient isotopy with any shift of the
parameter. -/
theorem exists_isotopy_curve {K K' : Knot} (h : K.1.IsIsotopic K'.1) (c : ℝ) :
    ∃ ψ : AmbientIsotopy, ∀ t, ψ.toFun 1 (K.curve t) = K'.curve (t + c) := by
  obtain ⟨e, φ, g, hg⟩ := h
  have hK : (0 : ℕ) < K.1.numComponents := Nat.one_pos.trans_eq (K.2 : K.1.numComponents = 1).symm
  set g₀ := g ⟨0, hK⟩
  have hφ : ∀ t, φ.toFun 1 (K.curve t) = K'.curve (g₀.toFun t) := fun t => by
    have := hg ⟨0, hK⟩ t
    rwa [Knot.curve_apply, Knot.curve_apply] at this
  set H : ℝ → ℝ → E := fun u t => K'.curve
    ((1 - smoothTransition u) * g₀.toFun t + smoothTransition u * (t + c)) with hH
  obtain ⟨ψ, hψ⟩ := Link.exists_ambientIsotopy_of_family (n := 1) (H := fun _ => H) (a := 0) (b := 1)
    (fun _ => by
      have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => smoothTransition p.1 :=
        smoothTransition.contDiff.comp contDiff_fst
      exact K'.contDiff_curve.comp (((contDiff_const.sub hs).mul
        (g₀.smooth.comp contDiff_snd)).add (hs.mul (contDiff_snd.add contDiff_const))))
    (fun u _ => by
      set v := smoothTransition u
      have hv0 : 0 ≤ v := smoothTransition.nonneg u
      have hv1 : v ≤ 1 := smoothTransition.le_one u
      let k : CircleReparam :=
        { toFun := fun t => (1 - v) * g₀.toFun t + v * (t + c)
          smooth := (contDiff_const.mul g₀.smooth).add
            (contDiff_const.mul (contDiff_id.add contDiff_const))
          deriv_pos := fun t => by
            have hd : HasDerivAt (fun t => (1 - v) * g₀.toFun t + v * (t + c))
                ((1 - v) * deriv g₀.toFun t + v * 1) t :=
              ((g₀.differentiable t).hasDerivAt.const_mul _).add
                (((hasDerivAt_id' t).add_const c).const_mul _)
            rw [hd.deriv]
            have := g₀.deriv_pos t
            rcases eq_or_lt_of_le hv0 with e' | e'
            · simpa [← e'] using this
            · nlinarith
          map_add_one := fun t => by rw [g₀.map_add_one]; ring }
      refine ⟨(K'.reparam k).1, finCongr (K'.reparam k).2.symm, fun i => ?_⟩
      rw [Knot.curve_apply]
      rfl)
  refine ⟨φ.trans ψ, fun t => ?_⟩
  show ψ.toFun 1 (φ.toFun 1 _) = _
  have := hψ 0 t
  simp only [hH, smoothTransition.zero, smoothTransition.one, sub_zero, one_mul, zero_mul,
    add_zero, sub_self, zero_add] at this
  rwa [hφ]

variable {K K' : Knot} {χ χ' ψ : AmbientIsotopy} {t₀ W c : ℝ}

/-- An isotopy carrying a knot onto another carries its clear charts along. -/
theorem IsClear.transport (hc : IsClear K χ t₀ W)
    (hψ : ∀ t, ψ.toFun 1 (K.curve t) = K'.curve (t + c)) :
    IsClear K' (χ.trans ψ) (t₀ + c) W where
  pos := hc.pos
  le_half := hc.le_half
  eq_curve s hs := by
    show ψ.toFun 1 (χ.toFun 1 _) = _
    rw [hc.eq_curve s hs, hψ, add_right_comm]
  eq_offset x t hx he := by
    have h1 : K'.curve t = ψ.toFun 1 (K.curve (t - c)) := by rw [hψ, sub_add_cancel]
    have h2 : K.curve (t - c) = χ.toFun 1 x := ψ.injective_at 1 (h1.symm.trans he)
    rw [hc.eq_offset x _ hx h2]
    congr 1
    rw [Knot.offset, Knot.offset, show t - c - t₀ = t - (t₀ + c) by ring]

/-- The long knot is unchanged when knot and chart are carried along. -/
theorem longFun_transport (hψ : ∀ t, ψ.toFun 1 (K.curve t) = K'.curve (t + c)) (φ : ℝ → ℝ) :
    longFun K' (χ.trans ψ) (t₀ + c) φ = longFun K χ t₀ φ := by
  funext s
  show inversion (χ.invFun 1 (ψ.invFun 1 (K'.curve (t₀ + c + φ s)))) = _
  rw [add_right_comm, ← hψ, ψ.left_inv]
  rfl

/-- A tie is carried along with the knot and the chart. -/
theorem IsTie.transport {ℓ : ℝ → E} {M : Knot} (h : IsTie K χ t₀ ℓ M)
    (hψ : ∀ t, ψ.toFun 1 (K.curve t) = K'.curve (t + c)) :
    ∃ M' : Knot, IsTie K' (χ.trans ψ) (t₀ + c) ℓ M' ∧ M.type = M'.type := by
  obtain ⟨W, r, R, hc, hℓ, hr, hW, hM⟩ := h
  refine ⟨(M.reparam (CircleReparam.shift (-c))).move ψ,
    ⟨W, r, R, hc.transport hψ, hℓ, hr, hW, funext fun t => ?_⟩,
    Knot.type_eq_iff.2 ((M.isIsotopic_reparam _).trans (Knot.isIsotopic_move _ _))⟩
  rw [Knot.move_curve_apply, Knot.reparam_curve, hM]
  show ψ.toFun 1 (Knot.replaceFun K t₀ W _ (t + -c)) = Knot.replaceFun K' (t₀ + c) W _ t
  have ho : Knot.offset t₀ (t + -c) = Knot.offset (t₀ + c) t := by
    rw [Knot.offset, Knot.offset, show t + -c - t₀ = t - (t₀ + c) by ring]
  rw [Knot.replaceFun, Knot.replaceFun, ho]
  split_ifs with h'
  · rfl
  · rw [hψ, neg_add_cancel_right]

/-- The change between two charts at one parameter, shrunk to its linear part: a smooth family of
diffeomorphisms fixing the origin that keep a segment of the axis fixed. -/
theorem exists_overlap (hc : IsClear K χ t₀ W) (hc' : IsClear K χ' t₀ W) :
    ∃ (Θ Θ' : ℝ → E → E) (A : E →L[ℝ] E),
      ContDiff ℝ ∞ (uncurry Θ) ∧ ContDiff ℝ ∞ (uncurry Θ') ∧
      (∀ v x, Θ' v (Θ v x) = x) ∧ (∀ v, Θ v 0 = 0) ∧
      (∀ v s, |v * s| ≤ W → Θ v (axis s) = axis s) ∧
      (∀ v x, v • Θ v x = χ'.invFun 1 (χ.toFun 1 (v • x))) ∧
      (∀ x, Θ 0 x = A x) ∧ 0 < A.det ∧ A (axis 1) = axis 1 := by
  set θ := χ.trans χ'.symm with hθ
  have hfix : ∀ s, |s| ≤ W → θ.toFun 1 (axis s) = axis s := fun s hs => by
    show χ'.invFun 1 (χ.toFun 1 _) = _
    rw [hc.eq_curve s hs, ← hc'.eq_curve s hs, χ'.left_inv]
  have h0 : θ.toFun 1 0 = 0 := by simpa using hfix 0 (by simp [hc.pos.le])
  have h0' : θ.invFun 1 0 = 0 := by
    conv_lhs => rw [← h0]
    exact θ.left_inv 1 0
  set A := fderiv ℝ (θ.toFun 1) 0 with hA
  have hs1 := θ.smooth_at 1
  have hs2 := θ.smooth_inv_at 1
  have hA1 : A (axis 1) = axis 1 := by
    have h1 : HasDerivAt (fun s => θ.toFun 1 (axis s)) (A (axis 1)) 0 := by
      have := (hs1.differentiable (by simp) (axis 0)).hasFDerivAt.comp_hasDerivAt 0
        (hasDerivAt_axis 0)
      rwa [axis_zero] at this
    have h2 : (fun s => θ.toFun 1 (axis s)) =ᶠ[𝓝 0] axis := by
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hc.pos] with s hs
      exact hfix s (by simpa [Real.norm_eq_abs] using hs)
    exact (h1.congr_of_eventuallyEq h2.symm).unique (hasDerivAt_axis 0)
  have hzero : ∀ x, alexanderFamily (θ.toFun 1) 0 x = A x := fun x => by
    simp [alexanderFamily, hA]
  refine ⟨alexanderFamily (θ.toFun 1),
    alexanderFamily (θ.invFun 1), A,
    contDiff_alexanderFamily hs1, contDiff_alexanderFamily hs2,
    fun v x => ?_, fun v => by simp [alexanderFamily], fun v s hs => ?_,
    fun v x => smul_alexanderFamily hs1 h0 v x, hzero,
    θ.det_fderiv_pos 1 0, hA1⟩
  · rcases eq_or_ne v 0 with rfl | hv
    · have hc := ((hs2.differentiable (by simp) (θ.toFun 1 0)).hasFDerivAt.comp 0
        (hs1.differentiable (by simp) 0).hasFDerivAt).fderiv
      rw [show θ.invFun 1 ∘ θ.toFun 1 = id from funext (θ.left_inv 1), fderiv_id, h0] at hc
      rw [hzero]
      simpa [alexanderFamily, hA] using
        (congrArg (fun f : E →L[ℝ] E => f x) hc).symm
    · apply smul_right_injective E hv
      show v • _ = v • _
      rw [smul_alexanderFamily hs2 h0',
        smul_alexanderFamily hs1 h0, θ.left_inv]
  · rcases eq_or_ne v 0 with rfl | hv
    · rw [hzero, show axis s = s • axis 1 by rw [smul_axis, mul_one], map_smul, hA1]
    · apply smul_right_injective E hv
      show v • _ = v • _
      rw [smul_alexanderFamily hs1 h0, smul_axis, hfix _ hs]

/-- A linear path fixing the axis moves a long knot through long knots. -/
theorem IsLongKnot.exists_linear_family {R : ℝ} {ℓ : ℝ → E} (hℓ : IsLongKnot R ℓ)
    {γ : ℝ → E →L[ℝ] E} (hγ : ContDiff ℝ ∞ γ) (hu : ∀ u, IsUnit (γ u))
    (hfix : ∀ u s, γ u (axis s) = axis s) :
    ∃ R', R ≤ R' ∧ ∀ u ∈ Icc (0 : ℝ) 1, IsLongKnot R' fun s => γ u (ℓ s) := by
  have hleft : ∀ u (y : E), (Ring.inverse (γ u) : E →L[ℝ] E) (γ u y) = y := fun u y => by
    simpa using congrArg (fun f : E →L[ℝ] E => f y) (Ring.inverse_mul_cancel _ (hu u))
  refine exists_radius (L := fun u s => γ u (ℓ s))
    ((hγ.comp contDiff_fst).clm_apply (hℓ.smooth.comp contDiff_snd))
    (fun u s hs => by rw [hℓ.eq_axis s hs, hfix]) (fun u _ s => ?_)
    (fun u _ => (Function.LeftInverse.injective (hleft u)).comp hℓ.injective)
  exact deriv_comp_ne_zero (g := γ u) (h := ⇑(Ring.inverse (γ u) : E →L[ℝ] E))
    (hℓ.smooth.differentiable (by simp) s) (γ u).differentiableAt
    (Ring.inverse (γ u)).differentiableAt (Eventually.of_forall fun y => hleft u _)
    (hℓ.deriv_ne_zero s)

/-- Ties of one long knot into two charts at the same parameter have one type. -/
theorem IsTie.type_eq_of_chart {ℓ : ℝ → E} {M M' : Knot} (h : IsTie K χ t₀ ℓ M)
    (h' : IsTie K χ' t₀ ℓ M') : M.type = M'.type := by
  obtain ⟨W₁, -, R, hc₁, hℓ, -⟩ := id h
  obtain ⟨W₂, -, -, hc₂, -⟩ := id h'
  set W := min W₁ W₂
  have hW : 0 < W := lt_min hc₁.pos hc₂.pos
  have hc := hc₁.mono hW (min_le_left _ _)
  have hc' := hc₂.mono hW (min_le_right _ _)
  obtain ⟨Θ, Θ', A, hΘ, hΘ', hinv, hΘ0, hfix, hsm, hzero, hdet, hA1⟩ := exists_overlap hc hc'
  obtain ⟨γ, hγ, hγu, hγfix, hγ0, hγ1⟩ := exists_path_fixing_axis hdet hA1
  obtain ⟨R', hR', hlong⟩ := hℓ.exists_linear_family hγ hγu hγfix
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_closedBall (0 : E) R)).exists_bound_of_continuousOn hΘ.continuous.continuousOn
  have hR0 := hℓ.radius_pos
  set D := max (max R R') C + 1 with hD
  have hD0 : 0 < D := by linarith [le_max_left (max R R') C, le_max_left R R']
  set r := min 1 (W / (2 * D)) with hr_def
  have hr : 0 < r := lt_min one_pos (by positivity)
  have hrD : r * D < W := by
    calc r * D ≤ W / (2 * D) * D := mul_le_mul_of_nonneg_right (min_le_right _ _) hD0.le
      _ = W / 2 := by field_simp
      _ < W := half_lt_self hW
  have hle : ∀ X, X ≤ D → r * X < W := fun X hX =>
    (mul_le_mul_of_nonneg_left hX hr.le).trans_lt hrD
  have hrR : r * R < W := hle _ (by linarith [le_max_left (max R R') C, le_max_left R R'])
  have hrR' : r * R' < W := hle _ (by linarith [le_max_left (max R R') C, le_max_right R R'])
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨P, hP⟩ := exists_tie hc hℓ hr hrR
  have hℓ' : IsLongKnot R' fun s => A (ℓ s) := by simpa [hγ1] using hlong 1 h1
  obtain ⟨Q, hQ⟩ := exists_tie hc' hℓ' hr hrR'
  have hPM : M.type = P.type := h.type_eq ⟨W, r, R, hc, hℓ, hr, hrR, hP⟩
  have hQM' : Q.type = M'.type :=
    type_eq_of_longKnot_family (L := fun u s => γ (1 - u) (ℓ s)) (R := R')
      (((hγ.comp (contDiff_const.sub contDiff_fst)).clm_apply (hℓ.smooth.comp contDiff_snd)))
      (fun u s hs => by rw [hℓ.eq_axis s (hR'.trans hs), hγfix])
      (fun u hu => hlong (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩)
      (M₀ := Q) (M₁ := M')
      (by rw [show (fun s => γ (1 - 0) (ℓ s)) = fun s => A (ℓ s) by simp [hγ1]]
          exact ⟨W, r, R', hc', hℓ', hr, hrR', hQ⟩)
      (by rw [show (fun s => γ (1 - 1) (ℓ s)) = ℓ by simp [hγ0]]; exact h')
  -- the family from the linear part to the whole change of charts
  have key : P.type = Q.type := by
    refine (Knot.type_eq_of_replace_family (K := K) (t₀ := t₀) (w := W) (w' := r * R)
      (g := fun u s => χ'.toFun 1 (r • Θ (r * smoothTransition u) (ℓ (s / r))))
      ((χ'.smooth_at 1).comp ((hΘ.comp ((contDiff_const.mul
        (smoothTransition.contDiff.comp contDiff_fst)).prodMk
        (hℓ.smooth.comp (contDiff_snd.div_const r)))).const_smul r))
      hrR hc.le_half (fun u s hs hs' => ?_) (fun u _ s _ => ?_)
      (fun u _ s s' _ _ e => ?_) (fun u _ s t hs e => ?_) (M₀ := Q) (M₁ := P) ?_ ?_).symm
    · rw [hℓ.eq_axis _ (by rw [abs_div, abs_of_pos hr, le_div_iff₀ hr]; linarith),
        hfix _ _ ?_, smul_axis, mul_div_cancel₀ _ hr.ne', hc'.eq_curve s hs']
      rw [show r * smoothTransition u * (s / r) = smoothTransition u * s by field_simp, abs_mul,
        abs_of_nonneg (smoothTransition.nonneg u)]
      exact (mul_le_of_le_one_left (abs_nonneg s) (smoothTransition.le_one u)).trans hs'
    · set v := r * smoothTransition u
      have hd : HasDerivAt (fun s => ℓ (s / r)) ((1 / r) • deriv ℓ (s / r)) s := by
        simpa [Function.comp_def] using
          (hℓ.smooth.differentiable (by simp) (s / r)).hasDerivAt.scomp s
            ((hasDerivAt_id' s).div_const r)
      have hsv : ContDiff ℝ ∞ (Θ v) := hΘ.comp (contDiff_const.prodMk contDiff_id)
      have hsv' : ContDiff ℝ ∞ (Θ' v) := hΘ'.comp (contDiff_const.prodMk contDiff_id)
      exact deriv_comp_ne_zero (g := fun y => χ'.toFun 1 (r • Θ v y))
        (h := fun z => Θ' v (r⁻¹ • χ'.invFun 1 z)) hd.differentiableAt
        (((χ'.smooth_at 1).differentiable (by simp) _).comp _
          ((hsv.differentiable (by simp) _).const_smul r))
        ((hsv'.differentiable (by simp) _).comp _
          (((χ'.smooth_inv_at 1).differentiable (by simp) _).const_smul r⁻¹))
        (Eventually.of_forall fun y => by simp [χ'.left_inv, hr.ne', hinv])
        (by rw [hd.deriv]; exact smul_ne_zero (by simp [hr.ne']) (hℓ.deriv_ne_zero _))
    · have h2 := smul_right_injective _ hr.ne' (χ'.injective_at 1 e)
      have h3 := congrArg (Θ' (r * smoothTransition u)) h2
      rw [hinv, hinv] at h3
      have := hℓ.injective h3
      field_simp at this
      exact this
    · have hn : ‖r • Θ (r * smoothTransition u) (ℓ (s / r))‖ < W := by
        rcases lt_or_ge |s / r| R with h' | h'
        · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
          refine (mul_le_mul_of_nonneg_left (hC (_, _) ⟨⟨?_, ?_⟩, ?_⟩) hr.le).trans_lt
            (hle C (by linarith [le_max_right (max R R') C]))
          · exact mul_nonneg hr.le (smoothTransition.nonneg u)
          · exact mul_le_one₀ (min_le_left _ _) (smoothTransition.nonneg u)
              (smoothTransition.le_one u)
          · exact mem_closedBall_zero_iff.2 (hℓ.norm_lt _ h').le
        · rw [hℓ.eq_axis _ h', hfix _ _ ?_, smul_axis, norm_axis, mul_div_cancel₀ _ hr.ne']
          · exact hs
          · rw [show r * smoothTransition u * (s / r) = smoothTransition u * s by field_simp,
              abs_mul, abs_of_nonneg (smoothTransition.nonneg u)]
            exact (mul_le_of_le_one_left (abs_nonneg s) (smoothTransition.le_one u)).trans hs.le
      rwa [hc'.abs_offset hn.le e.symm]
    · rw [hQ, tieFun]
      simp [smoothTransition.zero, hzero]
    · rw [hP, tieFun]
      congr 1
      funext s
      rw [smoothTransition.one, mul_one, hsm, χ'.right_inv]
  rw [hPM, key, hQM']

/-- Long knots of one knot in two charts at the same parameter give ties of one type. -/
theorem type_eq_of_longFun {K₂ : Knot} {χ₂ χ₂' : AmbientIsotopy} {t₂ W₂ W₂' R R' : ℝ}
    {φ φ' : ℝ → ℝ} (hc : IsClear K₂ χ₂ t₂ W₂) (hc' : IsClear K₂ χ₂' t₂ W₂')
    (hφ : IsTurn R φ) (hφ' : IsTurn R' φ') {M M' : Knot}
    (h : IsTie K χ t₀ (longFun K₂ χ₂ t₂ φ) M) (h' : IsTie K χ t₀ (longFun K₂ χ₂' t₂ φ') M') :
    M.type = M'.type := by
  obtain ⟨W₁, -, -, hc₁, -⟩ := id h
  set W := min W₂ W₂'
  have hW : 0 < W := lt_min hc.pos hc'.pos
  have hcW := hc.mono hW (min_le_left _ _)
  have hcW' := hc'.mono hW (min_le_right _ _)
  -- change of the turn
  set S := max R R'
  have hS := hφ.mono (le_max_left R R' : R ≤ S)
  have hS' := hφ'.mono (le_max_right R R' : R' ≤ S)
  set L₁ : ℝ → ℝ → E := fun u => longFun K₂ χ₂ t₂ fun s =>
    (1 - smoothTransition u) * φ s + smoothTransition u * φ' s with hL₁
  have hturn : ∀ u, IsTurn S fun s =>
      (1 - smoothTransition u) * φ s + smoothTransition u * φ' s := fun u =>
    hS.combine hS' ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩
  have hL₁s : ContDiff ℝ ∞ (uncurry L₁) := contDiff_iff_contDiffAt.2 fun p =>
    ContDiffAt.comp (g := inversion) (f := fun p : ℝ × ℝ => χ₂.invFun 1 (K₂.curve
      (t₂ + ((1 - smoothTransition p.1) * φ p.2 + smoothTransition p.1 * φ' p.2)))) p
      (contDiffAt_inversion (pullback_ne_zero hcW (hturn p.1) p.2))
      ((χ₂.smooth_inv_at 1).comp (K₂.contDiff_curve.comp (contDiff_const.add
        (((contDiff_const.sub (smoothTransition.contDiff.comp contDiff_fst)).mul
          (hφ.smooth.comp contDiff_snd)).add ((smoothTransition.contDiff.comp contDiff_fst).mul
          (hφ'.smooth.comp contDiff_snd)))))).contDiffAt
  obtain ⟨S₁, hS₁, hlong₁⟩ := exists_radius hL₁s
    (fun u s hs => longFun_eq_axis hcW (hturn u) hs)
    (fun u _ => deriv_longFun_ne_zero hcW (hturn u)) (fun u _ => injective_longFun (hturn u))
  obtain ⟨N, hN⟩ := exists_isTie hc₁ (hlong₁ 1 (right_mem_Icc.2 zero_le_one))
  have e₁ : M.type = N.type := type_eq_of_longKnot_family (L := L₁) hL₁s
    (fun u s hs => longFun_eq_axis hcW (hturn u) (hS₁.trans hs)) hlong₁
    (by simpa [L₁, smoothTransition.zero] using h) hN
  replace hN : IsTie K χ t₀ (longFun K₂ χ₂ t₂ φ') N := by
    simpa [L₁, smoothTransition.one] using hN
  rw [e₁]
  -- change of the chart
  obtain ⟨Θ, Θ', A, hΘ, hΘ', hinv, hΘ0, hfix, hsm, hzero, hdet, hA1⟩ := exists_overlap hcW hcW'
  obtain ⟨γ, hγ, hγu, hγfix, hγ0, hγ1⟩ := exists_path_fixing_axis hdet hA1
  set z : ℝ → E := fun s => χ₂.invFun 1 (K₂.curve (t₂ + φ' s)) with hz
  have hzs : ContDiff ℝ ∞ z :=
    (χ₂.smooth_inv_at 1).comp (K₂.contDiff_curve.comp (contDiff_const.add hφ'.smooth))
  have hz0 : ∀ s, z s ≠ 0 := pullback_ne_zero hcW hφ'
  have hzd : ∀ s, deriv z s ≠ 0 := fun s => by
    have h1 : HasDerivAt (fun s => K₂.curve (t₂ + φ' s))
        (deriv φ' s • deriv K₂.curve (t₂ + φ' s)) s := by
      simpa [Function.comp_def] using
        (K₂.contDiff_curve.differentiable (by simp) (t₂ + φ' s)).hasDerivAt.scomp s
          ((hφ'.smooth.differentiable (by simp) s).hasDerivAt.const_add t₂)
    refine deriv_comp_ne_zero (h := χ₂.toFun 1) h1.differentiableAt
      ((χ₂.smooth_inv_at 1).differentiable (by simp) _)
      ((χ₂.smooth_at 1).differentiable (by simp) _)
      (Eventually.of_forall fun y => χ₂.right_inv 1 _) ?_
    rw [h1.deriv]
    exact smul_ne_zero (hφ'.deriv_pos s).ne' (K₂.deriv_curve_ne_zero _)
  have hzinj : Injective z := fun a b e => injective_longFun hφ' (congrArg inversion e)
  have hzax : ∀ s, max R' W⁻¹ ≤ |s| → z s = axis (-s⁻¹) := fun s hs => by
    have := congrArg inversion (longFun_eq_axis hcW hφ' hs)
    rwa [longFun, inversion_inversion, inversion_axis] at this
  have hsW : ∀ (v : ℝ) s, 0 ≤ v → v ≤ 1 → max R' W⁻¹ ≤ |s| → |v * -s⁻¹| ≤ W := fun v s h0 h1' hs => by
    rw [abs_mul, abs_of_nonneg h0, abs_neg, abs_inv]
    refine (mul_le_of_le_one_left (by positivity) h1').trans ?_
    calc |s|⁻¹ ≤ W⁻¹⁻¹ := inv_anti₀ (inv_pos.2 hW) ((le_max_right _ _).trans hs)
      _ = W := inv_inv W
  -- the family `u ↦ inversion (Θ u z)` from the linear part to the other chart
  set L₂ : ℝ → ℝ → E := fun u s => inversion (Θ (smoothTransition u) (z s)) with hL₂
  have hΘne : ∀ v s, Θ v (z s) ≠ 0 := fun v s e => hz0 s <| by
    have := hinv v 0
    rw [hΘ0] at this
    rw [← hinv v (z s), e, this]
  have hL₂s : ContDiff ℝ ∞ (uncurry L₂) := contDiff_iff_contDiffAt.2 fun p =>
    ContDiffAt.comp (g := inversion) (f := fun p : ℝ × ℝ => Θ (smoothTransition p.1) (z p.2)) p
      (contDiffAt_inversion (hΘne _ _)) (hΘ.comp
      ((smoothTransition.contDiff.comp contDiff_fst).prodMk (hzs.comp contDiff_snd))).contDiffAt
  have hL₂ax : ∀ u s, max R' W⁻¹ ≤ |s| → L₂ u s = axis s := fun u s hs => by
    simp only [L₂, hzax s hs]
    rw [hfix _ _ (hsW _ s (smoothTransition.nonneg u) (smoothTransition.le_one u) hs),
      inversion_axis, inv_neg, inv_inv, neg_neg]
  have hL₂d : ∀ u, ∀ s, deriv (L₂ u) s ≠ 0 := fun u s => by
    have hsv : ContDiff ℝ ∞ (Θ (smoothTransition u)) :=
      hΘ.comp (contDiff_const.prodMk contDiff_id)
    have hsv' : ContDiff ℝ ∞ (Θ' (smoothTransition u)) :=
      hΘ'.comp (contDiff_const.prodMk contDiff_id)
    exact deriv_inversion_comp_ne_zero
      ((hsv.differentiable (by simp) _).comp s (hzs.differentiable (by simp) s)) (hΘne _ s)
      (deriv_comp_ne_zero (hzs.differentiable (by simp) s) (hsv.differentiable (by simp) _)
        (hsv'.differentiable (by simp) _) (Eventually.of_forall fun y => hinv _ _) (hzd s))
  have hL₂i : ∀ u, Injective (L₂ u) := fun u a b e => by
    have h2 := congrArg inversion e
    simp only [L₂, inversion_inversion] at h2
    exact hzinj (by rw [← hinv (smoothTransition u) (z a), h2, hinv])
  obtain ⟨S₂, hS₂, hlong₂⟩ := exists_radius hL₂s hL₂ax (fun u _ => hL₂d u) (fun u _ => hL₂i u)
  obtain ⟨P, hP⟩ := exists_isTie hc₁ (hlong₂ 0 (left_mem_Icc.2 zero_le_one))
  have e₂ : P.type = M'.type := type_eq_of_longKnot_family (L := L₂) hL₂s
    (fun u s hs => hL₂ax u s (hS₂.trans hs)) hlong₂ hP (by
      rw [show L₂ 1 = longFun K₂ χ₂' t₂ φ' from funext fun s => by
        have := hsm 1 (z s)
        simp only [one_smul] at this
        simp [L₂, smoothTransition.one, this, z, χ₂.right_inv, longFun]]
      exact h')
  -- the family from the first chart to the linear part
  set L₃ : ℝ → ℝ → E := fun u s => inversion (γ u (z s)) with hL₃
  have hleft : ∀ u (y : E), (Ring.inverse (γ u) : E →L[ℝ] E) (γ u y) = y := fun u y => by
    simpa using congrArg (fun f : E →L[ℝ] E => f y) (Ring.inverse_mul_cancel _ (hγu u))
  have hγne : ∀ u s, γ u (z s) ≠ 0 := fun u s e => hz0 s <| by
    rw [← hleft u (z s), e, map_zero]
  have hL₃s : ContDiff ℝ ∞ (uncurry L₃) := contDiff_iff_contDiffAt.2 fun p =>
    ContDiffAt.comp (g := inversion) (f := fun p : ℝ × ℝ => γ p.1 (z p.2)) p
      (contDiffAt_inversion (hγne _ _))
      ((hγ.comp contDiff_fst).clm_apply (hzs.comp contDiff_snd)).contDiffAt
  have hL₃ax : ∀ u s, max R' W⁻¹ ≤ |s| → L₃ u s = axis s := fun u s hs => by
    simp only [L₃, hzax s hs]
    rw [hγfix, inversion_axis, inv_neg, inv_inv, neg_neg]
  obtain ⟨S₃, hS₃, hlong₃⟩ := exists_radius hL₃s hL₃ax
    (fun u _ s => deriv_inversion_comp_ne_zero
      ((γ u).differentiableAt.comp s (hzs.differentiable (by simp) s)) (hγne u s)
      (deriv_comp_ne_zero (hzs.differentiable (by simp) s) (γ u).differentiableAt
        (Ring.inverse (γ u)).differentiableAt (Eventually.of_forall fun y => hleft u _) (hzd s)))
    (fun u _ a b e => by
      have h2 := congrArg inversion e
      simp only [L₃, inversion_inversion] at h2
      exact hzinj (by rw [← hleft u (z a), h2, hleft]))
  have e₃ : N.type = P.type := type_eq_of_longKnot_family (L := L₃) hL₃s
    (fun u s hs => hL₃ax u s (hS₃.trans hs)) hlong₃
    (by rw [show L₃ 0 = longFun K₂ χ₂ t₂ φ' from funext fun s => by simp [L₃, hγ0, z, longFun]]
        exact hN)
    (by rw [show L₃ 1 = L₂ 0 from funext fun s => by
          simp [L₃, L₂, hγ1, smoothTransition.zero, hzero]]
        exact hP)
  rw [e₃, e₂]

/-- The type of a sum formed by tying depends on the types of the two knots alone. -/
theorem IsTieSum.isIsotopic {K₁ K₂ K₁' K₂' M M' : Knot} (h₁ : K₁.1.IsIsotopic K₁'.1)
    (h₂ : K₂.1.IsIsotopic K₂'.1) (h : IsTieSum K₁ K₂ M) (h' : IsTieSum K₁' K₂' M') :
    M.1.IsIsotopic M'.1 := by
  obtain ⟨χ₁, t₁, χ₂, t₂, W₂, R, φ, hc₂, hφ, hM⟩ := h
  obtain ⟨χ₁', t₁', χ₂', t₂', W₂', R', φ', hc₂', hφ', hM'⟩ := h'
  obtain ⟨ψ₂, hψ₂⟩ := exists_isotopy_curve h₂ (t₂' - t₂)
  have hc₂'' := hc₂.transport hψ₂
  rw [← longFun_transport hψ₂, show t₂ + (t₂' - t₂) = t₂' by ring] at hM
  rw [show t₂ + (t₂' - t₂) = t₂' by ring] at hc₂''
  obtain ⟨W₁, r, R₁, hc₁, hℓ₁, -⟩ := id hM
  obtain ⟨S, hS⟩ := exists_isLongKnot_longFun hc₂' hφ'
  obtain ⟨N, hN⟩ := exists_isTie hc₁ hS
  have e₁ : M.type = N.type := type_eq_of_longFun hc₂'' hc₂' hφ hφ' hM hN
  obtain ⟨ψ₁, hψ₁⟩ := exists_isotopy_curve h₁ (t₁' - t₁)
  obtain ⟨N', hN', e₂⟩ := hN.transport hψ₁
  rw [show t₁ + (t₁' - t₁) = t₁' by ring] at hN'
  exact Knot.type_eq_iff.1 ((e₁.trans e₂).trans (hN'.type_eq_of_chart hM'))

end Canon.Tie
