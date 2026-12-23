import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.DoubledDomain.RimCurve
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.Surface
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.Tracks

/-!
# The circles of surgery on a closed braid

Every spot is on the surface. The components, the pieces and the meridians are simple closed
curves on it; the meridian of a letter passes its five crossings in the order of the code.

## Main definitions

* `Canon.SurgeryDiagram.componentCurve`, `Canon.SurgeryDiagram.pieceCurve`,
  `Canon.SurgeryDiagram.meridianCurve`: the circles.

## Main results

* `Canon.SurgeryDiagram.Spot.surfaceFun_point`: spots are on the surface.
-/

noncomputable section

open Set Function
open scoped ContDiff Manifold Topology

namespace Canon.SurgeryDiagram

variable {n : ℕ} (w : BraidWord (n + 1))

/-- A moving point of the strip moves in space. -/
theorem deriv_stripPoint_comp_ne_zero [NeZero w.length] {c : ℝ → ℝ × ℝ × ℝ} {d : ℝ × ℝ × ℝ}
    {t : ℝ} (hc : HasDerivAt c d t) (hd : d ≠ 0) : deriv (fun s => stripPoint w (c s)) t ≠ 0 := by
  intro h0
  have hdiff : DifferentiableAt ℝ (fun s => stripPoint w (c s)) t :=
    ((contDiff_stripPoint w).differentiable (by simp) _).comp t hc.differentiableAt
  have h := hdiff.hasDerivAt
  rw [h0] at h
  have hk : ∀ k : Fin 3, HasDerivAt (fun s => stripPoint w (c s) k) 0 t := fun k => by
    simpa [Function.comp_def] using
      (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t h
  obtain ⟨h1, h2, h3⟩ := hasDerivAt_components hc
  set θ := 2 * Real.pi * ((c t).1 / w.length)
  set R := Real.exp (-(c t).2.1) with hR
  have hθ : HasDerivAt (fun s => 2 * Real.pi * ((c s).1 / w.length))
      (2 * Real.pi * (d.1 / w.length)) t := (h1.div_const _).const_mul _
  have e0 : R * -d.2.1 * Real.cos θ + R * (-Real.sin θ * (2 * Real.pi * (d.1 / w.length))) = 0 :=
    ((h2.fun_neg.exp.fun_mul hθ.cos).congr_of_eventuallyEq
      (.of_forall fun s => by simp [stripPoint, StrandSystem.sweep])).unique (hk 0)
  have e1 : R * -d.2.1 * Real.sin θ + R * (Real.cos θ * (2 * Real.pi * (d.1 / w.length))) = 0 :=
    ((h2.fun_neg.exp.fun_mul hθ.sin).congr_of_eventuallyEq
      (.of_forall fun s => by simp [stripPoint, StrandSystem.sweep])).unique (hk 1)
  have e2 : d.2.2 = 0 :=
    (h3.congr_of_eventuallyEq (.of_forall fun s => by simp [stripPoint, StrandSystem.sweep])).unique
      (hk 2)
  have hR0 : R ≠ 0 := (Real.exp_pos _).ne'
  have hx : d.2.1 = 0 := by
    have : R * -d.2.1 = 0 := by
      linear_combination Real.cos θ * e0 + Real.sin θ * e1 +
        (R * d.2.1) * Real.sin_sq_add_cos_sq θ
    simpa [hR0] using this
  have hτ : d.1 = 0 := by
    have : R * (2 * Real.pi * (d.1 / w.length)) = 0 := by
      linear_combination Real.cos θ * e1 - Real.sin θ * e0 -
        (R * (2 * Real.pi * (d.1 / w.length))) * Real.sin_sq_add_cos_sq θ
    have hL : (w.length : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
    simpa [hR0, Real.pi_ne_zero, hL] using this
  exact hd (Prod.ext hτ (Prod.ext hx e2))

variable [NeZero w.length]

/-- A moving point of a handle moves in the strip. -/
theorem hasDerivAt_toStrip_comp {k : ℤ} {c : ℝ → ℝ × ℝ × ℝ} {d : ℝ × ℝ × ℝ} {t : ℝ}
    (hc : HasDerivAt c d t) (hd : d ≠ 0) :
    ∃ d', d' ≠ 0 ∧ HasDerivAt (fun s => toStrip w k (c s)) d' t := by
  obtain ⟨h1, h2, h3⟩ := hasDerivAt_components hc
  set ε := handleSign (codeWord w) (codeStep w k) with hε
  refine ⟨(handleScale * (d.1 - ε * d.2.1), handleScale * (ε * d.1 + d.2.1), handleScale * d.2.2),
    fun h => hd ?_, ((((h1.fun_sub (h2.const_mul ε)).const_mul handleScale).const_add _).prodMk
      (((((h1.const_mul ε).fun_add h2).const_mul handleScale).const_add _).prodMk
        (h3.const_mul handleScale)))⟩
  simp only [Prod.mk_eq_zero, mul_eq_zero, show handleScale ≠ 0 by norm_num [handleScale],
    false_or] at h
  have hX : d.1 = 0 := by
    linear_combination (1 / 2 : ℝ) * h.1 + ε / 2 * h.2.1 -
      d.1 / 2 * handleSign_sq (codeWord w) (codeStep w k)
  exact Prod.ext hX (Prod.ext (by simpa [hX] using h.2.1) h.2.2)

theorem bump_modelPoint {ε : ℝ} (hε : ε ^ 2 = 1) (r : Option BraidSurgery.Role) (p : ℝ) :
    bump (modelPoint ε r p).1 (modelPoint ε r p).2.1 (modelPoint ε r p).2.2 =
      (modelPoint ε r p).2.2 := by
  have hcap : ∀ s : ℝ, s ^ 2 = 1 →
      bump (capCurve s p).1 (capCurve s p).2.1 (capCurve s p).2.2 = (capCurve s p).2.2 :=
    fun s hs => bump_sheetPoint hs (potential_cap_pos p).le
  have hline : ∀ σ : ℝ, |σ| ≤ 1 → bump p (σ / 8) 0 = 0 := fun σ hσ => bump_eq_iff.2 (by
    rw [zero_add, potential_eq_self_of_le (by
      rw [div_pow]; linarith [(sq_le_one_iff_abs_le_one σ).2 hσ])])
  rcases r with _ | (_ | _ | _ | _ | _)
  · exact bump_overHeight p
  · exact hcap _ hε
  · exact hcap _ (by rw [neg_sq, hε])
  all_goals exact hline _ (abs_sideSign_le _)

namespace Spot

/-- Spots are on the surface. -/
theorem surfaceFun_point {S : Spot w} (h : S.IsValid w) : surfaceFun w (S.point w) = 0 := by
  have hflat : ∀ {P : ℝ × ℝ × ℝ}, 0 ≤ P.2.1 → P.2.2 = 0 →
      (∀ (k : Fin (codeWord w).length) (q : ℝ × ℝ × ℝ), |q.1| < 5 / 8 → |q.2.1| < 2 →
        stripPoint w P ≠ stripPoint w (toStrip w (k : ℕ) q)) →
      surfaceFun w (stripPoint w P) = 0 := fun {P} hx hz hne => by
    rw [surfaceFun_eq_neg w ?_ fun k => ?_]
    · simp [stripPoint, StrandSystem.sweep, hz]
    · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs, stripPoint, StrandSystem.sweep, hz]
      have : Real.exp (-P.2.1) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      simp
      rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
      nlinarith [Real.exp_pos (-P.2.1)]
    · by_contra hne0
      obtain ⟨hp, -⟩ := bounds_of_handleBump_ne_zero w k hne0
      rw [handleBump, if_pos hp] at hne0
      refine hne k (handleCoords w k (stripPoint w P))
        (not_le.1 fun h' => hne0 (bump_eq_zero_of_large (.inl h')))
        (not_le.1 fun h' => hne0 (bump_eq_zero_of_large (.inr (.inl h')))) ?_
      rw [← handlePoint_eq, handlePoint_handleCoords w k hp]
  have hsmall : ∀ (k : Fin (codeWord w).length) (q : ℝ × ℝ × ℝ), |q.1| < 5 / 8 → |q.2.1| < 2 →
      InBox (w := w) k q := fun k q h1 h2 => ⟨by linarith, by
    refine (abs_sub _ _).trans_lt ?_
    rw [abs_mul, abs_handleSign, one_mul]
    linarith⟩
  cases S with
  | lane t q r u =>
    refine hflat ?_ rfl fun k q' h1 h2 e => point_lane_ne_box h (hsmall k q' h1 h2) e
    have hd := diagStep_mem u
    have hs := abs_le.1 (abs_sideSign_le r)
    have h1 := Fin.is_le q
    have h2 := Fin.is_le (BraidSurgery.exchange (codeWord w) t q)
    have h1' : ((q : ℕ) : ℝ) ≤ n := by exact_mod_cast h1
    have h2' : (((BraidSurgery.exchange (codeWord w) t q : Fin (n + 1)) : ℕ) : ℝ) ≤ n := by
      exact_mod_cast h2
    show 0 ≤ laneX q (BraidSurgery.exchange (codeWord w) t q) u + sideSign r * sideShift
    norm_num [laneX, sideShift, handleScale]
    nlinarith [hd.1, hd.2]
  | handle t r p =>
    set P := modelPoint (handleSign (codeWord w) t) r p with hP
    have hb := bump_modelPoint (handleSign_sq (codeWord w) t) r p
    rw [← hP] at hb
    obtain ⟨hbox, hbox'⟩ : InBox (w := w) t P := h
    show surfaceFun w (stripPoint w (toStrip w (t : ℕ) P)) = 0
    rcases lt_or_ge (|P.1| + |P.2.1|) 4 with h4 | h4
    · have hH : |P.2.2| < 5 := by
        rcases lt_or_ge |P.2.2| 4 with hH | hH
        · linarith
        · rw [← hb, bump_eq_zero_of_large (.inr (.inr hH)), abs_zero]
          norm_num
      rw [← handlePoint_eq, surfaceFun_handlePoint w t ⟨h4, hH⟩, hb, sub_self, mul_zero]
    · have hH : P.2.2 = 0 := by
        rw [← hb]
        refine bump_eq_zero_of_large ?_
        rcases le_or_gt (5 / 8) |P.1| with h | h
        · exact .inl h
        · exact .inr (.inl (by linarith))
      refine hflat ?_ (by simp [toStrip, hH]) fun k q h1 h2 e => ?_
      · have := (abs_le.1 (abs_toStrip_sub_le w (t : ℕ) hbox.le).2).1
        have h1 : (1 : ℝ) ≤ letterMid (codeWord w) (codeStep w ((t : ℕ) : ℤ)) :=
          one_le_letterMid w _
        norm_num [handleScale] at this
        linarith
      · obtain ⟨rfl, rfl⟩ := box_inj ⟨hbox, hbox'⟩ (hsmall k q h1 h2) e
        linarith

end Spot

/-- Points of a circle of a piece are on the surface. -/
theorem surfaceFun_pieceLoop (t : Fin (codeWord w).length) (r : ℝ) :
    surfaceFun w (stripPoint w (pieceLoop w t r)) = 0 := by
  obtain ⟨S, -, hS, hp, -⟩ := exists_isPieceSpot w t r
  exact hp ▸ Spot.surfaceFun_point w hS

/-- The circle of a piece moves everywhere. -/
theorem exists_hasDerivAt_pieceLoop (t : Fin (codeWord w).length) (r : ℝ) :
    ∃ d, d ≠ 0 ∧ HasDerivAt (pieceLoop w t) d r := by
  obtain ⟨m, g, hg, he⟩ := exists_stretch w t r
  set r' := r - m * piecePeriod w t
  suffices h : ∃ d, d ≠ 0 ∧ HasDerivAt g d r' by
    obtain ⟨d, hd, hgd⟩ := h
    exact ⟨d, hd, ((hgd.comp_sub_const r (m * piecePeriod w t))).congr_of_eventuallyEq he⟩
  have hcap : ∀ (k : ℤ) (σ : ℝ) (φ : ℝ → ℝ) (c : ℝ), σ ^ 2 = 1 → c ≠ 0 → HasDerivAt φ c r' →
      ∃ d, d ≠ 0 ∧ HasDerivAt (fun s => toStrip w k (capCurve σ (φ s))) d r' := by
    intro k σ φ c hσ hc hφ
    exact hasDerivAt_toStrip_comp w
      (((contDiff_capCurve σ).differentiable (by simp) (φ r')).hasDerivAt.scomp r' hφ)
      (smul_ne_zero hc (deriv_capCurve_ne_zero hσ _))
  have hside : ∀ (σ : ℝ) (φ : ℝ → ℝ) (c : ℝ), c ≠ 0 → HasDerivAt φ c r' →
      ∃ d, d ≠ 0 ∧ HasDerivAt (fun s => pieceSide w t σ (φ s)) d r' := by
    intro σ φ c hc hφ
    have hd := (((contDiff_pieceSide w t σ).differentiable (by simp)) (φ r')).hasDerivAt
    have h1 : (deriv (pieceSide w t σ) (φ r')).1 = handleScale :=
      (hasDerivAt_components hd).1.unique
        ((((hasDerivAt_id' (φ r')).const_mul handleScale).const_add _).congr_deriv (mul_one _))
    refine ⟨_, smul_ne_zero hc fun h => ?_, hd.scomp r' hφ⟩
    rw [h] at h1
    norm_num [handleScale] at h1
  rcases hg with rfl | rfl | rfl | rfl
  · exact hcap _ _ _ _ (by rw [neg_sq]; exact handleSign_sq _ _) (handleSign_ne_zero _ _)
      (((hasDerivAt_id' r').const_mul (startSign w t)).congr_deriv (mul_one _))
  · exact hcap _ _ _ _ (handleSign_sq _ _) (neg_ne_zero.2 (handleSign_ne_zero _ _))
      (((((hasDerivAt_id' r').sub_const (stopParam w t)).const_mul
        (stopSign w t)).neg).congr_deriv (by rw [mul_one]; rfl))
  · exact hside _ _ 1 one_ne_zero (((hasDerivAt_id' r').add_const _).add_const _)
  · exact hside _ _ (-1) (by norm_num)
      (((((hasDerivAt_id' r').sub_const _).const_sub _).sub_const _).congr_deriv (by simp))

/-- The circle of a piece: from just after the first tunnel. -/
def pieceCurve (t : Fin (codeWord w).length) :
    SimpleClosedCurve (𝓡 2) (surfaceFunction w).ZeroSet :=
  (surfaceFunction w).curveOfSpace
    (fun θ => stripPoint w (pieceLoop w t (piecePeriod w t * θ + 1)))
    ((contDiff_stripPoint w).comp ((contDiff_pieceLoop w t).comp (by fun_prop)))
    (fun θ => by
      show stripPoint w _ = stripPoint w _
      rw [← periodic_pieceLoop w t (piecePeriod w t * θ + 1)]
      congr 2
      ring)
    (fun a b h => by
      obtain ⟨-, m, hm⟩ := stripPoint_pieceLoop_eq w h
      exact ⟨m, mul_left_cancel₀ (piecePeriod_pos w t).ne' (by linarith)⟩)
    (fun θ => by
      obtain ⟨d, hd, h⟩ := exists_hasDerivAt_pieceLoop w t (piecePeriod w t * θ + 1)
      have hi : HasDerivAt (fun θ => piecePeriod w t * θ + 1) (piecePeriod w t) θ :=
        (((hasDerivAt_id' θ).const_mul _).add_const 1).congr_deriv (mul_one _)
      exact deriv_stripPoint_comp_ne_zero w (c := fun θ => pieceLoop w t (piecePeriod w t * θ + 1))
        (HasDerivAt.scomp (g₁ := pieceLoop w t) θ h hi)
        (smul_ne_zero (piecePeriod_pos w t).ne' hd))
    fun θ => surfaceFun_pieceLoop w t _

theorem incl_pieceCurve (t : Fin (codeWord w).length) (θ : ℝ) :
    RegularFunction.incl (pieceCurve w t θ) =
      stripPoint w (pieceLoop w t (piecePeriod w t * θ + 1)) :=
  rfl

/-- Points of the strand of a component are on the surface. -/
theorem surfaceFun_trackLoop {x : BraidSurgery.Place (codeWord w)}
    (hx : x ∈ (BraidSurgery.flow (codeWord w)).support) (ρ : ℝ) :
    surfaceFun w (stripPoint w (trackLoop w x ρ)) = 0 := by
  obtain ⟨S, -, hS, hp, -⟩ := exists_isTrackSpot w x hx ρ
  exact hp ▸ Spot.surfaceFun_point w hS

/-- The circle of the component through a place, from that place. -/
def componentCurve (x : BraidSurgery.Place (codeWord w))
    (hx : x ∈ (BraidSurgery.flow (codeWord w)).support) :
    SimpleClosedCurve (𝓡 2) (surfaceFunction w).ZeroSet :=
  (surfaceFunction w).curveOfSpace
    (fun θ => stripPoint w (trackLoop w x (trackPeriod w x * θ)))
    ((contDiff_stripPoint w).comp ((contDiff_trackLoop w x).comp (by fun_prop)))
    (fun θ => by
      show stripPoint w _ = stripPoint w _
      rw [mul_add, mul_one, stripPoint_trackLoop_add])
    (fun a b h => by
      obtain ⟨-, hm⟩ := stripPoint_trackLoop_eq w hx hx h
      obtain ⟨m, hm⟩ := hm rfl
      exact ⟨m, mul_left_cancel₀ (show (trackPeriod w x : ℝ) ≠ 0 by
        exact_mod_cast (Equiv.Perm.length_toList_pos_of_mem_support _ _ hx).ne') (by linarith)⟩)
    (fun θ => by
      set ρ := (trackPeriod w x : ℝ) * θ
      have hd := ((contDiff_trackLoop w x).differentiable (by simp) ρ).hasDerivAt
      refine deriv_stripPoint_comp_ne_zero w
        (hd.scomp θ ((hasDerivAt_id' θ).const_mul (trackPeriod w x : ℝ))) (smul_ne_zero ?_ ?_)
      · rw [mul_one]
        exact_mod_cast (Equiv.Perm.length_toList_pos_of_mem_support _ _ hx).ne'
      · intro h
        have h1 : (deriv (trackLoop w x) ρ).1 = 1 :=
          (hasDerivAt_components hd).1.unique ((hasDerivAt_id' ρ).const_add _)
        simp [h] at h1)
    fun θ => surfaceFun_trackLoop w hx _

/-- The parameter of the first crossing on a meridian. -/
def meridianStart (t : Fin (codeWord w).length) : ℝ :=
  meridianTime (handleSign (codeWord w) t * √(3 / 10))

/-- The meridian of a letter in handle coordinates, run so that its order is that of the code. -/
def meridianLoop (t : Fin (codeWord w).length) (θ : ℝ) : ℝ × ℝ × ℝ :=
  meridianDisc (RegularFunction.unitLoop (handleSign (codeWord w) t * θ + meridianStart w t))

omit [NeZero w.length] in
theorem sq_meridianLoop_le (t : Fin (codeWord w).length) (θ : ℝ) :
    (meridianLoop w t θ).1 = 0 ∧ |(meridianLoop w t θ).2.1| < 1 ∧
      |(meridianLoop w t θ).2.2| < 2 := by
  set z := RegularFunction.unitLoop (handleSign (codeWord w) t * θ + meridianStart w t)
  have hz : ‖z‖ = 1 := norm_unitLoop _
  have hW := sq_meridianDisc_le hz.le
  have hre := abs_le.1 ((Complex.abs_re_le_norm z).trans hz.le)
  have hy : (meridianDisc z).2.2 + (meridianDisc z).2.1 ^ 2 = (1 + z.re) / 4 := by
    simp [meridianDisc]
  refine ⟨rfl, (sq_lt_one_iff_abs_lt_one _).1 (by
    show (meridianDisc z).2.1 ^ 2 < 1
    linarith), ?_⟩
  show |(meridianDisc z).2.2| < 2
  rw [abs_lt]
  constructor <;> nlinarith

omit [NeZero w.length] in
theorem inBox_meridianLoop (t : Fin (codeWord w).length) (θ : ℝ) :
    Spot.InBox (w := w) t (meridianLoop w t θ) := by
  obtain ⟨h1, h2, -⟩ := sq_meridianLoop_le w t θ
  refine ⟨by rw [h1, abs_zero]; linarith, ?_⟩
  rw [h1, zero_sub, abs_neg, abs_mul, abs_handleSign, one_mul]
  linarith

omit [NeZero w.length] in
/-- The meridian moves everywhere. -/
theorem exists_hasDerivAt_meridianLoop (t : Fin (codeWord w).length) (θ : ℝ) :
    ∃ d, d ≠ 0 ∧ HasDerivAt (meridianLoop w t) d θ := by
  set a := handleSign (codeWord w) t * θ + meridianStart w t
  have hl := RegularFunction.hasDerivAt_unitLoop a
  have hi : HasDerivAt (fun θ => handleSign (codeWord w) t * θ + meridianStart w t)
      (handleSign (codeWord w) t) θ :=
    (((hasDerivAt_id' θ).const_mul _).add_const _).congr_deriv (mul_one _)
  have hc : ContDiff ℝ ∞ (meridianDisc ∘ RegularFunction.unitLoop) :=
    contDiff_meridianDisc.comp RegularFunction.contDiff_unitLoop
  have hd := (hc.differentiable (by simp) a).hasDerivAt
  refine ⟨handleSign (codeWord w) t • deriv (meridianDisc ∘ RegularFunction.unitLoop) a,
    smul_ne_zero (handleSign_ne_zero _ _) fun h => ?_,
    HasDerivAt.scomp (g₁ := meridianDisc ∘ RegularFunction.unitLoop) θ hd hi⟩
  rw [h] at hd
  obtain ⟨-, hW, hH⟩ := hasDerivAt_components hd
  set z := RegularFunction.unitLoop a
  -- the level moves with the real part, the second coordinate with the imaginary one
  have hre : HasDerivAt (fun s => (RegularFunction.unitLoop s).re) (z * ((2 * Real.pi : ℝ) *
      Complex.I)).re a := Complex.reCLM.hasFDerivAt.comp_hasDerivAt a hl
  have him : HasDerivAt (fun s => (RegularFunction.unitLoop s).im) (z * ((2 * Real.pi : ℝ) *
      Complex.I)).im a := Complex.imCLM.hasFDerivAt.comp_hasDerivAt a hl
  have hlev := (hH.fun_add (hW.fun_pow 2)).unique (((hre.const_add 1).div_const
    4).congr_of_eventuallyEq (.of_forall fun s => by simp [meridianDisc]))
  simp at hlev
  have hk : DifferentiableAt ℝ
      (fun s => √(meridianFactor ((1 + (RegularFunction.unitLoop s).re) / 4))) a :=
    (((contDiff_meridianFactor.comp ((contDiff_const.add (Complex.reCLM.contDiff.comp
      RegularFunction.contDiff_unitLoop)).div_const 4)).sqrt
      fun s => (meridianFactor_pos _).ne').differentiable (by simp) a)
  have hz0 : z.im = 0 := by
    have : z.im * (2 * Real.pi) = 0 := by linarith
    simpa [Real.pi_ne_zero] using this
  have hwd := hW.unique ((((him.fun_mul hk.hasDerivAt).div_const 4).fun_neg).congr_of_eventuallyEq
    (.of_forall fun s => by simp [meridianDisc]))
  simp [z, hz0, Real.pi_ne_zero, (Real.sqrt_pos.2 (meridianFactor_pos _)).ne'] at hwd
  have hn : ‖z‖ = 1 := norm_unitLoop _
  have hz : z = 0 := Complex.ext (by simpa using hwd) hz0
  simp [hz] at hn

/-- The meridian of a letter. -/
def meridianCurve (t : Fin (codeWord w).length) :
    SimpleClosedCurve (𝓡 2) (surfaceFunction w).ZeroSet :=
  (surfaceFunction w).curveOfSpace
    (fun θ => stripPoint w (toStrip w (t : ℕ) (meridianLoop w t θ)))
    ((contDiff_stripPoint w).comp ((contDiff_toStrip w _).comp
      (contDiff_meridianDisc.comp (RegularFunction.contDiff_unitLoop.comp (by fun_prop)))))
    (fun θ => by
      show stripPoint w _ = stripPoint w _
      congr 2
      unfold meridianLoop handleSign
      split_ifs
      · rw [one_mul, one_mul, add_right_comm, RegularFunction.periodic_unitLoop]
      · rw [neg_one_mul, neg_one_mul, ← RegularFunction.periodic_unitLoop (-(θ + 1) + _)]
        ring_nf)
    (fun a b h => by
      obtain ⟨-, e⟩ := Spot.box_inj (inBox_meridianLoop w t a) (inBox_meridianLoop w t b) h
      obtain ⟨m, hm⟩ := RegularFunction.unitLoop_injective_mod (injective_meridianDisc e)
      revert hm
      unfold handleSign
      split_ifs <;> intro hm
      · exact ⟨m, by linarith⟩
      · exact ⟨-m, by push_cast; linarith⟩)
    (fun θ => by
      obtain ⟨d, hd, h⟩ := exists_hasDerivAt_meridianLoop w t θ
      obtain ⟨d', hd', h'⟩ := hasDerivAt_toStrip_comp w h hd
      exact deriv_stripPoint_comp_ne_zero w h' hd')
    fun θ => by
      obtain ⟨h1, h2, h3⟩ := sq_meridianLoop_le w t θ
      show surfaceFun w _ = 0
      rw [← handlePoint_eq, surfaceFun_handlePoint w t ⟨by rw [h1, abs_zero]; linarith,
        by linarith⟩]
      unfold meridianLoop
      rw [bump_meridianDisc_rim (norm_unitLoop _), sub_self, mul_zero]

end Canon.SurgeryDiagram
