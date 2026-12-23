import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.Crossings
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.CrossingData

/-!
# The crossings of the circles are those of the code

The meridians on the surface of surgery on a closed braid, with the components and the circles of
the pieces, meet transversely in the crossings of the code, in its order and with its signs.

## Main definitions

* `Canon.SurgeryDiagram.componentStart`: the place from which a component is read;
* `Canon.SurgeryDiagram.upperCircle`: the components, then the circles of the pieces;
* `Canon.SurgeryDiagram.PassesCrossing`: a curve at a crossing with a meridian.

## Main results

* `Canon.SurgeryDiagram.exists_isCrossingCode`, `Canon.SurgeryDiagram.isTransverse_upperCircle`.
-/

noncomputable section

open Set Module Filter
open scoped Manifold ContDiff Topology

namespace Canon.SurgeryDiagram

open BraidSurgery (Role tunnel stop pieceSteps overPos underPos flow colourAt isPositiveRole
  bridge? bridges componentBridges pieceCircle meridianRoles)
open RegularFunction (incl)

variable {n m : ℕ} (w : BraidWord (n + 1))

theorem crossingLevel_inj {t : Fin (codeWord w).length} {r r' : Role}
    (h : crossingLevel w t r = crossingLevel w t r') : r = r' :=
  Option.some.inj (modelPoint_inj (handleSign_sq (codeWord w) t) (r := some r) (r' := some r')
    (p := 0) (p' := 0) (by
      rw [modelPoint_zero, modelPoint_zero]
      exact congrArg (fun x => ((0 : ℝ), x, (0 : ℝ))) h)).1

/-- A strand over at a letter moves there. -/
theorem tunnel_mem_support (t : Fin (codeWord w).length) :
    tunnel (codeWord w) t ∈ (flow (codeWord w)).support :=
  Equiv.Perm.mem_support.2 fun h => by
    have h' : BraidSurgery.exchange (codeWord w) t (overPos (codeWord w) t) =
        overPos (codeWord w) t := (Prod.ext_iff.1 h).2
    rw [BraidSurgery.exchange, overPos] at h'
    cases hb : ((codeWord w).get t).2 <;> rw [hb] at h' <;> simp [Fin.ext_iff] at h'

variable [NeZero w.length]

omit [NeZero w.length] in
/-- At a crossing the meridian moves along the second handle coordinate. -/
theorem exists_hasDerivAt_meridianLoop_crossing {t : Fin (codeWord w).length} {r : Role} {τ : ℝ}
    (h : meridianLoop w t τ = (0, crossingLevel w t r, 0)) :
    ∃ d, 0 < d ∧ HasDerivAt (meridianLoop w t) (0, handleSign (codeWord w) t * d, 0) τ := by
  have hl := (abs_crossingLevel_lt w t r).1
  obtain ⟨-, hm⟩ := meridian_zero_height hl.le
  obtain ⟨d, hd, hder⟩ := exists_hasDerivAt_meridian hl
  refine ⟨d, hd, ?_⟩
  set ε := handleSign (codeWord w) t
  obtain ⟨k, hk⟩ :=
    RegularFunction.unitLoop_injective_mod (injective_meridianDisc (h.trans hm.symm))
  have hi : HasDerivAt (fun s => ε * s + meridianStart w t + k) ε τ :=
    ((((hasDerivAt_id' τ).const_mul ε).add_const _).add_const (k : ℝ)).congr_deriv (mul_one _)
  refine ((hder.scomp_of_eq τ hi hk).congr_deriv (by simp)).congr_of_eventuallyEq
    (.of_forall fun s => ?_)
  have := (RegularFunction.periodic_unitLoop.int_mul k) (ε * s + meridianStart w t)
  rw [mul_one] at this
  exact congrArg meridianDisc this.symm

/-- A curve passes a crossing with a meridian at a parameter: along the first handle coordinate,
in the direction of the sign of the code. -/
def PassesCrossing (b : SimpleClosedCurve (𝓡 2) (surfaceFunction w).ZeroSet) (σ : ℝ)
    (t : Fin (codeWord w).length) (r : Role) : Prop :=
  ∃ (c : ℝ → ℝ × ℝ × ℝ) (e : ℝ),
    (fun s => incl (b s)) =ᶠ[𝓝 σ] (fun s => stripPoint w (toStrip w (t : ℕ) (c s))) ∧
    c σ = (0, crossingLevel w t r, 0) ∧ HasDerivAt c (e, 0, 0) σ ∧ e ≠ 0 ∧
    (0 < handleSign (codeWord w) t * e ↔ isPositiveRole ((codeWord w).get t).2 r = true)

variable {w}
variable {b : SimpleClosedCurve (𝓡 2) (surfaceFunction w).ZeroSet} {σ τ : ℝ}
  {t : Fin (codeWord w).length} {r : Role}

theorem PassesCrossing.eq_meridianCurve (h : PassesCrossing w b σ t r)
    (hτ : meridianLoop w t τ = (0, crossingLevel w t r, 0)) :
    b σ = meridianCurve w t τ := by
  obtain ⟨c, e, hc, hcσ, -, -, -⟩ := h
  exact (eq_of_crossing w (β := b) (cα := meridianLoop w t) (cβ := c)
    (W := crossingLevel w t r) (.of_forall fun _ => rfl) hc hτ hcσ).symm

/-- A curve passes a crossing at one parameter of a period. -/
theorem PassesCrossing.time_eq {σ' : ℝ} (h : PassesCrossing w b σ t r)
    (h' : PassesCrossing w b σ' t r) (hσ : σ ∈ Ico (0 : ℝ) 1) (hσ' : σ' ∈ Ico (0 : ℝ) 1) :
    σ = σ' := by
  have hl := (meridianLoop_eq_iff w t r _).2 (Int.fract_eq_self.2 ⟨(lowerParam_mem w t r).1,
    (lowerParam_mem w t r).2⟩)
  obtain ⟨k, rfl⟩ := b.injective_mod σ σ'
    ((h.eq_meridianCurve hl).trans (h'.eq_meridianCurve hl).symm)
  have hk : k = 0 := by
    have h1 : (k : ℝ) < 1 := by linarith [hσ.1, hσ'.2]
    have h2 : (-1 : ℝ) < k := by linarith [hσ.2, hσ'.1]
    norm_cast at h1 h2
    omega
  simp [hk]

theorem PassesCrossing.span_velocity (h : PassesCrossing w b σ t r)
    (hτ : meridianLoop w t τ = (0, crossingLevel w t r, 0)) :
    Submodule.span ℝ {(meridianCurve w t).velocity τ, b.velocity σ} = ⊤ := by
  obtain ⟨c, e, hc, hcσ, hcd, he, -⟩ := h
  obtain ⟨d, hd, hder⟩ := exists_hasDerivAt_meridianLoop_crossing w hτ
  exact span_velocity_of_crossing w (α := meridianCurve w t) (cα := meridianLoop w t)
    (.of_forall fun _ => rfl) hc hder hcd hτ hcσ (mul_ne_zero (handleSign_ne_zero _ _) hd.ne') he

theorem PassesCrossing.isPositiveFrame_iff (h : PassesCrossing w b σ t r)
    (hτ : meridianLoop w t τ = (0, crossingLevel w t r, 0))
    {C : (surfaceFunction w).LevelCollar}
    {o : ManifoldOrientation (𝓡 2) (surfaceFunction w).ZeroSet}
    (ho : IsOrientationPreserving (o.prod ManifoldOrientation.real) (standardOrientation 3)
      C.toFun) :
    IsPositiveFrame (o.orient (meridianCurve w t τ))
        (![(meridianCurve w t).velocity τ, b.velocity σ] ∘ Fin.cast finrank_euclideanSpace_fin) ↔
      isPositiveRole ((codeWord w).get t).2 r = true := by
  obtain ⟨c, e, hc, hcσ, hcd, -, hs⟩ := h
  obtain ⟨d, hd, hder⟩ := exists_hasDerivAt_meridianLoop_crossing w hτ
  rw [isPositiveFrame_iff_of_crossing w (α := meridianCurve w t) (cα := meridianLoop w t)
    (.of_forall fun _ => rfl) hc hder hcd hτ hcσ ho (abs_crossingLevel_lt w t r).2,
    show handleSign (codeWord w) t * d * e = d * (handleSign (codeWord w) t * e) by ring,
    mul_pos_iff_of_pos_left hd, hs]

variable (w) in
/-- A piece passes the crossing of a spot on it. -/
theorem passesCrossing_pieceCurve {t' : Fin (codeWord w).length} {ρ : ℝ} {k : ℤ}
    (h : IsPieceSpot w t' (crossingSpot w t r) ρ)
    (hσ : piecePeriod w t' * σ + 1 = ρ + k * piecePeriod w t') :
    PassesCrossing w (pieceCurve w t') σ t r := by
  obtain ⟨c, e, hc, hcρ, hcd, he, hsign⟩ := exists_local_pieceLoop w h
  set P := piecePeriod w t' with hP
  have hρ : P * σ + 1 - k * P = ρ := by linarith
  have hi : HasDerivAt (fun s => P * s + 1 - k * P) P σ :=
    ((((hasDerivAt_id' σ).const_mul P).add_const 1).sub_const _).congr_deriv (mul_one _)
  refine ⟨fun s => c (P * s + 1 - k * P), e * P, ?_, by simp only [hρ, hcρ],
    (hcd.scomp_of_eq σ hi hρ.symm).congr_deriv (by simp [mul_comm]),
    mul_ne_zero he (piecePeriod_pos w t').ne', ?_⟩
  · have ht := hi.continuousAt.tendsto
    rw [hρ] at ht
    refine (ht.eventually hc).mono fun s hs => ?_
    show incl (pieceCurve w t' s) = _
    rw [incl_pieceCurve, ← hP, ← (periodic_pieceLoop w t').sub_int_mul_eq k]
    exact hs
  · rw [← mul_assoc, mul_pos_iff_of_pos_right (piecePeriod_pos w t'), hsign]

variable (w) in
/-- A component passes the crossing of a handle on it. -/
theorem passesCrossing_componentCurve {x : BraidSurgery.Place (codeWord w)}
    (hx : x ∈ (flow (codeWord w)).support) {i : ℕ} {k : ℤ}
    (e : (flow (codeWord w) ^ i) x = (t, underPos (codeWord w) t))
    (hσ : (trackPeriod w x : ℝ) * σ = i + 1 / 2 + k * trackPeriod w x) :
    PassesCrossing w (componentCurve w x hx) σ t .centre := by
  obtain ⟨c, hc, hcρ, hcd⟩ := exists_local_trackLoop w e
  set m := ((trackPeriod w x : ℕ) : ℝ) with hm
  have hm0 : 0 < m :=
    Nat.cast_pos.2 (Equiv.Perm.length_toList_pos_of_mem_support _ _ hx)
  have hρ : m * σ - k * m = (i : ℝ) + 1 / 2 := by linarith
  have hi : HasDerivAt (fun s => m * s - k * m) m σ :=
    (((hasDerivAt_id' σ).const_mul m).sub_const _).congr_deriv (mul_one _)
  refine ⟨fun s => c (m * s - k * m), 64 * m, ?_, by simp only [hρ, hcρ],
    (hcd.scomp_of_eq σ hi hρ.symm).congr_deriv (by simp [mul_comm]),
    mul_ne_zero (by norm_num) hm0.ne', ?_⟩
  · have ht := hi.continuousAt.tendsto
    rw [hρ] at ht
    refine (ht.eventually hc).mono fun s hs => ?_
    have hper : Function.Periodic (fun ρ => stripPoint w (trackLoop w x ρ)) m :=
      fun ρ => stripPoint_trackLoop_add w x ρ
    show stripPoint w (trackLoop w x (m * s)) = _
    rw [← show stripPoint w (trackLoop w x (m * s - k * m)) = stripPoint w (trackLoop w x (m * s))
      from hper.sub_int_mul_eq k]
    exact hs
  · rw [mul_pos_iff_of_pos_right (show (0 : ℝ) < 64 * m by linarith), isPositiveRole]
    simp only [handleSign]
    cases ((codeWord w).get t).2 <;> simp

omit [NeZero w.length] in
theorem mem_bridges_iff_step {t' s : Fin (codeWord w).length} :
    s ∈ bridges (codeWord w) t' ↔ ∃ j, 0 < j ∧ j < pieceSteps (codeWord w) t' ∧
      (flow (codeWord w) ^ j) (tunnel (codeWord w) t') = (s, underPos (codeWord w) s) := by
  rw [BraidSurgery.bridges_eq, List.filterMap_map, List.mem_filterMap]
  refine exists_congr fun j => ?_
  rw [List.mem_range'_1, Function.comp_apply, BraidSurgery.bridge?_eq_some]
  constructor
  · rintro ⟨⟨h1, h2⟩, h⟩
    exact ⟨h1, by omega, h⟩
  · rintro ⟨h1, h2, h⟩
    exact ⟨⟨h1, by omega⟩, h⟩

omit [NeZero w.length] in
theorem isPieceSpot_crossingSpot_new : IsPieceSpot w t (crossingSpot w t .new) 0 :=
  .inl ⟨rfl, rfl, (mul_zero _).symm⟩

omit [NeZero w.length] in
theorem isPieceSpot_crossingSpot_old {t' : Fin (codeWord w).length} :
    IsPieceSpot w t' (crossingSpot w (stop (codeWord w) t') .old) (stopParam w t') :=
  .inr (.inl ⟨rfl, rfl, by simp⟩)

omit [NeZero w.length] in
theorem isPieceSpot_crossingSpot_side {t' : Fin (codeWord w).length} {j : ℕ} (h0 : 0 < j)
    (hj : j < pieceSteps (codeWord w) t')
    (e : (flow (codeWord w) ^ j) (tunnel (codeWord w) t') = (t, underPos (codeWord w) t)) :
    IsPieceSpot w t' (crossingSpot w t .left)
        (64 * (j : ℝ) - handleSign (codeWord w) t / 8 - 1 - startSign w t' / 8) ∧
      IsPieceSpot w t' (crossingSpot w t .right) (stopParam w t' + pieceSpan w t' -
        stopSign w t' / 8 - 1 - 64 * (j : ℝ) - handleSign (codeWord w) t / 8) := by
  constructor
  · refine .inr (.inr ⟨j, .left, rfl, h0, hj, e, .inl ⟨rfl, ?_⟩⟩)
    simp only [forthTime, sideSign]
    ring
  · refine .inr (.inr ⟨j, .right, rfl, h0, hj, e, .inr ⟨rfl, ?_⟩⟩)
    simp only [backTime, sideSign]
    ring

omit [NeZero w.length] in
/-- The crossings on the circle of a piece are those of its list. -/
theorem point_mem_pieceCircle_iff {t' : Fin (codeWord w).length} :
    BraidSurgery.point (codeWord w) t r ∈ pieceCircle (codeWord w) t' ↔
      ∃ ρ, IsPieceSpot w t' (crossingSpot w t r) ρ := by
  simp only [pieceCircle, List.mem_append, List.mem_cons, List.mem_map, List.mem_reverse,
    List.not_mem_nil, or_false, BraidSurgery.point_inj]
  constructor
  · rintro (⟨s, hs, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨s, hs, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · obtain ⟨j, h0, hj, e⟩ := mem_bridges_iff_step.1 hs
      exact ⟨_, (isPieceSpot_crossingSpot_side h0 hj e).1⟩
    · exact ⟨_, isPieceSpot_crossingSpot_old⟩
    · obtain ⟨j, h0, hj, e⟩ := mem_bridges_iff_step.1 hs
      exact ⟨_, (isPieceSpot_crossingSpot_side h0 hj e).2⟩
    · exact ⟨_, isPieceSpot_crossingSpot_new⟩
  · rintro ⟨ρ, ⟨hr, rfl, -⟩ | ⟨hr, rfl, -⟩ | ⟨j, r', hr, h0, hj, e, ⟨hr', -⟩ | ⟨hr', -⟩⟩⟩ <;>
      obtain rfl := Option.some.inj hr
    · exact .inr (.inr (.inr ⟨rfl, rfl⟩))
    · exact .inr (.inl ⟨rfl, rfl⟩)
    · exact .inl ⟨t, mem_bridges_iff_step.2 ⟨j, h0, hj, e⟩, rfl, hr'.symm⟩
    · exact .inr (.inr (.inl ⟨t, mem_bridges_iff_step.2 ⟨j, h0, hj, e⟩, rfl, hr'.symm⟩))

/-! ### The upper circles -/

variable (w) (c : Fin (n + 1) → Fin m)
  (hcyc : ∀ x y : BraidSurgery.Place (codeWord w),
    colourAt (codeWord w) c x = colourAt (codeWord w) c y → (flow (codeWord w)).SameCycle x y)
  (hover : ∀ l, ∃ x : BraidSurgery.Place (codeWord w),
    colourAt (codeWord w) c x = l ∧ x.2 = overPos (codeWord w) x.1)

/-- The place from which the code reads a component. -/
def componentStart (l : Fin m) : BraidSurgery.Place (codeWord w) :=
  ((List.finRange (codeWord w).length ×ˢ List.finRange (n + 1)).find?
    (colourAt (codeWord w) c · == l)).get (by
      obtain ⟨x, hx, -⟩ := hover l
      exact List.find?_isSome.2
        ⟨x, List.mem_product.2 ⟨List.mem_finRange _, List.mem_finRange _⟩, by simp [hx]⟩)

omit [NeZero w.length] in
theorem colourAt_componentStart (l : Fin m) :
    colourAt (codeWord w) c (componentStart w c hover l) = l := by
  have h := List.find?_some (Option.eq_some_of_isSome _ : _ = some (componentStart w c hover l))
  simpa [componentStart] using h

omit [NeZero w.length] in
theorem componentBridges_eq (l : Fin m) :
    componentBridges (codeWord w) c l =
      ((flow (codeWord w)).toList (componentStart w c hover l)).filterMap (bridge? (codeWord w)) := by
  rw [componentBridges, show _ = some (componentStart w c hover l) from Option.eq_some_of_isSome _]

include hcyc in
omit [NeZero w.length] in
theorem componentStart_mem_support (l : Fin m) :
    componentStart w c hover l ∈ (flow (codeWord w)).support := by
  obtain ⟨y, hy, hy'⟩ := hover l
  rw [(hcyc _ y ((colourAt_componentStart w c hover l).trans hy.symm)).mem_support_iff,
    show y = tunnel (codeWord w) y.1 from Prod.ext rfl hy']
  exact tunnel_mem_support w _

/-- The upper circles: the components, then the circles of the pieces. -/
def upperCircle : Fin (m + (codeWord w).length) →
    SimpleClosedCurve (𝓡 2) (surfaceFunction w).ZeroSet :=
  Fin.append (fun l => componentCurve w (componentStart w c hover l)
    (componentStart_mem_support w c hcyc hover l)) (pieceCurve w)

/-- An upper circle meets a meridian only at the crossings of its list. -/
theorem exists_passesCrossing_of_eq {i : Fin (m + (codeWord w).length)}
    (h : upperCircle w c hcyc hover i σ = meridianCurve w t τ) :
    ∃ r, BraidSurgery.point (codeWord w) t r ∈ (BraidSurgery.code (codeWord w) c).upper i ∧
      meridianLoop w t τ = (0, crossingLevel w t r, 0) ∧
      PassesCrossing w (upperCircle w c hcyc hover i) σ t r := by
  induction i using Fin.addCases with
  | left l =>
    simp only [upperCircle, Fin.append_left] at h ⊢
    set x := componentStart w c hover l
    have hx := componentStart_mem_support w c hcyc hover l
    obtain ⟨S, k, hS, hp, hs⟩ := exists_isTrackSpot w x hx (trackPeriod w x * σ)
    obtain ⟨r, rfl, hτ⟩ := eq_crossingSpot_of_meridian w hS (hp.trans (congrArg incl h))
    obtain ⟨i, hi, (⟨hr, -, -⟩ | ⟨hr, e, hρ⟩)⟩ := hs
    · simp at hr
    obtain rfl := Option.some.inj hr
    refine ⟨.centre, ?_, hτ, passesCrossing_componentCurve w hx e (k := k) (by linarith)⟩
    rw [BraidSurgery.upper_castAdd, componentBridges_eq w c hover]
    refine List.mem_map.2 ⟨t, List.mem_filterMap.2 ⟨_, ?_, BraidSurgery.bridge?_eq_some.2 rfl⟩,
      rfl⟩
    rw [← e]
    exact List.mem_iff_getElem.2 ⟨i, hi, Equiv.Perm.getElem_toList _ _ i hi⟩
  | right t' =>
    simp only [upperCircle, Fin.append_right] at h ⊢
    obtain ⟨S, k, hS, hp, hs⟩ := exists_isPieceSpot w t' (piecePeriod w t' * σ + 1)
    obtain ⟨r, rfl, hτ⟩ := eq_crossingSpot_of_meridian w hS (hp.trans (congrArg incl h))
    refine ⟨r, ?_, hτ, passesCrossing_pieceCurve w hs (k := k) (by ring)⟩
    rw [BraidSurgery.upper_natAdd]
    exact point_mem_pieceCircle_iff.2 ⟨_, hs⟩

/-- An upper circle passes the crossings of its list. -/
theorem exists_passesCrossing {i : Fin (m + (codeWord w).length)}
    (h : BraidSurgery.point (codeWord w) t r ∈ (BraidSurgery.code (codeWord w) c).upper i) :
    ∃ σ ∈ Ico (0 : ℝ) 1, PassesCrossing w (upperCircle w c hcyc hover i) σ t r := by
  induction i using Fin.addCases with
  | left l =>
    simp only [upperCircle, Fin.append_left]
    set x := componentStart w c hover l
    have hx := componentStart_mem_support w c hcyc hover l
    rw [BraidSurgery.upper_castAdd, componentBridges_eq w c hover, List.mem_map] at h
    obtain ⟨s, hs, e⟩ := h
    obtain ⟨rfl, rfl⟩ := BraidSurgery.point_inj.1 e
    obtain ⟨y, hy, hy'⟩ := List.mem_filterMap.1 hs
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hy
    have hi' : (i : ℝ) + 1 ≤ trackPeriod w x := by exact_mod_cast hi
    have hm : (0 : ℝ) < trackPeriod w x := by linarith [Nat.cast_nonneg (α := ℝ) i]
    refine ⟨((i : ℝ) + 1 / 2) / trackPeriod w x, ⟨by positivity, by rw [div_lt_one hm]; linarith⟩,
      passesCrossing_componentCurve w hx
        ((Equiv.Perm.getElem_toList _ _ i hi).symm.trans (BraidSurgery.bridge?_eq_some.1 hy'))
        (k := 0) ?_⟩
    rw [mul_div_cancel₀ _ hm.ne', Int.cast_zero, zero_mul, add_zero]
  | right t' =>
    simp only [upperCircle, Fin.append_right]
    rw [BraidSurgery.upper_natAdd] at h
    obtain ⟨ρ, hρ⟩ := point_mem_pieceCircle_iff.1 h
    set z := (ρ - 1) / piecePeriod w t'
    refine ⟨Int.fract z, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
      passesCrossing_pieceCurve w hρ (k := -⌊z⌋) ?_⟩
    have hz : z * piecePeriod w t' = ρ - 1 := div_mul_cancel₀ _ (piecePeriod_pos w t').ne'
    rw [Int.fract]
    push_cast
    linarith

/-- Meridians and upper circles are transverse. -/
theorem isTransverse_upperCircle (i : Fin (m + (codeWord w).length))
    (j : Fin (codeWord w).length) :
    (meridianCurve w j).IsTransverse (upperCircle w c hcyc hover i) := fun τ σ h => by
  obtain ⟨r, -, hτ, hp⟩ := exists_passesCrossing_of_eq w c hcyc hover h.symm
  exact hp.span_velocity hτ

/-- The role of a crossing. -/
private def roleOf (p : Fin ((codeWord w).length * 5)) : Role :=
  ![Role.old, .new, .right, .centre, .left] (finProdFinEquiv.symm p).2

omit [NeZero w.length] in
private theorem roleOf_point (t : Fin (codeWord w).length) (r : Role) :
    (finProdFinEquiv.symm (BraidSurgery.point (codeWord w) t r)).1 = t ∧
      roleOf w (BraidSurgery.point (codeWord w) t r) = r := by
  rw [roleOf, BraidSurgery.point, Equiv.symm_apply_apply]
  refine ⟨rfl, ?_⟩
  cases r <;> rfl

omit [NeZero w.length] in
/-- The times of a piece follow its list. -/
private theorem pairwise_pieceCircle {T : Fin ((codeWord w).length * 5) → ℝ}
    (t' : Fin (codeWord w).length)
    (hT : ∀ (s : Fin (codeWord w).length) (r : Role) (ρ : ℝ),
      IsPieceSpot w t' (crossingSpot w s r) ρ → ∀ k : ℤ,
        ρ + k * piecePeriod w t' ∈ Ico 1 (piecePeriod w t' + 1) →
        piecePeriod w t' * T (BraidSurgery.point (codeWord w) s r) + 1 =
          ρ + k * piecePeriod w t') :
    (pieceCircle (codeWord w) t').Pairwise fun p q => T p < T q := by
  set P := piecePeriod w t' with hP'
  have hP : P = 2 * pieceSpan w t' - 4 := rfl
  have hR : stopParam w t' = pieceSpan w t' - 2 + (stopSign w t' - startSign w t') / 8 := rfl
  have hspan : pieceSpan w t' = 64 * (pieceSteps (codeWord w) t' : ℝ) := rfl
  have h64 := sixtyFour_le_pieceSpan w t'
  obtain ⟨b0, b1⟩ := sign_bounds w t'
  rw [abs_le] at b0 b1
  have hP0 := piecePeriod_pos w t'
  rw [← hP'] at hP0
  set G := fun p => P * T p + 1 with hG
  suffices h : (pieceCircle (codeWord w) t').Pairwise fun p q => G p < G q from
    h.imp fun {p q} (hlt : P * T p + 1 < P * T q + 1) => lt_of_mul_lt_mul_left (by linarith) hP0.le
  have hold : G (BraidSurgery.point (codeWord w) (stop (codeWord w) t') .old) =
      stopParam w t' := by
    have := hT _ _ _ isPieceSpot_crossingSpot_old 0
      (by rw [Int.cast_zero, zero_mul, add_zero]; exact ⟨by linarith, by linarith⟩)
    rwa [Int.cast_zero, zero_mul, add_zero] at this
  have hnew : G (BraidSurgery.point (codeWord w) t' .new) = P := by
    have := hT _ _ _ (isPieceSpot_crossingSpot_new (t := t')) 1
      (by rw [Int.cast_one, one_mul, zero_add]; exact ⟨by linarith, by linarith⟩)
    rwa [Int.cast_one, one_mul, zero_add] at this
  have hside : ∀ {s : Fin (codeWord w).length} {j : ℕ}, 0 < j →
      j < pieceSteps (codeWord w) t' →
      (flow (codeWord w) ^ j) (tunnel (codeWord w) t') = (s, underPos (codeWord w) s) →
      |G (BraidSurgery.point (codeWord w) s .left) - (64 * j - 1)| ≤ 1 / 4 ∧
        |G (BraidSurgery.point (codeWord w) s .right) - (2 * pieceSpan w t' - 3 - 64 * j)| ≤
          1 / 2 := by
    intro s j h0 hj e
    obtain ⟨hl, hr⟩ := isPieceSpot_crossingSpot_side h0 hj e
    have hb := abs_le.1 (abs_handleSign (codeWord w) s).le
    have hj0 : (1 : ℝ) ≤ j := by exact_mod_cast h0
    have hjK : (j : ℝ) + 1 ≤ pieceSteps (codeWord w) t' := by exact_mod_cast hj
    constructor
    · have := hT _ _ _ hl 0
        (by rw [Int.cast_zero, zero_mul, add_zero]; exact ⟨by linarith, by linarith⟩)
      rw [Int.cast_zero, zero_mul, add_zero] at this
      rw [show G _ = _ from this, abs_le]
      constructor <;> linarith
    · have := hT _ _ _ hr 0
        (by rw [Int.cast_zero, zero_mul, add_zero]; exact ⟨by linarith, by linarith⟩)
      rw [Int.cast_zero, zero_mul, add_zero] at this
      rw [show G _ = _ from this, abs_le]
      constructor <;> linarith
  have hmem : ∀ {s}, s ∈ bridges (codeWord w) t' →
      G (BraidSurgery.point (codeWord w) s .left) < stopParam w t' ∧
        stopParam w t' < G (BraidSurgery.point (codeWord w) s .right) ∧
        G (BraidSurgery.point (codeWord w) s .right) < P := fun {s} hs => by
    obtain ⟨j, h0, hj, e⟩ := mem_bridges_iff_step.1 hs
    obtain ⟨hl, hr⟩ := hside h0 hj e
    rw [abs_le] at hl hr
    have hj0 : (1 : ℝ) ≤ j := by exact_mod_cast h0
    have hjK : (j : ℝ) + 1 ≤ pieceSteps (codeWord w) t' := by exact_mod_cast hj
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  have horder : (bridges (codeWord w) t').Pairwise fun a b =>
      G (BraidSurgery.point (codeWord w) a .left) < G (BraidSurgery.point (codeWord w) b .left) ∧
        G (BraidSurgery.point (codeWord w) b .right) <
          G (BraidSurgery.point (codeWord w) a .right) := by
    rw [BraidSurgery.bridges_eq, List.filterMap_map, List.pairwise_filterMap]
    refine List.Pairwise.imp_of_mem (fun {j j'} hj hj' hlt b hb b' hb' => ?_)
      List.pairwise_lt_range'
    rw [List.mem_range'_1] at hj hj'
    obtain ⟨hl, hr⟩ := hside (by omega) (by omega) (BraidSurgery.bridge?_eq_some.1 hb)
    obtain ⟨hl', hr'⟩ := hside (by omega) (by omega) (BraidSurgery.bridge?_eq_some.1 hb')
    rw [abs_le] at hl hr hl' hr'
    have : (j : ℝ) + 1 ≤ j' := by exact_mod_cast hlt
    constructor <;> linarith
  simp only [pieceCircle, List.pairwise_append, List.pairwise_cons, List.pairwise_map,
    List.pairwise_reverse, List.mem_append, List.mem_cons, List.mem_map, List.mem_reverse,
    List.not_mem_nil, or_false, List.Pairwise.nil]
  refine ⟨horder.imp And.left, ⟨?_, horder.imp And.right, by simp, ?_⟩, ?_⟩
  · rintro q (⟨s, hs, rfl⟩ | rfl)
    · rw [hold]; exact (hmem hs).2.1
    · rw [hold, hnew]; linarith
  · rintro p ⟨s, hs, rfl⟩ q rfl
    rw [hnew]
    exact (hmem hs).2.2
  · rintro p ⟨s, hs, rfl⟩ q (rfl | ⟨s', hs', rfl⟩ | rfl)
    · rw [hold]; exact (hmem hs).1
    · linarith [(hmem hs).1, (hmem hs').2.1]
    · rw [hnew]; linarith [(hmem hs).1]

/-- **The crossings are those of the code**, with the signs for the orientation in which a collar
with the sign of the function is positive. -/
theorem exists_isCrossingCode (hc : BraidWord.topColours c (codeWord w) = c)
    {C : (surfaceFunction w).LevelCollar}
    {o : ManifoldOrientation (𝓡 2) (surfaceFunction w).ZeroSet}
    (ho : IsOrientationPreserving (o.prod ManifoldOrientation.real) (standardOrientation 3)
      C.toFun) :
    ∃ tA tB : Fin ((codeWord w).length * 5) → ℝ,
      Kuperberg.IsCrossingCode o (meridianCurve w) (upperCircle w c hcyc hover)
        (BraidSurgery.code (codeWord w) c).upper (BraidSurgery.code (codeWord w) c).lower
        (BraidSurgery.code (codeWord w) c).isPositive tA tB := by
  classical
  have hT := BraidSurgery.everyStrandOver hcyc hover
  have hsimple := BraidSurgery.isSimple_code hT hc hcyc
  have hex : ∀ p, ∃ σ ∈ Ico (0 : ℝ) 1, ∀ i s r, BraidSurgery.point (codeWord w) s r = p →
      p ∈ (BraidSurgery.code (codeWord w) c).upper i →
      PassesCrossing w (upperCircle w c hcyc hover i) σ s r := fun p => by
    obtain ⟨t, r, rfl⟩ := BraidSurgery.exists_point_eq p
    obtain ⟨i, hi, huniq⟩ := hsimple.existsUnique_upper (BraidSurgery.point (codeWord w) t r)
    obtain ⟨σ, hσ, hp⟩ := exists_passesCrossing w c hcyc hover hi
    refine ⟨σ, hσ, fun i' s r' e hi' => ?_⟩
    obtain ⟨rfl, rfl⟩ := BraidSurgery.point_inj.1 e
    rwa [huniq i' hi']
  choose tB htB hpass using hex
  set tA := fun p => lowerParam w (finProdFinEquiv.symm p).1 (roleOf w p) with htA'
  have htA : ∀ t r, tA (BraidSurgery.point (codeWord w) t r) = lowerParam w t r := fun t r => by
    simp only [htA', (roleOf_point w t r).1, (roleOf_point w t r).2]
  have hlev : ∀ t r, meridianLoop w t (lowerParam w t r) = (0, crossingLevel w t r, 0) :=
    fun t r => (meridianLoop_eq_iff w t r _).2
      (Int.fract_eq_self.2 ⟨(lowerParam_mem w t r).1, (lowerParam_mem w t r).2⟩)
  refine ⟨tA, tB, ⟨fun p => ⟨lowerParam_mem w _ _, htB p⟩, hsimple.existsUnique_upper,
    hsimple.existsUnique_lower, fun i => ?_, fun j => ?_, fun i j p hi hj => ?_,
    fun i j σ hσ τ hτ h => ?_, fun i j p hi hj => ?_⟩⟩
  · have htime : ∀ {s r σ}, BraidSurgery.point (codeWord w) s r ∈
        (BraidSurgery.code (codeWord w) c).upper i → σ ∈ Ico (0 : ℝ) 1 →
        PassesCrossing w (upperCircle w c hcyc hover i) σ s r →
        tB (BraidSurgery.point (codeWord w) s r) = σ :=
      fun hi hσ hp => (hpass _ i _ _ rfl hi).time_eq hp (htB _) hσ
    induction i using Fin.addCases with
    | left l =>
      rw [BraidSurgery.upper_castAdd, componentBridges_eq w c hover, List.pairwise_map,
        List.pairwise_filterMap]
      set x := componentStart w c hover l
      have hx := componentStart_mem_support w c hcyc hover l
      refine List.pairwise_iff_getElem.2 fun i i' hi hi' hlt b hb b' hb' => ?_
      have key : ∀ {i : ℕ} {b} (hi : i < ((flow (codeWord w)).toList x).length),
          bridge? (codeWord w) ((flow (codeWord w)).toList x)[i] = some b →
          tB (BraidSurgery.point (codeWord w) b .centre) =
            ((i : ℝ) + 1 / 2) / trackPeriod w x := by
        intro i b hi hb
        have hi' : (i : ℝ) + 1 ≤ trackPeriod w x := by exact_mod_cast hi
        have hm : (0 : ℝ) < trackPeriod w x := by linarith [Nat.cast_nonneg (α := ℝ) i]
        refine htime ?_ ⟨by positivity, by rw [div_lt_one hm]; linarith⟩ ?_
        · rw [BraidSurgery.upper_castAdd, componentBridges_eq w c hover]
          exact List.mem_map.2 ⟨b, List.mem_filterMap.2 ⟨_, List.getElem_mem hi, hb⟩, rfl⟩
        · simp only [upperCircle, Fin.append_left]
          exact passesCrossing_componentCurve w hx
            ((Equiv.Perm.getElem_toList _ _ i hi).symm.trans (BraidSurgery.bridge?_eq_some.1 hb))
            (k := 0) (by rw [mul_div_cancel₀ _ hm.ne', Int.cast_zero, zero_mul, add_zero])
      rw [key hi hb, key hi' hb']
      have : (0 : ℝ) < trackPeriod w x := by
        exact_mod_cast Equiv.Perm.length_toList_pos_of_mem_support _ _ hx
      have : (i : ℝ) < i' := by exact_mod_cast hlt
      gcongr
    | right t' =>
      rw [BraidSurgery.upper_natAdd]
      refine pairwise_pieceCircle w t' fun s r ρ hρ k hk => ?_
      have hP := piecePeriod_pos w t'
      set σ := (ρ + k * piecePeriod w t' - 1) / piecePeriod w t'
      have hσ : piecePeriod w t' * σ + 1 = ρ + k * piecePeriod w t' := by
        rw [mul_div_cancel₀ _ hP.ne']; ring
      rw [htime (σ := σ) ?_ ⟨div_nonneg (by linarith [hk.1]) hP.le,
        (div_lt_one hP).2 (by linarith [hk.2])⟩ ?_, hσ]
      · rw [BraidSurgery.upper_natAdd]
        exact point_mem_pieceCircle_iff.2 ⟨ρ, hρ⟩
      · simp only [upperCircle, Fin.append_right]
        exact passesCrossing_pieceCurve w hρ hσ
  · show ((meridianRoles ((codeWord w).get j).2).map _).Pairwise _
    rw [List.pairwise_map]
    simp only [htA]
    exact pairwise_lowerParam w j
  · obtain ⟨t, r, rfl⟩ := BraidSurgery.exists_point_eq p
    obtain rfl := BraidSurgery.mem_lower_iff.1 hj
    exact (hpass _ i _ _ rfl hi).eq_meridianCurve (htA t r ▸ hlev t r)
  · obtain ⟨r, hr, hl, hp⟩ := exists_passesCrossing_of_eq w c hcyc hover h
    have hlow : lowerParam w j r = τ := by
      rw [← (meridianLoop_eq_iff w j r τ).1 hl, Int.fract_eq_self.2 ⟨hτ.1, hτ.2⟩]
    refine ⟨BraidSurgery.point (codeWord w) j r, ⟨hr, BraidSurgery.mem_lower_iff.2 rfl,
      (hpass _ i _ _ rfl hr).time_eq hp (htB _) hσ, by rw [htA, hlow]⟩, ?_⟩
    rintro q ⟨-, hq, -, hqτ⟩
    obtain ⟨t, r', rfl⟩ := BraidSurgery.exists_point_eq q
    obtain rfl := BraidSurgery.mem_lower_iff.1 hq
    rw [htA] at hqτ
    have he := (hlev t r').symm.trans (hqτ.trans hlow.symm ▸ hlev t r)
    rw [crossingLevel_inj w (congrArg (fun P : ℝ × ℝ × ℝ => P.2.1) he)]
  · obtain ⟨t, r, rfl⟩ := BraidSurgery.exists_point_eq p
    obtain rfl := BraidSurgery.mem_lower_iff.1 hj
    rw [BraidSurgery.isPositive_point]
    exact ((hpass _ i _ _ rfl hi).isPositiveFrame_iff (htA t r ▸ hlev t r) ho).symm

end Canon.SurgeryDiagram
