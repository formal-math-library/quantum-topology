import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.Position
import Canon.Other.Proofs.Lemmas.Knot.ConnectedSumSymm
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.PointPush
import Canon.Other.Proofs.Lemmas.Manifold.Curve.Complement

/-!
# Inversions that carry a sphere sum to a sphere sum

An inversion about a point `p` off the unit sphere, followed by an affine map, keeps the unit
sphere and may send the point at infinity to any point off it, up to a point push that fixes the
sphere and the knot. Read in the plane picture it is a half turn or a homothety, so a sphere sum
comes from a sphere sum under it.

## Main definitions

* `Canon.BridgeSphere.mirrorMap`, `Canon.BridgeSphere.mirrorInv`.

## Main statements

* `Canon.BridgeSphere.exists_mirrorData`: every point off the sphere and the knot is, after a
  point push, the image of infinity under such a map with a sphere sum over the knot.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function

namespace Canon.BridgeSphere

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Inversion about `p`, then the affine map `v ↦ c + A v`: infinity goes to `c`. -/
def mirrorMap (c p : E) (A : E ≃L[ℝ] E) (x : E) : E := c + A (Tie.inversion (x - p))

/-- The inverse of `mirrorMap`. -/
def mirrorInv (c p : E) (A : E ≃L[ℝ] E) (z : E) : E := p + Tie.inversion (A.symm (z - c))

variable {c p : E} {A : E ≃L[ℝ] E}

/-- `mirrorInv` undoes `mirrorMap`, also at the pole. -/
lemma mirrorInv_mirrorMap (x : E) : mirrorInv c p A (mirrorMap c p A x) = x := by
  simp [mirrorInv, mirrorMap, Tie.inversion_inversion]

/-- `mirrorMap` undoes `mirrorInv`, also at the centre. -/
lemma mirrorMap_mirrorInv (z : E) : mirrorMap c p A (mirrorInv c p A z) = z := by
  simp [mirrorInv, mirrorMap, Tie.inversion_inversion]

/-- The map is smooth off its pole. -/
lemma contDiffAt_mirrorMap {x : E} (h : x ≠ p) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (mirrorMap c p A) x :=
  contDiffAt_const.add ((A : E →L[ℝ] E).contDiff.contDiffAt.comp x
    (((Tie.contDiffAt_inversion (sub_ne_zero.2 h)).comp x (f := fun y => y - p)
      (contDiffAt_id.sub contDiffAt_const))))

/-- The inverse is smooth off the image of infinity. -/
lemma contDiffAt_mirrorInv {z : E} (h : z ≠ c) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (mirrorInv c p A) z :=
  contDiffAt_const.add ((Tie.contDiffAt_inversion (by simpa [sub_eq_zero] using h)).comp z
    ((A.symm : E →L[ℝ] E).contDiff.contDiffAt.comp z (contDiffAt_id.sub contDiffAt_const)))

/-- `toSphere` in coordinates. -/
lemma toSphere_eq {y : E} (h : Tie.conformalDen (-1) y ≠ 0) :
    toSphere y = (Tie.conformalDen (-1) y)⁻¹ • !₂[1 - ‖y‖ ^ 2, 2 * y 1, 2 * y 2] := by
  have hD : Tie.conformalDen (-1) y = 1 - 2 * y 0 + ‖y‖ ^ 2 := by simp [Tie.conformalDen]; ring
  ext j
  fin_cases j <;> simp [toSphere, Tie.specialConformal, Tie.axis] <;> field_simp
  rw [hD]; ring

/-- The inversion inverts the factor of a multiple. -/
lemma inversion_smul {r : ℝ} (hr : r ≠ 0) (v : E) :
    Tie.inversion (r • v) = r⁻¹ • Tie.inversion v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [Tie.inversion]
  · have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    ext i
    fin_cases i <;> simp [Tie.inversion, norm_smul, mul_pow] <;> field_simp

/-- Read in the plane, the inversion about the centre is a half turn. -/
lemma inversion_toSphere {y : E} (h : Tie.conformalDen (-1) y ≠ 0)
    (h' : Tie.conformalDen 1 y ≠ 0) :
    Tie.inversion (toSphere y) =
      (Tie.conformalDen 1 y)⁻¹ • !₂[-(1 - ‖y‖ ^ 2), 2 * y 1, 2 * y 2] := by
  set w : E := !₂[1 - ‖y‖ ^ 2, 2 * y 1, 2 * y 2]
  have hw : ‖w‖ ^ 2 = Tie.conformalDen (-1) y * Tie.conformalDen 1 y := by
    simp only [Tie.conformalDen, Tie.norm_sq_coords w]
    simp [w, Tie.norm_sq_coords y]
    ring
  rw [toSphere_eq h, inversion_smul (inv_ne_zero h), inv_inv, Tie.inversion, hw, smul_smul]
  ext i
  fin_cases i <;> simp <;> field_simp <;> simp

/-- The half turn as a linear equivalence. -/
lemma exists_halfTurnEquiv : ∃ A : E ≃L[ℝ] E, (∀ x, A x = CapMoves.halfTurn.toFun 1 x) ∧
    0 < (A : E →L[ℝ] E).det := by
  set f : E →L[ℝ] E := Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)
    (Matrix.diagonal ![(-1 : ℝ), -1, 1]) with hf
  have hfx : ∀ x, f x = CapMoves.halfTurn.toFun 1 x := fun x => by
    rw [CapMoves.halfTurn_apply]
    ext i; fin_cases i <;> simp [f, Matrix.mulVec_diagonal]
  refine ⟨ContinuousLinearEquiv.equivOfInverse f f (fun x => ?_) (fun x => ?_), hfx, ?_⟩
  · rw [hfx, hfx]; ext i; fin_cases i <;> simp [CapMoves.halfTurn_apply]
  · rw [hfx, hfx]; ext i; fin_cases i <;> simp [CapMoves.halfTurn_apply]
  · show 0 < f.det
    rw [hf, Tie.det_toEuclideanCLM]
    simp [Matrix.det_diagonal, Fin.prod_univ_three]

/-- The homothety by eight as a linear equivalence. -/
lemma exists_eightEquiv :
    ∃ A : E ≃L[ℝ] E, (∀ x, A x = (8 : ℝ) • x) ∧ 0 < (A : E →L[ℝ] E).det := by
  refine ⟨ContinuousLinearEquiv.equivOfInverse ((8 : ℝ) • ContinuousLinearMap.id ℝ E)
    ((8 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ E) (fun x => by simp [smul_smul])
    (fun x => by simp [smul_smul]), fun x => rfl, ?_⟩
  show 0 < ((8 : ℝ) • ContinuousLinearMap.id ℝ E).det
  rw [ContinuousLinearMap.det]
  simp [LinearMap.det_smul]

/-- For a point off the sphere and off the knot of a sphere sum there are a map keeping the sphere,
a sphere sum of isotopic summands over the knot, and a point push fixing the sphere and the knot
that takes the image of infinity to the point. -/
theorem exists_mirrorData {B₁ B₂ M : Knot} (hs : IsSphereSum B₁ B₂ M) {q : E} (hq : ‖q‖ ≠ 1)
    (hqM : q ∉ range M.curve) :
    ∃ (c p : E) (A : E ≃L[ℝ] E) (B₁' B₂' M' : Knot) (ψ : AmbientIsotopy),
      0 < (A : E →L[ℝ] E).det ∧ ‖c‖ ≠ 1 ∧ ‖p‖ ≠ 1 ∧
      (∀ x, ‖mirrorMap c p A x‖ = 1 ↔ ‖x‖ = 1) ∧
      IsSphereSum B₁' B₂' M' ∧
      (B₁.1.IsIsotopic B₁'.1 ∧ B₂.1.IsIsotopic B₂'.1 ∨
        B₁.1.IsIsotopic B₂'.1 ∧ B₂.1.IsIsotopic B₁'.1) ∧
      M.1.IsIsotopic M'.1 ∧ (∀ t, mirrorMap c p A (M'.curve t) = M.curve t) ∧
      (∀ t, M'.curve t ≠ p) ∧ ψ.toFun 1 c = q ∧
      ∀ x, ‖x‖ = 1 ∨ x ∈ range M.curve → ψ.toFun 1 x = x := by
  obtain ⟨P, hP, hb, hM⟩ := hs
  have hMc : IsClosed (range M.curve) := (M.periodic_curve.compact_of_continuous one_ne_zero
    M.contDiff_curve.continuous).isClosed
  have hMt : M.1.IsIsotopic P.1 := by
    obtain ⟨N, hN, ht⟩ := exists_toSphere hb
    exact (Knot.type_eq_iff.1 (ht.trans (Knot.type_eq_of_curve_eq (hN.trans hM.symm)))).symm
  have hden : ∀ {y : E}, |y 0| < 1 → 0 < Tie.conformalDen (-1) y := fun h =>
    Tie.conformalDen_pos (by linarith [(abs_lt.1 h).2])
  have hD : ∀ y : E, Tie.conformalDen (-1) y = 1 - 2 * y 0 + ‖y‖ ^ 2 := fun y => by
    simp [Tie.conformalDen]; ring
  rcases hq.lt_or_gt with hq | hq
  · -- the half turn
    obtain ⟨A, hA, hAdet⟩ := exists_halfTurnEquiv
    have hAx : ∀ x, A x = !₂[-x 0, -x 1, x 2] := fun x => by rw [hA, CapMoves.halfTurn_apply]
    set P' := P.move CapMoves.halfTurn
    have hb' : ∀ t, |P'.curve t 0| < 1 := fun t => by
      simpa [P', Knot.move_curve_apply, CapMoves.halfTurn_apply] using hb t
    obtain ⟨M', hM', ht'⟩ := exists_toSphere hb'
    have hmap : ∀ x, mirrorMap 0 0 A x = (‖x‖ ^ 2)⁻¹ • !₂[x 0, -x 1, x 2] := fun x => by
      rw [mirrorMap, sub_zero, zero_add, hAx]
      ext i; fin_cases i <;> simp [Tie.inversion]
    have hnorm : ∀ x, ‖mirrorMap 0 0 A x‖ = ‖x‖⁻¹ := fun x => by
      rw [mirrorMap, sub_zero, zero_add, hA, ← Tie.norm_inversion]
      simp [CapMoves.halfTurn_apply, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    have hne : ∀ {y : E}, |y 0| < 1 → toSphere y ≠ 0 := fun {y} h h0 => by
      have h' := norm_toSphere_sq (abs_lt.1 h).2
      rw [h0, norm_zero] at h'
      have hd := hden h
      field_simp at h'
      rw [hD, Tie.norm_sq_coords] at h'
      nlinarith [sq_nonneg (y 1), sq_nonneg (y 2), (abs_lt.1 h).1, sq_nonneg (y 0 + 1)]
    have hid : ∀ t, mirrorMap 0 0 A (M'.curve t) = M.curve t := fun t => by
      have h1 := hden (hb t)
      have h2 := hden (hb' t)
      have hp : P'.curve t = !₂[-P.curve t 0, -P.curve t 1, P.curve t 2] := by
        rw [Knot.move_curve_apply, CapMoves.halfTurn_apply]
      have hnP : ‖P'.curve t‖ = ‖P.curve t‖ := by
        simp [hp, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      have he : Tie.conformalDen 1 (P'.curve t) = Tie.conformalDen (-1) (P.curve t) := by
        rw [Tie.conformalDen, Tie.conformalDen, hnP, hp]; simp
      rw [hM, hM', comp_apply, comp_apply, mirrorMap, sub_zero, zero_add,
        inversion_toSphere h2.ne' (he ▸ h1.ne'), toSphere_eq h1.ne', he, hnP, map_smul, hAx, hp]
      ext i; fin_cases i <;> simp
    obtain ⟨ψ, hψ, hfix⟩ := AmbientIsotopy.exists_apply_eq_of_isPreconnected
      (U := Metric.ball 0 1 \ range M.curve) (Metric.isOpen_ball.sdiff hMc)
      (Convex.isPreconnected_diff_curves (ι := Unit) (δ := fun _ => M.curve)
        (s := fun _ => univ) (by simp) (convex_ball 0 1) Metric.isOpen_ball
        (fun _ t _ => (M.contDiff_curve.of_le (by simp)).contDiffAt)
        (fun x hx => by simpa using hx.1))
      (a := 0) (b := q) ⟨Metric.mem_ball_self one_pos, by
        rintro ⟨t, ht⟩
        exact hne (hb t) (by rw [hM] at ht; exact ht)⟩ ⟨by simpa using hq, hqM⟩
    refine ⟨0, 0, A, B₂.move CapMoves.halfTurn, B₁.move CapMoves.halfTurn, M', ψ, hAdet,
      by simp, by simp, fun x => by rw [hnorm, inv_eq_one],
      ⟨P', hP.move_halfTurn, hb', hM'⟩,
      Or.inr ⟨B₁.isIsotopic_move _, B₂.isIsotopic_move _⟩,
      hMt.trans ((P.isIsotopic_move _).trans (Knot.type_eq_iff.1 ht')), hid,
      fun t => by rw [hM']; exact hne (hb' t), hψ, fun x hx => hfix x fun hmem => ?_⟩
    rcases hx with hx | hx
    · simp [hx] at hmem
    · exact hmem.2 hx
  · -- the homothety
    obtain ⟨A, hA, hAdet⟩ := exists_eightEquiv
    set c : E := Tie.axis (-3)
    set p : E := Tie.axis 3
    have half : ∀ J : Knot, ∃ L : Knot, (L.curve = fun t => (2 : ℝ)⁻¹ • J.curve t) ∧
        J.type = L.type := fun J => by
      obtain ⟨L, hL, hJL⟩ := Tie.exists_affine (K := J) ((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ E)
        ((2 : ℝ) • ContinuousLinearMap.id ℝ E) (fun x => by simp [smul_smul])
        (fun x => by simp [smul_smul]) (by
          rw [ContinuousLinearMap.det]
          simp [LinearMap.det_smul]) 0
      exact ⟨L, funext fun t => by simp [hL], hJL⟩
    obtain ⟨P', hP', tP⟩ := half P
    obtain ⟨L₁, hL₁, t₁⟩ := half B₁
    obtain ⟨L₂, hL₂, t₂⟩ := half B₂
    have hb' : ∀ t, |P'.curve t 0| < 1 := fun t => by
      simp [hP', abs_mul]; linarith [hb t, abs_nonneg (P.curve t 0)]
    obtain ⟨M', hM', ht'⟩ := exists_toSphere hb'
    have hsq : ∀ x : E, x ≠ p → ‖mirrorMap c p A x‖ ^ 2 - 1
        = 8 * (‖x‖ ^ 2 - 1) / ‖x - p‖ ^ 2 := fun x hx => by
      have h0 : ‖x - p‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hx))
      rw [Tie.norm_sq_coords (mirrorMap c p A x)]
      simp [mirrorMap, hA, c, p, Tie.inversion, Tie.axis, Tie.norm_sq_coords x]
      have e : ‖x - Tie.axis 3‖ ^ 2 = (x 0 - 3) ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
        simp [Tie.norm_sq_coords, Tie.axis]
      rw [e] at h0
      simp [Tie.axis] at e
      rw [e]
      field_simp
      ring
    have hnorm : ∀ x, ‖mirrorMap c p A x‖ = 1 ↔ ‖x‖ = 1 := fun x => by
      by_cases hx : x = p
      · subst hx
        simp [mirrorMap, Tie.inversion, c, p]
      · have h := hsq x hx
        have hd : 0 < ‖x - p‖ ^ 2 := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hx)) 2
        rw [← pow_left_inj₀ (norm_nonneg (mirrorMap c p A x)) zero_le_one two_ne_zero,
          ← pow_left_inj₀ (norm_nonneg x) zero_le_one two_ne_zero, one_pow, ← sub_eq_zero, h,
          div_eq_zero_iff]
        simp [hd.ne', sub_eq_zero]
    have hp' : ∀ t, M'.curve t ≠ p := fun t h => by
      have e := norm_toSphere_sq (abs_lt.1 (hb' t)).2
      have hd := hden (hb' t)
      rw [hM', comp_apply] at h
      rw [h] at e
      have e0 : |P'.curve t 0| < 1 / 2 := by
        simp [hP', abs_mul]; linarith [hb t]
      simp [p] at e
      field_simp at e
      rw [hD, Tie.norm_sq_coords] at e
      nlinarith [sq_nonneg (P'.curve t 1), sq_nonneg (P'.curve t 2), (abs_lt.1 e0).1,
        (abs_lt.1 e0).2, sq_nonneg (P'.curve t 0 - 1 / 2)]
    have hc : ∀ t, M.curve t ≠ c := fun t h => by
      have e := norm_toSphere_sq (abs_lt.1 (hb t)).2
      have hd := hden (hb t)
      rw [hM, comp_apply] at h
      rw [h] at e
      rw [toSphere_eq hd.ne'] at h
      have e' := congrArg (fun v : E => v 0) h
      simp [c, Tie.axis] at e'
      simp [c] at e
      field_simp at e e'
      rw [hD] at e e'
      nlinarith [(abs_lt.1 (hb t)).1, (abs_lt.1 (hb t)).2]
    have hid : ∀ t, mirrorMap c p A (M'.curve t) = M.curve t := fun t => by
      have h1 := hden (hb t)
      have h2 := hden (hb' t)
      set y := P'.curve t
      have hP2 : P.curve t = (2 : ℝ) • y := by simp [y, hP', smul_smul]
      set D' := Tie.conformalDen (-1) y
      set w : E := !₂[1 - ‖y‖ ^ 2 - 3 * D', 2 * y 1, 2 * y 2]
      have hw : ‖w‖ ^ 2 = 4 * (D' * Tie.conformalDen (-1) (P.curve t)) := by
        simp only [hD, D', hP2, Tie.norm_sq_coords w]
        simp [w, D', hD, Tie.norm_sq_coords y, norm_smul, mul_pow]
        ring
      have hX : toSphere y - p = D'⁻¹ • w := by
        rw [toSphere_eq h2.ne', show Tie.conformalDen (-1) y = D' from rfl]
        ext i
        have := h2.ne'
        fin_cases i <;> simp [w, p, Tie.axis] <;> field_simp
      rw [hM, hM', comp_apply, comp_apply, mirrorMap, hX, inversion_smul (inv_ne_zero h2.ne'),
        inv_inv, Tie.inversion, hw, hA, smul_smul, smul_smul, toSphere_eq h1.ne']
      have hn : ‖P.curve t‖ ^ 2 = 4 * ‖y‖ ^ 2 := by simp [hP2, norm_smul, mul_pow]; norm_num
      have hD2 : Tie.conformalDen (-1) (P.curve t) = 1 - 4 * y 0 + 4 * ‖y‖ ^ 2 := by
        rw [hD, hn, hP2]; simp; ring
      have hD1 : D' = 1 - 2 * y 0 + ‖y‖ ^ 2 := hD y
      have hne1 := h1.ne'
      have hne2 := h2.ne'
      ext i
      fin_cases i <;> simp [w, c, Tie.axis, hP2] <;> rw [← hP2] <;> field_simp
      all_goals first | ring1 | (rw [hn, hD2, hD1]; ring)
    have hopen : IsOpen ((Metric.closedBall (0 : E) 1)ᶜ \ range M.curve) :=
      Metric.isClosed_closedBall.isOpen_compl.sdiff hMc
    have hconn : IsPreconnected ((Metric.closedBall (0 : E) 1)ᶜ \ range M.curve) := by
      set K : Set E := insert 0 (Tie.inversion '' (range M.curve \ {0}))
      set δ : Bool → ℝ → E := fun b => if b then Tie.inversion ∘ M.curve else fun _ => 0
      set D : Bool → Set ℝ := fun b => if b then {t | M.curve t ≠ 0} else univ
      have hKeq : K = ⋃ b, δ b '' D b := by
        refine Set.ext fun x => ⟨?_, ?_⟩
        · rintro (rfl | ⟨_, ⟨⟨t, rfl⟩, ht⟩, rfl⟩)
          · exact mem_iUnion.2 ⟨false, 0, trivial, rfl⟩
          · exact mem_iUnion.2 ⟨true, t, by simpa [D] using ht, rfl⟩
        · intro h
          obtain ⟨b, t, ht, rfl⟩ := mem_iUnion.1 h
          cases b
          · exact Or.inl rfl
          · exact Or.inr ⟨_, ⟨⟨t, rfl⟩, by simpa [D] using ht⟩, rfl⟩
      have hK : IsPreconnected (Metric.ball (0 : E) 1 \ K) :=
        Convex.isPreconnected_diff_curves (δ := δ) (s := D) (by simp) (convex_ball (0 : E) 1)
          Metric.isOpen_ball (fun b t ht => by
            cases b
            · exact contDiffAt_const
            · exact ((Tie.contDiffAt_inversion (n := 1) (by simpa [D] using ht)).comp t
                (M.contDiff_curve.of_le (by simp)).contDiffAt))
          (fun x hx => hKeq ▸ hx.1)
      have himg : Tie.inversion '' (Metric.ball (0 : E) 1 \ K)
          = (Metric.closedBall (0 : E) 1)ᶜ \ range M.curve := by
        ext x
        constructor
        · rintro ⟨y, ⟨hy, hyK⟩, rfl⟩
          simp only [K, mem_insert_iff, not_or] at hyK
          have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hyK.1
          refine ⟨?_, fun ⟨t, ht⟩ => hyK.2 ⟨M.curve t, ⟨⟨t, rfl⟩, ?_⟩, ?_⟩⟩
          · simpa [Tie.norm_inversion] using (one_lt_inv₀ hy0).2 (by simpa using hy)
          · rw [mem_singleton_iff, ht]; exact Tie.inversion_ne_zero hyK.1
          · rw [ht, Tie.inversion_inversion]
        · rintro ⟨hx, hxM⟩
          have hx1 : 1 < ‖x‖ := by simpa using hx
          have hx0 : x ≠ 0 := fun h => by rw [h, norm_zero] at hx1; linarith
          refine ⟨Tie.inversion x, ⟨?_, ?_⟩, Tie.inversion_inversion x⟩
          · simpa [Tie.norm_inversion] using (inv_lt_one_of_one_lt₀ hx1)
          · simp only [K, mem_insert_iff, not_or]
            exact ⟨Tie.inversion_ne_zero hx0, fun ⟨z, hz, he⟩ => hxM (by
              rw [← Tie.inversion_inversion x, ← he, Tie.inversion_inversion]; exact hz.1)⟩
      rw [← himg]
      exact hK.image _ fun y hy => (Tie.contDiffAt_inversion (n := 0)
        (fun h => hy.2 (by simp [K, h]))).continuousAt.continuousWithinAt
    obtain ⟨ψ, hψ, hfix⟩ := AmbientIsotopy.exists_apply_eq_of_isPreconnected hopen hconn
      (a := c) (b := q) ⟨by simp [c], fun ⟨t, ht⟩ => hc t ht⟩ ⟨by simpa using hq, hqM⟩
    refine ⟨c, p, A, L₁, L₂, M', ψ, hAdet, by simp [c], by simp [p], hnorm,
      ⟨P', isPlaneSum_smul hP (by norm_num) hL₁ hL₂ hP', hb', hM'⟩,
      Or.inl ⟨Knot.type_eq_iff.1 t₁, Knot.type_eq_iff.1 t₂⟩,
      hMt.trans (Knot.type_eq_iff.1 (tP.trans ht')), hid, hp', hψ,
      fun x hx => hfix x fun hmem => ?_⟩
    rcases hx with hx | hx
    · simp [hx] at hmem
    · exact hmem.2 hx

end Canon.BridgeSphere

end
