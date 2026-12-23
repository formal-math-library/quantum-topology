import Canon.Other.Proofs.Lemmas.Manifold.AngleNear
import Canon.Other.Proofs.Lemmas.Manifold.SubmersionBoxes
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.Curve
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Band
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.DiscClasses
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.DiscSheet
import Canon.Other.Proofs.Lemmas.Topology.CircleTwoLevel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# A centred angle on the filled sutures

Let a sheet, of a piece less its filled sutures, cross each filled suture twice or not at all and
have a class that vanishes on them. Then the angle of the map, in turns from the value minus one,
is chosen near them in `(-1/2, 3/2)`: a half at the crossings, and at least a half on one arc
between two of them.

## Main results

* `Canon.Sutured.Piece.exists_centredAngle`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff Real

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {P Q : Piece N} {φ : N → ℂ}

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- The angle in turns takes a half-integer exactly where the map is one. -/
private theorem eq_one_iff {u : ℝ} {z : ℂ} (h : (Circle.exp (2 * π * u) : ℂ) = -z) :
    z = 1 ↔ ∃ j : ℤ, u = j + 1 / 2 := by
  refine ⟨fun hz => ?_, fun ⟨j, hj⟩ => ?_⟩
  · rw [hz, ← Complex.exp_pi_mul_I, ← Circle.coe_exp, ← Circle.ext_iff, Circle.exp_eq_exp] at h
    obtain ⟨j, hj⟩ := h
    exact ⟨j, mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)⟩
  · rw [hj, show 2 * π * ((j : ℝ) + 1 / 2) = π + (j : ℝ) * (2 * π) by ring, Circle.exp_add,
      Circle.exp_eq_one.2 ⟨j, rfl⟩, mul_one, Circle.coe_exp, Complex.exp_pi_mul_I] at h
    exact (neg_injective h).symm

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- At a crossing of the sheet with the sutures the angle is transversal to both height and suture
function. -/
private theorem surjective_angle (hh : Q.height = P.height) (hs : Q.sign = P.sign)
    (hφ : Q.IsSheet φ) {L : N → ℝ} (hL : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ L) {W : Set N} (hW : IsOpen W)
    (he : ∀ y ∈ W, (Circle.exp (2 * π * L y) : ℂ) = -φ y) {x : N} (hx : x ∈ P.sutures)
    (hxW : x ∈ W) (hx1 : φ x = 1) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, P.sign y, L y)) x) := by
  obtain ⟨j, hj⟩ := (eq_one_iff (he x hxW)).1 hx1
  have him : (φ x).im = 0 := by simp [hx1]
  have hder : HasFDerivAt (fun t => (j : ℝ) + 1 / 2 + Real.arcsin t / (2 * π))
      (ContinuousLinearMap.toSpanSingleton ℝ (1 / (2 * π))) (φ x).im := by
    rw [him]
    have h := ((Real.hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num)).div_const
      (2 * π)).const_add ((j : ℝ) + 1 / 2)
    simpa using h.hasFDerivAt
  have hsp : Surjective (ContinuousLinearMap.toSpanSingleton ℝ (1 / (2 * π))) := fun t =>
    ⟨t / (1 / (2 * π)), by simp⟩
  refine surjective_mfderiv_postcomp (H := fun y => (P.height y, P.sign y, (φ y).im))
    (Φ := Prod.map id (Prod.map id fun t => (j : ℝ) + 1 / 2 + Real.arcsin t / (2 * π)))
    ((P.isCompactSide.contMDiff.prodMk_space (P.contMDiff_sign.prodMk_space
      (Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff))).mdifferentiableAt (by simp))
    ((hasFDerivAt_id _).prodMap _ ((hasFDerivAt_id _).prodMap _ hder))
    (surjective_id.prodMap (surjective_id.prodMap hsp)) ?_ ?_
  · have hnear : ∀ᶠ y in 𝓝 x, |L y - ((j : ℝ) + 1 / 2)| < 1 / 4 :=
      ((hL.continuous.sub continuous_const).abs.tendsto x).eventually_lt_const
        (show |L x - ((j : ℝ) + 1 / 2)| < 1 / 4 by rw [hj]; simp)
    filter_upwards [hW.mem_nhds hxW, hnear] with y hy hd
    refine Prod.ext rfl (Prod.ext rfl ?_)
    show L y = (j : ℝ) + 1 / 2 + Real.arcsin (φ y).im / (2 * π)
    set d := L y - ((j : ℝ) + 1 / 2) with hd'
    have hval : (φ y).im = Real.sin (2 * π * d) := by
      have h := congrArg Complex.im (he y hy)
      rw [Complex.neg_im, Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
        show 2 * π * L y = 2 * π * d + π + (j : ℤ) * (2 * π) by rw [hd']; ring,
        Real.sin_add_int_mul_two_pi, Real.sin_add_pi] at h
      linarith
    rw [hval, Real.arcsin_sin (by nlinarith [(abs_lt.1 hd).1, Real.pi_pos])
      (by nlinarith [(abs_lt.1 hd).2, Real.pi_pos]), mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
    rw [hd']
    ring
  · have h := hφ.transverse_sutures x (by rw [hh]; exact hx.1) (by rw [hs]; exact hx.2) hx1
    rwa [hh, hs] at h

/-- Near the filled sutures a map of a class that vanishes on them, of a sheet that crosses each
twice or not at all, has its angle in turns from minus one chosen in `(-1/2, 3/2)`. -/
theorem exists_centredAngle (hh : Q.height = P.height) (hs : Q.sign = P.sign)
    (hφ : Q.IsSheet φ) {U : Set N} (hU : IsOpen U) (hsU : P.side ⊆ U) (hn : ∀ x ∈ U, ‖φ x‖ = 1)
    (hl : HasLiftOn (sheetClass φ) P.filled)
    (hpair : ∀ x ∈ P.filled ∩ P.sheet φ, ∃ y, y ≠ x ∧
      connectedComponentIn P.filled x ∩ P.sheet φ = {x, y}) :
    ∃ (L : N → ℝ) (W : Set N), ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ L ∧ IsOpen W ∧ W ⊆ U ∧ P.filled ⊆ W ∧
      (∀ y ∈ W, (Circle.exp (2 * π * L y) : ℂ) = -φ y) ∧
      (∀ p ∈ P.filled, L p ∈ Ioo (-(1 / 2) : ℝ) (3 / 2)) ∧
      (∀ p ∈ P.filled, L p = 1 / 2 ↔ p ∈ P.sheet φ) ∧
      (∀ p ∈ P.filled, 1 / 2 ≤ L p →
        (connectedComponentIn P.filled p ∩ P.sheet φ).Nonempty) ∧
      (∀ p ∈ P.filled ∩ P.sheet φ,
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, P.sign y, L y)) p)) ∧
      ∀ p ∈ P.filled, ∀ q, q ≠ p → connectedComponentIn P.filled p ∩ P.sheet φ = {p, q} →
        ∃ γ : ℝ → N, Continuous γ ∧ InjOn γ (Icc 0 1) ∧ γ 0 = p ∧ γ 1 = q ∧
          γ '' Icc 0 1 = {z ∈ connectedComponentIn P.filled p | 1 / 2 ≤ L z} := by
  classical
  have hfc : IsClosed P.filled := P.isClosed_filled
  have hKc : IsCompact P.filled := P.isCompact_sutures.of_isClosed_subset hfc P.filled_subset
  have hfs : P.filled ⊆ P.side := fun x hx => (P.filled_subset hx).1.ge
  -- a smooth angle near the filled sutures
  obtain ⟨θ₀, hθ₀, hθ₀e⟩ := hl
  obtain ⟨θ₁, W₁, hW₁, hW₁U, hfW₁, hθ₁, -, hθ₁e⟩ :=
    exists_contMDiff_angle_near (φ := fun y => -φ y) (θ₀ := fun y => θ₀ y + π) hφ.contMDiff.neg
      hU hKc (hfs.trans hsU) (fun x hx => by rw [norm_neg]; exact hn x hx)
      (hθ₀.add continuousOn_const) fun x hx => by
        rw [Circle.exp_add, Circle.coe_mul, hθ₀e x hx, coe_sheetClass (hn x (hsU (hfs hx))),
          Circle.coe_exp π, Complex.exp_pi_mul_I, mul_neg_one]
  set L₁ : N → ℝ := fun y => θ₁ y / (2 * π)
  have hL₁ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ L₁ :=
    (contDiff_id.div_const (2 * π)).contMDiff.comp hθ₁
  have hL₁e : ∀ y ∈ W₁, (Circle.exp (2 * π * L₁ y) : ℂ) = -φ y := fun y hy => by
    rw [show 2 * π * L₁ y = θ₁ y from mul_div_cancel₀ _ Real.two_pi_pos.ne']
    exact hθ₁e y hy
  -- on each filled suture the half-integers are taken only at crossings, and never as extremes
  have hcirc : ∀ x ∈ P.filled, Nonempty (connectedComponentIn P.filled x ≃ₜ Circle) :=
    fun x hx => by
    rw [connectedComponentIn_filled hx]
    exact P.nonempty_homeomorph_circle_of_mem_sutures (P.filled_subset hx)
  have hsheet : ∀ {L : N → ℝ} {W : Set N}, (∀ y ∈ W, (Circle.exp (2 * π * L y) : ℂ) = -φ y) →
      P.filled ⊆ W → ∀ x ∈ P.filled, (x ∈ P.sheet φ ↔ ∃ j : ℤ, L x = j + 1 / 2) :=
    fun he hfW x hx => ⟨fun h => (eq_one_iff (he x (hfW hx))).1 h.2,
      fun h => ⟨hfs hx, (eq_one_iff (he x (hfW hx))).2 h⟩⟩
  have hext : ∀ {L : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ L → ∀ {W : Set N}, IsOpen W →
      (∀ y ∈ W, (Circle.exp (2 * π * L y) : ℂ) = -φ y) → P.filled ⊆ W →
      ∀ x ∈ P.filled ∩ P.sheet φ, ∀ C : Set N, connectedComponentIn P.filled x = C →
        ∀ hx : x ∈ C, ¬ IsLocalMin (fun z : C => L z) ⟨x, hx⟩ ∧
          ¬ IsLocalMax (fun z : C => L z) ⟨x, hx⟩ := by
    intro L hL W hW he hfW x hx C hCx hxC
    subst hCx
    have hxs : x ∈ P.sutures := P.filled_subset hx.1
    obtain ⟨O, hO, hxO, hOc⟩ := P.isCurve_sutures.exists_nhds_subset_component hxs
    have hs' := surjective_angle hh hs hφ hL hW he hxs (hfW hx.1) hx.2.2
    have key : ∀ C : Set ℝ, Convex ℝ C → L x ∈ closure C →
        ∀ T ∈ 𝓝 (⟨x, hxC⟩ : connectedComponentIn P.filled x), ∃ z ∈ T, L z.1 ∈ C := by
      intro C hC hxC' T hT
      obtain ⟨T', hT', hTT⟩ := (mem_nhds_subtype _ _ _).1 hT
      obtain ⟨B, -, hxB, hBU, -, -, hbox⟩ := exists_submersion_box
        (P.isCompactSide.contMDiff.prodMk_space (P.contMDiff_sign.prodMk_space hL)) hs'
        (inter_mem hT' (hO.mem_nhds hxO))
      obtain ⟨y, hy, hy0, hy0', hyC⟩ := closure_nonempty_iff.1 ⟨x, (hbox _
        ((convex_singleton (0 : ℝ)).prod ((convex_singleton (0 : ℝ)).prod hC))).2 x hxB (by
          rw [closure_prod_eq, closure_prod_eq, closure_singleton]
          exact ⟨hxs.1, hxs.2, hxC'⟩)⟩
      have hyc : y ∈ connectedComponentIn P.filled x := by
        rw [connectedComponentIn_filled hx.1]
        exact hOc ⟨⟨hy0, hy0'⟩, (hBU hy).2⟩
      exact ⟨⟨y, hyc⟩, hTT (hBU hy).1, hyC⟩
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨z, hz, hlt⟩ := key (Iio (L x)) (convex_Iio _)
        (by rw [closure_Iio]; exact mem_Iic.2 le_rfl) _ h
      exact (show L x ≤ L z.1 from hz).not_gt hlt
    · obtain ⟨z, hz, hlt⟩ := key (Ioi (L x)) (convex_Ioi _)
        (by rw [closure_Ioi]; exact mem_Ici.2 le_rfl) _ h
      exact (show L z.1 ≤ L x from hz).not_gt hlt
  -- on each of them the range is moved into the interval
  have hint : ∀ C : Set N, ∃ m : ℤ, ∀ x ∈ P.filled, connectedComponentIn P.filled x = C →
      L₁ x - m ∈ Ioo (-(1 / 2) : ℝ) (3 / 2) ∧
        (1 / 2 ≤ L₁ x - m → (C ∩ P.sheet φ).Nonempty) := by
    intro C
    by_cases hC : ∃ x ∈ P.filled, connectedComponentIn P.filled x = C
    swap
    · exact ⟨0, fun x hx h => absurd ⟨x, hx, h⟩ hC⟩
    obtain ⟨x₀, hx₀, rfl⟩ := hC
    set C := connectedComponentIn P.filled x₀
    have hCf : C ⊆ P.filled := connectedComponentIn_subset _ _
    have hcomp : ∀ z ∈ C, connectedComponentIn P.filled z = C := fun z hz =>
      (connectedComponentIn_eq hz).symm
    obtain ⟨p, q, hpq⟩ : ∃ p q : C, ∀ z : C, (z : N) ∈ P.sheet φ → z = p ∨ z = q := by
      by_cases h : ∃ z : C, (z : N) ∈ P.sheet φ
      · obtain ⟨p, hp⟩ := h
        obtain ⟨y, -, hy⟩ := hpair p ⟨hCf p.2, hp⟩
        rw [hcomp p p.2] at hy
        refine ⟨p, ⟨y, (hy.ge (Or.inr rfl)).1⟩, fun z hz => ?_⟩
        rcases hy.le ⟨z.2, hz⟩ with h | h
        exacts [.inl (Subtype.ext h), .inr (Subtype.ext h)]
      · exact ⟨⟨x₀, mem_connectedComponentIn hx₀⟩, ⟨x₀, mem_connectedComponentIn hx₀⟩,
          fun z hz => absurd ⟨z, hz⟩ h⟩
    obtain ⟨m, hm, hm'⟩ := exists_int_forall_mem_Ioo (f := fun z : C => L₁ z) (p := p) (q := q)
      (hcirc x₀ hx₀) (hL₁.continuous.comp continuous_subtype_val) fun z j hz => by
        have hzs : (z : N) ∈ P.sheet φ := (hsheet hL₁e hfW₁ z (hCf z.2)).2 ⟨j, hz⟩
        refine ⟨hpq z hzs, ?_⟩
        exact hext hL₁ hW₁ hL₁e hfW₁ z ⟨hCf z.2, hzs⟩ C (hcomp z z.2) z.2
    refine ⟨m, fun x hx hxC => ?_⟩
    have hxm := mem_connectedComponentIn hx
    rw [hxC] at hxm
    refine ⟨⟨by linarith [(hm ⟨x, hxm⟩).1], by linarith [(hm ⟨x, hxm⟩).2]⟩, fun hge => ?_⟩
    by_contra hne
    have h := hm' (fun z hz => hne ⟨z, z.2, (hsheet hL₁e hfW₁ z (hCf z.2)).2 ⟨m, hz⟩⟩) ⟨x, hxm⟩
    linarith
  choose m hm using hint
  have hθ₂ : ContinuousOn (fun y => 2 * π * (L₁ y - m (connectedComponentIn P.filled y)))
      P.filled := by
    refine continuousOn_const.mul (hL₁.continuous.continuousOn.sub fun x hx => ?_)
    obtain ⟨O, hO, hxO, hOc⟩ :=
      P.isCurve_sutures.exists_nhds_subset_component (P.filled_subset hx)
    refine continuousWithinAt_const.congr_of_eventuallyEq ?_ rfl
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hxO), self_mem_nhdsWithin] with y hy hyf
    have hy' : y ∈ connectedComponentIn P.filled x := by
      rw [connectedComponentIn_filled hx]
      exact hOc ⟨P.filled_subset hyf, hy⟩
    rw [connectedComponentIn_eq hy']
  obtain ⟨θ, W, hW, hWW₁, hfW, hθ, hθeq, hθe⟩ :=
    exists_contMDiff_angle_near hφ.contMDiff.neg hW₁ hKc hfW₁
      (fun x hx => (norm_neg _).trans (hn x (hW₁U hx))) hθ₂ fun x hx => by
        have h1 : Circle.exp (2 * π * m (connectedComponentIn P.filled x)) = 1 :=
          Circle.exp_eq_one.2 ⟨m (connectedComponentIn P.filled x), by ring⟩
        rw [mul_sub, Circle.exp_sub, h1, div_one]
        exact hL₁e x (hfW₁ hx)
  set L : N → ℝ := fun y => θ y / (2 * π)
  have hL : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ L := (contDiff_id.div_const (2 * π)).contMDiff.comp hθ
  have hLe : ∀ y ∈ W, (Circle.exp (2 * π * L y) : ℂ) = -φ y := fun y hy => by
    rw [show 2 * π * L y = θ y from mul_div_cancel₀ _ Real.two_pi_pos.ne']
    exact hθe y hy
  have hLm : ∀ p ∈ P.filled, L p = L₁ p - m (connectedComponentIn P.filled p) := fun p hp => by
    show θ p / (2 * π) = _
    rw [hθeq hp, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
  have hrange : ∀ p ∈ P.filled, L p ∈ Ioo (-(1 / 2) : ℝ) (3 / 2) := fun p hp =>
    hLm p hp ▸ (hm _ p hp rfl).1
  have hhalf : ∀ p ∈ P.filled, L p = 1 / 2 ↔ p ∈ P.sheet φ := fun p hp => by
    rw [hsheet hLe hfW p hp]
    refine ⟨fun h => ⟨0, by simpa using h⟩, fun ⟨j, hj⟩ => ?_⟩
    obtain ⟨h1, h2⟩ := hrange p hp
    rw [hj] at h1 h2
    have h3 : -1 < j := by exact_mod_cast (show (-1 : ℝ) < j by linarith)
    have h4 : j < 1 := by exact_mod_cast (show (j : ℝ) < 1 by linarith)
    obtain rfl : j = 0 := by omega
    simpa using hj
  refine ⟨L, W, hL, hW, hWW₁.trans hW₁U, hfW, hLe, hrange, hhalf,
    fun p hp h => (hm _ p hp rfl).2 (hLm p hp ▸ h),
    fun p hp => surjective_angle hh hs hφ hL hW hLe (P.filled_subset hp.1) (hfW hp.1) hp.2.2,
    fun p hp q hqp hC => ?_⟩
  set C := connectedComponentIn P.filled p with hCdef
  have hCf : C ⊆ P.filled := connectedComponentIn_subset _ _
  have hps : p ∈ P.sheet φ := (hC.ge (Or.inl rfl)).2
  have hqC : q ∈ C := (hC.ge (Or.inr rfl)).1
  obtain ⟨hmin, hmax⟩ := hext hL hW hLe hfW p ⟨hp, hps⟩ C rfl (mem_connectedComponentIn hp)
  obtain ⟨γ, hγ, hγi, h0, h1, him⟩ := exists_arc_of_two_level
    (f := fun z : C => L z) (p := ⟨p, mem_connectedComponentIn hp⟩) (q := ⟨q, hqC⟩)
    (hcirc p hp) (hL.continuous.comp continuous_subtype_val)
    (fun h => hqp (congrArg Subtype.val h).symm) (v := 1 / 2) (fun z => by
      rw [hhalf z (hCf z.2), show (z : N) ∈ P.sheet φ ↔ (z : N) ∈ C ∩ P.sheet φ from
        ⟨fun h => ⟨z.2, h⟩, And.right⟩, hC, Subtype.ext_iff, Subtype.ext_iff]
      rfl) hmin hmax
  refine ⟨fun t => γ t, continuous_subtype_val.comp hγ,
    fun s hs t ht h => hγi hs ht (Subtype.ext h), congrArg Subtype.val h0,
    congrArg Subtype.val h1, ?_⟩
  rw [← image_image Subtype.val γ, him]
  ext z
  exact ⟨fun ⟨w, hw, h⟩ => h ▸ ⟨w.2, hw⟩, fun ⟨hz, h⟩ => ⟨⟨z, hz⟩, h, rfl⟩⟩

end Canon.Sutured.Piece

end
