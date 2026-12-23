/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.BadArc.FanArc
import Canon.Lemmas.Skein.Closure.EndNumbering
import Canon.Lemmas.Skein.MullerBasisProof.Corners.CuspChart
import Canon.Lemmas.Skein.MullerBasisProof.Corners.FanPath
import Canon.Lemmas.Skein.TwoPunctures
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# A corner curve goes around the fan of its cusp

The standard curve of a topological corner chart of a glued space of ideal triangles shrinks
towards the puncture, its ends sliding along the boundary, until it lies in the half-disc of one
cusp, and there it is moved to a half-circle around the cusp.  So, run in one direction or in
the other, it is homotopic with fixed ends to a path around the fan of this cusp.

## Main statements

* `Surface.IdealRealization.exists_fanPath_of_isCornerChart`: the path around the fan.
-/

open scoped Manifold ContDiff Topology
open Set Skein Skein.PuncturedHalfPlane

noncomputable section

namespace Surface.IdealRealization

universe u v

/-- A point of an open part of a surface is on its boundary when it is on that of the surface. -/
theorem mem_boundary_opens_iff {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {V : TopologicalSpace.Opens S} (z : V) :
    z ∈ (𝓡∂ 2).boundary V ↔ (z : S) ∈ (𝓡∂ 2).boundary S := by
  rw [← IsLocalDiffeomorph.preimage_boundary (I := 𝓡∂ 2) (I' := 𝓡∂ 2) (n := ∞) (by simp)
    (Manifold.isLocalDiffeomorph_subtype_val V)]
  rfl

open scoped unitInterval

/-- Three sides of a continuous square give a path homotopic to the fourth. -/
theorem homotopic_of_square {X : Type*} [TopologicalSpace X] (G : C(ℝ × ℝ, X)) {a b c d : X}
    (p : Path a b) (l : Path a c) (q : Path c d) (r : Path d b)
    (hp : ∀ t : I, p t = G (0, t)) (hl : ∀ t : I, l t = G (t, 0)) (hq : ∀ t : I, q t = G (1, t))
    (hr : ∀ t : I, r t = G (1 - t, 1)) : p.Homotopic (l.trans (q.trans r)) := by
  let P : Path ((0, 0) : ℝ × ℝ) (0, 1) := ⟨⟨fun t : I => (0, (t : ℝ)), by fun_prop⟩, by simp,
    by simp⟩
  let L : Path ((0, 0) : ℝ × ℝ) (1, 0) := ⟨⟨fun t : I => ((t : ℝ), 0), by fun_prop⟩, by simp,
    by simp⟩
  let Q : Path ((1, 0) : ℝ × ℝ) (1, 1) := ⟨⟨fun t : I => (1, (t : ℝ)), by fun_prop⟩, by simp,
    by simp⟩
  let R : Path ((1, 1) : ℝ × ℝ) (0, 1) := ⟨⟨fun t : I => (1 - (t : ℝ), 1), by fun_prop⟩,
    by simp, by simp⟩
  obtain rfl : a = G (0, 0) := by rw [← p.source, hp, Icc.coe_zero]
  obtain rfl : b = G (0, 1) := by rw [← p.target, hp, Icc.coe_one]
  obtain rfl : c = G (1, 0) := by rw [← q.source, hq, Icc.coe_zero]
  obtain rfl : d = G (1, 1) := by rw [← q.target, hq, Icc.coe_one]
  have h := (SimplyConnectedSpace.paths_homotopic P (L.trans (Q.trans R))).map G
  rw [show p = P.map G.continuous from Path.ext (funext hp)]
  rw [show l = L.map G.continuous from Path.ext (funext hl),
    show q = Q.map G.continuous from Path.ext (funext hq),
    show r = R.map G.continuous from Path.ext (funext hr), ← Path.map_trans, ← Path.map_trans]
  exact h

variable {F : Type u} {E : Type v} {side : F → Fin 3 → E}

/-- A path that only depends on the values on the unit interval goes around a fan. -/
theorem IsFanPath.congr {n : ℕ} {a : ℕ → F} {k : ℕ → Fin 3} {γ γ' : ℝ → IdealRealization side}
    (h : IsFanPath side n a k γ) (he : EqOn γ' γ (Icc 0 1)) : IsFanPath side n a k γ' := by
  obtain ⟨t, x, hx, hlt, h0, h1⟩ := h
  exact ⟨t, x, ⟨hx.start, hx.finish, hx.le, hx.continuousOn, fun i hi s hs' =>
    (he ⟨(hx.time_mem (i := i) (by omega)).1.trans hs'.1,
      hs'.2.trans (hx.time_mem (i := i + 1) (by omega)).2⟩).trans (hx.eq_mk i hi s hs'),
    hx.not_isBoundarySide, hx.face_eq, hx.exit_eq, hx.enter_eq⟩, hlt, h0, h1⟩

variable [Finite F] [Nonempty F] [hs : Fact (SideLeTwo side)]

omit [Nonempty F] in
/-- A path in one boundary side has a continuous lift to the side of its triangle. -/
theorem exists_lift_sideSet (hsurj : ∀ e : E, ∃ f k, side f k = e) {f : F} {k : Fin 3}
    (hb : IsBoundarySide side f k) {z₀ z₁ : IdealRealization side} (q : Path z₀ z₁)
    (hq : ∀ t, q t ∈ ClosurePattern.sideSet ⟨(f, k), hb⟩) :
    ∃ w : ℝ → idealTriangle, ContinuousOn w (Icc 0 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, (w s : Fin 3 → ℝ) (k + 2) = 0) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, q.extend s = mk side f (w s) := by
  have hclosed : IsClosed {x : idealTriangle | (x : Fin 3 → ℝ) (k + 2) = 0} :=
    isClosed_eq ((continuous_apply _).comp continuous_subtype_val) continuous_const
  set e : {x : idealTriangle // (x : Fin 3 → ℝ) (k + 2) = 0} → IdealRealization side :=
    fun x => mk side f x.1 with he
  have hemb : Topology.IsClosedEmbedding e := by
    refine .of_continuous_injective_isClosedMap ((continuous_mk side f).comp continuous_subtype_val)
      (fun x y h => Subtype.ext (eq_of_mk_eq_mk_of_isBoundarySide hs.out x.2 hb h).2.symm) ?_
    exact (((IdealTriangulation.ofSide side hsurj hs.out).isClosedMap_faceMap f).comp
      hclosed.isClosedEmbedding_subtypeVal.isClosedMap)
  have hrange : ∀ s, q.extend s ∈ range e := by
    intro s
    obtain ⟨x, hx, hxe⟩ := hq (projIcc 0 1 zero_le_one s)
    exact ⟨⟨x, hx⟩, hxe⟩
  let φ := hemb.toIsEmbedding.toHomeomorph
  refine ⟨fun s => (φ.symm ⟨q.extend s, hrange s⟩).1, ?_, fun s _ => (φ.symm _).2, fun s _ => ?_⟩
  · exact (continuous_subtype_val.comp
      (φ.symm.continuous.comp (q.continuous_extend.subtype_mk hrange))).continuousOn
  · exact (congrArg Subtype.val (φ.apply_symm_apply ⟨q.extend s, hrange s⟩)).symm

/-- The scaling of the half-plane by a factor, used as a free homotopy. -/
def halfPlaneScale (r : ℝ) (x : EuclideanHalfSpace 2) : EuclideanHalfSpace 2 :=
  pt (max r 0 * x.1 0) (r * x.1 1) (mul_nonneg (le_max_right _ _) x.2)

/-- **A corner curve goes around the fan of its cusp.**  For a topological corner chart `ψ`
there is a cusp on the boundary, to whose centre the chart tends at the origin, such that, with
its fan, the standard curve of `ψ`, run in one
of the two directions, is homotopic with fixed ends to a path around the fan. -/
theorem exists_fanPath_of_isCornerChart (hsurj : ∀ e : E, ∃ f k, side f k = e)
    {ψ : EuclideanHalfSpace 2 → IdealRealization side} (hψ : IsCornerChart (𝓡∂ 2) ψ) :
    ∃ (f : F) (i : Fin 3) (n : ℕ) (a : ℕ → F) (k : ℕ → Fin 3) (τ : ℝ → ℝ),
      CuspCycle.IsMixed (doublePerm hs.out) mirrorCorner (leftCorners F) (Sum.inl f, i) ∧
      (∀ ρ : ℝ, 0 < ρ → ∃ δ : ℝ, 0 < δ ∧ ∀ x : EuclideanHalfSpace 2,
        x ≠ 0 → x.1 0 < δ → |x.1 1| < δ →
          ‖bCuspMapC hs.out (ψ x) - bCuspCentre hs.out (Sum.inl f, i)‖ < ρ) ∧
      IsBoundaryFan hs.out (Sum.inl f, i) n a k ∧ (τ = id ∨ τ = fun t => 1 - t) ∧
      ∀ {z₀ z₁ : IdealRealization side} (p : Path z₀ z₁),
        (∀ t : I, p t = ψ (arch (fun t => 2 * t - 1) (τ t))) →
          ∃ q : Path z₀ z₁, IsFanPath side n a k q.extend ∧ p.Homotopic q := by
  obtain ⟨f, i, ε, hm, hε, hdeep⟩ := exists_cusp_of_isCornerChart hψ
  obtain ⟨δ, hδ, -, hnear⟩ := hdeep (1 / 4) (by norm_num)
  obtain ⟨n, a, k, hfan⟩ := exists_isBoundaryFan hs.out hm
  obtain ⟨V, par, pl, hV, hpc, hΦ⟩ := exists_isPlaneCoordinates_cusp hm
  set C := bCuspCentre hs.out (Sum.inl f, i) with hC
  have hCre : C.re = 0 := re_bCuspCentre_of_isMixed hs.out hm
  set τ : ℝ → ℝ := if ε = 1 then id else fun t => 1 - t with hτ
  have hτ' : τ = id ∨ τ = fun t => 1 - t := by
    simp only [hτ]
    split_ifs <;> simp
  have hτc : Continuous τ := by
    rcases hτ' with e | e <;> rw [e] <;> fun_prop
  have hτ01 : ∀ t ∈ Icc (0 : ℝ) 1, τ t ∈ Icc (0 : ℝ) 1 := by
    intro t ht
    rcases hτ' with e | e <;> rw [e]
    · exact ht
    · exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨f, i, n, a, k, τ, hm, fun ρ hρ => ?_, hfan, hτ', fun {z₀ z₁} p hp => ?_⟩
  · obtain ⟨δ', hδ', -, h'⟩ := hdeep ρ hρ
    exact ⟨δ', hδ', fun x hx h0 h1 => (h' x hx h0 h1).2.1⟩
  set W : ℝ → EuclideanHalfSpace 2 :=
    fun t => arch (fun t => 2 * t - 1) (τ (projIcc 0 1 zero_le_one t)) with hW
  have hW0 : ∀ t, (W t).1 0 = 0 ↔
      (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) = 0 ∨ (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) = 1 := by
    intro t
    generalize hs' : projIcc (0 : ℝ) 1 zero_le_one t = s
    simp only [hW, hs', arch_val_zero]
    have h01 := hτ01 _ s.2
    rw [max_eq_left (mul_nonneg h01.1 (by linarith [h01.2])), mul_eq_zero, sub_eq_zero]
    rcases hτ' with e | e <;> simp only [e, id]
    · exact or_congr Iff.rfl eq_comm
    · constructor <;> rintro (h | h) <;> [right; left; right; left] <;> linarith
  have hWc : Continuous W := by
    refine Continuous.comp (g := arch fun t : ℝ => 2 * t - 1) ?_
      (hτc.comp (continuous_subtype_val.comp continuous_projIcc))
    exact ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => by
      fin_cases j <;> simp <;> fun_prop)).subtype_mk _
  -- the shrinking of the curve
  set c : ℝ := min (δ / 4) 1 with hc
  have hcp : 0 < c := lt_min (by positivity) one_pos
  set R : ℝ → ℝ := fun u => 1 - (1 - c) * projIcc (0 : ℝ) 1 zero_le_one u with hR
  have hRpos : ∀ u, 0 < R u := fun u => by
    have := (projIcc (0 : ℝ) 1 zero_le_one u).2
    simp only [hR]
    nlinarith [min_le_right (δ / 4) 1, this.1, this.2, hcp]
  set Ψ : ℝ × ℝ → EuclideanHalfSpace 2 := fun p => halfPlaneScale (R p.1) (W p.2) with hΨ
  have hΨne : ∀ p, Ψ p ≠ 0 := by
    intro p
    have hne : W p.2 ≠ 0 := arch_ne_zero _
    rcases val_ne_zero_of_ne hne with h | h
    · refine ne_zero_of_val (Or.inl ?_)
      simp only [hΨ, halfPlaneScale, pt_val_zero, max_eq_left (hRpos p.1).le]
      exact mul_ne_zero (hRpos p.1).ne' h
    · refine ne_zero_of_val (Or.inr ?_)
      simp only [hΨ, halfPlaneScale, pt_val_one]
      exact mul_ne_zero (hRpos p.1).ne' h
  have hΨ0 : ∀ p, (Ψ p).1 0 = R p.1 * (W p.2).1 0 := fun p => by
    simp only [hΨ, halfPlaneScale, pt_val_zero, max_eq_left (hRpos p.1).le]
  have hΨ1 : ∀ p, (Ψ p).1 1 = R p.1 * (W p.2).1 1 := fun p => by
    simp only [hΨ, halfPlaneScale, pt_val_one]
  have hΨc : Continuous Ψ := by
    have h0 : Continuous fun x : EuclideanHalfSpace 2 => x.1 0 :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val
    refine TwoPunctures.continuous_pt (f := fun p : ℝ × ℝ => max (R p.1) 0 * (W p.2).1 0)
      (g := fun p : ℝ × ℝ => R p.1 * (W p.2).1 1) ?_ ?_
      fun p => mul_nonneg (le_max_right _ _) (W p.2).2
    · simp only [hR]
      fun_prop
    · simp only [hR]
      exact Continuous.mul (by fun_prop) (continuous_val_one.comp (hWc.comp continuous_snd))
  let G₁ : C(ℝ × ℝ, IdealRealization side) :=
    ⟨fun p => ψ (Ψ p), hψ.1.comp_continuous hΨc fun p => hΨne p⟩
  -- at the depth `c` the curve is in the half-disc of the cusp
  have hR1 : R 1 = c := by simp [hR]
  have hsmall : ∀ t, (Ψ (1, t)).1 0 < δ ∧ |(Ψ (1, t)).1 1| < δ := by
    intro t
    rw [hΨ0, hΨ1, hR1]
    have h01 := hτ01 _ (projIcc (0 : ℝ) 1 zero_le_one t).2
    simp only [hW, arch_val_zero, arch_val_one, abs_mul, abs_of_pos hcp]
    set s := τ (projIcc (0 : ℝ) 1 zero_le_one t)
    have hcδ : c ≤ δ / 4 := min_le_left _ _
    constructor
    · rw [max_eq_left (mul_nonneg h01.1 (by linarith [h01.2]))]
      nlinarith [h01.1, h01.2, sq_nonneg (s - 1 / 2)]
    · have : |2 * s - 1| ≤ 1 := abs_le.2 ⟨by linarith [h01.1], by linarith [h01.2]⟩
      nlinarith [abs_nonneg (2 * s - 1)]
  have hmemV : ∀ t, ψ (Ψ (1, t)) ∈ V := fun t =>
    (hV _).2 ⟨(hnear _ (hΨne _) (hsmall t).1 (hsmall t).2).1,
      (hnear _ (hΨne _) (hsmall t).1 (hsmall t).2).2.1⟩
  set P₀ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => pl ⟨_, hmemV t⟩ with hP₀
  have hP₀c : Continuous P₀ := hpc.contMDiff_pl.continuous.comp
    ((hψ.1.comp_continuous (hΨc.comp (Continuous.prodMk_right 1)) fun t => hΨne _).subtype_mk hmemV)
  -- the signs of the ends
  have hsign : ∀ t ∈ ({0, 1} : Set ℝ), P₀ t 0 = 0 ∧ 0 < (2 * t - 1) * P₀ t 1 := by
    intro t ht
    have hts : (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) = t ∧ (t = 0 ∨ t = 1) := by
      rcases ht with rfl | rfl <;> simp
    have hx0 : (Ψ (1, t)).1 0 = 0 := by
      rw [hΨ0, (hW0 t).2 (by rw [hts.1]; exact hts.2), mul_zero]
    obtain ⟨hdom, -, hrsign⟩ := hnear _ (hΨne _) (hsmall t).1 (hsmall t).2
    have hpos := hrsign hx0
    have hre : (bCuspMapC hs.out (ψ (Ψ (1, t)))).re = 0 :=
      re_bCuspMapC_eq_zero hdom ((hψ.2.2 _ (hΨne _)).2 hx0)
    have e := hΦ ⟨_, hmemV t⟩
    have e1 := congrArg Complex.re e
    have e2 := congrArg Complex.im e
    rw [Complex.add_re, hCre, zero_add, hre] at e1
    rw [Complex.add_im] at e2
    refine ⟨e1.symm, ?_⟩
    simp only at e2
    rw [hΨ1, hR1] at hpos
    simp only [hW, arch_val_one, hts.1] at hpos
    rw [e2, add_sub_cancel_left] at hpos
    have hετ : ε * (2 * τ t - 1) = 2 * t - 1 := by
      rcases hε with rfl | rfl
      · simp [hτ]
      · simp only [hτ, show ¬ ((-1 : ℝ) = 1) by norm_num, if_false]
        ring
    have : 0 < c * ((2 * t - 1) * P₀ t 1) := by
      rw [← hετ]
      simp only [hP₀]
      linear_combination hpos
    exact pos_of_mul_pos_right this hcp.le
  -- the half-circle and the straight homotopy to it
  set H : ℝ → EuclideanSpace ℝ (Fin 2) := fun t =>
    !₂[1 / 8 * Real.sin (Real.pi * t), -(1 / 8 * Real.cos (Real.pi * t))] with hH
  set J : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p =>
    (1 - (projIcc (0 : ℝ) 1 zero_le_one p.1 : ℝ)) • P₀ (projIcc (0 : ℝ) 1 zero_le_one p.2) +
      (projIcc (0 : ℝ) 1 zero_le_one p.1 : ℝ) • H (projIcc (0 : ℝ) 1 zero_le_one p.2) with hJ
  have hJD : ∀ p, J p ∈ {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ x ≠ 0 ∧ ‖x‖ < 1 / 4} := by
    intro p
    have hu := (projIcc (0 : ℝ) 1 zero_le_one p.1).2
    have ht := (projIcc (0 : ℝ) 1 zero_le_one p.2).2
    set u : ℝ := (projIcc (0 : ℝ) 1 zero_le_one p.1 : ℝ) with hu'
    set t : ℝ := (projIcc (0 : ℝ) 1 zero_le_one p.2 : ℝ) with ht'
    have hPD := hpc.pl_mem ⟨_, hmemV t⟩
    have hHD := DiscArc.halfCircle_mem_halfDisc (ρ := 1 / 8) (by norm_num) (by norm_num) ht
    refine ⟨?_, fun h0 => ?_, ?_⟩
    · simp only [hJ, ← hu', ← ht', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg (by linarith [hu.2]) hPD.1) (mul_nonneg hu.1 hHD.1)
    · have c0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h0
      have c1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h0
      simp only [hJ, hH, ← hu', ← ht', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at c0 c1
      have hP0 : 0 ≤ P₀ t 0 := hPD.1
      by_cases hti : t = 0 ∨ t = 1
      · obtain ⟨-, hpos⟩ := hsign t (by simpa using hti)
        have hsum : 0 < (1 - u) * ((2 * t - 1) * P₀ t 1) + u * (1 / 8) := by
          rcases hu.1.eq_or_lt with e | e
          · rw [← e]
            linarith
          · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hu.2]) hpos.le) (by linarith)
        rcases hti with e | e <;> rw [e] at c1 hsum <;> norm_num at c1 hsum <;> linarith
      · push Not at hti
        have hsin : 0 < Real.sin (Real.pi * t) := Real.sin_pos_of_pos_of_lt_pi
          (mul_pos Real.pi_pos (lt_of_le_of_ne ht.1 hti.1.symm))
          (by nlinarith [Real.pi_pos, lt_of_le_of_ne ht.2 hti.2])
        have hint : 0 < P₀ t 0 := by
          by_contra hle
          have hbd : (⟨_, hmemV t⟩ : V) ∈ (𝓡∂ 2).boundary V :=
            (hpc.mem_boundary_iff _).2 fun h => hle h.1
          rw [mem_boundary_opens_iff] at hbd
          have h1 := (hψ.2.2 _ (hΨne (1, t))).1 hbd
          rw [hΨ0, hR1, mul_eq_zero, hW0, projIcc_of_mem _ ht] at h1
          rcases h1 with h | h | h
          · exact hcp.ne' h
          · exact hti.1 h
          · exact hti.2 h
        rcases hu.2.eq_or_lt with e | e
        · rw [e] at c0
          linarith
        · nlinarith [mul_pos (sub_pos.2 e) hint, mul_nonneg hu.1 hsin.le]
    · refine mem_ball_zero_iff.1 ((convex_ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4))
        (mem_ball_zero_iff.2 hPD.2.2) (mem_ball_zero_iff.2 hHD.2.2) (by linarith [hu.2]) hu.1
        (by ring))
  have hJc : Continuous J := by
    have hHc : Continuous H := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
      fin_cases j <;> simp <;> fun_prop
    simp only [hJ]
    have hu : Continuous fun p : ℝ × ℝ =>
        ((projIcc (0 : ℝ) 1 zero_le_one p.1 : Icc (0 : ℝ) 1) : ℝ) :=
      continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)
    have ht : Continuous fun p : ℝ × ℝ =>
        ((projIcc (0 : ℝ) 1 zero_le_one p.2 : Icc (0 : ℝ) 1) : ℝ) :=
      continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd)
    exact ((continuous_const.sub hu).smul (hP₀c.comp ht)).add (hu.smul (hHc.comp ht))
  let G₂ : C(ℝ × ℝ, IdealRealization side) :=
    ⟨fun p => (par (J p) : IdealRealization side), continuous_subtype_val.comp
      (hpc.contMDiffOn_par.continuousOn.comp_continuous hJc hJD)⟩
  have hbd₂ : ∀ u, ∀ t ∈ ({0, 1} : Set ℝ),
      G₂ (u, t) ∈ (𝓡∂ 2).boundary (IdealRealization side) := by
    intro u t ht
    have h0 : J (u, t) 0 = 0 := by
      have hts : (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) = t := by rcases ht with rfl | rfl <;> simp
      simp only [hJ, hts, PiLp.add_apply, PiLp.smul_apply, (hsign t ht).1, smul_eq_mul, mul_zero,
        zero_add]
      rcases ht with rfl | rfl <;> simp [hH]
    have hb : (par (J (u, t))) ∈ (𝓡∂ 2).boundary V := by
      refine (hpc.mem_boundary_iff _).2 fun h => ?_
      rw [hpc.pl_par _ (hJD _)] at h
      exact h.1.ne' h0
    rwa [mem_boundary_opens_iff] at hb
  have hbd₁ : ∀ u, ∀ t ∈ ({0, 1} : Set ℝ),
      G₁ (u, t) ∈ (𝓡∂ 2).boundary (IdealRealization side) := by
    intro u t ht
    refine (hψ.2.2 _ (hΨne _)).2 ?_
    rw [hΨ0, (hW0 t).2 (by rcases ht with rfl | rfl <;> simp), mul_zero]
  have hjoin : ∀ t ∈ Icc (0 : ℝ) 1, G₁ (1, t) = G₂ (0, t) := by
    intro t ht
    show ψ (Ψ (1, t)) = (par (J (0, t)) : IdealRealization side)
    simp only [hJ, projIcc_left, sub_zero, one_smul, zero_smul, add_zero,
      projIcc_of_mem _ ht, hP₀, hpc.par_pl]
  -- the paths of the sides of the two squares
  let mkPath : ∀ (G : C(ℝ × ℝ, IdealRealization side)) (g : ℝ → ℝ × ℝ), Continuous g →
      Path (G (g 0)) (G (g 1)) := fun G g hg =>
    ⟨⟨fun t : I => G (g t), G.continuous.comp (hg.comp continuous_subtype_val)⟩, by simp, by simp⟩
  let q₂ := mkPath G₂ (fun t => (1, t)) (Continuous.prodMk_right 1)
  let l₂ := (mkPath G₂ (fun t => (t, 0)) (Continuous.prodMk_left 0)).cast
    (hjoin 0 (left_mem_Icc.2 zero_le_one)) rfl
  let r₂ := (mkPath G₂ (fun t => (1 - t, 1)) (by fun_prop)).cast (x' := G₂ (1, 1))
    (y' := G₁ (1, 1)) (by simp) (by simpa using hjoin 1 (right_mem_Icc.2 zero_le_one))
  let q₁ := mkPath G₁ (fun t => (1, t)) (Continuous.prodMk_right 1)
  have hp0 : ∀ t : I, p t = G₁ (0, t) := by
    intro t
    rw [hp]
    show ψ _ = ψ _
    congr 1
    have hW' : W t = arch (fun t => 2 * t - 1) (τ t) := by
      simp only [hW, projIcc_of_mem _ t.2]
    rw [← hW']
    refine ext_val ?_ ?_
    · rw [hΨ0]; simp [hR]
    · rw [hΨ1]; simp [hR]
  let l₁ := (mkPath G₁ (fun t => (t, 0)) (Continuous.prodMk_left 0)).cast (x' := z₀)
    (by rw [← p.source, hp0, Icc.coe_zero]) rfl
  let r₁ := (mkPath G₁ (fun t => (1 - t, 1)) (by fun_prop)).cast (x' := G₁ (1, 1)) (y' := z₁)
    (by simp) (by rw [← p.target, hp0, Icc.coe_one]; simp)
  have e₁ : p.Homotopic (l₁.trans (q₁.trans r₁)) :=
    homotopic_of_square G₁ p l₁ q₁ r₁ hp0 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have e₂ : q₁.Homotopic (l₂.trans (q₂.trans r₂)) :=
    homotopic_of_square G₂ q₁ l₂ q₂ r₂ (fun t => hjoin t t.2) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl)
  -- the middle goes around the fan, the side paths run in the boundary sides
  have hcirc : ∀ t ∈ Icc (0 : ℝ) 1, G₂ (1, t) = (par (H t) : IdealRealization side) := by
    intro t ht
    show (par (J (1, t)) : IdealRealization side) = _
    simp [hJ, projIcc_of_mem _ ht]
  have hγ := bCuspMapC_par_halfCircle (ρ := 1 / 8) hV hpc hΦ (by norm_num) (by norm_num)
  have hfq : IsFanPath side n a k q₂.extend :=
    (hfan.isFanPath_halfCircle (ρ := 1 / 8) (by norm_num) (by norm_num)
      (γ := fun t => (par (H t) : IdealRealization side)) hγ).congr fun t ht => by
        rw [Path.extend_apply _ ht]
        exact hcirc t ht
  have hside : ∀ (t : ℝ) (f' : F) (k' : Fin 3) (hb : IsBoundarySide side f' k'), t ∈ Icc (0 : ℝ) 1 →
      t ∈ ({0, 1} : Set ℝ) → G₂ (1, t) ∈ ClosurePattern.sideSet ⟨(f', k'), hb⟩ →
      (∀ u, G₁ (u, t) ∈ ClosurePattern.sideSet ⟨(f', k'), hb⟩) ∧
        ∀ u, G₂ (u, t) ∈ ClosurePattern.sideSet ⟨(f', k'), hb⟩ := by
    intro t f' k' hb ht ht' hmem
    have h2 : ∀ u, G₂ (u, t) ∈ ClosurePattern.sideSet ⟨(f', k'), hb⟩ := fun u => by
      rw [← ClosurePattern.connectedComponentIn_boundary_eq_sideSet hsurj hmem]
      exact (isPreconnected_range (G₂.continuous.comp (Continuous.prodMk_left t))
        ).subset_connectedComponentIn ⟨1, rfl⟩ (range_subset_iff.2 fun v => hbd₂ v t ht') ⟨u, rfl⟩
    refine ⟨fun u => ?_, h2⟩
    have h10 : G₁ (1, t) ∈ ClosurePattern.sideSet ⟨(f', k'), hb⟩ := hjoin t ht ▸ h2 0
    rw [← ClosurePattern.connectedComponentIn_boundary_eq_sideSet hsurj h10]
    exact (isPreconnected_range (G₁.continuous.comp (Continuous.prodMk_left t))
      ).subset_connectedComponentIn ⟨1, rfl⟩ (range_subset_iff.2 fun v => hbd₁ v t ht') ⟨u, rfl⟩
  obtain ⟨t', x, hx, -, hx0, hx1⟩ := id hfq
  have hfirst : G₂ (1, 0) ∈ ClosurePattern.sideSet ⟨(a 0, k 0), hfan.first⟩ :=
    ⟨x 0 0, hx0, by
      rw [← hx.eq_mk 0 (Nat.zero_le _) 0 ⟨hx.start.le, (hx.time_mem (i := 0 + 1) (by omega)).1⟩,
        Path.extend_zero]⟩
  have hlast : G₂ (1, 1) ∈ ClosurePattern.sideSet ⟨(a (n - 1), k (n - 1) + 2), hfan.last⟩ :=
    ⟨x (n - 1) 1, by rw [add_two_add_two]; exact hx1, by
      rw [← hx.eq_mk (n - 1) le_rfl 1 ⟨(hx.time_mem (i := n - 1) (by omega)).2, hx.finish.ge⟩,
        Path.extend_one]⟩
  obtain ⟨hL1, hL2⟩ := hside 0 _ _ hfan.first (by simp) (by simp) hfirst
  obtain ⟨hR1', hR2⟩ := hside 1 _ _ hfan.last (by simp) (by simp) hlast
  obtain ⟨w, hwc, hw0, hw⟩ := exists_lift_sideSet hsurj hfan.first (l₁.trans l₂) (fun s => by
    rw [Path.trans_apply]
    split_ifs
    · exact hL1 _
    · exact hL2 _)
  obtain ⟨w', hwc', hw0', hw'⟩ := exists_lift_sideSet hsurj hfan.last (r₂.trans r₁) (fun s => by
    rw [Path.trans_apply]
    split_ifs
    · exact hR2 _
    · exact hR1' _)
  refine ⟨(l₁.trans l₂).trans (q₂.trans (r₂.trans r₁)), ?_, ?_⟩
  · refine (hfq.trans_right hs.out hfan.last hwc' ?_ hw').trans_left hs.out hfan.first hwc hw0 hw
    simpa only [add_two_add_two] using hw0'
  · have h1 : (q₁.trans r₁).Homotopic ((l₂.trans (q₂.trans r₂)).trans r₁) :=
      e₂.hcomp (Path.Homotopic.refl r₁)
    refine e₁.trans ?_
    rw [← Path.Homotopic.Quotient.eq]
    have h1' := (Path.Homotopic.Quotient.eq).2 h1
    simp only [Path.Homotopic.Quotient.mk_trans] at h1' ⊢
    rw [h1']
    simp only [Path.Homotopic.Quotient.trans_assoc]

end Surface.IdealRealization
