/-
A chart of the open star of an edge.
-/
import Canon.Lemmas.SpineCalculus.Moves.ChartRigidity
import Canon.Lemmas.SpineCalculus.Moves.EdgeRing
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# A chart of the open star of an edge

The tetrahedra of the ring at an edge are laid side by side around an axis, the edge, into the
double cone of the points `(σ, w)` with `|σ| + |w| ≤ 1`. This gives a chart of the open star of
the edge, and an isotopy of the space, moving nothing outside it, that pushes the edge into the
face between the first flag and the one before it.

## Main definitions

* `SpineCalculus.EdgeStar.ringCoord`: the point of the double cone of a point of the ring.
* `SpineCalculus.EdgeStar.pushPoint`: the point to which a point of the edge is pushed.

## Main results

* `SpineCalculus.EdgeStar.ringCoord_eq_of_flagPoint_eq`: the chart is injective on the open star.
* `SpineCalculus.EdgeStar.exists_isotopy_push`: the isotopy.
-/

open TuraevViro Equiv Set Metric
open scoped unitInterval

noncomputable section

namespace SpineCalculus.EdgeStar

/-- The space around an axis: the height and the point of the plane, with the sum of the norms. -/
abbrev AxisSpace : Type := WithLp 1 (ℝ × ℂ)

/-- The point of the double cone of the point with weights `x` of the `i`-th of `n` tetrahedra. -/
def ringCoord (n i : ℕ) (x : stdSimplex ℝ (Fin 4)) : AxisSpace :=
  WithLp.toLp 1 (x.1 0 - x.1 1, (x.1 2 + x.1 3) • Complex.exp
    ((2 * Real.pi * (i + x.1 3 / (x.1 2 + x.1 3)) / n : ℝ) * Complex.I))

/-- The norm of a real multiple of a point of the circle. -/
theorem norm_smul_exp (r θ : ℝ) : ‖r • Complex.exp (θ * Complex.I)‖ = |r| := by
  rw [norm_smul, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs]

/-- The norm of a point of the double cone. -/
theorem norm_ringCoord (n i : ℕ) (x : stdSimplex ℝ (Fin 4)) :
    ‖ringCoord n i x‖ = |x.1 0 - x.1 1| + (x.1 2 + x.1 3) := by
  rw [WithLp.prod_norm_eq_of_L1]
  simp only [ringCoord, WithLp.toLp_fst, WithLp.toLp_snd, norm_smul_exp, Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg (x.2.1 2) (x.2.1 3))]

/-- The four weights of a point add up to one. -/
theorem sum_four (x : stdSimplex ℝ (Fin 4)) : x.1 0 + x.1 1 + x.1 2 + x.1 3 = 1 :=
  (Fin.sum_univ_four x.1).symm.trans x.2.2

/-- The double cone contains the ring. -/
theorem norm_ringCoord_le (n i : ℕ) (x : stdSimplex ℝ (Fin 4)) : ‖ringCoord n i x‖ ≤ 1 := by
  rw [norm_ringCoord]
  have := sum_four x
  cases abs_cases (x.1 0 - x.1 1) <;> linarith [x.2.1 0, x.2.1 1]

/-- The inside of the double cone is the open star of the edge. -/
theorem norm_ringCoord_lt_iff (n i : ℕ) (x : stdSimplex ℝ (Fin 4)) :
    ‖ringCoord n i x‖ < 1 ↔ 0 < x.1 0 ∧ 0 < x.1 1 := by
  rw [norm_ringCoord]
  have := sum_four x
  constructor
  · intro h
    constructor <;> linarith [le_abs_self (x.1 0 - x.1 1), neg_abs_le (x.1 0 - x.1 1)]
  · rintro ⟨h0, h1⟩
    cases abs_cases (x.1 0 - x.1 1) <;> linarith

/-- The coordinates are continuous. -/
theorem continuous_ringCoord (n i : ℕ) : Continuous (ringCoord n i) := by
  have hc : ∀ a, Continuous fun x : stdSimplex ℝ (Fin 4) => x.1 a := fun a =>
    (continuous_apply a).comp continuous_subtype_val
  refine (WithLp.prod_continuous_toLp 1 ℝ ℂ).comp (((hc 0).sub (hc 1)).prodMk ?_)
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hρ : Continuous fun x : stdSimplex ℝ (Fin 4) => x.1 2 + x.1 3 := (hc 2).add (hc 3)
  by_cases h : x.1 2 + x.1 3 = 0
  · have h0 : Filter.Tendsto (fun x : stdSimplex ℝ (Fin 4) => x.1 2 + x.1 3) (nhds x) (nhds 0) :=
      h ▸ hρ.continuousAt
    rw [ContinuousAt, h, zero_smul]
    refine squeeze_zero_norm (fun y => le_of_eq ?_) h0
    rw [norm_smul_exp, abs_of_nonneg (add_nonneg (y.2.1 2) (y.2.1 3))]
  · refine hρ.continuousAt.smul (Complex.continuous_exp.continuousAt.comp ?_)
    refine ContinuousAt.mul (Complex.continuous_ofReal.continuousAt.comp ?_) continuousAt_const
    exact (continuousAt_const.mul (continuousAt_const.add
      ((hc 3).continuousAt.div hρ.continuousAt h))).div_const _

/-- The coordinates repeat with the number of tetrahedra. -/
theorem ringCoord_congr {n i j : ℕ} (hn : 0 < n) (h : i ≡ j [MOD n]) (x : stdSimplex ℝ (Fin 4)) :
    ringCoord n i x = ringCoord n j x := by
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd.1 h)
  unfold ringCoord
  refine congrArg (fun z => WithLp.toLp 1 (x.1 0 - x.1 1, (x.1 2 + x.1 3) • z)) ?_
  refine (Complex.exp_eq_exp_iff_exists_int.2 ⟨-k, ?_⟩)
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hk' : (j : ℂ) - i = n * k := by exact_mod_cast congrArg (Int.cast : ℤ → ℂ) hk
  push_cast
  field_simp
  linear_combination -hk'

/-- A point on the side opposite the third vertex, in the coordinates of the next tetrahedron. -/
theorem ringCoord_succ (n i : ℕ) {x : stdSimplex ℝ (Fin 4)} (hx : x.1 2 = 0) :
    ringCoord n (i + 1) (renamePoint (swap 2 3) x) = ringCoord n i x := by
  have h : ∀ a b, (swap (2 : Fin 4) 3).symm a = b → (renamePoint (swap 2 3) x).1 a = x.1 b :=
    fun a b hab => congrArg x.1 hab
  unfold ringCoord
  rw [h 0 0 (by decide), h 1 1 (by decide), h 2 3 (by decide), h 3 2 (by decide), hx]
  by_cases h3 : x.1 3 = 0
  · simp [h3]
  · simp [h3]

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} (hT : T.IsQuasiRegular)
  (φ₀ : T.Tet × Perm (Fin 4))

/-- A point of the edge has the same place in every flag of the ring. -/
theorem flagPoint_flagAt_of_axis {x : stdSimplex ℝ (Fin 4)} (h2 : x.1 2 = 0) (h3 : x.1 3 = 0)
    (i : ℕ) : flagPoint hT (flagAt φ₀ i) x = flagPoint hT φ₀ x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have he : renamePoint (swap 2 3) x = x := Subtype.ext (funext fun a => by
      show x.1 ((swap 2 3).symm a) = x.1 a
      fin_cases a <;> simp [swap_apply_of_ne_of_ne, h2, h3])
    rw [flagAt_succ, ← ih]
    nth_rewrite 1 [← he]
    exact flagPoint_flagNext hT _ h2

/-- Points with the same place in the double cone are equal. -/
theorem flagPoint_eq_of_ringCoord_eq {i j : ℕ} {x y : stdSimplex ℝ (Fin 4)}
    (h : ringCoord (ringLength φ₀) i x = ringCoord (ringLength φ₀) j y) :
    flagPoint hT (flagAt φ₀ i) x = flagPoint hT (flagAt φ₀ j) y := by
  have hσ : x.1 0 - x.1 1 = y.1 0 - y.1 1 := congrArg WithLp.fst h
  have hw : (x.1 2 + x.1 3) • Complex.exp _ = (y.1 2 + y.1 3) • Complex.exp _ :=
    congrArg WithLp.snd h
  have hρ : x.1 2 + x.1 3 = y.1 2 + y.1 3 := by
    simpa only [norm_smul_exp, abs_of_nonneg (add_nonneg (x.2.1 2) (x.2.1 3)),
      abs_of_nonneg (add_nonneg (y.2.1 2) (y.2.1 3))] using congrArg norm hw
  have hx := sum_four x
  have hy := sum_four y
  have h0 : x.1 0 = y.1 0 := by linarith
  have h1 : x.1 1 = y.1 1 := by linarith
  by_cases hz : x.1 2 + x.1 3 = 0
  · have hx2 : x.1 2 = 0 := by linarith [x.2.1 2, x.2.1 3]
    have hx3 : x.1 3 = 0 := by linarith [x.2.1 2, x.2.1 3]
    have he : y = x := Subtype.ext (funext fun a => by
      have hy2 : y.1 2 = 0 := by linarith [y.2.1 2, y.2.1 3]
      have hy3 : y.1 3 = 0 := by linarith [y.2.1 2, y.2.1 3]
      fin_cases a
      exacts [h0.symm, h1.symm, hy2.trans hx2.symm, hy3.trans hx3.symm])
    rw [he, flagPoint_flagAt_of_axis hT φ₀ hx2 hx3, flagPoint_flagAt_of_axis hT φ₀ hx2 hx3]
  · rw [← hρ] at hw
    have hexp := smul_right_injective ℂ hz hw
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
    have hn : (ringLength φ₀ : ℝ) ≠ 0 := by exact_mod_cast (period_pos φ₀).ne'
    have hk' : 2 * Real.pi * (i + x.1 3 / (x.1 2 + x.1 3)) / ringLength φ₀ =
        2 * Real.pi * (j + y.1 3 / (x.1 2 + x.1 3)) / ringLength φ₀ + k * (2 * Real.pi) := by
      have := congrArg Complex.im hk
      simpa only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
        Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, zero_add, add_zero,
        sub_zero] using this
    field_simp at hk'
    have hfx : x.1 3 / (x.1 2 + x.1 3) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (x.2.1 3) (add_nonneg (x.2.1 2) (x.2.1 3)),
        (div_le_one (lt_of_le_of_ne (add_nonneg (x.2.1 2) (x.2.1 3)) (Ne.symm hz))).2
          (by linarith [x.2.1 2])⟩
    have hfy : y.1 3 / (x.1 2 + x.1 3) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (y.2.1 3) (add_nonneg (x.2.1 2) (x.2.1 3)),
        (div_le_one (lt_of_le_of_ne (add_nonneg (x.2.1 2) (x.2.1 3)) (Ne.symm hz))).2
          (by linarith [y.2.1 2])⟩
    set D : ℤ := i - j - k * ringLength φ₀ with hD
    have hDr : (D : ℝ) * (x.1 2 + x.1 3) = y.1 3 - x.1 3 := by
      rw [hD]
      push_cast
      linarith [hk']
    have hpos : 0 < x.1 2 + x.1 3 :=
      lt_of_le_of_ne (add_nonneg (x.2.1 2) (x.2.1 3)) (Ne.symm hz)
    have hDle : D ≤ 1 ∧ -1 ≤ D := by
      constructor <;> refine (Int.cast_le (R := ℝ)).1 ?_ <;> push_cast <;>
        nlinarith [x.2.1 2, x.2.1 3, y.2.1 2, y.2.1 3]
    have key : ∀ {i j : ℕ} {x y : stdSimplex ℝ (Fin 4)}, i ≡ j + 1 [MOD ringLength φ₀] →
        x.1 0 = y.1 0 → x.1 1 = y.1 1 → x.1 3 = 0 → y.1 2 = 0 →
          flagPoint hT (flagAt φ₀ i) x = flagPoint hT (flagAt φ₀ j) y := by
      intro i j x y hij h0 h1 hx3 hy2
      have he : renamePoint (swap 2 3) y = x := Subtype.ext (funext fun a => by
        show y.1 ((swap 2 3).symm a) = x.1 a
        have hx := sum_four x
        have hy := sum_four y
        fin_cases a <;> simp [swap_apply_of_ne_of_ne] <;> linarith)
      rw [(flagAt_eq_iff φ₀).2 hij, flagAt_succ, ← he]
      exact flagPoint_flagNext hT _ hy2
    rcases (by omega : D = 0 ∨ D = 1 ∨ D = -1) with hD0 | hD0 | hD0
    · have he : y = x := Subtype.ext (funext fun a => by
        rw [hD0] at hDr
        push_cast at hDr
        fin_cases a
        exacts [h0.symm, h1.symm, show y.1 2 = x.1 2 by linarith, show y.1 3 = x.1 3 by linarith])
      have hij : i ≡ j [MOD ringLength φ₀] :=
        Nat.modEq_iff_dvd.2 ⟨-k, by linarith [hD.symm.trans hD0]⟩
      rw [he, (flagAt_eq_iff φ₀).2 hij]
    · rw [hD0] at hDr
      push_cast at hDr
      refine key (Nat.modEq_iff_dvd.2 ⟨-k, by push_cast; linarith [hD.symm.trans hD0]⟩) h0 h1 ?_ ?_
      · linarith [x.2.1 2, x.2.1 3, y.2.1 2, y.2.1 3]
      · linarith [x.2.1 2, x.2.1 3, y.2.1 2, y.2.1 3]
    · rw [hD0] at hDr
      push_cast at hDr
      refine (key (Nat.modEq_iff_dvd.2 ⟨k, by push_cast; linarith [hD.symm.trans hD0]⟩)
        h0.symm h1.symm ?_ ?_).symm
      · linarith [x.2.1 2, x.2.1 3, y.2.1 2, y.2.1 3]
      · linarith [x.2.1 2, x.2.1 3, y.2.1 2, y.2.1 3]

/-- A point inside the double cone, as a point of a tetrahedron. -/
def InStarAt (y : AxisSpace) (t : T.Tet) (z : Fin 4 → ℝ) : Prop :=
  ∃ (i : ℕ) (x : stdSimplex ℝ (Fin 4)), (flagAt φ₀ i).1 = t ∧
    (renamePoint (flagAt φ₀ i).2 x).1 = z ∧ ringCoord (ringLength φ₀) i x = y

/-- The open star is closed under the gluing across a side. -/
theorem InStarAt.otherSide {y : AxisSpace} (hy : ‖y‖ < 1) (s : T.Tet × Fin 4) {z : Fin 4 → ℝ}
    (hz : z s.2 = 0) (h : InStarAt φ₀ y s.1 z) :
    InStarAt φ₀ y (otherSide T s).1 (z ∘ (sideGluing T s).symm) := by
  obtain ⟨i, x, ht, rfl, rfl⟩ := h
  obtain ⟨h0, h1⟩ := (norm_ringCoord_lt_iff _ _ _).1 hy
  obtain ⟨k, hk⟩ := (flagAt φ₀ i).2.surjective s.2
  have hxk : x.1 k = 0 := by
    rw [← hk] at hz
    change x.1 ((flagAt φ₀ i).2.symm ((flagAt φ₀ i).2 k)) = 0 at hz
    rwa [Equiv.symm_apply_apply] at hz
  obtain rfl | rfl : k = 2 ∨ k = 3 := by
    rcases (by decide : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) k with rfl | rfl | h | h
    · linarith
    · linarith
    · exact Or.inl h
    · exact Or.inr h
  · obtain rfl : ((flagAt φ₀ i).1, (flagAt φ₀ i).2 2) = s := Prod.ext ht hk
    refine ⟨i + 1, renamePoint (swap 2 3) x, by rw [flagAt_succ]; rfl, ?_, ringCoord_succ _ _ hxk⟩
    funext a
    show x.1 ((swap 2 3).symm ((flagAt φ₀ (i + 1)).2.symm a)) = _
    simp [flagAt_succ, flagNext, renamePoint, Equiv.Perm.mul_def]
  · obtain ⟨j, hj⟩ := exists_flagAt_succ φ₀ i
    have hrev := flagNext_flagRev_flagNext (flagAt φ₀ j)
    rw [← flagAt_succ, hj] at hrev
    have hs : ((flagRev T (flagAt φ₀ i)).1, (flagRev T (flagAt φ₀ i)).2 2) = s := by
      refine Prod.ext ht ?_
      simp [flagRev, hk]
    have hψ : flagAt φ₀ j = flagRev T (flagNext T (flagRev T (flagAt φ₀ i))) := by
      rw [hrev, flagRev_flagRev]
    refine ⟨j, renamePoint (swap 2 3) x, ?_, funext fun a => ?_, ?_⟩
    · rw [hψ]
      show (SpineCalculus.otherSide T _).1 = _
      rw [hs]
    · show x.1 ((swap 2 3).symm ((flagAt φ₀ j).2.symm a)) = _
      rw [hψ]
      simp only [flagRev, flagNext] at hs ⊢
      rw [hs]
      simp [renamePoint, Equiv.Perm.mul_def]
    · have h2 : (renamePoint (swap 2 3) x).1 2 = 0 := by
        show x.1 ((swap 2 3).symm 2) = 0
        simpa using hxk
      rw [← ringCoord_succ _ _ h2, renamePoint_renamePoint, swap_mul_self, renamePoint_one,
        ringCoord_congr (period_pos φ₀) ((flagAt_eq_iff φ₀).1 hj)]

/-- On the open star the place in the double cone is told by the point. -/
theorem inStarAt_of_flagPoint_eq {i : ℕ} {x : stdSimplex ℝ (Fin 4)} (h0 : 0 < x.1 0)
    (h1 : 0 < x.1 1) {t : T.Tet} {z : stdSimplex ℝ (Fin 4)}
    (h : flagPoint hT (flagAt φ₀ i) x = tetMap hT t z) :
    InStarAt φ₀ (ringCoord (ringLength φ₀) i x) t z := by
  have hy := (norm_ringCoord_lt_iff (ringLength φ₀) i x).2 ⟨h0, h1⟩
  refine (QuotInvariant.iff_of_mk_eq (r := GlueStep T.side T.perm T.ideal)
    (S := fun p => InStarAt φ₀ (ringCoord (ringLength φ₀) i x) p.1 (p.2 : Fin 4 → ℝ)) ?_
    (a := ⟨(flagAt φ₀ i).1, simplexPoint hT _ (renamePoint (flagAt φ₀ i).2 x)⟩)
    (b := ⟨t, simplexPoint hT t z⟩) (T.homeo.injective h)).1 ⟨i, x, rfl, rfl, rfl⟩
  rintro ⟨u, p⟩ ⟨u', q⟩ ⟨f, h1, hp, h2, hq⟩
  dsimp only at h1 hp h2 hq ⊢
  subst h1 h2
  rw [hq]
  constructor
  · intro hin
    simpa using hin.otherSide φ₀ hy (T.side (f, false)) hp
  · intro hin
    have hq0 : ((p : Fin 4 → ℝ) ∘ (T.perm f).symm) (T.side (f, true)).2 = 0 := by
      simp [← T.perm_apex f, hp]
    have := hin.otherSide φ₀ hy (T.side (f, true)) hq0
    simpa [Function.comp_assoc] using this

/-- The chart is injective on the open star. -/
theorem ringCoord_eq_of_flagPoint_eq {i j : ℕ} {x y : stdSimplex ℝ (Fin 4)} (h0 : 0 < x.1 0)
    (h1 : 0 < x.1 1) (h : flagPoint hT (flagAt φ₀ i) x = flagPoint hT (flagAt φ₀ j) y) :
    ringCoord (ringLength φ₀) j y = ringCoord (ringLength φ₀) i x := by
  obtain ⟨k, w, ht, hw, hy⟩ := inStarAt_of_flagPoint_eq hT φ₀ h0 h1 h
  have he := flagAt_eq_of_tet_eq φ₀ hT ht
  rw [he] at hw
  obtain rfl : w = y := Subtype.ext (funext fun a => by
    have := congrFun hw ((flagAt φ₀ j).2 a)
    change w.1 ((flagAt φ₀ j).2.symm _) = y.1 ((flagAt φ₀ j).2.symm _) at this
    rwa [Equiv.symm_apply_apply] at this)
  rw [← hy, ringCoord_congr (period_pos φ₀) ((flagAt_eq_iff φ₀).1 he)]

/-- The point of the face between the first flag and the one before it to which a point of the
edge is pushed. -/
def pushPoint (x : stdSimplex ℝ (Fin 4)) : stdSimplex ℝ (Fin 4) :=
  ⟨![(1 - (1 - |x.1 0 - x.1 1|) / 3 + (x.1 0 - x.1 1)) / 2,
      (1 - (1 - |x.1 0 - x.1 1|) / 3 - (x.1 0 - x.1 1)) / 2, (1 - |x.1 0 - x.1 1|) / 3, 0],
    fun a => by
      have hx := sum_four x
      fin_cases a <;> simp <;> cases abs_cases (x.1 0 - x.1 1) <;>
        linarith [x.2.1 0, x.2.1 1, x.2.1 2, x.2.1 3],
    by simp [Fin.sum_univ_four]; ring⟩

/-- The double cone is covered by the ring. -/
theorem exists_ringCoord_eq {y : AxisSpace} (hy : ‖y‖ ≤ 1) :
    ∃ i < ringLength φ₀, ∃ x, ringCoord (ringLength φ₀) i x = y := by
  obtain ⟨⟨h, w⟩⟩ := y
  rw [WithLp.prod_norm_eq_of_L1] at hy
  change ‖h‖ + ‖w‖ ≤ 1 at hy
  rw [Real.norm_eq_abs] at hy
  set n := ringLength φ₀
  have hn : (0 : ℝ) < n := by exact_mod_cast period_pos φ₀
  set c : ℝ := (Complex.arg w / (2 * Real.pi) + 1) * n with hc
  have hc0 : 0 ≤ c := by
    refine mul_nonneg ?_ hn.le
    have := Complex.neg_pi_lt_arg w
    rw [div_add_one (by positivity)]
    exact div_nonneg (by linarith [Real.pi_pos]) (by positivity)
  set f := c - ⌊c⌋₊ with hf
  have hf0 : 0 ≤ f ∧ f ≤ 1 :=
    ⟨sub_nonneg.2 (Nat.floor_le hc0), by linarith [Nat.lt_floor_add_one c]⟩
  let x : stdSimplex ℝ (Fin 4) := ⟨![(1 - ‖w‖ + h) / 2, (1 - ‖w‖ - h) / 2, ‖w‖ * (1 - f), ‖w‖ * f],
    fun a => by
      fin_cases a <;> simp <;>
        first
          | nlinarith [hf0.1, hf0.2, norm_nonneg w]
          | linarith [le_abs_self h, neg_abs_le h, norm_nonneg w],
    by simp [Fin.sum_univ_four]; ring⟩
  refine ⟨⌊c⌋₊ % n, Nat.mod_lt _ (period_pos φ₀), x, ?_⟩
  rw [ringCoord_congr (period_pos φ₀) (Nat.mod_modEq _ _)]
  have e0 : x.1 0 - x.1 1 = h := by simp [x]; ring
  have e2 : x.1 2 + x.1 3 = ‖w‖ := by simp [x]; ring
  rw [ringCoord, e0, e2]
  refine congrArg (fun z => WithLp.toLp 1 (h, z)) ?_
  by_cases hw : w = 0
  · simp [hw]
  have e3 : x.1 3 / ‖w‖ = f := by simp [x, mul_div_cancel_left₀, norm_ne_zero_iff.2 hw]
  rw [e3, show (⌊c⌋₊ : ℝ) + f = c by rw [hf]; ring, hc]
  conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
  rw [Complex.real_smul]
  refine congrArg _ (Complex.exp_eq_exp_iff_exists_int.2 ⟨1, ?_⟩)
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast
  simp only [n] at hn' ⊢
  field_simp

/-- **An isotopy pushing an edge into a face beside it**, moving no point outside the open star of
the edge. -/
theorem exists_isotopy_push [T2Space M] :
    ∃ H : I → M ≃ₜ M, Continuous (fun p : I × M => H p.1 p.2) ∧ H 0 = Homeomorph.refl M ∧
      (∀ x : stdSimplex ℝ (Fin 4), x.1 2 = 0 → x.1 3 = 0 →
        H 1 (flagPoint hT φ₀ x) = flagPoint hT φ₀ (pushPoint x)) ∧
      ∀ s p, (∀ i x, flagPoint hT (flagAt φ₀ i) x = p → x.1 0 = 0 ∨ x.1 1 = 0) → H s p = p := by
  classical
  set n := ringLength φ₀
  let X := closedBall (0 : AxisSpace) 1
  let S := Σ _ : Fin n, stdSimplex ℝ (Fin 4)
  let G : S → X := fun q => ⟨ringCoord n q.1 q.2, mem_closedBall_zero_iff.2
      (norm_ringCoord_le n _ _)⟩
  have hG : Continuous G :=
    Continuous.subtype_mk (f := fun q : S => ringCoord n q.1 q.2)
      (continuous_sigma fun i => continuous_ringCoord n (i : ℕ)) _
  have hGs : Function.Surjective G := fun ⟨y, hy⟩ =>
    let ⟨i, hi, x, hx⟩ := exists_ringCoord_eq φ₀ (mem_closedBall_zero_iff.1 hy)
    ⟨⟨⟨i, hi⟩, x⟩, Subtype.ext hx⟩
  let φ : X → M := fun y => flagPoint hT (flagAt φ₀ (hGs y).choose.1) (hGs y).choose.2
  have hφ : ∀ i x (y : X), ringCoord n i x = (y : AxisSpace) → φ y = flagPoint hT (flagAt φ₀ i) x :=
    fun i x y h => flagPoint_eq_of_ringCoord_eq hT φ₀
      ((congrArg Subtype.val (hGs y).choose_spec).trans h.symm)
  have : CompactSpace X := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hφc : Continuous φ := (hG.isClosedMap.isQuotientMap hG hGs).continuous_iff.2
    (Continuous.congr (f := fun q : S => flagPoint hT (flagAt φ₀ q.1) q.2)
      (continuous_sigma fun i => continuous_flagPoint hT (flagAt φ₀ (i : ℕ))) fun q =>
        (hφ _ _ (G q) rfl).symm)
  let Θ : X ≃ₜ closedBall (0 : AxisSpace) 1 := Homeomorph.refl _
  have hinj : ∀ y y', ‖(Θ y : AxisSpace)‖ < 1 → φ y' = φ y → y' = y := by
    intro y y' hy h
    obtain ⟨⟨i, x⟩, rfl⟩ := hGs y
    obtain ⟨⟨j, z⟩, rfl⟩ := hGs y'
    obtain ⟨h0, h1⟩ := (norm_ringCoord_lt_iff n i x).1 hy
    rw [hφ i x (G ⟨i, x⟩) rfl, hφ j z (G ⟨j, z⟩) rfl] at h
    exact Subtype.ext (ringCoord_eq_of_flagPoint_eq hT φ₀ h0 h1 h.symm)
  let K : T.Tet → Set (stdSimplex ℝ (Fin 4)) := fun t => ⋂ i : Fin n,
    {z | (flagAt φ₀ i).1 = t → z.1 ((flagAt φ₀ i).2 0) = 0 ∨ z.1 ((flagAt φ₀ i).2 1) = 0}
  have hK : IsClosed (⋃ t, tetMap hT t '' K t) := by
    refine isClosed_iUnion_of_finite fun t => (IsClosed.isCompact ?_).image
      (continuous_tetMap hT t) |>.isClosed
    refine isClosed_iInter fun i => ?_
    by_cases h : (flagAt φ₀ i).1 = t
    · simp only [h, forall_const]
      exact (isClosed_eq ((continuous_apply _).comp continuous_subtype_val) continuous_const).union
        (isClosed_eq ((continuous_apply _).comp continuous_subtype_val) continuous_const)
    · simp [h]
  have himg : φ '' {y | ‖(Θ y : AxisSpace)‖ < 1} = (⋃ t, tetMap hT t '' K t)ᶜ := by
    ext p
    constructor
    · rintro ⟨y, hy, rfl⟩ hp
      obtain ⟨⟨i, x⟩, rfl⟩ := hGs y
      obtain ⟨t, z, hz, he⟩ := mem_iUnion.1 hp
      obtain ⟨h0, h1⟩ := (norm_ringCoord_lt_iff n i x).1 hy
      rw [hφ i x _ rfl] at he
      obtain ⟨k, w, ht, hw, hc⟩ := inStarAt_of_flagPoint_eq hT φ₀ h0 h1 he.symm
      have hy' : ‖ringCoord n k w‖ < 1 := hc ▸ hy
      obtain ⟨g0, g1⟩ := (norm_ringCoord_lt_iff n k w).1 hy'
      have hk : flagAt φ₀ (k % n) = flagAt φ₀ k := (flagAt_eq_iff φ₀).2 (Nat.mod_modEq _ _)
      have := mem_iInter.1 hz ⟨k % n, Nat.mod_lt _ (period_pos φ₀)⟩
      simp only [mem_ofPred_eq, hk] at this
      rcases this ht with h | h <;>
      · replace h := (congrFun hw _).trans h
        change w.1 ((flagAt φ₀ k).2.symm ((flagAt φ₀ k).2 _)) = 0 at h
        rw [Equiv.symm_apply_apply] at h
        linarith
    · intro hp
      obtain ⟨t, z, rfl⟩ := exists_tetMap_eq hT p
      by_contra hne
      refine hp (mem_iUnion.2 ⟨t, z, mem_iInter.2 fun i hi => ?_, rfl⟩)
      by_contra hz
      obtain ⟨hz0, hz1⟩ := not_or.1 hz
      let x := renamePoint (flagAt φ₀ i).2.symm z
      have hx : renamePoint (flagAt φ₀ i).2 x = z := by
        simp [x, renamePoint_renamePoint, Equiv.Perm.mul_def]
        rfl
      refine hne ⟨G ⟨i, x⟩, (norm_ringCoord_lt_iff n _ x).2
        ⟨lt_of_le_of_ne (z.2.1 _) (Ne.symm hz0), lt_of_le_of_ne (z.2.1 _) (Ne.symm hz1)⟩, ?_⟩
      rw [hφ _ x _ rfl, flagPoint, hx, hi]
  let kf : X → X := fun y => ⟨WithLp.toLp 1 ((y : AxisSpace).fst,
      (y : AxisSpace).snd + ((1 - ‖(y : AxisSpace)‖) / 3 : ℝ)), mem_closedBall_zero_iff.2 (by
    have hy := mem_closedBall_zero_iff.1 y.2
    rw [WithLp.prod_norm_eq_of_L1] at hy ⊢
    simp only [WithLp.toLp_fst, WithLp.toLp_snd]
    refine (add_le_add_right (norm_add_le _ _) _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs ((1 - _) / 3),
      abs_of_nonneg (by rw [WithLp.prod_norm_eq_of_L1]; linarith), WithLp.prod_norm_eq_of_L1]
    linarith)⟩
  have hkf : Continuous kf := by
    refine Continuous.subtype_mk ((WithLp.prod_continuous_toLp 1 ℝ ℂ).comp (Continuous.prodMk
      ((WithLp.continuous_fst 1 ℝ ℂ).comp continuous_subtype_val) (Continuous.add
      ((WithLp.continuous_snd 1 ℝ ℂ).comp continuous_subtype_val) ?_))) _
    exact Complex.continuous_ofReal.comp
      ((continuous_const.sub continuous_subtype_val.norm).div_const _)
  have hkb : Function.Bijective kf := by
    constructor
    · intro y z h
      have hfst : (y : AxisSpace).fst = (z : AxisSpace).fst := by
        have := congrArg (fun u : X => (u : AxisSpace).fst) h
        exact this
      have hsnd : (y : AxisSpace).snd + ((1 - ‖(y : AxisSpace)‖) / 3 : ℝ) =
          (z : AxisSpace).snd + ((1 - ‖(z : AxisSpace)‖) / 3 : ℝ) := by
        have := congrArg (fun u : X => (u : AxisSpace).snd) h
        exact this
      have hd : (y : AxisSpace).snd - (z : AxisSpace).snd =
          ((‖(y : AxisSpace).snd‖ - ‖(z : AxisSpace).snd‖) / 3 : ℝ) := by
        rw [WithLp.prod_norm_eq_of_L1, WithLp.prod_norm_eq_of_L1, hfst] at hsnd
        push_cast at hsnd ⊢
        linear_combination hsnd
      have hn : ‖(y : AxisSpace).snd - (z : AxisSpace).snd‖ =
          |‖(y : AxisSpace).snd‖ - ‖(z : AxisSpace).snd‖| / 3 := by
        rw [hd, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 3)]
      have := abs_norm_sub_norm_le (y : AxisSpace).snd (z : AxisSpace).snd
      have hz0 := norm_eq_zero.1 (le_antisymm (by linarith) (norm_nonneg
        ((y : AxisSpace).snd - (z : AxisSpace).snd)))
      exact Subtype.ext (WithLp.ofLp_injective 1 (Prod.ext hfst (sub_eq_zero.1 hz0)))
    · rintro ⟨z, hz⟩
      rw [mem_closedBall_zero_iff, WithLp.prod_norm_eq_of_L1] at hz
      let g : ℝ → ℝ := fun r => ‖z.snd - ((1 - ‖z.fst‖ - r) / 3 : ℝ)‖ - r
      have hg : Continuous g := ((continuous_const.sub (Complex.continuous_ofReal.comp
        ((continuous_const.sub continuous_id).div_const 3))).norm).sub continuous_id
      obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' (by linarith [norm_nonneg z.snd] :
          (0 : ℝ) ≤ 1 - ‖z.fst‖) hg.continuousOn
        (show (0 : ℝ) ∈ Icc (g (1 - ‖z.fst‖)) (g 0) from
          ⟨by rw [Real.norm_eq_abs] at hz; simp [g]; linarith, by simp [g]⟩)
      have hr' : ‖z.snd - ((1 - ‖z.fst‖ - r) / 3 : ℝ)‖ = r := sub_eq_zero.1 hr0
      refine ⟨⟨WithLp.toLp 1 (z.fst, z.snd - ((1 - ‖z.fst‖ - r) / 3 : ℝ)),
        mem_closedBall_zero_iff.2 ?_⟩, Subtype.ext (WithLp.ofLp_injective 1 (Prod.ext rfl ?_))⟩
      · rw [WithLp.prod_norm_eq_of_L1]
        show ‖z.fst‖ + ‖z.snd - _‖ ≤ 1
        rw [hr']
        linarith [hr.2]
      · show z.snd - _ + _ = z.snd
        rw [WithLp.prod_norm_eq_of_L1]
        simp only [WithLp.toLp_fst, WithLp.toLp_snd, hr']
        push_cast
        ring
  let k : X ≃ₜ X := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective kf hkb) hkf
  obtain ⟨H, hH, hH0, hH1, hHfix⟩ := exists_isotopy_of_chart Θ hφc hinj
    (himg ▸ hK.isOpen_compl) k fun y hy => Subtype.ext (WithLp.ofLp_injective 1
      (Prod.ext rfl (by
        show _ + _ = _
        simp [show ‖(y : AxisSpace)‖ = 1 from hy])))
  refine ⟨H, hH, hH0, fun x h2 h3 => ?_, fun s p hp => hHfix s p ?_⟩
  · let y : X := ⟨ringCoord n 0 x, mem_closedBall_zero_iff.2 (norm_ringCoord_le n _ _)⟩
    rw [← show φ y = flagPoint hT φ₀ x from hφ 0 x y rfl, hH1]
    refine hφ 0 (pushPoint x) _ ?_
    show ringCoord n 0 (pushPoint x) =
      WithLp.toLp 1 ((ringCoord n 0 x).fst, (ringCoord n 0 x).snd + _)
    rw [norm_ringCoord]
    simp [ringCoord, pushPoint, h2, h3]
    ring
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨⟨i, x⟩, rfl⟩ := hGs y
    obtain ⟨h0, h1⟩ := (norm_ringCoord_lt_iff n i x).1 hy
    rcases hp i x (hφ i x _ rfl).symm with h | h <;> linarith

end SpineCalculus.EdgeStar

end
