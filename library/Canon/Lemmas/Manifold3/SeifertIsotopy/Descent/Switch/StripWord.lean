/-
The word of a closed curve of a middle level that runs through strips.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Model.Chart
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.StraightLine
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Switch.LevelQuarters

/-!
# Words of strips

Over the strip `k / 2 ≤ x ≤ (k + 1) / 2` the middle level is covered by one sheet, and the strips
are glued on their sides off the slits. A closed curve given by pieces, each in a strip from a
side near a whole height to a side near a whole height, is represented by the inverse of a
product, in which a piece from `(m / 2, a)` to `(m' / 2, a')` in the strip `k` gives
`Quarters.pieceWord` of `k`, `m`, `m'` and `a' - a`.

## Main definitions

* `Manifold3.SeifertIsotopy.Quarters.pieceWord`: the class of a piece.
* `Manifold3.SeifertBlocks.stripMap`: the sheet over a strip.

## Main results

* `Manifold3.SeifertBlocks.representsLoop_strips`
* `Manifold3.SeifertBlocks.representsLoop_levelChart`: the same for curves of the chart.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace Manifold3.SeifertIsotopy

section Segment

variable {E E' X : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [AddCommGroup E'] [Module ℝ E']
  [TopologicalSpace E'] [IsTopologicalAddGroup E'] [ContinuousSMul ℝ E'] [TopologicalSpace X]

/-- The image of a segment, as a path between named points. -/
def segPath (f : C(E, X)) (a b : E) {x y : X} (ha : f a = x) (hb : f b = y) : Path x y :=
  ((Path.segment a b).map f.continuous).cast ha.symm hb.symm

theorem segPath_apply (f : C(E, X)) (a b : E) {x y : X} (ha : f a = x) (hb : f b = y)
    (t : unitInterval) : segPath f a b ha hb t = f (AffineMap.lineMap a b (t : ℝ)) :=
  rfl

/-- Segments follow each other up to homotopy. -/
theorem segPath_trans (f : C(E, X)) {a b c : E} {x y z : X} (ha : f a = x) (hb : f b = y)
    (hc : f c = z) :
    Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk (segPath f a b ha hb))
      (Path.Homotopic.Quotient.mk (segPath f b c hb hc)) =
        Path.Homotopic.Quotient.mk (segPath f a c ha hc) := by
  subst ha hb hc
  rw [← Path.Homotopic.Quotient.mk_trans]
  show Path.Homotopic.Quotient.mk (((Path.segment a b).map f.continuous).trans
    ((Path.segment b c).map f.continuous)) = _
  rw [← Path.map_trans]
  exact Path.Homotopic.Quotient.eq.2 ((SimplyConnectedSpace.paths_homotopic _ _).map f)

/-- A segment backwards. -/
theorem segPath_symm (f : C(E, X)) {a b : E} {x y : X} (ha : f a = x) (hb : f b = y) :
    Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk (segPath f a b ha hb)) =
      Path.Homotopic.Quotient.mk (segPath f b a hb ha) := by
  subst ha hb
  rw [← Path.Homotopic.Quotient.mk_symm]
  show Path.Homotopic.Quotient.mk ((Path.segment a b).map f.continuous).symm = _
  rw [Path.map_symm]
  exact Path.Homotopic.Quotient.eq.2 ((SimplyConnectedSpace.paths_homotopic _ _).map f)

theorem segPath_self (f : C(E, X)) {a : E} {x : X} (ha : f a = x) :
    segPath f a a ha ha = Path.refl x := by
  subst ha
  ext t
  simp [segPath_apply]

/-- Segments with the same images are the same path. -/
theorem segPath_congr {f : C(E, X)} {g : C(E', X)} {a b : E} {a' b' : E'} {x y : X} {ha : f a = x}
    {hb : f b = y} {ha' : g a' = x} {hb' : g b' = y}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, f (AffineMap.lineMap a b t) = g (AffineMap.lineMap a' b' t)) :
    segPath f a b ha hb = segPath g a' b' ha' hb' :=
  Path.ext (funext fun t => h t t.2)

/-- The image of a segment under a composition is homotopic to that of the segment of the ends. -/
theorem segPath_comp (f : C(E, X)) (G : C(E', E)) {a b : E'} {x y : X} (ha : f (G a) = x)
    (hb : f (G b) = y) :
    Path.Homotopic.Quotient.mk (segPath (f.comp G) a b ha hb) =
      Path.Homotopic.Quotient.mk (segPath f (G a) (G b) ha hb) := by
  subst ha hb
  show Path.Homotopic.Quotient.mk (((Path.segment a b).map G.continuous).map f.continuous) = _
  exact Path.Homotopic.Quotient.eq.2 ((SimplyConnectedSpace.paths_homotopic _ _).map f)

/-- Three segments between ways that end in segments give the segment of their ends. -/
theorem segPath_conj (f : C(E, X)) {h P P' h' : E} {x₀ xh x x' xh' : X}
    (p : Path.Homotopic.Quotient x₀ xh) (p' : Path.Homotopic.Quotient x₀ xh') (hh : f h = xh)
    (hP : f P = x) (hP' : f P' = x') (hh' : f h' = xh') :
    (p.trans (Path.Homotopic.Quotient.mk (segPath f h P hh hP))).trans
      ((Path.Homotopic.Quotient.mk (segPath f P P' hP hP')).trans
        (p'.trans (Path.Homotopic.Quotient.mk (segPath f h' P' hh' hP'))).symm) =
      p.trans ((Path.Homotopic.Quotient.mk (segPath f h h' hh hh')).trans p'.symm) := by
  have hsymm : (p'.trans (Path.Homotopic.Quotient.mk (segPath f h' P' hh' hP'))).symm =
      (Path.Homotopic.Quotient.mk (segPath f P' h' hP' hh')).trans p'.symm := by
    obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p'
    rw [← segPath_symm f hh' hP']
    simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
      Path.trans_symm]
  rw [hsymm, Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc
    (Path.Homotopic.Quotient.mk (segPath f P P' hP hP')), segPath_trans,
    ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (segPath f h P hh hP)),
    segPath_trans]

end Segment

section Side

open Blowup

/-- On a side the lift is near the whole height over the integral part. -/
theorem Blowup.abs_liftPoint_sub_lt {m : ℤ} {z : ℂ} (hz : z ∉ spots) (hm : z.re = m / 2) :
    |(liftPoint z).2 - ((⌊z.im⌋ + 1 : ℤ) : ℝ)| < 1 / 4 := by
  have hint : ∀ n : ℤ, z.im ≠ n := fun n hn => hz ⟨m, n, hm, hn⟩
  obtain ⟨h1, h2⟩ := mem_Ioo_floor hint
  set n : ℤ := ⌊z.im⌋
  set y : ℝ := (z.im - n - 1 / 2) / 2 with hy
  have hy1 : -(1 / 4) < y := by rw [hy]; linarith
  have hy2 : y < 1 / 4 := by rw [hy]; linarith
  have hw : width z.re = 0 := (width_eq_zero_iff _).2 ⟨m, hm⟩
  have hc : collapse z.re (((n + 1 : ℤ) : ℝ) + y) = z.im := by
    push_cast
    rcases le_or_gt 0 y with h | h
    · rw [show (n : ℝ) + 1 + y = ((n + 1 : ℤ) : ℝ) + 1 / 2 + (y - 1 / 2) by push_cast; ring,
        Blowup.collapse_of_mem _ _ (by linarith) (by linarith), hw, stretch_zero_left, clamp,
        min_eq_right (by linarith), max_eq_left (by linarith), hy]
      push_cast
      ring
    · rw [show (n : ℝ) + 1 + y = (n : ℝ) + 1 / 2 + (y + 1 / 2) by ring,
        Blowup.collapse_of_mem _ _ (by linarith) (by linarith), hw, stretch_zero_left, clamp,
        min_eq_left (by linarith), max_eq_right (by norm_num), hy]
      ring
  have he : (liftPoint z).2 = ((n + 1 : ℤ) : ℝ) + y :=
    eq_of_collapse_eq ((collapse_liftPoint z).trans hc.symm) (liftPoint_notMem hz)
  rw [he, add_sub_cancel_left, abs_lt]
  exact ⟨hy1, hy2⟩

end Side

namespace Quarters

variable {X : Type*} [TopologicalSpace X] (Q : Quarters X)

/-- The corner over the middle of the strip `k`. -/
def stripCorner (k : ℤ) : Fin 6 :=
  if Even k then 0 else 1

/-- The corner half a turn above the middle of the strip `k`. -/
def stripTop (k : ℤ) : Fin 6 :=
  if Even k then 5 else 2

/-- The class of the way from the first corner by the side `m` to the middle of the strip `k`. -/
def sideClass (k m : ℤ) : FundamentalGroup X (Q.corner 0) :=
  Q.coef true (decide (Even m)) (stripCorner k)

/-- The class of the turn about the middle of the strip `k`. -/
def turnClass (k : ℤ) : FundamentalGroup X (Q.corner 0) :=
  (Q.coef false true (stripTop k))⁻¹

/-- The class of a piece in the strip `k` from the side `m` to the side `m'`, `n` levels up. -/
def pieceWord (k m m' n : ℤ) : FundamentalGroup X (Q.corner 0) :=
  Q.sideClass k m * Q.turnClass k ^ n * (Q.sideClass k m')⁻¹

/-- In an even strip a piece gives a power of one turn. -/
theorem pieceWord_of_even {k : ℤ} (hk : Even k) (m m' n : ℤ) :
    Q.pieceWord k m m' n = (Q.coef false true 5)⁻¹ ^ n := by
  rw [pieceWord, sideClass, sideClass, turnClass, stripCorner, stripTop, if_pos hk, if_pos hk,
    Q.coef_corner_zero, Q.coef_corner_zero, inv_one, one_mul, mul_one]

/-- In an odd strip the sides count. -/
theorem pieceWord_of_odd {k : ℤ} (hk : ¬Even k) (m m' n : ℤ) :
    Q.pieceWord k m m' n = (if Even m then 1 else Q.coef true false 1) *
      (Q.coef false true 2)⁻¹ ^ n * (if Even m' then 1 else Q.coef true false 1)⁻¹ := by
  have e : ∀ m, Q.sideClass k m = if Even m then 1 else Q.coef true false 1 := fun m => by
    rw [sideClass, stripCorner, if_neg hk]
    by_cases hm : Even m
    · rw [if_pos hm, decide_eq_true hm, Q.coef_base]
    · rw [if_neg hm, decide_eq_false hm]
  rw [pieceWord, e, e, turnClass, stripTop, if_neg hk]

/-- **A chain of ways.** If the loops by the pieces of a closed curve and by ways to their ends
have the classes `w j`, the curve is represented by the inverse of their product. -/
theorem representsLoop_chain {c : C(Circle, X)} (γ : C(ℝ, X))
    (hc : ∀ t : unitInterval, c (Circle.exp (2 * π * t)) = γ t) {N : ℕ} {τ : ℕ → ℝ} (h0 : τ 0 = 0)
    (hN : τ N = 1) (r : ∀ j, j ≤ N → Path (Q.corner 0) (γ (τ j)))
    (hend : ∀ t, r N le_rfl t = r 0 N.zero_le t) {w : ℕ → FundamentalGroup X (Q.corner 0)}
    (hw : ∀ j (hj : j < N), Q.classOf (Q.corner_mem _ _ 0) (Q.corner_mem _ _ 0)
      ((r j hj.le).trans ((segPath γ (τ j) (τ (j + 1)) rfl rfl).trans (r (j + 1) hj).symm)) = w j) :
    FundamentalGroup.RepresentsLoop ((List.range N).map w).prod⁻¹ c := by
  have hbase : Q.corner 0 ∈ Q.base := Q.corner_mem _ _ 0
  have hclaim : ∀ j (hj : j ≤ N), Q.classOf hbase hbase
      ((r 0 N.zero_le).trans ((segPath γ (τ 0) (τ j) rfl rfl).trans (r j hj).symm)) =
      ((List.range j).map w).prod := by
    intro j
    induction j with
    | zero =>
      intro hj
      rw [List.range_zero, List.map_nil, List.prod_nil, segPath_self]
      exact (Q.classOf_congr (q := Path.refl _) (by simp)).trans
        (Q.classOf_base _ _ fun _ => hbase)
    | succ j ih =>
      intro hj
      rw [List.range_succ, List.map_append, List.prod_append, ← ih (by omega), List.map_singleton,
        List.prod_singleton, ← hw j hj, ← Q.classOf_trans]
      refine Q.classOf_congr ?_
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
      rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_assoc,
        ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.symm _)
          (Path.Homotopic.Quotient.mk (r j _)),
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
        ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (segPath γ _ _ _ _)),
        segPath_trans]
  have hclosed : γ (τ N) = γ (τ 0) :=
    ((r N le_rfl).target).symm.trans ((hend 1).trans (r 0 N.zero_le).target)
  let cl : Path (γ (τ 0)) (γ (τ 0)) := segPath γ (τ 0) (τ N) rfl hclosed
  let P := (r 0 N.zero_le).trans (cl.trans (r 0 N.zero_le).symm)
  have hP : Q.classOf hbase hbase P = ((List.range N).map w).prod := by
    rw [← hclaim N le_rfl]
    refine Q.classOf_congr ?_
    have e : P = (r 0 N.zero_le).trans
        ((segPath γ (τ 0) (τ N) rfl rfl).trans (r N le_rfl).symm) := by
      ext t
      have hs : ∀ s, (r 0 N.zero_le).symm s = (r N le_rfl).symm s := fun s => by
        simp [hend]
      have hcl : ∀ s, cl s = segPath γ (τ 0) (τ N) rfl rfl s := fun s => by
        simp only [cl, segPath_apply]
      exact Path.trans_apply_congr (fun _ => rfl) (Path.trans_apply_congr hcl hs) t
    rw [e]
  rw [← hP, Q.classOf_self, Path.Homotopic.Quotient.mk_symm]
  show FundamentalGroup.RepresentsLoop (Path.Homotopic.Quotient.symm
    (Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk P))) c
  rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_symm, Path.symm_symm]
  obtain ⟨ℓ, hℓ⟩ := FundamentalGroup.exists_circleMap P
  refine (FundamentalGroup.representsLoop_fromPath P ℓ hℓ).of_homotopic
    (FundamentalGroup.homotopic_of_conj (r 0 N.zero_le) cl hℓ fun t => ?_)
  rw [hc]
  show γ (t : ℝ) = γ (AffineMap.lineMap (τ 0) (τ N) (t : ℝ))
  simp [h0, hN, AffineMap.lineMap_apply_module]

end Quarters

end Manifold3.SeifertIsotopy

namespace Manifold3.SeifertBlocks

open SeifertIsotopy SeifertIsotopy.Blowup

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : SeifertBlocks o α β a b) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 8)
  (hg : IsSaddleProfile (Sweep.profile ε))

/-- The sheet over the strip `k`. -/
def stripSheet (k : ℤ) : ℝ :=
  (-1) ^ k

theorem stripSheet_spec (k : ℤ) : stripSheet k = 1 ∨ stripSheet k = -1 := by
  rcases Int.even_or_odd k with hk | hk
  · exact Or.inl hk.neg_one_zpow
  · exact Or.inr hk.neg_one_zpow

theorem stripSheet_mul_sin {k : ℤ} {x : ℝ} (hx : x ∈ Icc ((k : ℝ) / 2) ((k + 1) / 2)) :
    0 ≤ stripSheet k * Real.sin (2 * π * x) := by
  obtain ⟨hs, -⟩ := IsSaddleProfile.trig_add_half (x - k / 2) k
  rw [sub_add_cancel] at hs
  rw [hs, stripSheet, ← mul_assoc, ← zpow_add₀ (by norm_num), (Even.add_self k).neg_one_zpow,
    one_mul]
  exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos, hx.1])
    (by nlinarith [Real.pi_pos, hx.2])

/-- Within a quarter of the line `x = j / 2` the sign of `cos (2 π x)` is that of `(-1) ^ j`. -/
theorem cos_sign_of_abs_le {j : ℤ} {w : ℝ} (hw : |w - (j : ℝ) / 2| ≤ 1 / 4) :
    0 ≤ boolSign (decide (Even j)) * Real.cos (2 * π * w) := by
  obtain ⟨-, hcos⟩ := IsSaddleProfile.trig_add_half (w - j / 2) j
  rw [sub_add_cancel] at hcos
  have hpos : 0 ≤ Real.cos (2 * π * (w - j / 2)) := Real.cos_nonneg_of_mem_Icc
    ⟨by nlinarith [Real.pi_pos, (abs_le.1 hw).1], by nlinarith [Real.pi_pos, (abs_le.1 hw).2]⟩
  rw [hcos, boolSign]
  by_cases he : Even j
  · simp [he, he.neg_one_zpow, hpos]
  · simp [he, (Int.not_even_iff_odd.1 he).neg_one_zpow, hpos]

/-- Over half a turn from a whole height the sign of `sin (2 π ψ)` is that of the way. -/
theorem sin_sign_of_mem_uIcc (s : Bool) {w : ℝ} (hw : w ∈ uIcc (0 : ℝ) (boolSign s / 2)) :
    0 ≤ boolSign s * Real.sin (2 * π * w) := by
  cases s
  · simp only [boolSign, Bool.false_eq_true, if_false] at hw ⊢
    rw [uIcc_of_ge (by norm_num)] at hw
    rw [neg_one_mul, neg_nonneg]
    exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith [Real.pi_pos, hw.2])
      (by nlinarith [Real.pi_pos, hw.1])
  · simp only [boolSign, if_true] at hw ⊢
    rw [uIcc_of_le (by norm_num)] at hw
    rw [one_mul]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos, hw.1])
      (by nlinarith [Real.pi_pos, hw.2])

/-- The abscissa moved into the strip `k`. -/
def stripClamp (k : ℤ) (x : ℝ) : ℝ :=
  max ((k : ℝ) / 2) (min x ((k + 1) / 2))

theorem stripClamp_mem (k : ℤ) (x : ℝ) :
    stripClamp k x ∈ Icc ((k : ℝ) / 2) ((k + 1) / 2) :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

theorem stripClamp_of_mem {k : ℤ} {x : ℝ} (hx : x ∈ Icc ((k : ℝ) / 2) ((k + 1) / 2)) :
    stripClamp k x = x := by
  rw [stripClamp, min_eq_left hx.2, max_eq_right hx.1]

/-- The sheet over the strip `k`, as a map of the plane to the level. -/
def stripMap (k : ℤ) : C(ℝ × ℝ, ↥(B.height ε ⁻¹' {midValue})) where
  toFun q := ⟨B.sheetPoint hg (stripSheet k) (stripClamp k q.1, q.2),
    (B.sheetPoint_mem hε hε' hg (stripSheet_spec k) (stripSheet_mul_sin (stripClamp_mem k _))).2⟩
  continuous_toFun := ((B.continuousOn_sheetPoint hε hε' hg (stripSheet_spec k)).comp_continuous
    (by unfold stripClamp; fun_prop)
    fun q => stripSheet_mul_sin (stripClamp_mem k q.1)).subtype_mk _

theorem stripMap_of_mem {k : ℤ} {q : ℝ × ℝ} (hq : q.1 ∈ Icc ((k : ℝ) / 2) ((k + 1) / 2)) :
    (B.stripMap hε hε' hg k q : M) = B.sheetPoint hg (stripSheet k) q := by
  show B.sheetPoint hg _ (stripClamp k q.1, q.2) = _
  rw [stripClamp_of_mem hq]

include hε hε' in
theorem sheetPoint_add_int {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {x y : ℝ}
    (h : 0 ≤ σ * Real.sin (2 * π * x)) (j n : ℤ) :
    B.sheetPoint hg σ (x + j, y + n) = B.sheetPoint hg σ (x, y) := by
  have hs : hg.sheet σ (x + j, y + n) = hg.sheet σ (x, y) := by
    have h2 := hg.sheet_add_half σ (x, y) (2 * j) n
    rw [(even_two_mul j).neg_one_zpow, one_mul, Complex.ofReal_one, one_mul,
      show ((2 * j : ℤ) : ℝ) / 2 = (j : ℝ) by push_cast; ring] at h2
    exact h2
  have hd := (B.sheetPoint_mem hε hε' hg (q := (x, y)) hσ h).1
  show B.middlePoint (y + n) (hg.sheet σ (x + j, y + n)) = B.middlePoint y (hg.sheet σ (x, y))
  exact (congrArg (B.middlePoint (y + n)) hs).trans (B.middlePoint_add_int y hd n)

/-- The side `m` near a whole height, on any of its two strips. -/
theorem stripMap_side {k m a : ℤ} (hm : m = k ∨ m = k + 1) {y : ℝ} (hy : |y| < 1 / 4) :
    B.stripMap hε hε' hg k ((m : ℝ) / 2, a + y) =
      B.stripMap hε hε' hg 0 (((m % 2 : ℤ) : ℝ) / 2, y) := by
  have hm' : (m : ℝ) / 2 ∈ Icc ((k : ℝ) / 2) ((k + 1) / 2) := by
    rcases hm with rfl | rfl <;> push_cast <;> constructor <;> linarith
  have h2 : (m : ℝ) / 2 = ((m % 2 : ℤ) : ℝ) / 2 + ((m / 2 : ℤ) : ℝ) := by
    have : (m : ℝ) = ((m % 2 : ℤ) : ℝ) + 2 * ((m / 2 : ℤ) : ℝ) := by
      exact_mod_cast (Int.emod_add_mul_ediv m 2).symm
    linarith
  have h0 : ((m % 2 : ℤ) : ℝ) / 2 ∈ Icc (((0 : ℤ) : ℝ) / 2) (((0 : ℤ) + 1) / 2) := by
    rcases Int.emod_two_eq_zero_or_one m with h | h <;> rw [h] <;> norm_num
  have hsin : Real.sin (2 * π * (((m % 2 : ℤ) : ℝ) / 2)) = 0 := by
    rw [show 2 * π * (((m % 2 : ℤ) : ℝ) / 2) = ((m % 2 : ℤ) : ℝ) * π by ring]
    exact Real.sin_int_mul_pi _
  refine Subtype.ext ?_
  rw [B.stripMap_of_mem hε hε' hg (by exact hm'), B.stripMap_of_mem hε hε' hg h0]
  have hpos : 0 ≤ stripSheet k * Real.sin (2 * π * (((m % 2 : ℤ) : ℝ) / 2)) := by
    rw [hsin, mul_zero]
  have hper := B.sheetPoint_add_int hε hε' hg (y := y) (stripSheet_spec k) hpos (m / 2) a
  rw [h2, add_comm (a : ℝ) y, hper]
  have hq : (((m % 2 : ℤ) : ℝ) / 2, y) ∉ slits := fun h => by
    have : 0 < Real.cos (2 * π * y) := Real.cos_pos_of_mem_Ioo
      ⟨by nlinarith [Real.pi_pos, (abs_lt.1 hy).1], by nlinarith [Real.pi_pos, (abs_lt.1 hy).2]⟩
    exact this.not_ge h.2
  simp only [sheetPoint]
  rw [hg.sheet_eq_fullSheet (stripSheet_spec k) (by simp [hsin]) hq,
    hg.sheet_eq_fullSheet (stripSheet_spec 0) (by simp [hsin]) hq]

variable {Q : Quarters ↥(B.height ε ⁻¹' {midValue})} (hQ : B.IsLevelQuarters hg Q)

include hQ in
/-- The points of a strip lie in the quarters of their signs. -/
theorem stripMap_mem_quarter {k : ℤ} {q : ℝ × ℝ}
    (hq : q.1 ∈ Icc ((k : ℝ) / 2) ((k + 1) / 2)) {s t : Bool}
    (hs : 0 ≤ boolSign s * Real.sin (2 * π * q.2))
    (ht : 0 ≤ boolSign t * Real.cos (2 * π * q.1)) :
    B.stripMap hε hε' hg k q ∈ Q.quarter s t :=
  hQ.mem_quarter _ q s t _ (stripSheet_spec k) (stripSheet_mul_sin hq)
    (B.stripMap_of_mem hε hε' hg hq) hs ht

include hQ in
/-- The middle of a strip at whole and half heights lies over the corners. -/
theorem stripMap_middle (k a : ℤ) :
    B.stripMap hε hε' hg k ((k : ℝ) / 2 + 1 / 4, a) = Q.corner (Quarters.stripCorner k) ∧
      B.stripMap hε hε' hg k ((k : ℝ) / 2 + 1 / 4, a + 1 / 2) =
        Q.corner (Quarters.stripTop k) := by
  have hk : (k : ℝ) / 2 + 1 / 4 ∈ Icc ((k : ℝ) / 2) ((k + 1) / 2) :=
    ⟨by linarith, by linarith⟩
  have key : ∀ (c : Fin 6) (l n : ℤ), stripSheet k = cornerSheet c →
      (k : ℝ) / 2 + 1 / 4 = (cornerPlace c).1 + l →
      B.stripMap hε hε' hg k ((k : ℝ) / 2 + 1 / 4, (cornerPlace c).2 + n) = Q.corner c := by
    intro c l n hs he
    obtain ⟨hc1, hc2⟩ := cornerSheet_spec c
    refine Subtype.ext ?_
    rw [B.stripMap_of_mem hε hε' hg hk, hQ.corner_eq, hs, he]
    exact B.sheetPoint_add_int hε hε' hg hc1 hc2 l n
  rcases Int.even_or_odd' k with ⟨j, rfl | rfl⟩
  · have hs : stripSheet (2 * j) = 1 := (even_two_mul j).neg_one_zpow
    rw [show Quarters.stripCorner (2 * j) = 0 from if_pos (even_two_mul j),
      show Quarters.stripTop (2 * j) = 5 from if_pos (even_two_mul j)]
    have h0 := key 0 j a hs (by simp [cornerPlace]; ring)
    have h5 := key 5 j a hs (by simp [cornerPlace]; ring)
    exact ⟨by simpa [cornerPlace] using h0, by simpa [cornerPlace, add_comm] using h5⟩
  · have hs : stripSheet (2 * j + 1) = -1 := (odd_two_mul_add_one j).neg_one_zpow
    rw [show Quarters.stripCorner (2 * j + 1) = 1 from if_neg (by simp [parity_simps]),
      show Quarters.stripTop (2 * j + 1) = 2 from if_neg (by simp [parity_simps])]
    have h1 := key 1 j a hs (by simp [cornerPlace]; ring)
    have h2 := key 2 j a hs (by simp [cornerPlace]; ring)
    exact ⟨by simpa [cornerPlace] using h1, by simpa [cornerPlace, add_comm] using h2⟩

include hQ in
theorem stripMap_start :
    B.stripMap hε hε' hg 0 (1 / 4, 0) = Q.corner 0 := by
  have h := (B.stripMap_middle hε hε' hg hQ 0 0).1
  simpa [Quarters.stripCorner] using h

include hQ in
/-- An upright segment over the middle of a strip lies in the quarters of its sign. -/
theorem segPath_middle_mem {k : ℤ} {s : Bool} {u v : ℝ} {x y : ↥(B.height ε ⁻¹' {midValue})}
    (hu : B.stripMap hε hε' hg k ((k : ℝ) / 2 + 1 / 4, u) = x)
    (hv : B.stripMap hε hε' hg k ((k : ℝ) / 2 + 1 / 4, v) = y)
    (hw : ∀ w ∈ uIcc u v, 0 ≤ boolSign s * Real.sin (2 * π * w)) (r : unitInterval) :
    segPath (B.stripMap hε hε' hg k) _ _ hu hv r ∈ Q.quarter s true := by
  rw [segPath_apply]
  have e : AffineMap.lineMap ((k : ℝ) / 2 + 1 / 4, u) ((k : ℝ) / 2 + 1 / 4, v) (r : ℝ) =
      ((k : ℝ) / 2 + 1 / 4, AffineMap.lineMap u v (r : ℝ)) := by
    simp [AffineMap.lineMap_apply_module]
    ring
  rw [e]
  refine B.stripMap_mem_quarter hε hε' hg hQ ⟨by linarith, by linarith⟩ (hw _ ?_) ?_
  · exact segment_eq_uIcc u v ▸ segment_eq_image_lineMap ℝ u v ▸ ⟨r, r.2, rfl⟩
  · rw [show 2 * π * ((k : ℝ) / 2 + 1 / 4) = π / 2 + k * π by ring, Real.cos_add_int_mul_pi]
    simp

include hQ in
/-- The middles of the strips at whole and half heights lie in the first quarter. -/
theorem stripMap_middle_mem_base (k n : ℤ) :
    B.stripMap hε hε' hg k ((k : ℝ) / 2 + 1 / 4, (n : ℝ) / 2) ∈ Q.base := by
  obtain ⟨b, rfl | rfl⟩ := Int.even_or_odd' n
  · rw [show ((2 * b : ℤ) : ℝ) / 2 = b by push_cast; ring,
      (B.stripMap_middle hε hε' hg hQ k b).1]
    exact Q.corner_mem _ _ _
  · rw [show ((2 * b + 1 : ℤ) : ℝ) / 2 = b + 1 / 2 by push_cast; ring,
      (B.stripMap_middle hε hε' hg hQ k b).2]
    exact Q.corner_mem _ _ _

include hQ in
/-- Half a level up over the middle of a strip is a turn from a half height, else none. -/
theorem classOf_middle_step (k n : ℤ) {x y : ↥(B.height ε ⁻¹' {midValue})}
    (hx : B.stripMap hε hε' hg k ((k : ℝ) / 2 + 1 / 4, (n : ℝ) / 2) = x)
    (hy : B.stripMap hε hε' hg k ((k : ℝ) / 2 + 1 / 4, ((n + 1 : ℤ) : ℝ) / 2) = y)
    (hxb : x ∈ Q.base) (hyb : y ∈ Q.base) :
    Q.classOf hxb hyb (segPath (B.stripMap hε hε' hg k) _ _ hx hy) =
      Q.turnClass k ^ ((n + 1) / 2 - n / 2) := by
  obtain ⟨b, rfl | rfl⟩ := Int.even_or_odd' n
  · have e : ((2 * b : ℤ) : ℝ) / 2 = b := by push_cast; ring
    have e' : ((2 * b + 1 : ℤ) : ℝ) / 2 = b + 1 / 2 := by push_cast; ring
    obtain rfl : x = Q.corner (Quarters.stripCorner k) :=
      hx.symm.trans (by rw [e]; exact (B.stripMap_middle hε hε' hg hQ k b).1)
    obtain rfl : y = Q.corner (Quarters.stripTop k) :=
      hy.symm.trans (by rw [e']; exact (B.stripMap_middle hε hε' hg hQ k b).2)
    rw [show (2 * b + 1) / 2 - 2 * b / 2 = 0 by omega, zpow_zero,
      Q.classOf_eq_coef (s := true) (t := true)
        (B.segPath_middle_mem hε hε' hg hQ _ _ fun w hw => ?_),
      Q.coef_base, Q.coef_base, inv_one, one_mul]
    rw [e, e', uIcc_of_le (by linarith)] at hw
    rw [show 2 * π * w = 2 * π * (w - b) + b * (2 * π) by ring, Real.sin_add_int_mul_two_pi,
      boolSign, if_pos rfl, one_mul]
    exact Real.sin_nonneg_of_nonneg_of_le_pi
      (by nlinarith [Real.pi_pos, hw.1]) (by nlinarith [Real.pi_pos, hw.2])
  · have e : ((2 * b + 1 : ℤ) : ℝ) / 2 = b + 1 / 2 := by push_cast; ring
    have e' : ((2 * b + 1 + 1 : ℤ) : ℝ) / 2 = ((b + 1 : ℤ) : ℝ) := by push_cast; ring
    obtain rfl : x = Q.corner (Quarters.stripTop k) :=
      hx.symm.trans (by rw [e]; exact (B.stripMap_middle hε hε' hg hQ k b).2)
    obtain rfl : y = Q.corner (Quarters.stripCorner k) :=
      hy.symm.trans (by rw [e']; exact (B.stripMap_middle hε hε' hg hQ k (b + 1)).1)
    rw [show (2 * b + 1 + 1) / 2 - (2 * b + 1) / 2 = 1 by omega, zpow_one,
      Q.classOf_eq_coef (s := false) (t := true)
        (B.segPath_middle_mem hε hε' hg hQ _ _ fun w hw => ?_)]
    · rw [Quarters.turnClass, Quarters.stripCorner, Quarters.stripTop]
      split_ifs with h
      · rw [Q.coef_corner_zero, mul_one]
      · have hw := Q.coef_wall true 0
        rw [show wallStart 0 = 0 from rfl, show wallEnd 0 = 1 from rfl, Q.coef_corner_zero,
          Q.coef_corner_zero, Q.coef_base, inv_one, one_mul, one_mul] at hw
        rw [← hw, mul_one]
    rw [e, e'] at hw
    push_cast at hw
    rw [uIcc_of_le (by linarith)] at hw
    rw [show 2 * π * w = 2 * π * (w - b - 1) + ((b + 1 : ℤ) : ℝ) * (2 * π) by push_cast; ring,
      Real.sin_add_int_mul_two_pi, boolSign, if_neg (by simp), neg_one_mul, neg_nonneg]
    exact Real.sin_nonpos_of_nonpos_of_neg_pi_le
      (by nlinarith [Real.pi_pos, hw.2]) (by nlinarith [Real.pi_pos, hw.1])

include hQ in
/-- **The turns over the middle of a strip** between whole and half heights. -/
theorem classOf_middle (k n n' : ℤ) {x y : ↥(B.height ε ⁻¹' {midValue})}
    (hx : B.stripMap hε hε' hg k ((k : ℝ) / 2 + 1 / 4, (n : ℝ) / 2) = x)
    (hy : B.stripMap hε hε' hg k ((k : ℝ) / 2 + 1 / 4, (n' : ℝ) / 2) = y)
    (hxb : x ∈ Q.base) (hyb : y ∈ Q.base) :
    Q.classOf hxb hyb (segPath (B.stripMap hε hε' hg k) _ _ hx hy) =
      Q.turnClass k ^ (n' / 2 - n / 2) := by
  have hbase := fun n : ℤ => B.stripMap_middle_mem_base hε hε' hg hQ k n
  let C : ℤ → ℤ → FundamentalGroup _ (Q.corner 0) := fun b b' =>
    Q.classOf (hbase b) (hbase b') (segPath (B.stripMap hε hε' hg k) _ _ rfl rfl)
  have hadd : ∀ b b' b'', C b b'' = C b b' * C b' b'' := fun b b' b'' => by
    simp only [C, ← Q.classOf_trans]
    exact Q.classOf_congr (by rw [Path.Homotopic.Quotient.mk_trans, segPath_trans])
  have hone : ∀ b, C b b = 1 := fun b => by
    simp only [C, segPath_self]
    exact Q.classOf_base _ _ fun _ => hbase b
  have hstep : ∀ b, C b (b + 1) = Q.turnClass k ^ ((b + 1) / 2 - b / 2) :=
    fun b => B.classOf_middle_step hε hε' hg hQ k b rfl rfl _ _
  subst hx hy
  show C n n' = _
  obtain ⟨l, rfl⟩ : ∃ l, n' = n + l := ⟨n' - n, by ring⟩
  induction l using Int.induction_on with
  | zero => rw [add_zero, sub_self, zpow_zero, hone]
  | succ l ih =>
    rw [hadd n (n + l), ih (hbase _), ← add_assoc, hstep, ← zpow_add]
    congr 1
    ring
  | pred l ih =>
    have h := hadd n (n + (-(l : ℤ) - 1)) (n + -l)
    rw [ih (hbase _)] at h
    have h' := hstep (n + (-(l : ℤ) - 1))
    rw [show n + (-(l : ℤ) - 1) + 1 = n + -l by ring] at h'
    rw [h', ← mul_inv_eq_iff_eq_mul, ← zpow_neg, ← zpow_add] at h
    rw [← h]
    congr 1
    ring

/-- The way from the first corner to the side `m` near a whole height. -/
def sidePath (m : ℤ) {y : ℝ} {x : ↥(B.height ε ⁻¹' {midValue})}
    (hx : B.stripMap hε hε' hg 0 (((m % 2 : ℤ) : ℝ) / 2, y) = x) : Path (Q.corner 0) x :=
  segPath (B.stripMap hε hε' hg 0) (1 / 4, 0) (((m % 2 : ℤ) : ℝ) / 2, y)
    (B.stripMap_start hε hε' hg hQ) hx

include hQ in
/-- The way by a side to the middle of a strip. -/
theorem classOf_side {k m : ℤ} (hm : m = k ∨ m = k + 1) (b : ℤ)
    {z : ↥(B.height ε ⁻¹' {midValue})}
    (hx : B.stripMap hε hε' hg 0 (((m % 2 : ℤ) : ℝ) / 2, 0) = z)
    (hz : B.stripMap hε hε' hg k ((m : ℝ) / 2, (b : ℝ)) = z)
    (hc : Q.corner (Quarters.stripCorner k) ∈ Q.base) :
    Q.classOf (Q.corner_mem _ _ 0) hc ((B.sidePath hε hε' hg hQ m hx).trans
      (segPath (B.stripMap hε hε' hg k) ((m : ℝ) / 2, (b : ℝ))
        ((k : ℝ) / 2 + 1 / 4, (b : ℝ)) hz (B.stripMap_middle hε hε' hg hQ k b).1)) =
      Q.sideClass k m := by
  rw [Q.classOf_eq_coef (s := true) (t := decide (Even m)), Q.coef_corner_zero, inv_one,
    one_mul, Quarters.sideClass]
  have hsign : ∀ (w : ℝ) (j : ℤ), |w - (j : ℝ) / 2| ≤ 1 / 4 → (Even j ↔ Even m) →
      0 ≤ boolSign (decide (Even m)) * Real.cos (2 * π * w) := fun w j hw hj => by
    rw [← decide_eq_decide.2 hj]
    exact cos_sign_of_abs_le hw
  refine forall_mem_range.1 ?_
  rw [Path.trans_range]
  rintro v (h | h) <;> obtain ⟨r, rfl⟩ := h
  · rw [sidePath, segPath_apply, AffineMap.lineMap_apply_module]
    have h01 : ((m % 2 : ℤ) : ℝ) = 0 ∨ ((m % 2 : ℤ) : ℝ) = 1 := by
      rcases Int.emod_two_eq_zero_or_one m with h | h <;> simp [h]
    refine B.stripMap_mem_quarter hε hε' hg hQ ?_ (by simp)
      (hsign _ (m % 2) ?_ (by rw [Int.even_iff, Int.even_iff, Int.emod_emod]))
    · rcases h01 with h | h <;> simp [h] <;> constructor <;> nlinarith [r.2.1, r.2.2]
    · rcases h01 with h | h <;> simp [h] <;> rw [abs_le] <;> constructor <;>
        nlinarith [r.2.1, r.2.2]
  · rw [segPath_apply, AffineMap.lineMap_apply_module]
    refine B.stripMap_mem_quarter hε hε' hg hQ ?_ ?_ (hsign _ m ?_ Iff.rfl)
    · rcases hm with rfl | rfl <;> simp <;> constructor <;> nlinarith [r.2.1, r.2.2]
    · have : (((1 - (r : ℝ)) • ((m : ℝ) / 2, (b : ℝ)) +
          (r : ℝ) • ((k : ℝ) / 2 + 1 / 4, (b : ℝ))) : ℝ × ℝ).2 = (b : ℝ) := by
        simp
        ring
      rw [this, show 2 * π * (b : ℝ) = ((2 * b : ℤ) : ℝ) * π by push_cast; ring,
        Real.sin_int_mul_pi, mul_zero]
    · rcases hm with rfl | rfl <;> simp <;> rw [abs_le] <;> constructor <;>
        nlinarith [r.2.1, r.2.2]

include hQ in
/-- A way to a side is the way to its whole height and on. -/
theorem sidePath_eq {k m : ℤ} (hm : m = k ∨ m = k + 1) (b : ℤ) {w : ℝ} (hw : |w| < 1 / 4)
    {z z₀ : ↥(B.height ε ⁻¹' {midValue})}
    (hx₀ : B.stripMap hε hε' hg 0 (((m % 2 : ℤ) : ℝ) / 2, 0) = z₀)
    (hb : B.stripMap hε hε' hg k ((m : ℝ) / 2, (b : ℝ)) = z₀)
    (hz : B.stripMap hε hε' hg k ((m : ℝ) / 2, (b : ℝ) + w) = z)
    (hz₀ : B.stripMap hε hε' hg 0 (((m % 2 : ℤ) : ℝ) / 2, w) = z) :
    Path.Homotopic.Quotient.mk (B.sidePath hε hε' hg hQ m hz₀) =
      (Path.Homotopic.Quotient.mk (B.sidePath hε hε' hg hQ m hx₀)).trans
        (Path.Homotopic.Quotient.mk (segPath (B.stripMap hε hε' hg k)
          ((m : ℝ) / 2, (b : ℝ)) ((m : ℝ) / 2, (b : ℝ) + w) hb hz)) := by
  have e : segPath (B.stripMap hε hε' hg k) ((m : ℝ) / 2, (b : ℝ))
      ((m : ℝ) / 2, (b : ℝ) + w) hb hz =
      segPath (B.stripMap hε hε' hg 0) (((m % 2 : ℤ) : ℝ) / 2, 0)
        (((m % 2 : ℤ) : ℝ) / 2, w) hx₀ hz₀ := by
    refine segPath_congr fun t ht => ?_
    have e : ∀ c d e : ℝ, AffineMap.lineMap (c, d) (c, d + e) t = (c, d + t * e) :=
      fun c d e => by simp [AffineMap.lineMap_apply_module]; constructor <;> ring
    have e₂ := e (((m % 2 : ℤ) : ℝ) / 2) 0 w
    rw [zero_add, zero_add] at e₂
    rw [e, e₂]
    refine B.stripMap_side hε hε' hg hm ?_
    rw [abs_mul, abs_of_nonneg ht.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg w) ht.2) hw
  rw [e, sidePath, sidePath, segPath_trans]

include hQ in
/-- **A piece of a strip.** From the first corner by its two ends it has the class of its word. -/
theorem classOf_piece {k m m' a a' : ℤ} (hm : m = k ∨ m = k + 1) (hm' : m' = k ∨ m' = k + 1)
    {y y' : ℝ} (hy : |y| < 1 / 4) (hy' : |y'| < 1 / 4) {x x' : ↥(B.height ε ⁻¹' {midValue})}
    (hx : B.stripMap hε hε' hg k ((m : ℝ) / 2, a + y) = x)
    (hx' : B.stripMap hε hε' hg k ((m' : ℝ) / 2, a' + y') = x')
    (hp : B.stripMap hε hε' hg 0 (((m % 2 : ℤ) : ℝ) / 2, y) = x)
    (hp' : B.stripMap hε hε' hg 0 (((m' % 2 : ℤ) : ℝ) / 2, y') = x') :
    Q.classOf (Q.corner_mem _ _ 0) (Q.corner_mem _ _ 0)
      ((B.sidePath hε hε' hg hQ m hp).trans
        ((segPath (B.stripMap hε hε' hg k) ((m : ℝ) / 2, a + y) ((m' : ℝ) / 2, a' + y')
          hx hx').trans
          (B.sidePath hε hε' hg hQ m' hp').symm)) = Q.pieceWord k m m' (a' - a) := by
  have hy0 : |(0 : ℝ)| < 1 / 4 := by norm_num
  obtain ⟨n, rfl⟩ : ∃ n, a' = a + n := ⟨a' - a, by ring⟩
  rw [add_sub_cancel_left]
  have hc : Q.corner (Quarters.stripCorner k) ∈ Q.base := Q.corner_mem _ _ _
  have h0 : B.stripMap hε hε' hg k ((m : ℝ) / 2, (a : ℝ)) =
      B.stripMap hε hε' hg 0 (((m % 2 : ℤ) : ℝ) / 2, 0) := by
    rw [← B.stripMap_side hε hε' hg hm hy0 (y := 0), add_zero]
  have h0' : B.stripMap hε hε' hg k ((m' : ℝ) / 2, ((a + n : ℤ) : ℝ)) =
      B.stripMap hε hε' hg 0 (((m' % 2 : ℤ) : ℝ) / 2, 0) := by
    rw [← B.stripMap_side hε hε' hg hm' hy0 (y := 0), add_zero]
  have hturn : Q.classOf hc hc (segPath (B.stripMap hε hε' hg k) _ _
      (B.stripMap_middle hε hε' hg hQ k a).1 (B.stripMap_middle hε hε' hg hQ k (a + n)).1) =
      Q.turnClass k ^ n := by
    have e : ∀ b : ℤ, ((2 * b : ℤ) : ℝ) / 2 = b := fun b => by push_cast; ring
    have h := B.classOf_middle hε hε' hg hQ k (2 * a) (2 * (a + n))
      (by rw [e]; exact (B.stripMap_middle hε hε' hg hQ k a).1)
      (by rw [e]; exact (B.stripMap_middle hε hε' hg hQ k (a + n)).1) hc hc
    simp only [e] at h
    rwa [show 2 * (a + n) / 2 - 2 * a / 2 = n by omega] at h
  set g := (B.sidePath hε hε' hg hQ m rfl).trans (segPath (B.stripMap hε hε' hg k) _
    ((k : ℝ) / 2 + 1 / 4, (a : ℝ)) h0 (B.stripMap_middle hε hε' hg hQ k a).1)
  set g' := (B.sidePath hε hε' hg hQ m' rfl).trans (segPath (B.stripMap hε hε' hg k) _
    ((k : ℝ) / 2 + 1 / 4, ((a + n : ℤ) : ℝ)) h0' (B.stripMap_middle hε hε' hg hQ k (a + n)).1)
  rw [Q.classOf_congr (q := g.trans ((segPath (B.stripMap hε hε' hg k) _ _
      (B.stripMap_middle hε hε' hg hQ k a).1 (B.stripMap_middle hε hε' hg hQ k (a + n)).1).trans
        g'.symm)) ?_, Q.classOf_trans _ hc, Q.classOf_trans _ hc, B.classOf_side hε hε' hg hQ hm,
    hturn]
  · rw [Quarters.pieceWord, mul_assoc, ← B.classOf_side hε hε' hg hQ hm' (a + n) rfl h0' hc]
    congr 2
    rw [eq_inv_iff_mul_eq_one, ← Q.classOf_trans]
    exact (Q.classOf_congr (Path.Homotopic.Quotient.eq.2 (Path.Homotopic.symm_trans g'))).trans
      (Q.classOf_base _ _ fun _ => hc)
  · simp only [g, g', Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
    rw [B.sidePath_eq hε hε' hg hQ hm a hy rfl h0 hx hp,
      B.sidePath_eq hε hε' hg hQ hm' (a + n) hy' rfl h0' hx' hp',
      segPath_conj, segPath_conj]

include hQ in
/-- **Crossing a side** between the middles of its two strips at whole or half heights. -/
theorem classOf_cross {k k' m : ℤ} (hm : m = k ∨ m = k + 1) (hm' : m = k' ∨ m = k' + 1)
    (a n n' : ℤ) {x z y : ↥(B.height ε ⁻¹' {midValue})}
    (hx : B.stripMap hε hε' hg k ((k : ℝ) / 2 + 1 / 4, (n : ℝ) / 2) = x)
    (hz : B.stripMap hε hε' hg k ((m : ℝ) / 2, (a : ℝ)) = z)
    (hz' : B.stripMap hε hε' hg k' ((m : ℝ) / 2, (a : ℝ)) = z)
    (hy : B.stripMap hε hε' hg k' ((k' : ℝ) / 2 + 1 / 4, (n' : ℝ) / 2) = y)
    (hxb : x ∈ Q.base) (hyb : y ∈ Q.base) :
    Q.classOf hxb hyb ((segPath (B.stripMap hε hε' hg k) _ _ hx hz).trans
      (segPath (B.stripMap hε hε' hg k') _ _ hz' hy)) =
      Q.turnClass k ^ (a - n / 2) * (Q.sideClass k m)⁻¹ * Q.sideClass k' m *
        Q.turnClass k' ^ (n' / 2 - a) := by
  have hy0 : |(0 : ℝ)| < 1 / 4 := by norm_num
  have hc : ∀ k, Q.corner (Quarters.stripCorner k) ∈ Q.base := fun k => Q.corner_mem _ _ _
  have e : ((2 * a : ℤ) : ℝ) / 2 = (a : ℝ) := by push_cast; ring
  have hmid := fun k => (B.stripMap_middle hε hε' hg hQ k a).1
  have h0 : B.stripMap hε hε' hg 0 (((m % 2 : ℤ) : ℝ) / 2, 0) = z := by
    rw [← hz, ← B.stripMap_side hε hε' hg hm hy0 (y := 0) (k := k), add_zero]
  have hmiddle : Q.classOf (hc k) (hc k') ((segPath (B.stripMap hε hε' hg k)
      ((k : ℝ) / 2 + 1 / 4, (a : ℝ)) ((m : ℝ) / 2, (a : ℝ)) (hmid k) hz).trans
        (segPath (B.stripMap hε hε' hg k') _ _ hz' (hmid k'))) =
      (Q.sideClass k m)⁻¹ * Q.sideClass k' m := by
    rw [eq_inv_mul_iff_mul_eq, ← B.classOf_side hε hε' hg hQ hm a h0 hz (hc k),
      ← B.classOf_side hε hε' hg hQ hm' a h0 hz' (hc k'), ← Q.classOf_trans]
    refine Q.classOf_congr ?_
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (segPath
      (B.stripMap hε hε' hg k) ((m : ℝ) / 2, (a : ℝ)) _ hz (hmid k))), segPath_trans, segPath_self,
      Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans]
  have hstart := B.classOf_middle hε hε' hg hQ k n (2 * a) hx (by rw [e]; exact hmid k) hxb (hc k)
  have hend := B.classOf_middle hε hε' hg hQ k' (2 * a) n' (by rw [e]; exact hmid k') hy (hc k') hyb
  simp only [e] at hstart hend
  rw [show 2 * a / 2 = a by omega] at hstart hend
  rw [mul_assoc (Q.turnClass k ^ _), ← hmiddle, ← hstart, ← hend, ← Q.classOf_trans,
    ← Q.classOf_trans]
  refine Q.classOf_congr ?_
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
  rw [segPath_trans, ← Path.Homotopic.Quotient.trans_assoc, segPath_trans]

include hQ in
/-- **Strip words.** A closed curve that runs in the pieces `G j` through the strips `k j`, from
the sides `m j` near the heights `a j`, is represented by the inverse product of their words. -/
theorem representsLoop_strips {c : C(Circle, ↥(B.height ε ⁻¹' {midValue}))}
    (γ : C(ℝ, ↥(B.height ε ⁻¹' {midValue})))
    (hc : ∀ t : unitInterval, c (Circle.exp (2 * π * t)) = γ t) {N : ℕ} {τ : ℕ → ℝ} (h0 : τ 0 = 0)
    (hN : τ N = 1) {k m a : ℕ → ℤ} {y : ℕ → ℝ} (hy : ∀ j ≤ N, |y j| < 1 / 4)
    (hm : ∀ j < N, (m j = k j ∨ m j = k j + 1) ∧ (m (j + 1) = k j ∨ m (j + 1) = k j + 1))
    (hmN : m N % 2 = m 0 % 2) (hyN : y N = y 0) {G : ℕ → ℝ → ℝ × ℝ}
    (hG : ∀ j < N, ContinuousOn (G j) (uIcc (τ j) (τ (j + 1))))
    (hGγ : ∀ j < N, ∀ t ∈ uIcc (τ j) (τ (j + 1)), γ t = B.stripMap hε hε' hg (k j) (G j t))
    (hG0 : ∀ j < N, G j (τ j) = ((m j : ℝ) / 2, a j + y j))
    (hG1 : ∀ j < N, G j (τ (j + 1)) = ((m (j + 1) : ℝ) / 2, a (j + 1) + y (j + 1))) :
    FundamentalGroup.RepresentsLoop ((List.range N).map fun j =>
      Q.pieceWord (k j) (m j) (m (j + 1)) (a (j + 1) - a j)).prod⁻¹ c := by
  have hN0 : 0 < N := Nat.pos_of_ne_zero fun h => by rw [h, h0] at hN; exact zero_ne_one hN
  have hx0 : ∀ j < N, B.stripMap hε hε' hg 0 (((m j % 2 : ℤ) : ℝ) / 2, y j) = γ (τ j) := by
    intro j hj
    rw [hGγ j hj _ left_mem_uIcc, hG0 j hj, B.stripMap_side hε hε' hg (hm j hj).1 (hy j hj.le)]
  have hx : ∀ j ≤ N, B.stripMap hε hε' hg 0 (((m j % 2 : ℤ) : ℝ) / 2, y j) = γ (τ j) := by
    intro j hj
    rcases hj.lt_or_eq with hj | rfl
    · exact hx0 j hj
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [hGγ i i.lt_succ_self _ right_mem_uIcc, hG1 i i.lt_succ_self,
        B.stripMap_side hε hε' hg (hm i i.lt_succ_self).2 (hy _ le_rfl)]
  refine Q.representsLoop_chain γ hc h0 hN
    (fun j hj => B.sidePath hε hε' hg hQ (m j) (hx j hj)) (fun t => ?_) fun j hj => ?_
  · simp only [sidePath, segPath_apply, hmN, hyN]
  have ha0 : B.stripMap hε hε' hg (k j) ((m j : ℝ) / 2, a j + y j) = γ (τ j) := by
    rw [← hG0 j hj, ← hGγ j hj _ left_mem_uIcc]
  have ha1 : B.stripMap hε hε' hg (k j) ((m (j + 1) : ℝ) / 2, a (j + 1) + y (j + 1)) =
      γ (τ (j + 1)) := by
    rw [← hG1 j hj, ← hGγ j hj _ right_mem_uIcc]
  rw [← B.classOf_piece hε hε' hg hQ (hm j hj).1 (hm j hj).2 (hy j hj.le) (hy (j + 1) hj) ha0 ha1
    (hx j hj.le) (hx (j + 1) hj)]
  refine Q.classOf_congr ?_
  -- on the piece the curve is the image of its lift
  let P : C(ℝ, ℝ × ℝ) := ⟨fun t => G j (projIcc _ _ inf_le_sup t),
    (hG j hj).comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun t =>
      (projIcc _ _ inf_le_sup t).2⟩
  have hP : ∀ t ∈ uIcc (τ j) (τ (j + 1)), P t = G j t := fun t ht => by
    show G j (projIcc _ _ inf_le_sup t) = _
    rw [projIcc_of_mem inf_le_sup ht]
  have e : segPath γ (τ j) (τ (j + 1)) rfl rfl =
      segPath ((B.stripMap hε hε' hg (k j)).comp P) (τ j) (τ (j + 1))
        (by simp [hP _ left_mem_uIcc, ← hGγ j hj _ left_mem_uIcc])
        (by simp [hP _ right_mem_uIcc, ← hGγ j hj _ right_mem_uIcc]) := by
    refine segPath_congr fun t ht => ?_
    have hmem : AffineMap.lineMap (τ j) (τ (j + 1)) t ∈ uIcc (τ j) (τ (j + 1)) :=
      segment_eq_uIcc (τ j) (τ (j + 1)) ▸ segment_eq_image_lineMap ℝ (τ j) (τ (j + 1)) ▸
        ⟨t, ht, rfl⟩
    show γ _ = B.stripMap hε hε' hg (k j) (P _)
    rw [hP _ hmem, hGγ j hj _ hmem]
  have e' : Path.Homotopic.Quotient.mk (segPath γ (τ j) (τ (j + 1)) rfl rfl) =
      Path.Homotopic.Quotient.mk (segPath (B.stripMap hε hε' hg (k j))
        ((m j : ℝ) / 2, a j + y j) ((m (j + 1) : ℝ) / 2, a (j + 1) + y (j + 1)) ha0 ha1) := by
    rw [e, segPath_comp]
    simp only [hP _ left_mem_uIcc, hP _ right_mem_uIcc, hG0 j hj, hG1 j hj]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, e']

include hε hε' in
/-- Over a strip the chart is its sheet. -/
theorem stripMap_liftPoint {k : ℤ} {z : ℂ} (hz : z ∉ spots)
    (hk : z.re ∈ Icc ((k : ℝ) / 2) ((k + 1) / 2)) :
    (B.stripMap hε hε' hg k (liftPoint z) : M) = B.levelChart hg z := by
  rw [B.stripMap_of_mem hε hε' hg (q := liftPoint z) hk, sheetPoint, levelChart,
    hg.sheet_eq_fullSheet (stripSheet_spec k) (stripSheet_mul_sin hk) (liftPoint_notMem hz)]

include hε hε' in
/-- Two places of one point of the chart are on sides of one parity, equally near the whole
heights over their integral parts. -/
theorem side_eq_of_levelChart_eq {z w : ℂ} (hz : z ∉ spots) (hw : w ∉ spots)
    (h : B.levelChart hg z = B.levelChart hg w) {i j : ℤ} (hi : z.re = i / 2) (hj : w.re = j / 2) :
    j % 2 = i % 2 ∧ (liftPoint w).2 - ((⌊w.im⌋ + 1 : ℤ) : ℝ) =
      (liftPoint z).2 - ((⌊z.im⌋ + 1 : ℤ) : ℝ) := by
  obtain ⟨p, q, rfl⟩ := (B.levelChart_eq_iff hε hε' hg hz hw).1 h
  have h1 : j = i + 2 * p := by
    have h2 : (z + ((p : ℂ) + q * Complex.I)).re = z.re + p := by simp
    rw [h2, hi] at hj
    exact_mod_cast (show (j : ℝ) = i + 2 * p by linarith)
  have h2 : (z + ((p : ℂ) + q * Complex.I)).im = z.im + q := by simp
  refine ⟨by rw [h1, Int.add_mul_emod_self_left], ?_⟩
  rw [liftPoint_add_int hz, h2, Int.floor_add_intCast]
  push_cast
  ring

include hε hε' hQ in
/-- **The word of a closed curve of the chart.** Its pieces run in the strips `k j` between the
sides `m j`, and `a j` is one more than the integral part of the height there. -/
theorem representsLoop_levelChart {c : C(Circle, ↥(B.height ε ⁻¹' {midValue}))} {γ : ℝ → ℂ}
    (hγ : Continuous γ) (hoff : ∀ t, γ t ∉ spots)
    (hc : ∀ t : unitInterval, (c (Circle.exp (2 * π * t)) : M) = B.levelChart hg (γ t)) {N : ℕ}
    {τ : ℕ → ℝ} (h0 : τ 0 = 0) (hN : τ N = 1) {k m a : ℕ → ℤ}
    (hre : ∀ j ≤ N, (γ (τ j)).re = m j / 2) (ha : ∀ j ≤ N, a j = ⌊(γ (τ j)).im⌋ + 1)
    (hm : ∀ j < N, (m j = k j ∨ m j = k j + 1) ∧ (m (j + 1) = k j ∨ m (j + 1) = k j + 1))
    (hk : ∀ j < N, ∀ t ∈ uIcc (τ j) (τ (j + 1)),
      (γ t).re ∈ Icc ((k j : ℝ) / 2) ((k j + 1) / 2)) :
    FundamentalGroup.RepresentsLoop ((List.range N).map fun j =>
      Q.pieceWord (k j) (m j) (m (j + 1)) (a (j + 1) - a j)).prod⁻¹ c := by
  let γL : C(ℝ, ↥(B.height ε ⁻¹' {midValue})) :=
    ⟨fun t => ⟨B.levelChart hg (γ t), (B.levelChart_mem hε hε' hg (hoff t)).1⟩,
      (continuous_iff_continuousAt.2 fun t =>
        (B.continuousAt_levelChart hε hε' hg (hoff t)).comp hγ.continuousAt).subtype_mk _⟩
  have hc' : ∀ t : unitInterval, c (Circle.exp (2 * π * t)) = γL t := fun t =>
    Subtype.ext (hc t)
  have hclose : B.levelChart hg (γ (τ 0)) = B.levelChart hg (γ (τ N)) := by
    have e0 := hc 0
    have e1 := hc 1
    rw [h0, hN]
    simp only [Icc.coe_zero, mul_zero, Circle.exp_zero, Icc.coe_one, mul_one,
      Circle.exp_two_pi] at e0 e1
    rw [← e0, ← e1]
  obtain ⟨hmN, hyN⟩ :=
    B.side_eq_of_levelChart_eq hε hε' hg (hoff _) (hoff _) hclose (hre 0 N.zero_le) (hre N le_rfl)
  refine B.representsLoop_strips hε hε' hg hQ γL hc' h0 hN
    (y := fun j => (liftPoint (γ (τ j))).2 - a j) (G := fun _ t => liftPoint (γ t))
    (fun j hj => ?_) hm hmN ?_ (fun j _ => ?_)
    (fun j hj t ht => Subtype.ext (B.stripMap_liftPoint hε hε' hg (hoff t) (hk j hj t ht)).symm)
    (fun j hj => ?_) fun j hj => ?_
  · rw [ha j hj]
    exact abs_liftPoint_sub_lt (hoff _) (hre j hj)
  · show (liftPoint (γ (τ N))).2 - (a N : ℝ) = (liftPoint (γ (τ 0))).2 - (a 0 : ℝ)
    rw [ha N le_rfl, ha 0 N.zero_le, hyN]
  · exact (continuous_iff_continuousAt.2 fun t =>
      (continuousAt_liftPoint (hoff t)).comp hγ.continuousAt).continuousOn
  · exact Prod.ext (hre j hj.le) (by simp)
  · exact Prod.ext (hre (j + 1) hj) (by simp)

end Manifold3.SeifertBlocks

end
