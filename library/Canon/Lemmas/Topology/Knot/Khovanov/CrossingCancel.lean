import Canon.Topology.Knot.Khovanov.Functor.Quantum
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# A crossing stacked on its opposite

The negative crossing stacked on the positive one is isotopic to two vertical strands: the second
Reidemeister move for the tangles `Khovanov.Tangle.crossingPos` and
`Khovanov.Tangle.crossingNeg`.

## Main results

* `Khovanov.Tangle.exists_crossing_cancel`: the stack exists and has the class of vertical strands.
-/

noncomputable section

open Set
open scoped ContDiff

namespace Khovanov.Tangle

/-- Two strands from each bottom end to the top end above it. -/
def parallelSkeleton : TangleSkeleton := TangleSkeleton.mk 0 2 2 2
  ((Equiv.prodComm _ _).trans <| (Equiv.boolProdEquivSum _).trans (Equiv.sumComm _ _))

/-- How far the strand that starts on the left has moved right at the parameter `t`, when `a` times
the full way is gone and come back. -/
def bump (a t : ℝ) : ℝ := a * (step (2 * t) - step (2 * t - 1))

/-- The strand of two parallel strands that are pushed over one another `a` of the way. -/
def bumpArc (a : ℝ) (j : Fin 2) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  if j = 0 then !₂[1 + bump a t, -(bump a t * (1 - bump a t)), 2 * t]
  else !₂[2 - bump a t, bump a t * (1 - bump a t), 2 * t]

theorem step_of_le {t : ℝ} (h : t ≤ 1 / 3) : step t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem step_of_ge {t : ℝ} (h : 2 / 3 ≤ t) : step t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem bump_mem {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (t : ℝ) : bump a t ∈ Icc (0 : ℝ) 1 := by
  have h0 : ∀ x, 0 ≤ step x := fun x => Real.smoothTransition.nonneg _
  have h1 : ∀ x, step x ≤ 1 := fun x => Real.smoothTransition.le_one _
  have : 0 ≤ step (2 * t) - step (2 * t - 1) ∧ step (2 * t) - step (2 * t - 1) ≤ 1 := by
    rcases le_total (2 * t - 1) (1 / 3) with h | h
    · rw [step_of_le h, sub_zero]; exact ⟨h0 _, h1 _⟩
    · rw [step_of_ge (show 2 / 3 ≤ 2 * t by linarith)]
      exact ⟨sub_nonneg.2 (h1 _), by linarith [h0 (2 * t - 1)]⟩
  exact ⟨mul_nonneg ha.1 this.1, mul_le_one₀ ha.2 this.1 this.2⟩

theorem contDiff_bump {f : ℝ × ℝ → ℝ} {g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun p => bump (f p) (g p) := by
  have hs : ContDiff ℝ ∞ step :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  exact hf.mul ((hs.comp (contDiff_const.mul hg)).sub
    (hs.comp ((contDiff_const.mul hg).sub contDiff_const)))

theorem contDiff_bumpArc {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (j : Fin 2) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => bumpArc (f p.1) j p.2 := by
  have hb := contDiff_bump (hf.comp contDiff_fst) (contDiff_snd (E := ℝ))
  simp only [Function.comp_apply] at hb
  fin_cases j <;> refine contDiff_euclidean.2 fun i => ?_ <;> fin_cases i <;>
    simp only [bumpArc, Fin.zero_eta, Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte,
      Fin.reduceFinMk, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] <;> fun_prop

theorem bumpArc_two (a : ℝ) (j : Fin 2) (t : ℝ) : bumpArc a j t 2 = 2 * t := by
  fin_cases j <;> simp [bumpArc]

theorem bumpArc_inj {a : ℝ} {j j' : Fin 2} {t t' : ℝ} (h : bumpArc a j t = bumpArc a j' t') :
    j = j' ∧ t = t' := by
  obtain rfl : t = t' := by
    have := congrArg (· 2) h
    simp only [bumpArc_two] at this
    linarith
  refine ⟨?_, rfl⟩
  have hx := congrArg (· 0) h
  have hy := congrArg (· 1) h
  fin_cases j <;> fin_cases j' <;> simp [bumpArc] at hx hy ⊢ <;>
  · have hb : bump a t = 1 / 2 := by linarith
    rw [hb] at hy
    norm_num at hy

theorem bumpArc_end (a : ℝ) (j : Fin 2) (b : Bool) :
    bumpArc a j (if b then 1 else 0) = !₂[((j : ℕ) : ℝ) + 1, 0, if b then 2 else 0] := by
  have e0 : bump a 0 = 0 := by
    rw [bump, step_of_le (by norm_num), step_of_le (by norm_num), sub_self, mul_zero]
  have e1 : bump a 1 = 0 := by
    rw [bump, step_of_ge (by norm_num), step_of_ge (by norm_num), sub_self, mul_zero]
  fin_cases j <;> cases b <;> simp [bumpArc, e0, e1] <;> norm_num

theorem bumpArc_mem {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (j : Fin 2) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    bumpArc a j t ∈ tangleBoxInterior 3 2 := by
  obtain ⟨h0, h1⟩ := bump_mem ha t
  obtain ⟨t0, t1⟩ := ht
  have hq : bump a t * (1 - bump a t) ≤ 1 / 4 := by nlinarith [sq_nonneg (bump a t - 1 / 2)]
  have hq0 := mul_nonneg h0 (sub_nonneg.2 h1)
  fin_cases j <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    simp only [bumpArc, Fin.zero_eta, Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte,
      PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    linarith

theorem contDiff_bumpArc_const (a : ℝ) (j : Fin 2) : ContDiff ℝ ∞ (bumpArc a j) :=
  (contDiff_bumpArc (f := fun _ => a) contDiff_const j).comp
    (f := fun t : ℝ => ((0 : ℝ), t)) (contDiff_const.prodMk contDiff_id)

theorem deriv_bumpArc_ne_zero (a : ℝ) (j : Fin 2) (t : ℝ) : deriv (bumpArc a j) t ≠ 0 := fun h => by
  have d := (PiLp.hasFDerivAt_apply 2 (bumpArc a j t) 2).comp_hasDerivAt t
    (((contDiff_bumpArc_const a j).differentiable
      (WithTop.coe_ne_zero.2 ENat.top_ne_zero)) t).hasDerivAt
  rw [h, map_zero] at d
  have h2 : HasDerivAt (fun t => bumpArc a j t 2) 2 t := by
    simp only [bumpArc_two]
    simpa using (hasDerivAt_id t).const_mul 2
  exact two_ne_zero (h2.unique d)

theorem endX_mem (k : Fin 2) : ((k : ℕ) : ℝ) + 1 ∈ Ioo (0 : ℝ) 3 := by
  have : ((k : ℕ) : ℝ) < 2 := by exact_mod_cast k.isLt
  exact ⟨by positivity, by linarith⟩

/-- Two strands from bottom to top in the box of width `3` and height `2`, pushed over one another
`a` of the way and back: the left one stays in front. -/
def bumpTangle {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) : _root_.Tangle parallelSkeleton where
  width := 3
  height := 2
  width_pos := by norm_num
  height_pos := two_pos
  circ i := i.elim0
  arc := bumpArc a
  circ_contDiff i := i.elim0
  arc_contDiff := contDiff_bumpArc_const a
  circ_deriv_ne_zero i := i.elim0
  arc_deriv_ne_zero j t _ := deriv_bumpArc_ne_zero a j t
  injective := by
    rintro (⟨i, _⟩ | ⟨j, t, _⟩) (⟨i', _⟩ | ⟨j', t', _⟩) h
    · exact i.elim0
    · exact i.elim0
    · exact i'.elim0
    obtain ⟨rfl, rfl⟩ := bumpArc_inj h
    rfl
  topX k := ((k : Fin 2) : ℕ) + 1
  bottomX k := ((k : Fin 2) : ℕ) + 1
  topX_strictMono a b h := by
    simpa only [add_lt_add_iff_right, Nat.cast_lt, Fin.val_fin_lt] using h
  bottomX_strictMono a b h := by
    simpa only [add_lt_add_iff_right, Nat.cast_lt, Fin.val_fin_lt] using h
  topX_mem := endX_mem
  bottomX_mem := endX_mem
  arc_end j b := by
    cases b
    · exact bumpArc_end a j false
    · exact bumpArc_end a j true
  circ_mem i := i.elim0
  arc_mem j _ ht := bumpArc_mem ha j ht

/-- At `a = 0` the strands are vertical. -/
theorem image_bumpTangle_zero :
    (bumpTangle (a := 0) (left_mem_Icc.2 zero_le_one)).image =
      vert (fun k : Fin 2 => ((k : ℕ) : ℝ) + 1) 2 := by
  ext x
  simp only [_root_.Tangle.image, vert, mem_range, mem_iUnion, mem_image]
  have e : ∀ (j : Fin 2) (t : ℝ), bumpArc 0 j t = !₂[((j : ℕ) : ℝ) + 1, 0, 2 * t] := fun j t => by
    fin_cases j <;> simp [bumpArc, bump] <;> norm_num
  constructor
  · rintro ⟨⟨i, _⟩ | ⟨j, t, ht⟩, rfl⟩
    · exact i.elim0
    · exact ⟨j, 2 * t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, (e j t).symm⟩
  · rintro ⟨j, z, hz, rfl⟩
    exact ⟨.inr (j, ⟨z / 2, by constructor <;> linarith [hz.1, hz.2]⟩),
      (e j (z / 2)).trans (by rw [mul_div_cancel₀ z two_ne_zero])⟩

/-- The unit tangent of a reparametrised curve. -/
theorem unitTangent_reparam {f g : ℝ → EuclideanSpace ℝ (Fin 3)} {c d t : ℝ}
    {v : EuclideanSpace ℝ (Fin 3)} (hc : 0 < c)
    (hf : Differentiable ℝ f) (h : ∀ᶠ u in nhds t, g u = f (c * u + d) + v) :
    _root_.Tangle.unitTangent g t =
      ((_root_.Tangle.unitTangent f (c * t + d)).1 + v,
        (_root_.Tangle.unitTangent f (c * t + d)).2) := by
  have hd : deriv g t = c • deriv f (c * t + d) := by
    rw [Filter.EventuallyEq.deriv_eq h, deriv_add_const]
    have h1 : HasDerivAt (fun u => c * u + d) c t := by
      simpa using ((hasDerivAt_id t).const_mul c).add_const d
    exact ((hf _).hasDerivAt.scomp t h1).deriv
  simp only [_root_.Tangle.unitTangent, hd, h.self_of_nhds, norm_smul, Real.norm_eq_abs,
    abs_of_pos hc, smul_smul]
  congr 2
  rw [mul_inv, mul_assoc, mul_comm _ c, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

theorem contDiff_slant (x₀ d ζ : ℝ) : ContDiff ℝ ∞ (slant x₀ d ζ) := by
  have hs : ContDiff ℝ ∞ step :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  exact contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp only [slant, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> fun_prop

/-- At `a = 1` the strands are the negative crossing on top of the positive one. -/
theorem isStack_bumpTangle_one :
    crossingNeg.IsStack crossingPos (bumpTangle (a := 1) (right_mem_Icc.2 zero_le_one)) := by
  refine ⟨rfl, rfl, show (2 : ℝ) = 1 + 1 by norm_num, ?_⟩
  have lo : ∀ (j : Fin 2) (t : ℝ), t ≤ 1 / 2 →
      _root_.Tangle.unitTangent (bumpArc 1 j) t =
        _root_.Tangle.unitTangent (![slant 1 1 (-1), slant 2 (-1) (- -1)] j) (2 * t) := by
    intro j t ht
    rw [unitTangent_reparam (f := ![slant 1 1 (-1), slant 2 (-1) (- -1)] j) (c := 2) (d := 0)
      (v := 0) two_pos ?_ ?_]
    · simp
    · fin_cases j <;> exact (contDiff_slant _ _ _).differentiable (WithTop.coe_ne_zero.2
        ENat.top_ne_zero)
    · filter_upwards [eventually_lt_nhds (show t < 2 / 3 by linarith)] with u hu
      have e : bump 1 u = step (2 * u) := by rw [bump, step_of_le (t := 2 * u - 1) (by linarith)]; ring
      fin_cases j <;> ext i <;> fin_cases i <;> simp [bumpArc, slant, e] <;> ring
  have hi : ∀ (j : Fin 2) (t : ℝ), 1 / 2 ≤ t →
      _root_.Tangle.unitTangent (bumpArc 1 j) t =
        (fun q => (q.1 + !₂[0, 0, 1], q.2))
          (_root_.Tangle.unitTangent (![slant 1 1 1, slant 2 (-1) (-1)] (Fin.rev j))
            (2 * t + -1)) := by
    intro j t ht
    rw [unitTangent_reparam (f := ![slant 1 1 1, slant 2 (-1) (-1)] (Fin.rev j)) (c := 2)
      (d := -1) (v := !₂[0, 0, 1]) two_pos ?_ ?_]
    · fin_cases j <;> exact (contDiff_slant _ _ _).differentiable (WithTop.coe_ne_zero.2
        ENat.top_ne_zero)
    · filter_upwards [eventually_gt_nhds (show 1 / 3 < t by linarith)] with u hu
      have e : bump 1 u = 1 - step (2 * u + -1) := by
        rw [bump, step_of_ge (t := 2 * u) (by linarith)]; ring_nf
      fin_cases j <;> ext i <;> fin_cases i <;> simp [bumpArc, slant, e] <;> ring
  simp only [_root_.Tangle.orientedImage]
  ext q
  simp only [mem_union, mem_image, mem_iUnion, mem_range]
  constructor
  · rintro (⟨i, _⟩ | ⟨j, t, ht, rfl⟩)
    · exact i.elim0
    · rcases le_total t (1 / 2) with h | h
      · exact .inr (.inr ⟨j, 2 * t, ⟨by linarith [ht.1], by linarith⟩, (lo j t h).symm⟩)
      · exact .inl ⟨_, .inr ⟨Fin.rev j, 2 * t + -1, ⟨by linarith, by linarith [ht.2]⟩, rfl⟩,
          (hi j t h).symm⟩
  · rintro (⟨_, ⟨i, _⟩ | ⟨j, t, ht, rfl⟩, rfl⟩ | ⟨i, _⟩ | ⟨j, t, ht, rfl⟩)
    · exact i.elim0
    · refine .inr ⟨Fin.rev (n := 2) j, (t + 1) / 2,
        ⟨by linarith [ht.1], by linarith [ht.2]⟩, (hi _ _ (by linarith [ht.1])).trans ?_⟩
      exact congrArg₂ (fun (i : Fin 2) r =>
        (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
          (q.1 + !₂[0, 0, (1 : ℝ)], q.2))
          (_root_.Tangle.unitTangent (![slant 1 1 1, slant 2 (-1) (-1)] i) r))
        (Fin.rev_rev _) (show 2 * ((t + 1) / 2) + -1 = t by ring)
    · exact i.elim0
    · refine .inr ⟨j, t / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩,
        (lo j _ (by linarith [ht.2])).trans ?_⟩
      rw [mul_div_cancel₀ t two_ne_zero]
      rfl

/-- **The second Reidemeister move.** The negative crossing can be stacked on the positive one,
and the class of the stack is that of two vertical strands. -/
theorem exists_crossing_cancel :
    ∃ (X : TangleSkeleton) (hX : X.bottom = 2 ∧ X.top = 2) (h v : _root_.Tangle X),
      crossingNeg.IsStack crossingPos h ∧ v.image = vert v.bottomX v.height ∧
        Tangle.mk hX h = Tangle.mk hX v := by
  refine ⟨parallelSkeleton, ⟨rfl, rfl⟩, _, _, isStack_bumpTangle_one, image_bumpTangle_zero, ?_⟩
  refine congrArg (fun c => Quot.mk _ (⟨⟨parallelSkeleton, rfl, rfl⟩, c⟩ : Rep 2 2)) (Quot.sound ?_)
  have hm : ∀ u, 1 - Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨sub_nonneg.2 (Real.smoothTransition.le_one u),
      sub_le_self _ (Real.smoothTransition.nonneg u)⟩
  refine ⟨fun u => bumpTangle (hm u), ?_, ?_, fun i => i.elim0, fun j => ?_⟩
  · simp only [Real.smoothTransition.zero, sub_zero]
  · simp only [Real.smoothTransition.one, sub_self]
  · exact contDiff_bumpArc (contDiff_const.sub Real.smoothTransition.contDiff) j

end Khovanov.Tangle
