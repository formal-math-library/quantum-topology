/-
The blackboard numbers of a tangle as linking integrals with the push-off at an explicit depth.
-/
import Canon.Lemmas.Tangle.BoardInvariance

/-!
# The blackboard number at an explicit depth

The blackboard number of a component of a tangle is the linking integral of the component with
its push-off by a small distance `h` towards the viewer, divided by `4π`. This file says how
small: `h` works as soon as no point of the component lies in front of another point of it at a
depth in `(0, h]`.

* `TangleB.depthLinking T κ h`: the linking integral of the component `κ` with its push-off by
  `h` in the direction `(0, -1, 0)`.
* `TangleB.NoPairAt T κ h`: no point of the component `κ` lies at the depth `h` in front of
  another one.
* `TangleB.boardNumber_eq_depthLinking`: the blackboard number is `depthLinking T κ h / (4π)` if
  there is no pair at the depths of `(0, h]`.
* `TangleB.depthLinking_eq_of_forall_noPairAt`: the integral is constant along a segment of times
  and depths that meets no pair; the projections need not be immersions.
* `TangleB.exists_int_depthLinking`: the integral is an integer multiple of `4π` at a depth
  without pair.
-/

open Set
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

/-- The linking integral of the component `κ` of a tangle with its push-off by `h` towards the
viewer, that is, in the direction `(0, -1, 0)`: for an arc the linking integral
`GaussLinking.pushLinking` of the arc with its closed-up push-off, for a closed component the
Gauss linking integral of the component with its push-off. -/
noncomputable def depthLinking (T : TangleB a c) (κ : Fin a ⊕ Fin c) (h : ℝ) : ℝ :=
  Sum.elim (fun i => GaussLinking.pushLinking (T.arc i) (fun _ => (0, -1, 0)) h)
    (fun j => GaussLinking.gaussLinking 1 (T.circle j)
      fun t => T.circle j t + h • ((0, -1, 0) : ℝ × ℝ × ℝ)) κ

/-- No point of the component `κ` of the tangle lies at the depth `h` in front of another one:
no two points of the component, at parameters of its parameter set, differ by `h` times the
vector `(0, -1, 0)`. -/
def NoPairAt (T : TangleB a c) (κ : Fin a ⊕ Fin c) (h : ℝ) : Prop :=
  ∀ s ∈ familyDomain κ, ∀ t ∈ familyDomain κ,
    T.comp κ s ≠ T.comp κ t + h • ((0, -1, 0) : ℝ × ℝ × ℝ)

/-- A point of an arc of a tangle on the vertical line of the plane of the diagram through an
end point of the arc is that end point. -/
theorem arc_eq_of_proj_eq_end (T : TangleB a c) (i : Fin a) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {e : ℝ} (he : e = 0 ∨ e = 1) (h1 : (T.arc i t).1 = (T.arc i e).1)
    (h3 : (T.arc i t).2.2 = (T.arc i e).2.2) : t = e := by
  have hy : ∀ {s : ℝ}, s = 0 ∨ s = 1 → (T.arc i s).2.1 = 0 := by
    rintro s (rfl | rfl)
    · exact (T.arc_zero_mem i).2.2.1
    · exact (T.arc_one_mem i).2.2.1
  have hem : e ∈ Icc (0 : ℝ) 1 := by rcases he with rfl | rfl <;> simp
  have ht01 : t = 0 ∨ t = 1 := by
    rcases T.arc_end_snd_snd i he with h | h
    · exact T.eq_zero_or_eq_one_of_arc_snd_snd_eq_zero i ht (h3.trans h)
    · exact T.eq_zero_or_eq_one_of_arc_snd_snd_eq_height i ht (h3.trans h)
  exact (T.arc_injective i i t ht e hem
    (Prod.ext h1 (Prod.ext ((hy ht01).trans (hy he).symm) h3))).2

/-- The closed-up push-off of an arc of a tangle by `h > 0` towards the viewer is clear of the
arc if no point of the arc lies at the depth `h` in front of another one. -/
theorem pushClear_of_noPairAt (T : TangleB a c) (i : Fin a) {h : ℝ} (hh : 0 < h)
    (hne : T.NoPairAt (Sum.inl i) h) :
    GaussLinking.PushClear (T.arc i) (fun _ => (0, -1, 0)) h := by
  intro s
  have hpm : GaussLinking.closeParam s ∈ Icc (0 : ℝ) 1 := GaussLinking.closeParam_mem_Icc s
  have hom : GaussLinking.closeOffset s ∈ Icc (0 : ℝ) 1 := GaussLinking.closeOffset_mem_Icc s
  have hq : GaussLinking.closeUp (-3) (fun t => T.arc i t + h • ((0, -1, 0) : ℝ × ℝ × ℝ)) s =
      T.arc i (GaussLinking.closeParam s) + h • ((0, -1, 0) : ℝ × ℝ × ℝ) +
        (0, -3 * GaussLinking.closeOffset s, 0) := rfl
  rw [hq]
  have coords : ∀ {P Q : ℝ × ℝ × ℝ}, P = Q → P.1 = Q.1 ∧ P.2.1 = Q.2.1 ∧ P.2.2 = Q.2.2 :=
    fun hPQ => ⟨congrArg Prod.fst hPQ, congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) hPQ,
      congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) hPQ⟩
  refine ⟨fun t ht heq => ?_, fun e he l hl heq => ?_⟩
  · rcases GaussLinking.closeOffset_or_closeParam s with h0 | h1 | hp0 | hp1
    · -- on the push-off itself
      rw [h0] at heq
      refine hne t ht _ hpm ?_
      show T.arc i t = T.arc i (GaussLinking.closeParam s) + h • ((0, -1, 0) : ℝ × ℝ × ℝ)
      rw [← heq]
      simp
    · -- on the translate of the push-off
      obtain ⟨-, e2, -⟩ := coords heq
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        mul_neg, mul_one, h1] at e2
      have h2 := T.arc_snd_fst_mem_Ioo i hpm
      have h3 := T.arc_snd_fst_mem_Ioo i ht
      linarith [h2.2, h3.1]
    · -- on the straight piece through the first end point
      obtain ⟨e1, e2, e3⟩ := coords heq
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        mul_zero, add_zero, mul_neg, mul_one, hp0] at e1 e2 e3
      rw [T.arc_eq_of_proj_eq_end i ht (Or.inl rfl) e1.symm e3.symm] at e2
      linarith [hom.1]
    · -- on the straight piece through the second end point
      obtain ⟨e1, e2, e3⟩ := coords heq
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        mul_zero, add_zero, mul_neg, mul_one, hp1] at e1 e2 e3
      rw [T.arc_eq_of_proj_eq_end i ht (Or.inr rfl) e1.symm e3.symm] at e2
      linarith [hom.1]
  · obtain ⟨e1, e2, e3⟩ := coords heq
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      mul_zero, add_zero, mul_neg, mul_one] at e1 e2 e3
    rw [T.arc_eq_of_proj_eq_end i hpm he e1 e3] at e2
    linarith [hom.1]

/-- **The blackboard number at an explicit depth.** For a tangle whose projection is an
immersion, the blackboard number of a component is the linking integral of the component with
its push-off by `h` towards the viewer, divided by `4π`, as soon as no point of the component
lies in front of another one at a depth in `(0, h]`. -/
theorem boardNumber_eq_depthLinking {T : TangleB a c} (hT : T.IsProjImmersed)
    {κ : Fin a ⊕ Fin c} {h : ℝ} (hh : 0 < h) (hne : ∀ ε ∈ Ioc (0 : ℝ) h, T.NoPairAt κ ε) :
    boardNumber T κ = T.depthLinking κ h / (4 * Real.pi) := by
  rw [boardNumber_of_isProjImmersed hT]
  cases κ with
  | inl i =>
    refine FramedTangleB.framingNumber_eq_of_forall hh fun ε hε => ?_
    have hσ : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
    have key := GaussLinking.pushLinking_eq_of_path (c := fun _ => T.arc i)
      (v := fun _ _ => (0, -1, 0)) (p := fun _ => 0)
      (e := fun τ => ε + Real.smoothTransition τ * (h - ε))
      (((T.arc_contDiff i).of_le (by exact_mod_cast le_top)).comp contDiff_snd) contDiff_const
      contDiff_const (contDiff_const.add (hσ.mul contDiff_const))
      (fun τ => by
        have h0 := Real.smoothTransition.nonneg τ
        have h1 := Real.smoothTransition.le_one τ
        have hpos : 0 < ε + Real.smoothTransition τ * (h - ε) := by nlinarith [hε.1, hε.2]
        exact T.pushClear_of_noPairAt i hpos (hne _ ⟨hpos, by nlinarith [hε.1, hε.2]⟩)) 0 1
    simp only [Real.smoothTransition.zero, Real.smoothTransition.one, zero_mul, add_zero,
      one_mul, add_sub_cancel] at key
    exact congrArg (· / (4 * Real.pi)) key
  | inr j =>
    exact FramedTangleB.selfLinking_eq_pushOffLinking _ j hh
      fun ε hε s t => hne ε hε s (mem_univ s) t (mem_univ t)

/-- **The linking integral with the push-off along a segment of times and depths.** Along a
smooth family of tangles, the linking integral of a component with its push-off is the same at
the two ends of a segment of times and positive depths, if at no point of the segment a point
of the component lies in front of another one at that depth. The projections need not be
immersions. -/
theorem depthLinking_eq_of_forall_noPairAt {G : ℝ → TangleB a c} (hG : IsSmoothFamily G)
    {κ : Fin a ⊕ Fin c} {u u' h h' : ℝ} (hh : 0 < h) (hh' : 0 < h')
    (hne : ∀ τ ∈ Icc (0 : ℝ) 1, (G (u + τ * (u' - u))).NoPairAt κ (h + τ * (h' - h))) :
    (G u).depthLinking κ h = (G u').depthLinking κ h' := by
  cases κ with
  | inl i =>
    have hσ : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
    have key := GaussLinking.pushLinking_eq_of_path (c := fun v => (G v).arc i)
      (v := fun _ _ => (0, -1, 0)) (p := fun τ => u + Real.smoothTransition τ * (u' - u))
      (e := fun τ => h + Real.smoothTransition τ * (h' - h))
      ((hG.2.2.1 i).of_le (by exact_mod_cast le_top)) contDiff_const
      (contDiff_const.add (hσ.mul contDiff_const)) (contDiff_const.add (hσ.mul contDiff_const))
      (fun τ => by
        have h0 := Real.smoothTransition.nonneg τ
        have h1 := Real.smoothTransition.le_one τ
        have hpos : 0 < h + Real.smoothTransition τ * (h' - h) := by
          rcases h0.eq_or_lt with h00 | h00
          · rw [← h00]
            simpa using hh
          · nlinarith
        exact pushClear_of_noPairAt _ i hpos (hne _ ⟨h0, h1⟩)) 0 1
    simp only [Real.smoothTransition.zero, Real.smoothTransition.one, zero_mul, add_zero,
      one_mul, add_sub_cancel] at key
    exact key
  | inr j =>
    have hπ : ContDiff ℝ 2 fun p : ℝ × ℝ => (u + p.1 * (u' - u), p.2) :=
      (contDiff_const.add (contDiff_fst.mul contDiff_const)).prodMk contDiff_snd
    have h₁ : ContDiff ℝ 2 fun p : ℝ × ℝ => (G (u + p.1 * (u' - u))).circle j p.2 :=
      (contDiff_infty.1 (hG.2.2.2 j) 2).comp hπ
    have key := GaussLinking.gaussLinking_eq_of_disjoint_on_uIcc
      (c₁ := fun τ s => (G (u + τ * (u' - u))).circle j s)
      (c₂ := fun τ t => (G (u + τ * (u' - u))).circle j t +
        (h + τ * (h' - h)) • ((0, -1, 0) : ℝ × ℝ × ℝ)) (T := 1) (u := 0) (u' := 1)
      h₁ (h₁.add ((contDiff_const.add (contDiff_fst.mul contDiff_const)).smul contDiff_const))
      (fun τ s => (G _).circle_periodic j s)
      (fun τ t => by rw [(G _).circle_periodic j t])
      (fun τ hτ s t => by
        rw [uIcc_of_le zero_le_one] at hτ
        exact hne τ hτ s (mem_univ s) t (mem_univ t))
    simp only [zero_mul, add_zero, one_mul, add_sub_cancel] at key
    exact key

/-- **Integrality of the linking integral with the push-off.** The linking integral of a
component of a tangle with its push-off by `h > 0` towards the viewer is an integer multiple of
`4π`, if no point of the component lies at the depth `h` in front of another one. -/
theorem exists_int_depthLinking (T : TangleB a c) {κ : Fin a ⊕ Fin c} {h : ℝ} (hh : 0 < h)
    (hne : T.NoPairAt κ h) : ∃ n : ℤ, T.depthLinking κ h = 4 * Real.pi * n := by
  cases κ with
  | inl i =>
    exact GaussLinking.exists_int_pushLinking
      ((T.arc_contDiff i).of_le (by exact_mod_cast le_top)) contDiff_const
      (T.pushClear_of_noPairAt i hh hne)
  | inr j =>
    have h₁ : ContDiff ℝ 1 (T.circle j) :=
      (T.circle_contDiff j).of_le (by exact_mod_cast le_top)
    exact GaussLinking.exists_int_gaussLinking h₁ (h₁.add contDiff_const) (T.circle_periodic j)
      (fun t => by
        show T.circle j (t + 1) + h • ((0, -1, 0) : ℝ × ℝ × ℝ) = _
        rw [T.circle_periodic j t])
      fun s t => hne s (mem_univ s) t (mem_univ t)

/-- No point of a component of a member of a family lies at the depth `h` in front of another
one, in terms of the curves of the family. -/
theorem noPairAt_iff_familyCurve (G : ℝ → TangleB a c) (u : ℝ) (κ : Fin a ⊕ Fin c) (h : ℝ) :
    (G u).NoPairAt κ h ↔ ∀ s ∈ familyDomain κ, ∀ t ∈ familyDomain κ,
      familyCurve G κ u s ≠ familyCurve G κ u t + h • ((0, -1, 0) : ℝ × ℝ × ℝ) := by
  cases κ <;> exact Iff.rfl

end TangleB
