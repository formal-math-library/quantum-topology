import Canon.Lemmas.Tangle.BraidRelation
import Canon.Lemmas.Tangle.FramedRelations

/-!
# The braid relation for framed tangles

The isotopy between the two sides of the braid relation (`Canon.Lemmas.Tangle.BraidRelation`)
runs through tangles whose arcs are parametrised by the height, so the vector `(0, -1, 0)` is
never tangent to them: the same paths are isotopies of framed tangles with the blackboard
framing. The relation for strands directed upwards is then transferred to all directions of the
three strands.

## Main results

* `FramedTangleB.exists_fixedEndIsotopic_of_path`: a path of systems of arcs with velocities
  nowhere parallel to the `y`-axis is a fixed-end isotopy of blackboard framings.
* `FramedTangleB.fixedEndIsotopic_of_depths`: braids with the blackboard framing and with the
  same order of depths are fixed-end isotopic.
* `FramedTangleB.fixedEndIsotopic_of_isProduct_braid`: the braid relation
  `(X₊ ⊗ id) · (id ⊗ X₊) · (X₊ ⊗ id) = (id ⊗ X₊) · (X₊ ⊗ id) · (id ⊗ X₊)` for framed tangles
  with the blackboard framing, for all directions of the three strands.
-/

open Set
open scoped ContDiff
open TangleB

namespace FramedTangleB

/-! ### Paths of blackboard framings -/

/-- A smooth path of systems of arcs, each of which is a tangle in the box of `T` with the end
points of `T` and with velocity nowhere parallel to the `y`-axis, that starts at the arcs of the
framed tangle `T` with the blackboard framing, ends at a framed tangle with the blackboard
framing that is fixed-end isotopic to `T`. -/
theorem exists_fixedEndIsotopic_of_path {a : ℕ} {T : FramedTangleB a 0} (hB : T.IsBlackboard)
    (G : ℝ → Fin a → ℝ → ℝ × ℝ × ℝ) (hG : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 i p.2)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      (deriv (G s i) t).1 ≠ 0 ∨ (deriv (G s i) t).2.2 ≠ 0)
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i i', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      G s i t = G s i' t' → i = i' ∧ t = t')
    (hbox : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1,
      G s i t ∈ TangleB.openBox T.width T.height)
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, G s i 0 = T.arc i 0)
    (h1 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, G s i 1 = T.arc i 1)
    (hT : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, G 0 i t = T.arc i t) :
    ∃ T' : FramedTangleB a 0, T'.IsBlackboard ∧ T'.width = T.width ∧ T'.height = T.height ∧
      (∀ i, T'.arc i = G 1 i) ∧ T.FixedEndIsotopic T' := by
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hne : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, deriv (G 1 i) t ≠ 0 := by
    intro i t ht h
    rcases hd 1 m1 i t ht with h' | h' <;> exact h' (by rw [h]; rfl)
  let T₁ : TangleB a 0 := TangleB.ofStrands T.width T.height T.width_pos T.height_pos (G 1)
    (fun i => (hG i).comp (contDiff_const.prodMk contDiff_id)) hne (hinj 1 m1) (hbox 1 m1)
    (fun i => by rw [h0 1 m1]; exact T.arc_zero_mem i)
    (fun i => by rw [h1 1 m1]; exact T.arc_one_mem i)
  refine ⟨blackboard T₁ (hd 1 m1) (fun j => j.elim0), ⟨fun _ _ _ => rfl, fun j => j.elim0⟩, rfl,
    rfl, fun i => rfl, ?_⟩
  exact fixedEndIsotopic_of_path hB ⟨fun _ _ _ => rfl, fun j => j.elim0⟩ G rfl rfl hG hd hinj
    hbox h0 h1 hT (fun i t _ => rfl)

/-! ### Braids in layers -/

/-- A framed tangle with the blackboard framing whose arcs are parametrised by the height can be
flattened into layers. Let the arcs carry levels `e i` such that, wherever two arcs pass over
the same point of the plane of `x` and `z`, the arc with the greater level is behind. Then the
framed tangle is fixed-end isotopic to the framed tangle with the blackboard framing and the
same projection whose `i`-th arc has the depth `e i * (t * (1 - t))` at the parameter `t`. -/
theorem exists_fixedEndIsotopic_flat {k : ℕ} (T : FramedTangleB k 0) (hB : T.IsBlackboard)
    (e : Fin k → ℝ)
    (he : ∀ i, |e i| ≤ 1) (hz : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (T.arc i t).2.2 = T.height * t)
    (hT : ∀ i j, i ≠ j → ∀ t ∈ Ioo (0 : ℝ) 1, (T.arc i t).1 = (T.arc j t).1 →
      0 < (e i - e j) * ((T.arc i t).2.1 - (T.arc j t).2.1)) :
    ∃ F : FramedTangleB k 0, F.IsBlackboard ∧ F.width = T.width ∧ F.height = T.height ∧
      (∀ i t, F.arc i t = ((T.arc i t).1, e i * (t * (1 - t)), (T.arc i t).2.2)) ∧
      T.FixedEndIsotopic F := by
  suffices h : ∃ F : FramedTangleB k 0, F.IsBlackboard ∧ F.width = T.width ∧
      F.height = T.height ∧
      (∀ i, F.arc i = fun t => ((T.arc i t).1,
        (1 - 1) * (T.arc i t).2.1 + 1 * (e i * (t * (1 - t))), (T.arc i t).2.2)) ∧
      T.FixedEndIsotopic F by
    obtain ⟨F, hb, hw, hh, harc, hiso⟩ := h
    refine ⟨F, hb, hw, hh, fun i t => ?_, hiso⟩
    rw [harc]
    simp
  refine exists_fixedEndIsotopic_of_path hB
    (fun s i t => ((T.arc i t).1,
      (1 - s) * (T.arc i t).2.1 + s * (e i * (t * (1 - t))), (T.arc i t).2.2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    have hA : ContDiff ℝ ∞ fun p : ℝ × ℝ => T.arc i p.2 := (T.arc_contDiff i).comp contDiff_snd
    exact hA.fst.prodMk ((((contDiff_const.sub contDiff_fst).mul hA.snd.fst).add
      (contDiff_fst.mul (contDiff_const.mul
        (contDiff_snd.mul (contDiff_const.sub contDiff_snd))))).prodMk hA.snd.snd)
  · intro s _ i t ht
    refine Or.inr fun h0 => ?_
    have hc := T.arc_contDiff i
    have hd : DifferentiableAt ℝ (fun t : ℝ => ((T.arc i t).1,
        (1 - s) * (T.arc i t).2.1 + s * (e i * (t * (1 - t))), (T.arc i t).2.2)) t := by
      have h1 : DifferentiableAt ℝ (T.arc i) t := hc.differentiable (by simp) t
      exact h1.fst.prodMk ((((differentiableAt_const _).mul h1.snd.fst).add (by fun_prop)).prodMk
        h1.snd.snd)
    have hz' := Curve.deriv_snd_snd hd
    have h2 : deriv (fun u => (T.arc i u).2.2) t = T.height :=
      deriv_eq_of_eqOn_mul ht ((hc.snd.snd.differentiable (by simp)) t) (hz i)
    exact T.height_pos.ne' (h2.symm.trans (hz'.symm.trans h0))
  · intro s hs i i' t ht t' ht' h
    have h3 : (T.arc i t).2.2 = (T.arc i' t').2.2 := (Prod.mk.inj (Prod.mk.inj h).2).2
    rw [hz i t ht, hz i' t' ht'] at h3
    have htt : t = t' := mul_left_cancel₀ T.height_pos.ne' h3
    subst htt
    refine ⟨?_, rfl⟩
    by_contra hii
    have hx : (T.arc i t).1 = (T.arc i' t).1 := (Prod.mk.inj h).1
    have hy : (1 - s) * (T.arc i t).2.1 + s * (e i * (t * (1 - t))) =
        (1 - s) * (T.arc i' t).2.1 + s * (e i' * (t * (1 - t))) :=
      (Prod.mk.inj (Prod.mk.inj h).2).1
    rcases ht.1.eq_or_lt with h0 | h0
    · subst h0
      have e1 := (T.arc_zero_mem i).2.2.1
      have e2 := (T.arc_zero_mem i').2.2.1
      have h4 : (T.arc i 0).2.2 = (T.arc i' 0).2.2 := by rw [hz i 0 ht, hz i' 0 ht]
      exact hii (T.arc_injective i i' 0 ht 0 ht
        (Prod.ext hx (Prod.ext (e1.trans e2.symm) h4))).1
    rcases ht.2.eq_or_lt with h1 | h1
    · subst h1
      have e1 := (T.arc_one_mem i).2.2.1
      have e2 := (T.arc_one_mem i').2.2.1
      have h4 : (T.arc i 1).2.2 = (T.arc i' 1).2.2 := by rw [hz i 1 ht, hz i' 1 ht]
      exact hii (T.arc_injective i i' 1 ht 1 ht
        (Prod.ext hx (Prod.ext (e1.trans e2.symm) h4))).1
    have hAB := hT i i' hii t ⟨h0, h1⟩ hx
    have hβ : 0 < t * (1 - t) := mul_pos h0 (by linarith)
    have hA : 0 < (e i - e i') * (e i - e i') := by
      apply mul_self_pos.2
      intro hA0
      rw [hA0, zero_mul] at hAB
      exact lt_irrefl _ hAB
    have key : (1 - s) * ((e i - e i') * ((T.arc i t).2.1 - (T.arc i' t).2.1)) +
        s * ((t * (1 - t)) * ((e i - e i') * (e i - e i'))) = 0 := by
      linear_combination (e i - e i') * hy
    rcases hs.2.eq_or_lt with hs1 | hs1
    · rw [hs1] at key
      have := mul_pos hβ hA
      linarith
    · have p1 : 0 < (1 - s) * ((e i - e i') * ((T.arc i t).2.1 - (T.arc i' t).2.1)) :=
        mul_pos (by linarith) hAB
      have p2 : 0 ≤ s * ((t * (1 - t)) * ((e i - e i') * (e i - e i'))) :=
        mul_nonneg hs.1 (mul_pos hβ hA).le
      linarith
  · intro s hs i t ht
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := T.arc_mem_openBox i t ht
    have hβ0 : 0 < t * (1 - t) := mul_pos ht.1 (by linarith [ht.2])
    have hβ1 : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
    have hd : |e i * (t * (1 - t))| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_pos hβ0]
      calc |e i| * (t * (1 - t)) ≤ 1 * (t * (1 - t)) := mul_le_mul_of_nonneg_right (he i) hβ0.le
        _ ≤ 1 / 4 := by linarith
    obtain ⟨d1, d2⟩ := abs_le.1 hd
    refine ⟨b1, b2, ?_, ?_, b5, b6⟩
    · show -1 < (1 - s) * (T.arc i t).2.1 + s * (e i * (t * (1 - t)))
      have p1 := mul_nonneg hs.1 (show (0 : ℝ) ≤ e i * (t * (1 - t)) + 1 / 4 by linarith)
      have p2 := mul_nonneg (show (0 : ℝ) ≤ 1 - s by linarith [hs.2])
        (show (0 : ℝ) ≤ (T.arc i t).2.1 + 1 by linarith)
      rcases hs.1.eq_or_lt with hs0 | hs0
      · rw [← hs0]
        linarith
      · linarith
    · show (1 - s) * (T.arc i t).2.1 + s * (e i * (t * (1 - t))) < 1
      have p1 := mul_nonneg hs.1 (show (0 : ℝ) ≤ 1 / 4 - e i * (t * (1 - t)) by linarith)
      have p2 := mul_nonneg (show (0 : ℝ) ≤ 1 - s by linarith [hs.2])
        (show (0 : ℝ) ≤ 1 - (T.arc i t).2.1 by linarith)
      rcases hs.1.eq_or_lt with hs0 | hs0
      · rw [← hs0]
        linarith
      · linarith
  · intro s _ i
    have e1 := (T.arc_zero_mem i).2.2.1
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    show (1 - s) * (T.arc i 0).2.1 + s * (e i * (0 * (1 - 0))) = (T.arc i 0).2.1
    rw [e1]
    ring
  · intro s _ i
    have e1 := (T.arc_one_mem i).2.2.1
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    show (1 - s) * (T.arc i 1).2.1 + s * (e i * (1 * (1 - 1))) = (T.arc i 1).2.1
    rw [e1]
    ring
  · intro i t _
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    show (1 - 0) * (T.arc i t).2.1 + 0 * (e i * (t * (1 - t))) = (T.arc i t).2.1
    ring


/-- Two framed tangles with the blackboard framing whose arcs are parametrised by the height,
with the same end points, that lie in the same layers are fixed-end isotopic: if the `i`-th arc
of both has the depth `e i * (t * (1 - t))` at the parameter `t`, for pairwise different levels
`e i`, then the arcs can be moved along straight segments inside their layers. -/
theorem fixedEndIsotopic_of_flat {k : ℕ} {F F' : FramedTangleB k 0} (hF : F.IsBlackboard)
    (hF' : F'.IsBlackboard) (hw : F.width = F'.width)
    (hh : F.height = F'.height) (h0 : ∀ i, F.arc i 0 = F'.arc i 0)
    (h1 : ∀ i, F.arc i 1 = F'.arc i 1) (e : Fin k → ℝ) (hinj : Function.Injective e)
    (hy : ∀ i t, (F.arc i t).2.1 = e i * (t * (1 - t)))
    (hy' : ∀ i t, (F'.arc i t).2.1 = e i * (t * (1 - t)))
    (hz : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (F.arc i t).2.2 = F.height * t)
    (hz' : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (F'.arc i t).2.2 = F'.height * t) :
    F.FixedEndIsotopic F' := by
  have hzs : ∀ s i, ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - s) * (F.arc i t).2.2 + s * (F'.arc i t).2.2 = F.height * t := by
    intro s i t ht
    rw [hz i t ht, hz' i t ht, ← hh]
    ring
  refine fixedEndIsotopic_of_path hF hF'
    (fun s i t => ((1 - s) * (F.arc i t).1 + s * (F'.arc i t).1, e i * (t * (1 - t)),
      (1 - s) * (F.arc i t).2.2 + s * (F'.arc i t).2.2)) hw hh ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    have hA : ContDiff ℝ ∞ fun p : ℝ × ℝ => F.arc i p.2 := (F.arc_contDiff i).comp contDiff_snd
    have hA' : ContDiff ℝ ∞ fun p : ℝ × ℝ => F'.arc i p.2 :=
      (F'.arc_contDiff i).comp contDiff_snd
    exact (((contDiff_const.sub contDiff_fst).mul hA.fst).add (contDiff_fst.mul hA'.fst)).prodMk
      ((contDiff_const.mul (contDiff_snd.mul (contDiff_const.sub contDiff_snd))).prodMk
        (((contDiff_const.sub contDiff_fst).mul hA.snd.snd).add (contDiff_fst.mul hA'.snd.snd)))
  · intro s _ i t ht
    refine Or.inr fun h0' => ?_
    have h1' : DifferentiableAt ℝ (F.arc i) t := (F.arc_contDiff i).differentiable (by simp) t
    have h2' : DifferentiableAt ℝ (F'.arc i) t := (F'.arc_contDiff i).differentiable (by simp) t
    have hd : DifferentiableAt ℝ (fun t : ℝ => ((1 - s) * (F.arc i t).1 + s * (F'.arc i t).1,
        e i * (t * (1 - t)), (1 - s) * (F.arc i t).2.2 + s * (F'.arc i t).2.2)) t :=
      (((differentiableAt_const _).mul h1'.fst).add ((differentiableAt_const _).mul h2'.fst)).prodMk
        ((by fun_prop : DifferentiableAt ℝ (fun t : ℝ => e i * (t * (1 - t))) t).prodMk
          (((differentiableAt_const _).mul h1'.snd.snd).add
            ((differentiableAt_const _).mul h2'.snd.snd)))
    have hz'' := Curve.deriv_snd_snd hd
    have h2 : deriv (fun u => (1 - s) * (F.arc i u).2.2 + s * (F'.arc i u).2.2) t = F.height :=
      deriv_eq_of_eqOn_mul ht (((differentiableAt_const _).mul h1'.snd.snd).add
        ((differentiableAt_const _).mul h2'.snd.snd)) (hzs s i)
    exact F.height_pos.ne' (h2.symm.trans (hz''.symm.trans h0'))
  · intro s _ i i' t ht t' ht' h
    have h3 : (1 - s) * (F.arc i t).2.2 + s * (F'.arc i t).2.2 =
        (1 - s) * (F.arc i' t').2.2 + s * (F'.arc i' t').2.2 := (Prod.mk.inj (Prod.mk.inj h).2).2
    rw [hzs s i t ht, hzs s i' t' ht'] at h3
    have htt : t = t' := mul_left_cancel₀ F.height_pos.ne' h3
    subst htt
    refine ⟨?_, rfl⟩
    have hx : (1 - s) * (F.arc i t).1 + s * (F'.arc i t).1 =
        (1 - s) * (F.arc i' t).1 + s * (F'.arc i' t).1 := (Prod.mk.inj h).1
    have hy'' : e i * (t * (1 - t)) = e i' * (t * (1 - t)) := (Prod.mk.inj (Prod.mk.inj h).2).1
    rcases ht.1.eq_or_lt with ht0 | ht0
    · subst ht0
      rw [← h0 i, ← h0 i'] at hx
      have hx' : (F.arc i 0).1 = (F.arc i' 0).1 := by linarith
      have h4 : (F.arc i 0).2.2 = (F.arc i' 0).2.2 := by rw [hz i 0 ht, hz i' 0 ht]
      exact (F.arc_injective i i' 0 ht 0 ht (Prod.ext hx' (Prod.ext
        (by rw [hy, hy]; simp) h4))).1
    rcases ht.2.eq_or_lt with ht1 | ht1
    · subst ht1
      rw [← h1 i, ← h1 i'] at hx
      have hx' : (F.arc i 1).1 = (F.arc i' 1).1 := by linarith
      have h4 : (F.arc i 1).2.2 = (F.arc i' 1).2.2 := by rw [hz i 1 ht, hz i' 1 ht]
      exact (F.arc_injective i i' 1 ht 1 ht (Prod.ext hx' (Prod.ext
        (by rw [hy, hy]; simp) h4))).1
    · exact hinj (mul_right_cancel₀ (mul_pos ht0 (by linarith)).ne' hy'')
  · intro s hs i t ht
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := F.arc_mem_openBox i t ht
    obtain ⟨c1, c2, -, -, c5, c6⟩ := F'.arc_mem_openBox i t ht
    rw [← hw] at c2
    rw [← hh] at c6
    have ex : (1 - s) * (F.arc i t).1 + s * (F'.arc i t).1 =
        (F.arc i t).1 + ((F'.arc i t).1 - (F.arc i t).1) * s := by ring
    have ez : (1 - s) * (F.arc i t).2.2 + s * (F'.arc i t).2.2 =
        (F.arc i t).2.2 + ((F'.arc i t).2.2 - (F.arc i t).2.2) * s := by ring
    have hx := Curve.add_mul_mem_Ioo (d := (F'.arc i t).1 - (F.arc i t).1) b1 b2 (by linarith)
      (by linarith) hs.1 hs.2
    have hz3 := Curve.add_mul_mem_Ioo (d := (F'.arc i t).2.2 - (F.arc i t).2.2) b5 b6
      (by linarith) (by linarith) hs.1 hs.2
    rw [hy] at b3 b4
    refine ⟨?_, ?_, b3, b4, ?_, ?_⟩
    · show 0 < (1 - s) * (F.arc i t).1 + s * (F'.arc i t).1
      rw [ex]
      exact hx.1
    · show (1 - s) * (F.arc i t).1 + s * (F'.arc i t).1 < F.width
      rw [ex]
      exact hx.2
    · show 0 < (1 - s) * (F.arc i t).2.2 + s * (F'.arc i t).2.2
      rw [ez]
      exact hz3.1
    · show (1 - s) * (F.arc i t).2.2 + s * (F'.arc i t).2.2 < F.height
      rw [ez]
      exact hz3.2
  · intro s _ i
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show (1 - s) * (F.arc i 0).1 + s * (F'.arc i 0).1 = (F.arc i 0).1
      rw [← h0 i]
      ring
    · show e i * (0 * (1 - 0)) = (F.arc i 0).2.1
      rw [hy]
    · show (1 - s) * (F.arc i 0).2.2 + s * (F'.arc i 0).2.2 = (F.arc i 0).2.2
      rw [← h0 i]
      ring
  · intro s _ i
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show (1 - s) * (F.arc i 1).1 + s * (F'.arc i 1).1 = (F.arc i 1).1
      rw [← h1 i]
      ring
    · show e i * (1 * (1 - 1)) = (F.arc i 1).2.1
      rw [hy]
    · show (1 - s) * (F.arc i 1).2.2 + s * (F'.arc i 1).2.2 = (F.arc i 1).2.2
      rw [← h1 i]
      ring
  · intro i t _
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show (1 - 0) * (F.arc i t).1 + 0 * (F'.arc i t).1 = (F.arc i t).1
      ring
    · show e i * (t * (1 - t)) = (F.arc i t).2.1
      rw [hy]
    · show (1 - 0) * (F.arc i t).2.2 + 0 * (F'.arc i t).2.2 = (F.arc i t).2.2
      ring
  · intro i t _
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show (1 - 1) * (F.arc i t).1 + 1 * (F'.arc i t).1 = (F'.arc i t).1
      ring
    · show e i * (t * (1 - t)) = (F'.arc i t).2.1
      rw [hy']
    · show (1 - 1) * (F.arc i t).2.2 + 1 * (F'.arc i t).2.2 = (F'.arc i t).2.2
      ring


/-- **Braids with the same layers are isotopic as framed tangles.** Two framed tangles with the
blackboard framing whose arcs are parametrised by the height and have the same end points are
fixed-end isotopic, when their arcs can be put in the same order of depths: the arcs carry
pairwise different levels `e i`, and wherever two arcs of one of the tangles pass over the same
point of the plane of `x` and `z`, the arc with the greater level is behind. -/
theorem fixedEndIsotopic_of_depths {k : ℕ} {T T' : FramedTangleB k 0} (hB : T.IsBlackboard)
    (hB' : T'.IsBlackboard) (hw : T.width = T'.width)
    (hh : T.height = T'.height) (h0 : ∀ i, T.arc i 0 = T'.arc i 0)
    (h1 : ∀ i, T.arc i 1 = T'.arc i 1) (e : Fin k → ℝ) (he : ∀ i, |e i| ≤ 1)
    (hinj : Function.Injective e)
    (hz : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (T.arc i t).2.2 = T.height * t)
    (hz' : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (T'.arc i t).2.2 = T'.height * t)
    (hT : ∀ i j, i ≠ j → ∀ t ∈ Ioo (0 : ℝ) 1, (T.arc i t).1 = (T.arc j t).1 →
      0 < (e i - e j) * ((T.arc i t).2.1 - (T.arc j t).2.1))
    (hT' : ∀ i j, i ≠ j → ∀ t ∈ Ioo (0 : ℝ) 1, (T'.arc i t).1 = (T'.arc j t).1 →
      0 < (e i - e j) * ((T'.arc i t).2.1 - (T'.arc j t).2.1)) :
    T.FixedEndIsotopic T' := by
  obtain ⟨F, hFb, hFw, hFh, hF, hTF⟩ := exists_fixedEndIsotopic_flat T hB e he hz hT
  obtain ⟨F', hFb', hFw', hFh', hF', hTF'⟩ := exists_fixedEndIsotopic_flat T' hB' e he hz' hT'
  refine hTF.trans (FramedTangleB.FixedEndIsotopic.trans ?_ hTF'.symm)
  refine fixedEndIsotopic_of_flat hFb hFb' (by rw [hFw, hFw', hw]) (by rw [hFh, hFh', hh])
    (fun i => ?_) (fun i => ?_) e hinj (fun i t => by rw [hF]) (fun i t => by rw [hF'])
    (fun i t ht => by rw [hF, hFh]; exact hz i t ht)
    (fun i t ht => by rw [hF', hFh']; exact hz' i t ht)
  · rw [hF, hF', h0 i]
  · rw [hF, hF', h1 i]

/-! ### The braid relation -/

section Stairs

variable {k n : ℕ} {w : ℝ} {a : Fin k → ℝ} {l l' : Fin k → List (ℝ × ℝ)}

/-- The strands of a tangle of strands through `n` storeys rise at the speed `n`. -/
theorem deriv_stairs_arc_snd_snd (h : TangleB.IsStairs n w a l) (i : Fin k) (t : ℝ) :
    (deriv ((TangleB.stairs h).arc i) t).2.2 = n := by
  have hd : DifferentiableAt ℝ (fun t : ℝ => Curve.stairArc (a i) (l i) (n * t)) t :=
    (((Curve.stairArc_contDiff (a i) (l i)).comp
      (contDiff_const.mul contDiff_id)).differentiable (by simp)) t
  have e : (fun s : ℝ => (Curve.stairArc (a i) (l i) (n * s)).2.2) = fun s : ℝ => n * s :=
    funext fun s => Curve.stairArc_height _ _ _
  refine (Curve.deriv_snd_snd hd).trans ?_
  rw [e]
  simp

/-- The tangle of strands through `n` storeys with the blackboard framing. -/
noncomputable def stairs (h : TangleB.IsStairs n w a l) : FramedTangleB k 0 :=
  blackboard (TangleB.stairs h)
    (fun i t _ => Or.inr (by
      rw [deriv_stairs_arc_snd_snd]
      exact Nat.cast_ne_zero.2 h.pos.ne'))
    (fun j => j.elim0)

/-- The tangle of strands through storeys with the blackboard framing carries the blackboard
framing. -/
theorem stairs_isBlackboard (h : TangleB.IsStairs n w a l) : (stairs h).IsBlackboard :=
  ⟨fun _ _ _ => rfl, fun j => j.elim0⟩

/-- Two tangles of layered strands through `n` storeys, with the same feet, the same heads and
the same levels, are fixed-end isotopic as framed tangles with the blackboard framing. -/
theorem fixedEndIsotopic_stairs (h : TangleB.IsStairs n w a l) (h' : TangleB.IsStairs n w a l')
    (hsum : ∀ i, ((l i).map Prod.fst).sum = ((l' i).map Prod.fst).sum) (e : Fin k → ℝ)
    (he : ∀ i, |e i| ≤ 1) (hinj : Function.Injective e)
    (hlay : ∀ i j, i ≠ j → Curve.StairLayered (e i - e j) (a i) (l i) (a j) (l j))
    (hlay' : ∀ i j, i ≠ j → Curve.StairLayered (e i - e j) (a i) (l' i) (a j) (l' j)) :
    (stairs h).FixedEndIsotopic (stairs h') := by
  refine fixedEndIsotopic_of_depths (stairs_isBlackboard h) (stairs_isBlackboard h') rfl rfl
    (fun i => ?_) (fun i => ?_) e he hinj
    (fun i t _ => Curve.stairArc_height _ _ _) (fun i t _ => Curve.stairArc_height _ _ _)
    (fun i j hij t _ hx => (hlay i j hij).depth _ hx)
    (fun i j hij t _ hx => (hlay' i j hij).depth _ hx)
  · show (TangleB.stairs h).arc i 0 = (TangleB.stairs h').arc i 0
    rw [TangleB.stairs_arc, TangleB.stairs_arc, mul_zero, Curve.stairArc_zero,
      Curve.stairArc_zero]
  · show (TangleB.stairs h).arc i 1 = (TangleB.stairs h').arc i 1
    rw [TangleB.stairs_arc, TangleB.stairs_arc, mul_one,
      Curve.stairArc_of_ge (a i) (l i) (by rw [h.length_eq i]; linarith),
      Curve.stairArc_of_ge (a i) (l' i) (by rw [h'.length_eq i]; linarith), hsum i]

end Stairs

/-- The two sides of the braid relation with the blackboard framing are fixed-end isotopic. -/
theorem braidLeft_fixedEndIsotopic_braidRight (pos : Bool) :
    (stairs (TangleB.isStairs_braidLeft pos)).FixedEndIsotopic
      (stairs (TangleB.isStairs_braidRight pos)) := by
  refine fixedEndIsotopic_stairs _ _ (fun i => ?_) (braidLevel (crossSign pos)) (fun i => ?_)
    (fun i j hij => ?_) (stairLayered_braidLeft pos) (stairLayered_braidRight pos)
  · fin_cases i <;> norm_num (config := { decide := true }) [braidMoves]
  · fin_cases i <;> cases pos <;> norm_num [braidLevel, crossSign]
  · fin_cases i <;> fin_cases j <;> first
      | rfl
      | (exfalso; cases pos <;> norm_num [braidLevel, crossSign] at hij)

/-- **The braid relation for framed tangles, for all directions of the strands.** Let the three
strands have the letters `s`, `t`, `u`, from the left at the bottom. A framed tangle with the
blackboard framing over the three levels `X₊ ⊗ id`, `id ⊗ X₊`, `X₊ ⊗ id`, from the bottom, is
fixed-end isotopic to one over the three levels `id ⊗ X₊`, `X₊ ⊗ id`, `id ⊗ X₊`; here `X₊` is
the crossing in which the strand from the lower left passes in front, with the directions of
the two strands that it exchanges. -/
theorem fixedEndIsotopic_of_isProduct_braid (s t u : Bool)
    {a₁ c₁ a₂ c₂ a₃ c₃ a₄ c₄ b₁ d₁ b₂ d₂ b₃ d₃ b₄ d₄ : ℕ}
    {A₁ : TangleB a₁ c₁} {A₂ : TangleB a₂ c₂} {A₃ : TangleB a₃ c₃} {P : TangleB a₄ c₄}
    {B₁ : TangleB b₁ d₁} {B₂ : TangleB b₂ d₂} {B₃ : TangleB b₃ d₃} {P' : TangleB b₄ d₄}
    {U V : FramedTangleB 3 0} (hU : U.IsBlackboard) (hV : V.IsBlackboard)
    (hA₁ : (crossing true (!s) (!t)).IsTensor (strands [u]) A₁)
    (hA₂ : (strands [t]).IsTensor (crossing true (!s) (!u)) A₂)
    (hA₃ : (crossing true (!t) (!u)).IsTensor (strands [s]) A₃)
    (hP : A₃.IsProduct A₂ P) (hQ : P.IsProduct A₁ U.toTangleB)
    (hB₁ : (strands [s]).IsTensor (crossing true (!t) (!u)) B₁)
    (hB₂ : (crossing true (!s) (!u)).IsTensor (strands [t]) B₂)
    (hB₃ : (strands [u]).IsTensor (crossing true (!s) (!t)) B₃)
    (hP' : B₃.IsProduct B₂ P') (hQ' : P'.IsProduct B₁ V.toTangleB) :
    U.FixedEndIsotopic V := by
  obtain ⟨A, hA⟩ := TangleB.exists_isTensor (crossing true true true) (strands [false]) rfl
  obtain ⟨B, hB⟩ := TangleB.exists_isTensor (strands [false]) (crossing true true true) rfl
  obtain ⟨P₀, hP₀, hQ₀⟩ := exists_isProduct_braidLeft true hA hB
  obtain ⟨P₁, hP₁, hQ₁⟩ := exists_isProduct_braidRight true hA hB
  have cA : ∀ {m n : ℕ} {X : TangleB m n} (p q r : Bool),
      (crossing true p q).IsTensor (strands [r]) X → X.carrier = A.carrier := fun p q r hX =>
    hX.carrier_congr hA (crossing_carrier true p q) rfl
      ((carrier_strands_singleton r).trans (carrier_strands_singleton false).symm)
  have cB : ∀ {m n : ℕ} {X : TangleB m n} (p q r : Bool),
      (strands [r]).IsTensor (crossing true p q) X → X.carrier = B.carrier := fun p q r hX =>
    hX.carrier_congr hB
      ((carrier_strands_singleton r).trans (carrier_strands_singleton false).symm)
      ((strands_singleton_width r).trans (strands_singleton_width false).symm)
      (crossing_carrier true p q)
  have hcU : (stairs (TangleB.isStairs_braidLeft true)).carrier = U.carrier :=
    (hQ.carrier_congr hQ₀ (hP.carrier_congr hP₀ (cA _ _ _ hA₃) (cB _ _ _ hA₂)
      (hA₂.height_left.trans hB.height_left.symm)) (cA _ _ _ hA₁)
      (hA₁.height_left.trans hA.height_left.symm)).symm
  have hcV : (stairs (TangleB.isStairs_braidRight true)).carrier = V.carrier :=
    (hQ'.carrier_congr hQ₁ (hP'.carrier_congr hP₁ (cB _ _ _ hB₃) (cA _ _ _ hB₂)
      (hB₂.height_left.trans hA.height_left.symm)) (cB _ _ _ hB₁)
      (hB₁.height_left.trans hB.height_left.symm)).symm
  have hUw : U.width = 3 := by
    rw [hQ.width_right, hA₁.width_eq, strands_singleton_width]
    show (2 : ℝ) + 1 = 3
    norm_num
  have hUh : U.height = 3 := by
    rw [hQ.height_eq, hP.height_eq, hA₃.height_left, hA₂.height_left, hA₁.height_left]
    show (1 : ℝ) + 1 + 1 = 3
    norm_num
  have hVw : V.width = 3 := by
    rw [hQ'.width_right, hB₁.width_eq, strands_singleton_width]
    show (1 : ℝ) + 2 = 3
    norm_num
  have hVh : V.height = 3 := by
    rw [hQ'.height_eq, hP'.height_eq, hB₃.height_left, hB₂.height_left, hB₁.height_left]
    show (1 : ℝ) + 1 + 1 = 3
    norm_num
  have h3 : (stairs (TangleB.isStairs_braidLeft true)).height = 3 := by
    show ((3 : ℕ) : ℝ) = 3
    norm_num
  have h3' : (stairs (TangleB.isStairs_braidRight true)).height = 3 := by
    show ((3 : ℕ) : ℝ) = 3
    norm_num
  refine (braidLeft_fixedEndIsotopic_braidRight true).transfer hUw.symm (h3.trans hUh.symm)
    (pairs_eq_of_isBlackboard_of_carrier_eq (stairs_isBlackboard _) hU hcU)
    hVw.symm (h3'.trans hVh.symm)
    (pairs_eq_of_isBlackboard_of_carrier_eq (stairs_isBlackboard _) hV hcV) ?_ ?_
  · show U.toTangleB.botWord = V.toTangleB.botWord
    rw [hQ.botWord_eq, hA₁.botWord_eq, crossing_botWord, strands_botWord, hQ'.botWord_eq,
      hB₁.botWord_eq, crossing_botWord, strands_botWord]
    simp
  · show U.toTangleB.topWord = V.toTangleB.topWord
    rw [hQ.topWord_eq, hP.topWord_eq, hA₃.topWord_eq, crossing_topWord, strands_topWord,
      hQ'.topWord_eq, hP'.topWord_eq, hB₃.topWord_eq, crossing_topWord, strands_topWord]
    simp

end FramedTangleB
