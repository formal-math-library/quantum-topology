/-
Maps into the oriented frame bundle whose frames differ in one vector are homotopic.
-/
import Canon.Manifold.FrameBundle
import Canon.Lemmas.Manifold.FrameBundlePoint
import Canon.Lemmas.Topology.VectorBundleSum
import Mathlib.Topology.Homotopy.Basic

/-!
# Changing one vector of a frame

Two positively oriented frames at the same point that differ in one vector only are joined by
the segment that moves this vector in a straight line: the determinant of the frames of the
segment, in the first frame, runs from `1` to the determinant of the second frame, which is
positive.  Hence two continuous maps into the oriented frame bundle with the same base points
whose frames differ in the `k`-th vector only are homotopic.

## Main statements

* `Module.Basis.exists_basis_update_segment`: the bases of the segment between two bases of the
  same orientation that differ in one vector.
* `Manifold.OrientedFrameBundle.homotopicRel_of_eq_off`: the homotopy, constant where the two
  frames agree.
* `Manifold.OrientedFrameBundle.homotopic_of_eq_off`: the homotopy.
-/

open scoped Manifold
open Module

noncomputable section

/-- Let `e` and `f` be bases of a real vector space with the same orientation and with
`e i = f i` for every index `i` other than `k`.  For `t` between `0` and `1`, replacing the
`k`-th vector of `e` by `(1 - t) • e k + t • f k` gives a basis with the same orientation: its
determinant in the basis `e` is `(1 - t) + t * e.det f`, which is positive. -/
theorem Module.Basis.exists_basis_update_segment {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype ι] [DecidableEq ι] (e f : Basis ι ℝ V) (hef : e.orientation = f.orientation) (k : ι)
    (hoff : ∀ i, i ≠ k → e i = f i) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ c : Basis ι ℝ V, c.orientation = e.orientation ∧
      ⇑c = Function.update (⇑e) k ((1 - t) • e k + t • f k) := by
  have hf : Function.update (⇑e) k (f k) = ⇑f := by
    funext i
    by_cases h : i = k
    · subst h
      rw [Function.update_self]
    · rw [Function.update_of_ne h]
      exact hoff i h
  have hdet : e.det (Function.update (⇑e) k ((1 - t) • e k + t • f k)) =
      (1 - t) + t * e.det f := by
    rw [AlternatingMap.map_update_add, AlternatingMap.map_update_smul,
      AlternatingMap.map_update_smul, Function.update_eq_self, Basis.det_self, hf, smul_eq_mul,
      smul_eq_mul, mul_one]
  have hpos : 0 < e.det f := (Basis.orientation_eq_iff_det_pos e f).1 hef
  have hvpos : 0 < e.det (Function.update (⇑e) k ((1 - t) • e k + t • f k)) := by
    rw [hdet]
    rcases ht0.eq_or_lt with h | h
    · rw [← h]
      norm_num
    · have := mul_pos h hpos
      linarith
  obtain ⟨hli, hsp⟩ := (e.is_basis_iff_det).2 (isUnit_iff_ne_zero.2 hvpos.ne')
  refine ⟨Basis.mk hli hsp.ge, ?_, Basis.coe_mk hli _⟩
  rw [eq_comm, Basis.orientation_eq_iff_det_pos, Basis.coe_mk]
  exact hvpos

namespace Bundle

variable {B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℝ F E]
  {Y : Type*} [TopologicalSpace Y]

/-- In a real vector bundle, a combination `c₁ • v₁ + c₂ • v₂` with continuous coefficients of
two continuous maps into the fibres over a common base map is continuous into the total
space. -/
theorem continuous_totalSpace_smul_add_smul {f : Y → B} (hf : Continuous f) {c₁ c₂ : Y → ℝ}
    {v₁ v₂ : ∀ y, E (f y)} (hc₁ : Continuous c₁) (hc₂ : Continuous c₂)
    (hv₁ : Continuous (fun y => (⟨f y, v₁ y⟩ : TotalSpace F E)))
    (hv₂ : Continuous (fun y => (⟨f y, v₂ y⟩ : TotalSpace F E))) :
    Continuous (fun y => (⟨f y, c₁ y • v₁ y + c₂ y • v₂ y⟩ : TotalSpace F E)) := by
  have h := continuous_totalSpace_sum_smul (F := F) (E := E) (Finset.univ : Finset (Fin 2)) hf
    (c := ![c₁, c₂]) (v := ![v₁, v₂])
    (fun i _ => by fin_cases i <;> assumption) (fun i _ => by fin_cases i <;> assumption)
  simpa [Fin.sum_univ_two] using h

end Bundle

namespace Manifold

namespace OrientedFrameBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Orientation I M}

/-- Let `A` and `B` be positively oriented frames whose `i`-th vectors agree for every `i` other
than `k`, and let `w` be the `k`-th vector of `B`, as a tangent vector at the base point of `A`
(so the two frames are at the same point).  For `t` between `0` and `1`, replacing the `k`-th
vector of `A` by the combination `(1 - t) • A_k + t • w` gives a positively oriented frame. -/
theorem isOrientedFrame_update_segment (A B : OrientedFrameBundle o) (k : Fin (finrank ℝ E))
    (hvec : ∀ i, i ≠ k → A.1.2 i = B.1.2 i) {w : TangentSpace I A.1.1}
    (hw : (⟨A.1.1, w⟩ : TangentBundle I M) = B.1.2 k) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsOrientedFrame o (A.1.1, Function.update A.1.2 k ⟨A.1.1, (1 - t) • vec A k + t • w⟩) := by
  obtain ⟨⟨x, FA⟩, hA⟩ := A
  obtain ⟨⟨x', FB⟩, hB⟩ := B
  change TangentSpace I x at w
  change ∀ i, i ≠ k → FA i = FB i at hvec
  change (⟨x, w⟩ : TangentBundle I M) = FB k at hw
  obtain ⟨bB, hbB, hFB⟩ := hB
  change ∀ i, FB i = ⟨x', bB i⟩ at hFB
  change bB.orientation = o.toFun x' at hbB
  obtain rfl : x = x' := by
    have h := congrArg Bundle.TotalSpace.proj hw
    rw [hFB k] at h
    exact h
  obtain ⟨bA, hbA, hFA⟩ := hA
  change ∀ i, FA i = ⟨x, bA i⟩ at hFA
  change bA.orientation = o.toFun x at hbA
  have hwB : w = bB k := Bundle.TotalSpace.mk_inj.1 (hw.trans (hFB k))
  have hoff : ∀ i, i ≠ k → bA i = bB i := fun i hi =>
    Bundle.TotalSpace.mk_inj.1 (((hFA i).symm.trans (hvec i hi)).trans (hFB i))
  obtain ⟨c, hc, hcv⟩ := bA.exists_basis_update_segment bB (hbA.trans hbB.symm) k hoff ht0 ht1
  have hAk : vec (⟨(x, FA), ⟨bA, hbA, hFA⟩⟩ : OrientedFrameBundle o) k = bA k := by
    change (FA k).2 = bA k
    rw [hFA k]
  refine ⟨c, hc.trans hbA, fun i => ?_⟩
  change Function.update FA k ⟨x, (1 - t) • vec (⟨(x, FA), _⟩ : OrientedFrameBundle o) k + t • w⟩ i
    = ⟨x, c i⟩
  rw [hcv]
  by_cases h : i = k
  · subst h
    rw [Function.update_self, Function.update_self, hAk, hwB]
  · rw [Function.update_of_ne h, Function.update_of_ne h]
    exact hFA i

/-- Two continuous maps `a`, `b` from a space `P` to the oriented frame bundle such that, for
every `p`, the frames `a p` and `b p` are at the same point and have the same `i`-th vector for
every `i` other than `k`, are homotopic relative to a set on which they agree: the `k`-th vector
of `a p` is moved to that of `b p` in a straight line. -/
theorem homotopicRel_of_eq_off {P : Type*} [TopologicalSpace P]
    (a b : C(P, OrientedFrameBundle o)) (k : Fin (finrank ℝ E))
    (hbase : ∀ p, (a p).1.1 = (b p).1.1)
    (hvec : ∀ p i, i ≠ k → (a p).1.2 i = (b p).1.2 i) {A : Set P} (hA : ∀ p ∈ A, a p = b p) :
    a.HomotopicRel b A := by
  set w : ∀ p, TangentSpace I (a p).1.1 := fun p =>
    cast (congrArg (TangentSpace I) (hbase p).symm) (vec (b p) k)
  have hmk : ∀ p, (⟨(a p).1.1, w p⟩ : TangentBundle I M) = (b p).1.2 k := fun p =>
    (Bundle.TotalSpace.mk_cast (hbase p).symm (vec (b p) k)).trans (totalSpaceMk_vec (b p) k)
  set G : unitInterval × P → OrientedFrameBundle o := fun y =>
    ⟨((a y.2).1.1, Function.update (a y.2).1.2 k
      ⟨(a y.2).1.1, (1 - (y.1 : ℝ)) • vec (a y.2) k + (y.1 : ℝ) • w y.2⟩),
      isOrientedFrame_update_segment (a y.2) (b y.2) k (hvec y.2) (hmk y.2) y.1.2.1 y.1.2.2⟩

  have hGc : Continuous G := by
    have ha : Continuous fun y : unitInterval × P => (a y.2).1 :=
      continuous_subtype_val.comp (a.continuous.comp continuous_snd)
    have hb : Continuous fun y : unitInterval × P => (b y.2).1 :=
      continuous_subtype_val.comp (b.continuous.comp continuous_snd)
    have hx : Continuous fun y : unitInterval × P => (a y.2).1.1 := continuous_fst.comp ha
    refine Continuous.subtype_mk (hx.prodMk (continuous_pi fun i => ?_)) _
    by_cases h : i = k
    · subst h
      simp only [Function.update_self]
      refine Bundle.continuous_totalSpace_smul_add_smul (F := E) (E := TangentSpace I) hx
        (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
        (continuous_subtype_val.comp continuous_fst) ?_ ?_
      · simp only [totalSpaceMk_vec]
        exact (continuous_apply i).comp (continuous_snd.comp ha)
      · simp only [hmk]
        exact (continuous_apply i).comp (continuous_snd.comp hb)
    · simp only [Function.update_of_ne h]
      exact (continuous_apply i).comp (continuous_snd.comp ha)
  refine ⟨⟨⟨⟨G, hGc⟩, fun p => ?_, fun p => ?_⟩, fun t p hp => ?_⟩⟩
  · change G (0, p) = a p
    apply Subtype.ext
    refine Prod.ext rfl ?_
    funext i
    change Function.update (a p).1.2 k ⟨(a p).1.1,
      (1 - ((0 : unitInterval) : ℝ)) • vec (a p) k + ((0 : unitInterval) : ℝ) • w p⟩ i =
        (a p).1.2 i
    by_cases h : i = k
    · subst h
      rw [Function.update_self, Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
      exact totalSpaceMk_vec (a p) i
    · rw [Function.update_of_ne h]
  · change G (1, p) = b p
    apply Subtype.ext
    refine Prod.ext (hbase p) ?_
    funext i
    change Function.update (a p).1.2 k ⟨(a p).1.1,
      (1 - ((1 : unitInterval) : ℝ)) • vec (a p) k + ((1 : unitInterval) : ℝ) • w p⟩ i =
        (b p).1.2 i
    by_cases h : i = k
    · subst h
      rw [Function.update_self, Set.Icc.coe_one, sub_self, one_smul, zero_smul, zero_add]
      exact hmk p
    · rw [Function.update_of_ne h]
      exact hvec p i h
  · change G (t, p) = a p
    have hw : w p = vec (a p) k := by
      refine Bundle.TotalSpace.mk_inj.1 ((hmk p).trans ?_)
      rw [← hA p hp]
      exact (totalSpaceMk_vec (a p) k).symm
    apply Subtype.ext
    refine Prod.ext rfl ?_
    funext i
    change Function.update (a p).1.2 k ⟨(a p).1.1,
      (1 - (t : ℝ)) • vec (a p) k + (t : ℝ) • w p⟩ i = (a p).1.2 i
    by_cases h : i = k
    · subst h
      rw [Function.update_self, hw, ← add_smul, sub_add_cancel, one_smul]
      exact totalSpaceMk_vec (a p) i
    · rw [Function.update_of_ne h]

/-- Two continuous maps `a`, `b` from a space `P` to the oriented frame bundle such that, for
every `p`, the frames `a p` and `b p` are at the same point and have the same `i`-th vector for
every `i` other than `k`, are homotopic. -/
theorem homotopic_of_eq_off {P : Type*} [TopologicalSpace P]
    (a b : C(P, OrientedFrameBundle o)) (k : Fin (finrank ℝ E))
    (hbase : ∀ p, (a p).1.1 = (b p).1.1)
    (hvec : ∀ p i, i ≠ k → (a p).1.2 i = (b p).1.2 i) : a.Homotopic b :=
  (homotopicRel_of_eq_off a b k hbase hvec (A := ∅) fun _ => False.elim).homotopic

end OrientedFrameBundle

end Manifold
