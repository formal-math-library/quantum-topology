/-
The halves of the segments of a drawn diagram in the plane.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.QuantumValue.StrandColouring
import Canon.LinkPoly.MOYEvaluation
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The halves of the segments of a drawn diagram

The halves of the segments of a drawn diagram meet only at its vertices and crossings.  A small tilt
of the plane makes a segment go down exactly if its direction has its angle in `[π, 2π)`.

## Main definitions

* `GlFoam.tilt`: the height of a point of the tilted plane.
* `GlFoam.DrawnDiagram.IsTilt`: the segments go up and down in the tilted plane as they should.
* `GlFoam.DrawnDiagram.branch`: the segments of the crossings.
* `GlFoam.DrawnDiagram.IsEvent`: the halves that start at a crossing or where the diagram turns from
  up to down or from down to up.

## Main results

* `GlFoam.DrawnDiagram.exists_branch_of_lineMap_eq`: different segments meet only at crossings.
* `GlFoam.DrawnDiagram.dir_succEdge_ne_smul`: the diagram does not turn back at a vertex.
-/

noncomputable section

namespace GlFoam

open Filter Set
open scoped Topology

/-- The height of a point when the plane is tilted by `ε`. -/
def tilt (ε : ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ := LinearMap.snd ℝ ℝ ℝ + ε • LinearMap.fst ℝ ℝ ℝ

theorem tilt_apply (ε : ℝ) (p : ℝ × ℝ) : tilt ε p = p.2 + ε * p.1 := rfl

theorem continuous_tilt (ε : ℝ) : Continuous (tilt ε) :=
  continuous_snd.add (continuous_const.mul continuous_fst)

/-- Vectors with heights of different signs are independent unless they are opposite. -/
theorem planeCross_ne_zero {ε : ℝ} {u v : ℝ × ℝ} (h : tilt ε u * tilt ε v < 0)
    (hv : ∀ μ < (0 : ℝ), v ≠ μ • u) : planeCross u v ≠ 0 := fun h0 => by
  have hu : tilt ε u ≠ 0 := fun h' => by simp [h'] at h
  refine hv (tilt ε v / tilt ε u) (div_neg_iff.2 ((mul_neg_iff.1 h).symm.imp And.symm And.symm))
    (Prod.ext ?_ ?_) <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    rw [div_mul_eq_mul_div, eq_div_iff hu, tilt_apply, tilt_apply] <;> rw [planeCross] at h0
  · linear_combination -h0
  · linear_combination ε * h0

namespace DrawnDiagram

variable (D : DrawnDiagram)

/-- After the tilt a segment goes down exactly if its direction points down. -/
def IsTilt (ε : ℝ) : Prop :=
  ∀ e, (PointsDown (D.dir e) → tilt ε (D.dir e) < 0) ∧
    (¬ PointsDown (D.dir e) → 0 < tilt ε (D.dir e))

/-- A small tilt will do. -/
theorem exists_isTilt : ∃ ε, D.IsTilt ε := by
  have key : ∀ e, ∀ᶠ ε in 𝓝[>] (0 : ℝ), (PointsDown (D.dir e) → tilt ε (D.dir e) < 0) ∧
      (¬ PointsDown (D.dir e) → 0 < tilt ε (D.dir e)) := fun e => by
    obtain ⟨a, b, hab⟩ : ∃ a b : ℝ, D.dir e = (a, b) := ⟨_, _, rfl⟩
    have h0 : (a, b) ≠ 0 := hab ▸ D.dir_ne_zero e
    have hlim : Tendsto (fun ε : ℝ => b + ε * a) (𝓝[>] 0) (𝓝 b) := by
      have : Tendsto (fun ε : ℝ => b + ε * a) (𝓝 0) (𝓝 (b + 0 * a)) :=
        (continuous_const.add (continuous_id.mul continuous_const)).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    simp only [hab, tilt_apply, PointsDown]
    rcases lt_trichotomy b 0 with hb | hb | hb
    · filter_upwards [hlim.eventually_lt_const hb] with ε hε
      exact ⟨fun _ => hε, fun h => absurd (.inl hb) h⟩
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      simp only [hb, lt_irrefl, true_and, false_or, zero_add, not_lt]
      have ha : a ≠ 0 := fun ha => h0 (by simp [ha, hb])
      exact ⟨fun h => mul_neg_of_pos_of_neg hε h, fun h => mul_pos hε (lt_of_le_of_ne h ha.symm)⟩
    · filter_upwards [hlim.eventually_const_lt hb] with ε hε
      exact ⟨fun h => (h.elim (fun h => hb.not_gt h) fun h => hb.ne' h.1).elim, fun _ => hε⟩
  exact (eventually_all.2 key).exists

/-- The segments of a crossing. -/
def branch (q : Fin D.numCrossings × Bool) : Fin D.numEdges :=
  if q.2 then D.overEdge q.1 else D.underEdge q.1

theorem branch_injective : Function.Injective D.branch := by
  rintro ⟨c, b⟩ ⟨c', b'⟩ h
  have key := @(D.crossing_injective)
  cases b <;> cases b' <;> simp only [branch, Bool.false_eq_true, if_true, if_false] at h
  · exact congrArg (·, false) (Sum.inr_injective (key (a₁ := .inr c) (a₂ := .inr c') h))
  · exact absurd (key (a₁ := .inr c) (a₂ := .inl c') h) (by simp)
  · exact absurd (key (a₁ := .inl c) (a₂ := .inr c') h) (by simp)
  · exact congrArg (·, true) (Sum.inl_injective (key (a₁ := .inl c) (a₂ := .inl c') h))

theorem isPlain_iff_branch {e : Fin D.numEdges} : D.IsPlain e ↔ ∀ q, D.branch q ≠ e := by
  simp [IsPlain, branch, forall_and, and_comm]

/-- The two halves of a segment of a crossing meet at the crossing. -/
theorem cut_branch (q : Fin D.numCrossings × Bool) : D.cut (D.branch q) = D.crossingPoint q.1 := by
  rcases q with ⟨c, _ | _⟩
  exacts [(D.cut_eq c).2, (D.cut_eq c).1]

/-- Where a point of a half lies on its segment. -/
theorem exists_position (e : Fin D.numEdges) : ∃ κ ∈ Ioo (0 : ℝ) 1, ∀ b a,
    AffineMap.lineMap (D.halfTail (e, b)) (D.halfHead (e, b)) a =
      AffineMap.lineMap (D.tail e) (D.head e) (if b then κ + a * (1 - κ) else a * κ) := by
  obtain ⟨κ, hκ, h⟩ := D.exists_cut_eq e
  refine ⟨κ, hκ, fun b a => ?_⟩
  cases b
  · simp only [halfTail, halfHead, Bool.false_eq_true, if_false, h, AffineMap.lineMap_apply,
      vsub_eq_sub, vadd_eq_add]
    module
  · simp only [halfTail, halfHead, if_true, h, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    module

/-- A half of a segment has its direction. -/
theorem exists_halfHead_sub (x : Fin D.numEdges × Bool) :
    ∃ r : ℝ, 0 < r ∧ D.halfHead x - D.halfTail x = r • D.dir x.1 := by
  obtain ⟨e, b⟩ := x
  obtain ⟨κ, hκ, h⟩ := D.exists_position e
  have h0 := h b 0
  have h1 := h b 1
  rw [AffineMap.lineMap_apply_zero] at h0
  rw [AffineMap.lineMap_apply_one] at h1
  refine ⟨if b then 1 - κ else κ, by cases b; exacts [hκ.1, sub_pos.2 hκ.2], ?_⟩
  rw [h0, h1, dir]
  cases b <;> simp only [Bool.false_eq_true, if_true, if_false, AffineMap.lineMap_apply,
    vsub_eq_sub, vadd_eq_add] <;> module

/-- The points of the halves of a segment are different, except for the last point of the first. -/
theorem eq_of_lineMap_eq {e : Fin D.numEdges} {b b' : Bool} {a a' : ℝ} (ha : a ∈ Ico (0 : ℝ) 1)
    (ha' : a' ∈ Ico (0 : ℝ) 1)
    (h : AffineMap.lineMap (D.halfTail (e, b)) (D.halfHead (e, b)) a =
      AffineMap.lineMap (D.halfTail (e, b')) (D.halfHead (e, b')) a') : b = b' ∧ a = a' := by
  obtain ⟨κ, hκ, hpos⟩ := D.exists_position e
  rw [hpos, hpos] at h
  have h := AffineMap.lineMap_injective ℝ (D.tail_ne_head e) h
  obtain ⟨h₀, h₁⟩ := hκ
  obtain ⟨h₂, h₃⟩ := ha
  obtain ⟨h₂', h₃'⟩ := ha'
  cases b <;> cases b' <;> simp only [Bool.false_eq_true, if_false, if_true] at h
  · exact ⟨rfl, mul_right_cancel₀ h₀.ne' h⟩
  · nlinarith
  · nlinarith
  · exact ⟨rfl, mul_right_cancel₀ (sub_pos.2 h₁).ne' (add_left_cancel h)⟩

/-- The directions of the two branches of a crossing are independent. -/
theorem det2_branch_ne_zero {q q' : Fin D.numCrossings × Bool} (h : q.1 = q'.1) (h' : q.2 ≠ q'.2) :
    det2 (D.dir (D.branch q)) (D.dir (D.branch q')) ≠ 0 := by
  obtain ⟨c, b⟩ := q
  obtain ⟨c', b'⟩ := q'
  obtain rfl : c = c' := h
  have hc := (D.crosses c).1
  cases b <;> cases b'
  · exact absurd rfl h'
  · intro e
    refine hc ?_
    simp only [det2, branch, dir, Bool.false_eq_true, if_false, if_true] at e ⊢
    linarith
  · exact hc
  · exact absurd rfl h'

/-- **The points of different segments are different, except for crossings.** -/
theorem exists_branch_of_lineMap_eq {e e' : Fin D.numEdges} (hee : e ≠ e') {b b' : Bool} {a a' : ℝ}
    (ha : a ∈ Ico (0 : ℝ) 1) (ha' : a' ∈ Ico (0 : ℝ) 1)
    (h : AffineMap.lineMap (D.halfTail (e, b)) (D.halfHead (e, b)) a =
      AffineMap.lineMap (D.halfTail (e', b')) (D.halfHead (e', b')) a') :
    (∃ q q' : Fin D.numCrossings × Bool, q.1 = q'.1 ∧ q.2 ≠ q'.2 ∧ D.branch q = e ∧
      D.branch q' = e') ∧ (b = true ∧ a = 0) ∧ b' = true ∧ a' = 0 := by
  choose κ hκ hpos using D.exists_position
  have hlt : ∀ e b, ∀ a ∈ Ico (0 : ℝ) 1, ∃ A ∈ Ico (0 : ℝ) 1, (A = κ e → b = true ∧ a = 0) ∧
      AffineMap.lineMap (D.halfTail (e, b)) (D.halfHead (e, b)) a =
        AffineMap.lineMap (D.tail e) (D.head e) A := by
    rintro e (_ | _) a ⟨h₀, h₁⟩ <;> obtain ⟨h₂, h₃⟩ := hκ e
    · refine ⟨a * κ e, ⟨mul_nonneg h₀ h₂.le, by nlinarith⟩, fun h => ?_, hpos e false a⟩
      nlinarith
    · refine ⟨κ e + a * (1 - κ e), ⟨by nlinarith, by nlinarith⟩, fun h => ⟨rfl, ?_⟩, hpos e true a⟩
      exact (mul_eq_zero.1 (add_eq_left.1 h)).resolve_right (by linarith)
  obtain ⟨A, hA, hA', e₁⟩ := hlt e b a ha
  obtain ⟨B, hB, hB', e₂⟩ := hlt e' b' a' ha'
  rw [e₁, e₂] at h
  clear e₁ e₂
  by_cases hc : ∃ q q' : Fin D.numCrossings × Bool, q.1 = q'.1 ∧ q.2 ≠ q'.2 ∧ D.branch q = e ∧
      D.branch q' = e'
  · refine ⟨hc, ?_⟩
    obtain ⟨q, q', hq, hq', rfl, rfl⟩ := hc
    have hcut : ∀ q, D.crossingPoint q.1 = AffineMap.lineMap (D.tail (D.branch q))
        (D.head (D.branch q)) (κ (D.branch q)) := fun q => by
      have := hpos (D.branch q) true 0
      rw [AffineMap.lineMap_apply_zero] at this
      rw [← D.cut_branch]
      simpa [halfTail] using this
    have h₄ := (hcut q).symm.trans ((congrArg _ hq).trans (hcut q'))
    have hdet := D.det2_branch_ne_zero hq hq'
    have key : (A - κ (D.branch q)) • D.dir (D.branch q) =
        (B - κ (D.branch q')) • D.dir (D.branch q') := by
      simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at h h₄
      rw [sub_smul, sub_smul, dir, dir, sub_eq_sub_iff_sub_eq_sub]
      linear_combination (exp := 1) h - h₄
    have key₁ := congrArg Prod.fst key
    have key₂ := congrArg Prod.snd key
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at key₁ key₂
    simp only [det2] at hdet
    refine ⟨hA' ?_, hB' ?_⟩
    · refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_right hdet)
      linear_combination key₁ * (D.dir (D.branch q')).2 - key₂ * (D.dir (D.branch q')).1
    · refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_right hdet)
      linear_combination key₁ * (D.dir (D.branch q)).2 - key₂ * (D.dir (D.branch q)).1
  · exfalso
    have hm := D.meet e e' hee (fun c => ⟨fun hh => hc ⟨(c, true), (c, false), rfl, by simp, hh⟩,
      fun hh => hc ⟨(c, false), (c, true), rfl, by simp, hh.2, hh.1⟩⟩)
    have hmem : ∀ e, ∀ A ∈ Ico (0 : ℝ) 1, AffineMap.lineMap (D.tail e) (D.head e) A ∈
        segment ℝ (D.tail e) (D.head e) ∧
        (AffineMap.lineMap (D.tail e) (D.head e) A ∈ ({D.tail e, D.head e} : Set (ℝ × ℝ)) →
          AffineMap.lineMap (D.tail e) (D.head e) A = D.tail e) := fun e A hA => by
      refine ⟨segment_eq_image_lineMap ℝ (D.tail e) (D.head e) ▸
        mem_image_of_mem _ (Ico_subset_Icc_self hA), fun h => h.resolve_right fun h => ?_⟩
      have := AffineMap.lineMap_injective ℝ (D.tail_ne_head e)
        ((mem_singleton_iff.1 h).trans (AffineMap.lineMap_apply_one _ _).symm)
      exact hA.2.ne this
    have h₁ := hm ⟨(hmem e A hA).1, h ▸ (hmem e' B hB).1⟩
    have h₂ := (hmem e A hA).2 h₁.1
    have h₃ := (hmem e' B hB).2 (h ▸ h₁.2)
    have ht : D.tail e = D.tail e' := h₂.symm.trans (h.trans h₃)
    obtain ⟨f, hf, -⟩ := D.existsUnique_prev e
    exact hee ((D.existsUnique_next f).unique hf.symm (ht ▸ hf.symm))

/-- The diagram does not turn back at a vertex. -/
theorem dir_succEdge_ne_smul (x : Fin D.numEdges) {μ : ℝ} (hμ : μ < 0) :
    D.dir (D.succEdge x) ≠ μ • D.dir x := fun hdir => by
  obtain ⟨r, hr, e₁⟩ := D.exists_halfHead_sub (x, true)
  obtain ⟨r', hr', e₂⟩ := D.exists_halfHead_sub (D.succEdge x, false)
  have hne : x ≠ D.succEdge x := fun hx => D.tail_ne_head x (by
    conv_lhs => rw [hx]
    exact D.tail_succEdge x)
  obtain ⟨δ, hδ, h₁, h₂⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ δ * r < r' * -μ := by
    have hpos : 0 < r' * -μ / r := div_pos (mul_pos hr' (neg_pos.2 hμ)) hr
    obtain ⟨δ, h₁, h₂⟩ := exists_between (lt_min one_pos hpos)
    exact ⟨δ, h₁, h₂.trans_le (min_le_left _ _),
      (lt_div_iff₀ hr).1 (h₂.trans_le (min_le_right _ _))⟩
  have hq : 0 < r' * -μ := mul_pos hr' (neg_pos.2 hμ)
  have h := D.exists_branch_of_lineMap_eq hne (b := true) (b' := false) (a := 1 - δ)
    (a' := δ * r / (r' * -μ)) ⟨by linarith, by linarith⟩
    ⟨(div_pos (mul_pos hδ hr) hq).le, (div_lt_one hq).2 h₂⟩ (by
      have e₃ : D.halfHead (x, true) = D.head x := rfl
      have e₄ : D.halfTail (D.succEdge x, false) = D.head x := D.tail_succEdge x
      have e₅ : D.halfTail (x, true) = D.head x - r • D.dir x := by rw [← e₁, e₃]; module
      rw [AffineMap.lineMap_apply, AffineMap.lineMap_apply, vsub_eq_sub, vsub_eq_sub, e₁, e₂, hdir,
        e₅, e₄, vadd_eq_add, vadd_eq_add, smul_smul, smul_smul, smul_smul]
      have e₆ : δ * r / (r' * -μ) * r' * μ = -(δ * r) := by
        have := hr'.ne'
        have := hμ.ne
        field_simp
      rw [e₆]
      module)
  exact absurd h.2.2.1 (by simp)

/-- The half starts at a crossing, or the diagram turns from up to down or from down to up where it
starts. -/
def IsEvent (x : Fin D.numEdges × Bool) : Prop :=
  if x.2 then ¬ D.IsPlain x.1
  else ∃ y, D.succEdge y = x.1 ∧ ¬ (PointsDown (D.dir y) ↔ PointsDown (D.dir x.1))

/-- Every half follows a half, which has its direction up to the tilt if it starts at no event. -/
theorem exists_nextHalf_eq (x : Fin D.numEdges × Bool) : ∃ y, D.nextHalf y = x ∧
    (¬ D.IsEvent x → (PointsDown (D.dir y.1) ↔ PointsDown (D.dir x.1))) := by
  obtain ⟨e, b⟩ := x
  cases b
  · obtain ⟨y, rfl⟩ := D.succEdge.surjective e
    refine ⟨(y, true), rfl, fun h => ?_⟩
    by_contra h'
    exact h ⟨y, rfl, h'⟩
  · exact ⟨(e, false), rfl, fun _ => Iff.rfl⟩

end DrawnDiagram

end GlFoam

end
