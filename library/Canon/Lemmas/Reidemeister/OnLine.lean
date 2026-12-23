/-
Points on a line of the plane, and segments on a line.
-/
import Canon.Lemmas.Reidemeister.PlaneLines
import Mathlib.Analysis.Convex.Between

/-!
# Collinear points of the plane

`Reidemeister.OnLine P Q R` says that the point `R` of the plane lies on the line through `P` and
`Q`, in terms of the determinant `Diagram.planeDet`.  The file collects what is needed to argue
with several lines through a moving point: two different points determine their line, a line is
parametrised by the real numbers, and on a parametrised line a segment is an interval.  It ends
with some statements on points between other points that hold in every real vector space.
-/

open Diagram Set

namespace Reidemeister

/-- The point `R` lies on the line through `P` and `Q`: the vectors from `P` to `Q` and from `P`
to `R` are dependent.  When `P = Q` this holds for every `R`. -/
def OnLine (P Q R : EuclideanSpace ℝ (Fin 2)) : Prop :=
  planeDet (Q - P) (R - P) = 0

/-- The condition `OnLine` in coordinates. -/
theorem onLine_iff {P Q R : EuclideanSpace ℝ (Fin 2)} :
    OnLine P Q R ↔ (Q 0 - P 0) * (R 1 - P 1) - (Q 1 - P 1) * (R 0 - P 0) = 0 := by
  simp [OnLine, planeDet]

theorem onLine_left (P Q : EuclideanSpace ℝ (Fin 2)) : OnLine P Q P := by
  simp [onLine_iff]

theorem onLine_right (P Q : EuclideanSpace ℝ (Fin 2)) : OnLine P Q Q := by
  rw [onLine_iff]; ring

theorem onLine_self (P R : EuclideanSpace ℝ (Fin 2)) : OnLine P P R := by
  simp [onLine_iff]

/-- Exchanging the two points that span the line. -/
theorem OnLine.symm {P Q R : EuclideanSpace ℝ (Fin 2)} (h : OnLine P Q R) : OnLine Q P R := by
  rw [onLine_iff] at h ⊢; linarith

/-- Exchanging the second spanning point with the point on the line. -/
theorem OnLine.swap {P Q R : EuclideanSpace ℝ (Fin 2)} (h : OnLine P Q R) : OnLine P R Q := by
  rw [onLine_iff] at h ⊢; linarith

/-- Rotating the three points. -/
theorem OnLine.rotate {P Q R : EuclideanSpace ℝ (Fin 2)} (h : OnLine P Q R) : OnLine Q R P := by
  rw [onLine_iff] at h ⊢; linarith

/-- Two points of the plane are equal when their coordinates are. -/
theorem plane_ext {P Q : EuclideanSpace ℝ (Fin 2)} (h0 : P 0 = Q 0) (h1 : P 1 = Q 1) : P = Q := by
  ext i; fin_cases i
  · exact h0
  · exact h1

/-- A point on the line through two different points `P` and `Q` is `P + t • (Q - P)` for some
real number `t`. -/
theorem OnLine.exists_param {P Q R : EuclideanSpace ℝ (Fin 2)} (h : OnLine P Q R) (hPQ : P ≠ Q) :
    ∃ t : ℝ, R = P + t • (Q - P) := by
  rw [onLine_iff] at h
  by_cases h0 : Q 0 - P 0 = 0
  · have h1 : Q 1 - P 1 ≠ 0 := by
      intro h1
      exact hPQ (plane_ext (by linarith) (by linarith))
    refine ⟨(R 1 - P 1) / (Q 1 - P 1), plane_ext ?_ ?_⟩
    · have : R 0 - P 0 = 0 := by
        rw [h0, zero_mul, zero_sub, neg_eq_zero] at h
        exact (mul_eq_zero.1 h).resolve_left h1
      simp [h0]; linarith
    · simp; field_simp; ring
  · refine ⟨(R 0 - P 0) / (Q 0 - P 0), plane_ext ?_ ?_⟩
    · simp; field_simp; ring
    · simp; field_simp; linarith

/-- The points `P + t • d` lie on the line through `P` and `P + d`. -/
theorem onLine_param (P d : EuclideanSpace ℝ (Fin 2)) (a b c : ℝ) :
    OnLine (P + a • d) (P + b • d) (P + c • d) := by
  simp [onLine_iff]; ring

/-- Three points on the line through two different points are collinear. -/
theorem OnLine.mono {P Q X Y T : EuclideanSpace ℝ (Fin 2)} (hPQ : P ≠ Q) (hX : OnLine P Q X)
    (hY : OnLine P Q Y) (hT : OnLine P Q T) : OnLine X Y T := by
  obtain ⟨a, rfl⟩ := hX.exists_param hPQ
  obtain ⟨b, rfl⟩ := hY.exists_param hPQ
  obtain ⟨c, rfl⟩ := hT.exists_param hPQ
  exact onLine_param P (Q - P) a b c

/-- If two different points `X`, `Y` lie on the line through `P` and `Q`, every point of the line
through `X` and `Y` lies on the line through `P` and `Q`. -/
theorem OnLine.anti {P Q X Y T : EuclideanSpace ℝ (Fin 2)} (hXY : X ≠ Y) (hX : OnLine P Q X)
    (hY : OnLine P Q Y) (hT : OnLine X Y T) : OnLine P Q T := by
  by_cases hPQ : P = Q
  · subst hPQ; exact onLine_self P T
  obtain ⟨a, rfl⟩ := hX.exists_param hPQ
  obtain ⟨b, rfl⟩ := hY.exists_param hPQ
  obtain ⟨c, rfl⟩ := hT.exists_param hXY
  have : P + a • (Q - P) + c • (P + b • (Q - P) - (P + a • (Q - P))) =
      P + (a + c * (b - a)) • (Q - P) := by
    apply plane_ext <;> simp <;> ring
  rw [this]
  have h := onLine_param P (Q - P) 0 1 (a + c * (b - a))
  simpa using h

/-- If two lines with dependent directions have a common point, the second lies on the first. -/
theorem onLine_of_parallel {P Q P' Q' T : EuclideanSpace ℝ (Fin 2)}
    (hpar : planeDet (Q - P) (Q' - P') = 0) (hT : OnLine P Q T) (hT' : OnLine P' Q' T)
    (hPQ' : P' ≠ Q') : OnLine P Q P' ∧ OnLine P Q Q' := by
  obtain ⟨t, rfl⟩ := hT'.exists_param hPQ'
  have h1 : OnLine P Q P' := by
    have e : P' - P = (P' + t • (Q' - P') - P) - t • (Q' - P') := by abel
    unfold OnLine at hT ⊢
    rw [e, planeDet_sub_right, planeDet_smul_right, hT, hpar, mul_zero, sub_zero]
  refine ⟨h1, ?_⟩
  have e : Q' - P = (P' - P) + (Q' - P') := by abel
  unfold OnLine at h1 ⊢
  rw [e, planeDet_add_right, h1, hpar, add_zero]

/-- The vectors between points of one line are dependent. -/
theorem planeDet_sub_eq_zero_of_onLine {P Q A B C D : EuclideanSpace ℝ (Fin 2)} (hPQ : P ≠ Q)
    (hA : OnLine P Q A) (hB : OnLine P Q B) (hC : OnLine P Q C) (hD : OnLine P Q D) :
    planeDet (B - A) (D - C) = 0 := by
  obtain ⟨a, rfl⟩ := hA.exists_param hPQ
  obtain ⟨b, rfl⟩ := hB.exists_param hPQ
  obtain ⟨c, rfl⟩ := hC.exists_param hPQ
  obtain ⟨d, rfl⟩ := hD.exists_param hPQ
  simp [planeDet]; ring

/-- A point of a segment lies on the line through its end points. -/
theorem onLine_of_mem_segment {P Q R : EuclideanSpace ℝ (Fin 2)} (h : R ∈ segment ℝ P Q) :
    OnLine P Q R := by
  rw [segment_eq_image'] at h
  obtain ⟨t, -, rfl⟩ := h
  have h := onLine_param P (Q - P) 0 1 t
  simpa using h

/-- On a parametrised line a segment is an interval of parameters. -/
theorem param_mem_segment_iff {P d : EuclideanSpace ℝ (Fin 2)} (hd : d ≠ 0) (a b s : ℝ) :
    P + s • d ∈ segment ℝ (P + a • d) (P + b • d) ↔ s ∈ uIcc a b := by
  have hinj : Function.Injective fun t : ℝ => P + t • d := by
    intro t t' h
    have h' : (t - t') • d = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact add_left_cancel h
    exact sub_eq_zero.1 ((smul_eq_zero.1 h').resolve_right hd)
  have himg : (fun t : ℝ => P + t • d) '' segment ℝ a b =
      segment ℝ (P + a • d) (P + b • d) := by
    have hf : ∀ t : ℝ, (AffineMap.lineMap P (P + d) : ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) t =
        P + t • d := by
      intro t
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_left, add_comm]
    have h := image_segment ℝ (AffineMap.lineMap P (P + d) : ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) a b
    rw [hf a, hf b] at h
    rw [← h]
    exact image_congr fun t _ => (hf t).symm
  rw [← himg, segment_eq_uIcc, hinj.mem_set_image]

/-- On a parametrised line a segment is an interval of parameters; a form for points that are
given with their parameters. -/
theorem mem_segment_iff_of_param {P d A B X : EuclideanSpace ℝ (Fin 2)} (hd : d ≠ 0) {a b s : ℝ}
    (hA : A = P + a • d) (hB : B = P + b • d) (hX : X = P + s • d) :
    X ∈ segment ℝ A B ↔ s ∈ uIcc a b := by
  subst hA hB hX
  exact param_mem_segment_iff hd a b s

/-- On the line through two different points `K` and `O`, every point lies between them, or
beyond `O`, or beyond `K`. -/
theorem OnLine.mem_segment_trichotomy {K O X : EuclideanSpace ℝ (Fin 2)} (h : OnLine K O X)
    (hKO : K ≠ O) : X ∈ segment ℝ K O ∨ O ∈ segment ℝ K X ∨ K ∈ segment ℝ X O := by
  obtain ⟨s, rfl⟩ := h.exists_param hKO
  have hd : O - K ≠ 0 := sub_ne_zero.2 (Ne.symm hKO)
  have h0 : K = K + (0 : ℝ) • (O - K) := by simp
  have h1 : O = K + (1 : ℝ) • (O - K) := by simp
  have e1 := param_mem_segment_iff (P := K) hd 0 1 s
  have e2 := param_mem_segment_iff (P := K) hd 0 s 1
  have e3 := param_mem_segment_iff (P := K) hd s 1 0
  rw [← h0, ← h1] at e1 e2 e3
  rw [e1, e2, e3, mem_uIcc, mem_uIcc, mem_uIcc]
  rcases le_total s 0 with hs | hs
  · exact Or.inr (Or.inr (Or.inl ⟨hs, zero_le_one⟩))
  · rcases le_total s 1 with hs' | hs'
    · exact Or.inl (Or.inl ⟨hs, hs'⟩)
    · exact Or.inr (Or.inl (Or.inl ⟨zero_le_one, hs'⟩))

/-- If two segments from `X` have a common point other than `X`, their other end points lie on
one line with `X`. -/
theorem onLine_of_mem_segment_of_mem_segment {U W X p : EuclideanSpace ℝ (Fin 2)}
    (hU : p ∈ segment ℝ U X) (hW : p ∈ segment ℝ W X) (hp : p ≠ X) : OnLine U W X :=
  OnLine.mono (Ne.symm hp) (onLine_of_mem_segment hU).rotate (onLine_of_mem_segment hW).rotate
    (onLine_left X p)

section Between

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Two points each of which lies between a point `K` and the other one are equal. -/
theorem eq_of_mem_segment_of_mem_segment {K A X : V} (hA : A ∈ segment ℝ K X)
    (hX : X ∈ segment ℝ K A) : A = X :=
  (wbtw_swap_right_iff ℝ K).1 ⟨mem_segment_iff_wbtw.1 hA, mem_segment_iff_wbtw.1 hX⟩

/-- The segment from `K` to a point of a segment that starts at `K` is contained in that
segment. -/
theorem segment_subset_of_mem_segment {K O X : V} (hX : X ∈ segment ℝ K O) :
    segment ℝ K X ⊆ segment ℝ K O :=
  (convex_segment K O).segment_subset (left_mem_segment ℝ K O) hX

/-- If `X` lies between `U` and `W`, the segments from `U` to `X` and from `W` to `X` meet only
at `X`. -/
theorem eq_of_mem_segment_of_mem_segment_of_between {U W X p : V} (hX : X ∈ segment ℝ U W)
    (hU : p ∈ segment ℝ U X) (hW : p ∈ segment ℝ W X) : p = X := by
  have h1 : Wbtw ℝ p X W :=
    (mem_segment_iff_wbtw.1 hX).trans_left_right (mem_segment_iff_wbtw.1 hU)
  have h2 : Wbtw ℝ X p W := (mem_segment_iff_wbtw.1 hW).symm
  exact (wbtw_swap_left_iff ℝ W).1 ⟨h1, h2⟩

/-- If `K'` lies between `K` and `X`, the segments from `K` to `K'` and from `K'` to `X` meet
only at `K'`. -/
theorem eq_of_mem_segment_of_mem_segment_of_between' {K K' X p : V} (hK' : K' ∈ segment ℝ K X)
    (h1 : p ∈ segment ℝ K K') (h2 : p ∈ segment ℝ K' X) : p = K' := by
  have h3 : Wbtw ℝ p K' X :=
    (mem_segment_iff_wbtw.1 hK').trans_left_right (mem_segment_iff_wbtw.1 h1)
  exact (wbtw_swap_left_iff ℝ X).1 ⟨h3, mem_segment_iff_wbtw.1 h2⟩

/-- Two points each of which lies between the other one and a point `X` are equal. -/
theorem eq_of_mem_segment_of_mem_segment' {K K' X : V} (hK' : K' ∈ segment ℝ K X)
    (hK : K ∈ segment ℝ K' X) : K = K' :=
  (wbtw_swap_left_iff ℝ X).1 ⟨mem_segment_iff_wbtw.1 hK', mem_segment_iff_wbtw.1 hK⟩

/-- If two segments from `K` have a common point other than `K`, one of them contains the far
end of the other. -/
theorem mem_segment_or_mem_segment {K X O p : V} (hX : p ∈ segment ℝ K X)
    (hO : p ∈ segment ℝ K O) (hp : p ≠ K) : X ∈ segment ℝ K O ∨ O ∈ segment ℝ K X := by
  rw [segment_eq_image'] at hX hO
  obtain ⟨a, ha, hpa⟩ := hX
  obtain ⟨b, hb, hpb⟩ := hO
  simp only at hpa hpb
  have hab' : b • (O - K) = a • (X - K) := add_left_cancel (hpb.trans hpa.symm)
  have ha0 : a ≠ 0 := by
    rintro rfl
    apply hp; rw [← hpa, zero_smul, add_zero]
  have hb0 : b ≠ 0 := by
    rintro rfl
    apply hp; rw [← hpb, zero_smul, add_zero]
  have hapos : 0 < a := lt_of_le_of_ne ha.1 (Ne.symm ha0)
  have hbpos : 0 < b := lt_of_le_of_ne hb.1 (Ne.symm hb0)
  rcases le_total b a with h | h
  · left
    rw [segment_eq_image']
    refine ⟨b / a, ⟨by positivity, (div_le_one hapos).2 h⟩, ?_⟩
    have : X - K = (b / a) • (O - K) := by
      rw [div_eq_inv_mul, mul_smul, hab', smul_smul, inv_mul_cancel₀ ha0, one_smul]
    simp only
    rw [← this]; abel
  · right
    rw [segment_eq_image']
    refine ⟨a / b, ⟨by positivity, (div_le_one hbpos).2 h⟩, ?_⟩
    have : O - K = (a / b) • (X - K) := by
      rw [div_eq_inv_mul, mul_smul, ← hab', smul_smul, inv_mul_cancel₀ hb0, one_smul]
    simp only
    rw [← this]; abel

end Between

end Reidemeister
