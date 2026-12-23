/-
Classes of maps to the circle on a surface cut along bands.
-/
import Canon.Lemmas.Topology.Bruschlinsky
import Canon.Lemmas.Topology.BruschlinskyTorsion
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Cutting along bands whose cores are half a basis

Let a space be a preconnected compact piece `P` with finitely many bands `S¹ × [-1, 1]` glued
along both ends.  If a class of maps to the circle on the glued space is determined by its degrees
along the cores of the bands and along as many further circles, then a class on `P` with degree
zero along all ends is zero: it extends over the bands, the classes that wind across the bands
account for the degrees along the further circles up to a multiple, and there is no torsion.

## Main results

* `TopologicalFour.InfiniteCyclic.eq_zero_of_degree_bandEnd`.
-/

open Set Topology Bruschlinsky

noncomputable section

namespace TopologicalFour.InfiniteCyclic

variable {ι : Type*} [TopologicalSpace ι]

/-- The end `S¹ × {±1}` of the band of index `e.1`. -/
def bandEnd (e : ι × Bool) : C(Circle, ι × Circle × Icc (-1 : ℝ) 1) :=
  ⟨fun z => (e.1, z, bif e.2 then ⟨1, right_mem_Icc.2 (by norm_num)⟩
    else ⟨-1, left_mem_Icc.2 (by norm_num)⟩), by fun_prop⟩

/-- The core `S¹ × {0}` of the band of index `i`. -/
def bandCore (i : ι) : C(Circle, ι × Circle × Icc (-1 : ℝ) 1) :=
  ⟨fun z => (i, z, ⟨0, by norm_num⟩), by fun_prop⟩

omit [TopologicalSpace ι] in
/-- An injective endomorphism of `ℤ^ι` reaches a non-zero multiple of every vector. -/
theorem exists_smul_eq_of_injective [Fintype ι] {L : (ι → ℤ) →ₗ[ℤ] (ι → ℤ)}
    (hL : Function.Injective L) (v : ι → ℤ) : ∃ N : ℤ, N ≠ 0 ∧ ∃ m, L m = N • v := by
  classical
  set M := LinearMap.toMatrix' L with hM
  have hdet : M.det ≠ 0 := fun h0 => by
    obtain ⟨w, hw, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    refine hw (hL ?_)
    rw [map_zero, ← hw0, hM, LinearMap.toMatrix'_mulVec]
  refine ⟨M.det, hdet, M.adjugate.mulVec v, ?_⟩
  rw [← LinearMap.toMatrix'_mulVec L, ← hM, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
    Matrix.smul_mulVec, Matrix.one_mulVec]

variable [DiscreteTopology ι] [Finite ι] {P Y : Type*} [TopologicalSpace P] [CompactSpace P]
  [PreconnectedSpace P] [TopologicalSpace Y] [T2Space Y]

/-- **A class on the cut space with degree zero along all ends is zero**, when the classes on
the glued space are determined by their degrees along the cores and along as many further
circles. -/
theorem eq_zero_of_degree_bandEnd {a : C(P, Y)} {q : C(ι × Circle × Icc (-1 : ℝ) 1, Y)}
    {n : ι × Bool → C(Circle, P)} (h : IsCircleGluing a q n bandEnd) (b : ι → C(Circle, Y))
    (hdeg : ∀ γ : H1 Y, (∀ i, degree (q.comp (bandCore i)) γ = 0) →
      (∀ i, degree (b i) γ = 0) → γ = 0)
    (α : H1 P) (hα : ∀ e, degree (n e) α = 0) : α = 0 := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have : CompactSpace ι := Finite.compactSpace
  -- the classes that wind across the bands
  let f : (ι → ℤ) → ι × Bool → ℤ := fun m e => bif e.2 then m e.1 else 0
  choose B hB using fun m => h.exists_isBoundary (f m)
  have hadd : ∀ m m', B (m + m') = B m + B m' := fun m m' => by
    refine (hB _).eq h ?_
    have e : f (m + m') = f m + f m' := by
      funext ⟨i, b⟩
      cases b <;> simp [f]
    exact e ▸ (hB m).add h (hB m')
  have hcore : ∀ m i, degree (q.comp (bandCore i)) (B m) = 0 := fun m i => by
    rw [← degree_pullback, ((hB m).pullback_eq_zero h).2, map_zero]
  have hker : ∀ m, B m = 0 → m = 0 := by
    intro m hm
    obtain ⟨F, w, hF, hwa, hwb, hw⟩ := hB m
    rw [hm, cls_eq_zero_iff] at hw
    obtain ⟨G, hG⟩ := hw
    funext i
    have hP : ∀ p p', G (a p) = G (a p') := by
      intro p p'
      have : Nonempty P := ⟨p⟩
      obtain ⟨k, hk⟩ := Circle.exists_int_of_exp_eq (F := fun p => G (a p)) (G := fun _ => (0 : ℝ))
        (by fun_prop) continuous_const fun p => by rw [← hG, hwa, Circle.exp_zero]
      rw [hk, hk]
    have : PreconnectedSpace (Icc (-1 : ℝ) 1) :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
    have : Nonempty (Icc (-1 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
    obtain ⟨k, hk⟩ := Circle.exists_int_of_exp_eq (A := Icc (-1 : ℝ) 1)
      (F := fun s => F (i, 1, s)) (G := fun s => G (q (i, 1, s)))
      (by fun_prop) (by fun_prop) fun s => by rw [← hG, hwb]
    have h1 := hk ⟨1, right_mem_Icc.2 (by norm_num)⟩
    have h0 := hk ⟨-1, left_mem_Icc.2 (by norm_num)⟩
    have e1 : (f m (i, true) : ℝ) * (2 * Real.pi) = F (i, 1, ⟨1, right_mem_Icc.2 (by norm_num)⟩) :=
      (hF (i, true) 1).symm
    have e0 : (f m (i, false) : ℝ) * (2 * Real.pi) = F (i, 1, ⟨-1, left_mem_Icc.2 (by norm_num)⟩) :=
      (hF (i, false) 1).symm
    have q1 : q (i, 1, ⟨1, right_mem_Icc.2 (by norm_num)⟩) = a (n (i, true) 1) :=
      (h.comm (i, true) 1).symm
    have q0 : q (i, 1, ⟨-1, left_mem_Icc.2 (by norm_num)⟩) = a (n (i, false) 1) :=
      (h.comm (i, false) 1).symm
    rw [← e1, q1, hP _ (n (i, false) 1)] at h1
    rw [← e0, q0] at h0
    simp only [f, cond_true, cond_false, Int.cast_zero, zero_mul] at h1 h0
    have : (m i : ℝ) * (2 * Real.pi) = 0 := by linarith
    simpa [Real.pi_ne_zero] using this
  let L : (ι → ℤ) →ₗ[ℤ] (ι → ℤ) := (AddMonoidHom.mk' (fun m i => degree (b i) (B m))
    (fun m m' => by funext i; simp [hadd])).toIntLinearMap
  have hL : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    exact fun m hm => hker m (hdeg _ (hcore m) fun i => congrFun hm i)
  -- the class extends over the bands
  obtain ⟨γ, hγa, hγq⟩ := h.exists_pullback_eq α 0 fun e => by rw [hα e, map_zero]
  obtain ⟨N, hN, m, hm⟩ := exists_smul_eq_of_injective hL fun i => degree (b i) γ
  have heq : N • γ = B m := by
    rw [← sub_eq_zero]
    refine hdeg _ (fun i => ?_) fun i => ?_
    · rw [map_sub, map_smul, hcore, ← degree_pullback, hγq, map_zero, smul_zero, sub_zero]
    · rw [map_sub, map_smul, sub_eq_zero]
      exact (congrFun hm i).symm
  have h0 : N • α = 0 := by
    rw [← hγa, ← map_smul, heq, ((hB m).pullback_eq_zero h).1]
  obtain ⟨u, rfl⟩ := cls_surjective α
  have hN' : (N.natAbs : ℤ) • cls u = 0 := by
    rcases Int.natAbs_eq N with e | e <;> rw [e] at h0
    · exact h0
    · simpa using h0
  rw [← cls_zsmul, cls_eq_zero_iff, zpow_natCast] at hN'
  exact cls_eq_zero_iff.2 (isNull_of_pow (Int.natAbs_ne_zero.2 hN) hN')

end TopologicalFour.InfiniteCyclic
