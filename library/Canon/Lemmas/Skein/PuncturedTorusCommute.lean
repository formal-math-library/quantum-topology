/-
Commutators of the classes of the curves of the once-punctured torus.
-/
import Canon.Lemmas.Skein.Punctured.Commutators
import Canon.Lemmas.Skein.Punctured.Independent
import Canon.Lemmas.Skein.PuncturedTorusWeight

/-!
# Commutators of curves of the once-punctured torus

For two slopes `u`, `v` with `det (u, v) = 1`, the classes `x_u`, `x_v` of the curves of these
slopes in the skein algebra of the once-punctured torus satisfy
`x_u x_v - x_v x_u = (A - A⁻¹) (x_(u + ε v) - x_(u - ε v))`, where `ε` is the sign of the
orientation.  So the skein algebra is commutative when `A = A⁻¹`, and otherwise the class of
the curve `Circle × {-1}` is not central.

## Main results

* `Skein.Punctured.slopeClass_mul_sub_mul`: the commutator of `x_u` and `x_v`.
* `Skein.Punctured.mul_comm_of_eq_inv`: the skein algebra is commutative when `A = A⁻¹`.
* `Skein.Punctured.curveClass_neg_meridian_mem_center_iff`: the class of the curve
  `Circle × {-1}` is central exactly when `A = A⁻¹`.
* `Skein.Punctured.curveClass_neg_meridian_notMem_span_one`: this class is not a multiple of
  the unit.
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace Skein.Punctured

open Skein.TorusProductToSum

variable (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- **The commutator of two curves crossing once.**  Under the product-to-sum formula
`x_a x_b = A x_(a + ε b) + A⁻¹ x_(a - ε b)` for the classes of the curves of slopes `a`, `b` of
determinant one, where `ε` is a sign, the classes of the curves of slopes `u`, `v` of
determinant one satisfy `x_u x_v - x_v x_u = (A - A⁻¹) (x_(u + ε v) - x_(u - ε v))`. -/
theorem slopeClass_mul_sub_mul {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hP1 : ∀ a b : ℤ × ℤ, a.1 * b.2 - a.2 * b.1 = 1 →
      slopeClass o' R A a * slopeClass o' R A b =
        (A : R) • slopeClass o' R A (a + ε • b) +
          ((A⁻¹ : Rˣ) : R) • slopeClass o' R A (a - ε • b))
    {u v : ℤ × ℤ} (huv : u.1 * v.2 - u.2 * v.1 = 1) :
    slopeClass o' R A u * slopeClass o' R A v - slopeClass o' R A v * slopeClass o' R A u =
      ((A : R) - ((A⁻¹ : Rˣ) : R)) •
        (slopeClass o' R A (u + ε • v) - slopeClass o' R A (u - ε • v)) := by
  have hu : IsCoprime u.1 u.2 := isCoprime_of_det_eq_one huv
  have h1 := hP1 u v huv
  have h2 := hP1 v (-u) (by simp only [Prod.fst_neg, Prod.snd_neg]; linarith)
  rw [slopeClass_neg o' R A hu] at h2
  have e1 : slopeClass o' R A (v + ε • -u) = slopeClass o' R A (u - ε • v) := by
    rcases hε with rfl | rfl
    · have hc : IsCoprime (u - (1 : ℤ) • v).1 (u - (1 : ℤ) • v).2 :=
        isCoprime_of_det_eq_one (b := v) (by simp; linarith)
      rw [← slopeClass_neg o' R A hc]
      congr 1
      ext <;> simp <;> ring
    · congr 1
      ext <;> simp <;> ring
  have e2 : slopeClass o' R A (v - ε • -u) = slopeClass o' R A (u + ε • v) := by
    rcases hε with rfl | rfl
    · congr 1
      ext <;> simp <;> ring
    · have hc : IsCoprime (u + (-1 : ℤ) • v).1 (u + (-1 : ℤ) • v).2 :=
        isCoprime_of_det_eq_one (b := v) (by simp; linarith)
      rw [← slopeClass_neg o' R A hc]
      congr 1
      ext <;> simp <;> ring
  rw [e1, e2] at h2
  rw [h1, h2]
  module

/-- **The skein algebra of the once-punctured torus is commutative when `A = A⁻¹`.** -/
theorem mul_comm_of_eq_inv (hA : (A : R) = ((A⁻¹ : Rˣ) : R)) (x y : SkeinAlgebra o' R A) :
    x * y = y * x := by
  obtain ⟨ε, c, hε, hP1, hP2⟩ := exists_sign_unit_slopeClass_relations o' R A
  have hcomm : ∀ u v : ℤ × ℤ, u.1 * v.2 - u.2 * v.1 = 1 →
      slopeClass o' R A u * slopeClass o' R A v = slopeClass o' R A v * slopeClass o' R A u := by
    intro u v huv
    have h := slopeClass_mul_sub_mul o' R A hε hP1 huv
    rw [hA, sub_self, zero_smul] at h
    exact sub_eq_zero.1 h
  have h12 := hcomm (1, 0) (0, 1) (by norm_num)
  have h32 := hcomm ((1, 0) + ε • (0, 1)) (0, 1) (by simp)
  have h13 : slopeClass o' R A (1, 0) * slopeClass o' R A ((1, 0) + ε • (0, 1)) =
      slopeClass o' R A ((1, 0) + ε • (0, 1)) * slopeClass o' R A (1, 0) := by
    rcases hε with rfl | rfl
    · exact hcomm (1, 0) ((1, 0) + (1 : ℤ) • (0, 1)) (by simp)
    · exact (hcomm ((1, 0) + (-1 : ℤ) • (0, 1)) (1, 0) (by simp)).symm
  set S : Set (SkeinAlgebra o' R A) := {slopeClass o' R A (1, 0), slopeClass o' R A (0, 1),
    slopeClass o' R A ((1, 0) + ε • (0, 1))} with hS
  have htop : Algebra.adjoin R S = ⊤ :=
    adjoin_slopeClass_eq_top o' R A hε hP1 (u := (1, 0)) (v := (0, 1)) (by norm_num)
      (hP2 (1, 0) (0, 1) (by norm_num))
  have hall : ∀ b : SkeinAlgebra o' R A, b ∈ Algebra.adjoin R S := fun b => by
    rw [htop]
    exact Algebra.mem_top
  have hpair : ∀ g ∈ S, ∀ z ∈ S, g * z = z * g := by
    intro g hg z hz
    rcases hg with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl
    · rfl
    · exact h12
    · exact h13
    · exact h12.symm
    · rfl
    · exact h32.symm
    · exact h13.symm
    · exact h32
    · rfl
  have hgen : S ⊆ Subalgebra.center R (SkeinAlgebra o' R A) := by
    intro g hg
    have hle : Algebra.adjoin R S ≤ Subalgebra.centralizer R {g} := by
      refine Algebra.adjoin_le ?_
      intro z hz
      rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
      intro g' hg'
      rw [mem_singleton_iff] at hg'
      rw [hg']
      exact hpair g hg z hz
    rw [SetLike.mem_coe, Subalgebra.mem_center_iff]
    intro b
    exact ((Subalgebra.mem_centralizer_iff R).1 (hle (hall b)) g (mem_singleton g)).symm
  have hx : x ∈ Subalgebra.center R (SkeinAlgebra o' R A) := Algebra.adjoin_le hgen (hall x)
  exact ((Subalgebra.mem_center_iff).1 hx y).symm

/-- The class of the curve `Circle × {-1}` of the once-punctured torus is the class of the curve
of slope `(1, 0)`. -/
theorem curveClass_neg_meridian_eq_slopeClass :
    curveClass o' R A {x : Surface.puncturedTorus | (x : Circle × Circle).2 = -1} =
      slopeClass o' R A (1, 0) := by
  show _ = curveClass o' R A (pSet ![slopeLoop (1, 0)])
  rw [PuncturedTorusWeight.pSet_slopeLoop_one_zero]

/-- **A curve which is not central.**  When `A ≠ A⁻¹`, the classes of the curves of slopes
`(1, 0)` and `(0, 1)` of the once-punctured torus do not commute. -/
theorem slopeClass_one_zero_mul_ne (hA : (A : R) ≠ ((A⁻¹ : Rˣ) : R)) :
    slopeClass o' R A (1, 0) * slopeClass o' R A (0, 1) ≠
      slopeClass o' R A (0, 1) * slopeClass o' R A (1, 0) := by
  intro hc
  obtain ⟨ε, c, hε, hP1, -⟩ := exists_sign_unit_slopeClass_relations o' R A
  have h := slopeClass_mul_sub_mul o' R A hε hP1 (u := (1, 0)) (v := (0, 1)) (by norm_num)
  rw [hc, sub_self] at h
  have hr1 : IsCoprime ((1 : ℤ), (1 : ℤ)).1 ((1 : ℤ), (1 : ℤ)).2 ∧ IsRep ((1 : ℤ), (1 : ℤ)) :=
    ⟨isCoprime_one_left, Or.inl one_pos⟩
  have hr2 : IsCoprime ((1 : ℤ), (-1 : ℤ)).1 ((1 : ℤ), (-1 : ℤ)).2 ∧
      IsRep ((1 : ℤ), (-1 : ℤ)) := ⟨isCoprime_one_left, Or.inl one_pos⟩
  have hne : ((0, some (0, ⟨(1, 1), hr1⟩)) : ℕ × Option (ℕ × Slope)) ≠
      (0, some (0, ⟨(1, -1), hr2⟩)) := by
    intro he
    have h' := congrArg (fun p : ℕ × Option (ℕ × Slope) => p.2.map fun q => q.2.1.2) he
    simp at h'
  have hli := (linearIndependent_mono o' R A).comp
    ![((0, some (0, ⟨(1, 1), hr1⟩)) : ℕ × Option (ℕ × Slope)), (0, some (0, ⟨(1, -1), hr2⟩))]
    (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | rfl | exact (hne hij).elim | exact (hne hij.symm).elim)
  have hm1 : mono o' R A (0, some (0, ⟨(1, 1), hr1⟩)) = slopeClass o' R A (1, 1) := by
    simp [mono, slopeBasis]
  have hm2 : mono o' R A (0, some (0, ⟨(1, -1), hr2⟩)) = slopeClass o' R A (1, -1) := by
    simp [mono, slopeBasis]
  have hpair : LinearIndependent R ![slopeClass o' R A (1, 1), slopeClass o' R A (1, -1)] := by
    convert hli using 1
    ext i
    fin_cases i
    · exact hm1.symm
    · exact hm2.symm
  rcases hε with rfl | rfl
  · have h0 : ((A : R) - ((A⁻¹ : Rˣ) : R)) • slopeClass o' R A (1, 1) +
        (-((A : R) - ((A⁻¹ : Rˣ) : R))) • slopeClass o' R A (1, -1) = 0 := by
      have e1 : ((1 : ℤ), (0 : ℤ)) + (1 : ℤ) • ((0 : ℤ), (1 : ℤ)) = (1, 1) := by ext <;> simp
      have e2 : ((1 : ℤ), (0 : ℤ)) - (1 : ℤ) • ((0 : ℤ), (1 : ℤ)) = (1, -1) := by ext <;> simp
      rw [e1, e2] at h
      rw [neg_smul, ← sub_eq_add_neg, ← smul_sub]
      exact h.symm
    exact hA (sub_eq_zero.1 ((LinearIndependent.pair_iff.1 hpair) _ _ h0).1)
  · have h0 : (-((A : R) - ((A⁻¹ : Rˣ) : R))) • slopeClass o' R A (1, 1) +
        ((A : R) - ((A⁻¹ : Rˣ) : R)) • slopeClass o' R A (1, -1) = 0 := by
      have e1 : ((1 : ℤ), (0 : ℤ)) + (-1 : ℤ) • ((0 : ℤ), (1 : ℤ)) = (1, -1) := by ext <;> simp
      have e2 : ((1 : ℤ), (0 : ℤ)) - (-1 : ℤ) • ((0 : ℤ), (1 : ℤ)) = (1, 1) := by ext <;> simp
      rw [e1, e2] at h
      rw [neg_smul, neg_add_eq_sub, ← smul_sub]
      exact h.symm
    exact hA (sub_eq_zero.1 ((LinearIndependent.pair_iff.1 hpair) _ _ h0).2)

/-- **A curve is not a scalar.**  Over a ring which is not zero, the class of the curve
`Circle × {-1}` of the once-punctured torus is not a multiple of the unit of the skein
algebra. -/
theorem curveClass_neg_meridian_notMem_span_one [Nontrivial R] :
    curveClass o' R A {x : Surface.puncturedTorus | (x : Circle × Circle).2 = -1} ∉
      Submodule.span R {(1 : SkeinAlgebra o' R A)} := by
  rw [curveClass_neg_meridian_eq_slopeClass]
  intro hmem
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hmem
  have hr1 : IsCoprime ((1 : ℤ), (0 : ℤ)).1 ((1 : ℤ), (0 : ℤ)).2 ∧ IsRep ((1 : ℤ), (0 : ℤ)) :=
    ⟨isCoprime_one_left, Or.inl one_pos⟩
  have hne : ((0, some (0, ⟨(1, 0), hr1⟩)) : ℕ × Option (ℕ × Slope)) ≠ (0, none) := by
    intro he
    have h' := congrArg (fun p : ℕ × Option (ℕ × Slope) => p.2.isSome) he
    simp at h'
  have hli := (linearIndependent_mono o' R A).comp
    ![((0, some (0, ⟨(1, 0), hr1⟩)) : ℕ × Option (ℕ × Slope)), (0, none)]
    (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | rfl | exact (hne hij).elim | exact (hne hij.symm).elim)
  have hm1 : mono o' R A (0, some (0, ⟨(1, 0), hr1⟩)) = slopeClass o' R A (1, 0) := by
    simp [mono, slopeBasis]
  have hm2 : mono o' R A (0, none) = 1 := by
    simp [mono, slopeBasis]
  have hpair : LinearIndependent R ![slopeClass o' R A (1, 0), (1 : SkeinAlgebra o' R A)] := by
    convert hli using 1
    ext i
    fin_cases i
    · exact hm1.symm
    · exact hm2.symm
  have h0 : (1 : R) • slopeClass o' R A (1, 0) + (-r) • (1 : SkeinAlgebra o' R A) = 0 := by
    rw [one_smul, neg_smul, hr, add_neg_cancel]
  exact one_ne_zero ((LinearIndependent.pair_iff.1 hpair) _ _ h0).1

/-- **The class of the curve `Circle × {-1}` of the once-punctured torus is central exactly when
`A = A⁻¹`.** -/
theorem curveClass_neg_meridian_mem_center_iff :
    curveClass o' R A {x : Surface.puncturedTorus | (x : Circle × Circle).2 = -1} ∈
        Subalgebra.center R (SkeinAlgebra o' R A) ↔ (A : R) = ((A⁻¹ : Rˣ) : R) := by
  rw [curveClass_neg_meridian_eq_slopeClass]
  constructor
  · intro hc
    by_contra hA
    exact slopeClass_one_zero_mul_ne o' R A hA
      ((Subalgebra.mem_center_iff.1 hc (slopeClass o' R A (0, 1))).symm)
  · intro hA
    rw [Subalgebra.mem_center_iff]
    exact fun b => mul_comm_of_eq_inv o' R A hA b _

end Skein.Punctured
