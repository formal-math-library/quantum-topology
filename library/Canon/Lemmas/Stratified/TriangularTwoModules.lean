import Canon.Lemmas.Stratified.TriangularTwo
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Modules over the upper triangular `2 × 2` matrices

The left ideal of the first column of `TriangularTwo k` is a projective module on which a matrix
acts through its entry `(1, 1)`; a nonzero module on which every matrix acts through its entry
`(2, 2)` is not projective.
-/

namespace TriangularTwo

variable (k : Type*) [CommRing k]

/-- The left ideal of the first column: the matrices `[[a, 0], [0, 0]]`. It is the projective
module `A e₁₁`, and a simple module when `k` is a field. -/
def colOne : Ideal (TriangularTwo k) where
  carrier := {x | x.b = 0 ∧ x.c = 0}
  add_mem' {x y} hx hy := by
    exact ⟨by rw [add_b, hx.1, hy.1, add_zero], by rw [add_c, hx.2, hy.2, add_zero]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' x y hy := by
    exact ⟨by rw [smul_eq_mul, mul_b, hy.1, hy.2, mul_zero, mul_zero, add_zero],
      by rw [smul_eq_mul, mul_c, hy.2, mul_zero]⟩

variable {k}

theorem mem_colOne {x : TriangularTwo k} : x ∈ colOne k ↔ x.b = 0 ∧ x.c = 0 := Iff.rfl

variable (k)

/-- A matrix acts on the first column through its entry `(1, 1)`. -/
theorem smul_colOne (x : TriangularTwo k) (m : colOne k) : x • m = x.a • m := by
  obtain ⟨m, hb, hc⟩ := m
  apply Subtype.ext
  show x * m = x.a • m
  ext
  · rfl
  · rw [mul_b, smul_b, hb, hc, mul_zero, mul_zero, add_zero]
  · rw [mul_c, smul_c, hc, mul_zero, mul_zero]

/-- The first column is a direct summand of the algebra, so it is projective. -/
theorem projective_colOne : Module.Projective (TriangularTwo k) (colOne k) := by
  refine Module.Projective.of_split (colOne k).subtype
    ((LinearMap.toSpanSingleton (TriangularTwo k) (TriangularTwo k) (e₁₁ k)).codRestrict (colOne k)
      fun x => ⟨by simp [e₁₁], by simp [e₁₁]⟩) ?_
  ext ⟨m, hb, hc⟩ <;> simp [e₁₁, hb, hc]

/-- The first column is not zero. -/
theorem nontrivial_colOne [Nontrivial k] : Nontrivial (colOne k) := by
  refine ⟨⟨⟨e₁₁ k, rfl, rfl⟩, 0, fun h => ?_⟩⟩
  exact one_ne_zero (congrArg (fun m : colOne k => m.1.a) h)

/-- The second column is a direct summand of the algebra, so it is projective. -/
theorem projective_colTwo : Module.Projective (TriangularTwo k) (colTwo k) := by
  refine Module.Projective.of_split (colTwo k).subtype
    ((LinearMap.toSpanSingleton (TriangularTwo k) (TriangularTwo k) (e₂₂ k)).codRestrict (colTwo k)
      fun x => by simp [mem_colTwo, e₂₂]) ?_
  ext ⟨m, ha⟩ <;> simp [e₂₂, mem_colTwo.1 ha]

/-- A nonzero module on which every matrix acts through its entry `(2, 2)` is not projective:
the matrix unit `e₁₂` kills it, but kills no nonzero element of a free module that `e₂₂`
fixes. -/
theorem not_projective_of_smul_eq_c {M : Type*} [AddCommGroup M] [Module k M]
    [Module (TriangularTwo k) M] [Nontrivial M]
    (hM : ∀ (x : TriangularTwo k) (m : M), x • m = x.c • m) :
    ¬ Module.Projective (TriangularTwo k) M := by
  intro hP
  obtain ⟨s, hs⟩ := (Module.projective_def' (R := TriangularTwo k) (P := M)).1 hP
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  have h22 : e₂₂ k • s m = s m := by
    rw [← map_smul, hM, show (e₂₂ k).c = 1 from rfl, one_smul]
  have h12 : e₁₂ k • s m = 0 := by
    rw [← map_smul, hM, show (e₁₂ k).c = 0 from rfl, zero_smul, map_zero]
  have hz : s m = 0 := by
    ext q
    · have := congrArg (fun y : M →₀ TriangularTwo k => (y q).a) h22
      simpa [e₂₂] using this.symm
    · have := congrArg (fun y : M →₀ TriangularTwo k => (y q).b) h22
      simpa [e₂₂] using this.symm
    · have := congrArg (fun y : M →₀ TriangularTwo k => (y q).b) h12
      simpa [e₁₂] using this
  apply hm
  have := LinearMap.congr_fun hs m
  rw [LinearMap.comp_apply, hz, map_zero] at this
  exact this.symm

end TriangularTwo
