/-
Conjugation by the quaternion units in the coordinates of `su(2)`, and crossed homomorphisms of
presented groups.
-/
import Canon.Lemmas.SU2Rep.Invariants

/-!
# Quaternion units in the coordinates of `su(2)`

The matrices `SU2Rep.diagI` and `SU2Rep.rotJ` of `SU(2)` are the quaternion units `i` and `j`.
This file computes their adjoint action on `su(2)` in the coordinates of `SU2Rep.su2Mat`, and
shows that a crossed homomorphism of a free group that vanishes on the relators of a presentation
descends to the presented group.

## Main results

* `SU2Rep.diagI_conj_su2Mat`, `SU2Rep.rotJ_conj_su2Mat`: conjugation by the quaternion units `i`
  and `j` in the coordinates of `su(2)`.
* `SU2Rep.re_trace_su2Mat_mul`: the trace form in these coordinates.
* `SU2Rep.exists_cocycle_presentedGroup`: a crossed homomorphism of the free group that vanishes
  on the relators of a presentation comes from a crossed homomorphism of the presented group.
-/

open Matrix

namespace SU2Rep

/-- The matrix of the quaternion unit `i` has the coordinates `1`, `0`, `0`. -/
theorem coe_diagI_eq_su2Mat : diagI.1 = su2Mat 1 0 0 := by
  rw [coe_diagI]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [su2Mat]

/-- The matrix of the quaternion unit `j` has the coordinates `0`, `1`, `0`. -/
theorem coe_rotJ_eq_su2Mat : rotJ.1 = su2Mat 0 1 0 := by
  rw [coe_rotJ]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [su2Mat]

/-- The sum of two matrices `su2Mat`, in coordinates. -/
theorem su2Mat_add (a b c a' b' c' : ℝ) :
    su2Mat a b c + su2Mat a' b' c' = su2Mat (a + a') (b + b') (c + c') := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [su2Mat] <;> ring

/-- The negative of a matrix `su2Mat`, in coordinates. -/
theorem su2Mat_neg (a b c : ℝ) : -su2Mat a b c = su2Mat (-a) (-b) (-c) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [su2Mat] <;> ring

/-- Conjugation by the quaternion unit `i` keeps the first coordinate and reverses the other
two. -/
theorem diagI_conj_su2Mat (a b c : ℝ) :
    diagI.1 * su2Mat a b c * (diagI⁻¹).1 = su2Mat a (-b) (-c) := by
  rw [coe_diagI, coe_inv_diagI]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [su2Mat, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff]

/-- Conjugation by the inverse of the quaternion unit `i` keeps the first coordinate and
reverses the other two. -/
theorem inv_diagI_conj_su2Mat (a b c : ℝ) :
    (diagI⁻¹).1 * su2Mat a b c * diagI.1 = su2Mat a (-b) (-c) := by
  rw [coe_diagI, coe_inv_diagI]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [su2Mat, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff]

/-- Conjugation by the quaternion unit `j` keeps the second coordinate and reverses the other
two. -/
theorem rotJ_conj_su2Mat (a b c : ℝ) :
    rotJ.1 * su2Mat a b c * (rotJ⁻¹).1 = su2Mat (-a) b (-c) := by
  rw [coe_rotJ, coe_inv_rotJ]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [su2Mat, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff]

/-- Conjugation by the inverse of the quaternion unit `j` keeps the second coordinate and
reverses the other two. -/
theorem inv_rotJ_conj_su2Mat (a b c : ℝ) :
    (rotJ⁻¹).1 * su2Mat a b c * rotJ.1 = su2Mat (-a) b (-c) := by
  rw [coe_rotJ, coe_inv_rotJ]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [su2Mat, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff]

/-- The real part of the trace of a product of two matrices of `su(2)` is minus twice the dot
product of their coordinates. -/
theorem re_trace_su2Mat_mul (a b c a' b' c' : ℝ) :
    (Matrix.trace (su2Mat a b c * su2Mat a' b' c')).re = -2 * (a * a' + b * b' + c * c') := by
  simp [su2Mat, Matrix.trace_fin_two]
  ring

/-- The value of `freeCocycle` on the inverse of a generator. -/
theorem freeCocycle_inv_of {ι : Type*} (ρ : FreeGroup ι →* specialUnitaryGroup (Fin 2) ℂ)
    (X : ι → Matrix (Fin 2) (Fin 2) ℂ) (i : ι) :
    freeCocycle ρ X (FreeGroup.of i)⁻¹ =
      -((ρ (FreeGroup.of i))⁻¹.1 * X i * (ρ (FreeGroup.of i)).1) := by
  rw [cocycle_inv ρ (freeCocycle_mul ρ X), freeCocycle_of, map_inv, inv_inv]

/-- A crossed homomorphism of a presented group with prescribed values in `su(2)` on the
generators exists as soon as the crossed homomorphism of the free group with these values
vanishes on the relators; composed with the quotient map it is that crossed homomorphism. -/
theorem exists_cocycle_presentedGroup {ι : Type*} {rels : Set (FreeGroup ι)}
    (ρ : PresentedGroup rels →* specialUnitaryGroup (Fin 2) ℂ)
    {X : ι → Matrix (Fin 2) (Fin 2) ℂ} (hX : ∀ i, X i ∈ su2)
    (hR : ∀ r ∈ rels, freeCocycle (ρ.comp (PresentedGroup.mk rels)) X r = 0) :
    ∃ f ∈ cocycles ρ, f ∘ PresentedGroup.mk rels =
      freeCocycle (ρ.comp (PresentedGroup.mk rels)) X := by
  set σ : FreeGroup ι →* specialUnitaryGroup (Fin 2) ℂ := ρ.comp (PresentedGroup.mk rels)
    with hσ
  have hrel : ∀ r ∈ rels, FreeGroup.lift
      (fun i => (⟨Multiplicative.ofAdd (X i), σ (FreeGroup.of i)⟩ :
        Multiplicative (Matrix (Fin 2) (Fin 2) ℂ) ⋊[conjAut] specialUnitaryGroup (Fin 2) ℂ))
      r = 1 := by
    intro r hr
    have h1 : (freeLiftHom σ X r).left = 1 := by
      have := hR r hr
      rw [freeCocycle] at this
      exact this
    have h2 : (freeLiftHom σ X r).right = 1 := by
      rw [freeLiftHom_right, hσ, MonoidHom.comp_apply]
      have : PresentedGroup.mk rels r = 1 :=
        (QuotientGroup.eq_one_iff r).2 (Subgroup.subset_normalClosure hr)
      rw [this, map_one]
    exact SemidirectProduct.ext h1 h2
  set Φ := PresentedGroup.toGroup hrel with hΦ
  have hcomp : ∀ w : FreeGroup ι, Φ (PresentedGroup.mk rels w) = freeLiftHom σ X w := by
    intro w
    have : Φ.comp (PresentedGroup.mk rels) = freeLiftHom σ X := by
      apply FreeGroup.ext_hom
      intro i
      rw [MonoidHom.comp_apply, hΦ]
      exact (PresentedGroup.toGroup.of hrel).trans (by simp [freeLiftHom])
    exact DFunLike.congr_fun this w
  have hfw : ∀ w : FreeGroup ι,
      Multiplicative.toAdd (Φ (PresentedGroup.mk rels w)).left = freeCocycle σ X w := by
    intro w
    rw [hcomp]
    rfl
  refine ⟨fun γ => Multiplicative.toAdd (Φ γ).left, ⟨?_, ?_⟩, funext hfw⟩
  · intro γ
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective rels γ
    show Multiplicative.toAdd (Φ (PresentedGroup.mk rels w)).left ∈ su2
    rw [hfw]
    exact freeCocycle_mem_su2 σ hX w
  · intro γ δ
    obtain ⟨v, rfl⟩ := PresentedGroup.mk_surjective rels γ
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective rels δ
    show Multiplicative.toAdd (Φ (PresentedGroup.mk rels v * PresentedGroup.mk rels w)).left =
      Multiplicative.toAdd (Φ (PresentedGroup.mk rels v)).left +
        (ρ (PresentedGroup.mk rels v)).1 *
          Multiplicative.toAdd (Φ (PresentedGroup.mk rels w)).left *
            (ρ (PresentedGroup.mk rels v))⁻¹.1
    rw [← map_mul, hfw, hfw, hfw, freeCocycle_mul]
    rfl

end SU2Rep
