/-
The two wedge products of a one-form and a form of any degree.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Lemmas.FurtherNotions.TopologicalWedge

/-!
# The wedge product of a one-form and a form

For forms with values in a normed algebra, commutative or not, the product of a one-form and a form
of degree `k` by shuffles is the alternating sum over the argument that goes to the one-form.

## Main results

* `Supplements.WedgeOne.wedgeForms_eq_wedgeOne`: the two products agree.
-/

open Equiv Manifold
open FurtherNotions.TopologicalWedge (signedSum)

set_option maxSynthPendingDepth 3

namespace Supplements.WedgeOne

/-- A signed sum over the permutations of `n + 1` letters, sorted by the letter that comes first. -/
theorem signedSum_succ {α A : Type*} [AddCommGroup A] {n : ℕ} (G : α → (Fin n → α) → A)
    (v : Fin (n + 1) → α) :
    signedSum (fun u => G (u 0) (u ∘ Fin.succ)) v =
      ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • signedSum (G (v i)) (i.removeNth v) := by
  let ext : Perm (Fin n) → Perm (Fin (n + 1)) := fun τ => Perm.decomposeFin.symm (0, τ)
  have ext0 (τ) : ext τ 0 = 0 := by simp [ext]
  have extS (τ x) : ext τ (Fin.succ x) = Fin.succ (τ x) := by simp [ext]
  have hbij : Function.Bijective (fun x : Fin (n + 1) × Perm (Fin n) =>
      x.1.cycleRange.symm * ext x.2) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
    · rintro ⟨i, τ⟩ ⟨j, ρ⟩ h
      have h0 := congrArg (fun σ : Perm (Fin (n + 1)) => σ 0) h
      simp only [Perm.mul_apply, ext0, Fin.cycleRange_symm_zero] at h0
      subst h0
      have h2 : ((0 : Fin (n + 1)), τ) = (0, ρ) :=
        Perm.decomposeFin.symm.injective (mul_left_cancel h)
      exact Prod.ext rfl (congrArg Prod.snd h2 :)
    · simp [Fintype.card_perm, Nat.factorial_succ]
  simp only [signedSum, Finset.smul_sum]
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_bijective _ hbij _ _ fun x => ?_).symm
  obtain ⟨i, τ⟩ := x
  have hs : Perm.sign (ext τ) = Perm.sign τ := by simp [ext]
  have e : (v ∘ ⇑(i.cycleRange.symm * ext τ)) ∘ Fin.succ = i.removeNth v ∘ ⇑τ := by
    funext x
    simp [extS, Fin.removeNth, Fin.cycleRange_symm_succ]
  simp only [e, Function.comp_apply, Perm.mul_apply, ext0, Fin.cycleRange_symm_zero, Perm.sign_mul,
    Perm.sign_symm, Fin.sign_cycleRange, hs, Units.smul_def, smul_smul]
  simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

/-- The wedge product of a one-form and a form is the alternating sum over the argument that goes to
the one-form. -/
theorem wedgeAt_one_apply {A : Type*} [Ring A] [Algebra ℝ A] [TopologicalSpace A]
    [IsTopologicalRing A] (a : E [⋀^Fin 1]→L[ℝ] A) (b : E [⋀^Fin k]→L[ℝ] A)
    (v : Fin (k + 1) → E) :
    wedgeAt a b (v ∘ ⇑(finCongr (Nat.add_comm 1 k))) =
      ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) • (a ![v i] * b (i.removeNth v)) := by
  have hG (u : Fin (k + 1) → E) :
      a ((u ∘ ⇑(finCongr (Nat.add_comm 1 k))) ∘ Fin.castAdd k) *
        b ((u ∘ ⇑(finCongr (Nat.add_comm 1 k))) ∘ Fin.natAdd 1) =
      a ![u 0] * b (u ∘ Fin.succ) := by
    congr 2
    · funext i
      fin_cases i
      rfl
    · funext i
      simp only [Function.comp_apply]
      congr 1
      ext
      simp
  have hs (c : A) (y : Fin k → E) : signedSum (fun u => c * b u) y =
      (k.factorial : ℝ) • (c * b y) := by
    rw [← mul_smul_comm, ← FurtherNotions.TopologicalWedge.signedSum_map, signedSum, signedSum,
      Finset.mul_sum]
    simp only [mul_smul_comm]
  rw [FurtherNotions.TopologicalWedge.wedgeAt_apply, FurtherNotions.TopologicalWedge.signedSum_comp_equiv]
  simp only [hG]
  rw [signedSum_succ fun (w : E) (u : Fin k → E) => a ![w] * b u]
  simp only [hs, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_comm, smul_smul]
  simp [Nat.factorial_ne_zero]

/-- **The two wedge products of a one-form and a form agree**: the sum over shuffles is the
alternating sum over the argument that goes to the one-form. -/
theorem wedgeForms_eq_wedgeOne {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {A : Type*} [NormedRing A]
    [NormedAlgebra ℝ A] (α : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] A)
    (β : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] A) (x : M)
    (v : Fin (k + 1) → TangentSpace I x) :
    wedgeForms α β x (v ∘ ⇑(finCongr (Nat.add_comm 1 k))) =
      wedgeOne I (ContinuousLinearMap.mul ℝ A) α β x v :=
  (wedgeAt_one_apply (E := E) (α x) (β x) v).trans
    (wedgeOne_apply (ContinuousLinearMap.mul ℝ A) α β x v).symm

end Supplements.WedgeOne
