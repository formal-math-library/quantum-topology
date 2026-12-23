/-
An alternating form with a finite orbit under the symplectic group is a multiple of the standard
form.
-/
import Canon.Lemmas.StableMappingClass.Torelli.Unimodular.Stabiliser
import Canon.Lemmas.StableMappingClass.Torelli.Unimodular.Standard
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.Data.Set.Finite.Basic

/-!
# Rigidity of the standard symplectic form

If an alternating form takes only finitely many shapes under the isometries of the standard form
it is invariant under all transvections, hence a multiple of the standard form.

## Main results

* `StableMappingClass.Unimodular.exists_eq_smul_form_of_finite`: the multiple.
-/

noncomputable section

namespace StableMappingClass.Unimodular

open Surface.Johnson

variable {g : ℕ}

/-- A transvection along a vector is an isometry of the standard form. -/
theorem exists_isometry_transvection (v : Homology g) (n : ℤ) :
    ∃ A ∈ isometries (form (g := g)), ∀ x, A x = x + (n * form v x) • v := by
  refine ⟨LinearEquiv.transvection (f := n • form v) (v := v) (by simp [form_self]),
    fun x y => ?_, fun x => ?_⟩
  · simp only [LinearEquiv.transvection.apply, LinearMap.smul_apply, map_add, map_smul,
      LinearMap.add_apply, smul_eq_mul, form_self]
    have h : form x v = -form v x := by
      have := form_self (x + v)
      simp only [map_add, LinearMap.add_apply, form_self] at this
      linarith
    rw [h]
    ring
  · show x + (n • form v) x • v = _
    simp

/-- An alternating form with finitely many shapes under the isometries is proportional on each
vector to the standard form. -/
theorem form_mul_eq_of_finite {B : Homology g →ₗ[ℤ] Homology g →ₗ[ℤ] ℤ}
    (hB : ∀ x, B x x = 0) {𝔅 : Set (Homology g →ₗ[ℤ] Homology g →ₗ[ℤ] ℤ)} (h𝔅 : 𝔅.Finite)
    (h : ∀ A ∈ isometries (form (g := g)), B.compl₁₂ (A : Homology g →ₗ[ℤ] Homology g) A ∈ 𝔅)
    (v x y : Homology g) : form v x * B v y = form v y * B v x := by
  choose A hA hAx using exists_isometry_transvection v
  have hswap : B x v = -B v x := by
    have := hB (x + v)
    simp only [map_add, LinearMap.add_apply, hB] at this
    linarith
  have hval : ∀ n, B (A n x) (A n y) =
      B x y + n * (form v x * B v y - form v y * B v x) := by
    intro n
    simp only [hAx, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hB, hswap]
    ring
  obtain ⟨n, m, hnm, he'⟩ : ∃ n m : ℤ, n ≠ m ∧ B (A n x) (A n y) = B (A m x) (A m y) := by
    obtain ⟨n, -, m, -, hne, he⟩ := (Set.infinite_univ (α := ℤ)).exists_ne_map_eq_of_mapsTo
      (f := fun n => B.compl₁₂ (A n : Homology g →ₗ[ℤ] Homology g)
        (A n : Homology g →ₗ[ℤ] Homology g)) (t := 𝔅) (fun n _ => h _ (hA n)) h𝔅
    exact ⟨n, m, hne, LinearMap.congr_fun₂ he x y⟩
  rw [hval, hval] at he'
  have h0 : (n - m) * (form v x * B v y - form v y * B v x) = 0 := by linarith
  linarith [(mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hnm)]

/-- **Rigidity.**  An alternating form which takes finitely many shapes under the isometries of
the standard form is a multiple of it. -/
theorem exists_eq_smul_form_of_finite (B : Homology g →ₗ[ℤ] Homology g →ₗ[ℤ] ℤ)
    (hB : ∀ x, B x x = 0) {𝔅 : Set (Homology g →ₗ[ℤ] Homology g →ₗ[ℤ] ℤ)} (h𝔅 : 𝔅.Finite)
    (h : ∀ A ∈ isometries (form (g := g)), B.compl₁₂ (A : Homology g →ₗ[ℤ] Homology g) A ∈ 𝔅) :
    ∃ c : ℤ, B = c • form := by
  classical
  have key := form_mul_eq_of_finite hB h𝔅 h
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact ⟨0, Finsupp.lhom_ext' fun p => p.elim (fun i => i.elim0) fun i => i.elim0⟩
  set a : Fin g → Homology g := fun i => Finsupp.single (.inl i) 1 with ha
  set b : Fin g → Homology g := fun i => Finsupp.single (.inr i) 1 with hb
  set μ : Fin g → ℤ := fun i => B (b i) (a i) with hμ
  have hab : ∀ i, form (a i) (b i) = -1 := fun i => by simp [ha, hb, form_single, Matrix.J]
  have hba : ∀ i, form (b i) (a i) = 1 := fun i => by simp [ha, hb, form_single, Matrix.J]
  have hswap : ∀ i, B (a i) (b i) = -μ i := fun i => by
    have := hB (a i + b i)
    simp only [map_add, LinearMap.add_apply, hB] at this
    show B (a i) (b i) = -B (b i) (a i)
    linarith
  have hA : ∀ i y, B (a i) y = μ i * form (a i) y := fun i y => by
    have := key (a i) (b i) y
    rw [hab, hswap] at this
    linarith
  have hBb : ∀ i y, B (b i) y = μ i * form (b i) y := fun i y => by
    have := key (b i) (a i) y
    rw [hba] at this
    show _ = B (b i) (a i) * _
    linarith
  have hconst : ∀ i j, μ i = μ j := by
    intro i j
    rcases eq_or_ne i j with rfl | hij
    · rfl
    have h1 := key (a i + a j) (b i) (b j)
    simp only [map_add, LinearMap.add_apply, hA] at h1
    have e1 : form (a i) (b j) = 0 := by simp [ha, hb, form_single, Matrix.J, hij]
    have e2 : form (a j) (b i) = 0 := by simp [ha, hb, form_single, Matrix.J, hij.symm]
    rw [hab, hab, e1, e2] at h1
    linarith
  refine ⟨μ ⟨0, hg⟩, Finsupp.lhom_ext' fun p => LinearMap.ext_ring (LinearMap.ext fun y => ?_)⟩
  rcases p with i | i
  · simpa [hconst ⟨0, hg⟩ i] using hA i y
  · simpa [hconst ⟨0, hg⟩ i] using hBb i y

end StableMappingClass.Unimodular
