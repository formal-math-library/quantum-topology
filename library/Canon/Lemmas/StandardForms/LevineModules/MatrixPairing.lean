/-
The sesquilinear pairing of a square presentation matrix whose conjugate transpose is a multiple
of itself.
-/
import Canon.RingTheory.ModuleOrder
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Tactic.LinearCombination
import Canon.Lemmas.StandardForms.LevineModules.HermitianDecomposition

/-!
# The pairing of a presentation matrix

If `P` presents `M`, has determinant `D ≠ 0`, and the transpose of its conjugate by `σ` is a
multiple of `P`, then `(x, y) ↦ σ(y)ᵀ adj(P) x / D` is a pairing of `M` into the fractions modulo
the ring, linear on the left, `σ`-linear on the right and nondegenerate on the left.
-/

open Matrix

namespace StandardForms.LevineModules

variable {R K M : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  [AddCommGroup M] [Module R M]

/-- **The pairing of a presentation matrix** with conjugate transpose a multiple of itself. -/
theorem exists_sesquilinear_of_isPresentationMatrix (σ : R →+* R) {r : ℕ}
    (P : Matrix (Fin r) (Fin r) R) (μ : R) (hσP : (P.map σ)ᵀ = μ • P) (hdet : P.det ≠ 0)
    (hP : _root_.Module.IsPresentationMatrix R M P) :
    ∃ β : M → M → K ⧸ (1 : Submodule R K),
      (∀ x x' y, β (x + x') y = β x y + β x' y) ∧
      (∀ (c : R) x y, β (c • x) y = c • β x y) ∧
      (∀ x y y', β x (y + y') = β x y + β x y') ∧
      (∀ (c : R) x y, β x (c • y) = σ c • β x y) ∧
      ∀ x, (∀ y, β x y = 0) → x = 0 := by
  obtain ⟨p, hp, hker⟩ := hP
  let b : (Fin r → R) → (Fin r → R) → R := fun x y => (σ ∘ y) ⬝ᵥ (P.adjugate *ᵥ x)
  have hleft : ∀ w y, b (P *ᵥ w) y = P.det * ((σ ∘ y) ⬝ᵥ w) := fun w y => by
    simp only [b, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, dotProduct_smul,
      smul_eq_mul]
  have hright : ∀ x w, b x (P *ᵥ w) = P.det * (μ * ((σ ∘ w) ⬝ᵥ x)) := fun x w => by
    have h : σ ∘ (P *ᵥ w) = P.map σ *ᵥ (σ ∘ w) := funext fun i => RingHom.map_mulVec σ P w i
    simp only [b, h]
    rw [← vecMul_transpose, hσP, ← dotProduct_mulVec, smul_mulVec, mulVec_mulVec, mul_adjugate,
      smul_mulVec, one_mulVec, smul_smul, dotProduct_smul, smul_eq_mul]
    ring
  have hadd : ∀ x x' y, b (x + x') y = b x y + b x' y := fun x x' y => by
    simp only [b, mulVec_add, dotProduct_add]
  have hsmul : ∀ (c : R) x y, b (c • x) y = c * b x y := fun c x y => by
    simp only [b, mulVec_smul, dotProduct_smul, smul_eq_mul]
  have haddr : ∀ x y y', b x (y + y') = b x y + b x y' := fun x y y' => by
    simp only [b]
    rw [show σ ∘ (y + y') = σ ∘ y + σ ∘ y' from funext fun i => map_add σ _ _, add_dotProduct]
  have hsmulr : ∀ (c : R) x y, b x (c • y) = σ c * b x y := fun c x y => by
    simp only [b]
    rw [show σ ∘ (c • y) = σ c • (σ ∘ y) from funext fun i => map_mul σ _ _, smul_dotProduct,
      smul_eq_mul]
  let q : R → K ⧸ (1 : Submodule R K) := fun g =>
    Submodule.Quotient.mk (algebraMap R K g / algebraMap R K P.det)
  have hqadd : ∀ g h, q (g + h) = q g + q h := fun g h => by
    simp only [q, map_add, add_div, Submodule.Quotient.mk_add]
  have hqmul : ∀ c g, q (c * g) = c • q g := fun c g => (smul_mk_div c g P.det).symm
  have hq0 : ∀ g, q g = 0 ↔ P.det ∣ g := fun g => mk_div_eq_zero_iff hdet
  have hqdet : ∀ g h, q (g + P.det * h) = q g := fun g h => by
    rw [hqadd, (hq0 _).2 (Dvd.intro h rfl), add_zero]
  have hwell : ∀ x x' y y', p x = p x' → p y = p y' → q (b x y) = q (b x' y') := by
    intro x x' y y' hx hy
    obtain ⟨w, hw⟩ : x - x' ∈ LinearMap.range P.mulVecLin :=
      hker ▸ LinearMap.mem_ker.2 (by rw [map_sub, hx, sub_self])
    obtain ⟨w', hw'⟩ : y - y' ∈ LinearMap.range P.mulVecLin :=
      hker ▸ LinearMap.mem_ker.2 (by rw [map_sub, hy, sub_self])
    rw [mulVecLin_apply] at hw hw'
    rw [show x = x' + P *ᵥ w by rw [hw]; abel, show y = y' + P *ᵥ w' by rw [hw']; abel,
      hadd, haddr x', hleft, hright, hqdet, hqdet]
  let s := Function.surjInv hp
  have hs : ∀ a, p (s a) = a := Function.surjInv_eq hp
  refine ⟨fun a a' => q (b (s a) (s a')), fun a a' c => ?_, fun f a c => ?_, fun a c c' => ?_,
    fun f a c => ?_, fun a ha => ?_⟩
  · dsimp only
    rw [hwell _ (s a + s a') _ (s c) (by simp [hs]) rfl, hadd, hqadd]
  · dsimp only
    rw [hwell _ (f • s a) _ (s c) (by simp [hs]) rfl, hsmul, hqmul]
  · dsimp only
    rw [hwell _ (s a) _ (s c + s c') rfl (by simp [hs]), haddr, hqadd]
  · dsimp only
    rw [hwell _ (s a) _ (f • s c) rfl (by simp [hs]), hsmulr, hqmul]
  · have hcomp : ∀ i, P.det ∣ (P.adjugate *ᵥ s a) i := fun i => by
      have h : b (s a) (Pi.single i 1) = (P.adjugate *ᵥ s a) i := by
        simp only [b]
        rw [show σ ∘ Pi.single i (1 : R) = Pi.single i 1 from funext fun j => by
          simp [Pi.single_apply, apply_ite σ], single_one_dotProduct]
      rw [← h, ← hq0, hwell _ (s a) _ (s (p (Pi.single i 1))) rfl (hs _).symm]
      exact ha _
    choose u hu using hcomp
    have hsa : s a = P *ᵥ u := by
      refine smul_right_injective (Fin r → R) hdet ?_
      show P.det • s a = P.det • (P *ᵥ u)
      rw [← mulVec_smul, show P.det • u = P.adjugate *ᵥ s a from funext fun i => (hu i).symm,
        mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
    rw [← hs a, hsa, ← LinearMap.mem_ker, hker]
    exact ⟨u, mulVecLin_apply _ _⟩

end StandardForms.LevineModules
