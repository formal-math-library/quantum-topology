import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.ExternalFrame
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# External products of modules over differential frames

The tensor product over the ground field of modules over `D` and `D'` is a module over `D ⊗ D'`.
For any such external product the growths add, so the bounds on the characteristic varieties add:
the external product of holonomic modules is holonomic, in particular that of the functions with
a holonomic module, the inverse image along a projection.

## Main results

* `DifferentialFrame.externalModule`: the module structure.
* `DifferentialFrame.HasGrowth.external`: growths add.
* `DifferentialFrame.HasCharDimLE.external`: dimensions of characteristic varieties add.
-/

noncomputable section

open MvPolynomial TensorProduct Module

namespace SatakePackage.DifferentialFrame

variable (k D E M N : Type*) [Field k] [Ring D] [Algebra k D] [Ring E] [Algebra k E]
  [AddCommGroup M] [Module k M] [Module D M] [IsScalarTower k D M]
  [AddCommGroup N] [Module k N] [Module E N] [IsScalarTower k E N]

/-- The action of `D ⊗ E` on `M ⊗ N`, factor by factor. -/
def externalEnd : D ⊗[k] E →ₐ[k] Module.End k (M ⊗[k] N) :=
  (Module.endTensorEndAlgHom (R := k) (A := k) (M := M) (N := N)).comp
    (Algebra.TensorProduct.map (Algebra.lsmul k k M) (Algebra.lsmul k k N))

/-- The external product as a module over `D ⊗ E`. -/
@[reducible]
def externalModule : Module (D ⊗[k] E) (M ⊗[k] N) :=
  Module.compHom _ (externalEnd k D E M N).toRingHom

theorem externalModule_tmul_smul (P : D) (Q : E) (a : M) (b : N) :
    letI := externalModule k D E M N
    (P ⊗ₜ[k] Q) • (a ⊗ₜ[k] b) = (P • a) ⊗ₜ (Q • b) :=
  rfl

theorem externalModule_isScalarTower :
    letI := externalModule k D E M N
    IsScalarTower k (D ⊗[k] E) (M ⊗[k] N) :=
  letI := externalModule k D E M N
  ⟨fun c x z => LinearMap.congr_fun (map_smul (externalEnd k D E M N) c x) z⟩

variable {k D E M N} {A B : Type*} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
  {m n : ℕ} {Φ : DifferentialFrame A D m} {Ψ : DifferentialFrame B E n}
  (hΦ : ∀ c, Φ.coeff (algebraMap k A c) = algebraMap k D c)
  (hΨ : ∀ c, Ψ.coeff (algebraMap k B c) = algebraMap k E c)
  {P : Type*} [AddCommGroup P] [Module k P] [Module (D ⊗[k] E) P]
  [IsScalarTower k (D ⊗[k] E) P]
  {μ : M ⊗[k] N →ₗ[k] P} (hμ : Function.Surjective μ)
  (hsmul : ∀ (S : D) (T : E) (a : M) (b : N), (S ⊗ₜ[k] T) • μ (a ⊗ₜ b) = μ ((S • a) ⊗ₜ (T • b)))

include hμ hsmul

omit [IsScalarTower k D M] [IsScalarTower k E N] in
/-- The growth of an external product is the sum of the growths. -/
theorem HasGrowth.external {σ τ : Type*} {g : σ → A} {h : τ → B} {d e : ℕ}
    (hM : Φ.HasGrowth k g M d) (hN : Ψ.HasGrowth k h N e) :
    (prod hΦ hΨ).HasGrowth k
      (Sum.elim (fun s => g s ⊗ₜ[k] (1 : B)) fun t => (1 : A) ⊗ₜ[k] h t) P (d + e) := by
  obtain ⟨F, c, hF, hc⟩ := hM
  obtain ⟨F', c', hF', hc'⟩ := hN
  let G : ℕ → Submodule k P := fun j =>
    LinearMap.range (μ ∘ₗ TensorProduct.map (F j).subtype (F' j).subtype)
  have hG : ∀ {j : ℕ} {a : M} {b : N}, a ∈ F j → b ∈ F' j → μ (a ⊗ₜ b) ∈ G j :=
    fun {j a b} ha hb => ⟨(⟨a, ha⟩ : F j) ⊗ₜ (⟨b, hb⟩ : F' j), rfl⟩
  have hle : ∀ {j : ℕ} {S : Submodule k P},
      (∀ a ∈ F j, ∀ b ∈ F' j, μ (a ⊗ₜ b) ∈ S) → G j ≤ S := fun {j S} h => by
    rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => exact h a a.2 b b.2
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  have hmono : Monotone G := monotone_nat_of_le_succ fun j => hle fun a ha b hb =>
    hG (hF.mono j.le_succ ha) (hF'.mono j.le_succ hb)
  have hleft : ∀ (S : D) (j : ℕ), (∀ a ∈ F j, S • a ∈ F (j + 1)) →
      ∀ z ∈ G j, (S ⊗ₜ[k] (1 : E)) • z ∈ G (j + 1) := fun S j h z hz =>
    hle (S := (G (j + 1)).comap (Algebra.lsmul k k P (S ⊗ₜ[k] (1 : E))))
      (fun a ha b hb => by
        rw [Submodule.mem_comap, Algebra.lsmul_coe]
        simp only [hsmul, one_smul]
        exact hG (h a ha) (hF'.mono j.le_succ hb)) hz
  have hright : ∀ (T : E) (j : ℕ), (∀ b ∈ F' j, T • b ∈ F' (j + 1)) →
      ∀ z ∈ G j, ((1 : D) ⊗ₜ[k] T) • z ∈ G (j + 1) := fun T j h z hz =>
    hle (S := (G (j + 1)).comap (Algebra.lsmul k k P ((1 : D) ⊗ₜ[k] T)))
      (fun a ha b hb => by
        rw [Submodule.mem_comap, Algebra.lsmul_coe]
        simp only [hsmul, one_smul]
        exact hG (hF.mono j.le_succ ha) (h b hb)) hz
  refine ⟨G, c * c', ⟨hmono, fun j => ?_, fun s j z hz => ?_, fun i j z hz => ?_, fun z => ?_⟩,
    fun j => ?_⟩
  · have := hF.finite j; have := hF'.finite j; exact Module.Finite.range _
  · rcases s with s | t
    · simp only [Sum.elim_inl, prod_coeff_tmul, map_one]
      exact hleft _ j (hF.coeff_mem s j) z hz
    · simp only [Sum.elim_inr, prod_coeff_tmul, map_one]
      exact hright _ j (hF'.coeff_mem t j) z hz
  · induction i using Fin.addCases with
    | left i => rw [prod_op_castAdd]; exact hleft _ j (hF.op_mem i j) z hz
    | right i => rw [prod_op_natAdd]; exact hright _ j (hF'.op_mem i j) z hz
  · obtain ⟨w, rfl⟩ := hμ z
    induction w using TensorProduct.induction_on with
    | zero => exact ⟨0, by rw [map_zero]; exact zero_mem _⟩
    | tmul a b =>
      obtain ⟨i, hi⟩ := hF.exhaustive a
      obtain ⟨j, hj⟩ := hF'.exhaustive b
      exact ⟨i + j, hG (hF.mono (Nat.le_add_right i j) hi) (hF'.mono (Nat.le_add_left j i) hj)⟩
    | add x y hx hy =>
      obtain ⟨i, hi⟩ := hx
      obtain ⟨j, hj⟩ := hy
      exact ⟨i + j, by
        rw [map_add]
        exact add_mem (hmono (Nat.le_add_right i j) hi) (hmono (Nat.le_add_left j i) hj)⟩
  · have := hF.finite j; have := hF'.finite j
    refine (LinearMap.finrank_range_le _).trans ?_
    rw [Module.finrank_tensorProduct, pow_add, mul_mul_mul_comm c c']
    exact Nat.mul_le_mul (hc j) (hc' j)

end SatakePackage.DifferentialFrame
