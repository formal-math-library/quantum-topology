/-
Prescribed values on combinations of points under a perturbed invariance.
-/
import Mathlib.Algebra.Module.Rat
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.RingTheory.Int.Basic

/-!
# Values of functions that are constant on orbits after a perturbation

Let `T` be integral and let a family of integral combinations of points be independent modulo the
images under `q + T` of the combinations with vanishing sums over the orbits.  Then functions to a
rational vector space may have any values on the family and make `q X + T X + σ` constant on the
orbits.

## Main results

* `Manifold3.CyclicSurgery.Tower.exists_values_root`.

This file contains lemmas and auxiliary definitions only.
-/

namespace Manifold3.CyclicSurgery.Tower

open Finset

/-- The rational combination with the same coefficients. -/
noncomputable def castRat (α : Type*) : (α →₀ ℤ) →+ (α →₀ ℚ) :=
  Finsupp.mapRange.addMonoidHom (Int.castAddHom ℚ)

theorem castRat_injective {α : Type*} : Function.Injective (castRat α) := fun _ _ h =>
  Finsupp.ext fun x => Int.cast_injective (α := ℚ) (DFunLike.congr_fun h x)

theorem castRat_single {α : Type*} (x : α) (n : ℤ) :
    castRat α (Finsupp.single x n) = Finsupp.single x (n : ℚ) :=
  Finsupp.mapRange_single (hf := map_zero _)

/-- Linear combinations commute with the change to rational coefficients. -/
theorem linearCombination_castRat {α β : Type*} (f : α → β →₀ ℤ) (c : α →₀ ℤ) :
    Finsupp.linearCombination ℚ (fun x => castRat β (f x)) (castRat α c) =
      castRat β (Finsupp.linearCombination ℤ f c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single a b =>
    rw [castRat_single, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      map_zsmul, Int.cast_smul_eq_zsmul]

/-- A rational combination has an integral multiple. -/
theorem exists_castRat_eq_nsmul {α : Type*} (c : α →₀ ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∀ M : ℕ, ∃ c' : α →₀ ℤ, castRat α c' = (N * M) • c := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => exact ⟨1, Nat.one_pos, fun M => ⟨0, by simp⟩⟩
  | add a b ha hb =>
    obtain ⟨N, hN, hNM⟩ := ha
    obtain ⟨N', hN', hNM'⟩ := hb
    refine ⟨N * N', Nat.mul_pos hN hN', fun M => ?_⟩
    obtain ⟨a', ha'⟩ := hNM (N' * M)
    obtain ⟨b', hb'⟩ := hNM' (N * M)
    exact ⟨a' + b', by rw [map_add, ha', hb', smul_add]; ring_nf⟩
  | single a b =>
    refine ⟨b.den, b.den_pos, fun M => ⟨Finsupp.single a (b.num * M), ?_⟩⟩
    rw [castRat_single, Finsupp.smul_single, nsmul_eq_mul]
    congr 1
    push_cast
    rw [← Rat.mul_den_eq_num b]
    ring

/-- **Values.**  Functions take prescribed values on a family of combinations that is independent
modulo the images under `q + T` of combinations with vanishing sums over the orbits, and change a
given defect, through `q + T`, to one that is constant on the orbits. -/
theorem exists_values_root {P O J : Type*} (orbit : P → O) {q : ℤ} (T : P → P →₀ ℤ)
    (g : J → P →₀ ℤ)
    (hindep : ∀ (a : J →₀ ℤ) (c : P →₀ ℤ), Finsupp.mapDomain orbit c = 0 →
      q • c + Finsupp.linearCombination ℤ T c = Finsupp.linearCombination ℤ g a → a = 0 ∧ c = 0)
    {V : Type*} [AddCommGroup V] [Module ℚ V] (t : J → V) (σ : P → V) :
    ∃ X : P → V, (∀ i, Finsupp.linearCombination ℤ X (g i) = t i) ∧
      ∀ x y, orbit x = orbit y →
        q • X x + Finsupp.linearCombination ℤ X (T x) + σ x =
          q • X y + Finsupp.linearCombination ℤ X (T y) + σ y := by
  classical
  let τ : P → P →₀ ℚ := fun x => castRat P (Finsupp.single x q + T x)
  let G := Finsupp.linearCombination ℚ fun i => castRat P (g i)
  let Q := Finsupp.linearCombination ℚ τ
  let Z := LinearMap.ker (Finsupp.lmapDomain ℚ ℚ orbit)
  let Θ : ((J →₀ ℚ) × ↥Z) →ₗ[ℚ] (P →₀ ℚ) := G.coprod (Q.comp Z.subtype)
  have hker : LinearMap.ker Θ = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 ?_
    rintro ⟨b, ⟨c, hc⟩⟩ h
    change G b + Q c = 0 at h
    obtain ⟨N₁, hN₁, h₁⟩ := exists_castRat_eq_nsmul b
    obtain ⟨N₂, hN₂, h₂⟩ := exists_castRat_eq_nsmul c
    obtain ⟨b', hb'⟩ := h₁ N₂
    obtain ⟨c', hc'⟩ := h₂ N₁
    rw [mul_comm N₂] at hc'
    have hN : (N₁ * N₂ : ℕ) ≠ 0 := (Nat.mul_pos hN₁ hN₂).ne'
    have horb : Finsupp.mapDomain orbit c' = 0 := by
      refine castRat_injective ?_
      have h₃ : ∀ d : P →₀ ℤ, castRat O (Finsupp.mapDomain orbit d) =
          Finsupp.lmapDomain ℚ ℚ orbit (castRat P d) := fun d => by
        induction d using Finsupp.induction_linear with
        | zero => simp
        | add a b ha hb => simp [Finsupp.mapDomain_add, ha, hb]
        | single a b => simp [castRat_single, Finsupp.mapDomain_single]
      rw [h₃, hc', map_nsmul, LinearMap.mem_ker.1 hc, smul_zero, map_zero]
    have hrel : q • c' + Finsupp.linearCombination ℤ T c' =
        Finsupp.linearCombination ℤ g (-b') := by
      have h₄ : ∀ d : P →₀ ℤ, q • d + Finsupp.linearCombination ℤ T d =
          Finsupp.linearCombination ℤ (fun x => Finsupp.single x q + T x) d := fun d => by
        induction d using Finsupp.induction_linear with
        | zero => simp
        | add a b ha hb => rw [map_add, map_add, ← ha, ← hb, smul_add]; abel
        | single a b => simp [smul_add, mul_comm]
      rw [h₄, map_neg, eq_neg_iff_add_eq_zero]
      refine castRat_injective ?_
      rw [map_add, map_zero, ← linearCombination_castRat, ← linearCombination_castRat, hb', hc',
        map_nsmul, map_nsmul, ← smul_add, add_comm]
      show _ • (G b + Q c) = 0
      rw [h, smul_zero]
    obtain ⟨hb0, rfl⟩ := hindep _ _ horb hrel
    rw [neg_eq_zero] at hb0
    rw [hb0, map_zero, eq_comm, smul_eq_zero] at hb'
    rw [map_zero, eq_comm, smul_eq_zero] at hc'
    exact Prod.ext (hb'.resolve_left hN) (Subtype.ext (hc'.resolve_left hN))
  obtain ⟨L', hL'⟩ := LinearMap.exists_leftInverse_of_injective Θ hker
  let f : ((J →₀ ℚ) × ↥Z) →ₗ[ℚ] V :=
    (Finsupp.linearCombination ℚ t).coprod (-((Finsupp.linearCombination ℚ σ).comp Z.subtype))
  let L := f.comp L'
  have hL : ∀ z, L (Θ z) = f z := fun z => congrArg f (DFunLike.congr_fun hL' z)
  have hLcast : ∀ c : P →₀ ℤ, L (castRat P c) =
      Finsupp.linearCombination ℤ (fun x => L (Finsupp.single x 1)) c := fun c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single a b =>
      rw [castRat_single, Finsupp.linearCombination_single, ← map_zsmul, Finsupp.smul_single]
      simp
  refine ⟨fun x => L (Finsupp.single x 1), fun i => ?_, fun x y hxy => ?_⟩
  · rw [← hLcast]
    simpa [Θ, G, f] using hL (Finsupp.single i 1, 0)
  · have hz : Finsupp.single x (1 : ℚ) - Finsupp.single y 1 ∈ Z := by
      rw [LinearMap.mem_ker, map_sub, Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single, Finsupp.mapDomain_single, hxy, sub_self]
    have h := hL (0, ⟨_, hz⟩)
    have hLτ : ∀ x, L (τ x) = q • L (Finsupp.single x 1) +
        Finsupp.linearCombination ℤ (fun x => L (Finsupp.single x 1)) (T x) := fun x => by
      simp [τ, hLcast]
    simp only [Θ, f, Q, LinearMap.coprod_apply, Submodule.coe_subtype, LinearMap.comp_apply,
      LinearMap.neg_apply, map_zero, zero_add, map_sub,
      Finsupp.linearCombination_single, one_smul, hLτ] at h
    rw [eq_comm, ← sub_eq_zero] at h ⊢
    rw [← h]
    abel

end Manifold3.CyclicSurgery.Tower
