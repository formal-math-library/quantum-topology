/-
Homomorphisms from an algebra of fractions with central denominators.
-/
import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# Homomorphisms of fractions with central denominators

## Main result

* `StatementNotions.GenusOne.existsUnique_algHom_of_denominators`
-/

namespace StatementNotions.GenusOne

/-- **Homomorphisms of fractions with central denominators.** A homomorphism from a subalgebra `L`
extends to the elements that central members of `L` with invertible images multiply into `L`. -/
theorem existsUnique_algHom_of_denominators {k L A B : Type*} [CommRing k] [Ring L] [Algebra k L]
    [Ring A] [Algebra k A] [Ring B] [Algebra k B] {φ : L →ₐ[k] A} (hφ : Function.Injective φ)
    (S : Submonoid L) (hS : ∀ s ∈ S, ∀ u, Commute (φ s) u) {E : Subalgebra k A}
    (hφE : ∀ a, φ a ∈ E) (hE : ∀ u ∈ E, ∃ s ∈ S, φ s * u ∈ φ.range) (j : L →ₐ[k] B)
    (hj : ∀ s ∈ S, IsUnit (j s)) : ∃! f : E →ₐ[k] B, ∀ a, f ⟨φ a, hφE a⟩ = j a := by
  choose s hs a ha using fun u : E => hE u u.2
  have ha (u : E) : φ (a u) = φ (s u) * u := ha u
  have hcomm {t : L} (ht : t ∈ S) (b : L) : t * b = b * t :=
    hφ (by rw [map_mul, map_mul, hS t ht])
  obtain ⟨f, hf⟩ : ∃ f : E → B, ∀ u, j (s u) * f u = j (a u) :=
    ⟨fun u => ↑(hj (s u) (hs u)).unit⁻¹ * j (a u), fun u => by
      rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]⟩
  have key {u : E} {t b : L} (ht : t ∈ S) (hb : φ b = φ t * u) : j t * f u = j b := by
    refine (hj _ (hs u)).mul_left_cancel ?_
    have h : s u * b = t * a u := hφ <| by
      rw [map_mul, map_mul, hb, ha, ← mul_assoc, ← mul_assoc, hS _ (hs u)]
    rw [← mul_assoc, ← map_mul, hcomm (hs u), map_mul, mul_assoc, hf, ← map_mul, ← map_mul, h]
  have hcomm' {t : L} (ht : t ∈ S) (u : E) : Commute (j t) (f u) := by
    refine (hj _ (hs u)).mul_left_cancel ?_
    rw [← mul_assoc, ← map_mul, hcomm (hs u), map_mul, mul_assoc, hf, ← map_mul, hcomm ht, map_mul,
      ← hf, mul_assoc]
  have hmul {t : L} (ht : t ∈ S) {x y : B} (h : j t * x = j t * y) : x = y :=
    (hj t ht).mul_left_cancel h
  refine ⟨AlgHom.ofLinearMap
    { toFun := f, map_add' := fun u v => ?_, map_smul' := fun c u => ?_ } ?_ fun u v => ?_,
    fun b => ?_, fun f' hf' => ?_⟩
  · refine hmul (mul_mem (hs u) (hs v)) ?_
    have hb : φ (s v * a u + s u * a v) = φ (s u * s v) * (u + v : E) := by
      rw [map_add, map_mul, map_mul, ha, ha, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
        hcomm (hs v), ← mul_add]
      rfl
    rw [key (mul_mem (hs u) (hs v)) hb, map_add, map_mul, map_mul, ← hf u, ← hf v, ← mul_assoc,
      ← mul_assoc, ← map_mul, ← map_mul, hcomm (hs v), ← mul_add]
  · refine hmul (hs u) ?_
    have hb : φ (c • a u) = φ (s u) * (c • u : E) := by
      rw [map_smul, ha, ← mul_smul_comm]
      rfl
    rw [key (hs u) hb, map_smul, ← hf, ← mul_smul_comm]
    rfl
  · have h := key (u := 1) (one_mem S) (b := 1) (by rw [map_one, one_mul]; rfl)
    rwa [map_one, one_mul] at h
  · refine hmul (mul_mem (hs u) (hs v)) ?_
    have hb : φ (a u * a v) = φ (s u * s v) * (u * v : E) := by
      rw [map_mul, map_mul, ha, ha, (hS _ (hs v) _).symm.mul_mul_mul_comm]
      rfl
    refine (key (mul_mem (hs u) (hs v)) hb).trans ?_
    rw [map_mul, ← hf, ← hf, map_mul]
    exact (hcomm' (hs v) u).symm.mul_mul_mul_comm _ _
  · have h := key (u := ⟨φ b, hφE b⟩) (one_mem S) (b := b) (by rw [map_one, one_mul])
    rwa [map_one, one_mul] at h
  · refine AlgHom.ext fun u => hmul (hs u) ?_
    refine Eq.trans ?_ (hf u).symm
    rw [← hf', ← hf', ← map_mul]
    exact congrArg f' (Subtype.ext (ha u).symm)

end StatementNotions.GenusOne
