/-
A symplectic leaf as the orbit of a family of complex flows.
-/
import Canon.Lemmas.RingTheory.Poisson.OrbitLeaf
import Mathlib.RingTheory.FiniteType
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Symplectic leaves as orbits of complex flows

Let elements `x j` of a finitely generated Poisson algebra over `ℂ` have complete flows in complex
time for nonzero multiples of their Hamiltonian vectors, and let their brackets and linear
combinations give all Hamiltonian vectors at each point.  Then the symplectic leaves are the
orbits of these flows.

## Main results

* `PoissonAlgebra.mem_symplecticLeaf_iff_eqvGen`: that statement.
-/

noncomputable section

open Set

namespace PoissonAlgebra

variable {A : Type*} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]

/-- **The leaves are the orbits of the flows of a generating family.** -/
theorem mem_symplecticLeaf_iff_eqvGen (P : PoissonAlgebra ℂ A) {J : Type*} (x : J → A)
    (c : J → ℂ) (hc : ∀ j, c j ≠ 0) (Φ : J → ℂ → (A →ₐ[ℂ] ℂ) → (A →ₐ[ℂ] ℂ))
    (h0 : ∀ j χ, Φ j 0 χ = χ)
    (hode : ∀ (j : J) (g : A) (z : ℂ) χ,
      HasDerivAt (fun s => Φ j s χ g) (Φ j z χ (c j • P.bracket (x j) g)) z)
    (hspan : ∀ (χ : A →ₐ[ℂ] ℂ) (h : A) (T : Submodule ℂ A), (∀ j, x j ∈ T) →
      (∀ f ∈ T, ∀ g ∈ T, P.bracket f g ∈ T) →
      ∃ g ∈ T, ∀ b, χ (P.bracket h b) = χ (P.bracket g b))
    (χ χ' : A →ₐ[ℂ] ℂ) :
    χ' ∈ P.symplecticLeaf χ ↔
      Relation.EqvGen (fun p q => ∃ jt : J × ℂ, Φ jt.1 jt.2 p = q) χ χ' := by
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra ℂ A).FG)
  let a : s → A := Subtype.val
  have ha : Algebra.adjoin ℂ (range a) = ⊤ := by
    rw [Subtype.range_coe_subtype]
    exact hs
  -- the curve of a multiple of `x j`
  have hcurve : ∀ (j : J) (z : ℂ) p, P.IsFlowCurve (z • x j)
      fun r : ℝ => Φ j ((r : ℂ) * (z / c j)) p := by
    intro j z p g r
    have h1 : HasDerivAt (fun u : ℂ => Φ j (u * (z / c j)) p g)
        ((Φ j ((r : ℂ) * (z / c j)) p) (c j • P.bracket (x j) g) * (z / c j)) (r : ℂ) :=
      (hode j g _ p).comp (r : ℂ) (hasDerivAt_mul_const (z / c j))
    have h2 := h1.comp_ofReal
    rw [map_smul, smul_eq_mul, mul_right_comm, mul_div_cancel₀ _ (hc j)] at h2
    simpa [mul_comm] using h2
  let S : Set A := {h | ∃ (j : J) (z : ℂ), h = z • x j}
  have hleaf := symplecticLeaf_eq_flowOrbit P ha (S := S)
    (fun r h ⟨j, z, e⟩ => ⟨j, r * z, by rw [e, smul_smul]⟩)
    (fun h ⟨j, z, e⟩ p => ⟨_, e ▸ hcurve j z p, by simp [h0]⟩)
    (fun p h T hT hcl => hspan p h T (fun j => hT ⟨j, 1, (one_smul ℂ _).symm⟩) hcl) χ
  rw [hleaf]
  clear hleaf
  constructor <;> intro h
  · induction h with
    | rel p q hpq =>
      obtain ⟨_, ⟨j, z, rfl⟩, γ, hγ, h0', t, ht⟩ := hpq
      refine Relation.EqvGen.rel _ _ ⟨(j, (t : ℂ) * (z / c j)), ?_⟩
      rw [← ht, isFlowCurve_unique P ha hγ (hcurve j z p) (c := 0) (by simp [h0, h0'])]
    | refl p => exact .refl p
    | symm p q _ ih => exact .symm p q ih
    | trans p q r _ _ ih₁ ih₂ => exact .trans p q r ih₁ ih₂
  · induction h with
    | rel p q hpq =>
      obtain ⟨⟨j, z⟩, rfl⟩ := hpq
      refine Relation.EqvGen.rel _ _ ⟨_, ⟨j, z * c j, rfl⟩, _, hcurve j (z * c j) p,
        by simp [h0], 1, ?_⟩
      simp [mul_div_cancel_right₀ _ (hc j)]
    | refl p => exact .refl p
    | symm p q _ ih => exact .symm p q ih
    | trans p q r _ _ ih₁ ih₂ => exact .trans p q r ih₁ ih₂

end PoissonAlgebra

end
