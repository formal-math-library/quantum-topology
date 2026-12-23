/-
The action of a twist on the coordinates of the highest line of a flag.
-/
import Canon.Lemmas.StatementNotions.CommutingPairs.PointMatrix
import Canon.Lemmas.StatementNotions.GenusOne.FlagCoordinates
import Canon.Lemmas.StatementNotions.GenusOne.FlagPoint
import Canon.Lemmas.StatementNotions.GenusOne.TorusTwist

/-!
# A twist of the coordinates of a flag

Lemmas only: an automorphism `ψ` of a ring `S` over the germs at a point of a torus conjugates a
point of a group, and an element `v` of the Weyl group has the same action on these germs. Both act
on the coordinates of an eigenline of the point whose weight `v` fixes.

## Main results

* `StatementNotions.GenusOne.exists_map_mul_eq_mul_map`: the automorphism conjugates the matrix of the
  point.
* `StatementNotions.GenusOne.exists_flagTwist`: **the coordinates of the line** move by a common
  factor.
-/

noncomputable section

open AffineGroup Module Multiplicative StatementNotions.CommutingPairs
open HopfAlgebra hiding Points
open scoped Matrix TensorProduct

namespace StatementNotions.GenusOne

/-- An automorphism that moves a point to a conjugate moves its matrix to a conjugate. -/
theorem exists_map_mul_eq_mul_map {R S H : Type*} [CommRing R] [CommRing S] [Algebra ℂ S]
    [Algebra R S] {ψ : S ≃ₐ[ℂ] S} [CommRing H] [HopfAlgebra ℂ H] {N : ℕ} {c : Fin N → Fin N → H}
    (hc : FDComod.IsComatrix (k := ℂ) c) {x g : Points ℂ H S}
    (hψ : x.map ψ.toAlgHom = g * x * g⁻¹) {C : Matrix (Fin N) (Fin N) R}
    (hC : ∀ i j, algebraMap R S (C i j) = x.hom (c i j)) :
    ∃ a b : Matrix (Fin N) (Fin N) S, b * a = 1 ∧
      C.map (algebraMap R S) * a = a * C.map fun r => ψ (algebraMap R S r) := by
  have hx : C.map (algebraMap R S) = pointMatrix c x := Matrix.ext hC
  have hxψ : (C.map fun r => ψ (algebraMap R S r)) = pointMatrix c (g * x * g⁻¹) := by
    ext i j
    rw [← hψ]
    exact congrArg ψ (hC i j)
  refine ⟨pointMatrix c g⁻¹, pointMatrix c g, ?_, ?_⟩
  · rw [← pointMatrix_mul hc, mul_inv_cancel, pointMatrix_one hc]
  · rw [hx, hxψ, ← pointMatrix_mul hc, ← pointMatrix_mul hc]
    group

/-- **The twist of the coordinates of a line.** The point `x` has an eigenline with the coordinates
`h`, and its eigenvalue is the value of a character `μ` that `v` fixes. Then the twist `κ` of both
`ψ` and `v` moves these coordinates by a common factor, up to an invertible matrix. -/
theorem exists_flagTwist {M : Type*} [AddCommGroup M] {W : Subgroup (M ≃ₗ[ℤ] M)}
    {s : Multiplicative M →* ℂˣ} {v : M ≃ₗ[ℤ] M} {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ S] [Algebra (stableGerms W s) R] [Algebra R S] [Flat R S] {ψ : S ≃ₐ[ℂ] S}
    {κ : S ⊗[R] (R ⊗[stableGerms W s] torusGerm ℂ M) ≃+*
      S ⊗[R] (R ⊗[stableGerms W s] torusGerm ℂ M)}
    (hκ : ∀ a r y, κ (a ⊗ₜ (r ⊗ₜ y)) = ψ (a * algebraMap R S r) ⊗ₜ (1 ⊗ₜ (v • y)))
    -- the point and its matrix
    {H : Type*} [CommRing H] [HopfAlgebra ℂ H] {N : ℕ} {c : Fin N → Fin N → H}
    (hc : FDComod.IsComatrix (k := ℂ) c) {x g : Points ℂ H S}
    (hψ : x.map ψ.toAlgHom = g * x * g⁻¹) {C : Matrix (Fin N) (Fin N) R}
    (hC : ∀ i j, algebraMap R S (C i j) = x.hom (c i j))
    -- the eigenline
    {l : ℕ} {μ : M} (hμ : v μ = μ) {h : Fin N → R ⊗[stableGerms W s] torusGerm ℂ M}
    (hh : C.map (algebraMap R (R ⊗[stableGerms W s] torusGerm ℂ M)) *ᵥ h =
      ((1 : R) ⊗ₜ[stableGerms W s] torusGerm.point s l (ofAdd μ)) • h)
    (hline : ∀ h' : Fin N → R ⊗[stableGerms W s] torusGerm ℂ M,
      C.map (algebraMap R (R ⊗[stableGerms W s] torusGerm ℂ M)) *ᵥ h' =
        ((1 : R) ⊗ₜ[stableGerms W s] torusGerm.point s l (ofAdd μ)) • h' →
          ∀ i j, h' i * h j = h' j * h i) :
    ∃ h' : Fin N → S ⊗[R] (R ⊗[stableGerms W s] torusGerm ℂ M),
      Ideal.span (Set.range h') = Ideal.span (Set.range fun i => (1 : S) ⊗ₜ[R] h i) ∧
        ∀ i j, κ (1 ⊗ₜ h i) * h' j = κ (1 ⊗ₜ h j) * h' i := by
  have h1 (a : S) : κ (a ⊗ₜ 1) = ψ a ⊗ₜ 1 := by
    have h3 := hκ a 1 1
    rwa [map_one, mul_one, smul_one] at h3
  have h2 : κ (1 ⊗ₜ (1 ⊗ₜ torusGerm.point s l (ofAdd μ))) =
      1 ⊗ₜ (1 ⊗ₜ torusGerm.point s l (ofAdd μ)) := by
    have h3 := torusGerm.expand_single s l μ (1 : ℂ)
    change torusGerm.point s l (ofAdd μ) = _ at h3
    rw [hκ, map_one, one_mul, map_one, h3, smul_mul', smul_pow', torusGerm.smul_algebraMap_self,
      torusGerm.smul_char, hμ]
  obtain ⟨a, b, h3, h4⟩ := exists_map_mul_eq_mul_map hc hψ hC
  obtain ⟨h', -, h5⟩ := exists_mul_eq_of_eigenvector hline hh (ψ := ψ.toRingEquiv) h1 h2 h3 h4
  exact ⟨h', h5⟩

end StatementNotions.GenusOne

end
