/-
The quasi-R-matrix with one leg in the De Concini–Kac form, in the monomials in the root vectors.
-/
import Canon.Lemmas.QuantumGroup.QuasiRFamily.HalfLaws
import Canon.Lemmas.QuantumGroup.QuasiRFamily.MonomialExpansion

/-!
# The quasi-R-matrix in the monomials in the root vectors at a value of the parameter

The expansions of the components of the quasi-R-matrix, with one leg in divided powers, specialise.

* `Uq.exists_isLowerHalf_isUpperHalf`
-/

noncomputable section

open scoped TensorProduct

namespace QuantumGroup.Uq

open Subring

variable {I : Type} {k : Type*} [Field k] [CharZero k] {C : CartanDatum I} {ζ : kˣ} {w : List I}

section Legs

variable {Λ : Type} [AddCommGroup Λ] (R : LatticeDatum C Λ)

/-- The polynomials in the `E_i`, with their values in the form of a lattice. -/
theorem ofRootLattice_mem_posRel {x u} (h : (x, u) ∈ wordRel ζ (E (RatFunc ℚ) (genericParameter ℚ)
    (RootDatum.rootLattice C)) (deConciniKacSpecialization.E k C ζ)) :
    (x, latticeSpecialization.ofRootLattice R u) ∈ posRel ζ R :=
  map_mem_of_mem_wordRel isStable_wordRel (AlgHom.id _ _) (latticeSpecialization.ofRootLattice R)
    (fun i => by
      rw [latticeSpecialization.ofRootLattice_E]
      exact mk_mem_wordRel i) h

/-- The polynomials in the `F_i`, with their values in the form of a lattice. -/
theorem ofRootLattice_mem_negRel {x u} (h : (x, u) ∈ wordRel ζ (F (RatFunc ℚ) (genericParameter ℚ)
    (RootDatum.rootLattice C)) (deConciniKacSpecialization.F k C ζ)) :
    (x, latticeSpecialization.ofRootLattice R u) ∈ negRel ζ R :=
  map_mem_of_mem_wordRel isStable_wordRel (AlgHom.id _ _) (latticeSpecialization.ofRootLattice R)
    (fun i => by
      rw [latticeSpecialization.ofRootLattice_F]
      exact mk_mem_wordRel i) h

/-- A multiple of a tensor by a Laurent polynomial. -/
theorem smul_tmul_mem_tensorRel (c : laurentSubalgebra ℤ ℚ) {x : RootLatticeUq C}
    {u : RestrictedUq (RootDatum.rootLattice C) k ζ} (hx : (x, u) ∈ lusztigRel C ζ)
    {Δ : Subring (RootLatticeUq C × latticeSpecialization k R ζ)} (hΔ : IsStable (scalarRel k ζ) Δ)
    {y v} (hy : (y, v) ∈ Δ) :
    ((c : RatFunc ℚ) • x ⊗ₜ[RatFunc ℚ] y, (RestrictedUq.specializationHom k ζ c • u) ⊗ₜ[k] v) ∈
      tensorRel (RatFunc ℚ) k (lusztigRel C ζ) Δ :=
  hΔ.tensorRel _ (specializationHom_mem_scalarRel c) _ (tmul_mem_tensorRel hx hy)

end Legs

omit [CharZero k] in
/-- No `ζ_i` is a square root of one. -/
theorem IsGoodValue.pow_ne_one (hζ : IsGoodValue C ζ) (i : I) : (ζ : k) ^ (2 * C.d i) ≠ 1 :=
  fun h => hζ.sub_inv_ne_zero i (by
    rw [sub_eq_zero, Units.val_inj, eq_inv_iff_mul_eq_one, ← pow_add, ← two_mul]
    exact Units.ext (by simpa using h))

variable [Fintype I] [DecidableEq I] (hC : C.IsFiniteType) (hζ : IsGoodValue C ζ)
  (hw : C.IsLongestWord w)

include hζ in
/-- **The quasi-R-matrix with one leg in the De Concini–Kac form** in the monomials in the root
vectors. -/
theorem exists_isLowerHalf_isUpperHalf : ∃ c : (Fin w.length → ℕ) → kˣ,
    ∀ {Λ : Type} [AddCommGroup Λ] (R : LatticeDatum C Λ),
      IsLowerHalf (fun s => ∑ n ∈ pbwFiber C w (multisetRoot C s),
        ((c n : k) • RestrictedUq.dividedF hC hw ζ n) ⊗ₜ[k]
          latticeSpecialization.ofRootLattice R (specE C ζ w n)) ∧
      IsUpperHalf (fun s => ∑ n ∈ pbwFiber C w (multisetRoot C s),
        ((c n : k) • RestrictedUq.dividedE hC hw ζ n) ⊗ₜ[k]
          latticeSpecialization.ofRootLattice R (specF C ζ w n)) := by
  obtain ⟨c, hc, h⟩ := exists_quasiFamily_eq_sum hC hw hζ.pow_ne_one
  refine ⟨fun n => Units.mk0 _ (hc n), fun {Λ} _ R => ⟨fun s => ?_, fun s => ?_⟩⟩
  · rw [(h s).1]
    exact sum_mk_mem fun n _ => smul_tmul_mem_tensorRel R (c n) (mk_mem_lusztigRel ⟨_, _⟩)
      isStable_wordRel (ofRootLattice_mem_posRel R (genericE_mem_wordRel hC hζ hw n))
  · rw [(h s).2, map_sum]
    refine sum_mk_mem fun n _ => ?_
    rw [map_smul, Algebra.TensorProduct.comm_tmul]
    exact smul_tmul_mem_tensorRel R (c n) (mk_mem_lusztigRel ⟨_, _⟩)
      isStable_wordRel (ofRootLattice_mem_negRel R (genericF_mem_wordRel hC hζ hw n))

end QuantumGroup.Uq

end
