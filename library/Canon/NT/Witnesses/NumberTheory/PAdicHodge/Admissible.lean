import Canon.NumberTheory.PAdicHodge.Admissible
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.TensorProduct.Free

open TensorProduct

universe u

namespace NT.Witnesses.NumberTheory.PAdicHodge.Admissible

variable {E G : Type u} (B : Type*) [Field E] [Group G] [Field B] [Algebra E B]
  [MulSemiringAction G B] [SMulCommClass G E B]

local notation "𝔽" => FixedPoints.subalgebra E B G

/-- `F = B^G` is a field when `B` is. -/
theorem isField_fixedPoints : IsField (𝔽) where
  exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩
  mul_comm a b := Subtype.ext (mul_comm (a : B) b)
  mul_inv_cancel {a} ha := ⟨⟨(a : B)⁻¹, fun g => by rw [smul_inv'', a.2 g]⟩,
    Subtype.ext (mul_inv_cancel₀ fun h => ha (Subtype.ext h))⟩

variable {V : Type*} [AddCommGroup V] [Module E V] (ρ : Representation E G V)

/-- `G` acts semilinearly on `B ⊗_E V`: `g(b · y) = g(b) · g(y)`. -/
theorem tprod_smul (g : G) (b : B) (y : B ⊗[E] V) :
    (Representation.ofDistribMulAction E G B).tprod ρ g (b • y) =
      (g • b) • (Representation.ofDistribMulAction E G B).tprod ρ g y := by
  induction y using TensorProduct.induction_on with
  | zero => simp only [smul_zero, map_zero]
  | tmul b' v => simp [smul_tmul', smul_mul']
  | add y z hy hz => simp only [smul_add, map_add, hy, hz]

/-- Helper (Fontaine 1.6.1, Artin's argument): `G`-invariant vectors of `B ⊗_E V` that are
`F`-linearly independent are `B`-linearly independent. -/
theorem linearIndependent_of_invariant {ι : Type*} (d : ι → B ⊗[E] V)
    (hd : ∀ i (g : G), (Representation.ofDistribMulAction E G B).tprod ρ g (d i) = d i)
    (hli : LinearIndependent (𝔽) d) : LinearIndependent B d := by
  classical
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
  intro c hc i hi
  by_contra hci
  let c' : ι → B := fun j => (c i)⁻¹ * c j
  have hc'i : c' i = 1 := inv_mul_cancel₀ hci
  have hc' : ∑ j ∈ s, c' j • d j = 0 := by
    simp only [c', mul_smul, ← Finset.smul_sum, hc, smul_zero]
  have hfix : ∀ j ∈ s, ∀ g : G, g • c' j = c' j := by
    intro j hj g
    have h0 : ∑ k ∈ s, (g • c' k - c' k) • d k = 0 := by
      have h : (Representation.ofDistribMulAction E G B).tprod ρ g (∑ k ∈ s, c' k • d k) =
          (Representation.ofDistribMulAction E G B).tprod ρ g 0 := by rw [hc']
      rw [map_sum, map_zero] at h
      have h' : ∑ k ∈ s, (g • c' k) • d k = 0 := by
        rw [← h]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [tprod_smul, hd]
      calc ∑ k ∈ s, (g • c' k - c' k) • d k = ∑ k ∈ s, ((g • c' k) • d k - c' k • d k) :=
            Finset.sum_congr rfl fun k _ => sub_smul (g • c' k) (c' k) (d k)
        _ = 0 := by rw [Finset.sum_sub_distrib, h', hc', sub_zero]
    have h1 : ∑ k ∈ s.erase i, (g • c' k - c' k) • d k = 0 := by
      rw [Finset.sum_erase s (by rw [hc'i, smul_one, sub_self, zero_smul])]
      exact h0
    by_cases hji : j = i
    · rw [hji, hc'i, smul_one]
    · exact sub_eq_zero.1 (ih _ (Finset.erase_ssubset hi) _ h1 j (Finset.mem_erase.2 ⟨hji, hj⟩))
  let cF : ι → 𝔽 := fun j => if h : j ∈ s then ⟨c' j, hfix j h⟩ else 0
  have hcF : ∑ j ∈ s, cF j • d j = 0 := by
    rw [← hc']
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [cF, dif_pos hj, Subalgebra.smul_def]
  have := congrArg Subtype.val (linearIndependent_iff'.1 hli s cF hcF i hi)
  simp only [cF, dif_pos hi, hc'i] at this
  exact one_ne_zero this

/-- (G-R2) for a field `B`: `α_B(V) : B ⊗_F D_B(V) → B ⊗_E V` is injective. -/
theorem injective_periodComparison :
    Function.Injective (Representation.periodComparison B ρ) := by
  have : Module.Free (𝔽) (Representation.periodModule B ρ) := by
    let _ : Field (𝔽) := (isField_fixedPoints B).toField
    exact Module.Free.of_divisionRing (𝔽) (Representation.periodModule B ρ)
  let b := Module.Free.chooseBasis (𝔽) (Representation.periodModule B ρ)
  refine LinearMap.injective_of_linearIndependent (Algebra.TensorProduct.basis B b).span_eq ?_
  have hb : Representation.periodComparison B ρ ∘ Algebra.TensorProduct.basis B b =
      fun i => (b i : B ⊗[E] V) := by
    funext i
    rw [Function.comp_apply, Algebra.TensorProduct.basis_apply, Representation.periodComparison,
      LinearMap.liftBaseChange_tmul, one_smul, Submodule.subtype_apply]
  rw [hb]
  have hF : LinearIndependent (𝔽) fun i => (b i : B ⊗[E] V) := by
    have h0 : LinearIndependent (𝔽) b := b.linearIndependent
    rw [linearIndependent_iff'ₛ] at h0 ⊢
    intro t c c' hc i hi
    refine h0 t c c' (Subtype.ext ?_) i hi
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using hc
  exact linearIndependent_of_invariant B ρ _ (fun i g => (b i).2 g) hF

/-- Fontaine, Proposition 1.6.1: every `(E,G)`-ring that is a field is `G`-regular.
Catalogue: nt-def-g-regular-ring. -/
theorem isGRegular_of_field (R : FDRep.AmbientSubcategory E G) :
    MulSemiringAction.IsGRegular E G B R where
  nontrivial := inferInstance
  isReduced := inferInstance
  injective_periodComparison V _ := injective_periodComparison B V.ρ
  isUnit_of_smul_mem_line _ hb _ := isUnit_iff_ne_zero.2 hb

/-- Inhabitant: `K̄ = ℚ̄_2`, an algebraic closure of `ℚ_2`, with its action of the absolute Galois
group `G_{ℚ_2} = Gal(ℚ̄_2/ℚ_2)`, is `G_{ℚ_2}`-regular (`E = ℚ_2`, `G = G_K`, `B = K̄`: the ring of
`K̄`-admissibility); a field, so Fontaine, Proposition 1.6.1 (pdf p. 14) applies.
Catalogue: nt-def-g-regular-ring. -/
theorem isGRegular_algebraicClosure_padic_two
    (R : FDRep.AmbientSubcategory ℚ_[2] (AlgebraicClosure ℚ_[2] ≃ₐ[ℚ_[2]] AlgebraicClosure ℚ_[2])) :
    MulSemiringAction.IsGRegular ℚ_[2] (AlgebraicClosure ℚ_[2] ≃ₐ[ℚ_[2]] AlgebraicClosure ℚ_[2])
      (AlgebraicClosure ℚ_[2]) R :=
  isGRegular_of_field _ R

end NT.Witnesses.NumberTheory.PAdicHodge.Admissible
