/-
The tensor powers of the vector comodule as objects of the category of strands.
-/
import Canon.BraidRep.Basic
import Canon.Lemmas.Links3.SLnSkein.VertexTensor
import Canon.Lemmas.VerlindeSL.Rigid
import Canon.Published3.SLnSkein.VectorCategory

/-!
# The tensor powers of a strand

* `Published3.SLnVector.VectorCat.strandWord`: the basis vectors of the tensor powers of the vector
  comodule.
* `Published3.SLnVector.VectorCat.wordPowIso`: the words of the length `m` form the `m`-th tensor
  power.
* `Published3.SLnVector.VectorCat.ofTensor`: tensors as vectors of the tensor powers.
* `Published3.SLnVector.VectorCat.exists_hom_vertexTensor`: the tensor of a vertex of a web is
  invariant.
-/

open scoped TensorProduct
open CategoryTheory MonoidalCategory QuantumGroup FDComod

namespace Published3.SLnVector.VectorCat

variable (v : ℂˣ) (n : ℕ)

/-- The tensor `e_(w 0) ⊗ (e_(w 1) ⊗ (⋯ ⊗ 1))` of a word `w` of the length `m` in the `m`-th tensor
power of a strand. -/
noncomputable def strandWord : (m : ℕ) → (Fin m → Fin n) → (BraidRep.tensorPow (strand v n) m).obj
  | 0, _ => (1 : ℂ)
  | m + 1, w => (Pi.single (w 0) 1 : Fin n → ℂ) ⊗ₜ[ℂ] strandWord m (Fin.tail w)

/-- The words of length `m` as the `m`-th tensor power of a strand. -/
noncomputable def wordPowIso : (m : ℕ) →
    (OqSL.wordComodule (v ^ (2 * n)) n m ≅ (BraidRep.tensorPow (strand v n) m).obj)
  | 0 => OqSL.wordZeroIso _ n
  | m + 1 => OqSL.wordConsIso _ n m ≪≫ whiskerLeftIso (OqSL.vectorComodule _ n) (wordPowIso m)

/-- The isomorphism on a word. -/
theorem wordPowIso_single (m : ℕ) (w : Fin m → Fin n) :
    FDComod.Hom.toLinearMap (wordPowIso v n m).hom (Finsupp.single w 1) = strandWord v n m w := by
  induction m with
  | zero =>
    rw [Subsingleton.elim w default]
    exact (OqSL.toLinearMap_wordZeroIso_hom _ n _).trans (Finsupp.single_eq_same ..)
  | succ m ih =>
    have h : OqSL.wordConsEquiv (k := ℂ) n m (Finsupp.single w 1) =
        (Pi.single (w 0) 1 : Fin n → ℂ) ⊗ₜ[ℂ] Finsupp.single (Fin.tail w) (1 : ℂ) := by
      rw [← OqSL.wordConsEquiv_single_cons, Fin.cons_self_tail]
    exact (congrArg (FDComod.Hom.toLinearMap
      (OqSL.vectorComodule (v ^ (2 * n)) n ◁ (wordPowIso v n m).hom)) h).trans
      (congrArg ((Pi.single (w 0) 1 : Fin n → ℂ) ⊗ₜ[ℂ] ·) (ih (Fin.tail w)))

/-- A tensor as a vector of the tensor power of a strand: `x_0 ⊗ x_1 ⊗ ⋯` is read as
`x_0 ⊗ (x_1 ⊗ (⋯ ⊗ 1))`. -/
noncomputable def ofTensor (m : ℕ) :
    (⨂[ℂ]^m (Fin n → ℂ)) →ₗ[ℂ] (BraidRep.tensorPow (strand v n) m).obj :=
  (WordCoordinates.wordBasis ℂ n m).constr ℂ (strandWord v n m)

/-- The reading of the tensor of a word. -/
theorem ofTensor_wordBasis (m : ℕ) (w : Fin m → Fin n) :
    ofTensor v n m (WordCoordinates.wordBasis ℂ n m w) = strandWord v n m w :=
  (WordCoordinates.wordBasis ℂ n m).constr_basis ℂ _ w

/-- The tensor of a vertex is a multiple of the image of the sign vector. -/
theorem ofTensor_vertexTensor : ofTensor v n n (vertexTensor v n) =
    FDComod.Hom.toLinearMap (wordPowIso v n n).hom
      ((((v ^ (n.choose 2 * (2 * n + 1)))⁻¹ : ℂˣ) : ℂ) •
        (-((v ^ (2 * n) : ℂˣ) : ℂ)) ^ n.choose 2 • FRT.signVec (v ^ (2 * n)) n) := by
  rw [vertexTensor_eq, map_smul, map_smul, map_smul, map_smul, OqSL.signVec_eq_sum,
    QAntisymmetric.wedge, map_sum, map_sum, ← sum_perm_eq_sum_fun]
  · congr 2
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_smul, map_smul, Function.id_comp, ofTensor_wordBasis, wordPowIso_single,
      FRT.signCoeff_perm]
  · intro r hr
    rw [FRT.signCoeff_of_not_injective _ hr, zero_smul, map_zero]

/-- The tensor of a vertex in terms of words. -/
theorem ofTensor_vertexTensor_eq_sum : ofTensor v n n (vertexTensor v n) =
    (((v ^ (n.choose 2 * (2 * n + 1)))⁻¹ : ℂˣ) : ℂ) • ∑ σ : Equiv.Perm (Fin n),
      (-((v ^ (2 * n) : ℂˣ) : ℂ)) ^ Garside.Perm.invCount σ •
        strandWord v n n fun k => σ k.rev := by
  rw [vertexTensor, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_smul, ← ofTensor_wordBasis]
  simp [WordCoordinates.wordBasis]

/-- The tensor of a vertex of valency two. -/
theorem ofTensor_vertexTensor_two : ofTensor v 2 2 (vertexTensor v 2) =
    (((v ^ 5)⁻¹ : ℂˣ) : ℂ) •
      ((Pi.single 1 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] ((Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (1 : ℂ)) +
        (-(v : ℂ) ^ 4) • ((Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] ((Pi.single 1 1 : Fin 2 → ℂ) ⊗ₜ[ℂ]
          (1 : ℂ)))) := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hl : Garside.Perm.invCount (Equiv.swap 0 1 : Equiv.Perm (Fin 2)) = 1 := by decide
  have hl1 : Garside.Perm.invCount (1 : Equiv.Perm (Fin 2)) = 0 := by decide
  have h := ofTensor_vertexTensor_eq_sum v 2
  rw [huniv, Finset.sum_pair (by decide), hl, hl1, pow_zero, one_smul, pow_one] at h
  exact h

/-- The tensor of a vertex is not zero. -/
theorem ofTensor_vertexTensor_ne_zero : ofTensor v n n (vertexTensor v n) ≠ 0 := by
  intro h1
  rw [ofTensor_vertexTensor] at h1
  have h2 := (LinearMap.congr_fun (congrArg FDComod.Hom.toLinearMap
    (wordPowIso v n n).hom_inv_id) _).symm.trans
      (congrArg (FDComod.Hom.toLinearMap (wordPowIso v n n).inv) h1)
  have h3 : (((v ^ (n.choose 2 * (2 * n + 1)))⁻¹ : ℂˣ) : ℂ) * ((-((v ^ (2 * n) : ℂˣ) : ℂ)) ^
      n.choose 2 * FRT.signVec (v ^ (2 * n)) n id) = 0 :=
    DFunLike.congr_fun (h2.trans (map_zero _)) id
  rw [FRT.signVec_apply, FRT.signCoeff_id] at h3
  simp at h3

/-- The tensor of a vertex is a morphism from the unit. -/
theorem exists_hom_vertexTensor :
    ∃ f : 𝟙_ (FDComod ℂ (OqSL ℂ (v ^ (2 * n)) n).1) ⟶ (BraidRep.tensorPow (strand v n) n).obj,
      FDComod.Hom.toLinearMap f =
        LinearMap.toSpanSingleton ℂ _ (ofTensor v n n (vertexTensor v n)) := by
  let a : ℂ := (((v ^ (n.choose 2 * (2 * n + 1)))⁻¹ : ℂˣ) : ℂ) *
    (-((v ^ (2 * n) : ℂˣ) : ℂ)) ^ n.choose 2
  let g : OqSL.wordComodule (v ^ (2 * n)) n 0 ⟶ OqSL.wordComodule (v ^ (2 * n)) n n :=
    FDComod.ofHom (OqSL.signIn (v ^ (2 * n)) n)
      ((FDComod.mem_homSubmodule _).1 (OqSL.signIn_mem_homSubmodule (v ^ (2 * n)) n))
  refine ⟨a • ((OqSL.wordZeroIso (v ^ (2 * n)) n).inv ≫ g ≫ (wordPowIso v n n).hom), ?_⟩
  refine LinearMap.ext_ring ?_
  change a • FDComod.Hom.toLinearMap (wordPowIso v n n).hom (OqSL.signIn (v ^ (2 * n)) n
    (FDComod.Hom.toLinearMap (OqSL.wordZeroIso (v ^ (2 * n)) n).inv (1 : ℂ))) =
      (1 : ℂ) • ofTensor v n n (vertexTensor v n)
  rw [one_smul, ofTensor_vertexTensor, OqSL.toLinearMap_wordZeroIso_inv, OqSL.signIn_apply,
    Finsupp.single_eq_same, one_smul, ← map_smul, ← smul_smul]

end Published3.SLnVector.VectorCat
