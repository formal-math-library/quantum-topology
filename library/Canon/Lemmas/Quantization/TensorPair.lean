import Canon.RingTheory.HopfAlgebra.Drinfeld.Basic
import Canon.Lemmas.Hadic.CounitSeries
import Canon.Lemmas.Hadic.TensorSquareBijective
import Canon.Lemmas.Lie.Cabling.Pull
import Canon.Lemmas.Lie.TensorSplit

/-!
# The iterated and the indexed tensor powers of `U(g)`

The algebras `U ⊗ U` and `U ⊗ (U ⊗ U)`, for `U = U(g)`, in which the coefficients of the
structure maps of a `QUEAlgebra` take their values, are identified with the tensor powers of
`U` indexed by `Fin 2` and `Fin 3`, in which the calculus of cabling maps takes place.  The two
coproducts, the counits, the leg embeddings and the flip correspond.

## Main definitions

* `UniversalEnvelopingAlgebra.tensorPair`, `UniversalEnvelopingAlgebra.tensorTriple`: the
  identifications.
* `UniversalEnvelopingAlgebra.comulLeft`, `UniversalEnvelopingAlgebra.comulRight`: `Δ ⊗ id` and
  `id ⊗ Δ`, with values in `U ⊗ (U ⊗ U)`.
* `UniversalEnvelopingAlgebra.leg12`, `UniversalEnvelopingAlgebra.leg13`,
  `UniversalEnvelopingAlgebra.leg23`: the three leg embeddings.
-/

open scoped TensorProduct

noncomputable section

namespace UniversalEnvelopingAlgebra

universe u v

variable (k : Type u) [CommRing k] (g : Type v) [LieRing g] [LieAlgebra k g]

attribute [local instance] LieRing.ofAssociativeRing

/-- The algebra map `a ⊗ b ↦ a₁ b₂` from `U ⊗ U` to the tensor square indexed by `Fin 2`. -/
def tensorPair : (UniversalEnvelopingAlgebra k g) ⊗[k] (UniversalEnvelopingAlgebra k g) →ₐ[k] ⨂[k]
      (_ : Fin 2), (UniversalEnvelopingAlgebra k g) :=
  Algebra.TensorProduct.lift (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 =>
      (UniversalEnvelopingAlgebra k g)) 0)
    (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => (UniversalEnvelopingAlgebra k
        g)) 1)
    (single_commute k g 2 (by decide))

/-- The identification of `U ⊗ U` with the tensor square indexed by `Fin 2` is bijective. -/
theorem tensorPair_bijective : Function.Bijective (tensorPair k g) :=
  PiTensorProduct.bijective_lift_single_fin_two k (UniversalEnvelopingAlgebra k g) _

/-- The value of `tensorPair` on a pure tensor. -/
theorem tensorPair_tmul (a b : (UniversalEnvelopingAlgebra k g)) :
    tensorPair k g (a ⊗ₜ b) =
      PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => (UniversalEnvelopingAlgebra k
          g)) 0 a *
        PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => (UniversalEnvelopingAlgebra k
            g)) 1 b :=
  Algebra.TensorProduct.lift_tmul ..

/-- The algebra map `a ⊗ (b ⊗ c) ↦ a₁ b₂ c₃` from `U ⊗ (U ⊗ U)` to the tensor cube indexed by
`Fin 3`. -/
def tensorTriple : (UniversalEnvelopingAlgebra k g) ⊗[k] ((UniversalEnvelopingAlgebra k g) ⊗[k]
      (UniversalEnvelopingAlgebra k g)) →ₐ[k] ⨂[k] (_ : Fin 3), (UniversalEnvelopingAlgebra k g) :=
  (Algebra.TensorProduct.lift (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 3 =>
      (UniversalEnvelopingAlgebra k g)) 0)
    (legs k g (Fin.succEmb 2)) (commute_single_zero_legs_succ k g)).comp
    (Algebra.TensorProduct.map (AlgHom.id k (UniversalEnvelopingAlgebra k g)) (tensorPair k g))

/-- The identification of `U ⊗ (U ⊗ U)` with the tensor cube indexed by `Fin 3` is bijective. -/
theorem tensorTriple_bijective : Function.Bijective (tensorTriple k g) := by
  refine (bijective_lift_single_zero_legs_succ k g).comp ?_
  exact (Algebra.TensorProduct.congr (AlgEquiv.refl : (UniversalEnvelopingAlgebra k g) ≃ₐ[k]
      (UniversalEnvelopingAlgebra k g))
    (AlgEquiv.ofBijective _ (tensorPair_bijective k g))).bijective

/-- The value of `tensorTriple` on a tensor of an element and an element of the square. -/
theorem tensorTriple_tmul (a : UniversalEnvelopingAlgebra k g) (u : (UniversalEnvelopingAlgebra
      k g) ⊗[k] (UniversalEnvelopingAlgebra k g)) :
    tensorTriple k g (a ⊗ₜ u) =
      PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 3 => (UniversalEnvelopingAlgebra k
          g)) 0 a *
        legs k g (Fin.succEmb 2) (tensorPair k g u) := by
  rw [tensorTriple, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.lift_tmul]
  rfl

/-- The value of `tensorTriple` on a pure tensor. -/
theorem tensorTriple_tmul_tmul (a b c : (UniversalEnvelopingAlgebra k g)) :
    tensorTriple k g (a ⊗ₜ (b ⊗ₜ c)) =
      PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 3 => (UniversalEnvelopingAlgebra k
          g)) 0 a *
        (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 3 => (UniversalEnvelopingAlgebra
            k g)) 1 b *
          PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 3 => (UniversalEnvelopingAlgebra
              k g)) 2 c) := by
  rw [tensorTriple_tmul, tensorPair_tmul, map_mul, legs_singleAlgHom, legs_singleAlgHom]
  rfl

/-- `Δ ⊗ id` with values in `U ⊗ (U ⊗ U)`. -/
def comulLeft : (UniversalEnvelopingAlgebra k g) ⊗[k] (UniversalEnvelopingAlgebra k g) →ₐ[k]
      (UniversalEnvelopingAlgebra k g) ⊗[k] ((UniversalEnvelopingAlgebra k g) ⊗[k]
          (UniversalEnvelopingAlgebra k g)) :=
  (Algebra.TensorProduct.assoc k k k (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra
      k g) (UniversalEnvelopingAlgebra k g)).toAlgHom.comp
    (Algebra.TensorProduct.map (comulAlgHom k g) (AlgHom.id k (UniversalEnvelopingAlgebra k g)))

/-- `id ⊗ Δ` with values in `U ⊗ (U ⊗ U)`. -/
def comulRight : (UniversalEnvelopingAlgebra k g) ⊗[k] (UniversalEnvelopingAlgebra k g) →ₐ[k]
      (UniversalEnvelopingAlgebra k g) ⊗[k] ((UniversalEnvelopingAlgebra k g) ⊗[k]
          (UniversalEnvelopingAlgebra k g)) :=
  Algebra.TensorProduct.map (AlgHom.id k (UniversalEnvelopingAlgebra k g)) (comulAlgHom k g)

/-- The embedding `x ↦ x ⊗ 1` of the square into `U ⊗ (U ⊗ U)`. -/
def leg12 : (UniversalEnvelopingAlgebra k g) ⊗[k] (UniversalEnvelopingAlgebra k g) →ₐ[k]
      (UniversalEnvelopingAlgebra k g) ⊗[k] ((UniversalEnvelopingAlgebra k g) ⊗[k]
          (UniversalEnvelopingAlgebra k g)) :=
  (Algebra.TensorProduct.assoc k k k (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra
      k g) (UniversalEnvelopingAlgebra k g)).toAlgHom.comp Algebra.TensorProduct.includeLeft

/-- The embedding `a ⊗ b ↦ a ⊗ 1 ⊗ b` of the square into `U ⊗ (U ⊗ U)`. -/
def leg13 : (UniversalEnvelopingAlgebra k g) ⊗[k] (UniversalEnvelopingAlgebra k g) →ₐ[k]
      (UniversalEnvelopingAlgebra k g) ⊗[k] ((UniversalEnvelopingAlgebra k g) ⊗[k]
          (UniversalEnvelopingAlgebra k g)) :=
  Algebra.TensorProduct.map (AlgHom.id k (UniversalEnvelopingAlgebra k g))
      Algebra.TensorProduct.includeRight

/-- The embedding `x ↦ 1 ⊗ x` of the square into `U ⊗ (U ⊗ U)`. -/
def leg23 : (UniversalEnvelopingAlgebra k g) ⊗[k] (UniversalEnvelopingAlgebra k g) →ₐ[k]
      (UniversalEnvelopingAlgebra k g) ⊗[k] ((UniversalEnvelopingAlgebra k g) ⊗[k]
          (UniversalEnvelopingAlgebra k g)) :=
  Algebra.TensorProduct.includeRight

/-- `tensorPair` carries the coproduct to the coproduct. -/
theorem tensorPair_comulAlgHom (a : UniversalEnvelopingAlgebra k g) : tensorPair k g
      (comulAlgHom k g a) = comul k g a := by
  have h : (tensorPair k g).comp (comulAlgHom k g) = comul k g := by
    refine hom_ext (R := k) (L := g) (LieHom.ext fun x => ?_)
    change tensorPair k g (lift k (primitiveLieHom k g) (ι k x)) = lift k _ (ι k x)
    rw [lift_ι_apply, lift_ι_apply, legSum_apply, Fin.sum_univ_two]
    change tensorPair k g (ι k x ⊗ₜ 1 + 1 ⊗ₜ ι k x) = _
    rw [map_add, tensorPair_tmul, tensorPair_tmul, map_one, map_one, mul_one, one_mul]
    rfl
  exact AlgHom.congr_fun h a

/-- `tensorPair` carries the flip to the exchange of the two factors. -/
theorem tensorPair_comm (u : (UniversalEnvelopingAlgebra k g) ⊗[k] (UniversalEnvelopingAlgebra k
      g)) :
    tensorPair k g (TensorProduct.comm k (UniversalEnvelopingAlgebra k g)
        (UniversalEnvelopingAlgebra k g) u) =
      legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding (tensorPair k g u) := by
  induction u using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    rw [TensorProduct.comm_tmul, tensorPair_tmul, tensorPair_tmul, map_mul, legs_singleAlgHom,
      legs_singleAlgHom]
    exact (single_commute k g 2 (by decide) a b).symm.eq

/-- `tensorTriple` carries `x ↦ x ⊗ 1`, followed by an element of the third factor, to the leg
notation `x₁₂` times that element. -/
theorem tensorTriple_assoc_tmul (u : (UniversalEnvelopingAlgebra k g) ⊗[k]
      (UniversalEnvelopingAlgebra k g)) (c : UniversalEnvelopingAlgebra k g) :
    tensorTriple k g (TensorProduct.assoc k (UniversalEnvelopingAlgebra k g)
        (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g) (u ⊗ₜ c)) =
      legs k g Fin.castSuccEmb (tensorPair k g u) *
        PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 3 => (UniversalEnvelopingAlgebra k
            g)) 2 c := by
  induction u using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.zero_tmul, map_zero, zero_mul]
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy, add_mul]
  | tmul a b =>
    rw [TensorProduct.assoc_tmul, tensorTriple_tmul_tmul, tensorPair_tmul, map_mul,
      legs_singleAlgHom, legs_singleAlgHom, mul_assoc]
    rfl

/-- `tensorTriple` carries `leg12` to the leg notation `x₁₂`. -/
theorem tensorTriple_leg12 (u : (UniversalEnvelopingAlgebra k g) ⊗[k] (UniversalEnvelopingAlgebra
      k g)) :
    tensorTriple k g (leg12 k g u) = legs k g Fin.castSuccEmb (tensorPair k g u) := by
  have h := tensorTriple_assoc_tmul k g u 1
  rw [map_one, mul_one] at h
  exact h

/-- `tensorTriple` carries `leg23` to the leg notation `x₂₃`. -/
theorem tensorTriple_leg23 (u : (UniversalEnvelopingAlgebra k g) ⊗[k] (UniversalEnvelopingAlgebra
      k g)) :
    tensorTriple k g (leg23 k g u) = legs k g (Fin.succEmb 2) (tensorPair k g u) := by
  change tensorTriple k g (1 ⊗ₜ u) = _
  rw [tensorTriple_tmul, map_one, one_mul]

/-- `tensorTriple` carries `leg13` to the leg notation `x₁₃`. -/
theorem tensorTriple_leg13 (u : (UniversalEnvelopingAlgebra k g) ⊗[k] (UniversalEnvelopingAlgebra
      k g)) :
    tensorTriple k g (leg13 k g u) = legs k g (Fin.succAboveEmb 1) (tensorPair k g u) := by
  induction u using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    change tensorTriple k g (a ⊗ₜ (1 ⊗ₜ b)) = _
    rw [tensorTriple_tmul_tmul, tensorPair_tmul, map_mul, legs_singleAlgHom, legs_singleAlgHom,
      map_one, one_mul]
    rfl

/-- `tensorTriple` carries `Δ ⊗ id` to the coproduct in the first factor. -/
theorem tensorTriple_comulLeft (u : (UniversalEnvelopingAlgebra k g) ⊗[k]
      (UniversalEnvelopingAlgebra k g)) :
    tensorTriple k g (comulLeft k g u) = comulAt k g 0 (tensorPair k g u) := by
  have h0 : (comulAt k g (0 : Fin 2)).comp
      (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => (UniversalEnvelopingAlgebra k
          g)) 0) =
      (legs k g Fin.castSuccEmb).comp (comul k g) := by
    refine hom_ext (R := k) (L := g) (LieHom.ext fun x => ?_)
    change comulAt k g (0 : Fin 2) (legι k g 2 0 x) =
      legs k g Fin.castSuccEmb (lift k (legSum k g 2 Finset.univ) (ι k x))
    rw [comulAt_zero_legι_zero, lift_ι_apply, legSum_apply, Fin.sum_univ_two, map_add,
      legs_apply_legι, legs_apply_legι]
    rfl
  have h1 : (comulAt k g (0 : Fin 2)).comp
      (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => (UniversalEnvelopingAlgebra k
          g)) 1) =
      PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 3 => (UniversalEnvelopingAlgebra k
          g)) 2 :=
    hom_ext (R := k) (L := g) (LieHom.ext fun x => comulAt_zero_legι_one k g x)
  induction u using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    change tensorTriple k g (TensorProduct.assoc k (UniversalEnvelopingAlgebra k g)
        (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g) (comulAlgHom k g a ⊗ₜ
            b)) = _
    rw [tensorTriple_assoc_tmul, tensorPair_comulAlgHom, tensorPair_tmul, map_mul]
    exact (congrArg₂ (· * ·) (AlgHom.congr_fun h0 a) (AlgHom.congr_fun h1 b)).symm

/-- `tensorTriple` carries `id ⊗ Δ` to the coproduct in the second factor. -/
theorem tensorTriple_comulRight (u : (UniversalEnvelopingAlgebra k g) ⊗[k]
      (UniversalEnvelopingAlgebra k g)) :
    tensorTriple k g (comulRight k g u) = comulAt k g 1 (tensorPair k g u) := by
  have h0 : (comulAt k g (1 : Fin 2)).comp
      (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => (UniversalEnvelopingAlgebra k
          g)) 0) =
      PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 3 => (UniversalEnvelopingAlgebra k
          g)) 0 :=
    hom_ext (R := k) (L := g) (LieHom.ext fun x => comulAt_one_legι_zero k g x)
  have h1 : (comulAt k g (1 : Fin 2)).comp
      (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => (UniversalEnvelopingAlgebra k
          g)) 1) =
      (legs k g (Fin.succEmb 2)).comp (comul k g) := by
    refine hom_ext (R := k) (L := g) (LieHom.ext fun x => ?_)
    change comulAt k g (1 : Fin 2) (legι k g 2 1 x) =
      legs k g (Fin.succEmb 2) (lift k (legSum k g 2 Finset.univ) (ι k x))
    rw [comulAt_one_legι_one, lift_ι_apply, legSum_apply, Fin.sum_univ_two, map_add,
      legs_apply_legι, legs_apply_legι]
    rfl
  induction u using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    change tensorTriple k g (a ⊗ₜ comulAlgHom k g b) = _
    rw [tensorTriple_tmul, tensorPair_comulAlgHom, tensorPair_tmul, map_mul]
    exact (congrArg₂ (· * ·) (AlgHom.congr_fun h0 a) (AlgHom.congr_fun h1 b)).symm

end UniversalEnvelopingAlgebra

end
