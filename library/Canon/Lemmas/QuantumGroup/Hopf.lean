/-
The structure maps of the quantum group and the Hopf algebra axioms for them.
-/
import Canon.Lemmas.QuantumGroup.HopfRelations
import Canon.Lemmas.QuantumGroup.RootLatticePresentation
import Canon.Lemmas.Hopf.AntipodeOfAntiHom
import Canon.Lemmas.Frobenius.DualBases
import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# The structure maps of `U_q(𝔤)` and the Hopf algebra axioms

The three structure maps of the Hopf algebra `QuantumGroup.Uq k q R` are given by their values
on the generators, through the universal property `Uq.lift`:

* `Uq.comul`: the coproduct `Δ`, an algebra map `U_q(𝔤) → U_q(𝔤) ⊗ U_q(𝔤)`;
* `Uq.counit`: the counit `ε`, an algebra map `U_q(𝔤) → k`;
* `Uq.antipode`: the antipode `S`, an algebra map from `U_q(𝔤)` to its opposite algebra.

The values are the elements `Uq.comulE`, `Uq.comulF`, `Uq.comulK`, `Uq.antipodeE`,
`Uq.antipodeF`, `Uq.antipodeK` of `Canon.Lemmas.QuantumGroup.HopfRelations`, where the defining
relations are checked for them.  This file proves

* coassociativity (`Uq.comul_coassoc`) and the counit laws (`Uq.counit_rTensor`,
  `Uq.counit_lTensor`), in the form that `Bialgebra.ofAlgHom` consumes;
* the two antipode identities `∑ S(a₁) a₂ = ε(a) = ∑ a₁ S(a₂)` (`Uq.antipode_left`,
  `Uq.antipode_right`);
* uniqueness (`Uq.bialgebra_unique`): for the torus part indexed by the root lattice, a bialgebra
  structure on the algebra `U_q(𝔤)` with the same values of the coproduct and the counit on the
  `K_i`, `E_i`, `F_i` is the one assembled from `Uq.comul` and `Uq.counit`;
* the Chevalley involution `Uq.chevalley` (`E_i ↔ F_i`, `K_μ ↦ K_(-μ)`) and the fact that it
  carries the coproduct to the opposite coproduct.

All identities are checked on the generators `E_i`, `F_i`, `K_μ`; this suffices because `Δ`, `ε`
are algebra maps and `S` reverses products.  The Hopf algebra structure itself is
`QuantumGroup.Uq.hopfAlgebra`, in `Canon.QuantumGroup.Hopf`.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ]

section Maps

variable (k : Type*) [Field k] (q : kˣ) {C : CartanDatum I} (R : LatticeDatum C Λ)

/-- The coproduct `Δ` of `U_q(𝔤)`: the algebra map `U_q(𝔤) → U_q(𝔤) ⊗ U_q(𝔤)` with
`Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`, `Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i` and `Δ K_μ = K_μ ⊗ K_μ`, where
`K_i = K (R.root i)` and `K_i⁻¹ = K (-R.root i)`. -/
noncomputable def comul : Uq k q R →ₐ[k] Uq k q R ⊗[k] Uq k q R :=
  lift (comulE k q R) (comulF k q R) (comulK k q R) comulK_zero comulK_mul_comulK
    comulK_mul_comulE comulK_mul_comulF comulE_mul_comulF_sub
    (fun _ _ => comulE_mul_comulF_comm) (fun _ _ => qSerre_comulE) (fun _ _ => qSerre_comulF)

/-- The counit `ε` of `U_q(𝔤)`: the algebra map `U_q(𝔤) → k` with `ε E_i = 0`, `ε F_i = 0`
and `ε K_μ = 1`. -/
noncomputable def counit : Uq k q R →ₐ[k] k :=
  lift (fun _ => 0) (fun _ => 0) (fun _ => 1) rfl (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp [qSerre]) (by simp [qSerre])

/-- The antipode `S` of `U_q(𝔤)`, as an algebra map from `U_q(𝔤)` to its opposite algebra, that
is, as a linear map that reverses products: `S E_i = -E_i K_i⁻¹`, `S F_i = -K_i F_i` and
`S K_μ = K_(-μ)`, where `K_i = K (R.root i)` and `K_i⁻¹ = K (-R.root i)`. -/
noncomputable def antipode : Uq k q R →ₐ[k] (Uq k q R)ᵐᵒᵖ :=
  lift (antipodeE k q R) (antipodeF k q R) (antipodeK k q R) antipodeK_zero
    antipodeK_mul_antipodeK antipodeK_mul_antipodeE antipodeK_mul_antipodeF
    antipodeE_mul_antipodeF_sub (fun _ _ => antipodeE_mul_antipodeF_comm)
    (fun _ _ => qSerre_antipodeE) (fun _ _ => qSerre_antipodeF)

end Maps

variable {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I} {R : LatticeDatum C Λ}

/-- `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`. -/
@[simp]
theorem comul_E (i : I) :
    comul k q R (E k q R i) = E k q R i ⊗ₜ[k] K k q R (R.root i) + 1 ⊗ₜ[k] E k q R i :=
  lift_E ..

/-- `Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`. -/
@[simp]
theorem comul_F (i : I) :
    comul k q R (F k q R i) = F k q R i ⊗ₜ[k] 1 + K k q R (-R.root i) ⊗ₜ[k] F k q R i :=
  lift_F ..

/-- `Δ K_μ = K_μ ⊗ K_μ`. -/
@[simp]
theorem comul_K (μ : Λ) : comul k q R (K k q R μ) = K k q R μ ⊗ₜ[k] K k q R μ :=
  lift_K ..

/-- `ε E_i = 0`. -/
@[simp]
theorem counit_E (i : I) : counit k q R (E k q R i) = 0 :=
  lift_E ..

/-- `ε F_i = 0`. -/
@[simp]
theorem counit_F (i : I) : counit k q R (F k q R i) = 0 :=
  lift_F ..

/-- `ε K_μ = 1`. -/
@[simp]
theorem counit_K (μ : Λ) : counit k q R (K k q R μ) = 1 :=
  lift_K ..

/-- `S E_i = -E_i K_i⁻¹`, in the opposite algebra. -/
@[simp]
theorem antipode_E (i : I) :
    antipode k q R (E k q R i) = MulOpposite.op (-(E k q R i * K k q R (-R.root i))) :=
  lift_E ..

/-- `S F_i = -K_i F_i`, in the opposite algebra. -/
@[simp]
theorem antipode_F (i : I) :
    antipode k q R (F k q R i) = MulOpposite.op (-(K k q R (R.root i) * F k q R i)) :=
  lift_F ..

/-- `S K_μ = K_(-μ)`, in the opposite algebra. -/
@[simp]
theorem antipode_K (μ : Λ) : antipode k q R (K k q R μ) = MulOpposite.op (K k q R (-μ)) :=
  lift_K ..

/-- The coproduct of `U_q(𝔤)` is coassociative. -/
theorem comul_coassoc :
    (Algebra.TensorProduct.assoc k k k (Uq k q R) (Uq k q R) (Uq k q R)).toAlgHom.comp
        ((Algebra.TensorProduct.map (comul k q R) (.id k (Uq k q R))).comp (comul k q R)) =
      (Algebra.TensorProduct.map (.id k (Uq k q R)) (comul k q R)).comp (comul k q R) := by
  apply hom_ext <;> intro <;>
    simp [TensorProduct.tmul_add, TensorProduct.add_tmul, Algebra.TensorProduct.one_def,
      add_assoc]

/-- The counit of `U_q(𝔤)` is a left unit for the coproduct. -/
theorem counit_rTensor :
    (Algebra.TensorProduct.map (counit k q R) (.id k (Uq k q R))).comp (comul k q R) =
      (Algebra.TensorProduct.lid k (Uq k q R)).symm := by
  apply hom_ext <;> intro <;> simp

/-- The counit of `U_q(𝔤)` is a right unit for the coproduct. -/
theorem counit_lTensor :
    (Algebra.TensorProduct.map (.id k (Uq k q R)) (counit k q R)).comp (comul k q R) =
      (Algebra.TensorProduct.rid k k (Uq k q R)).symm := by
  apply hom_ext <;> intro <;> simp

/-- The antipode identity `∑ S(a₁) a₂ = ε(a)` for every element of `U_q(𝔤)`. -/
theorem antipode_left (a : Uq k q R) :
    LinearMap.mul' k (Uq k q R)
        ((Hopf.antiHomLinear (antipode k q R)).rTensor _ (comul k q R a)) =
      algebraMap k (Uq k q R) (counit k q R a) := by
  induction a using induction_on with
  | algebraMap r => exact Hopf.antipode_left_algebraMap _ _ _ r
  | E i => simp [mul_assoc, K_neg_mul_K]
  | F i => simp
  | K μ => simp [K_neg_mul_K]
  | add x y hx hy => simp only [map_add, hx, hy]
  | mul x y hx hy => exact Hopf.antipode_left_mul _ _ _ hx hy

/-- The antipode identity `∑ a₁ S(a₂) = ε(a)` for every element of `U_q(𝔤)`. -/
theorem antipode_right (a : Uq k q R) :
    LinearMap.mul' k (Uq k q R)
        ((Hopf.antiHomLinear (antipode k q R)).lTensor _ (comul k q R a)) =
      algebraMap k (Uq k q R) (counit k q R a) := by
  induction a using induction_on with
  | algebraMap r => exact Hopf.antipode_right_algebraMap _ _ _ r
  | E i => simp
  | F i => simp [← mul_assoc, K_neg_mul_K]
  | K μ => simp [K_mul_K_neg]
  | add x y hx hy => simp only [map_add, hx, hy]
  | mul x y hx hy => exact Hopf.antipode_right_mul _ _ _ hx hy

section Chevalley

variable (k q R)

/-- The Chevalley involution `ω` of `U_q(𝔤)`, as an algebra map: `E_i ↦ F_i`, `F_i ↦ E_i`,
`K_μ ↦ K_(-μ)`. -/
noncomputable def chevalleyHom : Uq k q R →ₐ[k] Uq k q R :=
  lift (F k q R) (E k q R) (fun μ => K k q R (-μ)) (by simp)
    (fun μ ν => by rw [K_mul_K, neg_add])
    (fun μ i => by rw [K_mul_F, map_neg, neg_neg])
    (fun μ i => by rw [K_mul_E, map_neg])
    (fun i => by rw [← neg_sub (E k q R i * F k q R i), E_mul_F_sub, neg_neg, ← smul_neg, neg_sub])
    (fun i j hij => (E_mul_F_comm hij.symm).symm)
    (fun i j hij => qSerre_F hij) (fun i j hij => qSerre_E hij)

variable {k q R}

/-- `ω E_i = F_i`. -/
@[simp]
theorem chevalleyHom_E (i : I) : chevalleyHom k q R (E k q R i) = F k q R i :=
  lift_E ..

/-- `ω F_i = E_i`. -/
@[simp]
theorem chevalleyHom_F (i : I) : chevalleyHom k q R (F k q R i) = E k q R i :=
  lift_F ..

/-- `ω K_μ = K_(-μ)`. -/
@[simp]
theorem chevalleyHom_K (μ : Λ) : chevalleyHom k q R (K k q R μ) = K k q R (-μ) :=
  lift_K ..

/-- The Chevalley involution is an involution. -/
theorem chevalleyHom_comp_self :
    (chevalleyHom k q R).comp (chevalleyHom k q R) = AlgHom.id k (Uq k q R) := by
  apply hom_ext <;> intro <;> simp

variable (k q R)

/-- The Chevalley involution `ω` of `U_q(𝔤)` as an algebra automorphism. -/
noncomputable def chevalley : Uq k q R ≃ₐ[k] Uq k q R :=
  AlgEquiv.ofAlgHom (chevalleyHom k q R) (chevalleyHom k q R) chevalleyHom_comp_self
    chevalleyHom_comp_self

variable {k q R}

end Chevalley

section Unique

variable {I : Type*} {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}

/-- A bialgebra structure on the quantum group with torus part the root lattice, with the given
algebra structure and the standard values of the coproduct and the counit on the generators
`K_i`, `E_i`, `F_i`, is the one assembled from `Uq.comul` and `Uq.counit`. -/
theorem bialgebra_unique (B : Bialgebra k (Uq k q (RootDatum.rootLattice C)))
    (hA : B.toAlgebra = Uq.instAlgebra k q (RootDatum.rootLattice C))
    (hB : letI := B.toAlgebra
      ∀ i : I,
        Coalgebra.comul (R := k) (K k q (RootDatum.rootLattice C) (Finsupp.single i 1)) =
            K k q (RootDatum.rootLattice C) (Finsupp.single i 1) ⊗ₜ[k]
              K k q (RootDatum.rootLattice C) (Finsupp.single i 1) ∧
          Coalgebra.comul (R := k) (E k q (RootDatum.rootLattice C) i) =
            E k q (RootDatum.rootLattice C) i ⊗ₜ[k]
                K k q (RootDatum.rootLattice C) (Finsupp.single i 1) +
              (1 : Uq k q (RootDatum.rootLattice C)) ⊗ₜ[k] E k q (RootDatum.rootLattice C) i ∧
          Coalgebra.comul (R := k) (F k q (RootDatum.rootLattice C) i) =
            F k q (RootDatum.rootLattice C) i ⊗ₜ[k] (1 : Uq k q (RootDatum.rootLattice C)) +
              K k q (RootDatum.rootLattice C) (-Finsupp.single i 1) ⊗ₜ[k]
                F k q (RootDatum.rootLattice C) i ∧
          Coalgebra.counit (R := k) (K k q (RootDatum.rootLattice C) (Finsupp.single i 1)) = 1 ∧
          Coalgebra.counit (R := k) (E k q (RootDatum.rootLattice C) i) = 0 ∧
          Coalgebra.counit (R := k) (F k q (RootDatum.rootLattice C) i) = 0) :
    B = Bialgebra.ofAlgHom (comul k q (RootDatum.rootLattice C))
      (counit k q (RootDatum.rootLattice C)) comul_coassoc counit_rTensor counit_lTensor := by
  cases B with | @mk alg coalg b1 b2 b3 b4 =>
  have hA' : alg = Uq.instAlgebra k q (RootDatum.rootLattice C) := hA
  subst hA'
  let Δ : Uq k q (RootDatum.rootLattice C) →ₐ[k]
      Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C) :=
    AlgHom.ofLinearMap coalg.comul b3 fun x y => DFunLike.congr_fun (DFunLike.congr_fun b4 x) y
  let ε : Uq k q (RootDatum.rootLattice C) →ₐ[k] k :=
    AlgHom.ofLinearMap coalg.counit b1 fun x y => DFunLike.congr_fun (DFunLike.congr_fun b2 x) y
  have hΔ : Δ = comul k q (RootDatum.rootLattice C) :=
    hom_ext_rootLattice (fun i => (hB i).2.1.trans (comul_E i).symm)
      (fun i => (hB i).2.2.1.trans (comul_F i).symm) (fun i => (hB i).1.trans (comul_K _).symm)
  have hε : ε = counit k q (RootDatum.rootLattice C) :=
    hom_ext_rootLattice (fun i => (hB i).2.2.2.2.1.trans (counit_E i).symm)
      (fun i => (hB i).2.2.2.2.2.trans (counit_F i).symm)
      (fun i => (hB i).2.2.2.1.trans (counit_K _).symm)
  have hC : coalg = (Bialgebra.ofAlgHom (comul k q (RootDatum.rootLattice C))
      (counit k q (RootDatum.rootLattice C)) comul_coassoc counit_rTensor
        counit_lTensor).toCoalgebra :=
    Frobenius.coalgebra_ext _ _ (congrArg AlgHom.toLinearMap hΔ) (congrArg AlgHom.toLinearMap hε)
  subst hC
  rfl

end Unique

end Uq

end QuantumGroup
