/-
The graded tensor product of the endomorphism algebras of two super vector spaces, and the
transitivity of the equivalence of central simple superalgebras.
-/
import Canon.Algebra.Superalgebra.BrauerWall
import Canon.Lemmas.LinearAlgebra.TensorGrading

/-!
# Endomorphism algebras of tensor products of super vector spaces

Let `V` and `W` be super vector spaces over a field `k`, finite-dimensional.  The graded tensor
product of the superalgebras `End V` and `End W` is isomorphic, as a graded algebra, to the
endomorphism algebra of the super vector space `V ⊗ W`: the isomorphism sends `f ⊗ g`, with `g`
of degree `b`, to the endomorphism `v ⊗ w ↦ (-1) ^ (b * |v|) f v ⊗ g w`, that is to
`f ε ^ b ⊗ g`, where `ε` is the parity operator of `V`.

## Main definitions

* `BrauerWall.parityPow 𝒱 b`: the power `b` of the parity operator of a graded vector space.
* `BrauerWall.tensorTwist 𝒱 𝒲`: the involution `v ⊗ w ↦ ε ^ |w| v ⊗ w` of `V ⊗ W`.
* `BrauerWall.endTensorHom 𝒱 𝒲`: the algebra map from the graded tensor product of `End V` and
  `End W` to `End (V ⊗ W)`.
* `BrauerWall.tensorDecomposition 𝒱 𝒲`: the tensor product of two super vector spaces is the
  direct sum of its even and its odd part.

## Main results

* `BrauerWall.endTensorHom_bijective`, `BrauerWall.endTensorHom_mem`: the map is bijective and
  preserves the degree.
* `BrauerWall.isomorphic_tensor_endGrading`: the graded tensor product of two
  endomorphism superalgebras is the endomorphism superalgebra of the tensor product.
* `BrauerWall.IsEquivalent.trans`: the equivalence of central simple superalgebras is
  transitive.
-/

universe u

open scoped TensorProduct

namespace BrauerWall

variable {k : Type u} [Field k]

section Parity

variable {V : Type u} [AddCommGroup V] [Module k V] (𝒱 : ZMod 2 → Submodule k V)
  [DirectSum.Decomposition 𝒱]

/-- The two degrees of a grading by `ZMod 2`. -/
theorem eq_zero_or_eq_one (j : ZMod 2) : j = 0 ∨ j = 1 := by
  revert j; decide

/-- Two linear maps on a graded vector space that agree on the homogeneous vectors are
equal. -/
theorem linearMap_ext_of_mem {X : Type*} [AddCommGroup X] [Module k X] {φ ψ : V →ₗ[k] X}
    (h : ∀ i, ∀ v ∈ 𝒱 i, φ v = ψ v) : φ = ψ := by
  ext v
  rw [← componentEnd_zero_add_one 𝒱 v, map_add, map_add, h 0 _ (componentEnd_mem 𝒱 0 v),
    h 1 _ (componentEnd_mem 𝒱 1 v)]

/-- The parity operator of a graded vector space, raised to the power `b`: the identity for
`b = 0`, and for `b = 1` the operator that is the identity on the even part and minus the
identity on the odd part. -/
noncomputable def parityPow (b : ZMod 2) : Module.End k V :=
  if b = 0 then 1 else componentEnd 𝒱 0 - componentEnd 𝒱 1

/-- The parity operator multiplies a vector of degree `i` by the sign `(-1) ^ (b * i)`. -/
theorem parityPow_of_mem (b : ZMod 2) {i : ZMod 2} {v : V} (hv : v ∈ 𝒱 i) :
    parityPow 𝒱 b v = (-1 : ℤˣ) ^ (b * i) • v := by
  obtain rfl | rfl := eq_zero_or_eq_one b
  · simp [parityPow]
  · obtain rfl | rfl := eq_zero_or_eq_one i
    · simp [parityPow, componentEnd_of_mem 𝒱 hv]
    · simp [parityPow, componentEnd_of_mem 𝒱 hv]

/-- The parity operator preserves the degree. -/
theorem parityPow_mem (b : ZMod 2) {i : ZMod 2} {v : V} (hv : v ∈ 𝒱 i) :
    parityPow 𝒱 b v ∈ 𝒱 i := by
  rw [parityPow_of_mem 𝒱 b hv]
  exact Submodule.smul_of_tower_mem _ _ hv

/-- The powers of the parity operator multiply by adding the exponents. -/
theorem parityPow_add (a b : ZMod 2) :
    parityPow 𝒱 (a + b) = parityPow 𝒱 a * parityPow 𝒱 b := by
  refine linearMap_ext_of_mem 𝒱 fun i v hv => ?_
  rw [Module.End.mul_apply, parityPow_of_mem 𝒱 b hv,
    parityPow_of_mem 𝒱 a (Submodule.smul_of_tower_mem _ _ hv), parityPow_of_mem 𝒱 (a + b) hv,
    smul_smul, add_mul, uzpow_add]

/-- The square of a power of the parity operator is the identity. -/
theorem parityPow_mul_self (b : ZMod 2) : parityPow 𝒱 b * parityPow 𝒱 b = 1 := by
  rw [← parityPow_add, CharTwo.add_self_eq_zero]
  simp [parityPow]

/-- An endomorphism of degree `a` commutes with the power `b` of the parity operator up to the
sign `(-1) ^ (b * a)`. -/
theorem mul_parityPow {a : ZMod 2} {f : Module.End k V} (hf : f ∈ endGrading 𝒱 a)
    (b : ZMod 2) : f * parityPow 𝒱 b = (-1 : ℤˣ) ^ (b * a) • (parityPow 𝒱 b * f) := by
  refine linearMap_ext_of_mem 𝒱 fun i v hv => ?_
  rw [Module.End.mul_apply, LinearMap.smul_apply, Module.End.mul_apply,
    parityPow_of_mem 𝒱 b hv, parityPow_of_mem 𝒱 b (hf i v hv), smul_smul, mul_add, uzpow_add,
    ← mul_assoc, Int.units_mul_self, one_mul, LinearMap.map_smul_of_tower]

end Parity

section Tensor

variable {V : Type u} [AddCommGroup V] [Module k V] (𝒱 : ZMod 2 → Submodule k V)
  [DirectSum.Decomposition 𝒱]
  {W : Type u} [AddCommGroup W] [Module k W] (𝒲 : ZMod 2 → Submodule k W)
  [DirectSum.Decomposition 𝒲]

/-- Two linear maps on the tensor product `V ⊗ W` that agree on the pure tensors `v ⊗ w` with
`w` homogeneous are equal. -/
theorem tensor_ext_of_mem {X : Type*} [AddCommGroup X] [Module k X] {φ ψ : V ⊗[k] W →ₗ[k] X}
    (h : ∀ (v : V) (j : ZMod 2), ∀ w ∈ 𝒲 j, φ (v ⊗ₜ[k] w) = ψ (v ⊗ₜ[k] w)) : φ = ψ := by
  refine TensorProduct.ext' fun v w => ?_
  rw [← componentEnd_zero_add_one 𝒲 w, TensorProduct.tmul_add, map_add, map_add,
    h v 0 _ (componentEnd_mem 𝒲 0 w), h v 1 _ (componentEnd_mem 𝒲 1 w)]

/-- The twist of the tensor product `V ⊗ W` of two graded vector spaces: it sends `v ⊗ w`, for
`w` of degree `j`, to `ε ^ j v ⊗ w`, where `ε` is the parity operator of `V`. -/
noncomputable def tensorTwist : Module.End k (V ⊗[k] W) :=
  TensorProduct.map (parityPow 𝒱 0) (componentEnd 𝒲 0) +
    TensorProduct.map (parityPow 𝒱 1) (componentEnd 𝒲 1)

/-- The twist on a pure tensor whose second factor is homogeneous. -/
theorem tensorTwist_tmul (v : V) {j : ZMod 2} {w : W} (hw : w ∈ 𝒲 j) :
    tensorTwist 𝒱 𝒲 (v ⊗ₜ[k] w) = parityPow 𝒱 j v ⊗ₜ[k] w := by
  obtain rfl | rfl := eq_zero_or_eq_one j
  · simp [tensorTwist, componentEnd_of_mem 𝒲 hw]
  · simp [tensorTwist, componentEnd_of_mem 𝒲 hw]

/-- The twist is an involution. -/
theorem tensorTwist_mul_self : tensorTwist 𝒱 𝒲 * tensorTwist 𝒱 𝒲 = 1 := by
  refine tensor_ext_of_mem 𝒲 fun v j w hw => ?_
  rw [Module.End.mul_apply, tensorTwist_tmul 𝒱 𝒲 v hw, tensorTwist_tmul 𝒱 𝒲 _ hw,
    ← Module.End.mul_apply, parityPow_mul_self, Module.End.one_apply, Module.End.one_apply]

/-- Conjugating `1 ⊗ g` by the twist, for `g` of degree `b`, gives `ε ^ b ⊗ g`. -/
theorem tensorTwist_mul_lTensor_mul_tensorTwist {b : ZMod 2} {g : Module.End k W}
    (hg : g ∈ endGrading 𝒲 b) :
    tensorTwist 𝒱 𝒲 * g.lTensor V * tensorTwist 𝒱 𝒲 = TensorProduct.map (parityPow 𝒱 b) g := by
  refine tensor_ext_of_mem 𝒲 fun v j w hw => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, tensorTwist_tmul 𝒱 𝒲 v hw,
    LinearMap.lTensor_tmul, tensorTwist_tmul 𝒱 𝒲 _ (hg j w hw), TensorProduct.map_tmul,
    ← Module.End.mul_apply, ← parityPow_add, add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- The algebra map `g ↦ τ (1 ⊗ g) τ` from the endomorphisms of `W` to those of `V ⊗ W`, where
`τ` is the twist: it sends `g` of degree `b` to `ε ^ b ⊗ g`. -/
noncomputable def twistedLTensor : Module.End k W →ₐ[k] Module.End k (V ⊗[k] W) :=
  AlgHom.ofLinearMap
    (LinearMap.mulLeft k (tensorTwist 𝒱 𝒲) ∘ₗ LinearMap.mulRight k (tensorTwist 𝒱 𝒲) ∘ₗ
      (Module.End.lTensorAlgHom k W V).toLinearMap)
    (by simp [tensorTwist_mul_self])
    (fun g g' => by
      simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply, map_mul,
        LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
      set τ := tensorTwist 𝒱 𝒲 with hτ
      set a := Module.End.lTensorAlgHom k W V g
      set b := Module.End.lTensorAlgHom k W V g'
      calc τ * (a * b * τ) = τ * (a * (τ * τ) * b * τ) := by
            rw [hτ, tensorTwist_mul_self, mul_one]
        _ = τ * (a * τ) * (τ * (b * τ)) := by simp only [mul_assoc])

/-- The twisted map sends `g` of degree `b` to `ε ^ b ⊗ g`. -/
theorem twistedLTensor_of_mem {b : ZMod 2} {g : Module.End k W} (hg : g ∈ endGrading 𝒲 b) :
    twistedLTensor 𝒱 𝒲 g = TensorProduct.map (parityPow 𝒱 b) g := by
  rw [← tensorTwist_mul_lTensor_mul_tensorTwist 𝒱 𝒲 hg, mul_assoc]
  rfl

/-- The algebra map from the graded tensor product of the endomorphism algebras of two graded
vector spaces `V` and `W` to the endomorphism algebra of `V ⊗ W`: it sends `f ⊗ g`, for `g` of
degree `b`, to `f ε ^ b ⊗ g`. -/
noncomputable def endTensorHom :
    endGrading 𝒱 ᵍ⊗[k] endGrading 𝒲 →ₐ[k] Module.End k (V ⊗[k] W) :=
  GradedTensorProduct.lift (endGrading 𝒱) (endGrading 𝒲) (Module.End.rTensorAlgHom k V W)
    (twistedLTensor 𝒱 𝒲) (fun i j f g => by
      rw [twistedLTensor_of_mem 𝒱 𝒲 g.2]
      refine TensorProduct.ext' fun v w => ?_
      have h : (f : Module.End k V) (parityPow 𝒱 j v) =
          (-1 : ℤˣ) ^ (j * i) • parityPow 𝒱 j ((f : Module.End k V) v) :=
        LinearMap.congr_fun (mul_parityPow 𝒱 f.2 j) v
      have hF : Module.End.rTensorAlgHom k V W (f : Module.End k V) =
          (f : Module.End k V).rTensor W := rfl
      rw [hF, Module.End.mul_apply, TensorProduct.map_tmul, LinearMap.smul_apply,
        Module.End.mul_apply, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
        TensorProduct.map_tmul, h]
      rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ (j * i)) with hs | hs <;> rw [hs]
      · rw [one_smul, one_smul]
      · rw [Units.neg_smul, one_smul, Units.neg_smul, one_smul, TensorProduct.neg_tmul])

/-- The map on a pure tensor whose second factor is homogeneous of degree `b`. -/
theorem endTensorHom_tmul (f : Module.End k V) {b : ZMod 2} {g : Module.End k W}
    (hg : g ∈ endGrading 𝒲 b) :
    endTensorHom 𝒱 𝒲 (f ᵍ⊗ₜ[k] g) = TensorProduct.map (f * parityPow 𝒱 b) g := by
  rw [endTensorHom, GradedTensorProduct.lift_tmul, twistedLTensor_of_mem 𝒱 𝒲 hg]
  exact TensorProduct.ext' fun v w => rfl

/-- The map carries the degree `l` of the graded tensor product into the endomorphisms of
degree `l` of `V ⊗ W`. -/
theorem endTensorHom_mem {l : ZMod 2} {z : endGrading 𝒱 ᵍ⊗[k] endGrading 𝒲}
    (hz : z ∈ TenfoldWay.tensorGrading (endGrading 𝒱) (endGrading 𝒲) l) :
    endTensorHom 𝒱 𝒲 z ∈ endGrading (Submodule.tensorGrading 𝒱 𝒲) l := by
  refine GradedTensorProduct.tensorGrading_induction (endGrading 𝒱) (endGrading 𝒲)
    (motive := fun z => endTensorHom 𝒱 𝒲 z ∈ endGrading (Submodule.tensorGrading 𝒱 𝒲) l) hz
    (fun j f g hf hg => ?_) ?_ ?_
  · rw [endTensorHom_tmul 𝒱 𝒲 f hg]
    intro m t ht
    refine Submodule.tensorGrading_induction
      (p := fun t => TensorProduct.map (f * parityPow 𝒱 (l - j)) g t ∈
        Submodule.tensorGrading 𝒱 𝒲 (l + m)) ?_ ?_ ?_ ?_ ht
    · rw [map_zero]; exact zero_mem _
    · rintro p q rfl v hv w hw
      rw [TensorProduct.map_tmul, Module.End.mul_apply]
      have h := Submodule.tmul_mem_tensorGrading (hf p _ (parityPow_mem 𝒱 (l - j) hv))
        (hg q w hw)
      rwa [show j + p + (l - j + q) = l + (p + q) by abel] at h
    · intro s t hs ht; rw [map_add]; exact add_mem hs ht
    · intro c t ht; rw [map_smul]; exact Submodule.smul_mem _ c ht
  · rw [map_zero]; exact zero_mem _
  · intro z z' hz hz'; rw [map_add]; exact add_mem hz hz'

variable [Module.Finite k V] [Module.Finite k W]

/-- Every endomorphism of `V ⊗ W` is in the image of the map. -/
theorem endTensorHom_surjective : Function.Surjective (endTensorHom 𝒱 𝒲) := by
  have h1 : ∀ g : Module.End k W, g.lTensor V ∈ (endTensorHom 𝒱 𝒲).range := by
    intro g
    induction g using DirectSum.Decomposition.inductionOn (endGrading 𝒲) with
    | zero => rw [LinearMap.lTensor_zero]; exact zero_mem _
    | @homogeneous b g =>
      have h : (g : Module.End k W).lTensor V =
          endTensorHom 𝒱 𝒲 (parityPow 𝒱 b ᵍ⊗ₜ[k] (g : Module.End k W)) := by
        rw [endTensorHom_tmul 𝒱 𝒲 _ g.2, parityPow_mul_self]
        rfl
      rw [h]
      exact AlgHom.mem_range_self _ _
    | add g g' hg hg' => rw [LinearMap.lTensor_add]; exact add_mem hg hg'
  have h2 : ∀ (f : Module.End k V) (g : Module.End k W),
      TensorProduct.map f g ∈ (endTensorHom 𝒱 𝒲).range := by
    intro f g
    have h : TensorProduct.map f g =
        endTensorHom 𝒱 𝒲 (f ᵍ⊗ₜ[k] (1 : Module.End k W)) * g.lTensor V := by
      rw [endTensorHom_tmul 𝒱 𝒲 f (SetLike.GradedOne.one_mem (A := endGrading 𝒲))]
      refine TensorProduct.ext' fun v w => ?_
      simp [parityPow]
    rw [h]
    exact mul_mem (AlgHom.mem_range_self _ _) (h1 g)
  intro T
  obtain ⟨x, rfl⟩ := (homTensorHomEquiv k V W V W).surjective T
  rw [← AlgHom.mem_range]
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | tmul f g => rw [homTensorHomEquiv_apply, TensorProduct.homTensorHomMap_apply]; exact h2 f g
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

/-- The map is an isomorphism: both sides have dimension `(dim V) ^ 2 * (dim W) ^ 2`. -/
theorem endTensorHom_bijective : Function.Bijective (endTensorHom 𝒱 𝒲) := by
  have hsurj := endTensorHom_surjective 𝒱 𝒲
  have : Module.Finite k (endGrading 𝒱 ᵍ⊗[k] endGrading 𝒲) :=
    Module.Finite.equiv (GradedTensorProduct.of k (endGrading 𝒱) (endGrading 𝒲))
  have hrank : Module.finrank k (endGrading 𝒱 ᵍ⊗[k] endGrading 𝒲) =
      Module.finrank k (Module.End k (V ⊗[k] W)) :=
    ((GradedTensorProduct.of k (endGrading 𝒱) (endGrading 𝒲)).symm.trans
      (homTensorHomEquiv k V W V W)).finrank_eq
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank
    (f := (endTensorHom 𝒱 𝒲).toLinearMap)).2 hsurj, hsurj⟩

/-- The tensor product of two super vector spaces is a super vector space: it is the direct sum
of its even and its odd part, where the pure tensor of vectors of degrees `i` and `j` has degree
`i + j`. -/
@[instance_reducible]
noncomputable def tensorDecomposition :
    DirectSum.Decomposition (Submodule.tensorGrading 𝒱 𝒲) :=
  (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (Submodule.iSupIndep_tensorGrading (DirectSum.Decomposition.isInternal 𝒱)
      (DirectSum.Decomposition.isInternal 𝒲))
    (Submodule.iSup_tensorGrading
      (DirectSum.Decomposition.isInternal 𝒱).submodule_iSup_eq_top
      (DirectSum.Decomposition.isInternal 𝒲).submodule_iSup_eq_top)).chooseDecomposition

/-- The graded tensor product of the endomorphism algebras of two super vector spaces is the
endomorphism algebra of their tensor product. -/
theorem isomorphic_tensor_endGrading :
    letI := tensorDecomposition 𝒱 𝒲
    GradedAlgebra.Isomorphic (TenfoldWay.tensorGrading (endGrading 𝒱) (endGrading 𝒲))
      (endGrading (Submodule.tensorGrading 𝒱 𝒲)) :=
  letI := tensorDecomposition 𝒱 𝒲
  ⟨AlgEquiv.ofBijective (endTensorHom 𝒱 𝒲) (endTensorHom_bijective 𝒱 𝒲),
    fun _ _ hz => endTensorHom_mem 𝒱 𝒲 hz⟩

end Tensor

/-- The tensor product of two vector spaces that are not zero is not zero. -/
theorem nontrivial_tensorProduct (V W : Type u) [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] [Module.Finite k V] [Module.Finite k W] [Nontrivial V] [Nontrivial W] :
    Nontrivial (V ⊗[k] W) :=
  Module.nontrivial_of_finrank_pos (R := k) (by
    rw [Module.finrank_tensorProduct]
    exact Nat.mul_pos Module.finrank_pos Module.finrank_pos)

/-- The equivalence of central simple superalgebras is transitive. -/
theorem IsEquivalent.trans {A B C : CentralSimpleSuperalgebra k}
    (h : IsEquivalent A B) (h' : IsEquivalent B C) : IsEquivalent A C := by
  obtain ⟨V, W, _, _, _, _, 𝒱, 𝒲, _, _, _, _, _, _, h⟩ := h
  obtain ⟨V', W', _, _, _, _, 𝒱', 𝒲', _, _, _, _, _, _, h'⟩ := h'
  let _ := tensorDecomposition 𝒱 𝒱'
  let _ := tensorDecomposition 𝒲' 𝒲
  have := nontrivial_tensorProduct (k := k) V V'
  have := nontrivial_tensorProduct (k := k) W' W
  have hX := isomorphic_tensor_endGrading 𝒱 𝒱'
  have hY := isomorphic_tensor_endGrading 𝒲' 𝒲
  refine .intro (Submodule.tensorGrading 𝒱 𝒱') (Submodule.tensorGrading 𝒲' 𝒲) ?_
  refine ((GradedAlgebra.Isomorphic.refl A.grading).tensor hX.symm).trans ?_
  refine (GradedAlgebra.isomorphic_tensor_assoc A.grading (endGrading 𝒱)
    (endGrading 𝒱')).symm.trans ?_
  refine (h.tensor (GradedAlgebra.Isomorphic.refl (endGrading 𝒱'))).trans ?_
  refine (GradedAlgebra.isomorphic_tensor_right_comm B.grading (endGrading 𝒲)
    (endGrading 𝒱')).trans ?_
  refine (h'.tensor (GradedAlgebra.Isomorphic.refl (endGrading 𝒲))).trans ?_
  refine (GradedAlgebra.isomorphic_tensor_assoc C.grading (endGrading 𝒲')
    (endGrading 𝒲)).trans ?_
  exact (GradedAlgebra.Isomorphic.refl C.grading).tensor hY

end BrauerWall
