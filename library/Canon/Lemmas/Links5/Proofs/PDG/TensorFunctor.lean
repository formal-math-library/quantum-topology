/-
Tensoring with a p-DG module over the ground field is tensoring with a bimodule.
-/
import Canon.Lemmas.PDG.Derived.Regular
import Canon.Lemmas.PDG.Morita.TensorComm
import Canon.Published5.PDGTensor

/-!
# Tensoring over the ground field and over an algebra

For a p-DG module `P` over `A` the proofs use the functor `V ↦ P ⊗ V` from p-DG modules over `B` to
those over `A`, with the tensor product over the ground field and `B` forgotten. It is the tensor
functor `X ⊗_B -` of one bimodule over `A` and `B`, namely `X = P ⊗ B`.

## Main definitions

* `Links5.extendRight P B`: the bimodule `P ⊗ B`.
* `Links5.tensorFunctorIso P B`: the functor `(P ⊗ B) ⊗_B -` is `P ⊗ -`.
* `Links5.homotopyTensorIso P B`: the same on homotopy categories.
-/

noncomputable section

open CategoryTheory MulOpposite TensorProduct

namespace Links5

open PDG
open Published5.PDG (Bimodule inl inr opposite tensor tmul)

universe u

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A : Alg k p δ}
  (P : PDG.Mod A) (B : Alg k p δ)

/-- The bimodule `P ⊗ B` of a module `P` over `A`: the algebra `A` acts on `P`, and `B` on itself
from the right. -/
def extendRight : Bimodule A B :=
  PDG.Mod.box P (PDG.Mod.regular (opposite B))

variable {P B}

/-- The vector `m ⊗ b` of `P ⊗ B`. -/
def extendRightMk : P.carrier →ₗ[k] B.carrier →ₗ[k] (extendRight P B).carrier :=
  (TensorProduct.mk k P.carrier (opposite B).carrier).compl₂
    (opLinearEquiv k).toLinearMap

/-- The right action of `B` on `P ⊗ B`. -/
theorem inr_smul_extendRightMk (b c : B.carrier) (m : P.carrier) :
    inr A (opposite B) (op c) • extendRightMk m b =
      extendRightMk m (b * c) :=
  congrArg (· ⊗ₜ[k] (op (b * c) : (opposite B).carrier)) (one_smul A.carrier m)

/-- The left action of `A` on `P ⊗ B`. -/
theorem inl_smul_extendRightMk (a : A.carrier) (m : P.carrier) (b : B.carrier) :
    inl A (opposite B) a • extendRightMk m b =
      extendRightMk (a • m) b :=
  congrArg ((a • m) ⊗ₜ[k] ·) (one_mul (op b : (opposite B).carrier))

/-- The differential of `m ⊗ b`. -/
theorem d_extendRightMk (m : P.carrier) (b : B.carrier) :
    (extendRight P B).d (extendRightMk m b) =
      extendRightMk (P.d m) b + extendRightMk m (B.d b) :=
  rfl

/-- Degrees add. -/
theorem extendRightMk_mem {i j : ℤ} {m : P.carrier} {b : B.carrier} (hm : m ∈ P.grading i)
    (hb : b ∈ B.grading j) : extendRightMk m b ∈ (extendRight P B).grading (i + j) :=
  Submodule.tmul_mem_tensorGrading hm ⟨b, hb, rfl⟩

section Maps

variable {W : Type*} [AddCommGroup W] [Module k W]

/-- Linear maps out of `P ⊗ B` that agree on the vectors `m ⊗ b` agree. -/
theorem extendRight_ext {f g : (extendRight P B).carrier →ₗ[k] W}
    (h : ∀ m b, f (extendRightMk m b) = g (extendRightMk m b)) : f = g :=
  TensorProduct.ext' fun m b => h m b.unop

/-- A linear map that takes the vectors `m ⊗ b` of degree `i` into a submodule takes all vectors of
degree `i` into it. -/
theorem extendRight_map_mem {i : ℤ} {S : Submodule k W} (f : (extendRight P B).carrier →ₗ[k] W)
    (h : ∀ s t, s + t = i → ∀ m ∈ P.grading s, ∀ b ∈ B.grading t, f (extendRightMk m b) ∈ S)
    {x : (extendRight P B).carrier} (hx : x ∈ (extendRight P B).grading i) : f x ∈ S := by
  have h' : Submodule.tensorGrading P.grading (opposite B).grading i ≤ S.comap f := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨s, t, hst, m, hm, _, ⟨b, hb, rfl⟩, rfl⟩
    exact h s t hst m hm b hb
  exact h' hx

end Maps

/-- Morphisms out of `(P ⊗ B) ⊗_B V` that agree on the vectors `(m ⊗ 1) ⊗ v` agree. -/
theorem extendRight_tensor_hom_ext {V : PDG.Mod B} {M : PDG.Mod A}
    {f g : tensor (extendRight P B) V ⟶ M}
    (h : ∀ m v, f.toLinearMap (tmul _ V (extendRightMk m 1) v) =
      g.toLinearMap (tmul _ V (extendRightMk m 1) v)) : f = g :=
  Published5.PDG.tensor_hom_ext fun x v => LinearMap.congr_fun (extendRight_ext
    (f := f.toLinearMap.restrictScalars k ∘ₗ (tmul _ V).flip v)
    (g := g.toLinearMap.restrictScalars k ∘ₗ (tmul _ V).flip v) fun m b => by
      have hb : tmul _ V (extendRightMk m b) v =
          tmul _ V (extendRightMk m 1) (b • v) := by
        rw [Published5.PDG.tmul_smul, inr_smul_extendRightMk, one_mul]
      simp only [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.restrictScalars_apply,
        hb, h])
    x

section Iso

variable (P) (V : PDG.Mod B)

/-- The vector `m ⊗ v` of `P ⊗ V`. -/
def tensorModMk : P.carrier →ₗ[k] V.carrier →ₗ[k] (P.tensorMod V).carrier :=
  TensorProduct.mk k P.carrier V.carrier

/-- The differential of `m ⊗ v`. -/
theorem d_tensorModMk (m : P.carrier) (v : V.carrier) :
    (P.tensorMod V).d (tensorModMk P V m v) =
      tensorModMk P V (P.d m) v + tensorModMk P V m (V.d v) :=
  rfl

/-- The pairing `(m ⊗ b, v) ↦ m ⊗ b v`. -/
def contract : (extendRight P B).carrier →ₗ[k] V.carrier →ₗ[k] (P.tensorMod V).carrier :=
  TensorProduct.lift ((LinearMap.llcomp k V.carrier V.carrier (P.tensorMod V).carrier ∘ₗ
    tensorModMk P V).compl₂
      ((Algebra.lsmul k k V.carrier).toLinearMap ∘ₗ (opLinearEquiv k).symm.toLinearMap))

/-- Its value. -/
theorem contract_extendRightMk (m : P.carrier) (b : B.carrier) (v : V.carrier) :
    contract P V (extendRightMk m b) v = tensorModMk P V m (b • v) :=
  rfl

/-- The map `m ⊗ v ↦ (m ⊗ 1) ⊗ v`. -/
def expand : (P.tensorMod V).carrier →ₗ[k]
    (tensor (extendRight P B) V).carrier :=
  TensorProduct.lift (tmul (extendRight P B) V ∘ₗ extendRightMk.flip 1)

/-- Its value. -/
theorem expand_tensorModMk (m : P.carrier) (v : V.carrier) :
    expand P V (tensorModMk P V m v) = tmul _ V (extendRightMk m 1) v :=
  rfl

variable {P V} in
/-- Linear maps out of `P ⊗ V` that agree on the vectors `m ⊗ v` agree. -/
theorem tensorMod_ext {W : Type*} [AddCommGroup W] [Module k W]
    {f g : (P.tensorMod V).carrier →ₗ[k] W}
    (h : ∀ m v, f (tensorModMk P V m v) = g (tensorModMk P V m v)) : f = g :=
  TensorProduct.ext' h

/-- The morphism `(m ⊗ b) ⊗ v ↦ m ⊗ b v`. -/
def contractHom : tensor (extendRight P B) V ⟶ P.tensorMod V :=
  Published5.PDG.tensorDesc (contract P V)
    (fun b x v => LinearMap.congr_fun (extendRight_ext
      (f := (contract P V).flip v ∘ₗ Algebra.lsmul k k (extendRight P B).carrier
        (inr A (opposite B) (op b)))
      (g := (contract P V).flip (b • v)) fun m c => by
        simp only [LinearMap.comp_apply, LinearMap.flip_apply, Algebra.lsmul_coe,
          inr_smul_extendRightMk, contract_extendRightMk, mul_smul]) x)
    (fun a x v => LinearMap.congr_fun (extendRight_ext
      (f := (contract P V).flip v ∘ₗ Algebra.lsmul k k (extendRight P B).carrier
        (inl A (opposite B) a))
      (g := Algebra.lsmul k k (P.tensorMod V).carrier a ∘ₗ (contract P V).flip v) fun m c => by
        simp only [LinearMap.comp_apply, LinearMap.flip_apply, Algebra.lsmul_coe,
          inl_smul_extendRightMk, contract_extendRightMk]
        rfl) x)
    (fun i j x hx v hv => extendRight_map_mem ((contract P V).flip v) (fun s t hst m hm b hb => by
      rw [← hst, add_assoc]
      exact Submodule.tmul_mem_tensorGrading hm (V.smul_mem hb hv)) hx)
    fun x v => LinearMap.congr_fun (extendRight_ext
      (f := (contract P V).flip v ∘ₗ (extendRight P B).d + (contract P V).flip (V.d v))
      (g := (P.tensorMod V).d ∘ₗ (contract P V).flip v) fun m b => by
        simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.flip_apply,
          d_extendRightMk, map_add, contract_extendRightMk, d_tensorModMk, V.leibniz, add_assoc]) x

variable {P V} in
/-- Morphisms out of `P ⊗ V` that agree on the vectors `m ⊗ v` agree. -/
theorem tensorMod_hom_ext {M : PDG.Mod A} {f g : P.tensorMod V ⟶ M}
    (h : ∀ m v, f.toLinearMap (tensorModMk P V m v) = g.toLinearMap (tensorModMk P V m v)) :
    f = g :=
  PDG.Mod.hom_ext fun x => LinearMap.congr_fun (tensorMod_ext
    (f := f.toLinearMap.restrictScalars k) (g := g.toLinearMap.restrictScalars k) h) x

/-- The morphism `m ⊗ v ↦ (m ⊗ 1) ⊗ v`. -/
def expandHom : P.tensorMod V ⟶ tensor (extendRight P B) V where
  toLinearMap :=
    { toFun := expand P V
      map_add' := (expand P V).map_add
      map_smul' := fun a => LinearMap.congr_fun (tensorMod_ext
        (f := expand P V ∘ₗ Algebra.lsmul k k (P.tensorMod V).carrier a)
        (g := Algebra.lsmul k k (tensor (extendRight P B) V).carrier a ∘ₗ
          expand P V) fun m v => (congrArg (tmul _ V · v)
            (inl_smul_extendRightMk a m 1)).symm) }
  map_mem i x hx := by
    have h : Submodule.tensorGrading P.grading V.grading i ≤
        ((tensor (extendRight P B) V).grading i).comap (expand P V) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨s, t, rfl, m, hm, v, hv, rfl⟩
      have := extendRightMk_mem hm B.isPDGAlgebra.graded.one_mem
      rw [add_zero] at this
      exact Published5.PDG.tmul_mem this hv
    exact h hx
  map_d := LinearMap.congr_fun (tensorMod_ext (f := expand P V ∘ₗ (P.tensorMod V).d)
    (g := (tensor (extendRight P B) V).d ∘ₗ expand P V) fun m v => by
      simp only [LinearMap.comp_apply, d_tensorModMk, map_add, expand_tensorModMk,
        Published5.PDG.d_tmul, d_extendRightMk, Published5.PDG.d_one, map_zero, add_zero])

/-- The modules `(P ⊗ B) ⊗_B V` and `P ⊗ V` are isomorphic, with `(m ⊗ b) ⊗ v` going to
`m ⊗ b v`. -/
def tensorIso : tensor (extendRight P B) V ≅ P.tensorMod V where
  hom := contractHom P V
  inv := expandHom P V
  hom_inv_id := extendRight_tensor_hom_ext fun m v =>
    congrArg (tmul _ V (extendRightMk m 1)) (one_smul B.carrier v)
  inv_hom_id := tensorMod_hom_ext fun m v => congrArg (tensorModMk P V m) (one_smul B.carrier v)

end Iso

variable (P B)

/-- The functor `V ↦ P ⊗ V` is the tensor functor of the bimodule `P ⊗ B`. -/
def tensorFunctorIso :
    Published5.PDG.tensorFunctor.obj (extendRight P B) ≅ P.tensorFunctor (B := B) :=
  NatIso.ofComponents (tensorIso P) fun {_ W} f => extendRight_tensor_hom_ext fun m v =>
    congrArg (tensorModMk P W m) (f.toLinearMap.map_smul 1 v).symm

/-- The functor `V ↦ P ⊗ V` on homotopy categories is the tensor functor of the bimodule `P ⊗ B`. -/
def homotopyTensorIso :
    Published5.PDG.homotopyTensor (extendRight P B) ≅ P.homotopyTensor (B := B) :=
  CategoryTheory.Quotient.natIsoLift _
    (Functor.isoWhiskerRight (tensorFunctorIso P B) (toHomotopy A))

end Links5
