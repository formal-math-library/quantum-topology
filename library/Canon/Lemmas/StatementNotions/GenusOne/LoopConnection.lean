/-
Connections on the algebra of a loop.
-/
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.MomentCentre
import Canon.Lemmas.StatementNotions.GenusOne.LusztigConnection
import Canon.Lemmas.StatementNotions.SmallHopf.PointFunctional

/-!
# Connections on the algebra of a loop

The quantum group acts on the columns of entries of a loop. An element that is a connection along
the conjugation by a tangent vector gives a connection on these columns, which commutes with the
invariant matrices and with the invariants.

## Main results

* `StatementNotions.GenusOne.act_entriesOf_quantumTrace`: quantum traces are invariant.
* `StatementNotions.GenusOne.IsConnectionElement.exists_loop`: the connection on the columns.
-/

noncomputable section

open Coalgebra HopfAlgebra QuantumGroup ChainFactorization ClassicalCharacterVariety
open ShortProofs.CharacterVariety.Model FurtherTheory.CharacterVariety
open StatementNotions.SmallHopf (quantumTrace pairRep)
open scoped Matrix TensorProduct

namespace StatementNotions.GenusOne

section Coordinates

variable {k V A ι : Type*} [Field k] [AddCommGroup V] [Module k V] [Ring A] [Algebra k A]
  [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k V)

/-- The coordinates of the elements of `V ⊗ A` in a basis of `V`. -/
private def coordinates : V ⊗[k] A ≃ₗ[k] (ι → A) :=
  TensorProduct.equivFinsuppOfBasisLeft b ≪≫ₗ Finsupp.linearEquivFunOnFinite k A ι

private theorem coordinates_tmul (v : V) (a : A) (i : ι) :
    coordinates b (v ⊗ₜ[k] a) i = b.coord i v • a :=
  TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply b v a i

private theorem coordinates_symm (w : ι → A) :
    (coordinates b).symm w = ∑ j, b j ⊗ₜ[k] w j := by
  rw [LinearEquiv.symm_apply_eq]
  ext i
  simp [coordinates_tmul, Finsupp.single_apply]

private theorem coordinates_lTensor (φ : A →ₗ[k] A) (t : V ⊗[k] A) (i : ι) :
    coordinates b (φ.lTensor V t) i = φ (coordinates b t i) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, Pi.add_apply, hs, ht]
  | tmul v a => rw [LinearMap.lTensor_tmul, coordinates_tmul, coordinates_tmul, map_smul]

/-- A matrix with entries in `A` in coordinates. -/
private theorem coordinates_pairRep (X : Module.End k V ⊗[k] A) (t : V ⊗[k] A) (i : ι) :
    coordinates b (pairRep (AlgHom.id k (Module.End k V)) (Algebra.lmul k A) X t) i =
      ∑ j, entriesOf X (b.coord i ∘ₗ LinearMap.applyₗ (b j)) * coordinates b t j := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add X Y hX hY =>
    simp only [map_add, LinearMap.add_apply, Pi.add_apply, hX, hY, add_mul, Finset.sum_add_distrib]
  | tmul e a =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, Pi.add_apply, hs, ht, mul_add, Finset.sum_add_distrib]
    | tmul v x =>
      have h1 : pairRep (AlgHom.id k (Module.End k V)) (Algebra.lmul k A) (e ⊗ₜ a) (v ⊗ₜ x) =
        e v ⊗ₜ (a * x) := rfl
      have h2 : b.coord i (e v) = ∑ j, b.coord j v * b.coord i (e (b j)) := by
        refine (congrArg (b.coord i ∘ₗ e) (b.sum_repr v).symm).trans ?_
        simp only [map_sum, map_smul]
        rfl
      simp only [h1, coordinates_tmul, h2, entriesOf_tmul, Finset.sum_smul, LinearMap.comp_apply,
        LinearMap.applyₗ_apply_apply, smul_mul_smul_comm, mul_comm]

end Coordinates

/-- The action on `V ⊗ A` commutes with the product with an invariant element. -/
private theorem tensorRep_lTensor_mul_of_invariant {k H V A : Type*} [Field k] [Ring H]
    [HopfAlgebra k H] [AddCommGroup V] [Module k V] [Ring A] [Algebra k A]
    {ρ : H →ₐ[k] Module.End k V} {act : Bialgebra.ModuleAlgebra k H A} {z : A}
    (hz : ∀ u, act.act u z = counit (R := k) u • z) (h : H) (t : V ⊗[k] A) :
    Hopf.tensorRep ρ act.act h (((LinearMap.mul k A).flip z).lTensor V t) =
      ((LinearMap.mul k A).flip z).lTensor V (Hopf.tensorRep ρ act.act h t) := by
  have h1 : ∑ i ∈ (ℛ k h).index, counit (R := k) ((ℛ k h).right i) • (ℛ k h).left i = h := by
    have h := congr(TensorProduct.rid k H $(sum_tmul_counit_eq (R := k) (ℛ k h)))
    simpa [-sum_tmul_counit_eq, map_sum] using h
  rw [tensorRep_lTensor_mul ρ act (ℛ k h).eq.symm]
  conv_rhs => rw [← h1]
  simp only [hz, map_smul, map_sum, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.lTensor_smul]

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q}

/-- The quantum traces of the loops are invariant. -/
theorem act_entriesOf_quantumTrace {g : ℕ} (l : SurfaceLoop g) (W : FreeLusztigRep G ℂ q)
    (u : RestrictedUq G.latticeDatum ℂ q) :
    (moduliAlgebra.action D g).act u
        (entriesOf (loopMatrix D g l W) (quantumTrace G.twoRhoCoweight W)) =
      counit (R := ℂ) u • entriesOf (loopMatrix D g l W) (quantumTrace G.twoRhoCoweight W) := by
  refine (isInvariantMatrix_loopMatrix l W).act_entriesOf _ _ (fun h M => ?_) u
  have h1 := LinearMap.congr_fun (FurtherNotions.ModuliAlgebra.trace_mulLeft_comp_conjMap
    (ρ := W.obj.ρ) (RestrictedUq.isPivotalElem_K (R := G.latticeDatum) ℂ q G.twoRhoCoweight
      G.twoRhoCoweight_root) h) M
  rwa [RestrictedUq.antipode_K] at h1

/-- The quantum group keeps the algebra of a loop. -/
theorem act_mem_loopSubalgebra {g : ℕ} {l : SurfaceLoop g} (u : RestrictedUq G.latticeDatum ℂ q)
    {x : moduliAlgebra D g} (hx : x ∈ loopSubalgebra D g l) :
    (moduliAlgebra.action D g).act u x ∈ loopSubalgebra D g l := by
  induction hx using Algebra.adjoin_induction generalizing u with
  | mem x h =>
    obtain ⟨V, ξ, rfl⟩ := h
    rw [act_entriesOf_loopMatrix]
    exact Algebra.subset_adjoin ⟨V, _, rfl⟩
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, (moduliAlgebra.action D g).act_one]
    exact Subalgebra.smul_mem _ (Subalgebra.smul_mem _ (one_mem _) _) _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem (hx u) (hy u)
  | mul x y _ _ hx hy =>
    have h1 : (moduliAlgebra.action D g).act u (x * y) = ∑ i ∈ (ℛ ℂ u).index,
        (moduliAlgebra.action D g).act ((ℛ ℂ u).left i) x *
          (moduliAlgebra.action D g).act ((ℛ ℂ u).right i) y := by
      rw [(moduliAlgebra.action D g).act_mul]
      conv_lhs => rw [← (ℛ ℂ u).eq]
      simp [TensorProduct.sum_tmul]
    rw [h1]
    exact sum_mem fun i _ => mul_mem (hx _) (hy _)

variable {Fr : FramedRing (ClassicalFunctions G) 1 →ₐ[ℂ] moduliAlgebra D 1}
  {h : RestrictedUq G.latticeDatum ℂ q} {v : PointDerivation ℂ (ClassicalFunctions G)}

/-- **The connections on the algebra of a loop**: an element of the quantum group that is a
connection along the conjugation by `v` acts on the columns with entries in this algebra. -/
theorem IsConnectionElement.exists_loop (hv : IsConnectionElement Fr h v) (l : SurfaceLoop 1)
    (V : FreeLusztigRep G ℂ q) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℂ V.obj.V) :
    ∃ F : (ι → loopSubalgebra D 1 l) →ₗ[ℂ] (ι → loopSubalgebra D 1 l),
      (∀ f (x y : loopSubalgebra D 1 l), (x : moduliAlgebra D 1) = loopFunction Fr f →
        (y : moduliAlgebra D 1) = loopFunction Fr (v.conjugationField f) →
          ∀ w i, F (fun j => w j * x) i = F w i * x + w i * y) ∧
      (∀ Y, IsInvariantMatrix V.obj.ρ (moduliAlgebra.action D 1) Y →
        ∀ X : Matrix ι ι (loopSubalgebra D 1 l), (∀ i j, (X i j : moduliAlgebra D 1) =
          entriesOf Y (b.coord i ∘ₗ LinearMap.applyₗ (b j))) → ∀ w, F (X *ᵥ w) = X *ᵥ F w) ∧
      ∀ z : loopSubalgebra D 1 l, (∀ u, (moduliAlgebra.action D 1).act u z =
        counit (R := ℂ) u • (z : moduliAlgebra D 1)) →
          ∀ w i, F (fun j => w j * z) i = F w i * z := by
  let T := tensorAction D V h
  let E : V.obj.V ⊗[ℂ] moduliAlgebra D 1 ≃ₗ[ℂ] (ι → moduliAlgebra D 1) := coordinates b
  let L := loopSubalgebra D 1 l
  let inc : (ι → L) →ₗ[ℂ] (ι → moduliAlgebra D 1) := L.val.toLinearMap.compLeft ι
  have hmem (w : ι → L) (i : ι) : E (T (E.symm (inc w))) i ∈ L := by
    simp only [E, T, coordinates_symm, Hopf.tensorRep_eq_sum, map_sum, LinearMap.sum_apply,
      Finset.sum_apply, TensorProduct.map_tmul, coordinates_tmul]
    exact sum_mem fun j _ => sum_mem fun m _ =>
      Subalgebra.smul_mem _ (act_mem_loopSubalgebra _ (w _).2) _
  let F : (ι → L) →ₗ[ℂ] (ι → L) := LinearMap.pi fun i =>
    (LinearMap.proj i ∘ₗ E.toLinearMap ∘ₗ T ∘ₗ E.symm.toLinearMap ∘ₗ inc).codRestrict
      (Subalgebra.toSubmodule L) (hmem · i)
  have hF (w : ι → L) : E.symm (inc (F w)) = T (E.symm (inc w)) := by
    have h1 : inc (F w) = E (T (E.symm (inc w))) := rfl
    rw [h1, E.symm_apply_apply]
  have hinc {w w' : ι → L} (h : E.symm (inc w) = E.symm (inc w')) : w = w' :=
    funext fun i => Subtype.ext (congrFun (E.symm.injective h) i)
  have hmul (w : ι → L) (x : L) : E.symm (inc fun j => w j * x) =
      tensorMulRight V (x : moduliAlgebra D 1) (E.symm (inc w)) := by
    have h1 (i : ι) := coordinates_lTensor b ((LinearMap.mul ℂ (moduliAlgebra D 1)).flip x)
      (E.symm (inc w)) i
    refine E.symm_apply_eq.2 (funext fun i => .trans ?_ (h1 i).symm)
    exact congrArg (· * (x : moduliAlgebra D 1)) (congrFun (E.apply_symm_apply (inc w)) i).symm
  refine ⟨F, fun f x y hx hy w i => ?_, fun Y hY X hX w => hinc ?_, fun z hz w i => ?_⟩
  · refine congrFun (hinc (w' := (fun i => F w i * x) + fun i => w i * y) ?_) i
    rw [hF, hmul, map_add, map_add, hmul, hmul, hF, hx, hy]
    exact hv V f _
  · have h1 (w : ι → L) : E.symm (inc (X *ᵥ w)) = pairRep (AlgHom.id ℂ (Module.End ℂ V.obj.V))
        (Algebra.lmul ℂ (moduliAlgebra D 1)) Y (E.symm (inc w)) := by
      refine E.symm_apply_eq.2 (funext fun i => .trans ?_ (coordinates_pairRep b _ _ i).symm)
      refine (map_sum L.val _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
      exact congrArg₂ (· * ·) (hX i j) (congrFun (E.apply_symm_apply (inc w)) j).symm
    rw [hF, h1, h1, hF]
    exact (LinearMap.congr_fun (commute_pairRep_tensorRep hY h) (E.symm (inc w))).symm
  · refine congrFun (hinc (w' := fun i => F w i * z) ?_) i
    rw [hF, hmul, hmul, hF]
    exact tensorRep_lTensor_mul_of_invariant hz h _

end StatementNotions.GenusOne
