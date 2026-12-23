/-
The translations of the functions on a connected reductive group.
-/
import Canon.ChainFactorization.ClassicalFunctions
import Canon.Lemmas.InvariantTheory.Comodule.Basic
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# The regular representation of `U(𝔤)` on `O(G)`

An element `a` of `U(𝔤)` acts on `O(G)` by `f ↦ f (· a)`.  It takes a matrix coefficient to
another one, so the weight vectors span, and the stable subspaces of the regular comodule are
the invariant subspaces.

## Main definitions and results

* `ShortProofs.GoodLocus.translate`: the action.
* `ShortProofs.GoodLocus.translate_coeff`: on coefficients.
* `ShortProofs.GoodLocus.iSup_weightSpace_translate`: the weight vectors span.
* `ShortProofs.GoodLocus.isStable_iff_forall_translate`: stable subspaces.
-/

noncomputable section

-- the module structures of `O(G)` agree only after unfolding its ring structure
set_option backward.isDefEq.respectTransparency false

open TensorProduct WithConv QuantumGroup QuantumGroup.ReductiveDatum
  QuantumGroup.ReductiveDatum.envelopingAlgebra ChainFactorization

namespace ShortProofs.GoodLocus

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ)

/-- A function as a functional on `U(𝔤)`. -/
def functional : ClassicalFunctions G →ₗ[ℂ] Module.Dual ℂ (G.envelopingAlgebra ℂ) :=
  Hopf.DualSubalgebra.val (Hopf.FDRep.coeffSubalgebra (isGroupRep G))

/-- A function is determined by its functional. -/
theorem functional_injective : Function.Injective (functional G) :=
  Hopf.DualSubalgebra.val_injective _

/-- Evaluation at an element of `U(𝔤)`. -/
def evalAt (a : G.envelopingAlgebra ℂ) : ClassicalFunctions G →ₗ[ℂ] ℂ :=
  Module.Dual.eval ℂ _ a ∘ₗ functional G

/-- Its value. -/
theorem evalAt_apply (a : G.envelopingAlgebra ℂ) (f : ClassicalFunctions G) :
    evalAt G a f = functional G f a :=
  rfl

/-- The translate `f (· a)` of a function. -/
def translateLin : G.envelopingAlgebra ℂ →ₗ[ℂ] Module.End ℂ (ClassicalFunctions G) where
  toFun a := (RightComodule.self ℂ (ClassicalFunctions G)).reynolds (evalAt G a)
  map_add' a b := LinearMap.ext fun f => by
    simp only [RightComodule.reynolds_apply, LinearMap.add_apply]
    rw [show evalAt G (a + b) = evalAt G a + evalAt G b from LinearMap.ext fun h => by
      simp [evalAt_apply], LinearMap.lTensor_add, LinearMap.add_apply, map_add]
  map_smul' c a := LinearMap.ext fun f => by
    simp only [RightComodule.reynolds_apply, LinearMap.smul_apply, RingHom.id_apply]
    rw [show evalAt G (c • a) = c • evalAt G a from LinearMap.ext fun h => by
      simp [evalAt_apply], LinearMap.lTensor_smul, LinearMap.smul_apply, map_smul]

/-- The translate at a point. -/
theorem functional_translateLin (a b : G.envelopingAlgebra ℂ) (f : ClassicalFunctions G) :
    functional G (translateLin G a f) b = functional G f (b * a) := by
  let O := Hopf.FDRep.coeffSubalgebra (isGroupRep G)
  have h : ∀ t : ClassicalFunctions G ⊗[ℂ] ClassicalFunctions G,
      functional G (TensorProduct.rid ℂ _ ((evalAt G a).lTensor _ t)) b =
        Hopf.DualSubalgebra.tensor O t (b ⊗ₜ[ℂ] a) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero =>
      rw [show Hopf.DualSubalgebra.tensor O 0 = 0 from
        LinearMap.map_zero (Hopf.DualSubalgebra.tensor O)]
      simp
    | add x y hx hy =>
      rw [show Hopf.DualSubalgebra.tensor O (x + y) =
        Hopf.DualSubalgebra.tensor O x + Hopf.DualSubalgebra.tensor O y from
          LinearMap.map_add (Hopf.DualSubalgebra.tensor O) x y]
      simp only [map_add, LinearMap.add_apply, hx, hy]
    | tmul x y =>
      rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul, LinearMap.smul_apply,
        evalAt_apply, smul_eq_mul, mul_comm]
      rfl
  exact (h _).trans (Hopf.DualSubalgebra.tensor_comul
    (Hopf.FDRep.isClosed_coeffSubalgebra (isGroupRep_dual G)) f b a)

/-- The regular representation on `O(G)`. -/
def translate : G.envelopingAlgebra ℂ →ₐ[ℂ] Module.End ℂ (ClassicalFunctions G) :=
  AlgHom.ofLinearMap (translateLin G)
    (LinearMap.ext fun f => functional_injective G <| LinearMap.ext fun b => by
      rw [functional_translateLin, mul_one, Module.End.one_apply])
    fun a a' => LinearMap.ext fun f => functional_injective G <| LinearMap.ext fun b => by
      rw [Module.End.mul_apply, functional_translateLin, functional_translateLin,
        functional_translateLin, mul_assoc]

/-- The translate of a function at a point. -/
theorem functional_translate (a b : G.envelopingAlgebra ℂ) (f : ClassicalFunctions G) :
    functional G (translate G a f) b = functional G f (b * a) :=
  functional_translateLin G a b f

variable {G}

/-- The coefficients of a representation as functions, linearly in the vector. -/
def coeffAt {M : Hopf.FDRep ℂ (G.envelopingAlgebra ℂ)} (hM : isGroupRep G M)
    (φ : Module.Dual ℂ M.V) : M.V →ₗ[ℂ] ClassicalFunctions G where
  toFun v := ⟨toConv (M.coeff v φ), Hopf.FDRep.toConv_coeff_mem_coeffSpan hM v φ⟩
  map_add' u v := functional_injective G <| LinearMap.ext fun a => by
    rw [map_add]
    change φ (M.ρ a (u + v)) = φ (M.ρ a u) + φ (M.ρ a v)
    rw [map_add, map_add]
  map_smul' c v := functional_injective G <| LinearMap.ext fun a => by
    rw [map_smul]
    change φ (M.ρ a (c • v)) = c • φ (M.ρ a v)
    rw [map_smul, map_smul]

/-- Its value. -/
theorem functional_coeffAt {M : Hopf.FDRep ℂ (G.envelopingAlgebra ℂ)} (hM : isGroupRep G M)
    (φ : Module.Dual ℂ M.V) (v : M.V) (a : G.envelopingAlgebra ℂ) :
    functional G (coeffAt hM φ v) a = φ (M.ρ a v) :=
  rfl

/-- Translations move the vector of a coefficient. -/
theorem translate_coeff {M : Hopf.FDRep ℂ (G.envelopingAlgebra ℂ)} (hM : isGroupRep G M)
    (φ : Module.Dual ℂ M.V) (a : G.envelopingAlgebra ℂ) (v : M.V) :
    translate G a (coeffAt hM φ v) = coeffAt hM φ (M.ρ a v) :=
  functional_injective G <| LinearMap.ext fun b => by
    rw [functional_translate, functional_coeffAt, functional_coeffAt, map_mul,
      Module.End.mul_apply]

/-- The coefficients span. -/
theorem span_coeffAt (S : Submodule ℂ (ClassicalFunctions G))
    (hS : ∀ M (hM : isGroupRep G M) φ v, coeffAt hM φ v ∈ S) (f : ClassicalFunctions G) :
    f ∈ S := by
  obtain ⟨f, hf⟩ := f
  suffices ∃ g ∈ S, (g : ClassicalFunctions G).1 = f by
    obtain ⟨g, hg, rfl⟩ := this
    exact hg
  change f ∈ Hopf.FDRep.coeffSpan (isGroupRep G) at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨M, hM, v, φ, rfl⟩ := hx
    exact ⟨_, hS M hM φ v, rfl⟩
  | zero => exact ⟨0, zero_mem _, rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨gx, hgx, rfl⟩ := hx
    obtain ⟨gy, hgy, rfl⟩ := hy
    exact ⟨gx + gy, add_mem hgx hgy, rfl⟩
  | smul c x _ hx =>
    obtain ⟨gx, hgx, rfl⟩ := hx
    exact ⟨c • gx, S.smul_mem c hgx, rfl⟩

variable (G)

/-- **The weight vectors span `O(G)`.** -/
theorem iSup_weightSpace_translate : ⨆ x : Λ, weightSpace G ℂ (translate G) x = ⊤ := by
  refine eq_top_iff.2 fun f _ => span_coeffAt _ (fun M hM φ v => ?_) f
  have hv : v ∈ ⨆ x, weightSpace G ℂ M.ρ x := hM.symm ▸ Submodule.mem_top
  have hle : (⨆ x, weightSpace G ℂ M.ρ x) ≤
      (⨆ x, weightSpace G ℂ (translate G) x).comap (coeffAt hM φ) :=
    iSup_le fun x w hw => Submodule.mem_iSup_of_mem x <| mem_weightSpace.2 fun μ => by
      rw [translate_coeff, mem_weightSpace.1 hw μ, map_smul]
  exact hle hv

/-- **The stable subspaces of the regular comodule are the invariant subspaces.** -/
theorem isStable_iff_forall_translate (W : Submodule ℂ (ClassicalFunctions G)) :
    (RightComodule.self ℂ (ClassicalFunctions G)).IsStable W ↔
      ∀ a, ∀ f ∈ W, translate G a f ∈ W := by
  constructor
  · intro h a f hf
    obtain ⟨y, hy⟩ := h f hf
    change (RightComodule.self ℂ (ClassicalFunctions G)).reynolds (evalAt G a) f ∈ W
    rw [RightComodule.reynolds_apply, ← hy, RightComodule.rid_lTensor_rTensor]
    exact Submodule.coe_mem _
  · intro h f hf
    classical
    let Q := ClassicalFunctions G ⧸ W
    refine ((rTensor_exact (ClassicalFunctions G) (LinearMap.exact_subtype_mkQ W)
      W.mkQ_surjective) _).mp ?_
    set z := W.mkQ.rTensor (ClassicalFunctions G)
      ((RightComodule.self ℂ (ClassicalFunctions G)).coact f) with hz
    let b := Module.Basis.ofVectorSpace ℂ Q
    refine (TensorProduct.equivFinsuppOfBasisLeft b).injective (Finsupp.ext fun i => ?_)
    rw [map_zero, Finsupp.zero_apply]
    refine functional_injective G (LinearMap.ext fun a => ?_)
    rw [map_zero, LinearMap.zero_apply, ← evalAt_apply]
    have key : ∀ x : Q ⊗[ℂ] ClassicalFunctions G,
        evalAt G a (TensorProduct.equivFinsuppOfBasisLeft b x i) =
          b.repr (TensorProduct.rid ℂ Q ((evalAt G a).lTensor Q x)) i := fun x => by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, Finsupp.add_apply, hu, hv]
      | tmul u v =>
        rw [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul]
        simp [Finsupp.mapRange_apply, mul_comm]
    have h0 : W.mkQ (translate G a f) = 0 := (Submodule.Quotient.mk_eq_zero W).2 (h a f hf)
    rw [key, hz, RightComodule.rid_lTensor_rTensor]
    change b.repr (W.mkQ (translate G a f)) i = 0
    rw [h0, map_zero, Finsupp.zero_apply]

end ShortProofs.GoodLocus

end
