import Canon.Lemmas.FurtherTheory.QuantumDModule.EllipticBasis
import Canon.Lemmas.QuantumGroup.QuantumDModule.MonodromyFamily
import Canon.Lemmas.QuantumGroup.QuantumDModule.Reflection.Highest
import Canon.Lemmas.QuantumGroup.QuantumDModule.Reflection.SlTwo

/-!
# The canonical matrices of `D_q(SL₂)` by entries

The monodromy acts on highest weight vectors of all weights, so the ordered products of its entries
at the defining representation are independent. Those of any fusion family are the values at the
same matrix coefficients, and for the two canonical matrices of `D_q(SL₂)` they are independent.

## Main definitions

* `QuantumGroup.SlN.entryMonomial`: the ordered products of the entries of a matrix.

## Main results

* `QuantumGroup.SlN.linearIndependent_monodromy`: those of the monodromy are independent.
* `QuantumGroup.SlN.linearIndependent_entryMonomial_mul`: the products of those of the two canonical
  matrices are independent.
-/

open TensorProduct Hopf Hopf.RibbonCompletion FurtherTheory

noncomputable section

namespace Hopf.RibbonCompletion

section Pair

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U] {𝓡 : RibbonCompletion k U}
  {X Y : Type*} [Ring X] [Algebra k X] [Ring Y] [Algebra k Y]
  {a : ∀ W, 𝓡.category W → Module.End k W.V ⊗[k] X}
  {b : ∀ W, 𝓡.category W → Module.End k W.V ⊗[k] Y}

/-- The values of two fusion families at the same matrix coefficients form an algebra. -/
theorem IsFusionFamily.exists_subalgebra (ha : 𝓡.IsFusionFamily a) (hb : 𝓡.IsFusionFamily b)
    {f : 𝓡.coefficientSpace →ₗ[k] X} {g : 𝓡.coefficientSpace →ₗ[k] Y}
    (hf : ∀ W hW ω, f (𝓡.coefficient W hW ω) = entry X ω (a W hW))
    (hg : ∀ W hW ω, g (𝓡.coefficient W hW ω) = entry Y ω (b W hW)) :
    ∃ T : Subalgebra k (X × Y), ∀ x, x ∈ T ↔ ∃ c, f c = x.1 ∧ g c = x.2 := by
  have h1 : ∃ c, f c = 1 ∧ g c = 1 := by
    let ω : Module.Dual k (Module.End k (FDRep.trivial k U).V) := LinearMap.applyₗ (1 : k)
    refine ⟨𝓡.coefficient _ 𝓡.trivial_mem ω, ?_, ?_⟩
    · rw [hf, ha.trivial]
      simp [entry, ω, Algebra.TensorProduct.one_def]
    · rw [hg, hb.trivial]
      simp [entry, ω, Algebra.TensorProduct.one_def]
  refine ⟨{
    carrier := {x | ∃ c, f c = x.1 ∧ g c = x.2}
    mul_mem' := ?_
    add_mem' := ?_
    algebraMap_mem' := fun r => ?_ }, fun x => Iff.rfl⟩
  · rintro ⟨_, _⟩ ⟨_, _⟩ ⟨c, rfl, rfl⟩ ⟨d, rfl, rfl⟩
    obtain ⟨V, hV, ω, rfl⟩ := exists_coefficient c
    obtain ⟨W, hW, ψ, rfl⟩ := exists_coefficient d
    refine ⟨𝓡.coefficient _ (𝓡.tensor_mem V W hV hW) (productForm 𝓡 V W hV hW ω ψ), ?_, ?_⟩
    · rw [hf]
      refine (lid_rTensor_productForm 𝓡 V W hV hW ha ω ψ).trans ?_
      exact (congrArg₂ (· * ·) (hf V hV ω) (hf W hW ψ)).symm
    · rw [hg]
      refine (lid_rTensor_productForm 𝓡 V W hV hW hb ω ψ).trans ?_
      exact (congrArg₂ (· * ·) (hg V hV ω) (hg W hW ψ)).symm
  · rintro ⟨_, _⟩ ⟨_, _⟩ ⟨c, rfl, rfl⟩ ⟨d, rfl, rfl⟩
    exact ⟨c + d, map_add _ _ _, map_add _ _ _⟩
  · obtain ⟨c, hc, hc'⟩ := h1
    exact ⟨r • c, by rw [map_smul, hc]; exact (Algebra.algebraMap_eq_smul_one r).symm,
      by rw [map_smul, hc']; exact (Algebra.algebraMap_eq_smul_one r).symm⟩

end Pair

end Hopf.RibbonCompletion

namespace QuantumGroup.SlN

universe u

variable {k : Type u} [Field k] {q : kˣ} (hgen : ∀ r : ℕ, 0 < r → q ^ r ≠ 1)
  (hq : (q ^ (1 + 1)) ^ 2 ≠ 1) {𝓡 : RibbonCompletion k (Algebra 1 (q ^ (1 + 1)))}
  (h : IsStandard 1 q 𝓡)

/-- The products of the entries of a matrix over an algebra on the defining representation of
`sl₂`. -/
def entryMonomial (q : kˣ) {X : Type*} [Ring X] [_root_.Algebra k X]
    (s : Module.End k (Fin 2 → k) ⊗[k] X) : ℤ × ℕ × ℕ → X :=
  let x := entryMatrix (Pi.basisFun k (Fin 2)) X s
  ladderMonomial (x 0 0) (x 0 1) (x 1 0) (x 1 1 + (((q ^ (1 + 1) : kˣ) : k) ^ 2)⁻¹ • x 0 0)

include hgen h in
/-- The products of the entries of the monodromy are independent. -/
theorem linearIndependent_monodromy [𝓡.LOperators] : LinearIndependent k
    (entryMonomial q (𝓡.monodromy (definingRep 1 q hq) (category_definingRep h hq))) := by
  choose v hv hv' using exists_highest_tensorPower hgen hq
  have hP := tensorPower_mem 𝓡 (category_definingRep h hq)
  refine (isLadder_of_isFusionFamily hq h (isFusionFamily_monodromy 𝓡)).linearIndependent
    (Units.ne_zero _) (fun n hn e => pow_ne_one (m := 1) hgen n hn (Units.ext (by simpa using e)))
    (fun n => (tensorPower (definingRep 1 q hq) n).ρ) v hv (fun n => ?_) fun n => ?_
  · exact (entryMatrix_monodromy_apply h hq (hP n) (hv' n) 1).trans (if_neg one_ne_zero)
  · exact (entryMatrix_monodromy_apply h hq (hP n) (hv' n) 0).trans (if_pos rfl)

include hgen in
/-- The products of the entries of a fusion family are the values at independent matrix
coefficients. -/
theorem exists_coefficient_entryMonomial [𝓡.LOperators] {X : Type*} [Ring X] [_root_.Algebra k X]
    {c : ∀ W, 𝓡.category W → Module.End k W.V ⊗[k] X} (hc : 𝓡.IsFusionFamily c)
    {F : 𝓡.coefficientSpace →ₗ[k] X}
    (hF : ∀ W hW ω, F (𝓡.coefficient W hW ω) = entry X ω (c W hW)) :
    ∃ f : ℤ × ℕ × ℕ → 𝓡.coefficientSpace, LinearIndependent k f ∧ ∀ i, F (f i) =
      entryMonomial q (c (definingRep 1 q hq) (category_definingRep h hq)) i := by
  have hm := isFusionFamily_monodromy 𝓡
  obtain ⟨G, hG⟩ := exists_linearMap_of_natural 𝓡.monodromy hm.natural
  obtain ⟨T, hT⟩ := hc.exists_subalgebra hm hF hG
  let x := entryMatrix (Pi.basisFun k (Fin 2)) X
    (c (definingRep 1 q hq) (category_definingRep h hq))
  let y := entryMatrix (Pi.basisFun k (Fin 2)) _
    (𝓡.monodromy (definingRep 1 q hq) (category_definingRep h hq))
  have hxy : ∀ i j, (x i j, y i j) ∈ T := fun i j => (hT _).2
    ⟨𝓡.coefficient (definingRep 1 q hq) (category_definingRep h hq) (matrixEntry i j),
      (hF _ _ _).trans (entryMatrix_basisFun _ i j).symm,
      (hG _ _ _).trans (entryMatrix_basisFun _ i j).symm⟩
  have hl : ∀ j, (ladder (x 0 1) (x 1 0) j, ladder (y 0 1) (y 1 0) j) ∈ T := fun j => by
    cases j with
    | ofNat n => exact T.pow_mem (hxy 0 1) n
    | negSucc n => exact T.pow_mem (hxy 1 0) (n + 1)
  have hi : ∀ i, (entryMonomial q (c (definingRep 1 q hq) (category_definingRep h hq)) i,
      entryMonomial q (𝓡.monodromy (definingRep 1 q hq) (category_definingRep h hq)) i) ∈ T :=
    fun i => T.mul_mem (T.mul_mem (hl i.1) (T.pow_mem (hxy 0 0) _))
      (T.pow_mem (T.add_mem (hxy 1 1) (T.smul_mem (hxy 0 0) _)) _)
  choose f hf hf' using fun i => (hT _).1 (hi i)
  refine ⟨f, .of_comp G ?_, hf⟩
  rw [show G ∘ f = _ from funext hf']
  exact linearIndependent_monodromy hgen hq h

include hgen in
/-- **The products of the entries of the two canonical matrices** of `D_q(SL₂)` are independent. -/
theorem linearIndependent_entryMonomial_mul [𝓡.LOperators] :
    LinearIndependent k fun i : (ℤ × ℕ × ℕ) × ℤ × ℕ × ℕ =>
      entryMonomial q (EllipticDouble.matA 𝓡 (definingRep 1 q hq) (category_definingRep h hq)) i.1 *
        entryMonomial q (EllipticDouble.matB 𝓡 (definingRep 1 q hq) (category_definingRep h hq))
          i.2 := by
  obtain ⟨f, hf, ef⟩ := exists_coefficient_entryMonomial hgen hq h
    (EllipticDouble.isFusionFamily_matA 𝓡)
    (F := (EllipticDouble.proj 𝓡).toLinearMap ∘ₗ EllipticDouble.generator 𝓡 false)
    fun W hW ω => (EllipticAction.entry_proj 𝓡 false W hW ω).symm
  obtain ⟨g, hg, eg⟩ := exists_coefficient_entryMonomial hgen hq h
    (EllipticDouble.isFusionFamily_matB 𝓡)
    (F := (EllipticDouble.proj 𝓡).toLinearMap ∘ₗ EllipticDouble.generator 𝓡 true)
    fun W hW ω => (EllipticAction.entry_proj 𝓡 true W hW ω).symm
  have : Module.Free k 𝓡.coefficientSpace :=
    @Module.Free.of_divisionRing k 𝓡.coefficientSpace _ (Submodule.addCommGroup _) _
  have e := ((mulGenerators 𝓡).linearIndependent_iff_of_injOn
    (bijective_mulGenerators 𝓡).1.injOn).2 (hf.tmul_of_flat_left hg)
  have e' : ∀ i : (ℤ × ℕ × ℕ) × ℤ × ℕ × ℕ, mulGenerators 𝓡 (f i.1 ⊗ₜ[k] g i.2) =
      entryMonomial q (EllipticDouble.matA 𝓡 (definingRep 1 q hq) (category_definingRep h hq)) i.1 *
        entryMonomial q (EllipticDouble.matB 𝓡 (definingRep 1 q hq) (category_definingRep h hq))
          i.2 := fun i => congrArg₂ (· * ·) (ef i.1) (eg i.2)
  exact (funext e') ▸ e

end QuantumGroup.SlN

end
